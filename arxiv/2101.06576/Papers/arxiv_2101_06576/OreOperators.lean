module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.OreDegree

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# Univariate Differential Operator Rings (Ore Extensions)

This module builds the general Euclidean arithmetic of univariate differential operator rings
`F⟨∂⟩ = UniDiffOp k F δ` over a differential field `(F, δ)`:
right Euclidean division (`exists_right_div_mod`, `rightDiv`, `rightMod`), right divisibility
(`RightDivides`), greatest common right-hand divisors (`gcrd`, Bézout identity), least common
left-hand multiples (`lclm`, `lclmFinset`), the exact order formula
`ord(lclm(P, Q)) + ord(gcrd(P, Q)) = ord(P) + ord(Q)`, coefficient descent across `δ`-closed
subrings (`coeff_mem_of_mul_right_monic`), and the Ore Sylvester determinant criterion
(`gcrd_eq_one_iff_sylvesterDet_ne_zero`).

Supports Section 4 (`main.tex:485-785`) of `main.tex`
(`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section FunctorialMonic

variable (k : Type*) [Field k] (R : Type*) [CommRing R] [Algebra k R]

theorem uniDiffOp_X_mul_C {δ : Derivation k R R} (a : R) :
    (OreExtension.X : UniDiffOp k R δ) * OreExtension.C a =
      OreExtension.C a * OreExtension.X + OreExtension.C (δ a) := by
  simpa using OreExtension.X_mul_C (σ := AlgHom.id k R) (δ := derivToSigma k R δ) a

theorem mapUniDiffOp_opDeg_of_isMonicOp {R' : Type*} [CommRing R'] [Algebra k R']
    [Nontrivial R'] {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) {P : UniDiffOp k R δ}
    (hP : IsMonicOp k R P) :
    opDeg k R' (mapUniDiffOp k R f hf P) = opDeg k R P := by
  apply le_antisymm (mapUniDiffOp_opDeg_le k R f hf P)
  apply le_opDeg_of_ne_zero k R'
  rw [mapUniDiffOp_coeff, ← opLC_eq, (isMonicOp_iff k R).mp hP, map_one]
  exact one_ne_zero

theorem mapUniDiffOp_isMonicOp {R' : Type*} [CommRing R'] [Algebra k R'] [Nontrivial R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) {P : UniDiffOp k R δ}
    (hP : IsMonicOp k R P) :
    IsMonicOp k R' (mapUniDiffOp k R f hf P) := by
  rw [isMonicOp_iff, opLC_eq, mapUniDiffOp_opDeg_of_isMonicOp k R f hf hP,
    mapUniDiffOp_coeff, ← opLC_eq, (isMonicOp_iff k R).mp hP, map_one]

end FunctorialMonic

section FieldArithmetic

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
variable {δ : Derivation k F F}

theorem uniDiffOp_mul_ne_zero {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    P * Q ≠ 0 := by
  have := uniDiffOp_noZeroDivisors k F (δ := δ)
  exact mul_ne_zero hP hQ

theorem uniDiffOp_mul_right_cancel {P Q R : UniDiffOp k F δ} (hR : R ≠ 0)
    (h : P * R = Q * R) : P = Q := by
  have := uniDiffOp_noZeroDivisors k F (δ := δ)
  have hsub : (P - Q) * R = 0 := by rw [sub_mul, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hR)

theorem uniDiffOp_mul_left_cancel {P Q R : UniDiffOp k F δ} (hR : R ≠ 0)
    (h : R * P = R * Q) : P = Q := by
  have := uniDiffOp_noZeroDivisors k F (δ := δ)
  have hsub : R * (P - Q) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hR)

/-- Normalize a nonzero operator `P ∈ F⟨∂⟩` to be monic by multiplying on the left by
`(opLC k F P)⁻¹`. -/
def monicNormalize (P : UniDiffOp k F δ) : UniDiffOp k F δ :=
  OreExtension.C (opLC k F P)⁻¹ * P

theorem monicNormalize_eq (P : UniDiffOp k F δ) :
    monicNormalize k F P = OreExtension.C (opLC k F P)⁻¹ * P := by rfl

theorem monicNormalize_one : monicNormalize k F (1 : UniDiffOp k F δ) = 1 := by
  rw [monicNormalize_eq, opLC_one, inv_one, OreExtension.C_one, one_mul]

theorem monicNormalize_isMonicOp {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    IsMonicOp k F (monicNormalize k F P) := by
  rw [isMonicOp_iff, monicNormalize, opLC_mul, opLC_C]
  exact inv_mul_cancel₀ ((opLC_eq_zero_iff k F).not.mpr hP)

theorem monicNormalize_ne_zero {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    monicNormalize k F P ≠ 0 :=
  isMonicOp_ne_zero k F (monicNormalize_isMonicOp k F hP)

theorem monicNormalize_opDeg {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    opDeg k F (monicNormalize k F P) = opDeg k F P := by
  have hc : OreExtension.C (σ := AlgHom.id k F) (δ := derivToSigma k F δ) (opLC k F P)⁻¹ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q ↦ q.coeff 0) h0
    simp only [OreExtension.coeff_C, ↓reduceIte, OreExtension.coeff_zero, inv_eq_zero,
      opLC_eq_zero_iff] at h1
    exact hP h1
  rw [monicNormalize, opDeg_mul k F hc hP, opDeg_C, zero_add]

theorem C_opLC_mul_monicNormalize {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    OreExtension.C (opLC k F P) * monicNormalize k F P = P := by
  rw [monicNormalize, ← mul_assoc, ← OreExtension.C_mul,
    mul_inv_cancel₀ ((opLC_eq_zero_iff k F).not.mpr hP), OreExtension.C_one, one_mul]

/-- Right-hand divisibility in `F⟨∂⟩`: `P` is a right-hand factor of `L`, i.e. `L = Q * P`. -/
def RightDivides (P L : UniDiffOp k F δ) : Prop :=
  ∃ Q : UniDiffOp k F δ, L = Q * P

theorem rightDivides_iff {P L : UniDiffOp k F δ} :
    RightDivides k F P L ↔ ∃ Q : UniDiffOp k F δ, L = Q * P := by rfl

theorem rightDivides_monicNormalize (P : UniDiffOp k F δ) :
    RightDivides k F P (monicNormalize k F P) :=
  ⟨OreExtension.C (opLC k F P)⁻¹, rfl⟩

theorem rightDivides_refl (P : UniDiffOp k F δ) : RightDivides k F P P :=
  ⟨1, (one_mul P).symm⟩

theorem rightDivides_trans {P Q R : UniDiffOp k F δ}
    (h₁ : RightDivides k F P Q) (h₂ : RightDivides k F Q R) : RightDivides k F P R := by
  rcases h₁ with ⟨A, rfl⟩
  rcases h₂ with ⟨B, rfl⟩
  exact ⟨B * A, (mul_assoc B A P).symm⟩

theorem rightDivides_one (P : UniDiffOp k F δ) : RightDivides k F 1 P :=
  ⟨P, (mul_one P).symm⟩

theorem rightDivides_zero (P : UniDiffOp k F δ) : RightDivides k F P 0 :=
  ⟨0, (zero_mul P).symm⟩

theorem rightDivides_mul_left (P Q : UniDiffOp k F δ) : RightDivides k F P (Q * P) :=
  ⟨Q, rfl⟩

theorem rightDivides_add {P A B : UniDiffOp k F δ}
    (hA : RightDivides k F P A) (hB : RightDivides k F P B) :
    RightDivides k F P (A + B) := by
  rcases hA with ⟨Q₁, rfl⟩
  rcases hB with ⟨Q₂, rfl⟩
  exact ⟨Q₁ + Q₂, (add_mul Q₁ Q₂ P).symm⟩

theorem rightDivides_sub {P A B : UniDiffOp k F δ}
    (hA : RightDivides k F P A) (hB : RightDivides k F P B) :
    RightDivides k F P (A - B) := by
  rcases hA with ⟨Q₁, rfl⟩
  rcases hB with ⟨Q₂, rfl⟩
  exact ⟨Q₁ - Q₂, (sub_mul Q₁ Q₂ P).symm⟩

theorem rightDivides_C_mul_iff {c : F} (hc : c ≠ 0) (P L : UniDiffOp k F δ) :
    RightDivides k F (OreExtension.C c * P) L ↔ RightDivides k F P L := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨Q * OreExtension.C c, (mul_assoc Q _ P).symm⟩
  · rintro ⟨Q, rfl⟩
    refine ⟨Q * OreExtension.C c⁻¹, ?_⟩
    rw [mul_assoc, ← mul_assoc (OreExtension.C c⁻¹), ← OreExtension.C_mul, inv_mul_cancel₀ hc,
      OreExtension.C_one, one_mul]

theorem rightDivides_monicNormalize_iff {P : UniDiffOp k F δ} (hP : P ≠ 0)
    (L : UniDiffOp k F δ) :
    RightDivides k F (monicNormalize k F P) L ↔ RightDivides k F P L :=
  rightDivides_C_mul_iff k F (inv_ne_zero ((opLC_eq_zero_iff k F).not.mpr hP)) P L

theorem opDeg_le_of_rightDivides {P L : UniDiffOp k F δ} (hL : L ≠ 0)
    (h : RightDivides k F P L) : opDeg k F P ≤ opDeg k F L := by
  rcases h with ⟨Q, rfl⟩
  have hQ : Q ≠ 0 := fun h0 ↦ hL (by rw [h0, zero_mul])
  have hP : P ≠ 0 := fun h0 ↦ hL (by rw [h0, mul_zero])
  rw [opDeg_mul k F hQ hP]
  omega

theorem eq_of_isMonicOp_of_rightDivides_of_opDeg_le {P Q : UniDiffOp k F δ}
    (hP : IsMonicOp k F P) (hQ : IsMonicOp k F Q)
    (hdvd : RightDivides k F P Q) (hdeg : opDeg k F Q ≤ opDeg k F P) : P = Q := by
  rcases hdvd with ⟨A, rfl⟩
  have hQne : A * P ≠ 0 := isMonicOp_ne_zero k F hQ
  have hAne : A ≠ 0 := fun h0 ↦ hQne (by rw [h0, zero_mul])
  have hPne : P ≠ 0 := isMonicOp_ne_zero k F hP
  have hAdeg : opDeg k F A = 0 := by
    rw [opDeg_mul k F hAne hPne] at hdeg
    omega
  have hA1 : A = 1 := by
    rw [uniDiffOp_eq_C_of_opDeg_eq_zero k F hAdeg]
    have hlc : opLC k F A = 1 := by
      have := opLC_mul k F A P
      rw [(isMonicOp_iff k F).mp hP, mul_one] at this
      exact this.symm.trans ((isMonicOp_iff k F).mp hQ)
    rw [opLC_eq, hAdeg] at hlc
    rw [hlc, OreExtension.C_one]
  rw [hA1, one_mul]

/-- **Right Euclidean division** in `F⟨∂⟩`: for any `A, B ∈ F⟨∂⟩` with `B ≠ 0`, there exist
unique `Q, R ∈ F⟨∂⟩` with `A = Q * B + R` and `(R = 0 ∨ opDeg R < opDeg B)`. -/
theorem exists_right_div_mod (A : UniDiffOp k F δ) {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    ∃ Q R : UniDiffOp k F δ,
      A = Q * B + R ∧ (R = 0 ∨ opDeg k F R < opDeg k F B) := by
  suffices h : ∀ d : ℕ, ∀ A : UniDiffOp k F δ, opDeg k F A ≤ d →
      ∃ Q R : UniDiffOp k F δ,
        A = Q * B + R ∧ (R = 0 ∨ opDeg k F R < opDeg k F B) from
    h (opDeg k F A) A le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A hAd
    by_cases hlt : A = 0 ∨ opDeg k F A < opDeg k F B
    · exact ⟨0, A, by simp, hlt⟩
    · push Not at hlt
      rcases hlt with ⟨hAne, hge⟩
      let m := opDeg k F A - opDeg k F B
      let c := opLC k F A * (opLC k F B)⁻¹
      let T : UniDiffOp k F δ := OreExtension.C c * OreExtension.X ^ m
      let A' : UniDiffOp k F δ := A - T * B
      have hc_ne : c ≠ 0 :=
        mul_ne_zero ((opLC_eq_zero_iff k F).not.mpr hAne)
          (inv_ne_zero ((opLC_eq_zero_iff k F).not.mpr hB))
      have hT_ne : T ≠ 0 := by
        intro h0
        have h1 := congrArg (fun p ↦ p.coeff m) h0
        dsimp only [T] at h1
        rw [OreExtension.coeff_zero, OreExtension.C_mul_X_pow_eq_monomial,
          OreExtension.coeff_monomial] at h1
        simp [hc_ne] at h1
      have hT_deg : opDeg k F T = m := by
        rw [show T = OreExtension.monomial m c from OreExtension.C_mul_X_pow_eq_monomial c m,
          opDeg_monomial k F m hc_ne]
      have hT_lc : opLC k F T = c := by
        rw [show T = OreExtension.monomial m c from OreExtension.C_mul_X_pow_eq_monomial c m,
          opLC_monomial]
      have hTB_deg : opDeg k F (T * B) = opDeg k F A := by
        rw [opDeg_mul k F hT_ne hB, hT_deg]
        omega
      have hTB_lc : opLC k F (T * B) = opLC k F A := by
        rw [opLC_mul, hT_lc]
        dsimp only [c]
        rw [mul_assoc, inv_mul_cancel₀ ((opLC_eq_zero_iff k F).not.mpr hB), mul_one]
      by_cases hA'0 : A' = 0
      · refine ⟨T, 0, ?_, Or.inl rfl⟩
        rw [add_zero]
        exact sub_eq_zero.mp hA'0
      · have hA'_lt : opDeg k F A' < opDeg k F A := by
          have hle : opDeg k F A' ≤ opDeg k F A := by
            have := opDeg_sub_le k F A (T * B)
            rw [hTB_deg, max_self] at this
            exact this
          have hne : opDeg k F A' ≠ opDeg k F A := by
            intro heq
            have hcoeff : A'.coeff (opDeg k F A) = 0 := by
              dsimp only [A']
              rw [OreExtension.coeff_sub, ← opLC_eq,
                show (T * B).coeff (opDeg k F A) = opLC k F (T * B) by
                  rw [opLC_eq, hTB_deg],
                hTB_lc, sub_self]
            have hlc0 : opLC k F A' = 0 := by
              rw [opLC_eq, heq]; exact hcoeff
            exact hA'0 ((opLC_eq_zero_iff k F).mp hlc0)
          omega
        have hA'_d : opDeg k F A' < d := lt_of_lt_of_le hA'_lt hAd
        obtain ⟨Q', R, hQ'R, hR⟩ := ih (opDeg k F A') hA'_d A' le_rfl
        refine ⟨T + Q', R, ?_, hR⟩
        calc
          A = T * B + A' := by dsimp only [A']; abel
          _ = T * B + (Q' * B + R) := by rw [hQ'R]
          _ = (T + Q') * B + R := by rw [add_mul, add_assoc]

theorem right_div_mod_unique {A B Q₁ R₁ Q₂ R₂ : UniDiffOp k F δ} (hB : B ≠ 0)
    (h1 : A = Q₁ * B + R₁) (hR₁ : R₁ = 0 ∨ opDeg k F R₁ < opDeg k F B)
    (h2 : A = Q₂ * B + R₂) (hR₂ : R₂ = 0 ∨ opDeg k F R₂ < opDeg k F B) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hsub : (Q₁ - Q₂) * B = R₂ - R₁ := by
    rw [sub_mul]
    have heq : Q₁ * B + R₁ = Q₂ * B + R₂ := h1.symm.trans h2
    exact eq_sub_of_add_eq (by
      calc (Q₁ * B - Q₂ * B) + R₁ = (Q₁ * B + R₁) - Q₂ * B := by abel
        _ = (Q₂ * B + R₂) - Q₂ * B := by rw [heq]
        _ = R₂ := by abel)
  have hQ : Q₁ = Q₂ := by
    by_contra hne
    have hQne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg1 : opDeg k F B ≤ opDeg k F ((Q₁ - Q₂) * B) := by
      rw [opDeg_mul k F hQne hB]; omega
    have hdeg2 : opDeg k F (R₂ - R₁) < opDeg k F B := by
      have hle := opDeg_sub_le k F R₂ R₁
      rcases hR₁ with rfl | h1' <;> rcases hR₂ with rfl | h2'
      · rw [sub_self] at hsub
        exact (uniDiffOp_mul_ne_zero k F hQne hB hsub).elim
      · simpa using h2'
      · rw [zero_sub, opDeg_neg]; exact h1'
      · exact lt_of_le_of_lt hle (max_lt h2' h1')
    rw [hsub] at hdeg1
    omega
  subst hQ
  have hR : R₁ = R₂ := by
    rw [sub_self, zero_mul] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  exact ⟨rfl, hR⟩

/-- Right quotient `rightDiv A B` of `A` by a nonzero `B ∈ F⟨∂⟩`. -/
def rightDiv (A B : UniDiffOp k F δ) : UniDiffOp k F δ :=
  @dite _ (B ≠ 0) (Classical.propDecidable _)
    (fun hB ↦ (exists_right_div_mod k F A hB).choose) (fun _ ↦ 0)

/-- Right remainder `rightMod A B` of `A` modulo a nonzero `B ∈ F⟨∂⟩`. -/
def rightMod (A B : UniDiffOp k F δ) : UniDiffOp k F δ :=
  @dite _ (B ≠ 0) (Classical.propDecidable _)
    (fun hB ↦ (exists_right_div_mod k F A hB).choose_spec.choose) (fun _ ↦ A)

theorem rightDiv_add_rightMod (A : UniDiffOp k F δ) {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    rightDiv k F A B * B + rightMod k F A B = A := by
  unfold rightDiv rightMod
  split_ifs
  exact (exists_right_div_mod k F A hB).choose_spec.choose_spec.1.symm

theorem rightMod_spec (A : UniDiffOp k F δ) {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    rightMod k F A B = 0 ∨ opDeg k F (rightMod k F A B) < opDeg k F B := by
  unfold rightMod
  split_ifs
  exact (exists_right_div_mod k F A hB).choose_spec.choose_spec.2

theorem rightMod_eq_of_eq {A B Q R : UniDiffOp k F δ} (hB : B ≠ 0)
    (heq : A = Q * B + R) (hR : R = 0 ∨ opDeg k F R < opDeg k F B) :
    rightMod k F A B = R :=
  (right_div_mod_unique k F hB (rightDiv_add_rightMod k F A hB).symm
    (rightMod_spec k F A hB) heq hR).2

theorem rightMod_eq_zero_iff_rightDivides (A : UniDiffOp k F δ) {B : UniDiffOp k F δ}
    (hB : B ≠ 0) :
    rightMod k F A B = 0 ↔ RightDivides k F B A := by
  constructor
  · intro h0
    refine ⟨rightDiv k F A B, ?_⟩
    have := rightDiv_add_rightMod k F A hB
    rw [h0, add_zero] at this
    exact this.symm
  · rintro ⟨Q, rfl⟩
    exact rightMod_eq_of_eq k F hB (by rw [add_zero]) (Or.inl rfl)

theorem rightMod_add (A₁ A₂ : UniDiffOp k F δ) {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    rightMod k F (A₁ + A₂) B = rightMod k F A₁ B + rightMod k F A₂ B := by
  refine rightMod_eq_of_eq k F hB (Q := rightDiv k F A₁ B + rightDiv k F A₂ B) ?_ ?_
  · rw [add_mul]
    have h1 := rightDiv_add_rightMod k F A₁ hB
    have h2 := rightDiv_add_rightMod k F A₂ hB
    calc A₁ + A₂ = (rightDiv k F A₁ B * B + rightMod k F A₁ B) +
          (rightDiv k F A₂ B * B + rightMod k F A₂ B) := by rw [h1, h2]
      _ = _ := by abel
  · rcases rightMod_spec k F A₁ hB with h1 | h1 <;> rcases rightMod_spec k F A₂ hB with h2 | h2
    · left; rw [h1, h2, add_zero]
    · right; rw [h1, zero_add]; exact h2
    · right; rw [h2, add_zero]; exact h1
    · right; exact lt_of_le_of_lt (opDeg_add_le k F _ _) (max_lt h1 h2)

theorem rightMod_C_mul (c : F) (A : UniDiffOp k F δ) {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    rightMod k F (OreExtension.C c * A) B = OreExtension.C c * rightMod k F A B := by
  refine rightMod_eq_of_eq k F hB (Q := OreExtension.C c * rightDiv k F A B) ?_ ?_
  · rw [mul_assoc, ← mul_add, rightDiv_add_rightMod k F A hB]
  · by_cases hc : c = 0
    · left; simp [hc]
    · rcases rightMod_spec k F A hB with h0 | hlt
      · left; rw [h0, mul_zero]
      · right
        exact lt_of_le_of_lt (opDeg_mul_le k F _ _)
          (by rw [opDeg_C, zero_add]; exact hlt)

theorem rightMod_self_of_lt {R B : UniDiffOp k F δ} (hB : B ≠ 0)
    (hR : R = 0 ∨ opDeg k F R < opDeg k F B) : rightMod k F R B = R :=
  rightMod_eq_of_eq k F hB (Q := 0) (by simp) hR

/-- `F`-linear remainder-coordinate map `F⟨∂⟩ →ₗ[F] (Fin (opDeg k F B) → F)`. -/
def remVec {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    UniDiffOp k F δ →ₗ[F] (Fin (opDeg k F B) → F) where
  toFun A i := (rightMod k F A B).coeff i.val
  map_add' A₁ A₂ := by
    funext i
    simp [rightMod_add k F A₁ A₂ hB, OreExtension.coeff_add]
  map_smul' c A := by
    funext i
    simp only [OreExtension.smul_eq_C_mul, rightMod_C_mul k F c A hB, OreExtension.coeff_C_mul,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-- Construct an operator of degree `< d` from its coefficient vector `v : Fin d → F`. -/
def ofVec (d : ℕ) : (Fin d → F) →ₗ[F] UniDiffOp k F δ where
  toFun v := ∑ i : Fin d, OreExtension.C (v i) * OreExtension.X ^ i.val
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, OreExtension.C_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, OreExtension.smul_eq_C_mul]

theorem coeff_ofVec (d : ℕ) (v : Fin d → F) (m : ℕ) :
    (ofVec k F (δ := δ) d v).coeff m = if h : m < d then v ⟨m, h⟩ else 0 := by
  unfold ofVec
  simp only [LinearMap.coe_mk, AddHom.coe_mk, OreExtension.finsetSum_coeff]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (OreExtension.C (σ := AlgHom.id k F) (δ := derivToSigma k F δ) (v i) *
        OreExtension.X ^ i.val).coeff m = if i.val = m then v i else 0 := by
    intro i _
    rw [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ hi
      have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.val ≠ m := fun h ↦ hm (h ▸ i.isLt)
    simp [hne]

theorem opDeg_ofVec_lt {d : ℕ} (v : Fin d → F) (hv : ofVec k F (δ := δ) d v ≠ 0) :
    opDeg k F (ofVec k F (δ := δ) d v) < d := by
  by_contra hge
  have hle : d ≤ opDeg k F (ofVec k F (δ := δ) d v) := by omega
  have hlc : opLC k F (ofVec k F (δ := δ) d v) = 0 := by
    rw [opLC_eq, coeff_ofVec]
    have hnot : ¬ opDeg k F (ofVec k F (δ := δ) d v) < d := by omega
    simp [hnot]
  exact hv ((opLC_eq_zero_iff k F).mp hlc)

theorem ofVec_injective (d : ℕ) : Function.Injective (ofVec k F (δ := δ) d) := by
  intro v₁ v₂ h
  funext i
  have hc := congrArg (fun P ↦ P.coeff i.val) h
  simp only [coeff_ofVec, i.isLt, ↓reduceDIte] at hc
  exact hc

theorem ofVec_remVec_eq_rightMod (A : UniDiffOp k F δ) {B : UniDiffOp k F δ} (hB : B ≠ 0) :
    ofVec k F (δ := δ) (opDeg k F B) (remVec k F hB A) = rightMod k F A B := by
  apply OreExtension.ext
  intro m
  rw [coeff_ofVec]
  split_ifs with hm
  · rfl
  · rcases rightMod_spec k F A hB with h0 | hlt
    · rw [h0, OreExtension.coeff_zero]
    · exact (coeff_eq_zero_of_opDeg_lt k F (by omega)).symm

theorem remVec_ofVec {B : UniDiffOp k F δ} (hB : B ≠ 0) (v : Fin (opDeg k F B) → F) :
    remVec k F hB (ofVec k F (δ := δ) (opDeg k F B) v) = v := by
  funext i
  change (rightMod k F (ofVec k F (δ := δ) (opDeg k F B) v) B).coeff i.val = v i
  have hspec : ofVec k F (δ := δ) (opDeg k F B) v = 0 ∨
      opDeg k F (ofVec k F (δ := δ) (opDeg k F B) v) < opDeg k F B := by
    by_cases hv : ofVec k F (δ := δ) (opDeg k F B) v = 0
    · exact Or.inl hv
    · exact Or.inr (opDeg_ofVec_lt k F v hv)
  rw [rightMod_self_of_lt k F hB hspec, coeff_ofVec]
  simp [i.isLt]

theorem remVec_eq_zero_iff {A B : UniDiffOp k F δ} (hB : B ≠ 0) :
    remVec k F hB A = 0 ↔ RightDivides k F B A := by
  rw [← rightMod_eq_zero_iff_rightDivides k F A hB]
  constructor
  · intro h0
    rw [← ofVec_remVec_eq_rightMod k F A hB, h0, map_zero]
  · intro h0
    funext i
    change (rightMod k F A B).coeff i.val = 0
    rw [h0, OreExtension.coeff_zero]

/-- Characterization of the greatest common right-hand divisor `G = gcrd(P, Q)`. -/
def IsGcrd (P Q G : UniDiffOp k F δ) : Prop :=
  IsMonicOp k F G ∧ RightDivides k F G P ∧ RightDivides k F G Q ∧
    ∀ D : UniDiffOp k F δ, RightDivides k F D P → RightDivides k F D Q → RightDivides k F D G

theorem isGcrd_iff {P Q G : UniDiffOp k F δ} :
    IsGcrd k F P Q G ↔
      IsMonicOp k F G ∧ RightDivides k F G P ∧ RightDivides k F G Q ∧
        ∀ D : UniDiffOp k F δ,
          RightDivides k F D P → RightDivides k F D Q → RightDivides k F D G := by rfl

/-- Existence of `gcrd(P, Q)` together with the Bézout identity `G = A * P + B * Q`. -/
theorem exists_gcrd_bezout {P Q : UniDiffOp k F δ} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    ∃ G : UniDiffOp k F δ, IsGcrd k F P Q G ∧
      ∃ A B : UniDiffOp k F δ, G = A * P + B * Q := by
  classical
  let S : Set ℕ :=
    { d | ∃ A B : UniDiffOp k F δ, A * P + B * Q ≠ 0 ∧ opDeg k F (A * P + B * Q) = d }
  have hSne : S.Nonempty := by
    rcases hPQ with hP | hQ
    · exact ⟨opDeg k F P, 1, 0, by simpa using hP, by simp⟩
    · exact ⟨opDeg k F Q, 0, 1, by simpa using hQ, by simp⟩
  let dMin := Nat.find hSne
  have hdMin : dMin ∈ S := Nat.find_spec hSne
  obtain ⟨A₀, B₀, hG₀_ne, hG₀_deg⟩ := hdMin
  let G₀ := A₀ * P + B₀ * Q
  let c := (opLC k F G₀)⁻¹
  let G := monicNormalize k F G₀
  have hG_monic : IsMonicOp k F G := monicNormalize_isMonicOp k F hG₀_ne
  have hG_ne : G ≠ 0 := monicNormalize_ne_zero k F hG₀_ne
  have hG_deg : opDeg k F G = dMin := (monicNormalize_opDeg k F hG₀_ne).trans hG₀_deg
  have hG_bez : G = (OreExtension.C c * A₀) * P + (OreExtension.C c * B₀) * Q := by
    dsimp only [G, monicNormalize, c, G₀]
    rw [mul_add, mul_assoc, mul_assoc]
  have hdvd_of_comb : ∀ X : UniDiffOp k F δ,
      (∃ U V, X = U * P + V * Q) → RightDivides k F G X := by
    rintro X ⟨U, V, rfl⟩
    rw [← rightMod_eq_zero_iff_rightDivides k F _ hG_ne]
    by_contra hRne
    have hRlt : opDeg k F (rightMod k F (U * P + V * Q) G) < dMin := by
      rcases rightMod_spec k F (U * P + V * Q) hG_ne with h0 | hlt
      · exact (hRne h0).elim
      · rwa [hG_deg] at hlt
    have hRmem : opDeg k F (rightMod k F (U * P + V * Q) G) ∈ S := by
      let q := rightDiv k F (U * P + V * Q) G
      have hReq : rightMod k F (U * P + V * Q) G =
          (U - q * (OreExtension.C c * A₀)) * P + (V - q * (OreExtension.C c * B₀)) * Q := by
        have h1 := rightDiv_add_rightMod k F (U * P + V * Q) hG_ne
        have h2 : rightMod k F (U * P + V * Q) G = (U * P + V * Q) - q * G :=
          eq_sub_of_add_eq' h1
        rw [h2, hG_bez, mul_add, sub_mul, sub_mul, ← mul_assoc q (OreExtension.C c * A₀) P,
          ← mul_assoc q (OreExtension.C c * B₀) Q]
        abel
      refine ⟨U - q * (OreExtension.C c * A₀), V - q * (OreExtension.C c * B₀), ?_, ?_⟩
      · rwa [← hReq]
      · rw [← hReq]
    exact Nat.find_min hSne hRlt hRmem
  refine ⟨G, ⟨hG_monic, hdvd_of_comb P ⟨1, 0, by simp⟩, hdvd_of_comb Q ⟨0, 1, by simp⟩,
    fun D hDP hDQ ↦ ?_⟩, OreExtension.C c * A₀, OreExtension.C c * B₀, hG_bez⟩
  rw [hG_bez]
  exact rightDivides_add k F (rightDivides_trans k F hDP (rightDivides_mul_left k F P _))
    (rightDivides_trans k F hDQ (rightDivides_mul_left k F Q _))

theorem isGcrd_unique {P Q G₁ G₂ : UniDiffOp k F δ}
    (h1 : IsGcrd k F P Q G₁) (h2 : IsGcrd k F P Q G₂) : G₁ = G₂ := by
  have hdvd12 : RightDivides k F G₁ G₂ := h2.2.2.2 G₁ h1.2.1 h1.2.2.1
  have hdvd21 : RightDivides k F G₂ G₁ := h1.2.2.2 G₂ h2.2.1 h2.2.2.1
  have hle : opDeg k F G₂ ≤ opDeg k F G₁ :=
    opDeg_le_of_rightDivides k F (isMonicOp_ne_zero k F h1.1) hdvd21
  exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F h1.1 h2.1 hdvd12 hle

/-- The greatest common right-hand divisor `gcrd(P, Q)` in `F⟨∂⟩`. -/
def gcrd (P Q : UniDiffOp k F δ) : UniDiffOp k F δ :=
  @dite _ (P ≠ 0 ∨ Q ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (exists_gcrd_bezout k F h).choose) (fun _ ↦ 0)

theorem gcrd_spec {P Q : UniDiffOp k F δ} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    IsGcrd k F P Q (gcrd k F P Q) := by
  unfold gcrd
  split_ifs
  exact (exists_gcrd_bezout k F hPQ).choose_spec.1

theorem exists_bezout_gcrd {P Q : UniDiffOp k F δ} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    ∃ A B : UniDiffOp k F δ, gcrd k F P Q = A * P + B * Q := by
  unfold gcrd
  split_ifs
  exact (exists_gcrd_bezout k F hPQ).choose_spec.2

theorem gcrd_eq_of_isGcrd {P Q G : UniDiffOp k F δ} (hPQ : P ≠ 0 ∨ Q ≠ 0)
    (hG : IsGcrd k F P Q G) : gcrd k F P Q = G :=
  isGcrd_unique k F (gcrd_spec k F hPQ) hG

theorem gcrd_comm (P Q : UniDiffOp k F δ) : gcrd k F P Q = gcrd k F Q P := by
  by_cases h : P ≠ 0 ∨ Q ≠ 0
  · have h' : Q ≠ 0 ∨ P ≠ 0 := h.symm
    have hG := gcrd_spec k F h'
    exact gcrd_eq_of_isGcrd k F h ⟨hG.1, hG.2.2.1, hG.2.1, fun D hDP hDQ ↦ hG.2.2.2 D hDQ hDP⟩
  · push Not at h
    rcases h with ⟨rfl, rfl⟩
    rfl

theorem gcrd_eq_one_iff {P Q : UniDiffOp k F δ} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    gcrd k F P Q = 1 ↔ ∃ A B : UniDiffOp k F δ, A * P + B * Q = 1 := by
  constructor
  · intro h1
    obtain ⟨A, B, hAB⟩ := exists_bezout_gcrd k F hPQ
    exact ⟨A, B, hAB.symm.trans h1⟩
  · rintro ⟨A, B, hAB⟩
    refine gcrd_eq_of_isGcrd k F hPQ ⟨isMonicOp_one k F, rightDivides_one k F P,
      rightDivides_one k F Q, fun D hDP hDQ ↦ ?_⟩
    rw [← hAB]
    exact rightDivides_add k F (rightDivides_trans k F hDP (rightDivides_mul_left k F P A))
      (rightDivides_trans k F hDQ (rightDivides_mul_left k F Q B))

theorem gcrd_one_left (P : UniDiffOp k F δ) : gcrd k F 1 P = 1 :=
  (gcrd_eq_one_iff k F (Or.inl one_ne_zero)).mpr ⟨1, 0, by simp⟩

theorem gcrd_one_right (P : UniDiffOp k F δ) : gcrd k F P 1 = 1 := by
  rw [gcrd_comm]; exact gcrd_one_left k F P

/-- Characterization of the least common left-hand multiple `M = lclm(P, Q)`. -/
def IsLclm (P Q M : UniDiffOp k F δ) : Prop :=
  IsMonicOp k F M ∧ RightDivides k F P M ∧ RightDivides k F Q M ∧
    ∀ L : UniDiffOp k F δ, RightDivides k F P L → RightDivides k F Q L → RightDivides k F M L

theorem isLclm_iff {P Q M : UniDiffOp k F δ} :
    IsLclm k F P Q M ↔
      IsMonicOp k F M ∧ RightDivides k F P M ∧ RightDivides k F Q M ∧
        ∀ L : UniDiffOp k F δ,
          RightDivides k F P L → RightDivides k F Q L → RightDivides k F M L := by rfl

/-- Existence of `lclm(P, Q)` for nonzero `P, Q ∈ F⟨∂⟩`. -/
theorem exists_lclm {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ M : UniDiffOp k F δ, IsLclm k F P Q M := by
  classical
  let d := opDeg k F P + opDeg k F Q
  let Θ : (Fin (d + 1) → F) →ₗ[F] (Fin (opDeg k F P) → F) × (Fin (opDeg k F Q) → F) :=
    LinearMap.prod ((remVec k F hP).comp (ofVec k F (δ := δ) (d + 1)))
      ((remVec k F hQ).comp (ofVec k F (δ := δ) (d + 1)))
  have hlt : Module.finrank F ((Fin (opDeg k F P) → F) × (Fin (opDeg k F Q) → F)) <
      Module.finrank F (Fin (d + 1) → F) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  have hker_ne : LinearMap.ker Θ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Θ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hM₀_ne : ofVec k F (δ := δ) (d + 1) v ≠ 0 := fun h0 ↦
    hv_ne (ofVec_injective k F (d + 1) (h0.trans (map_zero _).symm))
  have hM₀_P : RightDivides k F P (ofVec k F (δ := δ) (d + 1) v) := by
    rw [← remVec_eq_zero_iff k F hP]
    exact congrArg Prod.fst hv_ker
  have hM₀_Q : RightDivides k F Q (ofVec k F (δ := δ) (d + 1) v) := by
    rw [← remVec_eq_zero_iff k F hQ]
    exact congrArg Prod.snd hv_ker
  let S : Set ℕ := { m | ∃ L : UniDiffOp k F δ,
    L ≠ 0 ∧ RightDivides k F P L ∧ RightDivides k F Q L ∧ opDeg k F L = m }
  have hSne : S.Nonempty := ⟨_, _, hM₀_ne, hM₀_P, hM₀_Q, rfl⟩
  let mMin := Nat.find hSne
  obtain ⟨M₀, hM₀ne, hM₀P, hM₀Q, hM₀deg⟩ := Nat.find_spec hSne
  let M := monicNormalize k F M₀
  have hM_monic : IsMonicOp k F M := monicNormalize_isMonicOp k F hM₀ne
  have hM_ne : M ≠ 0 := monicNormalize_ne_zero k F hM₀ne
  have hM_deg : opDeg k F M = mMin := (monicNormalize_opDeg k F hM₀ne).trans hM₀deg
  have hM_P : RightDivides k F P M :=
    rightDivides_trans k F hM₀P (rightDivides_mul_left k F M₀ _)
  have hM_Q : RightDivides k F Q M :=
    rightDivides_trans k F hM₀Q (rightDivides_mul_left k F M₀ _)
  refine ⟨M, hM_monic, hM_P, hM_Q, fun L hLP hLQ ↦ ?_⟩
  rw [← rightMod_eq_zero_iff_rightDivides k F L hM_ne]
  by_contra hRne
  have hRlt : opDeg k F (rightMod k F L M) < mMin := by
    rcases rightMod_spec k F L hM_ne with h0 | hlt'
    · exact (hRne h0).elim
    · rwa [hM_deg] at hlt'
  have hReq : rightMod k F L M = L - rightDiv k F L M * M :=
    eq_sub_of_add_eq' (rightDiv_add_rightMod k F L hM_ne)
  have hRP : RightDivides k F P (rightMod k F L M) := by
    rw [hReq]
    exact rightDivides_sub k F hLP (rightDivides_trans k F hM_P (rightDivides_mul_left k F M _))
  have hRQ : RightDivides k F Q (rightMod k F L M) := by
    rw [hReq]
    exact rightDivides_sub k F hLQ (rightDivides_trans k F hM_Q (rightDivides_mul_left k F M _))
  exact Nat.find_min hSne hRlt ⟨rightMod k F L M, hRne, hRP, hRQ, rfl⟩

theorem isLclm_unique {P Q M₁ M₂ : UniDiffOp k F δ}
    (h1 : IsLclm k F P Q M₁) (h2 : IsLclm k F P Q M₂) : M₁ = M₂ := by
  have hdvd12 : RightDivides k F M₁ M₂ := h1.2.2.2 M₂ h2.2.1 h2.2.2.1
  have hdvd21 : RightDivides k F M₂ M₁ := h2.2.2.2 M₁ h1.2.1 h1.2.2.1
  have hle : opDeg k F M₂ ≤ opDeg k F M₁ :=
    opDeg_le_of_rightDivides k F (isMonicOp_ne_zero k F h1.1) hdvd21
  exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F h1.1 h2.1 hdvd12 hle

/-- The least common left-hand multiple `lclm(P, Q)` in `F⟨∂⟩`. -/
def lclm (P Q : UniDiffOp k F δ) : UniDiffOp k F δ :=
  @dite _ (P ≠ 0 ∧ Q ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (exists_lclm k F h.1 h.2).choose) (fun _ ↦ 0)

theorem lclm_zero_left (Q : UniDiffOp k F δ) : lclm k F 0 Q = 0 := by
  unfold lclm
  split_ifs with h
  · exact (h.1 rfl).elim
  · rfl

theorem lclm_spec {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    IsLclm k F P Q (lclm k F P Q) := by
  unfold lclm
  split_ifs with h
  · exact (exists_lclm k F hP hQ).choose_spec
  · exact (h ⟨hP, hQ⟩).elim

theorem lclm_ne_zero {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    lclm k F P Q ≠ 0 :=
  isMonicOp_ne_zero k F (lclm_spec k F hP hQ).1

theorem lclm_eq_of_isLclm {P Q M : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hM : IsLclm k F P Q M) : lclm k F P Q = M :=
  isLclm_unique k F (lclm_spec k F hP hQ) hM

theorem lclm_comm (P Q : UniDiffOp k F δ) : lclm k F P Q = lclm k F Q P := by
  by_cases h : P ≠ 0 ∧ Q ≠ 0
  · have hM := lclm_spec k F h.2 h.1
    exact lclm_eq_of_isLclm k F h.1 h.2
      ⟨hM.1, hM.2.2.1, hM.2.1, fun L hLP hLQ ↦ hM.2.2.2 L hLQ hLP⟩
  · have h' : ¬ (Q ≠ 0 ∧ P ≠ 0) := fun h1 ↦ h ⟨h1.2, h1.1⟩
    unfold lclm
    split_ifs
    rfl

theorem lclm_assoc {P Q R : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) :
    lclm k F (lclm k F P Q) R = lclm k F P (lclm k F Q R) := by
  have hPQ := lclm_spec k F hP hQ
  have hQR := lclm_spec k F hQ hR
  refine lclm_eq_of_isLclm k F (lclm_ne_zero k F hP hQ) hR ?_
  have hR' := lclm_spec k F hP (lclm_ne_zero k F hQ hR)
  refine ⟨hR'.1, hPQ.2.2.2 _ hR'.2.1 (rightDivides_trans k F hQR.2.1 hR'.2.2.1),
    rightDivides_trans k F hQR.2.2.1 hR'.2.2.1, fun L hLPQ hLR ↦ ?_⟩
  exact hR'.2.2.2 L (rightDivides_trans k F hPQ.2.1 hLPQ)
    (hQR.2.2.2 L (rightDivides_trans k F hPQ.2.2.1 hLPQ) hLR)

theorem lclm_one_left {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    lclm k F 1 P = monicNormalize k F P := by
  refine lclm_eq_of_isLclm k F one_ne_zero hP ⟨monicNormalize_isMonicOp k F hP,
    rightDivides_one k F _, rightDivides_mul_left k F P _, fun L _ hPL ↦ ?_⟩
  exact (rightDivides_monicNormalize_iff k F hP L).mpr hPL

theorem lclm_one_right {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    lclm k F P 1 = monicNormalize k F P := by
  rw [lclm_comm]; exact lclm_one_left k F hP

/-- Exact order formula in `F⟨∂⟩`:
`ord(lclm(P, Q)) + ord(gcrd(P, Q)) = ord(P) + ord(Q)` (`main.tex:634, 646, 766`). -/
theorem lclm_opDeg_add_gcrd_opDeg {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    opDeg k F (lclm k F P Q) + opDeg k F (gcrd k F P Q) = opDeg k F P + opDeg k F Q := by
  let M := lclm k F P Q
  let G := gcrd k F P Q
  have hM := lclm_spec k F hP hQ
  have hG := gcrd_spec k F (P := P) (Q := Q) (Or.inl hP)
  have hMne : M ≠ 0 := isMonicOp_ne_zero k F hM.1
  have hGne : G ≠ 0 := isMonicOp_ne_zero k F hG.1
  let π : (Fin (opDeg k F M) → F) →ₗ[F]
      (Fin (opDeg k F P) → F) × (Fin (opDeg k F Q) → F) :=
    LinearMap.prod ((remVec k F hP).comp (ofVec k F (δ := δ) (opDeg k F M)))
      ((remVec k F hQ).comp (ofVec k F (δ := δ) (opDeg k F M)))
  let ψ : (Fin (opDeg k F P) → F) × (Fin (opDeg k F Q) → F) →ₗ[F]
      (Fin (opDeg k F G) → F) :=
    ((remVec k F hGne).comp (ofVec k F (δ := δ) (opDeg k F P))).comp (LinearMap.fst F _ _) -
      ((remVec k F hGne).comp (ofVec k F (δ := δ) (opDeg k F Q))).comp (LinearMap.snd F _ _)
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hL_P : RightDivides k F P (ofVec k F (δ := δ) (opDeg k F M) v) :=
      (remVec_eq_zero_iff k F hP).mp (congrArg Prod.fst hv)
    have hL_Q : RightDivides k F Q (ofVec k F (δ := δ) (opDeg k F M) v) :=
      (remVec_eq_zero_iff k F hQ).mp (congrArg Prod.snd hv)
    have hL_M : RightDivides k F M (ofVec k F (δ := δ) (opDeg k F M) v) := hM.2.2.2 _ hL_P hL_Q
    have hL0 : ofVec k F (δ := δ) (opDeg k F M) v = 0 := by
      by_contra hne
      have h1 := opDeg_le_of_rightDivides k F hne hL_M
      have h2 := opDeg_ofVec_lt k F v hne
      omega
    exact ofVec_injective k F (opDeg k F M) (hL0.trans (map_zero _).symm)
  have hψ_surj : Function.Surjective ψ := by
    intro w
    let u := ofVec k F (δ := δ) (opDeg k F G) w
    refine ⟨(remVec k F hP u, 0), ?_⟩
    simp only [ψ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_zero, sub_zero]
    rw [ofVec_remVec_eq_rightMod k F u hP]
    have hdiff : rightMod k F u P - u = -(rightDiv k F u P * P) := by
      have := rightDiv_add_rightMod k F u hP
      exact eq_neg_of_add_eq_zero_left (by
        calc rightMod k F u P - u + rightDiv k F u P * P
            = (rightDiv k F u P * P + rightMod k F u P) - u := by abel
          _ = u - u := by rw [this]
          _ = 0 := sub_self u)
    have hGdvd : RightDivides k F G (rightMod k F u P - u) := by
      rw [hdiff]
      rcases hG.2.1 with ⟨C₁, hC₁⟩
      exact ⟨-(rightDiv k F u P * C₁), by rw [neg_mul, mul_assoc, ← hC₁]⟩
    have hrem : remVec k F hGne (rightMod k F u P) = remVec k F hGne u := by
      apply sub_eq_zero.mp
      rw [← map_sub, remVec_eq_zero_iff k F hGne]
      exact hGdvd
    rw [hrem]
    exact remVec_ofVec k F hGne w
  have hrange_eq_ker : LinearMap.range π = LinearMap.ker ψ := by
    ext ⟨r₁, r₂⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ψ, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
    constructor
    · rintro ⟨v, hv⟩
      have h1 : r₁ = remVec k F hP (ofVec k F (δ := δ) (opDeg k F M) v) :=
        (congrArg Prod.fst hv).symm
      have h2 : r₂ = remVec k F hQ (ofVec k F (δ := δ) (opDeg k F M) v) :=
        (congrArg Prod.snd hv).symm
      rw [h1, h2, ofVec_remVec_eq_rightMod k F _ hP, ofVec_remVec_eq_rightMod k F _ hQ]
      apply sub_eq_zero.mp
      rw [← map_sub, remVec_eq_zero_iff k F hGne]
      let L := ofVec k F (δ := δ) (opDeg k F M) v
      have heq : rightMod k F L P - rightMod k F L Q =
          rightDiv k F L Q * Q - rightDiv k F L P * P := by
        have hLP := rightDiv_add_rightMod k F L hP
        have hLQ := rightDiv_add_rightMod k F L hQ
        have h3 : rightDiv k F L P * P + rightMod k F L P =
            rightDiv k F L Q * Q + rightMod k F L Q := hLP.trans hLQ.symm
        calc rightMod k F L P - rightMod k F L Q
            = (rightDiv k F L P * P + rightMod k F L P) - rightDiv k F L P * P -
                rightMod k F L Q := by abel
          _ = (rightDiv k F L Q * Q + rightMod k F L Q) - rightDiv k F L P * P -
                rightMod k F L Q := by rw [h3]
          _ = rightDiv k F L Q * Q - rightDiv k F L P * P := by abel
      rw [heq]
      exact rightDivides_sub k F
        (rightDivides_trans k F hG.2.2.1 (rightDivides_mul_left k F Q _))
        (rightDivides_trans k F hG.2.1 (rightDivides_mul_left k F P _))
    · intro hker
      let R₁ := ofVec k F (δ := δ) (opDeg k F P) r₁
      let R₂ := ofVec k F (δ := δ) (opDeg k F Q) r₂
      have hGdvd : RightDivides k F G (R₁ - R₂) := by
        rw [← remVec_eq_zero_iff k F hGne, map_sub, sub_eq_zero]
        exact hker
      rcases hGdvd with ⟨C₀, hC₀⟩
      obtain ⟨A, B, hAB⟩ := exists_bezout_gcrd k F (P := P) (Q := Q) (Or.inl hP)
      let L₀ := R₁ - (C₀ * A) * P
      have hL₀_Q : L₀ = R₂ + (C₀ * B) * Q := by
        have h1 : R₁ - R₂ = (C₀ * A) * P + (C₀ * B) * Q := by
          rw [hC₀]
          dsimp only [G]
          rw [hAB, mul_add, mul_assoc, mul_assoc]
        dsimp only [L₀]
        calc R₁ - (C₀ * A) * P = (R₁ - R₂) + R₂ - (C₀ * A) * P := by abel
          _ = ((C₀ * A) * P + (C₀ * B) * Q) + R₂ - (C₀ * A) * P := by rw [h1]
          _ = R₂ + (C₀ * B) * Q := by abel
      refine ⟨remVec k F hMne L₀, Prod.ext ?_ ?_⟩
      · change remVec k F hP (ofVec k F (δ := δ) (opDeg k F M) (remVec k F hMne L₀)) = r₁
        rw [ofVec_remVec_eq_rightMod k F L₀ hMne]
        have hrem_eq : remVec k F hP (rightMod k F L₀ M) = remVec k F hP R₁ := by
          apply sub_eq_zero.mp
          rw [← map_sub, remVec_eq_zero_iff k F hP]
          have h1 : rightMod k F L₀ M - R₁ = -(rightDiv k F L₀ M * M) - (C₀ * A) * P := by
            have hM_eq := rightDiv_add_rightMod k F L₀ hMne
            calc rightMod k F L₀ M - R₁
                = (rightDiv k F L₀ M * M + rightMod k F L₀ M) -
                    rightDiv k F L₀ M * M - R₁ := by abel
              _ = L₀ - rightDiv k F L₀ M * M - R₁ := by rw [hM_eq]
              _ = (R₁ - (C₀ * A) * P) - rightDiv k F L₀ M * M - R₁ := rfl
              _ = -(rightDiv k F L₀ M * M) - (C₀ * A) * P := by abel
          rw [h1]
          exact rightDivides_sub k F
            (by
              rcases rightDivides_trans k F hM.2.1 (rightDivides_mul_left k F M (rightDiv k F L₀ M))
                with ⟨D₁, hD₁⟩
              exact ⟨-D₁, by rw [neg_mul, ← hD₁]⟩)
            (rightDivides_mul_left k F P _)
        rw [hrem_eq]
        exact remVec_ofVec k F hP r₁
      · change remVec k F hQ (ofVec k F (δ := δ) (opDeg k F M) (remVec k F hMne L₀)) = r₂
        rw [ofVec_remVec_eq_rightMod k F L₀ hMne]
        have hrem_eq : remVec k F hQ (rightMod k F L₀ M) = remVec k F hQ R₂ := by
          apply sub_eq_zero.mp
          rw [← map_sub, remVec_eq_zero_iff k F hQ]
          have h1 : rightMod k F L₀ M - R₂ = -(rightDiv k F L₀ M * M) + (C₀ * B) * Q := by
            have hM_eq := rightDiv_add_rightMod k F L₀ hMne
            calc rightMod k F L₀ M - R₂
                = (rightDiv k F L₀ M * M + rightMod k F L₀ M) -
                    rightDiv k F L₀ M * M - R₂ := by abel
              _ = L₀ - rightDiv k F L₀ M * M - R₂ := by rw [hM_eq]
              _ = (R₂ + (C₀ * B) * Q) - rightDiv k F L₀ M * M - R₂ := by rw [hL₀_Q]
              _ = -(rightDiv k F L₀ M * M) + (C₀ * B) * Q := by abel
          rw [h1]
          exact rightDivides_add k F
            (by
              rcases rightDivides_trans k F hM.2.2.1
                (rightDivides_mul_left k F M (rightDiv k F L₀ M)) with ⟨D₁, hD₁⟩
              exact ⟨-D₁, by rw [neg_mul, ← hD₁]⟩)
            (rightDivides_mul_left k F Q _)
        rw [hrem_eq]
        exact remVec_ofVec k F hQ r₂
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, ← hrange_eq_ker,
    LinearMap.finrank_range_of_inj hπ_inj, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hrn
  dsimp only [M, G] at hrn
  omega

/-- Finite-set least common left-hand multiple `lclmFinset S` of a finite set `S` of operators. -/
def lclmFinset (S : Finset (UniDiffOp k F δ)) : UniDiffOp k F δ :=
  S.toList.foldr (lclm k F) 1

theorem lclmFinset_empty : lclmFinset k F (∅ : Finset (UniDiffOp k F δ)) = 1 := by
  simp [lclmFinset]

private lemma lclmList_spec (l : List (UniDiffOp k F δ)) (hl : ∀ P ∈ l, P ≠ 0) :
    IsMonicOp k F (l.foldr (lclm k F) 1) ∧
      (∀ P ∈ l, RightDivides k F P (l.foldr (lclm k F) 1)) ∧
      (∀ L : UniDiffOp k F δ, (∀ P ∈ l, RightDivides k F P L) →
        RightDivides k F (l.foldr (lclm k F) 1) L) := by
  induction l with
  | nil =>
    exact ⟨isMonicOp_one k F, fun _ h ↦ (List.not_mem_nil h).elim,
      fun L _ ↦ rightDivides_one k F L⟩
  | cons a l ih =>
    have ha : a ≠ 0 := hl a (List.mem_cons_self ..)
    have hl' : ∀ P ∈ l, P ≠ 0 := fun P hP ↦ hl P (List.mem_cons_of_mem a hP)
    obtain ⟨hmon, hdvd, hmin⟩ := ih hl'
    have hrec_ne : l.foldr (lclm k F) 1 ≠ 0 := isMonicOp_ne_zero k F hmon
    have hL := lclm_spec k F ha hrec_ne
    refine ⟨hL.1, ?_, ?_⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPl
      · exact hL.2.1
      · exact rightDivides_trans k F (hdvd P hPl) hL.2.2.1
    · intro L hPL
      exact hL.2.2.2 L (hPL a (List.mem_cons_self ..))
        (hmin L fun P hPl ↦ hPL P (List.mem_cons_of_mem a hPl))

theorem lclmFinset_isMonicOp {S : Finset (UniDiffOp k F δ)} (hS : ∀ P ∈ S, P ≠ 0) :
    IsMonicOp k F (lclmFinset k F S) :=
  (lclmList_spec k F S.toList (fun P hP ↦ hS P (Finset.mem_toList.mp hP))).1

theorem lclmFinset_ne_zero {S : Finset (UniDiffOp k F δ)} (hS : ∀ P ∈ S, P ≠ 0) :
    lclmFinset k F S ≠ 0 :=
  isMonicOp_ne_zero k F (lclmFinset_isMonicOp k F hS)

theorem rightDivides_lclmFinset {S : Finset (UniDiffOp k F δ)} (hS : ∀ P ∈ S, P ≠ 0)
    {P : UniDiffOp k F δ} (hP : P ∈ S) :
    RightDivides k F P (lclmFinset k F S) :=
  (lclmList_spec k F S.toList (fun Q hQ ↦ hS Q (Finset.mem_toList.mp hQ))).2.1 P
    (Finset.mem_toList.mpr hP)

theorem lclmFinset_rightDivides {S : Finset (UniDiffOp k F δ)} (hS : ∀ P ∈ S, P ≠ 0)
    {L : UniDiffOp k F δ} (hL : ∀ P ∈ S, RightDivides k F P L) :
    RightDivides k F (lclmFinset k F S) L :=
  (lclmList_spec k F S.toList (fun Q hQ ↦ hS Q (Finset.mem_toList.mp hQ))).2.2 L
    (fun P hP ↦ hL P (Finset.mem_toList.mp hP))

/-- **General Coefficient-Descent Lemma** (unifying `LM:samecoefficients` and
`cor:semisplitoperators`, `main.tex:552-563`):
If `S : Subring F` is closed under `δ`, `Q₂ ∈ F⟨∂⟩` is monic with all coefficients in `S`, and
`P = Q₁ * Q₂`, then all coefficients of `P` lie in `S` iff all coefficients of `Q₁` lie in `S`. -/
theorem coeff_mem_of_mul_right_monic (S : Subring F) (hS : ∀ a ∈ S, δ a ∈ S)
    {Q₁ Q₂ : UniDiffOp k F δ} (hQ₂ : IsMonicOp k F Q₂) (hQ₂S : ∀ i, Q₂.coeff i ∈ S) :
    (∀ i, (Q₁ * Q₂).coeff i ∈ S) ↔ (∀ i, Q₁.coeff i ∈ S) := by
  classical
  have hX_pow_mem : ∀ (m : ℕ) (R : UniDiffOp k F δ),
      (∀ i, R.coeff i ∈ S) → ∀ i, (OreExtension.X ^ m * R).coeff i ∈ S := by
    intro m
    induction m with
    | zero => intro R hR i; simpa using hR i
    | succ m ih =>
      intro R hR i
      rw [pow_succ', mul_assoc]
      have h1 := ih R hR
      cases i with
      | zero =>
        rw [OreExtension.coeff_X_mul_zero, derivToSigma_apply]
        exact hS _ (h1 0)
      | succ i =>
        rw [OreExtension.coeff_X_mul_succ, AlgHom.id_apply, derivToSigma_apply]
        exact S.add_mem (h1 i) (hS _ (h1 (i + 1)))
  constructor
  · intro hP
    by_contra hnot
    push Not at hnot
    let bad : Finset ℕ := (Q₁.toFinsupp.support).filter (fun i ↦ Q₁.coeff i ∉ S)
    have hbad_ne : bad.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, hi⟩⟩
      rw [Finsupp.mem_support_iff, ← OreExtension.coeff_def]
      intro h0; exact hi (h0 ▸ S.zero_mem)
    let j := bad.sup id
    have hj_mem : j ∈ bad := by
      simpa [j] using Finset.sup_mem_of_nonempty (f := id) hbad_ne
    have hj_not : Q₁.coeff j ∉ S := (Finset.mem_filter.mp hj_mem).2
    have habove : ∀ i, j < i → Q₁.coeff i ∈ S := by
      intro i hi
      by_contra hni
      have hmem : i ∈ bad := by
        refine Finset.mem_filter.mpr ⟨?_, hni⟩
        rw [Finsupp.mem_support_iff, ← OreExtension.coeff_def]
        intro h0; exact hni (h0 ▸ S.zero_mem)
      have hle : i ≤ j := Finset.le_sup (f := id) hmem
      omega
    have hsplit : Q₁ =
        (∑ i ∈ Q₁.toFinsupp.support.filter (fun i ↦ j < i),
          OreExtension.C (Q₁.coeff i) * OreExtension.X ^ i) +
        OreExtension.C (Q₁.coeff j) * OreExtension.X ^ j +
        (∑ i ∈ Q₁.toFinsupp.support.filter (fun i ↦ i < j),
          OreExtension.C (Q₁.coeff i) * OreExtension.X ^ i) := by
      conv_lhs => rw [← OreExtension.sum_monomial_eq Q₁]
      have hpart1 : Q₁.toFinsupp.support =
          Q₁.toFinsupp.support.filter (fun i ↦ j < i) ∪
          insert j (Q₁.toFinsupp.support.filter (fun i ↦ i < j)) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro hi
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact Or.inr (Or.inr ⟨hi, hlt⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨hi, hgt⟩
        · rintro (⟨hi, _⟩ | rfl | ⟨hi, _⟩)
          · exact hi
          · exact (Finset.mem_filter.mp hj_mem).1
          · exact hi
      have hdisj1 : Disjoint (Q₁.toFinsupp.support.filter (fun i ↦ j < i))
          (insert j (Q₁.toFinsupp.support.filter (fun i ↦ i < j))) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hgt := (Finset.mem_filter.mp hi1).2
        rcases Finset.mem_insert.mp hi2 with rfl | hi2'
        · omega
        · have hlt := (Finset.mem_filter.mp hi2').2; omega
      have hni_j : j ∉ Q₁.toFinsupp.support.filter (fun i ↦ i < j) := by
        simp
      have hmon : ∀ (m : ℕ) (a : F),
          OreExtension.C (σ := AlgHom.id k F) (δ := derivToSigma k F δ) a * OreExtension.X ^ m =
            OreExtension.monomial m a := fun m a ↦ OreExtension.C_mul_X_pow_eq_monomial a m
      conv_lhs => rw [hpart1, Finset.sum_union hdisj1, Finset.sum_insert hni_j]
      simp only [hmon]
      abel
    let Q_hi : UniDiffOp k F δ := ∑ i ∈ Q₁.toFinsupp.support.filter (fun i ↦ j < i),
      OreExtension.C (Q₁.coeff i) * OreExtension.X ^ i
    let Q_lo : UniDiffOp k F δ := ∑ i ∈ Q₁.toFinsupp.support.filter (fun i ↦ i < j),
      OreExtension.C (Q₁.coeff i) * OreExtension.X ^ i
    have hhi_mem : (Q_hi * Q₂).coeff (j + opDeg k F Q₂) ∈ S := by
      dsimp only [Q_hi]
      rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
      refine S.sum_mem fun i hi ↦ ?_
      rw [mul_assoc, OreExtension.coeff_C_mul]
      exact S.mul_mem (habove i (Finset.mem_filter.mp hi).2) (hX_pow_mem i Q₂ hQ₂S _)
    have hlo_zero : (Q_lo * Q₂).coeff (j + opDeg k F Q₂) = 0 := by
      dsimp only [Q_lo]
      rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hilt : i < j := (Finset.mem_filter.mp hi).2
      rw [mul_assoc, OreExtension.coeff_C_mul]
      have hdeg : opDeg k F (OreExtension.X ^ i * Q₂) < j + opDeg k F Q₂ :=
        lt_of_le_of_lt (opDeg_X_pow_mul_le k F Q₂ i) (by omega)
      rw [coeff_eq_zero_of_opDeg_lt k F hdeg, mul_zero]
    have hmid : ((OreExtension.C (Q₁.coeff j) * OreExtension.X ^ j) * Q₂).coeff
        (j + opDeg k F Q₂) = Q₁.coeff j := by
      rw [mul_assoc, OreExtension.coeff_C_mul, coeff_X_pow_mul_add k F Q₂ j (opDeg k F Q₂) le_rfl,
        ← opLC_eq, (isMonicOp_iff k F).mp hQ₂, mul_one]
    have htot : (Q₁ * Q₂).coeff (j + opDeg k F Q₂) =
        (Q_hi * Q₂).coeff (j + opDeg k F Q₂) + Q₁.coeff j := by
      conv_lhs => rw [hsplit]
      rw [add_mul, add_mul, OreExtension.coeff_add, OreExtension.coeff_add, hmid, hlo_zero,
        add_zero]
    have hmem_j : Q₁.coeff j ∈ S := by
      have hsub : Q₁.coeff j = (Q₁ * Q₂).coeff (j + opDeg k F Q₂) -
          (Q_hi * Q₂).coeff (j + opDeg k F Q₂) := by
        rw [htot]; abel
      rw [hsub]
      exact S.sub_mem (hP (j + opDeg k F Q₂)) hhi_mem
    exact hj_not hmem_j
  · intro hQ₁ i
    have hsum : Q₁ = ∑ m ∈ Q₁.toFinsupp.support, OreExtension.monomial m (Q₁.coeff m) :=
      (OreExtension.sum_monomial_eq Q₁).symm
    rw [hsum, Finset.sum_mul, OreExtension.finsetSum_coeff]
    refine S.sum_mem fun m _ ↦ ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]
    exact S.mul_mem (hQ₁ m) (hX_pow_mem m Q₂ hQ₂S i)

/-- **Ore Sylvester Determinant Criterion**:
For nonzero `P, L ∈ F⟨∂⟩`, `gcrd(P, L) = 1` iff the Ore Sylvester matrix `sylvesterMatrix P L`
is nonsingular (`det ≠ 0`). -/
theorem gcrd_eq_one_iff_sylvesterDet_ne_zero {P L : UniDiffOp k F δ} (hP : P ≠ 0) (hL : L ≠ 0) :
    gcrd k F P L = 1 ↔ (sylvesterMatrix k F P L (opDeg k F P) (opDeg k F L)).det ≠ 0 := by
  let dP := opDeg k F P
  let dL := opDeg k F L
  let e : Fin dL ⊕ Fin dP ≃ Fin (dP + dL) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm dL dP))
  let S := sylvesterMatrix k F P L dP dL
  have hmulVec : ∀ (v : Fin (dP + dL) → F) (r : Fin (dP + dL)),
      S.mulVec v r =
        (ofVec k F (δ := δ) dL (fun i ↦ v (e (Sum.inl i))) * P +
          ofVec k F (δ := δ) dP (fun j ↦ v (e (Sum.inr j))) * L).coeff r.val := by
    intro v r
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type,
      OreExtension.coeff_add]
    congr 1
    · unfold ofVec
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, OreExtension.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [S, e]
      rw [sylvesterMatrix_apply_inl, mul_assoc, OreExtension.coeff_C_mul, mul_comm]
    · unfold ofVec
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, OreExtension.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [S, e]
      rw [sylvesterMatrix_apply_inr, mul_assoc, OreExtension.coeff_C_mul, mul_comm]
  have hdeg_lt : ∀ (a : Fin dL → F) (b : Fin dP → F) (m : ℕ), dP + dL ≤ m →
      (ofVec k F (δ := δ) dL a * P + ofVec k F (δ := δ) dP b * L).coeff m = 0 := by
    intro a b m hm
    rw [OreExtension.coeff_add]
    have h1 : (ofVec k F (δ := δ) dL a * P).coeff m = 0 := by
      by_cases ha : ofVec k F (δ := δ) dL a = 0
      · rw [ha, zero_mul, OreExtension.coeff_zero]
      · have hlt := opDeg_ofVec_lt k F a ha
        have hdeg : opDeg k F (ofVec k F (δ := δ) dL a * P) < m := by
          rw [opDeg_mul k F ha hP]; omega
        exact coeff_eq_zero_of_opDeg_lt k F hdeg
    have h2 : (ofVec k F (δ := δ) dP b * L).coeff m = 0 := by
      by_cases hb : ofVec k F (δ := δ) dP b = 0
      · rw [hb, zero_mul, OreExtension.coeff_zero]
      · have hlt := opDeg_ofVec_lt k F b hb
        have hdeg : opDeg k F (ofVec k F (δ := δ) dP b * L) < m := by
          rw [opDeg_mul k F hb hL]; omega
        exact coeff_eq_zero_of_opDeg_lt k F hdeg
    rw [h1, h2, add_zero]
  have hdet_iff' : S.det ≠ 0 ↔ ∀ v : Fin (dP + dL) → F, S.mulVec v = 0 → v = 0 := by
    constructor
    · intro hdet v hv
      have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet)
      calc v = (1 : Matrix (Fin (dP + dL)) (Fin (dP + dL)) F).mulVec v := (Matrix.one_mulVec v).symm
        _ = (S⁻¹ * S).mulVec v := by rw [hinv]
        _ = S⁻¹.mulVec (S.mulVec v) := (Matrix.mulVec_mulVec v S⁻¹ S).symm
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    · intro hinj
      by_contra hdet0
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hv_ne (hinj v hv_ker)
  rw [hdet_iff']
  constructor
  · intro hg1 v hv
    let a : Fin dL → F := fun i ↦ v (e (Sum.inl i))
    let b : Fin dP → F := fun j ↦ v (e (Sum.inr j))
    let M := ofVec k F (δ := δ) dL a
    let N := ofVec k F (δ := δ) dP b
    have hMN : M * P + N * L = 0 := by
      apply OreExtension.ext
      intro m
      rw [OreExtension.coeff_zero]
      by_cases hm : m < dP + dL
      · have := congrFun hv ⟨m, hm⟩
        simpa [hmulVec v ⟨m, hm⟩, a, b, M, N] using this
      · exact hdeg_lt a b m (by omega)
    have hM0 : M = 0 := by
      by_contra hMne
      have hMP_eq : M * P = (-N) * L := by
        rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hMN
      have hMP_ne : M * P ≠ 0 := uniDiffOp_mul_ne_zero k F hMne hP
      have hLclm_dvd : RightDivides k F (lclm k F P L) (M * P) :=
        (lclm_spec k F hP hL).2.2.2 (M * P) (rightDivides_mul_left k F P M) ⟨-N, hMP_eq⟩
      have hdeg_le := opDeg_le_of_rightDivides k F hMP_ne hLclm_dvd
      have hsum := lclm_opDeg_add_gcrd_opDeg k F hP hL
      rw [hg1, opDeg_one, add_zero] at hsum
      have hMlt : opDeg k F M < opDeg k F L := opDeg_ofVec_lt k F a hMne
      rw [opDeg_mul k F hMne hP] at hdeg_le
      omega
    have hN0 : N = 0 := by
      rw [hM0, zero_mul, zero_add] at hMN
      have := uniDiffOp_noZeroDivisors k F (δ := δ)
      exact (mul_eq_zero.mp hMN).resolve_right hL
    have ha0 : a = 0 := ofVec_injective k F dL (hM0.trans (map_zero _).symm)
    have hb0 : b = 0 := ofVec_injective k F dP (hN0.trans (map_zero _).symm)
    funext c
    have hc : c = e (e.symm c) := (e.apply_symm_apply c).symm
    rw [hc]
    cases h : e.symm c with
    | inl i => exact congrFun ha0 i
    | inr j => exact congrFun hb0 j
  · intro hinj
    have hG := gcrd_spec k F (P := P) (Q := L) (Or.inl hP)
    have hGdeg0 : opDeg k F (gcrd k F P L) = 0 := by
      by_contra hpos
      have hsum := lclm_opDeg_add_gcrd_opDeg k F hP hL
      have hM := lclm_spec k F hP hL
      have hMne : lclm k F P L ≠ 0 := isMonicOp_ne_zero k F hM.1
      rcases hM.2.1 with ⟨M₀, hM₀⟩
      rcases hM.2.2.1 with ⟨N₀, hN₀⟩
      have hM₀ne : M₀ ≠ 0 := fun h0 ↦ hMne (by rw [hM₀, h0, zero_mul])
      have hN₀ne : N₀ ≠ 0 := fun h0 ↦ hMne (by rw [hN₀, h0, zero_mul])
      have hM₀lt : opDeg k F M₀ < dL := by
        have h1 := opDeg_mul k F hM₀ne hP
        rw [← hM₀] at h1
        omega
      have hN₀lt : opDeg k F (-N₀) < dP := by
        rw [opDeg_neg]
        have h1 := opDeg_mul k F hN₀ne hL
        rw [← hN₀] at h1
        omega
      let a : Fin dL → F := fun i ↦ M₀.coeff i.val
      let b : Fin dP → F := fun j ↦ (-N₀).coeff j.val
      have hMa : ofVec k F (δ := δ) dL a = M₀ := by
        apply OreExtension.ext; intro m; rw [coeff_ofVec]
        split_ifs with hm
        · rfl
        · exact (coeff_eq_zero_of_opDeg_lt k F (by omega)).symm
      have hNb : ofVec k F (δ := δ) dP b = -N₀ := by
        apply OreExtension.ext; intro m; rw [coeff_ofVec]
        split_ifs with hm
        · rfl
        · exact (coeff_eq_zero_of_opDeg_lt k F (by omega)).symm
      let v : Fin (dP + dL) → F := fun c ↦ match e.symm c with
        | Sum.inl i => a i
        | Sum.inr j => b j
      have hv_ker : S.mulVec v = 0 := by
        funext r
        rw [hmulVec v r]
        have ha_eq : (fun i ↦ v (e (Sum.inl i))) = a := by
          funext i; simp [v]
        have hb_eq : (fun j ↦ v (e (Sum.inr j))) = b := by
          funext j; simp [v]
        rw [ha_eq, hb_eq, hMa, hNb, neg_mul, ← hM₀, ← hN₀, add_neg_cancel,
          OreExtension.coeff_zero]
        rfl
      have hv0 := hinj v hv_ker
      apply hM₀ne
      rw [← hMa]
      have ha0 : a = 0 := by
        funext i
        have := congrFun hv0 (e (Sum.inl i))
        simpa [v] using this
      rw [ha0, map_zero]
    rw [uniDiffOp_eq_C_of_opDeg_eq_zero k F hGdeg0]
    have hlc : (gcrd k F P L).coeff 0 = 1 := by
      have hmon := (isMonicOp_iff k F).mp hG.1
      rw [opLC_eq, hGdeg0] at hmon
      exact hmon
    rw [hlc, OreExtension.C_one]

end FieldArithmetic

end Papers.arxiv_2101_06576
