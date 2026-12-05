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


public import Papers.arxiv_2107_00787.AlphaBetaDefs
public import Papers.arxiv_2107_00787.GeneratingForms
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Congruence
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Subspace
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Congruence
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Subspace
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension

/-!
# Explicit Eisenstein Series Constructions (Section 4)

Constructs the explicit Eisenstein series `paperEis`, `correctedE2At`, `psi8Eis` (on `Γ₁(48)`),
and `phiEis` (on `Γ₁(12)`) for `a + b ≥ 4` even, verifies nebentypus and Eisenstein-subspace
memberships, and proves that their `q`-expansion coefficients equal `alpha` and `beta`.
-/

public section

open Complex Real Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise UpperHalfPlane
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2107_00787

/-! ### Basic modular, `mcast`, character, and Gauss-sum helpers -/

private lemma mcast_rfl {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : ModularForm Γ k) : ModularForm.mcast rfl f = f := rfl
private lemma mcast_add {Γ : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f g : ModularForm Γ k₁) :
    ModularForm.mcast h (f + g) = ModularForm.mcast h f + ModularForm.mcast h g := by subst h; rfl
private lemma mcast_sub {Γ : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f g : ModularForm Γ k₁) :
    ModularForm.mcast h (f - g) = ModularForm.mcast h f - ModularForm.mcast h g := by subst h; rfl
private lemma mcast_smul {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (c : ℂ) (f : ModularForm Γ k₁) :
    ModularForm.mcast h (c • f) = c • ModularForm.mcast h f := by subst h; rfl
private lemma mcast_trans_eq {Γ : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ k₃ : ℤ}
    (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (f : ModularForm Γ k₁) :
    ModularForm.mcast h₂ (ModularForm.mcast h₁ f) = ModularForm.mcast (h₁.trans h₂) f := by
  subst h₁ h₂; rfl

/-- Membership in `TauCeti.modFormCharSpace` is preserved by `ModularForm.mcast`. -/
theorem mcast_mem_modFormCharSpace {N : ℕ} {k₁ k₂ : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} (h : k₁ = k₂)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁} (hf : f ∈ TauCeti.modFormCharSpace k₁ χ) :
    ModularForm.mcast h f ∈ TauCeti.modFormCharSpace k₂ χ := by subst h; exact hf


private lemma constantTermAt_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Γ.IsArithmetic] [Γ'.HasDetOne] [Γ'.IsArithmetic] (h : Γ' ≤ Γ) {k : ℤ} (γ : SL(2, ℤ))
    (f : ModularForm Γ k) :
    ModularForm.constantTermAt γ (f.restrict h) = ModularForm.constantTermAt γ f :=
  tendsto_nhds_unique (ModularForm.tendsto_translate_constantTermAt γ (f.restrict h)) <|
    (by ext τ; rw [ModularForm.coe_translate, ModularForm.coe_translate,
      ModularForm.coe_restrict] : ⇑(ModularForm.translate (f.restrict h) (mapGL ℝ γ)) =
      ⇑(ModularForm.translate f (mapGL ℝ γ))) ▸
    ModularForm.tendsto_translate_constantTermAt γ f

private lemma chi1_apply (x : ZMod 1) : chi1 x = 1 := by
  rw [chi1_eq_one, Subsingleton.elim x 1, map_one]
private lemma chiNeg3_ne_one : chiNeg3 ≠ 1 := fun h ↦ by
  have := congrArg (· (-1)) h; rw [chiNeg3_neg_one, MulChar.one_apply (by decide)] at this
  norm_num at this
private lemma chi12_ne_one : chi12 ≠ 1 := fun h ↦ by
  have h5 := congrArg (· (5 : ZMod 12)) h
  have hc : chi12 (5 : ZMod 12) = chiNeg3 (5 : ZMod 3) * chiNeg4 (5 : ZMod 4) := by
    rw [show (5 : ZMod 12) = ((5 : ℤ) : ZMod 12) by rfl,
      show (5 : ZMod 3) = ((5 : ℤ) : ZMod 3) by rfl,
      show (5 : ZMod 4) = ((5 : ℤ) : ZMod 4) by rfl,
      chi12_intCast, chiNeg3_intCast, chiNeg4_intCast]
    norm_cast
    exact TauCeti.kroneckerSym_mul_left (by decide : (-3 : ℤ) ≠ 0) (by decide : (-4 : ℤ) ≠ 0) 5
  rw [hc, show (5 : ZMod 3) = 2 by decide, show (5 : ZMod 4) = 1 by decide,
    chiNeg3_two, map_one, MulChar.one_apply (by decide)] at h5
  norm_num at h5

/-- Normalized character Eisenstein series `E_m(t z; ε, ψ)` of weight `m ≥ 2` scaled by
`-(2 m / B)`, matching the convention of Section 4 of the paper. -/
noncomputable def paperEis {N u v : ℕ} [NeZero N] (m t : ℕ) (hm : 2 ≤ m)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (B : ℂ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) (m : ℤ) :=
  if hm3 : 3 ≤ (m : ℤ) then -(2 * (m : ℂ) / B) •
    TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise ε ψ t hm3 htuv
  else ModularForm.mcast (by omega : (2 : ℤ) = (m : ℤ))
    (-(4 / B) • TauCeti.EisensteinSeries.normalizedCharG2MFRaise ε ψ t htuv)

/-- Unfolding `paperEis` for weight `3 ≤ m`. -/
theorem paperEis_of_three_le {N u v : ℕ} [NeZero N] (m t : ℕ) (hm : 2 ≤ m) (hm3 : 3 ≤ (m : ℤ))
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (B : ℂ) :
    paperEis m t hm ε ψ htuv B = -(2 * (m : ℂ) / B) •
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise ε ψ t hm3 htuv := by
  rw [paperEis]; split_ifs; rfl

/-- Unfolding `paperEis` for weight `2`. -/
theorem paperEis_two {N u v : ℕ} [NeZero N] (t : ℕ) (ε : DirichletCharacter ℂ u)
    (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (B : ℂ) :
    paperEis 2 t (le_refl 2) ε ψ htuv B =
      -(4 / B) • TauCeti.EisensteinSeries.normalizedCharG2MFRaise ε ψ t htuv := by
  rw [paperEis]; split_ifs with h; · exact absurd h (by omega)
  · rfl

/-- Nebentypus membership of `paperEis`. -/
theorem paperEis_mem_modFormCharSpace {N u v : ℕ} [NeZero N] (m t : ℕ) (hm : 2 ≤ m)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (B : ℂ) :
    paperEis m t hm ε ψ htuv B ∈ TauCeti.modFormCharSpace (m : ℤ)
      (ε.changeLevel ((dvd_mul_right u v).trans ((dvd_mul_left (u * v) t).trans htuv)) *
        ψ.changeLevel
          ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))).toUnitHom := by
  by_cases hm3 : 3 ≤ (m : ℤ)
  · rw [paperEis_of_three_le m t hm hm3]; exact Submodule.smul_mem _ _
      (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise_mem_modFormCharSpace
        ε ψ hm3 htuv)
  · obtain rfl : m = 2 := by omega
    rw [paperEis_two]; exact Submodule.smul_mem _ _
      (TauCeti.EisensteinSeries.normalizedCharG2MFRaise_mem_modFormCharSpace ε ψ htuv)

private lemma mcast_mem_congrEis {N : ℕ} [NeZero N] {k₁ k₂ : ℕ} (hk₁ : 3 ≤ (k₁ : ℤ))
    (hk₂ : 3 ≤ (k₂ : ℤ)) (h : (k₁ : ℤ) = (k₂ : ℤ))
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k₁ : ℤ)}
    (hf : f ∈ TauCeti.EisensteinSeries.congruenceEisensteinSubspace (Gamma_le_Gamma1 N) hk₁) :
    ModularForm.mcast h f ∈ TauCeti.EisensteinSeries.congruenceEisensteinSubspace
      (Gamma_le_Gamma1 N) hk₂ := by have hk := Int.ofNat.inj h; subst hk; exact hf
private lemma paperEis_mem_congrEis {N u v m t : ℕ} [NeZero N] {hm : 2 ≤ m} (hm3 : 3 ≤ (m : ℤ))
    {ε : DirichletCharacter ℂ u} {ψ : DirichletCharacter ℂ v} {htuv : t * (u * v) ∣ N} {B : ℂ} :
    paperEis m t hm ε ψ htuv B ∈
      TauCeti.EisensteinSeries.congruenceEisensteinSubspace (Gamma_le_Gamma1 N) hm3 := by
  rw [paperEis_of_three_le m t hm hm3]; exact Submodule.smul_mem _ _
    (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise_mem_congruenceEisensteinSubspace
      ε ψ hm3 htuv)
private lemma paperEis_mem_congrG2 {N u v m t : ℕ} [NeZero N] (hm2 : m = 2) {hm : 2 ≤ m}
    {ε : DirichletCharacter ℂ u} {ψ : DirichletCharacter ℂ v} (hε : ε.IsPrimitive)
    (hψ : ψ.IsPrimitive) (hpar : ε (-1) * ψ (-1) = 1) (hne : ε ≠ 1 ∨ ψ ≠ 1)
    {ht : t * (u * v) ∣ N} (B : ℂ) :
    ModularForm.mcast (by subst hm2; rfl : (m : ℤ) = 2) (paperEis (N := N) m t hm ε ψ ht B) ∈
      TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) := by
  subst hm2
  let idx : TauCeti.EisensteinSeries.CharIndex N 2 :=
    ⟨u, v, t, ε, ψ, hε, hψ, by simpa using hpar, ht⟩
  have hw := idx.weightTwoForm_mem_congruenceG2Subspace
  rw [idx.weightTwoForm_of_ne_one hne] at hw; rw [paperEis_two]; exact Submodule.smul_mem _ _ hw

/-- Constant `q`-expansion term of `paperEis`. -/
theorem qExpansion_paperEis_coeff_zero {N u v w : ℕ} [NeZero N] [NeZero v] [NeZero w]
    (m t : ℕ) (hm : 2 ≤ m) (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (htuv : t * (u * v) ∣ N) (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1)
    (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ)) (hψ : ψ.IsPrimitive)
    {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m) :
    (qExpansion 1 (paperEis m t hm ε ψ htuv (χ.generalizedBernoulli m))).coeff 0 =
      if u = 1 then 1 else 0 := by
  have hsm (c : ℂ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) (m : ℤ)) :
      (qExpansion 1 ⇑(c • f)).coeff 0 = c * (qExpansion 1 ⇑f).coeff 0 := by
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
      PowerSeries.coeff_smul, smul_eq_mul]
  by_cases hm3 : 3 ≤ (m : ℤ)
  · rw [paperEis_of_three_le m t hm hm3, hsm,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff_zero
        ε ψ hm3 htuv hpar hψ]
    split_ifs with hu; · rw [hu1 hu]; field_simp [hB, Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
    · rw [mul_zero]
  · obtain rfl : m = 2 := by omega
    rw [paperEis_two, hsm,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff_zero ε ψ htuv (h2 rfl) hψ]
    split_ifs with hu; · rw [hu1 hu]; field_simp [hB]
    · rw [mul_zero]

/-- Positive-index `q`-expansion coefficients of `paperEis`. -/
theorem qExpansion_paperEis_coeff {N u v : ℕ} [NeZero N] (m t : ℕ)
    (hm : 2 ≤ m) (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (htuv : t * (u * v) ∣ N) (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1)
    (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ)) (hψ : ψ.IsPrimitive) (B : ℂ) {n : ℕ}
    (hn : n ≠ 0) : (qExpansion 1 (paperEis m t hm ε ψ htuv B)).coeff n =
      -(2 * (m : ℂ) / B) * (if t ∣ n then sigmaTwisted (m - 1) ε ψ (n / t) else 0) := by
  have hsig k : sigmaTwisted (m - 1) ε ψ k = DirichletCharacter.twistedDivisorSum (m - 1) ε ψ k :=
    by rw [sigmaTwisted_def, DirichletCharacter.twistedDivisorSum_apply]
  have hsm (c : ℂ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) (m : ℤ)) :
      (qExpansion 1 ⇑(c • f)).coeff n = c * (qExpansion 1 ⇑f).coeff n := by
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
      PowerSeries.coeff_smul, smul_eq_mul]
  by_cases hm3 : 3 ≤ (m : ℤ)
  · rw [paperEis_of_three_le m t hm hm3, hsm,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff
        ε ψ hm3 htuv hpar hψ hn]; simp_rw [hsig]
  · obtain rfl : m = 2 := by omega
    rw [paperEis_two, hsm, TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff
      ε ψ htuv (h2 rfl) (by simpa using hpar) hψ hn]; simp_rw [hsig]; norm_num


private noncomputable def trivialCharIndex (N d : ℕ) (hd : d ∣ N) :
    TauCeti.EisensteinSeries.CharIndex N 2 :=
  ⟨1, 1, d, 1, 1, DirichletCharacter.isPrimitive_one_level_one,
    DirichletCharacter.isPrimitive_one_level_one, by
      rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, MulChar.map_one, mul_one]; norm_num,
    by simpa using hd⟩

/-- Corrected weight-2 Eisenstein series `E₂(z) - d E₂(dz)` restricted to `Γ₁(N)` (`d ∣ N`). -/
noncomputable def correctedE2At (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 := (trivialCharIndex N d hd).weightTwoForm

/-- Unfolding `correctedE2At` via `TauCeti.EisensteinSeries.correctedE2`. -/
theorem correctedE2At_def (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    correctedE2At N d hd = ModularForm.restrict (Gamma1_map_le_Gamma0_map N)
      (ModularForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hd))
        (@TauCeti.EisensteinSeries.correctedE2 d (NeZero.of_dvd hd))) := by
  rw [correctedE2At, TauCeti.EisensteinSeries.CharIndex.weightTwoForm_of_eq_one _ ⟨rfl, rfl⟩]; rfl

/-- Trivial-nebentypus membership of `correctedE2At`. -/
theorem correctedE2At_mem_modFormCharSpace (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    correctedE2At N d hd ∈ TauCeti.modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
  have h := (trivialCharIndex N d hd).weightTwoForm_mem_modFormCharSpace
  rwa [TauCeti.EisensteinSeries.CharIndex.nebentypus_eq_one _ ⟨rfl, rfl⟩] at h

private lemma correctedE2At_mem_congrG2 (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    correctedE2At N d hd ∈ TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) :=
  (trivialCharIndex N d hd).weightTwoForm_mem_congruenceG2Subspace

/-- Weight-2 Eisenstein-subspace membership of `correctedE2At`. -/
theorem correctedE2At_mem_weightTwoEisensteinSubspace (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    (⟨correctedE2At N d hd, correctedE2At_mem_modFormCharSpace N d hd⟩ :
      TauCeti.modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ)) ∈
      TauCeti.weightTwoEisensteinSubspace (1 : (ZMod N)ˣ →* ℂˣ) := by
  rw [TauCeti.weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace]
  exact correctedE2At_mem_congrG2 N d hd

/-- `q`-expansion coefficients of `correctedE2At`. -/
theorem qExpansion_correctedE2At_coeff (N d : ℕ) [NeZero N] (hd : d ∣ N) (n : ℕ) :
    (qExpansion 1 (correctedE2At N d hd)).coeff n = if n = 0 then 1 - (d : ℂ) else
      -24 * ((σ 1 n : ℂ) - if d ∣ n then d * (σ 1 (n / d) : ℂ) else 0) := by
  have : NeZero d := NeZero.of_dvd hd
  rw [correctedE2At_def, ModularForm.coe_restrict, ModularForm.coe_restrict]
  exact TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2 d n

/-- Cusp constant term of `correctedE2At`. -/
theorem constantTermAt_correctedE2At (N d : ℕ) [NeZero N] (hd : d ∣ N) (γ : SL(2, ℤ)) :
    ModularForm.constantTermAt γ (correctedE2At N d hd) =
      1 - (Int.gcd (γ 1 0) d : ℂ) ^ 2 / d := by
  have : NeZero d := NeZero.of_dvd hd
  rw [correctedE2At_def, constantTermAt_restrict, constantTermAt_restrict]
  exact TauCeti.EisensteinSeries.constantTermAt_correctedE2 d γ

/-! ### Nebentypus identification for `targetChar12` and `targetChar48` -/

private lemma unitHom_eq_of_mem {N : ℕ} {k : ℤ} {χ₁ χ₂ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ≠ 0)
    (h1 : f ∈ TauCeti.modFormCharSpace k χ₁) (h2 : f ∈ TauCeti.modFormCharSpace k χ₂) :
    χ₁ = χ₂ := by
  ext d; have hd := (TauCeti.diamondOp_apply_of_mem_modFormCharSpace k χ₁ d h1).symm.trans
    (TauCeti.diamondOp_apply_of_mem_modFormCharSpace k χ₂ d h2)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hd, sub_self] :
    ((χ₁ d : ℂ) - (χ₂ d : ℂ)) • f = 0)).resolve_right hf)
private lemma chiNeg4_pow_12 (k : ℕ) : (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom ^ k =
    if Even k then 1 else (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom := by
  have hsq1 : chiNeg4 ^ 2 = 1 := MulChar.ext' fun x ↦ by
    by_cases hx : IsUnit x
    · rcases chiNeg4_isQuadratic x with h | h | h
      · exact absurd h (MulChar.apply_ne_zero_iff.mpr hx)
      all_goals simp [sq, h, MulChar.one_apply hx]
    · simp [MulChar.map_nonunit _ hx]
  have hsq : (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom ^ 2 = 1 := by
    ext x; simpa [sq, map_pow] using
      congrArg (· x.val) (congrArg (DirichletCharacter.changeLevel (by decide : 4 ∣ 12)) hsq1)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h, ← two_mul m, pow_mul, hsq, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩), pow_add,
      pow_mul, hsq, one_pow, one_mul, pow_one]
private lemma mul_mem_char {N : ℕ} {k₁ k₂ : ℤ} {χ₁ χ₂ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁}
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₂} (hf : f ∈ TauCeti.modFormCharSpace k₁ χ₁)
    (hg : g ∈ TauCeti.modFormCharSpace k₂ χ₂) :
    f.mul g ∈ TauCeti.modFormCharSpace (k₁ + k₂) (χ₁ * χ₂) := by
  rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hf hg ⊢; intro A
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.coe_mul, ModularForm.mul_slash_SL2, ModularForm.SL_slash, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hf A, hg A]
  ext τ; simp [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma pow_mem_char {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ TauCeti.modFormCharSpace k χ)
    (n : ℕ) : f.pow n ∈ TauCeti.modFormCharSpace ((n : ℤ) * k) (χ ^ n) := by
  rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hf ⊢; intro A
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.coe_pow, ModularForm.pow_slash_SL2, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hf A]; ext τ; simp [mul_pow]
private lemma phiModForm_ne_zero (a b : ℕ) (hab : Even (a + b)) : phiModForm a b hab ≠ 0 := by
  intro h
  have hpos : 0 < N a b 0 := by
    rw [N_def]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨(0, 0), by simp⟩⟩, (finite_N_set a b 0).to_subtype⟩
  have hq := congrArg
    (fun f : ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) ↦ (qExpansion 1 f).coeff 0)
    h
  rw [qExpansion_phiModForm_coeff, FunLike.coe_zero, qExpansion_zero, map_zero] at hq
  exact hpos.ne' (Nat.cast_eq_zero.mp hq)
private lemma phiModForm_char_even {a b : ℕ} (ha : Even a) (hab : Even (a + b)) :
    (targetChar12 a b).toUnitHom = if Even (a / 2 + b / 2) then 1 else
      (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom := by
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := (Nat.even_add.mp hab).mp ⟨u, rfl⟩
  have hw : (u : ℤ) * 1 + (v : ℤ) * 1 = (u + u + (v + v) : ℤ) / 2 := by omega
  have hG : ((P1Form.pow u).mul (P3Form.pow v)).mcast hw = phiModForm (u + u) (v + v) hab := by
    ext z; rw [phiModForm_apply]; simp [P1Form_apply, P3Form_apply, ← pow_mul, ← two_mul]
  have hmem := mcast_mem_modFormCharSpace hw (mul_mem_char
    (pow_mem_char P1Form_mem_modFormCharSpace u) (pow_mem_char P3Form_mem_modFormCharSpace v))
  rw [hG, ← pow_add, chiNeg4_pow_12, show u + v = (u + u) / 2 + (v + v) / 2 by omega] at hmem
  exact unitHom_eq_of_mem (phiModForm_ne_zero _ _ hab)
    (phiModForm_mem_modFormCharSpace _ _ hab) hmem
private lemma phiModForm_char_odd {a b : ℕ} (ha : Odd a) (hab : Even (a + b)) :
    (targetChar12 a b).toUnitHom = (chiNeg3.changeLevel (by decide : 3 ∣ 12)).toUnitHom *
      if Even ((a - 1) / 2 + (b - 1) / 2) then 1 else
        (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom := by
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := Nat.not_even_iff_odd.mp fun h ↦
    (Nat.not_even_iff_odd.mpr ⟨u, rfl⟩) ((Nat.even_add.mp hab).mpr h)
  have hw : 1 + ((u : ℤ) * 1 + (v : ℤ) * 1) = (2 * u + 1 + (2 * v + 1) : ℤ) / 2 := by omega
  have hG : (P13Form.mul ((P1Form.pow u).mul (P3Form.pow v))).mcast hw =
      phiModForm (2 * u + 1) (2 * v + 1) hab := by
    ext z; rw [phiModForm_apply]; simp [P1Form_apply, P3Form_apply, P13Form_apply, pow_succ']; ring
  have hmem := mcast_mem_modFormCharSpace hw (mul_mem_char P13Form_mem_modFormCharSpace
    (mul_mem_char (pow_mem_char P1Form_mem_modFormCharSpace u)
      (pow_mem_char P3Form_mem_modFormCharSpace v)))
  rw [hG, ← pow_add, chiNeg4_pow_12,
    show u + v = (2 * u + 1 - 1) / 2 + (2 * v + 1 - 1) / 2 by omega] at hmem
  exact unitHom_eq_of_mem (phiModForm_ne_zero _ _ hab)
    (phiModForm_mem_modFormCharSpace _ _ hab) hmem
/-- Case 1 (`a` even, `4 ∣ a + b`): `targetChar12` is trivial. -/
theorem targetChar12_toUnitHom_case1 {a b : ℕ} (ha : Even a) (h4 : 4 ∣ a + b) :
    (targetChar12 a b).toUnitHom = 1 := by
  have hab := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := (Nat.even_add.mp hab).mp ⟨u, rfl⟩; obtain ⟨k, _⟩ := h4
  rw [phiModForm_char_even ⟨u, rfl⟩ hab, ite_eq_left_iff.mpr fun h ↦ absurd (by
    rw [Nat.even_iff]; omega) h]
/-- Case 3 (`a` even, `¬ 4 ∣ a + b`): `targetChar12` is `χ₋₄`. -/
theorem targetChar12_toUnitHom_case4 {a b : ℕ} (ha : Even a) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) : (targetChar12 a b).toUnitHom =
      (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom := by
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := (Nat.even_add.mp hab).mp ⟨u, rfl⟩
  rw [phiModForm_char_even ⟨u, rfl⟩ hab, ite_eq_right_iff.mpr fun ⟨w, _⟩ ↦ absurd ⟨w, by omega⟩ h4]
/-- Case 2 (`a` odd, `¬ 4 ∣ a + b`): `targetChar12` is `χ₋₃`. -/
theorem targetChar12_toUnitHom_case3 {a b : ℕ} (ha : Odd a) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) : (targetChar12 a b).toUnitHom =
      (chiNeg3.changeLevel (by decide : 3 ∣ 12)).toUnitHom := by
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := Nat.not_even_iff_odd.mp fun h ↦
    (Nat.not_even_iff_odd.mpr ⟨u, rfl⟩) ((Nat.even_add.mp hab).mpr h)
  rw [phiModForm_char_odd ⟨u, rfl⟩ hab, ite_eq_left_iff.mpr fun h ↦ absurd (by
    rw [Nat.even_iff]; by_contra; apply h4; omega) h, mul_one]
/-- Case 4 (`a` odd, `4 ∣ a + b`): `targetChar12` is `χ₁₂`. -/
theorem targetChar12_toUnitHom_case12 {a b : ℕ} (ha : Odd a) (h4 : 4 ∣ a + b) :
    (targetChar12 a b).toUnitHom = chi12.toUnitHom := by
  have hab := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := Nat.not_even_iff_odd.mp fun h ↦
    (Nat.not_even_iff_odd.mpr ⟨u, rfl⟩) ((Nat.even_add.mp hab).mpr h); obtain ⟨k, _⟩ := h4
  rw [phiModForm_char_odd ⟨u, rfl⟩ hab, ite_eq_right_iff.mpr fun ⟨z, _⟩ ↦ False.elim (by omega)]
  ext x; simp [← chiNeg3_mul_chiNeg4]
private lemma targetChar48_toUnitHom_eq (a b : ℕ) : (targetChar48 a b).toUnitHom =
    (targetChar12 a b).toUnitHom.comp (ZMod.unitsMap (by decide : 12 ∣ 48)) := by
  rw [targetChar48_eq_changeLevel, DirichletCharacter.changeLevel_toUnitHom]
/-- Case 1 (`a` even, `4 ∣ a + b`): `targetChar48` is trivial. -/
theorem targetChar48_toUnitHom_case1 {a b : ℕ} (ha : Even a) (h4 : 4 ∣ a + b) :
    (targetChar48 a b).toUnitHom = 1 := by
  rw [targetChar48_toUnitHom_eq, targetChar12_toUnitHom_case1 ha h4, MonoidHom.one_comp]
/-- Case 2 (`a` odd, `¬ 4 ∣ a + b`): `targetChar48` is `χ₋₃`. -/
theorem targetChar48_toUnitHom_case3 {a b : ℕ} (ha : Odd a) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) : (targetChar48 a b).toUnitHom =
      (chiNeg3.changeLevel (by decide : 3 ∣ 48)).toUnitHom := by
  rw [targetChar48_toUnitHom_eq, targetChar12_toUnitHom_case3 ha hab h4,
    ← DirichletCharacter.changeLevel_toUnitHom, ← DirichletCharacter.changeLevel_trans]
/-- Case 3 (`a` even, `¬ 4 ∣ a + b`): `targetChar48` is `χ₋₄`. -/
theorem targetChar48_toUnitHom_case4 {a b : ℕ} (ha : Even a) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) : (targetChar48 a b).toUnitHom =
      (chiNeg4.changeLevel (by decide : 4 ∣ 48)).toUnitHom := by
  rw [targetChar48_toUnitHom_eq, targetChar12_toUnitHom_case4 ha hab h4,
    ← DirichletCharacter.changeLevel_toUnitHom, ← DirichletCharacter.changeLevel_trans]
/-- Case 4 (`a` odd, `4 ∣ a + b`): `targetChar48` is `χ₁₂`. -/
theorem targetChar48_toUnitHom_case12 {a b : ℕ} (ha : Odd a) (h4 : 4 ∣ a + b) :
    (targetChar48 a b).toUnitHom = (chi12.changeLevel (by decide : 12 ∣ 48)).toUnitHom := by
  rw [targetChar48_toUnitHom_eq, targetChar12_toUnitHom_case12 ha h4,
    ← DirichletCharacter.changeLevel_toUnitHom]

/-! ### Weight, character, `q`-expansion, and cusp-form helpers -/

/-- Arithmetic cast `2 * ((a + b) / 4) = (a + b) / 2` when `4 ∣ a + b`. -/
theorem even_four_dvd_half {a b : ℕ} (h4 : 4 ∣ a + b) :
    ((2 * ((a + b) / 4) : ℕ) : ℤ) = (a + b : ℤ) / 2 := by obtain ⟨k, _⟩ := h4; omega
/-- Weight lower bound `2 ≤ 2 * ((a + b) / 4)` when `4 ≤ a + b` and `4 ∣ a + b`. -/
theorem even_weight_ge_two {a b : ℕ} (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    2 ≤ 2 * ((a + b) / 4) := by obtain ⟨k, _⟩ := h4; omega
/-- Arithmetic cast `2 * ((a + b - 2) / 4) + 1 = (a + b) / 2` when `a + b ≡ 2 (mod 4)`. -/
theorem even_not_four_dvd_half {a b : ℕ} (hab2 : 2 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) : ((2 * ((a + b - 2) / 4) + 1 : ℕ) : ℤ) = (a + b : ℤ) / 2 := by
  obtain ⟨m, _⟩ := hab; have := Nat.dvd_iff_mod_eq_zero.not.mp h4; omega
/-- Weight lower bound `3 ≤ 2 * ((a + b - 2) / 4) + 1` when `4 ≤ a + b`, `a + b ≡ 2 (mod 4)`. -/
theorem odd_weight_ge_three {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) : 3 ≤ 2 * ((a + b - 2) / 4) + 1 := by
  obtain ⟨m, _⟩ := hab; have := Nat.dvd_iff_mod_eq_zero.not.mp h4; omega
private lemma paperEis_mem_modFormCharSpace_of {N u v : ℕ} [NeZero N] (m t : ℕ) (hm : 2 ≤ m)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (B : ℂ)
    {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : (ε.changeLevel ((dvd_mul_right u v).trans ((dvd_mul_left (u * v) t).trans htuv)) *
      ψ.changeLevel ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))).toUnitHom
      = χ) : paperEis m t hm ε ψ htuv B ∈ TauCeti.modFormCharSpace (m : ℤ) χ :=
  hχ ▸ paperEis_mem_modFormCharSpace m t hm ε ψ htuv B
private noncomputable def qCoeff {N : ℕ} {w : ℤ} (n : ℕ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) w →ₗ[ℂ] ℂ := (PowerSeries.coeff n).comp
  (TauCeti.ModularForm.qExpansionLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) w)
private lemma qCoeff_apply {N : ℕ} {w : ℤ} (n : ℕ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) w) : qCoeff n f = (qExpansion 1 f).coeff n := by
  simp [qCoeff, TauCeti.ModularForm.qExpansionLinearMap_apply]
private lemma qCoeff_mcast {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ = k₂) (n : ℕ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁) :
    qCoeff n (ModularForm.mcast h f) = qCoeff n f := by subst h; rfl
private lemma sigmaTwistedRat_chi1 (n : ℕ) : sigmaTwistedRat 1 chi1Rat chi1Rat n = (σ 1 n : ℚ) := by
  rw [sigmaTwistedRat_def, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc (x : ZMod 1) : chi1Rat x = 1 := by rw [chi1Rat_eq_one, Subsingleton.elim x 1, map_one]
  rw [hc, hc, one_mul, one_mul, pow_one, pow_one]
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


/-! ### Explicit Eisenstein sums `psi8Eis*` and `phiEis*` -/

/-- Weight-2 (`a + b = 4`) Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` built via `correctedE2`. -/
noncomputable def psi8Eis1_wt2 (a b : ℕ) (hab4 : a + b = 4) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4); let t : ℂ := (-3 : ℂ) ^ (a / 2)
  let den : ℂ := (2 ^ 2 - 1) * (3 ^ 2 - 1); let a4 := (s - 1) / (2 ^ 4 * den)
  let a8 := (2 ^ 2 + 1 - s) / (2 ^ 4 * den); let a16 := -(2 ^ 2) / (2 ^ 4 * den)
  let E := correctedE2At 48
  ModularForm.mcast (by omega : (2 : ℤ) = (a + b : ℤ) / 2)
    ((-(a4 * (t - 1)) / 4) • E 4 (by decide) + (-(a4 * (9 - t)) / 12) • E 12 (by decide) +
     (-(a8 * (t - 1)) / 8) • E 8 (by decide) + (-(a8 * (9 - t)) / 24) • E 24 (by decide) +
     (-(a16 * (t - 1)) / 16) • E 16 (by decide) + (-(a16 * (9 - t)) / 48) • E 48 (by decide))

/-- Unfolding lemma for `psi8Eis1_wt2`. -/
theorem psi8Eis1_wt2_def (a b : ℕ) (hab4 : a + b = 4) :
    psi8Eis1_wt2 a b hab4 =
  let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4); let t : ℂ := (-3 : ℂ) ^ (a / 2)
  let den : ℂ := (2 ^ 2 - 1) * (3 ^ 2 - 1); let a4 := (s - 1) / (2 ^ 4 * den)
  let a8 := (2 ^ 2 + 1 - s) / (2 ^ 4 * den); let a16 := -(2 ^ 2) / (2 ^ 4 * den)
  let E := correctedE2At 48
  ModularForm.mcast (by omega : (2 : ℤ) = (a + b : ℤ) / 2)
    ((-(a4 * (t - 1)) / 4) • E 4 (by decide) + (-(a4 * (9 - t)) / 12) • E 12 (by decide) +
     (-(a8 * (t - 1)) / 8) • E 8 (by decide) + (-(a8 * (9 - t)) / 24) • E 24 (by decide) +
     (-(a16 * (t - 1)) / 16) • E 16 (by decide) + (-(a16 * (9 - t)) / 48) • E 48 (by decide)) := by
  rw [psi8Eis1_wt2]


/-- Weight-`2k ≥ 4` (`a + b = 4k ≥ 8`) Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` (`Prop. 4.1`). -/
noncomputable def psi8Eis1_ge4 (a b : ℕ) (hab8 : 8 ≤ a + b) (h4 : 4 ∣ a + b) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
  let a4 := (s - 1) / (2 ^ (4 * k) * den); let a8 := (2 ^ (2 * k) + 1 - s) / (2 ^ (4 * k) * den)
  let a16 := -(2 ^ (2 * k)) / (2 ^ (4 * k) * den)
  let E d hd := paperEis (N := 48) (2 * k) d (by omega) chi1 chi1 hd
    (chi1.generalizedBernoulli (2 * k))
  ModularForm.mcast (even_four_dvd_half h4)
    (a4 • ((t - 1) • E 4 (by decide) + (3 ^ (2 * k) - t) • E 12 (by decide)) +
     a8 • ((t - 1) • E 8 (by decide) + (3 ^ (2 * k) - t) • E 24 (by decide)) +
     a16 • ((t - 1) • E 16 (by decide) + (3 ^ (2 * k) - t) • E 48 (by decide)))

/-- Unfolding lemma for `psi8Eis1_ge4`. -/
theorem psi8Eis1_ge4_def (a b : ℕ) (hab8 : 8 ≤ a + b) (h4 : 4 ∣ a + b) :
    psi8Eis1_ge4 a b hab8 h4 =
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
  let a4 := (s - 1) / (2 ^ (4 * k) * den); let a8 := (2 ^ (2 * k) + 1 - s) / (2 ^ (4 * k) * den)
  let a16 := -(2 ^ (2 * k)) / (2 ^ (4 * k) * den)
  let E d hd := paperEis (N := 48) (2 * k) d (by omega) chi1 chi1 hd
    (chi1.generalizedBernoulli (2 * k))
  ModularForm.mcast (even_four_dvd_half h4)
    (a4 • ((t - 1) • E 4 (by decide) + (3 ^ (2 * k) - t) • E 12 (by decide)) +
     a8 • ((t - 1) • E 8 (by decide) + (3 ^ (2 * k) - t) • E 24 (by decide)) +
     a16 • ((t - 1) • E 16 (by decide) + (3 ^ (2 * k) - t) • E 48 (by decide))) := by
  rw [psi8Eis1_ge4]


/-- Explicit Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` for `a, b` even, `4 ∣ a + b` (`Prop. 4.1`). -/
noncomputable def psi8Eis1 (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  if h8 : 8 ≤ a + b then psi8Eis1_ge4 a b h8 h4 else psi8Eis1_wt2 a b (by omega)

/-- Unfolding lemma for `psi8Eis1`. -/
theorem psi8Eis1_def (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    psi8Eis1 a b hab4 h4 =
  if h8 : 8 ≤ a + b then psi8Eis1_ge4 a b h8 h4 else psi8Eis1_wt2 a b (by omega) := by
  rw [psi8Eis1]


/-- Weight-2 (`a + b = 4`) Eisenstein part of `φ(z)^a φ(3z)^b` built via `correctedE2`. -/
noncomputable def phiEis1_wt2 (a b : ℕ) (hab4 : a + b = 4) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4); let t : ℂ := (-3 : ℂ) ^ (a / 2)
  let den : ℂ := (2 ^ 2 - 1) * (3 ^ 2 - 1); let b1 := s / den; let b2 := -(1 + s) / den
  let b4 := 2 ^ 2 / den; let E := correctedE2At 12
  ModularForm.mcast (by omega : (2 : ℤ) = (a + b : ℤ) / 2)
    ((-(b1 * (t - 1)) / 1) • E 1 (by decide) + (-(b1 * (9 - t)) / 3) • E 3 (by decide) +
     (-(b2 * (t - 1)) / 2) • E 2 (by decide) + (-(b2 * (9 - t)) / 6) • E 6 (by decide) +
     (-(b4 * (t - 1)) / 4) • E 4 (by decide) + (-(b4 * (9 - t)) / 12) • E 12 (by decide))

/-- Unfolding lemma for `phiEis1_wt2`. -/
theorem phiEis1_wt2_def (a b : ℕ) (hab4 : a + b = 4) :
    phiEis1_wt2 a b hab4 =
  let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4); let t : ℂ := (-3 : ℂ) ^ (a / 2)
  let den : ℂ := (2 ^ 2 - 1) * (3 ^ 2 - 1); let b1 := s / den; let b2 := -(1 + s) / den
  let b4 := 2 ^ 2 / den; let E := correctedE2At 12
  ModularForm.mcast (by omega : (2 : ℤ) = (a + b : ℤ) / 2)
    ((-(b1 * (t - 1)) / 1) • E 1 (by decide) + (-(b1 * (9 - t)) / 3) • E 3 (by decide) +
     (-(b2 * (t - 1)) / 2) • E 2 (by decide) + (-(b2 * (9 - t)) / 6) • E 6 (by decide) +
     (-(b4 * (t - 1)) / 4) • E 4 (by decide) + (-(b4 * (9 - t)) / 12) • E 12 (by decide)) := by
  rw [phiEis1_wt2]


/-- Weight-`2k ≥ 4` (`a + b = 4k ≥ 8`) Eisenstein part of `φ(z)^a φ(3z)^b` (`Prop. 4.1`). -/
noncomputable def phiEis1_ge4 (a b : ℕ) (hab8 : 8 ≤ a + b) (h4 : 4 ∣ a + b) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
  let b1 := s / den; let b2 := -(1 + s) / den; let b4 := 2 ^ (2 * k) / den
  let E d hd := paperEis (N := 12) (2 * k) d (by omega) chi1 chi1 hd
    (chi1.generalizedBernoulli (2 * k))
  ModularForm.mcast (even_four_dvd_half h4)
    (b1 • ((t - 1) • E 1 (by decide) + (3 ^ (2 * k) - t) • E 3 (by decide)) +
     b2 • ((t - 1) • E 2 (by decide) + (3 ^ (2 * k) - t) • E 6 (by decide)) +
     b4 • ((t - 1) • E 4 (by decide) + (3 ^ (2 * k) - t) • E 12 (by decide)))

/-- Unfolding lemma for `phiEis1_ge4`. -/
theorem phiEis1_ge4_def (a b : ℕ) (hab8 : 8 ≤ a + b) (h4 : 4 ∣ a + b) :
    phiEis1_ge4 a b hab8 h4 =
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
  let b1 := s / den; let b2 := -(1 + s) / den; let b4 := 2 ^ (2 * k) / den
  let E d hd := paperEis (N := 12) (2 * k) d (by omega) chi1 chi1 hd
    (chi1.generalizedBernoulli (2 * k))
  ModularForm.mcast (even_four_dvd_half h4)
    (b1 • ((t - 1) • E 1 (by decide) + (3 ^ (2 * k) - t) • E 3 (by decide)) +
     b2 • ((t - 1) • E 2 (by decide) + (3 ^ (2 * k) - t) • E 6 (by decide)) +
     b4 • ((t - 1) • E 4 (by decide) + (3 ^ (2 * k) - t) • E 12 (by decide))) := by
  rw [phiEis1_ge4]


/-- Explicit Eisenstein part of `φ(z)^a φ(3z)^b` for `a, b` even, `4 ∣ a + b` (`Prop. 4.1`). -/
noncomputable def phiEis1 (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  if h8 : 8 ≤ a + b then phiEis1_ge4 a b h8 h4 else phiEis1_wt2 a b (by omega)

/-- Unfolding lemma for `phiEis1`. -/
theorem phiEis1_def (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    phiEis1 a b hab4 h4 =
  if h8 : 8 ≤ a + b then phiEis1_ge4 a b h8 h4 else phiEis1_wt2 a b (by omega) := by
  rw [phiEis1]


/-- Explicit Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` for `a, b` odd, `¬ 4 ∣ a + b` (`Prop. 4.2`). -/
noncomputable def psi8Eis3 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let den : ℂ := 2 ^ (2 * k + 1) + 1
  let a4 := (1 - s) / (2 ^ (4 * k + 2) * den); let a16 := -(1 : ℂ) / (2 ^ (2 * k + 1) * den)
  let a8 := (2 ^ (2 * k + 1) - (1 - s)) / (2 ^ (4 * k + 2) * den)
  let B := chiNeg3.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 48) (2 * k + 1) d hm chi1 chiNeg3 hd B
  let E2 d hd := paperEis (N := 48) (2 * k + 1) d hm chiNeg3 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (a4 • (E1 4 (by decide) - (s * t) • E2 4 (by decide)) +
     a8 • (E1 8 (by decide) - t • E2 8 (by decide)) +
     a16 • (E1 16 (by decide) + t • E2 16 (by decide)))

/-- Unfolding lemma for `psi8Eis3`. -/
theorem psi8Eis3_def (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    psi8Eis3 a b hab4 hab h4 =
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let den : ℂ := 2 ^ (2 * k + 1) + 1
  let a4 := (1 - s) / (2 ^ (4 * k + 2) * den); let a16 := -(1 : ℂ) / (2 ^ (2 * k + 1) * den)
  let a8 := (2 ^ (2 * k + 1) - (1 - s)) / (2 ^ (4 * k + 2) * den)
  let B := chiNeg3.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 48) (2 * k + 1) d hm chi1 chiNeg3 hd B
  let E2 d hd := paperEis (N := 48) (2 * k + 1) d hm chiNeg3 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (a4 • (E1 4 (by decide) - (s * t) • E2 4 (by decide)) +
     a8 • (E1 8 (by decide) - t • E2 8 (by decide)) +
     a16 • (E1 16 (by decide) + t • E2 16 (by decide))) := by
  rw [psi8Eis3]


/-- Explicit Eisenstein part of `φ(z)^a φ(3z)^b` for `a, b` odd, `¬ 4 ∣ a + b` (`Prop. 4.2`). -/
noncomputable def phiEis3 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let den : ℂ := 2 ^ (2 * k + 1) + 1
  let b1 := -s / den; let b2 := (1 + s) / den; let b4 := 2 ^ (2 * k + 1) / den
  let B := chiNeg3.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 12) (2 * k + 1) d hm chi1 chiNeg3 hd B
  let E2 d hd := paperEis (N := 12) (2 * k + 1) d hm chiNeg3 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (b1 • (E1 1 (by decide) + t • E2 1 (by decide)) +
     b2 • (E1 2 (by decide) - (s * t) • E2 2 (by decide)) +
     b4 • (E1 4 (by decide) + t • E2 4 (by decide)))

/-- Unfolding lemma for `phiEis3`. -/
theorem phiEis3_def (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    phiEis3 a b hab4 hab h4 =
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let den : ℂ := 2 ^ (2 * k + 1) + 1
  let b1 := -s / den; let b2 := (1 + s) / den; let b4 := 2 ^ (2 * k + 1) / den
  let B := chiNeg3.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 12) (2 * k + 1) d hm chi1 chiNeg3 hd B
  let E2 d hd := paperEis (N := 12) (2 * k + 1) d hm chiNeg3 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (b1 • (E1 1 (by decide) + t • E2 1 (by decide)) +
     b2 • (E1 2 (by decide) - (s * t) • E2 2 (by decide)) +
     b4 • (E1 4 (by decide) + t • E2 4 (by decide))) := by
  rw [phiEis3]


/-- Explicit Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` for `a, b` even,
`¬ 4 ∣ a + b` (`Prop. 4.3`). -/
noncomputable def psi8Eis4 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := 3 ^ (2 * k + 1) + 1
  let a2 := -(t - 1) / (2 ^ (4 * k + 2) * den); let a4 := (t - 1) / (2 ^ (4 * k + 2) * den)
  let a6 := (3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den)
  let a12 := -(3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den)
  let B := chiNeg4.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 48) (2 * k + 1) d hm chi1 chiNeg4 hd B
  let E2 d hd := paperEis (N := 48) (2 * k + 1) d hm chiNeg4 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (a2 • (E1 2 (by decide) + s • E2 2 (by decide)) +
     a4 • (E1 4 (by decide) + (s * 2 ^ (2 * k)) • E2 4 (by decide)) +
     a6 • (E1 6 (by decide) - s • E2 6 (by decide)) +
     a12 • (E1 12 (by decide) - (s * 2 ^ (2 * k)) • E2 12 (by decide)))

/-- Unfolding lemma for `psi8Eis4`. -/
theorem psi8Eis4_def (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    psi8Eis4 a b hab4 hab h4 =
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := 3 ^ (2 * k + 1) + 1
  let a2 := -(t - 1) / (2 ^ (4 * k + 2) * den); let a4 := (t - 1) / (2 ^ (4 * k + 2) * den)
  let a6 := (3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den)
  let a12 := -(3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den)
  let B := chiNeg4.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 48) (2 * k + 1) d hm chi1 chiNeg4 hd B
  let E2 d hd := paperEis (N := 48) (2 * k + 1) d hm chiNeg4 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (a2 • (E1 2 (by decide) + s • E2 2 (by decide)) +
     a4 • (E1 4 (by decide) + (s * 2 ^ (2 * k)) • E2 4 (by decide)) +
     a6 • (E1 6 (by decide) - s • E2 6 (by decide)) +
     a12 • (E1 12 (by decide) - (s * 2 ^ (2 * k)) • E2 12 (by decide))) := by
  rw [psi8Eis4]


/-- Explicit Eisenstein part of `φ(z)^a φ(3z)^b` for `a, b` even, `¬ 4 ∣ a + b` (`Prop. 4.3`). -/
noncomputable def phiEis4 (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := 3 ^ (2 * k + 1) + 1
  let b1 := -(t - 1) / den; let b3 := (3 ^ (2 * k + 1) + t) / den
  let B := chiNeg4.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 12) (2 * k + 1) d hm chi1 chiNeg4 hd B
  let E2 d hd := paperEis (N := 12) (2 * k + 1) d hm chiNeg4 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (b1 • (E1 1 (by decide) + (s * 2 ^ (2 * k)) • E2 1 (by decide)) +
     b3 • (E1 3 (by decide) - (s * 2 ^ (2 * k)) • E2 3 (by decide)))

/-- Unfolding lemma for `phiEis4`. -/
theorem phiEis4_def (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + b) :
    phiEis4 a b hab4 hab h4 =
  let k := (a + b - 2) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ (a / 2); let den : ℂ := 3 ^ (2 * k + 1) + 1
  let b1 := -(t - 1) / den; let b3 := (3 ^ (2 * k + 1) + t) / den
  let B := chiNeg4.generalizedBernoulli (2 * k + 1)
  let hm : 2 ≤ 2 * k + 1 := by have := odd_weight_ge_three hab4 hab h4; omega
  let E1 d hd := paperEis (N := 12) (2 * k + 1) d hm chi1 chiNeg4 hd B
  let E2 d hd := paperEis (N := 12) (2 * k + 1) d hm chiNeg4 chi1 hd B
  ModularForm.mcast (even_not_four_dvd_half (by omega) hab h4)
    (b1 • (E1 1 (by decide) + (s * 2 ^ (2 * k)) • E2 1 (by decide)) +
     b3 • (E1 3 (by decide) - (s * 2 ^ (2 * k)) • E2 3 (by decide))) := by
  rw [phiEis4]


/-- Explicit Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` for `a, b` odd, `4 ∣ a + b` (`Prop. 4.4`). -/
noncomputable def psi8Eis12 (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let a42 : ℂ := 1 / 2 ^ (4 * k)
  let a44 : ℂ := -1 / 2 ^ (4 * k); let a52 : ℂ := s / 2 ^ (4 * k)
  let a54 : ℂ := s / 2 ^ (2 * k + 1); let B := chi12.generalizedBernoulli (2 * k)
  let hm : 2 ≤ 2 * k := even_weight_ge_two hab4 h4
  let E112 d hd := paperEis (N := 48) (2 * k) d hm chi1 chi12 hd B
  let E34 d hd := paperEis (N := 48) (2 * k) d hm chiNeg3 chiNeg4 hd B
  let E43 d hd := paperEis (N := 48) (2 * k) d hm chiNeg4 chiNeg3 hd B
  let E121 d hd := paperEis (N := 48) (2 * k) d hm chi12 chi1 hd B
  ModularForm.mcast (even_four_dvd_half h4)
    (a42 • (E112 2 (by decide) - t • E34 2 (by decide)) +
     a44 • (E112 4 (by decide) + t • E34 4 (by decide)) +
     a52 • (E43 2 (by decide) - t • E121 2 (by decide)) +
     a54 • (E43 4 (by decide) + t • E121 4 (by decide)))

/-- Unfolding lemma for `psi8Eis12`. -/
theorem psi8Eis12_def (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    psi8Eis12 a b hab4 h4 =
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let a42 : ℂ := 1 / 2 ^ (4 * k)
  let a44 : ℂ := -1 / 2 ^ (4 * k); let a52 : ℂ := s / 2 ^ (4 * k)
  let a54 : ℂ := s / 2 ^ (2 * k + 1); let B := chi12.generalizedBernoulli (2 * k)
  let hm : 2 ≤ 2 * k := even_weight_ge_two hab4 h4
  let E112 d hd := paperEis (N := 48) (2 * k) d hm chi1 chi12 hd B
  let E34 d hd := paperEis (N := 48) (2 * k) d hm chiNeg3 chiNeg4 hd B
  let E43 d hd := paperEis (N := 48) (2 * k) d hm chiNeg4 chiNeg3 hd B
  let E121 d hd := paperEis (N := 48) (2 * k) d hm chi12 chi1 hd B
  ModularForm.mcast (even_four_dvd_half h4)
    (a42 • (E112 2 (by decide) - t • E34 2 (by decide)) +
     a44 • (E112 4 (by decide) + t • E34 4 (by decide)) +
     a52 • (E43 2 (by decide) - t • E121 2 (by decide)) +
     a54 • (E43 4 (by decide) + t • E121 4 (by decide))) := by
  rw [psi8Eis12]


/-- Explicit Eisenstein part of `φ(z)^a φ(3z)^b` for `a, b` odd, `4 ∣ a + b` (`Prop. 4.4`). -/
noncomputable def phiEis12 (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let b51 : ℂ := -s * 2 ^ (2 * k - 1)
  let B := chi12.generalizedBernoulli (2 * k); let hm : 2 ≤ 2 * k := even_weight_ge_two hab4 h4
  ModularForm.mcast (even_four_dvd_half h4)
    ((paperEis (N := 12) (2 * k) 1 hm chi1 chi12 (by decide) B +
      t • paperEis (N := 12) (2 * k) 1 hm chiNeg3 chiNeg4 (by decide) B) +
     b51 • (paperEis (N := 12) (2 * k) 1 hm chiNeg4 chiNeg3 (by decide) B +
      t • paperEis (N := 12) (2 * k) 1 hm chi12 chi1 (by decide) B))

/-- Unfolding lemma for `phiEis12`. -/
theorem phiEis12_def (a b : ℕ) (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + b) :
    phiEis12 a b hab4 h4 =
  let k := (a + b) / 4; let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b - 2) / 4)
  let t : ℂ := (-3 : ℂ) ^ ((a - 1) / 2); let b51 : ℂ := -s * 2 ^ (2 * k - 1)
  let B := chi12.generalizedBernoulli (2 * k); let hm : 2 ≤ 2 * k := even_weight_ge_two hab4 h4
  ModularForm.mcast (even_four_dvd_half h4)
    ((paperEis (N := 12) (2 * k) 1 hm chi1 chi12 (by decide) B +
      t • paperEis (N := 12) (2 * k) 1 hm chiNeg3 chiNeg4 (by decide) B) +
     b51 • (paperEis (N := 12) (2 * k) 1 hm chiNeg4 chiNeg3 (by decide) B +
      t • paperEis (N := 12) (2 * k) 1 hm chi12 chi1 (by decide) B)) := by
  rw [phiEis12]


/-- Unified Eisenstein part of `Ψ₈(z)^a Ψ₈(3z)^b` for all `4 ≤ a + b`, `Even (a + b)`. -/
noncomputable def psi8Eis (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    ModularForm ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  if Even a then if h4 : 4 ∣ a + b then psi8Eis1 a b hab4 h4 else psi8Eis4 a b hab4 hab h4
  else if h4 : 4 ∣ a + b then psi8Eis12 a b hab4 h4 else psi8Eis3 a b hab4 hab h4

/-- Unfolding lemma for `psi8Eis`. -/
theorem psi8Eis_def (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    psi8Eis a b hab4 hab =
  if Even a then if h4 : 4 ∣ a + b then psi8Eis1 a b hab4 h4 else psi8Eis4 a b hab4 hab h4
  else if h4 : 4 ∣ a + b then psi8Eis12 a b hab4 h4 else psi8Eis3 a b hab4 hab h4 := by
  rw [psi8Eis]


/-- Unified Eisenstein part of `φ(z)^a φ(3z)^b` for all `4 ≤ a + b`, `Even (a + b)`. -/
noncomputable def phiEis (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    ModularForm ((Gamma1 12).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
  if Even a then if h4 : 4 ∣ a + b then phiEis1 a b hab4 h4 else phiEis4 a b hab4 hab h4
  else if h4 : 4 ∣ a + b then phiEis12 a b hab4 h4 else phiEis3 a b hab4 hab h4

/-- Unfolding lemma for `phiEis`. -/
theorem phiEis_def (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    phiEis a b hab4 hab =
  if Even a then if h4 : 4 ∣ a + b then phiEis1 a b hab4 h4 else phiEis4 a b hab4 hab h4
  else if h4 : 4 ∣ a + b then phiEis12 a b hab4 h4 else phiEis3 a b hab4 hab h4 := by
  rw [phiEis]


/-! ### Nebentypus and Eisenstein-subspace memberships -/

private lemma mem_char_chi1 {N : ℕ} [NeZero N] {m d : ℕ} {hm : 2 ≤ m} {hd : d * (1 * 1) ∣ N}
    {B : ℂ} : paperEis m d hm chi1 chi1 hd B ∈
      TauCeti.modFormCharSpace (m : ℤ) (1 : (ZMod N)ˣ →* ℂˣ) :=
  paperEis_mem_modFormCharSpace_of m d hm chi1 chi1 hd B
    (by rw [chi1_eq_one, map_one, one_mul]; ext x; simp)
private lemma mem_char_l {N v m d : ℕ} [NeZero N] {hm : 2 ≤ m} (ψ : DirichletCharacter ℂ v)
    {hv : v ∣ N} {hd : d * (1 * v) ∣ N} {B : ℂ} :
    paperEis m d hm chi1 ψ hd B ∈ TauCeti.modFormCharSpace (m : ℤ) (ψ.changeLevel hv).toUnitHom :=
  paperEis_mem_modFormCharSpace_of m d hm chi1 ψ hd B (by rw [chi1_eq_one, map_one, one_mul])
private lemma mem_char_r {N u m d : ℕ} [NeZero N] {hm : 2 ≤ m} (ε : DirichletCharacter ℂ u)
    {hu : u ∣ N} {hd : d * (u * 1) ∣ N} {B : ℂ} :
    paperEis m d hm ε chi1 hd B ∈ TauCeti.modFormCharSpace (m : ℤ) (ε.changeLevel hu).toUnitHom :=
  paperEis_mem_modFormCharSpace_of m d hm ε chi1 hd B (by rw [chi1_eq_one, map_one, mul_one])
private lemma mem_char_34 {N m d : ℕ} [NeZero N] {hm : 2 ≤ m} {h12 : 12 ∣ N}
    {hd : d * (3 * 4) ∣ N} {B : ℂ} : paperEis m d hm chiNeg3 chiNeg4 hd B ∈
      TauCeti.modFormCharSpace (m : ℤ) (chi12.changeLevel h12).toUnitHom :=
  paperEis_mem_modFormCharSpace_of m d hm chiNeg3 chiNeg4 hd B (congrArg MulChar.toUnitHom <| by
    rw [← chiNeg3_mul_chiNeg4, map_mul, ← DirichletCharacter.changeLevel_trans chiNeg3 _ h12,
      ← DirichletCharacter.changeLevel_trans chiNeg4 _ h12])
private lemma mem_char_43 {N m d : ℕ} [NeZero N] {hm : 2 ≤ m} {h12 : 12 ∣ N}
    {hd : d * (4 * 3) ∣ N} {B : ℂ} : paperEis m d hm chiNeg4 chiNeg3 hd B ∈
      TauCeti.modFormCharSpace (m : ℤ) (chi12.changeLevel h12).toUnitHom :=
  paperEis_mem_modFormCharSpace_of m d hm chiNeg4 chiNeg3 hd B (congrArg MulChar.toUnitHom <| by
    rw [mul_comm, ← chiNeg3_mul_chiNeg4, map_mul,
      ← DirichletCharacter.changeLevel_trans chiNeg4 _ h12,
      ← DirichletCharacter.changeLevel_trans chiNeg3 _ h12])

/-- Nebentypus membership of `psi8Eis a b hab4 hab` matching `(2.4)`. -/
theorem psi8Eis_mem_modFormCharSpace (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    psi8Eis a b hab4 hab ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2) (targetChar48 a b).toUnitHom := by
  rw [psi8Eis]; split_ifs with ha h4 h4
  · rw [targetChar48_toUnitHom_case1 ha h4, psi8Eis1]; split_ifs
    · rw [psi8Eis1_ge4]; refine mcast_mem_modFormCharSpace _ ?_
      repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem | exact mem_char_chi1)
    · rw [psi8Eis1_wt2]; refine mcast_mem_modFormCharSpace _ ?_
      repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
        exact correctedE2At_mem_modFormCharSpace 48 _ _)
  · rw [targetChar48_toUnitHom_case4 ha hab h4, psi8Eis4]; refine mcast_mem_modFormCharSpace _ ?_
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact mem_char_l chiNeg4 | exact mem_char_r chiNeg4)
  · rw [targetChar48_toUnitHom_case12 (Nat.not_even_iff_odd.mp ha) h4, psi8Eis12]
    refine mcast_mem_modFormCharSpace _ ?_
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact mem_char_l chi12 | exact mem_char_r chi12 | exact mem_char_34 | exact mem_char_43)
  · rw [targetChar48_toUnitHom_case3 (Nat.not_even_iff_odd.mp ha) hab h4, psi8Eis3]
    refine mcast_mem_modFormCharSpace _ ?_
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact mem_char_l chiNeg3 | exact mem_char_r chiNeg3)

/-- Nebentypus membership of `phiEis a b hab4 hab` matching `(2.5)`. -/
theorem phiEis_mem_modFormCharSpace (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    phiEis a b hab4 hab ∈
      TauCeti.modFormCharSpace ((a + b : ℤ) / 2) (targetChar12 a b).toUnitHom := by
  rw [phiEis]; split_ifs with ha h4 h4
  · rw [targetChar12_toUnitHom_case1 ha h4, phiEis1]; split_ifs
    · rw [phiEis1_ge4]; refine mcast_mem_modFormCharSpace _ ?_
      repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem | exact mem_char_chi1)
    · rw [phiEis1_wt2]; refine mcast_mem_modFormCharSpace _ ?_
      repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
        exact correctedE2At_mem_modFormCharSpace 12 _ _)
  · rw [targetChar12_toUnitHom_case4 ha hab h4, phiEis4]; refine mcast_mem_modFormCharSpace _ ?_
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact mem_char_l chiNeg4 | exact mem_char_r chiNeg4)
  · rw [targetChar12_toUnitHom_case12 (Nat.not_even_iff_odd.mp ha) h4, phiEis12, show
      chi12.toUnitHom = (chi12.changeLevel (dvd_refl 12)).toUnitHom by
        rw [DirichletCharacter.changeLevel_self]]
    refine mcast_mem_modFormCharSpace _ ?_
    repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact mem_char_l chi12 | exact mem_char_r chi12 | exact mem_char_34 | exact mem_char_43)
  · rw [targetChar12_toUnitHom_case3 (Nat.not_even_iff_odd.mp ha) hab h4, phiEis3]
    refine mcast_mem_modFormCharSpace _ ?_
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact mem_char_l chiNeg3 | exact mem_char_r chiNeg3)

/-- Eisenstein-subspace membership of `psi8Eis` for `a + b ≥ 6` (`weight ≥ 3`). -/
theorem psi8Eis_mem_eisensteinSubspace {a b : ℕ} (hab6 : 6 ≤ a + b) (hab : Even (a + b))
    (hw : 3 ≤ (((a + b) / 2 : ℕ) : ℤ)) :
    (⟨ModularForm.mcast (by obtain ⟨m, hm⟩ := hab; omega :
          (a + b : ℤ) / 2 = (((a + b) / 2 : ℕ) : ℤ)) (psi8Eis a b (by omega) hab),
        mcast_mem_modFormCharSpace _ (psi8Eis_mem_modFormCharSpace a b (by omega) hab)⟩ :
      TauCeti.modFormCharSpace (((a + b) / 2 : ℕ) : ℤ) (targetChar48 a b).toUnitHom) ∈
      TauCeti.eisensteinSubspace (targetChar48 a b).toUnitHom hw := by
  rw [TauCeti.eisensteinSubspace_eq_comap_congruenceEisensteinSubspace, Submodule.mem_comap,
    Submodule.coe_subtype]; dsimp only; rw [psi8Eis]
  split_ifs with ha h4 h4 <;>
    [rw [psi8Eis1, dite_eq_left (by obtain ⟨k, hk⟩ := h4; omega), psi8Eis1_ge4];
     rw [psi8Eis4]; rw [psi8Eis12]; rw [psi8Eis3]] <;>
    · rw [mcast_trans_eq]; refine mcast_mem_congrEis (by omega) hw _ ?_
      repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem |
        apply Submodule.smul_mem | apply paperEis_mem_congrEis)

/-- Eisenstein-subspace membership of `phiEis` for `a + b ≥ 6` (`weight ≥ 3`). -/
theorem phiEis_mem_eisensteinSubspace {a b : ℕ} (hab6 : 6 ≤ a + b) (hab : Even (a + b))
    (hw : 3 ≤ (((a + b) / 2 : ℕ) : ℤ)) :
    (⟨ModularForm.mcast (by obtain ⟨m, hm⟩ := hab; omega :
          (a + b : ℤ) / 2 = (((a + b) / 2 : ℕ) : ℤ)) (phiEis a b (by omega) hab),
        mcast_mem_modFormCharSpace _ (phiEis_mem_modFormCharSpace a b (by omega) hab)⟩ :
      TauCeti.modFormCharSpace (((a + b) / 2 : ℕ) : ℤ) (targetChar12 a b).toUnitHom) ∈
      TauCeti.eisensteinSubspace (targetChar12 a b).toUnitHom hw := by
  rw [TauCeti.eisensteinSubspace_eq_comap_congruenceEisensteinSubspace, Submodule.mem_comap,
    Submodule.coe_subtype]; dsimp only; rw [phiEis]
  split_ifs with ha h4 h4 <;>
    [rw [phiEis1, dite_eq_left (by obtain ⟨k, hk⟩ := h4; omega), phiEis1_ge4];
     rw [phiEis4]; rw [phiEis12]; rw [phiEis3]] <;>
    · rw [mcast_trans_eq]; refine mcast_mem_congrEis (by omega) hw _ ?_
      repeat (first | apply Submodule.smul_mem | apply Submodule.sub_mem |
        apply Submodule.add_mem | apply paperEis_mem_congrEis)

private lemma g2_112 {N m t : ℕ} [NeZero N] (hm2 : m = 2) {hm : 2 ≤ m} {ht : t * (1 * 12) ∣ N}
    {B : ℂ} : ModularForm.mcast (by subst hm2; rfl : (m : ℤ) = 2)
      (paperEis (N := N) m t hm chi1 chi12 ht B) ∈
      TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) :=
  paperEis_mem_congrG2 hm2 chi1_isPrimitive chi12_isPrimitive
    (by rw [chi1_apply, one_mul, chi12_neg_one]) (Or.inr chi12_ne_one) B
private lemma g2_34 {N m t : ℕ} [NeZero N] (hm2 : m = 2) {hm : 2 ≤ m} {ht : t * (3 * 4) ∣ N}
    {B : ℂ} : ModularForm.mcast (by subst hm2; rfl : (m : ℤ) = 2)
      (paperEis (N := N) m t hm chiNeg3 chiNeg4 ht B) ∈
      TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) :=
  paperEis_mem_congrG2 hm2 chiNeg3_isPrimitive chiNeg4_isPrimitive
    (by simp [chiNeg3_neg_one, chiNeg4_neg_one]) (Or.inl chiNeg3_ne_one) B
private lemma g2_43 {N m t : ℕ} [NeZero N] (hm2 : m = 2) {hm : 2 ≤ m} {ht : t * (4 * 3) ∣ N}
    {B : ℂ} : ModularForm.mcast (by subst hm2; rfl : (m : ℤ) = 2)
      (paperEis (N := N) m t hm chiNeg4 chiNeg3 ht B) ∈
      TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) :=
  paperEis_mem_congrG2 hm2 chiNeg4_isPrimitive chiNeg3_isPrimitive
    (by simp [chiNeg4_neg_one, chiNeg3_neg_one]) (Or.inr chiNeg3_ne_one) B
private lemma g2_121 {N m t : ℕ} [NeZero N] (hm2 : m = 2) {hm : 2 ≤ m} {ht : t * (12 * 1) ∣ N}
    {B : ℂ} : ModularForm.mcast (by subst hm2; rfl : (m : ℤ) = 2)
      (paperEis (N := N) m t hm chi12 chi1 ht B) ∈
      TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) :=
  paperEis_mem_congrG2 hm2 chi12_isPrimitive chi1_isPrimitive
    (by rw [chi12_neg_one, chi1_apply, mul_one]) (Or.inl chi12_ne_one) B

/-- Weight-2 Eisenstein-subspace membership of `psi8Eis` for `a + b = 4`. -/
theorem psi8Eis_mem_weightTwoEisensteinSubspace {a b : ℕ} (hab4 : a + b = 4)
    (hab : Even (a + b)) :
    (⟨ModularForm.mcast (by omega : (a + b : ℤ) / 2 = 2) (psi8Eis a b (by omega) hab),
        mcast_mem_modFormCharSpace _ (psi8Eis_mem_modFormCharSpace a b (by omega) hab)⟩ :
      TauCeti.modFormCharSpace 2 (targetChar48 a b).toUnitHom) ∈
      TauCeti.weightTwoEisensteinSubspace (targetChar48 a b).toUnitHom := by
  rw [TauCeti.weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace, Submodule.mem_comap,
    Submodule.coe_subtype]; dsimp only; rw [psi8Eis]; have h4 : 4 ∣ a + b := ⟨1, by omega⟩
  have hm2 : 2 * ((a + b) / 4) = 2 := by omega
  split_ifs with ha
  · rw [psi8Eis1, dite_eq_right (by omega), psi8Eis1_wt2, mcast_trans_eq, mcast_rfl]
    repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact correctedE2At_mem_congrG2 48 _ _)
  · rw [psi8Eis12, mcast_trans_eq]; simp only [mcast_add, mcast_sub, mcast_smul]
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact g2_112 hm2 | exact g2_34 hm2 | exact g2_43 hm2 | exact g2_121 hm2)

/-- Weight-2 Eisenstein-subspace membership of `phiEis` for `a + b = 4`. -/
theorem phiEis_mem_weightTwoEisensteinSubspace {a b : ℕ} (hab4 : a + b = 4)
    (hab : Even (a + b)) :
    (⟨ModularForm.mcast (by omega : (a + b : ℤ) / 2 = 2) (phiEis a b (by omega) hab),
        mcast_mem_modFormCharSpace _ (phiEis_mem_modFormCharSpace a b (by omega) hab)⟩ :
      TauCeti.modFormCharSpace 2 (targetChar12 a b).toUnitHom) ∈
      TauCeti.weightTwoEisensteinSubspace (targetChar12 a b).toUnitHom := by
  rw [TauCeti.weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace, Submodule.mem_comap,
    Submodule.coe_subtype]; dsimp only; rw [phiEis]; have h4 : 4 ∣ a + b := ⟨1, by omega⟩
  have hm2 : 2 * ((a + b) / 4) = 2 := by omega
  split_ifs with ha
  · rw [phiEis1, dite_eq_right (by omega), phiEis1_wt2, mcast_trans_eq, mcast_rfl]
    repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact correctedE2At_mem_congrG2 12 _ _)
  · rw [phiEis12, mcast_trans_eq]; simp only [mcast_add, mcast_smul]
    repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact g2_112 hm2 | exact g2_34 hm2 | exact g2_43 hm2 | exact g2_121 hm2)

/-! ### `q`-Expansion Verification (`qExpansion_psi8Eis_coeff` and `qExpansion_phiEis_coeff`) -/

private lemma two_pow_sub_one_ne_zeroC {k : ℕ} (hk : 0 < k) : (2 : ℂ) ^ k - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_pow hk.ne' (by decide : 1 < 2)).ne')
private lemma three_pow_sub_one_ne_zeroC {k : ℕ} (hk : 0 < k) : (3 : ℂ) ^ k - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_pow hk.ne' (by decide : 1 < 3)).ne')
private lemma two_pow_add_one_ne_zeroC (k : ℕ) : (2 : ℂ) ^ k + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (2 ^ k)
/-- Weight-2 constant-term and `E₂` cancellation identities for `a` even, `a + b = 4`. -/
theorem wt2_annihilate (a b : ℕ) (ha : Even a) (hab4 : a + b = 4) :
    let s : ℂ := (-1 : ℂ) ^ ((a + 3 * b) / 4); let t : ℂ := (-3 : ℂ) ^ (a / 2)
    let den : ℂ := (2 ^ 2 - 1) * (3 ^ 2 - 1); let a4 := (s - 1) / (2 ^ 4 * den)
    let a8 := (2 ^ 2 + 1 - s) / (2 ^ 4 * den); let a16 := -(2 ^ 2) / (2 ^ 4 * den)
    let b1 := s / den; let b2 := -(1 + s) / den; let b4 := 2 ^ 2 / den
    ((a4 / 4 + a8 / 8 + a16 / 16) * (t - 1) + (a4 / 12 + a8 / 24 + a16 / 48) * (3 ^ 2 - t) = 0) ∧
      (a4 * (t - 1) + a4 * (3 ^ 2 - t) + a8 * (t - 1) + a8 * (3 ^ 2 - t) +
        a16 * (t - 1) + a16 * (3 ^ 2 - t) = 0) ∧
      ((b1 + b2 / 2 + b4 / 4) * (t - 1) + (b1 / 3 + b2 / 6 + b4 / 12) * (3 ^ 2 - t) = 0) ∧
      (b1 * (t - 1) + b1 * (3 ^ 2 - t) + b2 * (t - 1) + b2 * (3 ^ 2 - t) +
        b4 * (t - 1) + b4 * (3 ^ 2 - t) = 1) := by
  have h : (a = 0 ∧ b = 4) ∨ (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 0) := by obtain ⟨u, rfl⟩ := ha; omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
private lemma neg_one_pow_two_mul_int (k : ℕ) : (-1 : ℂ) ^ ((2 * k : ℕ) : ℤ) = 1 := by
  rw [zpow_natCast, pow_mul, neg_one_sq, one_pow]
private lemma neg_one_pow_two_mul_add_one_int (k : ℕ) : (-1 : ℂ) ^ ((2 * k + 1 : ℕ) : ℤ) = -1 := by
  rw [zpow_natCast, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
private noncomputable def qPRhs {u v w : ℕ} [NeZero w] (m t n : ℕ) (εℚ : DirichletCharacter ℚ u)
    (ψℚ : DirichletCharacter ℚ v) (χℚ : DirichletCharacter ℚ w) : ℂ :=
  -(2 * (m : ℂ) / (χℚ.generalizedBernoulli m : ℂ)) *
    ((if t ∣ n then sigmaTwistedRat (m - 1) εℚ ψℚ (n / t) else 0 : ℚ) : ℂ)
private lemma qC_of {N u v w : ℕ} [NeZero N] [NeZero v] [NeZero w] (m t : ℕ)
    (hm : 2 ≤ m) (εℚ : DirichletCharacter ℚ u) (ψℚ : DirichletCharacter ℚ v)
    (χℚ : DirichletCharacter ℚ w) (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (χ : DirichletCharacter ℂ w) (hε : εℚ.ringHomComp (algebraMap ℚ ℂ) = ε)
    (hψc : ψℚ.ringHomComp (algebraMap ℚ ℂ) = ψ)
    (hB : (χℚ.generalizedBernoulli m : ℂ) = χ.generalizedBernoulli m) (htuv : t * (u * v) ∣ N)
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (hψ : ψ.IsPrimitive) (hB0 : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m) (n : ℕ) :
    qCoeff (N := N) n (paperEis m t hm ε ψ htuv (χ.generalizedBernoulli m)) =
      if n = 0 then (if u = 1 then 1 else 0) else qPRhs m t n εℚ ψℚ χℚ := by
  rw [qCoeff_apply]; rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left_iff.mpr (absurd rfl ·)]
    exact qExpansion_paperEis_coeff_zero m t hm ε ψ htuv h2 hpar hψ hB0 hu1
  · rw [ite_eq_right_iff.mpr (absurd · hn),
      qExpansion_paperEis_coeff m t hm ε ψ htuv h2 hpar hψ _ hn, ← hB, qPRhs]
    split_ifs <;> simp [coe_sigmaTwistedRat, hε, hψc]
private lemma qCoeff_correctedE2At_zero (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    qCoeff (N := N) 0 (correctedE2At N d hd) = 1 - (d : ℂ) := by
  rw [qCoeff_apply, qExpansion_correctedE2At_coeff N d hd 0, ite_eq_left_iff.mpr (absurd rfl ·)]
private lemma qCoeff_correctedE2At_pos (N d : ℕ) [NeZero N] (hd : d ∣ N) {n : ℕ} (hn : n ≠ 0) :
    qCoeff (N := N) n (correctedE2At N d hd) = -24 * ((σ 1 n : ℂ) -
      (d : ℂ) * ((if d ∣ n then ((σ 1 (n / d) : ℕ) : ℚ) else 0 : ℚ) : ℂ)) := by
  rw [qCoeff_apply, qExpansion_correctedE2At_coeff N d hd n, ite_eq_right_iff.mpr (absurd · hn)]
  split_ifs <;> push_cast <;> ring
private lemma qC_l {N v m t : ℕ} [NeZero N] [NeZero v] (hm : 2 ≤ m) (ψℚ : DirichletCharacter ℚ v)
    (ψ : DirichletCharacter ℂ v) (hψc : ψℚ.ringHomComp (algebraMap ℚ ℂ) = ψ)
    (hB : (ψℚ.generalizedBernoulli m : ℂ) = ψ.generalizedBernoulli m) (ht : t * (1 * v) ∣ N)
    (h2 : m = 2 → ψ ≠ 1) (hpar : ψ (-1) = (-1 : ℂ) ^ (m : ℤ)) (hψ : ψ.IsPrimitive)
    (hB0 : ψ.generalizedBernoulli m ≠ 0) (n : ℕ) : qCoeff (N := N) n (paperEis m t hm chi1 ψ ht
      (ψ.generalizedBernoulli m)) = if n = 0 then 1 else qPRhs m t n chi1Rat ψℚ ψℚ := by
  simpa using qC_of m t hm chi1Rat ψℚ ψℚ chi1 ψ ψ chi1Rat_ringHomComp hψc hB ht
    (fun hm2 ↦ Or.inr (h2 hm2)) (by rw [chi1_apply, one_mul, hpar]) hψ hB0 (fun _ ↦ rfl) n
private lemma qC_r {N u w m t : ℕ} [NeZero N] [NeZero w] (hm : 2 ≤ m) (hu : u ≠ 1)
    (εℚ : DirichletCharacter ℚ u) (χℚ : DirichletCharacter ℚ w) (ε : DirichletCharacter ℂ u)
    (χ : DirichletCharacter ℂ w) (hεc : εℚ.ringHomComp (algebraMap ℚ ℂ) = ε)
    (hB : (χℚ.generalizedBernoulli m : ℂ) = χ.generalizedBernoulli m) (ht : t * (u * 1) ∣ N)
    (h2 : m = 2 → ε ≠ 1) (hpar : ε (-1) = (-1 : ℂ) ^ (m : ℤ))
    (hB0 : χ.generalizedBernoulli m ≠ 0) (n : ℕ) : qCoeff (N := N) n (paperEis m t hm ε chi1 ht
      (χ.generalizedBernoulli m)) = if n = 0 then 0 else qPRhs m t n εℚ chi1Rat χℚ := by
  rw [qC_of m t hm εℚ chi1Rat χℚ ε chi1 χ hεc chi1Rat_ringHomComp hB ht
    (fun hm2 ↦ Or.inl (h2 hm2)) (by rw [chi1_apply, mul_one, hpar]) chi1_isPrimitive hB0
    (absurd · hu) n, ite_eq_right_iff.mpr (absurd · hu)]
private lemma qC_p12 {N u v k t : ℕ} [NeZero N] [NeZero v] (hk1 : 1 ≤ k) {hk : 2 ≤ 2 * k}
    (hu : u ≠ 1) (εℚ : DirichletCharacter ℚ u) (ψℚ : DirichletCharacter ℚ v)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hε : εℚ.ringHomComp (algebraMap ℚ ℂ) = ε) (hψc : ψℚ.ringHomComp (algebraMap ℚ ℂ) = ψ)
    {ht : t * (u * v) ∣ N} (h2 : ε ≠ 1 ∨ ψ ≠ 1) (hpar : ε (-1) * ψ (-1) = 1)
    (hψ : ψ.IsPrimitive) (n : ℕ) : qCoeff (N := N) n (paperEis (2 * k) t hk ε ψ ht
      (chi12.generalizedBernoulli (2 * k))) =
      if n = 0 then 0 else qPRhs (2 * k) t n εℚ ψℚ chi12Rat := by
  rw [qC_of _ t hk εℚ ψℚ chi12Rat ε ψ chi12 hε hψc (coe_chi12Rat_generalizedBernoulli _) ht
    (fun _ ↦ h2) (by rw [hpar, neg_one_pow_two_mul_int]) hψ
    (chi12_generalizedBernoulli_ne_zero hk1) (absurd · hu) n, ite_eq_right_iff.mpr (absurd · hu)]
private lemma qC11 {N k t} [NeZero N] (hk2 : 2 ≤ k) {hk : 2 ≤ 2 * k} {ht : t * (1 * 1) ∣ N} (n) :
    qCoeff (N := N) n (paperEis (2 * k) t hk chi1 chi1 ht (chi1.generalizedBernoulli (2 * k))) =
      if n = 0 then 1 else qPRhs (2 * k) t n chi1Rat chi1Rat chi1Rat :=
  qC_l hk chi1Rat chi1 chi1Rat_ringHomComp (coe_chi1Rat_generalizedBernoulli _) ht (by omega)
    (by rw [chi1_apply, neg_one_pow_two_mul_int]) chi1_isPrimitive
    (chi1_generalizedBernoulli_ne_zero (by omega)) n
private lemma qC3_l {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (1 * 3) ∣ N} (n) :
    qCoeff (N := N) n (paperEis (2 * k + 1) t hk chi1 chiNeg3 ht (chiNeg3.generalizedBernoulli
      (2 * k + 1))) = if n = 0 then 1 else qPRhs (2 * k + 1) t n chi1Rat chiNeg3Rat chiNeg3Rat :=
  qC_l hk chiNeg3Rat chiNeg3 chiNeg3Rat_ringHomComp (coe_chiNeg3Rat_generalizedBernoulli _) ht
    (by omega) (by rw [chiNeg3_neg_one, neg_one_pow_two_mul_add_one_int]) chiNeg3_isPrimitive
    (chiNeg3_generalizedBernoulli_ne_zero _) n
private lemma qC3_r {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (3 * 1) ∣ N} (n) :
    qCoeff (N := N) n (paperEis (2 * k + 1) t hk chiNeg3 chi1 ht (chiNeg3.generalizedBernoulli
      (2 * k + 1))) = if n = 0 then 0 else qPRhs (2 * k + 1) t n chiNeg3Rat chi1Rat chiNeg3Rat :=
  qC_r hk (by decide) chiNeg3Rat chiNeg3Rat chiNeg3 chiNeg3 chiNeg3Rat_ringHomComp
    (coe_chiNeg3Rat_generalizedBernoulli _) ht (by omega)
    (by rw [chiNeg3_neg_one, neg_one_pow_two_mul_add_one_int])
    (chiNeg3_generalizedBernoulli_ne_zero _) n
private lemma qC4_l {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (1 * 4) ∣ N} (n) :
    qCoeff (N := N) n (paperEis (2 * k + 1) t hk chi1 chiNeg4 ht (chiNeg4.generalizedBernoulli
      (2 * k + 1))) = if n = 0 then 1 else qPRhs (2 * k + 1) t n chi1Rat chiNeg4Rat chiNeg4Rat :=
  qC_l hk chiNeg4Rat chiNeg4 chiNeg4Rat_ringHomComp (coe_chiNeg4Rat_generalizedBernoulli _) ht
    (by omega) (by rw [chiNeg4_neg_one, neg_one_pow_two_mul_add_one_int]) chiNeg4_isPrimitive
    (chiNeg4_generalizedBernoulli_ne_zero _) n
private lemma qC4_r {N k t} [NeZero N] {hk : 2 ≤ 2 * k + 1} {ht : t * (4 * 1) ∣ N} (n) :
    qCoeff (N := N) n (paperEis (2 * k + 1) t hk chiNeg4 chi1 ht (chiNeg4.generalizedBernoulli
      (2 * k + 1))) = if n = 0 then 0 else qPRhs (2 * k + 1) t n chiNeg4Rat chi1Rat chiNeg4Rat :=
  qC_r hk (by decide) chiNeg4Rat chiNeg4Rat chiNeg4 chiNeg4 chiNeg4Rat_ringHomComp
    (coe_chiNeg4Rat_generalizedBernoulli _) ht (by omega)
    (by rw [chiNeg4_neg_one, neg_one_pow_two_mul_add_one_int])
    (chiNeg4_generalizedBernoulli_ne_zero _) n
private lemma qC12_1 {N k t} [NeZero N] (hk1 : 1 ≤ k) {hk : 2 ≤ 2 * k} {ht : t * (1 * 12) ∣ N}
    (n) : qCoeff (N := N) n (paperEis (2 * k) t hk chi1 chi12 ht
      (chi12.generalizedBernoulli (2 * k))) =
      if n = 0 then 1 else qPRhs (2 * k) t n chi1Rat chi12Rat chi12Rat :=
  qC_l hk chi12Rat chi12 chi12Rat_ringHomComp (coe_chi12Rat_generalizedBernoulli _) ht
    (fun _ ↦ chi12_ne_one) (by rw [chi12_neg_one, neg_one_pow_two_mul_int]) chi12_isPrimitive
    (chi12_generalizedBernoulli_ne_zero hk1) n
private lemma qC12_34 {N k t} [NeZero N] (hk1 : 1 ≤ k) {hk : 2 ≤ 2 * k} {ht : t * (3 * 4) ∣ N}
    (n) : qCoeff (N := N) n (paperEis (2 * k) t hk chiNeg3 chiNeg4 ht
      (chi12.generalizedBernoulli (2 * k))) =
      if n = 0 then 0 else qPRhs (2 * k) t n chiNeg3Rat chiNeg4Rat chi12Rat :=
  qC_p12 hk1 (by decide) chiNeg3Rat chiNeg4Rat chiNeg3 chiNeg4 chiNeg3Rat_ringHomComp
    chiNeg4Rat_ringHomComp (Or.inl chiNeg3_ne_one) (by simp [chiNeg3_neg_one, chiNeg4_neg_one])
    chiNeg4_isPrimitive n
private lemma qC12_43 {N k t} [NeZero N] (hk1 : 1 ≤ k) {hk : 2 ≤ 2 * k} {ht : t * (4 * 3) ∣ N}
    (n) : qCoeff (N := N) n (paperEis (2 * k) t hk chiNeg4 chiNeg3 ht
      (chi12.generalizedBernoulli (2 * k))) =
      if n = 0 then 0 else qPRhs (2 * k) t n chiNeg4Rat chiNeg3Rat chi12Rat :=
  qC_p12 hk1 (by decide) chiNeg4Rat chiNeg3Rat chiNeg4 chiNeg3 chiNeg4Rat_ringHomComp
    chiNeg3Rat_ringHomComp (Or.inr chiNeg3_ne_one) (by simp [chiNeg4_neg_one, chiNeg3_neg_one])
    chiNeg3_isPrimitive n
private lemma qC12_121 {N k t} [NeZero N] (hk1 : 1 ≤ k) {hk : 2 ≤ 2 * k} {ht : t * (12 * 1) ∣ N}
    (n) : qCoeff (N := N) n (paperEis (2 * k) t hk chi12 chi1 ht
      (chi12.generalizedBernoulli (2 * k))) =
      if n = 0 then 0 else qPRhs (2 * k) t n chi12Rat chi1Rat chi12Rat :=
  qC_r hk (by decide) chi12Rat chi12Rat chi12 chi12 chi12Rat_ringHomComp
    (coe_chi12Rat_generalizedBernoulli _) ht (fun _ ↦ chi12_ne_one)
    (by rw [chi12_neg_one, neg_one_pow_two_mul_int]) (chi12_generalizedBernoulli_ne_zero hk1) n

/-- The `m`-th `q`-expansion coefficient of `psi8Eis a b hab4 hab` equals `αₘ` for all `m`. -/
theorem qExpansion_psi8Eis_coeff (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (m : ℕ) :
    (qExpansion 1 (psi8Eis a b hab4 hab)).coeff m = (alpha a b m : ℂ) := by
  rw [← qCoeff_apply, psi8Eis]; split_ifs with ha h4 h4 <;> rcases eq_or_ne m 0 with rfl | hm
  · rw [alpha_zero, Rat.cast_zero]; by_cases h8 : 8 ≤ a + b
    · have hk2 : 2 ≤ (a + b) / 4 := by omega
      rw [psi8Eis1, dite_eq_left h8, psi8Eis1_ge4, qCoeff_mcast]
      simp only [map_add, map_smul, smul_eq_mul, qC11 hk2, ite_true]
      field_simp [two_pow_sub_one_ne_zeroC (by omega : 0 < 2 * ((a + b) / 4)),
        three_pow_sub_one_ne_zeroC (by omega : 0 < 2 * ((a + b) / 4))]; ring
    · rw [psi8Eis1, dite_eq_right h8, psi8Eis1_wt2, qCoeff_mcast]
      obtain ⟨h0, h1, -, -⟩ := wt2_annihilate a b ha (by omega)
      simp only [map_add, map_smul, smul_eq_mul, qCoeff_correctedE2At_zero]
      linear_combination -h0 + h1
  · rw [alpha_of_even_four_dvd hab4 ha h4 hm]; by_cases h8 : 8 ≤ a + b
    · have hk2 : 2 ≤ (a + b) / 4 := by omega
      rw [psi8Eis1, dite_eq_left h8, psi8Eis1_ge4, qCoeff_mcast]
      simp only [map_add, map_smul, smul_eq_mul, qC11 hk2, ite_eq_right_iff.mpr (absurd · hm),
        qPRhs]; push_cast; ring
    · rw [psi8Eis1, dite_eq_right h8, psi8Eis1_wt2, qCoeff_mcast]
      have hd : (a + b) / 4 = 1 := by omega
      obtain ⟨h0, -, -, -⟩ := wt2_annihilate a b ha (by omega)
      simp only [map_add, map_smul, smul_eq_mul]; simp_rw [qCoeff_correctedE2At_pos _ _ _ hm]
      push_cast; simp only [hd, mul_one, Nat.reduceSub, sigmaTwistedRat_chi1,
        chi1Rat_generalizedBernoulli_two]; linear_combination 24 * (σ 1 m : ℂ) * h0
  · rw [alpha_zero, Rat.cast_zero, psi8Eis4, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC4_l, qC4_r, ite_true]; ring
  · rw [alpha_of_even_not_four_dvd hab4 hab ha h4 hm, psi8Eis4, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC4_l, qC4_r,
      ite_eq_right_iff.mpr (absurd · hm), qPRhs]; push_cast; ring
  · have hk1 : 1 ≤ (a + b) / 4 := by omega
    rw [alpha_zero, Rat.cast_zero, psi8Eis12, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC12_1 hk1, qC12_34 hk1, qC12_43 hk1,
      qC12_121 hk1, ite_true]; ring
  · have ha' := Nat.not_even_iff_odd.mp ha; have hk1 : 1 ≤ (a + b) / 4 := by omega
    rw [alpha_of_odd_four_dvd hab4 ha' h4 hm, psi8Eis12, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC12_1 hk1, qC12_34 hk1, qC12_43 hk1,
      qC12_121 hk1, ite_eq_right_iff.mpr (absurd · hm), qPRhs]; push_cast; ring
  · rw [alpha_zero, Rat.cast_zero, psi8Eis3, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC3_l, qC3_r, ite_true]
    have h2p : (2 : ℂ) ^ (4 * ((a + b - 2) / 4) + 2) =
        ((2 : ℂ) ^ (2 * ((a + b - 2) / 4) + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    field_simp [pow_ne_zero (2 * ((a + b - 2) / 4) + 1) (by norm_num : (2 : ℂ) ≠ 0),
      two_pow_add_one_ne_zeroC _, h2p]; ring
  · have ha' := Nat.not_even_iff_odd.mp ha
    rw [alpha_of_odd_not_four_dvd hab4 hab ha' h4 hm, psi8Eis3, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC3_l, qC3_r,
      ite_eq_right_iff.mpr (absurd · hm), qPRhs]; push_cast; ring

/-- The `m`-th `q`-expansion coefficient of `phiEis a b hab4 hab` equals `βₘ` for all `m`. -/
theorem qExpansion_phiEis_coeff (a b : ℕ) (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (m : ℕ) :
    (qExpansion 1 (phiEis a b hab4 hab)).coeff m = (beta a b m : ℂ) := by
  rw [← qCoeff_apply, phiEis]; split_ifs with ha h4 h4 <;> rcases eq_or_ne m 0 with rfl | hm
  · rw [beta_zero hab4 hab, Rat.cast_one]; by_cases h8 : 8 ≤ a + b
    · have hk2 : 2 ≤ (a + b) / 4 := by omega
      rw [phiEis1, dite_eq_left h8, phiEis1_ge4, qCoeff_mcast]
      simp only [map_add, map_smul, smul_eq_mul, qC11 hk2, ite_true]
      field_simp [two_pow_sub_one_ne_zeroC (by omega : 0 < 2 * ((a + b) / 4)),
        three_pow_sub_one_ne_zeroC (by omega : 0 < 2 * ((a + b) / 4))]; ring
    · rw [phiEis1, dite_eq_right h8, phiEis1_wt2, qCoeff_mcast]
      obtain ⟨-, -, h0, h1⟩ := wt2_annihilate a b ha (by omega)
      simp only [map_add, map_smul, smul_eq_mul, qCoeff_correctedE2At_zero]
      linear_combination -h0 + h1
  · rw [beta_of_even_four_dvd hab4 ha h4 hm]; by_cases h8 : 8 ≤ a + b
    · have hk2 : 2 ≤ (a + b) / 4 := by omega
      rw [phiEis1, dite_eq_left h8, phiEis1_ge4, qCoeff_mcast]
      simp only [map_add, map_smul, smul_eq_mul, qC11 hk2, ite_eq_right_iff.mpr (absurd · hm),
        qPRhs]; push_cast; simp only [one_dvd, ite_true, Nat.div_one]; ring
    · rw [phiEis1, dite_eq_right h8, phiEis1_wt2, qCoeff_mcast]
      have hd : (a + b) / 4 = 1 := by omega
      obtain ⟨-, -, h0, -⟩ := wt2_annihilate a b ha (by omega)
      simp only [map_add, map_smul, smul_eq_mul]; simp_rw [qCoeff_correctedE2At_pos _ _ _ hm]
      push_cast; simp only [hd, mul_one, Nat.reduceSub, sigmaTwistedRat_chi1,
        chi1Rat_generalizedBernoulli_two, one_dvd, ite_true, Nat.div_one]
      linear_combination 24 * (σ 1 m : ℂ) * h0
  · rw [beta_zero hab4 hab, Rat.cast_one, phiEis4, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC4_l, qC4_r, ite_true]
    field_simp [(by exact_mod_cast Nat.succ_ne_zero (3 ^ (2 * ((a + b - 2) / 4) + 1)) :
      (3 : ℂ) ^ (2 * ((a + b - 2) / 4) + 1) + 1 ≠ 0)]; ring
  · rw [beta_of_even_not_four_dvd hab4 hab ha h4 hm, phiEis4, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC4_l, qC4_r,
      ite_eq_right_iff.mpr (absurd · hm), qPRhs]; push_cast
    simp only [one_dvd, ite_true, Nat.div_one]; ring
  · have hk1 : 1 ≤ (a + b) / 4 := by omega
    rw [beta_zero hab4 hab, Rat.cast_one, phiEis12, qCoeff_mcast]
    simp only [map_add, map_smul, smul_eq_mul, qC12_1 hk1, qC12_34 hk1, qC12_43 hk1,
      qC12_121 hk1, ite_true]; ring
  · have ha' := Nat.not_even_iff_odd.mp ha; have hk1 : 1 ≤ (a + b) / 4 := by omega
    rw [beta_of_odd_four_dvd hab4 ha' h4 hm, phiEis12, qCoeff_mcast]
    simp only [map_add, map_smul, smul_eq_mul, qC12_1 hk1, qC12_34 hk1, qC12_43 hk1,
      qC12_121 hk1, ite_eq_right_iff.mpr (absurd · hm), qPRhs]; push_cast
    simp only [one_dvd, ite_true, Nat.div_one]; ring
  · rw [beta_zero hab4 hab, Rat.cast_one, phiEis3, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC3_l, qC3_r, ite_true]
    field_simp [two_pow_add_one_ne_zeroC (2 * ((a + b - 2) / 4) + 1)]; ring
  · have ha' := Nat.not_even_iff_odd.mp ha
    rw [beta_of_odd_not_four_dvd hab4 hab ha' h4 hm, phiEis3, qCoeff_mcast]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, qC3_l, qC3_r,
      ite_eq_right_iff.mpr (absurd · hm), qPRhs]; push_cast
    simp only [one_dvd, ite_true, Nat.div_one]; ring


end Papers.arxiv_2107_00787
