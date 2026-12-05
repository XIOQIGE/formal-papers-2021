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

public import Papers.arxiv_2107_00787.Defs
public import TauCeti.Algebra.Module.ZLattice.Level
public import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy

/-!
# Diagonal Lattice Theta Series and Weight-1 Building Blocks (Section 2)

This module constructs the canonical rank-1 and rank-2 diagonal even lattices underlying
`φ(mz)` and `φ(m₁z) φ(m₂z)`, identifies their quadratic nebentypus characters, and packages
the six weight-1 theta building blocks `P₁, P₃, P₁₃` (level `12`) and `B₁, B₃, B₁₃` (level `48`)
used in Section 2 and Section 4 of Akbary and Aygin (`arXiv:2107.00787`).

## Main declarations

* `Papers.arxiv_2107_00787.L1D`, `Papers.arxiv_2107_00787.L2D`: canonical rank-1 and rank-2
  even diagonal lattices `√(2m) ℤ` and `√(2m₁) ℤ ⊕ √(2m₂) ℤ`, with `finrank_L2D_space`, level,
  covolume, determinant, signed discriminant, and nebentypus identification.
* `Papers.arxiv_2107_00787.thetaForm2D`: weight-1 modular form on `Γ₁(N)` obtained by
  restricting `ZLattice.thetaFormOfLevel` for `L2D m₁ m₂`.
* `Papers.arxiv_2107_00787.P1Form`, `Papers.arxiv_2107_00787.P3Form`,
  `Papers.arxiv_2107_00787.P13Form`: weight-1 modular forms on `Γ₁(12)` representing `φ(z)²`,
  `φ(3z)²`, and `φ(z) φ(3z)` via `ZLattice.thetaFormOfLevel`.
* `Papers.arxiv_2107_00787.B1Form`, `Papers.arxiv_2107_00787.B3Form`,
  `Papers.arxiv_2107_00787.B13Form`: weight-1 modular forms on `Γ₁(48)` representing `Ψ₈(z)²`,
  `Ψ₈(3z)²`, and `Ψ₈(z) Ψ₈(3z)` as linear combinations of `L2D` theta forms.
-/

public section

open Complex Real Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Helper lemmas -/

private lemma mul_im_pos {m : ℕ} (hm : 0 < m) (z : ℍ) : 0 < ((m : ℂ) * z).im := by
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  exact mul_pos (Nat.cast_pos.mpr hm) z.im_pos

private lemma isZLattice_span_one : IsZLattice ℝ (Submodule.span ℤ {1} : Submodule ℤ ℝ) :=
  ⟨ZLattice.isUnimodular_span_one.span_eq_top⟩

private lemma range_singleton_orthonormalBasis :
    Set.range (OrthonormalBasis.singleton Unit ℝ) = {1} := by
  ext x
  simp

private lemma isCoprime_of_dvd_right {a : ℤ} {m n : ℕ} (h : m ∣ n)
    (ha : IsCoprime a (n : ℤ)) : IsCoprime a (m : ℤ) := by
  obtain ⟨k, hk⟩ := h
  rw [hk, Nat.cast_mul] at ha
  exact ha.of_mul_right_left

/-! ### Rank-1 and rank-2 diagonal even lattices -/

/-- Canonical even rank-1 lattice `√(2m) ℤ ⊆ ℝ` whose theta series is `φ(mz)`. -/
noncomputable def L1D (m : ℕ) : Submodule ℤ ℝ :=
  Real.sqrt (2 * m : ℝ) • Submodule.span ℤ {1}

/-- Unfolding lemma for `L1D`. -/
theorem L1D_def (m : ℕ) : L1D m = Real.sqrt (2 * m : ℝ) • Submodule.span ℤ {1} := by
  rw [L1D]

scoped instance instDiscreteTopologyL1D (m : ℕ) [NeZero m] : DiscreteTopology (L1D m) := by
  have hm : (0 : ℝ) < 2 * m := mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m))
  have : NeZero (Real.sqrt (2 * m : ℝ)) := ⟨Real.sqrt_ne_zero'.mpr hm⟩
  rw [L1D_def]
  infer_instance

scoped instance instIsZLatticeL1D (m : ℕ) [NeZero m] : IsZLattice ℝ (L1D m) where
  span_top := by
    have hm : (0 : ℝ) < 2 * m := mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m))
    have : NeZero (Real.sqrt (2 * m : ℝ)) := ⟨Real.sqrt_ne_zero'.mpr hm⟩
    have : IsZLattice ℝ (Submodule.span ℤ {1} : Submodule ℤ ℝ) := isZLattice_span_one
    rw [L1D_def]
    exact IsZLattice.span_top

/-- Every `L1D m` is an even lattice. -/
theorem isEven_L1D (m : ℕ) : ZLattice.IsEven (L1D m) := by
  rw [L1D_def, show (2 * (m : ℝ) : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl]
  exact ZLattice.isUnimodular_span_one.isIntegral.isEven_sqrt_smul (even_two_mul m)

/-- The theta series of `L1D m` equals `φ(mz)`. -/
theorem thetaSeries_L1D {m : ℕ} (hm : 0 < m) (z : ℍ) :
    ZLattice.thetaSeries (L1D m) z =
      phi ⟨(m : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr hm) z.im_pos⟩ := by
  have hmR : (0 : ℝ) < 2 * m := mul_pos two_pos (Nat.cast_pos.mpr hm)
  have hsq : Real.sqrt (2 * m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hmR
  rw [L1D_def, ZLattice.thetaSeries_smul _ hsq z, ZLattice.thetaSeries_span_one,
    phi_eq_jacobiTheta]
  congr 1
  simp only [UpperHalfPlane.coe_pos_real_smul, Real.sq_sqrt hmR.le, Complex.real_smul]
  push_cast
  ring

/-- The level of `L1D m` is `4m`. -/
theorem level_L1D (m : ℕ) : ZLattice.level (L1D m) = 4 * m := by
  rw [L1D_def, show (2 * (m : ℝ) : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl,
    ← range_singleton_orthonormalBasis, ZLattice.level_sqrt_smul_span_orthonormalBasis]
  ring

/-- The determinant of `L1D m` is `2m`. -/
theorem det_L1D (m : ℕ) : ZLattice.det (L1D m) = 2 * m := by
  rw [L1D_def, show (2 * (m : ℝ) : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl,
    ← range_singleton_orthonormalBasis, ZLattice.det_sqrt_smul_span_orthonormalBasis]
  simp

/-- The covolume of `L1D m` for `m ≠ 0` is `√(2m)`. -/
theorem covolume_L1D (m : ℕ) [NeZero m] :
    ZLattice.covolume (L1D m) = Real.sqrt (2 * m : ℝ) := by
  rw [← Real.sqrt_sq (ZLattice.covolume_pos (L1D m) MeasureTheory.volume).le,
    ← ZLattice.det_def, det_L1D m]

/-- Canonical even rank-2 diagonal lattice `L1D m₁ ⊕ L1D m₂ ⊆ WithLp 2 (ℝ × ℝ)`. -/
noncomputable def L2D (m₁ m₂ : ℕ) : Submodule ℤ (WithLp 2 (ℝ × ℝ)) :=
  ZLattice.orthSum (L1D m₁) (L1D m₂)

/-- Unfolding lemma for `L2D`. -/
theorem L2D_def (m₁ m₂ : ℕ) : L2D m₁ m₂ = ZLattice.orthSum (L1D m₁) (L1D m₂) := by
  rw [L2D]

scoped instance instDiscreteTopologyL2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    DiscreteTopology (L2D m₁ m₂) := by
  rw [L2D_def]
  infer_instance

scoped instance instIsZLatticeL2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    IsZLattice ℝ (L2D m₁ m₂) where
  span_top := by
    rw [L2D_def]
    exact IsZLattice.span_top

/-- Every `L2D m₁ m₂` is an even lattice. -/
theorem isEven_L2D (m₁ m₂ : ℕ) : ZLattice.IsEven (L2D m₁ m₂) := by
  rw [L2D_def, ZLattice.isEven_orthSum_iff]
  exact ⟨isEven_L1D m₁, isEven_L1D m₂⟩

/-- The ambient real inner product space of `L2D` has dimension `2 = 2 * 1`. -/
theorem finrank_L2D_space : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 * 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The theta series of `L2D m₁ m₂` is `φ(m₁ z) φ(m₂ z)`. -/
theorem thetaSeries_L2D {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (z : ℍ) :
    ZLattice.thetaSeries (L2D m₁ m₂) z =
      phi ⟨(m₁ : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr hm₁) z.im_pos⟩ *
        phi ⟨(m₂ : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr hm₂) z.im_pos⟩ := by
  have : NeZero m₁ := ⟨hm₁.ne'⟩
  have : NeZero m₂ := ⟨hm₂.ne'⟩
  rw [L2D_def, ZLattice.thetaSeries_orthSum, Pi.mul_apply, thetaSeries_L1D hm₁ z,
    thetaSeries_L1D hm₂ z]

/-- The level of `L2D m₁ m₂` is `lcm (4m₁) (4m₂)`. -/
theorem level_L2D (m₁ m₂ : ℕ) : ZLattice.level (L2D m₁ m₂) = (4 * m₁).lcm (4 * m₂) := by
  rw [L2D_def, ZLattice.level_orthSum, level_L1D m₁, level_L1D m₂]

/-- The covolume of `L2D m₁ m₂` is `√(2m₁) * √(2m₂)`. -/
theorem covolume_L2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    ZLattice.covolume (L2D m₁ m₂) = Real.sqrt (2 * m₁ : ℝ) * Real.sqrt (2 * m₂ : ℝ) := by
  rw [L2D_def, ZLattice.covolume_orthSum, covolume_L1D m₁, covolume_L1D m₂]

/-- The determinant of `L2D m₁ m₂` is `4 m₁ m₂`. -/
theorem det_L2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    ZLattice.det (L2D m₁ m₂) = 4 * m₁ * m₂ := by
  rw [L2D_def, ZLattice.det_orthSum, det_L1D m₁, det_L1D m₂]
  ring

/-- The signed discriminant of `L2D m₁ m₂` is `-4 m₁ m₂`. -/
theorem signedDiscr_L2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    ZLattice.signedDiscr (L2D m₁ m₂) = -(4 * (m₁ : ℤ) * m₂) := by
  refine Int.cast_injective (α := ℝ) ?_
  rw [(isEven_L2D m₁ m₂).isIntegral.signedDiscr_cast, finrank_L2D_space,
    Nat.mul_div_right 1 two_pos, pow_one, det_L2D m₁ m₂]
  push_cast
  ring

private lemma isCoprime_of_dvd_mul_level {m₁ m₂ s N : ℕ} {a : ℤ} (hs : s ∣ m₁ * m₂)
    (hL : ZLattice.level (L2D m₁ m₂) ∣ N) (haN : IsCoprime a (N : ℤ)) :
    IsCoprime a (s : ℤ) ∧ IsCoprime a (2 : ℤ) := by
  have hm₁ : m₁ ∣ N :=
    (dvd_mul_left m₁ 4).trans ((Nat.dvd_lcm_left _ _).trans (level_L2D m₁ m₂ ▸ hL))
  have hm₂ : m₂ ∣ N :=
    (dvd_mul_left m₂ 4).trans ((Nat.dvd_lcm_right _ _).trans (level_L2D m₁ m₂ ▸ hL))
  have h2 : 2 ∣ N :=
    (by decide : 2 ∣ 4).trans
      ((dvd_mul_right 4 m₁).trans ((Nat.dvd_lcm_left _ _).trans (level_L2D m₁ m₂ ▸ hL)))
  have ham : IsCoprime a ((m₁ * m₂ : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (isCoprime_of_dvd_right hm₁ haN).mul_right (isCoprime_of_dvd_right hm₂ haN)
  exact ⟨isCoprime_of_dvd_right hs ham, isCoprime_of_dvd_right h2 haN⟩

/-- The ambient real inner product space of `L2D` has even dimension. -/
theorem even_finrank_L2D_space : Even (Module.finrank ℝ (WithLp 2 (ℝ × ℝ))) :=
  ⟨1, finrank_L2D_space⟩

private lemma thetaCharacter_L2D_changeLevel_eq {m₁ m₂ N : ℕ} [NeZero m₁] [NeZero m₂]
    {D : ℤ} {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : d ∣ N)
    (hL : ZLattice.level (L2D m₁ m₂) ∣ N)
    (hχ : ∀ a : ℤ, χ a = (TauCeti.kroneckerSym D a : ℂ))
    (hkr : ∀ a : ℤ, IsCoprime a (N : ℤ) →
      TauCeti.kroneckerSym (ZLattice.signedDiscr (L2D m₁ m₂)) a = TauCeti.kroneckerSym D a) :
    ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space).changeLevel hL =
      χ.changeLevel hd := by
  refine MulChar.ext' fun x ↦ ?_
  by_cases hx : IsUnit x
  · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    have haN : IsCoprime a (N : ℤ) :=
      isCoprime_comm.mp ((ZMod.isUnit_intCast_iff_isCoprime a N).mp hx)
    have haL : IsCoprime a (ZLattice.level (L2D m₁ m₂) : ℤ) := isCoprime_of_dvd_right hL haN
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hL haN,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hd haN,
      ZLattice.IsEven.thetaCharacter_intCast _ _ haL, hχ a, hkr a haN]
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]

/-- When `m₁ * m₂` is a positive square, the theta character of `L2D m₁ m₂` induces `χ₋₄`. -/
theorem thetaCharacter_L2D_of_isSquare {m₁ m₂ s N : ℕ} [NeZero m₁] [NeZero m₂] (hs : 0 < s)
    (hmul : m₁ * m₂ = s ^ 2) (h4 : 4 ∣ N) (hL : ZLattice.level (L2D m₁ m₂) ∣ N) :
    ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space).changeLevel hL =
      chiNeg4.changeLevel h4 := by
  refine thetaCharacter_L2D_changeLevel_eq chiNeg4 h4 hL chiNeg4_intCast fun a haN ↦ ?_
  have hs_dvd : s ∣ m₁ * m₂ := by rw [hmul]; exact dvd_pow_self s (by decide)
  have has := (isCoprime_of_dvd_mul_level hs_dvd hL haN).1
  rw [signedDiscr_L2D, mul_assoc (4 : ℤ), ← Nat.cast_mul m₁ m₂, hmul,
    show -(4 * ((s ^ 2 : ℕ) : ℤ)) = (-4 : ℤ) * (s : ℤ) ^ 2 by push_cast; ring]
  exact TauCeti.kroneckerSym_mul_sq (Int.natCast_ne_zero.mpr hs.ne')
    (Int.isCoprime_iff_gcd_eq_one.mp has.symm)

/-- When `m₁ * m₂ = 3 * s ^ 2` with `0 < s`, the theta character of `L2D m₁ m₂` induces `χ₋₃`. -/
theorem thetaCharacter_L2D_of_three_mul_sq {m₁ m₂ s N : ℕ} [NeZero m₁] [NeZero m₂] (hs : 0 < s)
    (hmul : m₁ * m₂ = 3 * s ^ 2) (h3 : 3 ∣ N) (hL : ZLattice.level (L2D m₁ m₂) ∣ N) :
    ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space).changeLevel hL =
      chiNeg3.changeLevel h3 := by
  refine thetaCharacter_L2D_changeLevel_eq chiNeg3 h3 hL chiNeg3_intCast fun a haN ↦ ?_
  have hs_dvd : s ∣ m₁ * m₂ := by rw [hmul]; exact (dvd_pow_self s (by decide)).mul_left 3
  obtain ⟨has, ha2⟩ := isCoprime_of_dvd_mul_level hs_dvd hL haN
  have ha2s : IsCoprime (2 * (s : ℤ)) a := (ha2.mul_right has).symm
  rw [signedDiscr_L2D, mul_assoc (4 : ℤ), ← Nat.cast_mul m₁ m₂, hmul,
    show -(4 * ((3 * s ^ 2 : ℕ) : ℤ)) = (-3 : ℤ) * (2 * (s : ℤ)) ^ 2 by push_cast; ring]
  exact TauCeti.kroneckerSym_mul_sq (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp ha2s)

/-! ### Weight-1 modular building blocks -/

/-- Weight-1 modular form on `Γ₁(N)` given by restricting the theta form of `L2D m₁ m₂`. -/
noncomputable def thetaForm2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] {N : ℕ}
    (hN : ZLattice.level (L2D m₁ m₂) ∣ N) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 1 :=
  ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hN)
    (ZLattice.thetaFormOfLevel (isEven_L2D m₁ m₂) finrank_L2D_space)

/-- Unfolding lemma for `thetaForm2D`. -/
theorem thetaForm2D_def (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] {N : ℕ}
    (hN : ZLattice.level (L2D m₁ m₂) ∣ N) :
    thetaForm2D m₁ m₂ hN =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hN)
        (ZLattice.thetaFormOfLevel (isEven_L2D m₁ m₂) finrank_L2D_space) := by
  rw [thetaForm2D]

/-- Pointwise evaluation of `thetaForm2D`. -/
theorem thetaForm2D_apply (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] {N : ℕ}
    (hN : ZLattice.level (L2D m₁ m₂) ∣ N) (z : ℍ) :
    thetaForm2D m₁ m₂ hN z =
      phi ⟨(m₁ : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos m₁)) z.im_pos⟩ *
        phi ⟨(m₂ : ℂ) * z,
          by simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos m₂)) z.im_pos⟩ := by
  rw [thetaForm2D_def, ModularForm.coe_restrict, ZLattice.coe_thetaFormOfLevel,
    thetaSeries_L2D (NeZero.pos m₁) (NeZero.pos m₂) z]

private lemma thetaForm2D_mem_modFormCharSpace_chiNeg4 {m₁ m₂ s N : ℕ} [NeZero m₁] [NeZero m₂]
    (hs : 0 < s) (hmul : m₁ * m₂ = s ^ 2) (h4 : 4 ∣ N) (hN : ZLattice.level (L2D m₁ m₂) ∣ N) :
    thetaForm2D m₁ m₂ hN ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel h4).toUnitHom := by
  have hmem := TauCeti.ModularForm.restrict_mem_modFormCharSpace
    (MulChar.equivToUnitHom
      ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space)) hN
    (ZLattice.thetaFormOfLevel_mem_modFormCharSpace (isEven_L2D m₁ m₂) finrank_L2D_space)
  have hchar : (MulChar.equivToUnitHom
      ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space)).comp
        (ZMod.unitsMap hN) = (chiNeg4.changeLevel h4).toUnitHom := by
    rw [← MulChar.toUnitHom_eq, ← DirichletCharacter.changeLevel_toUnitHom,
      thetaCharacter_L2D_of_isSquare hs hmul h4 hN]
  rwa [← thetaForm2D_def, hchar] at hmem

private lemma thetaForm2D_mem_modFormCharSpace_chiNeg3 {m₁ m₂ s N : ℕ} [NeZero m₁] [NeZero m₂]
    (hs : 0 < s) (hmul : m₁ * m₂ = 3 * s ^ 2) (h3 : 3 ∣ N)
    (hN : ZLattice.level (L2D m₁ m₂) ∣ N) :
    thetaForm2D m₁ m₂ hN ∈ TauCeti.modFormCharSpace 1 (chiNeg3.changeLevel h3).toUnitHom := by
  have hmem := TauCeti.ModularForm.restrict_mem_modFormCharSpace
    (MulChar.equivToUnitHom
      ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space)) hN
    (ZLattice.thetaFormOfLevel_mem_modFormCharSpace (isEven_L2D m₁ m₂) finrank_L2D_space)
  have hchar : (MulChar.equivToUnitHom
      ((isEven_L2D m₁ m₂).thetaCharacter even_finrank_L2D_space)).comp
        (ZMod.unitsMap hN) = (chiNeg3.changeLevel h3).toUnitHom := by
    rw [← MulChar.toUnitHom_eq, ← DirichletCharacter.changeLevel_toUnitHom,
      thetaCharacter_L2D_of_three_mul_sq hs hmul h3 hN]
  rwa [← thetaForm2D_def, hchar] at hmem

/-- Weight-1 modular form `φ(z)²` on `Γ₁(12)`. -/
noncomputable def P1Form : ModularForm ((Gamma1 12).map (mapGL ℝ)) 1 :=
  thetaForm2D 1 1 (by rw [level_L2D]; decide)

/-- Weight-1 modular form `φ(3z)²` on `Γ₁(12)`. -/
noncomputable def P3Form : ModularForm ((Gamma1 12).map (mapGL ℝ)) 1 :=
  thetaForm2D 3 3 (by rw [level_L2D]; decide)

/-- Weight-1 modular form `φ(z) φ(3z)` on `Γ₁(12)`. -/
noncomputable def P13Form : ModularForm ((Gamma1 12).map (mapGL ℝ)) 1 :=
  thetaForm2D 1 3 (by rw [level_L2D]; decide)

/-- Unfolding of `P1Form` as a restricted `ZLattice.thetaFormOfLevel (L2D 1 1)`. -/
theorem P1Form_def :
    P1Form = ModularForm.restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (by rw [level_L2D]; decide : ZLattice.level (L2D 1 1) ∣ 12))
      (ZLattice.thetaFormOfLevel (isEven_L2D 1 1) finrank_L2D_space) := by
  rw [P1Form, thetaForm2D]

/-- Unfolding of `P3Form` as a restricted `ZLattice.thetaFormOfLevel (L2D 3 3)`. -/
theorem P3Form_def :
    P3Form = ModularForm.restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (by rw [level_L2D]; decide : ZLattice.level (L2D 3 3) ∣ 12))
      (ZLattice.thetaFormOfLevel (isEven_L2D 3 3) finrank_L2D_space) := by
  rw [P3Form, thetaForm2D]

/-- Unfolding of `P13Form` as a restricted `ZLattice.thetaFormOfLevel (L2D 1 3)`. -/
theorem P13Form_def :
    P13Form = ModularForm.restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (by rw [level_L2D]; decide : ZLattice.level (L2D 1 3) ∣ 12))
      (ZLattice.thetaFormOfLevel (isEven_L2D 1 3) finrank_L2D_space) := by
  rw [P13Form, thetaForm2D]

/-- Pointwise formula `P1Form z = φ(z)²`. -/
theorem P1Form_apply (z : ℍ) : P1Form z = phi z ^ 2 := by
  have hz1 : (⟨((1 : ℕ) : ℂ) * z, mul_im_pos Nat.one_pos z⟩ : ℍ) = z := by ext; simp
  rw [P1Form, thetaForm2D_apply, hz1, ← sq]

/-- Pointwise formula `P3Form z = φ(3z)²`. -/
theorem P3Form_apply (z : ℍ) :
    P3Form z = phi ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ ^ 2 := by
  have hz3 : (⟨((3 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) =
      ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ := by ext; simp
  rw [P3Form, thetaForm2D_apply, hz3, ← sq]

/-- Pointwise formula `P13Form z = φ(z) φ(3z)`. -/
theorem P13Form_apply (z : ℍ) :
    P13Form z = phi z * phi ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ := by
  have hz1 : (⟨((1 : ℕ) : ℂ) * z, mul_im_pos Nat.one_pos z⟩ : ℍ) = z := by ext; simp
  have hz3 : (⟨((3 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) =
      ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ := by ext; simp
  rw [P13Form, thetaForm2D_apply, hz1, hz3]

/-- Nebentypus membership of `P1Form` in `M₁(Γ₁(12), χ₋₄)`. -/
theorem P1Form_mem_modFormCharSpace :
    P1Form ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom :=
  thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 1) (m₂ := 1) (s := 1) Nat.one_pos (by norm_num)
    (by decide : 4 ∣ 12) _

/-- Nebentypus membership of `P3Form` in `M₁(Γ₁(12), χ₋₄)`. -/
theorem P3Form_mem_modFormCharSpace :
    P3Form ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel (by decide : 4 ∣ 12)).toUnitHom :=
  thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 3) (m₂ := 3) (s := 3) (by decide) (by norm_num)
    (by decide : 4 ∣ 12) _

/-- Nebentypus membership of `P13Form` in `M₁(Γ₁(12), χ₋₃)`. -/
theorem P13Form_mem_modFormCharSpace :
    P13Form ∈ TauCeti.modFormCharSpace 1 (chiNeg3.changeLevel (by decide : 3 ∣ 12)).toUnitHom :=
  thetaForm2D_mem_modFormCharSpace_chiNeg3 (m₁ := 1) (m₂ := 3) (s := 1) Nat.one_pos (by norm_num)
    (by decide : 3 ∣ 12) _

/-- Weight-1 modular form `Ψ₈(z)²` on `Γ₁(48)`. -/
noncomputable def B1Form : ModularForm ((Gamma1 48).map (mapGL ℝ)) 1 :=
  (1 / 4 : ℂ) • (thetaForm2D 1 1 (by rw [level_L2D]; decide) -
    (2 : ℂ) • thetaForm2D 1 4 (by rw [level_L2D]; decide) +
    thetaForm2D 4 4 (by rw [level_L2D]; decide))

/-- Weight-1 modular form `Ψ₈(3z)²` on `Γ₁(48)`. -/
noncomputable def B3Form : ModularForm ((Gamma1 48).map (mapGL ℝ)) 1 :=
  (1 / 4 : ℂ) • (thetaForm2D 3 3 (by rw [level_L2D]; decide) -
    (2 : ℂ) • thetaForm2D 3 12 (by rw [level_L2D]; decide) +
    thetaForm2D 12 12 (by rw [level_L2D]; decide))

/-- Weight-1 modular form `Ψ₈(z) Ψ₈(3z)` on `Γ₁(48)`. -/
noncomputable def B13Form : ModularForm ((Gamma1 48).map (mapGL ℝ)) 1 :=
  (1 / 4 : ℂ) • (thetaForm2D 1 3 (by rw [level_L2D]; decide) -
    thetaForm2D 1 12 (by rw [level_L2D]; decide) -
    thetaForm2D 4 3 (by rw [level_L2D]; decide) +
    thetaForm2D 4 12 (by rw [level_L2D]; decide))

/-- Unfolding of `B1Form` in terms of `ZLattice.thetaFormOfLevel (L2D ...)`. -/
theorem B1Form_def :
    B1Form = (1 / 4 : ℂ) •
      (ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 1 1) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 1 1) finrank_L2D_space) -
      (2 : ℂ) • ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 1 4) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 1 4) finrank_L2D_space) +
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 4 4) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 4 4) finrank_L2D_space)) := by
  rw [B1Form]
  simp only [thetaForm2D]

/-- Unfolding of `B3Form` in terms of `ZLattice.thetaFormOfLevel (L2D ...)`. -/
theorem B3Form_def :
    B3Form = (1 / 4 : ℂ) •
      (ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 3 3) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 3 3) finrank_L2D_space) -
      (2 : ℂ) • ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 3 12) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 3 12) finrank_L2D_space) +
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 12 12) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 12 12) finrank_L2D_space)) := by
  rw [B3Form]
  simp only [thetaForm2D]

/-- Unfolding of `B13Form` in terms of `ZLattice.thetaFormOfLevel (L2D ...)`. -/
theorem B13Form_def :
    B13Form = (1 / 4 : ℂ) •
      (ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 1 3) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 1 3) finrank_L2D_space) -
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 1 12) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 1 12) finrank_L2D_space) -
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 4 3) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 4 3) finrank_L2D_space) +
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd
          (by rw [level_L2D]; decide : ZLattice.level (L2D 4 12) ∣ 48))
        (ZLattice.thetaFormOfLevel (isEven_L2D 4 12) finrank_L2D_space)) := by
  rw [B13Form]
  simp only [thetaForm2D]

/-- Pointwise formula `B1Form z = Ψ₈(z)²`. -/
theorem B1Form_apply (z : ℍ) : B1Form z = psi8 z ^ 2 := by
  have hz1 : (⟨((1 : ℕ) : ℂ) * z, mul_im_pos Nat.one_pos z⟩ : ℍ) = z := by ext; simp
  have hz4 : (⟨((4 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) =
      ⟨4 * (z : ℂ), by simp [z.im_pos]⟩ := by ext; simp
  have hsub := two_mul_psi8_eq_phi_sub z
  simp only [B1Form, smul_apply, add_apply, sub_apply, thetaForm2D_apply, hz1, hz4, smul_eq_mul]
  linear_combination (-(phi z - phi ⟨4 * (z : ℂ), by simp [z.im_pos]⟩ + 2 * psi8 z) / 4) * hsub

/-- Pointwise formula `B3Form z = Ψ₈(3z)²`. -/
theorem B3Form_apply (z : ℍ) :
    B3Form z = psi8 ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ ^ 2 := by
  let z3 : ℍ := ⟨3 * (z : ℂ), mul_im_pos (by decide) z⟩
  have hz3 : (⟨((3 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) = z3 := by ext; simp [z3]
  have hz12 : (⟨((12 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) =
      ⟨4 * (z3 : ℂ), by simp [z3.im_pos]⟩ := by
    ext; simp [z3]; ring
  have hsub := two_mul_psi8_eq_phi_sub z3
  simp only [B3Form, smul_apply, add_apply, sub_apply, thetaForm2D_apply, hz3, hz12, smul_eq_mul]
  linear_combination (-(phi z3 - phi ⟨4 * (z3 : ℂ), by simp [z3.im_pos]⟩ + 2 * psi8 z3) / 4) *
    hsub

/-- Pointwise formula `B13Form z = Ψ₈(z) Ψ₈(3z)`. -/
theorem B13Form_apply (z : ℍ) :
    B13Form z = psi8 z * psi8 ⟨3 * (z : ℂ), by simp [z.im_pos]⟩ := by
  let z3 : ℍ := ⟨3 * (z : ℂ), mul_im_pos (by decide) z⟩
  have hz1 : (⟨((1 : ℕ) : ℂ) * z, mul_im_pos Nat.one_pos z⟩ : ℍ) = z := by ext; simp
  have hz3 : (⟨((3 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) = z3 := by ext; simp [z3]
  have hz4 : (⟨((4 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) =
      ⟨4 * (z : ℂ), by simp [z.im_pos]⟩ := by ext; simp
  have hz12 : (⟨((12 : ℕ) : ℂ) * z, mul_im_pos (by decide) z⟩ : ℍ) =
      ⟨4 * (z3 : ℂ), by simp [z3.im_pos]⟩ := by
    ext; simp [z3]; ring
  have h1 := two_mul_psi8_eq_phi_sub z
  have h3 := two_mul_psi8_eq_phi_sub z3
  simp only [B13Form, smul_apply, add_apply, sub_apply, thetaForm2D_apply, hz1, hz3, hz4, hz12,
    smul_eq_mul]
  linear_combination
    (-(phi z3 - phi ⟨4 * (z3 : ℂ), by simp [z3.im_pos]⟩) / 4) * h1 + (-(psi8 z) / 2) * h3

/-- Nebentypus membership of `B1Form` in `M₁(Γ₁(48), χ₋₄)`. -/
theorem B1Form_mem_modFormCharSpace :
    B1Form ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel (by decide : 4 ∣ 48)).toUnitHom := by
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 1) (m₂ := 1) (s := 1) Nat.one_pos
      (by norm_num) (by decide : 4 ∣ 48) _
  · exact Submodule.smul_mem _ _
      (thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 1) (m₂ := 4) (s := 2) (by decide)
        (by norm_num) (by decide : 4 ∣ 48) _)
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 4) (m₂ := 4) (s := 4) (by decide)
      (by norm_num) (by decide : 4 ∣ 48) _

/-- Nebentypus membership of `B3Form` in `M₁(Γ₁(48), χ₋₄)`. -/
theorem B3Form_mem_modFormCharSpace :
    B3Form ∈ TauCeti.modFormCharSpace 1 (chiNeg4.changeLevel (by decide : 4 ∣ 48)).toUnitHom := by
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 3) (m₂ := 3) (s := 3) (by decide)
      (by norm_num) (by decide : 4 ∣ 48) _
  · exact Submodule.smul_mem _ _
      (thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 3) (m₂ := 12) (s := 6) (by decide)
        (by norm_num) (by decide : 4 ∣ 48) _)
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg4 (m₁ := 12) (m₂ := 12) (s := 12) (by decide)
      (by norm_num) (by decide : 4 ∣ 48) _

/-- Nebentypus membership of `B13Form` in `M₁(Γ₁(48), χ₋₃)`. -/
theorem B13Form_mem_modFormCharSpace :
    B13Form ∈ TauCeti.modFormCharSpace 1 (chiNeg3.changeLevel (by decide : 3 ∣ 48)).toUnitHom := by
  refine Submodule.smul_mem _ _
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_)
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg3 (m₁ := 1) (m₂ := 3) (s := 1) Nat.one_pos
      (by norm_num) (by decide : 3 ∣ 48) _
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg3 (m₁ := 1) (m₂ := 12) (s := 2) (by decide)
      (by norm_num) (by decide : 3 ∣ 48) _
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg3 (m₁ := 4) (m₂ := 3) (s := 2) (by decide)
      (by norm_num) (by decide : 3 ∣ 48) _
  · exact thetaForm2D_mem_modFormCharSpace_chiNeg3 (m₁ := 4) (m₂ := 12) (s := 4) (by decide)
      (by norm_num) (by decide : 3 ∣ 48) _

end Papers.arxiv_2107_00787
