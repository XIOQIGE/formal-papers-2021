module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03247.HyperbolicCyclicInvariants
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling

/-!
# Invariant Vector Basis for Scaled Hyperbolic Plane Lattices `II_{1,1}(N)`

Section 5 (`\label{InvVect}`) Corollary 5.5 (`\label{hypcyc}`) of Shaul Zemel, *Integral Bases
and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- `scaledHyperbolicLattice`, `scaledHyperbolicDiscriminant`: the even lattice `II_{1,1}(N)` and
  its discriminant form `U_N` for `N : ℤ`, `N ≠ 0`.
- `scaledHyperbolicGenE`, `scaledHyperbolicGenF`: the discriminant images of the natural isotropic
  generators `(1/N, 0)` and `(0, 1/N)` of `II_{1,1}(N)^*`.
- `scaledHyperbolicDiscriminantIsometry`: explicit isometry `U_N ≅ H(ℤ/|N|ℤ)`.
- `scaledHyperbolicCyclicVec`, `scaledHyperbolicCyclicBasis`: Corollary 5.5 (`\label{hypcyc}`),
  showing `{a_d}_{d ∣ N}` is a basis for `ℂ[U_N]^{inv}` of dimension `σ₀(N)`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule TauCeti.IntegralLattice
open scoped Real

/-! ## Scaled Hyperbolic Lattice `II_{1,1}(N)` and Isometry with `H(ℤ/|N|ℤ)` -/

section ScaledHyperbolicLattice

/-- The scaled hyperbolic plane lattice `II_{1,1}(N)` obtained by scaling `hyperbolicPlane` by
`N : ℤ`. -/
noncomputable def scaledHyperbolicLattice (N : ℤ) : IntegralLattice (Fin 2 → ℚ) :=
  IntegralLattice.scale N hyperbolicPlane

theorem scaledHyperbolicLattice_def (N : ℤ) :
    scaledHyperbolicLattice N = N • hyperbolicPlane :=
  rfl

theorem isEven_scaledHyperbolicLattice (N : ℤ) : (scaledHyperbolicLattice N).IsEven := by
  rw [scaledHyperbolicLattice_def, IntegralLattice.isEven_iff_forall_norm]
  intro x
  obtain ⟨z, hz⟩ := isEven_hyperbolicPlane.exists_norm_eq_two_mul ⟨x.1, x.2⟩
  refine ⟨N * z, ?_⟩
  rw [IntegralLattice.norm_apply, IntegralLattice.smul_form, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, ← IntegralLattice.norm_apply, hz]
  push_cast
  ring

theorem isNondegenerate_scaledHyperbolicLattice {N : ℤ} (hN : N ≠ 0) :
    (scaledHyperbolicLattice N).IsNondegenerate := by
  refine ⟨(IntegralLattice.nondegenerate_smul_iff hN hyperbolicPlane).mpr ?_⟩
  exact hyperbolicPlane.determinant_ne_zero_iff.mp (by simp)

/-- The discriminant finite quadratic module `U_N` of `II_{1,1}(N)` for `N : ℤ`, `N ≠ 0`. -/
noncomputable def scaledHyperbolicDiscriminant (N : ℤ) (hN : N ≠ 0) : FiniteQuadraticModule :=
  let _ := isNondegenerate_scaledHyperbolicLattice hN
  (scaledHyperbolicLattice N).discriminantQuadraticModule (isEven_scaledHyperbolicLattice N)

theorem isNondegenerate_scaledHyperbolicDiscriminant {N : ℤ} (hN : N ≠ 0) :
    (scaledHyperbolicDiscriminant N hN).IsNondegenerate :=
  let _ := isNondegenerate_scaledHyperbolicLattice hN
  (scaledHyperbolicLattice N).isNondegenerate_discriminantQuadraticModule
    (isEven_scaledHyperbolicLattice N)

private lemma mem_scaledHyperbolic_carrier_iff {N : ℤ} (x : Fin 2 → ℚ) :
    x ∈ (scaledHyperbolicLattice N).carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i :=
  IntegralLattice.mem_hyperbolicPlane_carrier_iff x

private lemma scaledHyperbolic_form_apply (N : ℤ) (x y : Fin 2 → ℚ) :
    (scaledHyperbolicLattice N).form x y = (N : ℚ) * (x 0 * y 1 + x 1 * y 0) := by
  rw [scaledHyperbolicLattice_def, IntegralLattice.smul_form, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, IntegralLattice.hyperbolicPlane_form_apply]

theorem mem_scaledHyperbolic_basisVec0 (N : ℤ) :
    (![1, 0] : Fin 2 → ℚ) ∈ (scaledHyperbolicLattice N).carrier :=
  (mem_scaledHyperbolic_carrier_iff _).mpr fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

theorem mem_scaledHyperbolic_basisVec1 (N : ℤ) :
    (![0, 1] : Fin 2 → ℚ) ∈ (scaledHyperbolicLattice N).carrier :=
  (mem_scaledHyperbolic_carrier_iff _).mpr fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem mem_scaledHyperbolic_dualGenE {N : ℤ} (hN : N ≠ 0) :
    (![(1 : ℚ) / N, 0] : Fin 2 → ℚ) ∈ (scaledHyperbolicLattice N).dualCarrier := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  obtain ⟨z, hz⟩ := (mem_scaledHyperbolic_carrier_iff y).mp hy 1
  refine Submodule.mem_one.mpr ⟨z, ?_⟩
  rw [scaledHyperbolic_form_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero,
    zero_mul]
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  calc (z : ℚ) = y 1 := hz
    _ = (N : ℚ) * ((1 / (N : ℚ)) * y 1) := by field_simp

theorem mem_scaledHyperbolic_dualGenF {N : ℤ} (hN : N ≠ 0) :
    (![0, (1 : ℚ) / N] : Fin 2 → ℚ) ∈ (scaledHyperbolicLattice N).dualCarrier := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  obtain ⟨z, hz⟩ := (mem_scaledHyperbolic_carrier_iff y).mp hy 0
  refine Submodule.mem_one.mpr ⟨z, ?_⟩
  rw [scaledHyperbolic_form_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
    zero_add]
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  calc (z : ℚ) = y 0 := hz
    _ = (N : ℚ) * ((1 / (N : ℚ)) * y 0) := by field_simp

/-- First natural isotropic generator `(1/N, 0)` of `II_{1,1}(N)^*`. -/
noncomputable def scaledHyperbolicDualGenE (N : ℤ) (hN : N ≠ 0) :
    (scaledHyperbolicLattice N).dualCarrier :=
  ⟨![(1 : ℚ) / N, 0], mem_scaledHyperbolic_dualGenE hN⟩

/-- Second natural isotropic generator `(0, 1/N)` of `II_{1,1}(N)^*`. -/
noncomputable def scaledHyperbolicDualGenF (N : ℤ) (hN : N ≠ 0) :
    (scaledHyperbolicLattice N).dualCarrier :=
  ⟨![0, (1 : ℚ) / N], mem_scaledHyperbolic_dualGenF hN⟩

/-- Discriminant image `e ∈ U_N` of the first natural isotropic generator `(1/N, 0)`. -/
noncomputable def scaledHyperbolicGenE (N : ℤ) (hN : N ≠ 0) : scaledHyperbolicDiscriminant N hN :=
  Submodule.Quotient.mk (scaledHyperbolicDualGenE N hN)

/-- Discriminant image `f ∈ U_N` of the second natural isotropic generator `(0, 1/N)`. -/
noncomputable def scaledHyperbolicGenF (N : ℤ) (hN : N ≠ 0) : scaledHyperbolicDiscriminant N hN :=
  Submodule.Quotient.mk (scaledHyperbolicDualGenF N hN)

private lemma int_sign_of_lt {N : ℤ} (h : N < 0) : Int.sign N = -1 := by
  cases N with
  | ofNat m => exact absurd h (by simp)
  | negSucc m => rfl

private lemma int_sign_of_gt {N : ℤ} (h : 0 < N) : Int.sign N = 1 := by
  cases N with
  | ofNat m =>
    cases m with
    | zero => exact absurd h (lt_irrefl 0)
    | succ k => rfl
  | negSucc m => exact absurd h (by simp)

private lemma sign_mul_sign_of_ne_zero {N : ℤ} (hN : N ≠ 0) : Int.sign N * Int.sign N = 1 := by
  rcases lt_trichotomy N 0 with hlt | heq | hgt
  · rw [int_sign_of_lt hlt]; norm_num
  · exact absurd heq hN
  · rw [int_sign_of_gt hgt]; norm_num

/-- First coordinate linear functional `x ↦ N * x₀` on `II_{1,1}(N)^*`. -/
noncomputable def scaledHyperbolicDualCoord0 (N : ℤ) :
    (scaledHyperbolicLattice N).dualCarrier →ₗ[ℤ] ℤ where
  toFun x := (scaledHyperbolicLattice N).dualPairing x ⟨![0, 1], mem_scaledHyperbolic_basisVec1 N⟩
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

/-- Second coordinate linear functional `x ↦ N * x₁` on `II_{1,1}(N)^*`. -/
noncomputable def scaledHyperbolicDualCoord1 (N : ℤ) :
    (scaledHyperbolicLattice N).dualCarrier →ₗ[ℤ] ℤ where
  toFun x := (scaledHyperbolicLattice N).dualPairing x ⟨![1, 0], mem_scaledHyperbolic_basisVec0 N⟩
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

private lemma dualCoord0_cast {N : ℤ} (x : (scaledHyperbolicLattice N).dualCarrier) :
    (scaledHyperbolicDualCoord0 N x : ℚ) = (N : ℚ) * (x : Fin 2 → ℚ) 0 := by
  change ((scaledHyperbolicLattice N).dualPairing x ⟨![0, 1], _⟩ : ℚ) = _
  rw [IntegralLattice.dualPairing_cast, scaledHyperbolic_form_apply]
  simp

private lemma dualCoord1_cast {N : ℤ} (x : (scaledHyperbolicLattice N).dualCarrier) :
    (scaledHyperbolicDualCoord1 N x : ℚ) = (N : ℚ) * (x : Fin 2 → ℚ) 1 := by
  change ((scaledHyperbolicLattice N).dualPairing x ⟨![1, 0], _⟩ : ℚ) = _
  rw [IntegralLattice.dualPairing_cast, scaledHyperbolic_form_apply]
  simp

private lemma dualCoord_genE {N : ℤ} (hN : N ≠ 0) :
    scaledHyperbolicDualCoord0 N (scaledHyperbolicDualGenE N hN) = 1 ∧
      scaledHyperbolicDualCoord1 N (scaledHyperbolicDualGenE N hN) = 0 := by
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  constructor
  · apply Int.cast_injective (α := ℚ)
    rw [dualCoord0_cast]
    change (N : ℚ) * (1 / (N : ℚ)) = (1 : ℚ)
    field_simp
  · apply Int.cast_injective (α := ℚ)
    rw [dualCoord1_cast]
    change (N : ℚ) * (0 : ℚ) = (0 : ℚ)
    simp

private lemma dualCoord_genF {N : ℤ} (hN : N ≠ 0) :
    scaledHyperbolicDualCoord0 N (scaledHyperbolicDualGenF N hN) = 0 ∧
      scaledHyperbolicDualCoord1 N (scaledHyperbolicDualGenF N hN) = 1 := by
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  constructor
  · apply Int.cast_injective (α := ℚ)
    rw [dualCoord0_cast]
    change (N : ℚ) * (0 : ℚ) = (0 : ℚ)
    simp
  · apply Int.cast_injective (α := ℚ)
    rw [dualCoord1_cast]
    change (N : ℚ) * (1 / (N : ℚ)) = (1 : ℚ)
    field_simp

private lemma mem_carrierInDual_iff_dualCoord_dvd {N : ℤ} (hN : N ≠ 0)
    (x : (scaledHyperbolicLattice N).dualCarrier) :
    x ∈ (scaledHyperbolicLattice N).carrierInDual ↔
      (N.natAbs : ℤ) ∣ scaledHyperbolicDualCoord0 N x ∧
        (N.natAbs : ℤ) ∣ scaledHyperbolicDualCoord1 N x := by
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  rw [IntegralLattice.mem_carrierInDual_iff, mem_scaledHyperbolic_carrier_iff]
  constructor
  · intro hx
    obtain ⟨z₀, hz₀⟩ := hx 0
    obtain ⟨z₁, hz₁⟩ := hx 1
    have hd0 : N ∣ scaledHyperbolicDualCoord0 N x := ⟨z₀, by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [dualCoord0_cast, hz₀]⟩
    have hd1 : N ∣ scaledHyperbolicDualCoord1 N x := ⟨z₁, by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [dualCoord1_cast, hz₁]⟩
    exact ⟨Int.natAbs_dvd.mpr hd0, Int.natAbs_dvd.mpr hd1⟩
  · rintro ⟨h0, h1⟩ i
    obtain ⟨z₀, hz₀⟩ := Int.natAbs_dvd.mp h0
    obtain ⟨z₁, hz₁⟩ := Int.natAbs_dvd.mp h1
    fin_cases i
    · refine ⟨z₀, ?_⟩
      have hc : (scaledHyperbolicDualCoord0 N x : ℚ) = (N : ℚ) * (z₀ : ℚ) := by
        exact_mod_cast hz₀
      rw [dualCoord0_cast] at hc
      exact mul_left_cancel₀ hNq hc.symm
    · refine ⟨z₁, ?_⟩
      have hc : (scaledHyperbolicDualCoord1 N x : ℚ) = (N : ℚ) * (z₁ : ℚ) := by
        exact_mod_cast hz₁
      rw [dualCoord1_cast] at hc
      exact mul_left_cancel₀ hNq hc.symm

/-- Linear quotient-lift map `II_{1,1}(N)^* →ₗ[ℤ] H(ℤ/|N|ℤ)`. -/
noncomputable def scaledHyperbolicDualToHyperbolic (N : ℤ) [NeZero N.natAbs] :
    (scaledHyperbolicLattice N).dualCarrier →ₗ[ℤ] hyperbolic (ZMod N.natAbs) where
  toFun x := (((scaledHyperbolicDualCoord0 N x : ZMod N.natAbs),
      (Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs) :
    ZMod N.natAbs × CharacterModule (ZMod N.natAbs))
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · change ((scaledHyperbolicDualCoord0 N (x + y) : ℤ) : ZMod N.natAbs) =
        ((scaledHyperbolicDualCoord0 N x : ℤ) : ZMod N.natAbs) +
          ((scaledHyperbolicDualCoord0 N y : ℤ) : ZMod N.natAbs)
      rw [map_add, Int.cast_add]
    · change (Int.sign N * scaledHyperbolicDualCoord1 N (x + y)) • zmodStdGen N.natAbs =
        (Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs +
          (Int.sign N * scaledHyperbolicDualCoord1 N y) • zmodStdGen N.natAbs
      rw [map_add, mul_add, add_zsmul]
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · change ((scaledHyperbolicDualCoord0 N (c • x) : ℤ) : ZMod N.natAbs) =
        c • (scaledHyperbolicDualCoord0 N x : ZMod N.natAbs)
      rw [map_zsmul, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
    · change (Int.sign N * scaledHyperbolicDualCoord1 N (c • x)) • zmodStdGen N.natAbs =
        c • ((Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs)
      rw [map_zsmul, smul_eq_mul, mul_left_comm, mul_zsmul]

theorem scaledHyperbolicDualToHyperbolic_eq_zero_iff {N : ℤ} (hN : N ≠ 0)
    [NeZero N.natAbs] (x : (scaledHyperbolicLattice N).dualCarrier) :
    scaledHyperbolicDualToHyperbolic N x = 0 ↔
      x ∈ (scaledHyperbolicLattice N).carrierInDual := by
  rw [mem_carrierInDual_iff_dualCoord_dvd hN]
  have hmk : scaledHyperbolicDualToHyperbolic N x = 0 ↔
      (scaledHyperbolicDualCoord0 N x : ZMod N.natAbs) = 0 ∧
        (Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs = 0 :=
    Prod.ext_iff
  rw [hmk, ZMod.intCast_zmod_eq_zero_iff_dvd, zsmul_zmodStdGen_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ dvd_mul_of_dvd_right h _⟩
  have hmul : (N.natAbs : ℤ) ∣ Int.sign N * (Int.sign N * scaledHyperbolicDualCoord1 N x) :=
    dvd_mul_of_dvd_right h _
  rwa [← mul_assoc, sign_mul_sign_of_ne_zero hN, one_mul] at hmul

theorem scaledHyperbolicDualToHyperbolic_bijective (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] :
    Function.Bijective
      ((scaledHyperbolicLattice N).carrierInDual.liftQ (scaledHyperbolicDualToHyperbolic N)
        fun x hx ↦
          LinearMap.mem_ker.mpr ((scaledHyperbolicDualToHyperbolic_eq_zero_iff hN x).mpr hx)) := by
  let L := scaledHyperbolicLattice N
  let φ := L.carrierInDual.liftQ (scaledHyperbolicDualToHyperbolic N) fun x hx ↦
    LinearMap.mem_ker.mpr ((scaledHyperbolicDualToHyperbolic_eq_zero_iff hN x).mpr hx)
  refine ⟨(injective_iff_map_eq_zero φ).mpr fun q hq ↦ ?_, fun ⟨u, χ⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx : scaledHyperbolicDualToHyperbolic N x = 0 := hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((scaledHyperbolicDualToHyperbolic_eq_zero_iff hN x).mp hx)
  · obtain ⟨b, rfl⟩ := zmodStdGen_surjective N.natAbs χ
    let x := (u.val : ℤ) • scaledHyperbolicDualGenE N hN +
      (Int.sign N * (b : ℤ)) • scaledHyperbolicDualGenF N hN
    refine ⟨Submodule.Quotient.mk x, Prod.ext ?_ ?_⟩
    · change ((scaledHyperbolicDualCoord0 N x : ℤ) : ZMod N.natAbs) = u
      rw [map_add, map_zsmul, map_zsmul, (dualCoord_genE hN).1, (dualCoord_genF hN).1,
        smul_zero, add_zero, smul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    · change (Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs =
        b • zmodStdGen N.natAbs
      rw [map_add, map_zsmul, map_zsmul, (dualCoord_genE hN).2, (dualCoord_genF hN).2,
        smul_zero, zero_add, smul_eq_mul, mul_one, ← mul_assoc,
        sign_mul_sign_of_ne_zero hN, one_mul, natCast_zsmul]

theorem scaledHyperbolicDualToHyperbolic_map_app (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] (q : scaledHyperbolicDiscriminant N hN) :
    (hyperbolic (ZMod N.natAbs)).quadratic
        ((scaledHyperbolicLattice N).carrierInDual.liftQ (scaledHyperbolicDualToHyperbolic N)
          (fun x hx ↦ LinearMap.mem_ker.mpr
            ((scaledHyperbolicDualToHyperbolic_eq_zero_iff hN x).mpr hx)) q) =
      (scaledHyperbolicDiscriminant N hN).quadratic q := by
  let _ := isNondegenerate_scaledHyperbolicLattice hN
  let L := scaledHyperbolicLattice N
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (hyperbolic (ZMod N.natAbs)).quadratic (scaledHyperbolicDualToHyperbolic N x) =
    L.discriminantQuadraticMap (isEven_scaledHyperbolicLattice N) (Submodule.Quotient.mk x)
  rw [IntegralLattice.discriminantQuadraticMap_mk, hyperbolic_quadratic]
  change ((Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs)
      (scaledHyperbolicDualCoord0 N x : ZMod N.natAbs) =
    ((L.form x x / 2 : ℚ) : AddCircle (1 : ℚ))
  rw [show (scaledHyperbolicDualCoord0 N x : ZMod N.natAbs) =
        (scaledHyperbolicDualCoord0 N x : ℤ) • (1 : ZMod N.natAbs) by simp [zsmul_eq_mul],
    map_zsmul]
  change (scaledHyperbolicDualCoord0 N x : ℤ) •
      ((Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs (1 : ZMod N.natAbs)) = _
  rw [zmodStdGen_apply]
  have hstd : ZMod.toRatAddCircle N.natAbs (1 : ZMod N.natAbs) =
      ((1 / (N.natAbs : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
    rw [← Nat.cast_one (R := ZMod N.natAbs), ZMod.toRatAddCircle_natCast, Nat.cast_one]
  rw [hstd, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul]
  congr 1
  have hLform : L.form x x / 2 = (N : ℚ) * ((x : Fin 2 → ℚ) 0 * (x : Fin 2 → ℚ) 1) := by
    change (scaledHyperbolicLattice N).form x x / 2 = _
    rw [scaledHyperbolic_form_apply]; ring
  have hNabsq : (N.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  have hsignN' : Int.sign N * (N.natAbs : ℤ) = N := by
    rcases lt_trichotomy N 0 with hlt | heq | hgt
    · rw [int_sign_of_lt hlt]; omega
    · exact absurd heq hN
    · rw [int_sign_of_gt hgt]; omega
  have hsignN : (Int.sign N : ℚ) * (N.natAbs : ℚ) = (N : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) hsignN'
    rwa [Int.cast_mul, Int.cast_natCast] at h
  have hsignsq : (Int.sign N : ℚ) * (Int.sign N : ℚ) = 1 := by
    exact_mod_cast sign_mul_sign_of_ne_zero hN
  rw [hLform, zsmul_eq_mul, zsmul_eq_mul]
  calc (scaledHyperbolicDualCoord0 N x : ℚ) *
          ((Int.sign N * scaledHyperbolicDualCoord1 N x : ℤ) * (1 / (N.natAbs : ℚ)))
      = ((N : ℚ) * (x : Fin 2 → ℚ) 0) * ((Int.sign N : ℚ) * ((N : ℚ) * (x : Fin 2 → ℚ) 1)) /
          (N.natAbs : ℚ) := by
        push_cast; rw [dualCoord0_cast, dualCoord1_cast]; ring
    _ = ((Int.sign N : ℚ) * (N.natAbs : ℚ)) * ((Int.sign N : ℚ) * (N.natAbs : ℚ)) *
          (Int.sign N : ℚ) * ((x : Fin 2 → ℚ) 0 * (x : Fin 2 → ℚ) 1) / (N.natAbs : ℚ) := by
        rw [hsignN]; ring
    _ = (Int.sign N : ℚ) * (Int.sign N : ℚ) * (Int.sign N : ℚ) * (N.natAbs : ℚ) *
          ((x : Fin 2 → ℚ) 0 * (x : Fin 2 → ℚ) 1) := by
        field_simp
    _ = (Int.sign N : ℚ) * (N.natAbs : ℚ) * ((x : Fin 2 → ℚ) 0 * (x : Fin 2 → ℚ) 1) := by
        rw [hsignsq, one_mul]
    _ = (N : ℚ) * ((x : Fin 2 → ℚ) 0 * (x : Fin 2 → ℚ) 1) := by rw [hsignN]

/-- Canonical finite quadratic module isometry `U_N ≅ H(ℤ/|N|ℤ)` mapping `e ↦ (1, 0)` and
`f ↦ (0, sign(N) • zmodStdGen |N|)`. -/
noncomputable def scaledHyperbolicDiscriminantIsometry (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] :
    FiniteQuadraticModule.Isometry (scaledHyperbolicDiscriminant N hN)
      (hyperbolic (ZMod N.natAbs)) where
  toLinearEquiv := LinearEquiv.ofBijective
    ((scaledHyperbolicLattice N).carrierInDual.liftQ (scaledHyperbolicDualToHyperbolic N)
      fun x hx ↦ LinearMap.mem_ker.mpr ((scaledHyperbolicDualToHyperbolic_eq_zero_iff hN x).mpr hx))
    (scaledHyperbolicDualToHyperbolic_bijective N hN)
  map_app' := scaledHyperbolicDualToHyperbolic_map_app N hN

private def mkHyp (n : ℕ) [NeZero n] (a : ZMod n) (χ : CharacterModule (ZMod n)) :
    hyperbolic (ZMod n) :=
  (a, χ)

private theorem scaledHyperbolicDiscriminantIsometry_apply_smul (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] (a b : ℤ) :
    scaledHyperbolicDiscriminantIsometry N hN
        (a • scaledHyperbolicGenE N hN + b • scaledHyperbolicGenF N hN) =
      mkHyp N.natAbs (a : ZMod N.natAbs) ((Int.sign N * b) • zmodStdGen N.natAbs) := by
  let x := a • scaledHyperbolicDualGenE N hN + b • scaledHyperbolicDualGenF N hN
  change scaledHyperbolicDualToHyperbolic N x = _
  refine Prod.ext ?_ ?_
  · change ((scaledHyperbolicDualCoord0 N x : ℤ) : ZMod N.natAbs) = (a : ZMod N.natAbs)
    rw [map_add, map_zsmul, map_zsmul, (dualCoord_genE hN).1, (dualCoord_genF hN).1,
      smul_zero, add_zero, smul_eq_mul, mul_one]
  · change (Int.sign N * scaledHyperbolicDualCoord1 N x) • zmodStdGen N.natAbs =
      (Int.sign N * b) • zmodStdGen N.natAbs
    rw [map_add, map_zsmul, map_zsmul, (dualCoord_genE hN).2, (dualCoord_genF hN).2,
      smul_zero, zero_add, smul_eq_mul, mul_one]

@[simp] theorem scaledHyperbolicDiscriminantIsometry_genE (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] :
    scaledHyperbolicDiscriminantIsometry N hN (scaledHyperbolicGenE N hN) =
      ((1 : ZMod N.natAbs), (0 : CharacterModule (ZMod N.natAbs))) := by
  have h := scaledHyperbolicDiscriminantIsometry_apply_smul N hN 1 0
  simpa [mkHyp] using h

@[simp] theorem scaledHyperbolicDiscriminantIsometry_genF (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] :
    scaledHyperbolicDiscriminantIsometry N hN (scaledHyperbolicGenF N hN) =
      ((0 : ZMod N.natAbs), Int.sign N • zmodStdGen N.natAbs) := by
  have h := scaledHyperbolicDiscriminantIsometry_apply_smul N hN 0 1
  simpa [mkHyp] using h

@[simp] theorem quadratic_scaledHyperbolicGenE (N : ℤ) (hN : N ≠ 0) :
    (scaledHyperbolicDiscriminant N hN).quadratic (scaledHyperbolicGenE N hN) = 0 := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have hgenE : scaledHyperbolicDiscriminantIsometry N hN (scaledHyperbolicGenE N hN) =
      mkHyp N.natAbs 1 0 :=
    scaledHyperbolicDiscriminantIsometry_genE N hN
  rw [← (scaledHyperbolicDiscriminantIsometry N hN).map_app, hgenE, hyperbolic_quadratic]
  rfl

@[simp] theorem quadratic_scaledHyperbolicGenF (N : ℤ) (hN : N ≠ 0) :
    (scaledHyperbolicDiscriminant N hN).quadratic (scaledHyperbolicGenF N hN) = 0 := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have hgenF : scaledHyperbolicDiscriminantIsometry N hN (scaledHyperbolicGenF N hN) =
      mkHyp N.natAbs 0 (Int.sign N • zmodStdGen N.natAbs) :=
    scaledHyperbolicDiscriminantIsometry_genF N hN
  rw [← (scaledHyperbolicDiscriminantIsometry N hN).map_app, hgenF, hyperbolic_quadratic]
  change (Int.sign N • zmodStdGen N.natAbs) (0 : ZMod N.natAbs) = 0
  exact map_zero _

theorem natAbs_nsmul_scaledHyperbolicGenE (N : ℤ) (hN : N ≠ 0) :
    N.natAbs • scaledHyperbolicGenE N hN = 0 := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  apply (scaledHyperbolicDiscriminantIsometry N hN).injective
  change (scaledHyperbolicDiscriminantIsometry N hN).toLinearEquiv
      (N.natAbs • scaledHyperbolicGenE N hN) =
    (scaledHyperbolicDiscriminantIsometry N hN).toLinearEquiv 0
  rw [map_nsmul, map_zero]
  change N.natAbs • scaledHyperbolicDiscriminantIsometry N hN (scaledHyperbolicGenE N hN) = 0
  rw [scaledHyperbolicDiscriminantIsometry_genE]
  refine Prod.ext ?_ ?_
  · change N.natAbs • (1 : ZMod N.natAbs) = 0; simp [nsmul_eq_mul]
  · change N.natAbs • (0 : CharacterModule (ZMod N.natAbs)) = 0; simp

theorem natAbs_nsmul_scaledHyperbolicGenF (N : ℤ) (hN : N ≠ 0) :
    N.natAbs • scaledHyperbolicGenF N hN = 0 := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  apply (scaledHyperbolicDiscriminantIsometry N hN).injective
  change (scaledHyperbolicDiscriminantIsometry N hN).toLinearEquiv
      (N.natAbs • scaledHyperbolicGenF N hN) =
    (scaledHyperbolicDiscriminantIsometry N hN).toLinearEquiv 0
  rw [map_nsmul, map_zero]
  change N.natAbs • scaledHyperbolicDiscriminantIsometry N hN (scaledHyperbolicGenF N hN) = 0
  rw [scaledHyperbolicDiscriminantIsometry_genF]
  refine Prod.ext ?_ ?_
  · change N.natAbs • (0 : ZMod N.natAbs) = 0; simp
  · change N.natAbs • (Int.sign N • zmodStdGen N.natAbs) = 0
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm (N.natAbs : ℤ), mul_zsmul, natCast_zsmul,
      (nsmul_zmodStdGen_eq_zero_iff N.natAbs N.natAbs).mpr dvd_rfl, smul_zero]

/-! ## Corollary 5.5 (`\label{hypcyc}`): Basis for `ℂ[U_N]^{inv}` -/

/-- Explicit invariant vector `a_d = ∑_{d ∣ a} ∑_{(|N|/d) ∣ b} e_{a e + b f}` in `ℂ[U_N]`
for `N ≠ 0` and positive divisor `d ∣ N`. -/
noncomputable def scaledHyperbolicCyclicVec (N : ℤ) (hN : N ≠ 0) (d : ℕ) :
    scaledHyperbolicDiscriminant N hN → ℂ :=
  ∑ a ∈ (Finset.range N.natAbs).filter (d ∣ ·),
    ∑ b ∈ (Finset.range N.natAbs).filter (N.natAbs / d ∣ ·),
      (scaledHyperbolicDiscriminant N hN).weilE
        (a • scaledHyperbolicGenE N hN + b • scaledHyperbolicGenF N hN)

private lemma isometryLinearEquiv_symm_hyperbolicCyclicVec (N : ℤ) (hN : N ≠ 0)
    [NeZero N.natAbs] {d : ℕ} (hd : d ∣ N.natAbs) :
    isometryLinearEquiv (scaledHyperbolicDiscriminantIsometry N hN).symm
        (hyperbolicCyclicVec N.natAbs d) =
      scaledHyperbolicCyclicVec N hN d := by
  let e := scaledHyperbolicDiscriminantIsometry N hN
  change isometryLinearEquiv e.symm
      (∑ a ∈ (Finset.range N.natAbs).filter (d ∣ ·),
        ∑ b ∈ (Finset.range N.natAbs).filter (N.natAbs / d ∣ ·),
          (hyperbolic (ZMod N.natAbs)).weilE
            (mkHyp N.natAbs (a : ZMod N.natAbs) (b • zmodStdGen N.natAbs))) =
    ∑ a ∈ (Finset.range N.natAbs).filter (d ∣ ·),
      ∑ b ∈ (Finset.range N.natAbs).filter (N.natAbs / d ∣ ·),
        (scaledHyperbolicDiscriminant N hN).weilE
          (a • scaledHyperbolicGenE N hN + b • scaledHyperbolicGenF N hN)
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  have himg : ∀ b : ℕ,
      isometryLinearEquiv e.symm ((hyperbolic (ZMod N.natAbs)).weilE
        (mkHyp N.natAbs (a : ZMod N.natAbs) (b • zmodStdGen N.natAbs))) =
      (scaledHyperbolicDiscriminant N hN).weilE
        (a • scaledHyperbolicGenE N hN + (Int.sign N * (b : ℤ)) • scaledHyperbolicGenF N hN) :=
    fun b ↦ by
      rw [isometryLinearEquiv_weilE]
      congr 1
      apply e.toLinearEquiv.injective
      change e (e.symm (mkHyp N.natAbs (a : ZMod N.natAbs) (b • zmodStdGen N.natAbs))) =
        e.toLinearEquiv (a • scaledHyperbolicGenE N hN +
          (Int.sign N * (b : ℤ)) • scaledHyperbolicGenF N hN)
      have hmap : e.toLinearEquiv (a • scaledHyperbolicGenE N hN +
            (Int.sign N * (b : ℤ)) • scaledHyperbolicGenF N hN) =
          a • e (scaledHyperbolicGenE N hN) +
            (Int.sign N * (b : ℤ)) • e (scaledHyperbolicGenF N hN) := by
        rw [map_add, map_nsmul, map_zsmul]
        rfl
      rw [e.apply_symm_apply, hmap, scaledHyperbolicDiscriminantIsometry_genE,
        scaledHyperbolicDiscriminantIsometry_genF]
      refine Prod.ext ?_ ?_
      · change (a : ZMod N.natAbs) =
          a • (1 : ZMod N.natAbs) + (Int.sign N * (b : ℤ)) • (0 : ZMod N.natAbs)
        simp [nsmul_eq_mul]
      · change b • zmodStdGen N.natAbs =
          a • (0 : CharacterModule (ZMod N.natAbs)) +
            (Int.sign N * (b : ℤ)) • (Int.sign N • zmodStdGen N.natAbs)
        symm
        rw [← natCast_zsmul, smul_zero, zero_add, ← mul_zsmul, mul_right_comm,
          sign_mul_sign_of_ne_zero hN, one_mul, natCast_zsmul]
  simp_rw [himg]
  rcases lt_trichotomy N 0 with hneg | h0 | hpos
  · have hsign : Int.sign N = -1 := int_sign_of_lt hneg
    simp_rw [hsign, neg_one_mul]
    let S := (Finset.range N.natAbs).filter (N.natAbs / d ∣ ·)
    let inv : ℕ → ℕ := fun b ↦ if b = 0 then 0 else N.natAbs - b
    have hinv_mem : ∀ b ∈ S, inv b ∈ S := fun b hb ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
      by_cases hb0 : b = 0
      · simp [inv, hb0, Int.natAbs_pos.mpr hN]
      · simp only [inv, ite_eq_right hb0]
        exact ⟨by omega, Nat.dvd_sub (Nat.div_dvd_of_dvd hd) hb.2⟩
    have hinv_invol : ∀ b ∈ S, inv (inv b) = b := fun b hb ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hb
      by_cases hb0 : b = 0
      · simp [inv, hb0]
      · have hnb0 : N.natAbs - b ≠ 0 := by omega
        simp only [inv, ite_eq_right hb0, ite_eq_right hnb0]
        omega
    have hterm : ∀ b ∈ S,
        (scaledHyperbolicDiscriminant N hN).weilE
            (a • scaledHyperbolicGenE N hN + (-(b : ℤ)) • scaledHyperbolicGenF N hN) =
          (scaledHyperbolicDiscriminant N hN).weilE
            (a • scaledHyperbolicGenE N hN + inv b • scaledHyperbolicGenF N hN) := fun b hb ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hb
      congr 2
      by_cases hb0 : b = 0
      · simp [inv, hb0]
      · simp only [inv, ite_eq_right hb0]
        have hfb : (-(b : ℤ)) • scaledHyperbolicGenF N hN =
            (N.natAbs - b) • scaledHyperbolicGenF N hN := by
          calc (-(b : ℤ)) • scaledHyperbolicGenF N hN
              = ((-(b : ℤ)) + (N.natAbs : ℤ)) • scaledHyperbolicGenF N hN := by
                rw [add_zsmul, natCast_zsmul, natAbs_nsmul_scaledHyperbolicGenF N hN, add_zero]
            _ = ((N.natAbs - b : ℕ) : ℤ) • scaledHyperbolicGenF N hN := by
                congr 1; omega
            _ = (N.natAbs - b) • scaledHyperbolicGenF N hN := natCast_zsmul _ _
        rw [hfb]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_bij (fun b _ ↦ inv b) hinv_mem
      (fun b₁ hb₁ b₂ hb₂ heq ↦ by
        have := congrArg inv heq
        rwa [hinv_invol b₁ hb₁, hinv_invol b₂ hb₂] at this)
      (fun b hb ↦ ⟨inv b, hinv_mem b hb, hinv_invol b hb⟩)
      fun _ _ ↦ rfl
  · exact absurd h0 hN
  · have hsign : Int.sign N = 1 := int_sign_of_gt hpos
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsign, one_mul, natCast_zsmul]

theorem scaledHyperbolicCyclicVec_mem_weilInvariantSubspace (N : ℤ) (hN : N ≠ 0)
    {d : ℕ} (hd : d ∣ N.natAbs) :
    scaledHyperbolicCyclicVec N hN d ∈
      weilInvariantSubspace (scaledHyperbolicDiscriminant N hN)
        (isNondegenerate_scaledHyperbolicDiscriminant hN) := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  rw [← isometryLinearEquiv_symm_hyperbolicCyclicVec N hN hd]
  let e := (scaledHyperbolicDiscriminantIsometry N hN).symm
  let eqv := isometryLinearEquiv_weilInvariantSubspace
    (isNondegenerate_hyperbolic (ZMod N.natAbs)) e
  exact (eqv ⟨hyperbolicCyclicVec N.natAbs d,
    hyperbolicCyclicVec_mem_weilInvariantSubspace hd⟩).2

theorem finrank_weilInvariantSubspace_scaledHyperbolic (N : ℤ) (hN : N ≠ 0) :
    Module.finrank ℂ
        (weilInvariantSubspace (scaledHyperbolicDiscriminant N hN)
          (isNondegenerate_scaledHyperbolicDiscriminant hN)) =
      N.natAbs.divisors.card := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  rw [finrank_weilInvariantSubspace_of_isometry (isNondegenerate_scaledHyperbolicDiscriminant hN)
      (scaledHyperbolicDiscriminantIsometry N hN)]
  exact finrank_weilInvariantSubspace_hyperbolic_zmod N.natAbs

/-- **Corollary 5.5 (`\label{hypcyc}`)**: for `N : ℤ`, `N ≠ 0`, the invariant subspace
`ℂ[U_N]^{inv}` of the discriminant form `U_N` of `II_{1,1}(N)` has explicit basis
`{a_d}_{d ∣ N}` indexed by `N.natAbs.divisors`. -/
noncomputable def scaledHyperbolicCyclicBasis (N : ℤ) (hN : N ≠ 0) :
    Module.Basis N.natAbs.divisors ℂ
      (weilInvariantSubspace (scaledHyperbolicDiscriminant N hN)
        (isNondegenerate_scaledHyperbolicDiscriminant hN)) :=
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  let e := (scaledHyperbolicDiscriminantIsometry N hN).symm
  let eqv : weilInvariantSubspace (hyperbolic (ZMod N.natAbs))
        (isNondegenerate_hyperbolic (ZMod N.natAbs)) ≃ₗ[ℂ]
      weilInvariantSubspace (scaledHyperbolicDiscriminant N hN)
        (isNondegenerate_scaledHyperbolicDiscriminant hN) :=
    (isometryLinearEquiv_weilInvariantSubspace
      (isNondegenerate_hyperbolic (ZMod N.natAbs)) e).trans
      (LinearEquiv.ofEq _ _ rfl)
  (hyperbolicCyclicBasis N.natAbs).map eqv

@[simp] theorem scaledHyperbolicCyclicBasis_apply (N : ℤ) (hN : N ≠ 0)
    (d : N.natAbs.divisors) :
    (scaledHyperbolicCyclicBasis N hN d : scaledHyperbolicDiscriminant N hN → ℂ) =
      scaledHyperbolicCyclicVec N hN d.1 := by
  let _ : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  dsimp only [scaledHyperbolicCyclicBasis]
  rw [Module.Basis.map_apply]
  change isometryLinearEquiv (scaledHyperbolicDiscriminantIsometry N hN).symm
      ((hyperbolicCyclicBasis N.natAbs d : hyperbolic (ZMod N.natAbs) → ℂ)) =
    scaledHyperbolicCyclicVec N hN d.1
  rw [hyperbolicCyclicBasis_apply]
  exact isometryLinearEquiv_symm_hyperbolicCyclicVec N hN (Nat.dvd_of_mem_divisors d.2)

end ScaledHyperbolicLattice

end Papers.arxiv_2106_03247
