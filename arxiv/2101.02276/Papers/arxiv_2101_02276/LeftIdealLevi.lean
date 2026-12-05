module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan M S Shlaka, "Local Systems of Simple
   Locally Finite Associative Algebras", arXiv:2101.02276, https://arxiv.org/abs/2101.02276.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.Jacobson.NonUnital
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CentralSimple.Bimodule

/-!
# Wedderburn–Malcev Left-Ideal Splitting (`Theorem 4.4`)

Formalizes the Wedderburn–Malcev section theorem and Theorem 4.4 (`arXiv:2101.02276`,
`main.tex:560-566`, citing Baranov–Mudrov–Shlaka, Theorem 6) for both unital and non-unital
finite-dimensional associative `F`-algebras: if the semisimple quotient modulo the Jacobson radical
is separable over `F` and `I` is a left ideal, then there exists a semisimple Levi subalgebra `S`
complementing the Jacobson radical such that `I = (I ∩ S) ⊕ (I ∩ rad)`.

## Main declarations

- `Papers.«arxiv-2101.02276».exists_subalgebra_isCompl_jacobson_of_leftIdeal`: unital
  Wedderburn–Malcev Levi subalgebra splitting a given left ideal (Theorem 4.4, citing
  Baranov–Mudrov–Shlaka Theorem 6).
- `Papers.«arxiv-2101.02276».exists_nonUnitalSubalgebra_isCompl_jacobson_of_leftIdeal`: general
  non-unital Wedderburn–Malcev Levi subalgebra splitting a given left ideal (Theorem 4.4 under the
  paper's standing non-unital convention, proved via `Unitization F B`).

## Source correspondence

- `arXiv:2101.02276`, Section 4, Theorem 4.4 (`main.tex:560-566`, citing Theorem 6 of
  Baranov–Mudrov–Shlaka).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

section LeftIdealLevi

open MulOpposite
open scoped TensorProduct

universe uF uA uB

private noncomputable def mulOpLinear (F R : Type*) [Field F] [Ring R] [Algebra F R] :
    R ⊗[F] Rᵐᵒᵖ →ₗ[F] R :=
  _root_.TensorProduct.lift ((LinearMap.mul F R).compl₂ (opLinearEquiv F).symm.toLinearMap)

private theorem mulOpLinear_tmul {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (a : R) (b : Rᵐᵒᵖ) : mulOpLinear F R (a ⊗ₜ[F] b) = a * b.unop := rfl

private lemma isSemisimpleRing_enveloping_of_algEquiv {F Q₁ Q₂ : Type*}
    [Field F] [Ring Q₁] [Algebra F Q₁] [Ring Q₂] [Algebra F Q₂]
    (e : Q₁ ≃ₐ[F] Q₂) [IsSemisimpleRing (Q₁ ⊗[F] Q₁ᵐᵒᵖ)] :
    IsSemisimpleRing (Q₂ ⊗[F] Q₂ᵐᵒᵖ) :=
  (Algebra.TensorProduct.congr e (AlgEquiv.op e)).toRingEquiv.isSemisimpleRing

private lemma exists_envelopingSeparabilityIdempotent (F R : Type*) [Field F] [Ring R]
    [Algebra F R] [IsSemisimpleRing (R ⊗[F] Rᵐᵒᵖ)] :
    ∃ e : R ⊗[F] Rᵐᵒᵖ,
      mulOpLinear F R e = 1 ∧
      ∀ a : R, (a ⊗ₜ[F] (1 : Rᵐᵒᵖ)) * e = ((1 : R) ⊗ₜ[F] op a) * e := by
  let M := TauCeti.Bimodule (AlgHom.id F R)
  have : Module.Projective (R ⊗[F] Rᵐᵒᵖ) M := Module.projective_of_isSemisimpleRing _ _
  let μ : (R ⊗[F] Rᵐᵒᵖ) →ₗ[R ⊗[F] Rᵐᵒᵖ] M :=
    LinearMap.toSpanSingleton (R ⊗[F] Rᵐᵒᵖ) M (TauCeti.Bimodule.of (AlgHom.id F R) 1)
  have hμ_surj : Function.Surjective μ := fun m ↦ by
    refine ⟨((TauCeti.Bimodule.of (AlgHom.id F R)).symm m) ⊗ₜ[F] (1 : Rᵐᵒᵖ), ?_⟩
    change (((TauCeti.Bimodule.of (AlgHom.id F R)).symm m) ⊗ₜ[F] (1 : Rᵐᵒᵖ)) •
        TauCeti.Bimodule.of (AlgHom.id F R) 1 = m
    rw [TauCeti.Bimodule.smul_of]
    simp
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property μ LinearMap.id hμ_surj
  let e : R ⊗[F] Rᵐᵒᵖ := σ (TauCeti.Bimodule.of (AlgHom.id F R) 1)
  have hμ_eq (z : R ⊗[F] Rᵐᵒᵖ) :
      (TauCeti.Bimodule.of (AlgHom.id F R)).symm (μ z) = mulOpLinear F R z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      change (TauCeti.Bimodule.of (AlgHom.id F R)).symm
          ((a ⊗ₜ[F] b) • TauCeti.Bimodule.of (AlgHom.id F R) 1) = a * b.unop
      rw [TauCeti.Bimodule.symm_smul]
      simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
  refine ⟨e, ?_, fun a ↦ ?_⟩
  · have h1 : μ e = TauCeti.Bimodule.of (AlgHom.id F R) 1 :=
      LinearMap.congr_fun hσ (TauCeti.Bimodule.of (AlgHom.id F R) 1)
    rw [← hμ_eq e, h1, LinearEquiv.symm_apply_apply]
  · have hleft : (a ⊗ₜ[F] (1 : Rᵐᵒᵖ)) * e =
        σ ((a ⊗ₜ[F] (1 : Rᵐᵒᵖ)) • TauCeti.Bimodule.of (AlgHom.id F R) 1) := by
      rw [map_smul]
      rfl
    have hright : ((1 : R) ⊗ₜ[F] op a) * e =
        σ (((1 : R) ⊗ₜ[F] op a) • TauCeti.Bimodule.of (AlgHom.id F R) 1) := by
      rw [map_smul]
      rfl
    rw [hleft, hright, TauCeti.Bimodule.smul_of, TauCeti.Bimodule.smul_of]
    simp

private lemma squareZero_algSection_of_envelopingSemisimple
    {F : Type uF} {B : Type uB} [Field F] [Ring B] [Algebra F B]
    (J : Ideal B) [J.IsTwoSided] (hJ2 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    [IsSemisimpleRing ((B ⧸ J) ⊗[F] (B ⧸ J)ᵐᵒᵖ)] :
    ∃ σ : (B ⧸ J) →ₐ[F] B,
      (Ideal.Quotient.mkₐ F J).comp σ = AlgHom.id F (B ⧸ J) := by
  let π : B →ₐ[F] B ⧸ J := Ideal.Quotient.mkₐ F J
  obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective π.toLinearMap
    (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  have hπf (x : B ⧸ J) : π (f x) = x := DFunLike.congr_fun hf x
  let D (x y : B ⧸ J) : B := f (x * y) - f x * f y
  have hD_mem (x y : B ⧸ J) : D x y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (f (x * y) - f x * f y) = 0
    have hmul : π (f x * f y) = π (f x) * π (f y) := map_mul π (f x) (f y)
    rw [map_sub, hmul, hπf, hπf, hπf, sub_self]
  have hD_add_left (x₁ x₂ y : B ⧸ J) : D (x₁ + x₂) y = D x₁ y + D x₂ y := by
    simp only [D, add_mul, map_add]
    noncomm_ring
  have hD_smul_left (c : F) (x y : B ⧸ J) : D (c • x) y = c • D x y := by
    simp only [D, smul_mul_assoc, map_smul, smul_sub]
  have hD_add_right (x y₁ y₂ : B ⧸ J) : D x (y₁ + y₂) = D x y₁ + D x y₂ := by
    simp only [D, mul_add, map_add]
    noncomm_ring
  have hD_smul_right (c : F) (x y : B ⧸ J) : D x (c • y) = c • D x y := by
    simp only [D, mul_smul_comm, map_smul, smul_sub]
  let contract (x : B ⧸ J) : ((B ⧸ J) ⊗[F] (B ⧸ J)ᵐᵒᵖ) →ₗ[F] J :=
    _root_.TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦
              ⟨D x u * f v.unop, J.mul_mem_right (f v.unop) (hD_mem x u)⟩
            map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
              simp only [unop_add, map_add, mul_add, Submodule.coe_add]
            map_smul' := fun c v ↦ Subtype.ext <| by
              simp only [unop_smul, map_smul, mul_smul_comm, RingHom.id_apply,
                Submodule.coe_smul_of_tower] }
        map_add' := fun u₁ u₂ ↦ by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, hD_add_right, add_mul,
            LinearMap.add_apply, Submodule.coe_add]
        map_smul' := fun c u ↦ by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, hD_smul_right, smul_mul_assoc,
            LinearMap.smul_apply, RingHom.id_apply, Submodule.coe_smul_of_tower] }
  have hcontract_tmul (x u : B ⧸ J) (v : (B ⧸ J)ᵐᵒᵖ) :
      (contract x (u ⊗ₜ[F] v) : B) = D x u * f v.unop := rfl
  obtain ⟨eSep, heSep_mul, heSep_intertwine⟩ :=
    exists_envelopingSeparabilityIdempotent F (B ⧸ J)
  let g : (B ⧸ J) →ₗ[F] J :=
    { toFun := fun x ↦ contract x eSep
      map_add' := fun x₁ x₂ ↦ by
        change contract (x₁ + x₂) eSep = contract x₁ eSep + contract x₂ eSep
        clear heSep_mul heSep_intertwine
        induction eSep using TensorProduct.inductionOn with
        | tmul u v =>
          apply Subtype.ext
          simp only [Submodule.coe_add, hcontract_tmul, hD_add_left, add_mul]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add, hz₁, hz₂]
          abel
      map_smul' := fun c x ↦ by
        change contract (c • x) eSep = c • contract x eSep
        clear heSep_mul heSep_intertwine
        induction eSep using TensorProduct.inductionOn with
        | tmul u v =>
          apply Subtype.ext
          simp only [Submodule.coe_smul_of_tower, hcontract_tmul, hD_smul_left, smul_mul_assoc]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add, smul_add, hz₁, hz₂] }
  have hcontract_one_op (x y : B ⧸ J) (z : (B ⧸ J) ⊗[F] (B ⧸ J)ᵐᵒᵖ) :
      (contract x (((1 : B ⧸ J) ⊗ₜ[F] op y) * z) : B) = (contract x z : B) * f y := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hcontract_tmul, hcontract_tmul,
        unop_mul, unop_op]
      have hdiff : D x u * f (v.unop * y) - (D x u * f v.unop) * f y =
          D x u * D v.unop y := by
        simp only [D, mul_sub, mul_assoc]
      have hzero : D x u * D v.unop y = 0 := hJ2 _ (hD_mem x u) _ (hD_mem v.unop y)
      rw [hzero, sub_eq_zero] at hdiff
      exact hdiff
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [mul_add, map_add, Submodule.coe_add]
      rw [hz₁, hz₂, add_mul]
  have hcontract_cocycle (x y : B ⧸ J) (z : (B ⧸ J) ⊗[F] (B ⧸ J)ᵐᵒᵖ) :
      (contract (x * y) z : B) - f x * (contract y z : B) -
        (contract x ((y ⊗ₜ[F] (1 : (B ⧸ J)ᵐᵒᵖ)) * z) : B) =
          -(D x y * f (mulOpLinear F (B ⧸ J) z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hcontract_tmul, hcontract_tmul,
        hcontract_tmul, mulOpLinear_tmul]
      have hcoc : D (x * y) u - f x * D y u - D x (y * u) = -(D x y * f u) := by
        simp only [D, mul_assoc]
        noncomm_ring
      have hmul : (D (x * y) u - f x * D y u - D x (y * u)) * f v.unop =
          -(D x y * (f u * f v.unop)) := by
        rw [hcoc]
        noncomm_ring
      have hlin : D (x * y) u * f v.unop - f x * (D y u * f v.unop) -
          D x (y * u) * f v.unop =
          (D (x * y) u - f x * D y u - D x (y * u)) * f v.unop := by
        noncomm_ring
      have hdiff : D x y * f (u * v.unop) - D x y * (f u * f v.unop) =
          D x y * D u v.unop := by
        simp only [D, mul_sub]
      have hzero : D x y * D u v.unop = 0 := hJ2 _ (hD_mem x y) _ (hD_mem u v.unop)
      rw [hzero, sub_eq_zero] at hdiff
      rw [hlin, hmul, ← hdiff]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [mul_add, map_add, Submodule.coe_add]
      linear_combination (norm := noncomm_ring) hz₁ + hz₂
  have hf1_sub : f 1 - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (f 1 - 1) = 0
    rw [map_sub, hπf, map_one, sub_self]
  have hD_mul_f1 (x y : B ⧸ J) : D x y * f 1 = D x y := by
    have hzero : D x y * (f 1 - 1) = 0 := hJ2 _ (hD_mem x y) _ hf1_sub
    have hsub : D x y * f 1 - D x y = 0 := by
      simpa only [mul_sub, mul_one] using hzero
    exact sub_eq_zero.mp hsub
  let σ₀ : (B ⧸ J) →ₗ[F] B := f + (J.restrictScalars F).subtype.comp g
  have hσ₀_apply (x : B ⧸ J) : σ₀ x = f x + (g x).1 := rfl
  have hσ₀_mul (x y : B ⧸ J) : σ₀ (x * y) = σ₀ x * σ₀ y := by
    have hmain := hcontract_cocycle x y eSep
    rw [heSep_intertwine y, hcontract_one_op x y eSep, heSep_mul, hD_mul_f1 x y] at hmain
    have hgg : (g x : B) * (g y : B) = 0 := hJ2 _ (g x).2 _ (g y).2
    have hfg : (contract x eSep : B) = (g x).1 := rfl
    have hfy : (contract y eSep : B) = (g y).1 := rfl
    have hfxy : (contract (x * y) eSep : B) = (g (x * y)).1 := rfl
    rw [hfg, hfy, hfxy] at hmain
    simp only [hσ₀_apply]
    have hD_eq : D x y = f (x * y) - f x * f y := rfl
    rw [hD_eq] at hmain
    linear_combination (norm := noncomm_ring) hmain - hgg
  have hσ₀_one : σ₀ 1 = 1 := by
    have hidem : σ₀ 1 * σ₀ 1 = σ₀ 1 := by
      simpa only [mul_one] using (hσ₀_mul 1 1).symm
    have hmem : 1 - σ₀ 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (1 - (f 1 + (g 1).1)) = 0
      rw [map_sub, map_add, map_one, hπf]
      have hg1 : π (g 1).1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (g 1).2
      rw [hg1, add_zero, sub_self]
    have hsq : (1 - σ₀ 1) * (1 - σ₀ 1) = 0 := hJ2 _ hmem _ hmem
    have hdiff : (1 - σ₀ 1) * (1 - σ₀ 1) = 1 - σ₀ 1 := by
      calc (1 - σ₀ 1) * (1 - σ₀ 1) = 1 - σ₀ 1 - σ₀ 1 + σ₀ 1 * σ₀ 1 := by noncomm_ring
        _ = 1 - σ₀ 1 := by rw [hidem]; noncomm_ring
    rw [hsq] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  let σ : (B ⧸ J) →ₐ[F] B :=
    { toFun := σ₀
      map_one' := hσ₀_one
      map_mul' := hσ₀_mul
      map_zero' := σ₀.map_zero
      map_add' := σ₀.map_add
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          σ₀.map_smul, hσ₀_one] }
  refine ⟨σ, AlgHom.ext fun x ↦ ?_⟩
  change π (f x + (g x).1) = x
  rw [map_add, hπf]
  have hgx : π (g x).1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (g x).2
  rw [hgx, add_zero]

private lemma exists_algSection_jacobson_aux {F : Type uF} [Field F] :
    ∀ (k : ℕ) (A : Type uA) [Ring A] [Algebra F A] [FiniteDimensional F A]
      [IsSemisimpleRing ((A ⧸ Ring.jacobson A) ⊗[F] (A ⧸ Ring.jacobson A)ᵐᵒᵖ)],
      (Ring.jacobson A) ^ k = ⊥ →
      ∃ σ : (A ⧸ Ring.jacobson A) →ₐ[F] A,
        (Ideal.Quotient.mkₐ F (Ring.jacobson A)).comp σ = AlgHom.id F (A ⧸ Ring.jacobson A) := by
  intro k
  have of_rad_bot : ∀ (A : Type uA) [Ring A] [Algebra F A], Ring.jacobson A = ⊥ →
      ∃ σ : (A ⧸ Ring.jacobson A) →ₐ[F] A,
        (Ideal.Quotient.mkₐ F (Ring.jacobson A)).comp σ = AlgHom.id F (A ⧸ Ring.jacobson A) := by
    intro A _ _ hrad
    let e := (Ideal.quotientEquivAlgOfEq F hrad).trans (AlgEquiv.quotientBot F A)
    refine ⟨e.toAlgHom, AlgHom.ext fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ring.jacobson A)
      (AlgEquiv.quotientBot F A (Ideal.quotientEquivAlgOfEq F hrad
        (Ideal.Quotient.mk (Ring.jacobson A) a))) = Ideal.Quotient.mk (Ring.jacobson A) a
    rw [Ideal.quotientEquivAlgOfEq_mk]; rfl
  induction k with
  | zero =>
    intro A _ _ _ _ hk
    have htop : (⊤ : Ideal A) = ⊥ := by simpa only [Submodule.pow_zero, Ideal.one_eq_top] using hk
    exact of_rad_bot A (eq_bot_iff.mpr (le_top.trans htop.le))
  | succ k ih =>
    intro A _ _ _ _ hk
    rcases k with _ | k
    · exact of_rad_bot A (by simpa only [zero_add, Submodule.pow_one] using hk)
    · let m := k + 1
      let J : Ideal A := (Ring.jacobson A) ^ m
      have hJ_le : J ≤ Ring.jacobson A := Ideal.pow_le_self (by omega)
      have hJ2 : J * J = ⊥ := by
        have hmul : J * J = (Ring.jacobson A) ^ (m + m) :=
          (Ideal.IsTwoSided.pow_add (I := Ring.jacobson A) m m).symm
        rw [hmul]
        exact eq_bot_iff.mpr ((Ideal.pow_le_pow_right (I :=
          Ring.jacobson A) (by omega)).trans hk.le)
      let q : A →ₐ[F] A ⧸ J := Ideal.Quotient.mkₐ F J
      have hfin_quot : FiniteDimensional F (A ⧸ J) :=
        Module.Finite.of_surjective q.toLinearMap Ideal.Quotient.mk_surjective
      have hrad_quot_pow : (Ring.jacobson (A ⧸ J)) ^ m = ⊥ := by
        have hmap_rad :
            Ring.jacobson (A ⧸ J) =
              Submodule.map (Ideal.Quotient.mk J).toSemilinearMap (Ring.jacobson A) :=
          Ring.jacobson_quotient_of_le hJ_le
        have hpow_le : ∀ n : ℕ,
            (Ring.jacobson (A ⧸ J)) ^ n ≤
              Submodule.map (Ideal.Quotient.mk J).toSemilinearMap ((Ring.jacobson A) ^ n) := by
          intro n
          induction n with
          | zero =>
            rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
            intro y _
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨a, Submodule.mem_top, rfl⟩
          | succ n ihn =>
            rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ]
            refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
            rw [hmap_rad, Submodule.mem_map] at hx
            obtain ⟨a, ha, rfl⟩ := hx
            have hy' := ihn hy
            rw [Submodule.mem_map] at hy'
            obtain ⟨b, hb, rfl⟩ := hy'
            refine ⟨a * b, Ideal.mul_mem_mul ha hb, ?_⟩
            simp [map_mul]
        refine eq_bot_iff.mpr ((hpow_le m).trans ?_)
        intro y hy
        rw [Submodule.mem_map] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      let q₂ : (A ⧸ J) →ₐ[F] (A ⧸ J) ⧸ Ring.jacobson (A ⧸ J) :=
        Ideal.Quotient.mkₐ F (Ring.jacobson (A ⧸ J))
      let qcomp : A →ₐ[F] (A ⧸ J) ⧸ Ring.jacobson (A ⧸ J) := q₂.comp q
      have hker_qcomp : RingHom.ker qcomp = Ring.jacobson A := by
        ext a
        rw [RingHom.mem_ker]
        change Ideal.Quotient.mk (Ring.jacobson (A ⧸ J)) (Ideal.Quotient.mk J a) = 0 ↔
          a ∈ Ring.jacobson A
        rw [Ideal.Quotient.eq_zero_iff_mem, Ring.jacobson_quotient_of_le hJ_le, Submodule.mem_map]
        constructor
        · rintro ⟨r, hr, hr_eq⟩
          change Ideal.Quotient.mk J r = Ideal.Quotient.mk J a at hr_eq
          have har : a - r ∈ J := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hr_eq, sub_self]
          simpa using add_mem hr (hJ_le har)
        · intro ha
          exact ⟨a, ha, rfl⟩
      have hrange_qcomp : qcomp.range = ⊤ := by
        rw [eq_top_iff]
        intro z _
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨a, rfl⟩
      let eQ : (A ⧸ Ring.jacobson A) ≃ₐ[F] ((A ⧸ J) ⧸ Ring.jacobson (A ⧸ J)) :=
        ((Ideal.quotientEquivAlgOfEq F hker_qcomp.symm).trans
          (Ideal.quotientKerEquivRange qcomp)).trans
          ((Subalgebra.equivOfEq _ _ hrange_qcomp).trans Subalgebra.topEquiv)
      have heQ_symm_mk (a : A) :
          eQ.symm (q₂ (q a)) = Ideal.Quotient.mk (Ring.jacobson A) a := by
        apply eQ.injective
        rw [AlgEquiv.apply_symm_apply]
        change qcomp a = q₂ (q a)
        rfl
      have hsep_quot :
          IsSemisimpleRing (((A ⧸ J) ⧸ Ring.jacobson (A ⧸ J)) ⊗[F]
            ((A ⧸ J) ⧸ Ring.jacobson (A ⧸ J))ᵐᵒᵖ) :=
        isSemisimpleRing_enveloping_of_algEquiv eQ
      obtain ⟨σbar, hσbar⟩ := ih (A ⧸ J) hrad_quot_pow
      let Sbar : Subalgebra F (A ⧸ J) := σbar.range
      let B : Subalgebra F A := Sbar.comap q
      let JB : Ideal B := J.comap B.val
      have hJB_twoSided : JB.IsTwoSided := ⟨fun {x} b hx ↦ by
        change ((x * b : B) : A) ∈ J
        rw [Subalgebra.coe_mul]
        exact J.mul_mem_right (b : A) hx⟩
      have hJB2 : ∀ x ∈ JB, ∀ y ∈ JB, x * y = 0 := by
        intro x hx y hy
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Subalgebra.coe_zero]
        have hxy : (x : A) * (y : A) ∈ J * J := Ideal.mul_mem_mul hx hy
        rw [hJ2] at hxy
        exact Ideal.mem_bot.mp hxy
      let πB : B →ₐ[F] A ⧸ J := q.comp B.val
      have hker_πB : RingHom.ker πB = JB := by
        ext b
        rw [RingHom.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem
      have hrange_πB : πB.range = Sbar := by
        ext y
        simp only [AlgHom.mem_range]
        constructor
        · rintro ⟨b, rfl⟩
          exact b.2
        · intro hy
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact ⟨⟨a, hy⟩, rfl⟩
      have hσbar_inj : Function.Injective σbar := by
        intro u v huv
        have hu : q₂ (σbar u) = u := DFunLike.congr_fun hσbar u
        have hv : q₂ (σbar v) = v := DFunLike.congr_fun hσbar v
        exact hu.symm.trans ((congrArg q₂ huv).trans hv)
      let eSbar : ((A ⧸ J) ⧸ Ring.jacobson (A ⧸ J)) ≃ₐ[F] Sbar :=
        AlgEquiv.ofBijective (σbar.codRestrict Sbar σbar.mem_range_self)
          ⟨fun u v h ↦ hσbar_inj (congrArg Subtype.val h),
           fun ⟨y, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
      let ψ : (B ⧸ JB) ≃ₐ[F] (A ⧸ Ring.jacobson A) :=
        ((Ideal.quotientEquivAlgOfEq F hker_πB.symm).trans
          (Ideal.quotientKerEquivRange πB)).trans
          ((Subalgebra.equivOfEq _ _ hrange_πB).trans (eSbar.symm.trans eQ.symm))
      have hsep_B : IsSemisimpleRing ((B ⧸ JB) ⊗[F] (B ⧸ JB)ᵐᵒᵖ) :=
        isSemisimpleRing_enveloping_of_algEquiv ψ.symm
      obtain ⟨τ, hτ⟩ := squareZero_algSection_of_envelopingSemisimple (F := F) JB hJB2
      let σ : (A ⧸ Ring.jacobson A) →ₐ[F] A := B.val.comp (τ.comp ψ.symm.toAlgHom)
      refine ⟨σ, AlgHom.ext fun x ↦ ?_⟩
      let b : B := τ (ψ.symm x)
      have hmk_b : Ideal.Quotient.mk JB b = ψ.symm x := by
        simpa [b] using DFunLike.congr_fun hτ (ψ.symm x)
      have hψ_mk_b : ψ (Ideal.Quotient.mk JB b) = x := by
        rw [hmk_b, AlgEquiv.apply_symm_apply]
      have hψ_eval : ψ (Ideal.Quotient.mk JB b) = Ideal.Quotient.mk (Ring.jacobson A) (b : A) := by
        have hSbar_symm :
            eSbar.symm ⟨πB b, (hrange_πB ▸ (⟨b, rfl⟩ : πB b ∈ πB.range))⟩ = q₂ (q (b : A)) := by
          apply eSbar.injective
          rw [AlgEquiv.apply_symm_apply]
          obtain ⟨z, hz⟩ : ∃ z, σbar z = πB b := b.2
          apply Subtype.ext
          change (πB b : A ⧸ J) = σbar (q₂ (q (b : A)))
          have hqz : q₂ (σbar z) = z := DFunLike.congr_fun hσbar z
          change πB b = σbar (q₂ (πB b))
          rw [← hz, hqz]
        change eQ.symm (eSbar.symm ⟨πB b, _⟩) = Ideal.Quotient.mk (Ring.jacobson A) (b : A)
        rw [hSbar_symm, heQ_symm_mk]
      change Ideal.Quotient.mk (Ring.jacobson A) (b : A) = x
      rw [← hψ_eval, hψ_mk_b]

private lemma exists_algSection_jacobson_of_envelopingSemisimple
    {F : Type uF} {A : Type uA} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing ((A ⧸ Ring.jacobson A) ⊗[F] (A ⧸ Ring.jacobson A)ᵐᵒᵖ)] :
    ∃ σ : (A ⧸ Ring.jacobson A) →ₐ[F] A,
      (Ideal.Quotient.mkₐ F (Ring.jacobson A)).comp σ = AlgHom.id F (A ⧸ Ring.jacobson A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson A
  rw [Ideal.zero_eq_bot] at hk
  exact exists_algSection_jacobson_aux k A hk

/-- If `A` is a finite-dimensional `F`-algebra whose semisimple quotient `A ⧸ Ring.jacobson A`
is separable over `F` (equivalently, `(A ⧸ Ring.jacobson A) ⊗[F] (A ⧸ Ring.jacobson A)ᵐᵒᵖ` is
semisimple) and `I` is a left ideal of `A`, then `A` admits a semisimple Levi subalgebra `S`
complementing `Ring.jacobson A` such that `I = (I ∩ S) ⊕ (I ∩ Ring.jacobson A)`. -/
theorem exists_subalgebra_isCompl_jacobson_of_leftIdeal
    {F : Type uF} {A : Type uA} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing ((A ⧸ Ring.jacobson A) ⊗[F] (A ⧸ Ring.jacobson A)ᵐᵒᵖ)]
    (I : Ideal A) :
    ∃ S : Subalgebra F A,
      IsSemisimpleRing S ∧
      IsCompl (Subalgebra.toSubmodule S) ((Ring.jacobson A).restrictScalars F) ∧
      (I.restrictScalars F : Submodule F A) =
        (I.restrictScalars F ⊓ Subalgebra.toSubmodule S) ⊔
          (I.restrictScalars F ⊓ (Ring.jacobson A).restrictScalars F) ∧
      Disjoint (I.restrictScalars F ⊓ Subalgebra.toSubmodule S)
        (I.restrictScalars F ⊓ (Ring.jacobson A).restrictScalars F) := by
  obtain ⟨σ, hσ⟩ := exists_algSection_jacobson_of_envelopingSemisimple (F := F) (A := A)
  let S₀ : Subalgebra F A := σ.range
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  have hσ_inj : Function.Injective σ := by
    intro u v huv
    have hu := DFunLike.congr_fun hσ u
    have hv := DFunLike.congr_fun hσ v
    exact (by simpa using hu.symm : u = Ideal.Quotient.mkₐ F (Ring.jacobson A) (σ u)).trans
      ((congrArg (Ideal.Quotient.mkₐ F (Ring.jacobson A)) huv).trans (by simpa using hv))
  let eS₀ : (A ⧸ Ring.jacobson A) ≃ₐ[F] S₀ :=
    AlgEquiv.ofBijective (σ.codRestrict S₀ σ.mem_range_self)
      ⟨fun u v h ↦ hσ_inj (congrArg Subtype.val h),
       fun ⟨y, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
  have hss_S₀ : IsSemisimpleRing S₀ := eS₀.toRingEquiv.isSemisimpleRing
  let L₀ : Ideal S₀ :=
    { carrier := {s : S₀ | ∃ r ∈ Ring.jacobson A, (s : A) + r ∈ I}
      zero_mem' := ⟨0, Ideal.zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
        refine ⟨r₁ + r₂, Ideal.add_mem _ hr₁ hr₂, ?_⟩
        rw [Subalgebra.coe_add]
        have := I.add_mem h₁ h₂
        rwa [add_add_add_comm] at this
      smul_mem' := by
        rintro c s ⟨r, hr, hs⟩
        refine ⟨(c : A) * r, (Ring.jacobson A).mul_mem_left (c : A) hr, ?_⟩
        change ((c * s : S₀) : A) + (c : A) * r ∈ I
        rw [Subalgebra.coe_mul, ← mul_add]
        exact I.mul_mem_left (c : A) hs }
  obtain ⟨K₀, hK₀⟩ := exists_isCompl L₀
  have h1_sup : (1 : S₀) ∈ L₀ ⊔ K₀ := hK₀.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e₀, he₀, f₀, hf₀, he₀f₀⟩ := Submodule.mem_sup.mp h1_sup
  have hmul_e₀ : ∀ s ∈ L₀, s = s * e₀ := by
    intro s hs
    have hse₀ : s * e₀ ∈ L₀ := L₀.mul_mem_left s he₀
    have hsf₀ : s * f₀ ∈ K₀ := K₀.mul_mem_left s hf₀
    have hdiff : s - s * e₀ = s * f₀ := by
      calc s - s * e₀ = s * (e₀ + f₀) - s * e₀ := by rw [he₀f₀, mul_one]
        _ = s * f₀ := by noncomm_ring
    have hmem_inf : s - s * e₀ ∈ L₀ ⊓ K₀ :=
      ⟨L₀.sub_mem hs hse₀, hdiff ▸ hsf₀⟩
    rw [hK₀.inf_eq_bot, Ideal.mem_bot, sub_eq_zero] at hmem_inf
    exact hmem_inf
  have he₀_idem : e₀ * e₀ = e₀ := (hmul_e₀ e₀ he₀).symm
  have he₀_coe_idem : (e₀ : A) * (e₀ : A) = (e₀ : A) := by
    rw [← Subalgebra.coe_mul, he₀_idem]
  obtain ⟨r₀, hr₀, ha₀⟩ := he₀
  let a₀ : A := (e₀ : A) + r₀
  let step (x : A) : A := 3 • (x * x) - 2 • (x * x * x)
  have hstep_I : ∀ {x : A}, x ∈ I → step x ∈ I := by
    intro x hx
    exact I.sub_mem (I.nsmul_mem (I.mul_mem_left x hx) 3)
      (I.nsmul_mem (I.mul_mem_left (x * x) hx) 2)
  have hstep_sub : ∀ x : A, step x - x = (x * x - x) * (1 - 2 • x) := by
    intro x
    simp only [step, nsmul_eq_mul, Nat.cast_ofNat]
    noncomm_ring
  have hstep_idem : ∀ x : A,
      step x * step x - step x = (x * x - x) * (x * x - x) * (4 • (x * x) - 4 • x - 3) := by
    intro x
    simp only [step, nsmul_eq_mul, Nat.cast_ofNat]
    noncomm_ring
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson A
  rw [Ideal.zero_eq_bot] at hN
  have hiter : ∀ n : ℕ,
      step^[n] a₀ ∈ I ∧
      step^[n] a₀ - (e₀ : A) ∈ Ring.jacobson A ∧
      step^[n] a₀ * step^[n] a₀ - step^[n] a₀ ∈ (Ring.jacobson A) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨ha₀, by simpa [a₀] using hr₀, ?_⟩
      rw [Function.iterate_zero_apply, Submodule.pow_one]
      have ha₀_sq : a₀ * a₀ - a₀ =
          (e₀ : A) * r₀ + r₀ * (e₀ : A) + r₀ * r₀ - r₀ := by
        calc a₀ * a₀ - a₀ = ((e₀ : A) + r₀) * ((e₀ : A) + r₀) - ((e₀ : A) + r₀) := rfl
          _ = (e₀ : A) * (e₀ : A) + (e₀ : A) * r₀ + r₀ * (e₀ : A) + r₀ * r₀ - (e₀ : A) - r₀ := by
                noncomm_ring
          _ = (e₀ : A) * r₀ + r₀ * (e₀ : A) + r₀ * r₀ - r₀ := by
                rw [he₀_coe_idem]; noncomm_ring
      rw [ha₀_sq]
      exact (Ring.jacobson A).sub_mem
        ((Ring.jacobson A).add_mem
          ((Ring.jacobson A).add_mem ((Ring.jacobson A).mul_mem_left _ hr₀)
            ((Ring.jacobson A).mul_mem_right _ hr₀))
          ((Ring.jacobson A).mul_mem_left _ hr₀))
        hr₀
    | succ n ihn =>
      rcases ihn with ⟨hxI, hx_rad, hx_sq⟩
      rw [Function.iterate_succ_apply']
      refine ⟨hstep_I hxI, ?_, ?_⟩
      · have hdiff_pow : step (step^[n] a₀) - step^[n] a₀ ∈ (Ring.jacobson A) ^ (n + 1) := by
          rw [hstep_sub]
          exact ((Ring.jacobson A) ^ (n + 1)).mul_mem_right _ hx_sq
        have hdiff_rad : step (step^[n] a₀) - step^[n] a₀ ∈ Ring.jacobson A :=
          Ideal.pow_le_self (by omega) hdiff_pow
        simpa only [sub_add_sub_cancel] using (Ring.jacobson A).add_mem hdiff_rad hx_rad
      · rw [hstep_idem]
        have hmul_pow : (step^[n] a₀ * step^[n] a₀ - step^[n] a₀) *
            (step^[n] a₀ * step^[n] a₀ - step^[n] a₀) ∈
              (Ring.jacobson A) ^ ((n + 1) + (n + 1)) := by
          rw [Ideal.IsTwoSided.pow_add]
          exact Ideal.mul_mem_mul hx_sq hx_sq
        have hmul_next : (step^[n] a₀ * step^[n] a₀ - step^[n] a₀) *
            (step^[n] a₀ * step^[n] a₀ - step^[n] a₀) ∈ (Ring.jacobson A) ^ (n + 2) :=
          Ideal.pow_le_pow_right (by omega) hmul_pow
        exact ((Ring.jacobson A) ^ (n + 2)).mul_mem_right _ hmul_next
  obtain ⟨he_I, he_rad, he_sq⟩ := hiter N
  let e : A := step^[N] a₀
  have he_idem : e * e = e := by
    have hpow_bot : (Ring.jacobson A) ^ (N + 1) ≤ ⊥ :=
      (Ideal.pow_le_pow_right (Nat.le_succ N)).trans hN.le
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (hpow_bot he_sq))
  let w : A := e * (e₀ : A) + (1 - e) * (1 - (e₀ : A))
  have hw_sub : w - 1 = (e - (e₀ : A)) * (2 • (e₀ : A) - 1) := by
    calc w - 1 = e * (e₀ : A) + (1 - e) * (1 - (e₀ : A)) - 1 := rfl
      _ = 2 • (e * (e₀ : A)) - e - (e₀ : A) := by
            simp only [nsmul_eq_mul, Nat.cast_ofNat]
            noncomm_ring
      _ = (e - (e₀ : A)) * (2 • (e₀ : A) - 1) := by
            simp only [nsmul_eq_mul, Nat.cast_ofNat]
            calc 2 * (e * (e₀ : A)) - e - (e₀ : A)
                = 2 * (e * (e₀ : A)) - e - 2 * ((e₀ : A) * (e₀ : A)) + (e₀ : A) := by
                    rw [he₀_coe_idem]; noncomm_ring
              _ = (e - (e₀ : A)) * (2 * (e₀ : A) - 1) := by noncomm_ring
  have hw_mem : w - 1 ∈ Ring.jacobson A :=
    hw_sub ▸ (Ring.jacobson A).mul_mem_right _ he_rad
  have hw_unit : IsUnit w := by
    simpa only [one_mul, add_sub_cancel] using
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hw_mem) 1
  let u : Aˣ := hw_unit.unit
  have hu_eq : (u : A) = w := hw_unit.unit_spec
  have hw_intertwine : w * (e₀ : A) = e * w := by
    have hlhs : w * (e₀ : A) = e * (e₀ : A) := by
      have h1 : (1 - (e₀ : A)) * (e₀ : A) = 0 := by
        rw [sub_mul, one_mul, he₀_coe_idem, sub_self]
      dsimp only [w]
      rw [add_mul, mul_assoc, he₀_coe_idem, mul_assoc, h1, mul_zero, add_zero]
    have hrhs : e * w = e * (e₀ : A) := by
      have h1 : e * (1 - e) = 0 := by
        rw [mul_sub, mul_one, he_idem, sub_self]
      dsimp only [w]
      rw [mul_add, ← mul_assoc, he_idem, ← mul_assoc, h1, zero_mul, add_zero]
    exact hlhs.trans hrhs.symm
  let c : A ≃ₐ[F] A :=
    { toFun := fun a ↦ (u : A) * a * (↑u⁻¹ : A)
      invFun := fun a ↦ (↑u⁻¹ : A) * a * (u : A)
      left_inv := fun a ↦ by
        calc (↑u⁻¹ : A) * ((u : A) * a * (↑u⁻¹ : A)) * (u : A)
            = ((↑u⁻¹ : A) * (u : A)) * a * ((↑u⁻¹ : A) * (u : A)) := by simp only [mul_assoc]
          _ = a := by rw [Units.inv_mul, one_mul, mul_one]
      right_inv := fun a ↦ by
        calc (u : A) * ((↑u⁻¹ : A) * a * (u : A)) * (↑u⁻¹ : A)
            = ((u : A) * (↑u⁻¹ : A)) * a * ((u : A) * (↑u⁻¹ : A)) := by simp only [mul_assoc]
          _ = a := by rw [Units.mul_inv, one_mul, mul_one]
      map_mul' := fun a b ↦ by
        calc (u : A) * (a * b) * (↑u⁻¹ : A)
            = (u : A) * a * 1 * b * (↑u⁻¹ : A) := by simp only [mul_one, mul_assoc]
          _ = (u : A) * a * ((↑u⁻¹ : A) * (u : A)) * b * (↑u⁻¹ : A) := by rw [Units.inv_mul]
          _ = ((u : A) * a * (↑u⁻¹ : A)) * ((u : A) * b * (↑u⁻¹ : A)) := by
                simp only [mul_assoc]
      map_add' := fun a b ↦ by noncomm_ring
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
          Units.mul_inv] }
  have hu_inv_mem : (↑u⁻¹ : A) - 1 ∈ Ring.jacobson A := by
    have hdiff : (↑u⁻¹ : A) - 1 = -((↑u⁻¹ : A) * ((u : A) - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul]; noncomm_ring
    rw [hdiff]
    exact (Ring.jacobson A).neg_mem
      ((Ring.jacobson A).mul_mem_left (↑u⁻¹ : A) (hu_eq ▸ hw_mem))
  have hc_sub_mem (a : A) : c a - a ∈ Ring.jacobson A := by
    have hdiff : c a - a = ((u : A) - 1) * a * (↑u⁻¹ : A) + a * ((↑u⁻¹ : A) - 1) := by
      change (u : A) * a * (↑u⁻¹ : A) - a =
        ((u : A) - 1) * a * (↑u⁻¹ : A) + a * ((↑u⁻¹ : A) - 1)
      noncomm_ring
    rw [hdiff]
    exact (Ring.jacobson A).add_mem
      ((Ring.jacobson A).mul_mem_right _
        ((Ring.jacobson A).mul_mem_right a (hu_eq ▸ hw_mem)))
      ((Ring.jacobson A).mul_mem_left a hu_inv_mem)
  let S : Subalgebra F A := S₀.map c.toAlgHom
  let eS : S₀ ≃ₐ[F] S :=
    AlgEquiv.ofBijective ((c.toAlgHom.comp S₀.val).codRestrict S fun s ↦ ⟨s, s.2, rfl⟩)
      ⟨fun s₁ s₂ h ↦ Subtype.ext (c.injective (congrArg Subtype.val h)),
       fun ⟨y, s, hs, hy⟩ ↦ ⟨⟨s, hs⟩, Subtype.ext hy⟩⟩
  have hss_S : IsSemisimpleRing S := eS.toRingEquiv.isSemisimpleRing
  have hdisj_S₀ : Disjoint (Subalgebra.toSubmodule S₀) ((Ring.jacobson A).restrictScalars F) := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Subalgebra.mem_toSubmodule, Submodule.restrictScalars_mem,
      Submodule.mem_bot]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, rfl⟩, hx_rad⟩
      have hq0 : q = 0 := by
        have := DFunLike.congr_fun hσ q
        rw [AlgHom.comp_apply, AlgHom.id_apply] at this
        rw [← this]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_rad
      simp [hq0]
    · rintro rfl
      exact ⟨S₀.zero_mem, (Ring.jacobson A).zero_mem⟩
  have hcompl_S : IsCompl (Subalgebra.toSubmodule S) ((Ring.jacobson A).restrictScalars F) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Subalgebra.mem_toSubmodule, Submodule.restrictScalars_mem,
        Submodule.mem_bot]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨s, hs, rfl⟩, hx_rad⟩
        have hs_rad : s ∈ Ring.jacobson A := by
          have := (Ring.jacobson A).sub_mem hx_rad (hc_sub_mem s)
          simpa using this
        have hs0 : s = 0 := by
          have hmem : s ∈ Subalgebra.toSubmodule S₀ ⊓ (Ring.jacobson A).restrictScalars F :=
            ⟨hs, hs_rad⟩
          rwa [hdisj_S₀.eq_bot, Submodule.mem_bot] at hmem
        simp [hs0]
      · rintro rfl
        exact ⟨S.zero_mem, (Ring.jacobson A).zero_mem⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro a _
      let s : A := σ (Ideal.Quotient.mk (Ring.jacobson A) a)
      have hs_S₀ : s ∈ S₀ := σ.mem_range_self _
      have ha_sub_s : a - s ∈ Ring.jacobson A := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have := DFunLike.congr_fun hσ (Ideal.Quotient.mk (Ring.jacobson A) a)
        change Ideal.Quotient.mk (Ring.jacobson A) s = Ideal.Quotient.mk (Ring.jacobson A) a at this
        rw [this, sub_self]
      have hcs_S : c s ∈ S := ⟨s, hs_S₀, rfl⟩
      have ha_sub_cs : a - c s ∈ Ring.jacobson A := by
        have := (Ring.jacobson A).sub_mem ha_sub_s (hc_sub_mem s)
        simpa [sub_sub_sub_cancel_right] using this
      rw [Submodule.mem_sup]
      refine ⟨c s, hcs_S, a - c s, ha_sub_cs, add_sub_cancel (c s) a⟩
  have hI_split :
      (I.restrictScalars F : Submodule F A) =
        (I.restrictScalars F ⊓ Subalgebra.toSubmodule S) ⊔
          (I.restrictScalars F ⊓ (Ring.jacobson A).restrictScalars F) := by
    apply le_antisymm
    · intro a ha
      have ha_sup : a ∈ Subalgebra.toSubmodule S ⊔ (Ring.jacobson A).restrictScalars F :=
        hcompl_S.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨y, hyS, r, hr_rad, rfl⟩ := Submodule.mem_sup.mp ha_sup
      obtain ⟨s, hs_S₀, rfl⟩ := hyS
      let s₀ : S₀ := ⟨s, hs_S₀⟩
      have hs₀_mem_L₀ : s₀ ∈ L₀ := by
        refine ⟨(c s - s) + r, (Ring.jacobson A).add_mem (hc_sub_mem s) hr_rad, ?_⟩
        simpa [s₀, ← add_assoc, add_sub_cancel] using ha
      have hs₀_mul : s₀ = s₀ * e₀ := hmul_e₀ s₀ hs₀_mem_L₀
      have hs_mul : s = s * (e₀ : A) := by
        have := congrArg Subtype.val hs₀_mul
        simpa [s₀, Subalgebra.coe_mul] using this
      have hce₀ : c (e₀ : A) = e := by
        change (u : A) * (e₀ : A) * (↑u⁻¹ : A) = e
        rw [hu_eq, hw_intertwine, ← hu_eq, mul_assoc, Units.mul_inv, mul_one]
      have hcs_eq : c s = c s * e := by
        calc c s = c (s * (e₀ : A)) := by rw [← hs_mul]
          _ = c s * c (e₀ : A) := map_mul c s (e₀ : A)
          _ = c s * e := by rw [hce₀]
      have hcs_I : c s ∈ I := by
        rw [hcs_eq]
        exact I.mul_mem_left (c s) he_I
      have hr_I : r ∈ I := by
        have := I.sub_mem ha hcs_I
        simpa using this
      exact Submodule.mem_sup.mpr ⟨c s, ⟨hcs_I, ⟨s, hs_S₀, rfl⟩⟩, r, ⟨hr_I, hr_rad⟩, rfl⟩
    · exact sup_le inf_le_left inf_le_left
  refine ⟨S, hss_S, hcompl_S, hI_split,
    Disjoint.mono inf_le_right inf_le_right hcompl_S.disjoint⟩

/-- Non-unital **Theorem 4.4** (`arXiv:2101.02276`, `main.tex:560-566`, citing Theorem 6 of
Baranov–Mudrov–Shlaka): if `B` is a finite-dimensional (not necessarily unital) associative
`F`-algebra whose semisimple quotient `B ⧸ rad B` is separable over `F` (equivalently, the
enveloping algebra of `Unitization F B ⧸ Ring.jacobson (Unitization F B)` is semisimple) and `I`
is a left ideal of `B`, then there exists a semisimple non-unital subalgebra `S ≤ B` (with
`TauCeti.nonUnitalJacobson F S = ⊥` and a two-sided multiplicative identity) complementing
`TauCeti.nonUnitalJacobsonSubmodule F B` such that
`I = (I ∩ S) ⊕ (I ∩ TauCeti.nonUnitalJacobsonSubmodule F B)`. -/
theorem exists_nonUnitalSubalgebra_isCompl_jacobson_of_leftIdeal
    {F : Type uF} {B : Type uB} [Field F] [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] [FiniteDimensional F B]
    [IsSemisimpleRing ((Unitization F B ⧸ Ring.jacobson (Unitization F B)) ⊗[F]
      (Unitization F B ⧸ Ring.jacobson (Unitization F B))ᵐᵒᵖ)]
    (I : Submodule F B) (hI : ∀ b : B, ∀ x ∈ I, b * x ∈ I) :
    ∃ S : NonUnitalSubalgebra F B,
      TauCeti.nonUnitalJacobson F S = ⊥ ∧
      (∃ e : S, ∀ s : S, e * s = s ∧ s * e = s) ∧
      IsCompl S.toSubmodule (TauCeti.nonUnitalJacobsonSubmodule F B) ∧
      I = (I ⊓ S.toSubmodule) ⊔ (I ⊓ TauCeti.nonUnitalJacobsonSubmodule F B) ∧
      Disjoint (I ⊓ S.toSubmodule) (I ⊓ TauCeti.nonUnitalJacobsonSubmodule F B) := by
  have : FiniteDimensional F (Unitization F B) :=
    Module.Finite.equiv (Unitization.linearEquiv F F B).symm
  have hjac_fst : ∀ r ∈ Ring.jacobson (Unitization F B), r.fst = 0 := by
    intro r hr
    by_contra hr0
    have hu : IsUnit (1 + Unitization.inl (-r.fst⁻¹) * r) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hr (Unitization.inl (-r.fst⁻¹))
    have h0 : IsUnit ((Unitization.fstHom F B) (1 + Unitization.inl (-r.fst⁻¹) * r)) :=
      hu.map (Unitization.fstHom F B)
    have hval : (Unitization.fstHom F B) (1 + Unitization.inl (-r.fst⁻¹) * r) = 0 := by
      change (1 + Unitization.inl (-r.fst⁻¹) * r).fst = 0
      simp [Unitization.fst_mul, hr0]
    rw [hval] at h0
    exact not_isUnit_zero h0
  have hjac_eq_inr : ∀ r ∈ Ring.jacobson (Unitization F B),
      (r.snd : Unitization F B) = r := by
    intro r hr
    have h := Unitization.inl_fst_add_inr_snd_eq r
    simpa [hjac_fst r hr, Unitization.inl_zero] using h
  have hjac_mem_snd : ∀ r ∈ Ring.jacobson (Unitization F B),
      r.snd ∈ TauCeti.nonUnitalJacobson F B := by
    intro r hr
    rw [TauCeti.mem_nonUnitalJacobson, hjac_eq_inr r hr]
    exact hr
  let I_u : Ideal (Unitization F B) :=
    { carrier := {x : Unitization F B | x.fst = 0 ∧ x.snd ∈ I}
      zero_mem' := ⟨Unitization.fst_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        exact ⟨by simp [hx1, hy1],
          by simpa [Unitization.snd_add] using I.add_mem hx2 hy2⟩
      smul_mem' := by
        rintro a x ⟨hx1, hx2⟩
        refine ⟨by simp [Unitization.fst_mul, hx1], ?_⟩
        change (a * x).snd ∈ I
        rw [Unitization.snd_mul, hx1, zero_smul, add_zero]
        exact I.add_mem (I.smul_mem a.fst hx2) (hI a.snd _ hx2) }
  obtain ⟨S_u, hss_Su, hcompl_Su, hIu_split, _⟩ :=
    exists_subalgebra_isCompl_jacobson_of_leftIdeal (F := F) (A := Unitization F B) I_u
  let S : NonUnitalSubalgebra F B :=
    S_u.toNonUnitalSubalgebra.comap (Unitization.inrNonUnitalAlgHom F B)
  have hmem_S : ∀ b : B, b ∈ S ↔ (b : Unitization F B) ∈ S_u := fun _ ↦ Iff.rfl
  have hjac_Su_bot : Ring.jacobson S_u = ⊥ :=
    IsSemisimpleRing.jacobson_eq_bot (R := S_u)
  have hS_snd : ∀ a : S_u, a.1.snd ∈ S := by
    intro a
    rw [hmem_S]
    have hsub : a.1 - algebraMap F (Unitization F B) a.1.fst ∈ S_u :=
      S_u.sub_mem a.2 (S_u.algebraMap_mem a.1.fst)
    have heq : a.1 - algebraMap F (Unitization F B) a.1.fst = (a.1.snd : Unitization F B) := by
      rw [Unitization.algebraMap_eq_inl, sub_eq_iff_eq_add', Unitization.inl_fst_add_inr_snd_eq]
    rwa [heq] at hsub
  have hS_rad : TauCeti.nonUnitalJacobson F S = ⊥ := by
    let φ : S →ₙₐ[F] S_u :=
      { toFun := fun s ↦ ⟨(s : Unitization F B), s.2⟩
        map_zero' := Subtype.ext (Unitization.inr_zero F)
        map_add' := fun x y ↦ Subtype.ext (Unitization.inr_add F (x : B) (y : B))
        map_mul' := fun x y ↦ Subtype.ext (Unitization.inr_mul F (x : B) (y : B))
        map_smul' := fun r x ↦ Subtype.ext (Unitization.inr_smul F r (x : B)) }
    let ψ : Unitization F S →ₐ[F] S_u := φ.toAlgHom
    have hψ_apply : ∀ x : Unitization F S,
        (ψ x : Unitization F B) = Unitization.inl x.fst + ((x.snd : B) : Unitization F B) := by
      intro x
      have hx := Unitization.inl_fst_add_inr_snd_eq x
      conv_lhs => rw [← hx]
      rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHom.commutes, Subalgebra.coe_add,
        Subalgebra.coe_algebraMap, Unitization.algebraMap_eq_inl]
      simp [ψ, φ]
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨fun x y hxy ↦ ?_, fun a ↦ ?_⟩
      · have hval : (ψ x : Unitization F B) = (ψ y : Unitization F B) := congrArg Subtype.val hxy
        rw [hψ_apply, hψ_apply] at hval
        have hfst : x.fst = y.fst := by
          have h := congrArg (fun z : Unitization F B ↦ z.fst) hval
          simpa [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr] using h
        have hsnd : (x.snd : B) = (y.snd : B) := by
          have h := congrArg (fun z : Unitization F B ↦ z.snd) hval
          simpa [Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr] using h
        have hprod : x.toProd = y.toProd := Prod.ext hfst (Subtype.ext hsnd)
        exact Unitization.toProd_injective hprod
      · refine ⟨Unitization.inl a.1.fst + ((⟨a.1.snd, hS_snd a⟩ : S) : Unitization F S), ?_⟩
        apply Subtype.ext
        rw [hψ_apply]
        simp [Unitization.fst_inl, Unitization.fst_inr,
          Unitization.snd_inl, Unitization.snd_inr,
          Unitization.inl_fst_add_inr_snd_eq]
    let eSu : Unitization F S ≃ₐ[F] S_u := AlgEquiv.ofBijective ψ hψ_bij
    have : IsSemisimpleRing (Unitization F S) := eSu.symm.toRingEquiv.isSemisimpleRing
    have hjac_uS : Ring.jacobson (Unitization F S) = ⊥ :=
      IsSemisimpleRing.jacobson_eq_bot (R := Unitization F S)
    have hjac_F : Ring.jacobson F = ⊥ := IsSemisimpleRing.jacobson_eq_bot (R := F)
    exact (TauCeti.jacobson_unitization_eq_bot_iff hjac_F).mp hjac_uS
  have hS_one : ∃ e : S, ∀ s : S, e * s = s ∧ s * e = s := by
    let K_ideal : Ideal S_u :=
      RingHom.ker ((Unitization.fstHom F B).toRingHom.comp S_u.val.toRingHom)
    have hK_iff : ∀ a : S_u, a ∈ K_ideal ↔ a.1.fst = 0 := fun _ ↦ Iff.rfl
    have hK_mul_right : ∀ k ∈ K_ideal, ∀ a : S_u, k * a ∈ K_ideal := by
      intro k hk a
      rw [hK_iff] at hk ⊢
      change (k.1 * a.1).fst = 0
      simp [Unitization.fst_mul, hk]
    obtain ⟨L, hL⟩ := exists_isCompl K_ideal
    have h1_sup : (1 : S_u) ∈ K_ideal ⊔ L := hL.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨e_u, he_u, f_u, hf_u, hef_u⟩ := Submodule.mem_sup.mp h1_sup
    have hmul_f_zero : ∀ k ∈ K_ideal, k * f_u = 0 := by
      intro k hk
      have hmem : k * f_u ∈ K_ideal ⊓ L := ⟨hK_mul_right k hk f_u, L.mul_mem_left k hf_u⟩
      rw [hL.disjoint.eq_bot] at hmem
      exact hmem
    have hmul_e_right : ∀ k ∈ K_ideal, k * e_u = k := by
      intro k hk
      calc k * e_u = k * e_u + k * f_u := by rw [hmul_f_zero k hk, add_zero]
        _ = k * (e_u + f_u) := (mul_add k e_u f_u).symm
        _ = k := by rw [hef_u, mul_one]
    have hmul_e_left : ∀ k ∈ K_ideal, e_u * k = k := by
      intro k hk
      let x : S_u := f_u * k
      have hx_jac : x ∈ Ring.jacobson S_u := by
        apply TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul
        intro a
        have hka_f : k * a * f_u = 0 := hmul_f_zero (k * a) (hK_mul_right k hk a)
        have hxax : x * a * x = 0 := by
          calc x * a * x = f_u * (k * a * f_u) * k := by simp [x, mul_assoc]
            _ = 0 := by rw [hka_f, mul_zero, zero_mul]
        refine ⟨2, ?_⟩
        calc (a * x) ^ 2 = (a * x) * (a * x) := sq (a * x)
          _ = a * (x * a * x) := by simp [mul_assoc]
          _ = 0 := by rw [hxax, mul_zero]
      rw [hjac_Su_bot] at hx_jac
      have hfk : f_u * k = 0 := hx_jac
      calc e_u * k = e_u * k + f_u * k := by rw [hfk, add_zero]
        _ = (e_u + f_u) * k := (add_mul e_u f_u k).symm
        _ = k := by rw [hef_u, one_mul]
    have he_u_eq : (e_u.1.snd : Unitization F B) = e_u.1 := by
      have h := Unitization.inl_fst_add_inr_snd_eq e_u.1
      simpa [(hK_iff e_u).mp he_u, Unitization.inl_zero] using h
    let e : S := ⟨e_u.1.snd, hS_snd e_u⟩
    refine ⟨e, fun s ↦ ?_⟩
    let s_u : S_u := ⟨(s : Unitization F B), s.2⟩
    have hs_K : s_u ∈ K_ideal := Unitization.fst_inr (R := F) (s : B)
    constructor
    · apply Subtype.ext
      apply Unitization.inr_injective (R := F)
      rw [NonUnitalSubalgebra.coe_mul, Unitization.inr_mul F]
      change (e_u.1.snd : Unitization F B) * s_u.1 = s_u.1
      rw [he_u_eq]
      exact congrArg Subtype.val (hmul_e_left s_u hs_K)
    · apply Subtype.ext
      apply Unitization.inr_injective (R := F)
      rw [NonUnitalSubalgebra.coe_mul, Unitization.inr_mul F]
      change s_u.1 * (e_u.1.snd : Unitization F B) = s_u.1
      rw [he_u_eq]
      exact congrArg Subtype.val (hmul_e_right s_u hs_K)
  have hcompl_S : IsCompl S.toSubmodule (TauCeti.nonUnitalJacobsonSubmodule F B) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro b ⟨hbS, hbR⟩
      have hbR' : (b : Unitization F B) ∈ Ring.jacobson (Unitization F B) := by
        rw [← TauCeti.mem_nonUnitalJacobson]
        exact (TauCeti.mem_nonUnitalJacobsonSubmodule F B).mp hbR
      have hb_zero : (b : Unitization F B) = 0 := by
        have hmem : (b : Unitization F B) ∈
            Subalgebra.toSubmodule S_u ⊓ (Ring.jacobson (Unitization F B)).restrictScalars F :=
          ⟨hbS, hbR'⟩
        rw [hcompl_Su.disjoint.eq_bot] at hmem
        exact hmem
      exact Unitization.inr_injective (R := F) (by simpa [Unitization.inr_zero] using hb_zero)
    · rw [codisjoint_iff, eq_top_iff]
      intro b _
      have hb_sup : (b : Unitization F B) ∈
          Subalgebra.toSubmodule S_u ⊔ (Ring.jacobson (Unitization F B)).restrictScalars F :=
        hcompl_Su.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨s_u, hs_u, r_u, hr_u, hsr⟩ := Submodule.mem_sup.mp hb_sup
      have hr_fst : r_u.fst = 0 := hjac_fst r_u hr_u
      have hs_fst : s_u.fst = 0 := by
        have hfst := congrArg (fun z : Unitization F B ↦ z.fst) hsr
        rw [Unitization.fst_add, Unitization.fst_inr, hr_fst, add_zero] at hfst
        exact hfst
      have hs_eq : (s_u.snd : Unitization F B) = s_u := by
        simpa [hs_fst, Unitization.inl_zero] using Unitization.inl_fst_add_inr_snd_eq s_u
      have hs_mem : s_u.snd ∈ S.toSubmodule := by
        change (s_u.snd : Unitization F B) ∈ S_u
        rwa [hs_eq]
      have hr_mem : r_u.snd ∈ TauCeti.nonUnitalJacobsonSubmodule F B := by
        rw [TauCeti.mem_nonUnitalJacobsonSubmodule]
        exact hjac_mem_snd r_u hr_u
      have hsum : s_u.snd + r_u.snd = b := by
        have hsnd := congrArg (fun z : Unitization F B ↦ z.snd) hsr
        simpa [Unitization.snd_add, Unitization.snd_inr] using hsnd
      exact Submodule.mem_sup.mpr ⟨s_u.snd, hs_mem, r_u.snd, hr_mem, hsum⟩
  have hI_split :
      I = (I ⊓ S.toSubmodule) ⊔ (I ⊓ TauCeti.nonUnitalJacobsonSubmodule F B) := by
    apply le_antisymm
    · intro x hx
      have hxu : (x : Unitization F B) ∈ (I_u.restrictScalars F : Submodule F (Unitization F B)) :=
        ⟨Unitization.fst_inr (R := F) x, by simpa [Unitization.snd_inr] using hx⟩
      rw [hIu_split] at hxu
      obtain ⟨u, ⟨huI, huS⟩, v, ⟨hvI, hvR⟩, huv⟩ := Submodule.mem_sup.mp hxu
      have hu_eq : (u.snd : Unitization F B) = u := by
        simpa [huI.1, Unitization.inl_zero] using Unitization.inl_fst_add_inr_snd_eq u
      have hu_S : u.snd ∈ S.toSubmodule := by
        change (u.snd : Unitization F B) ∈ S_u
        rwa [hu_eq]
      have hv_R : v.snd ∈ TauCeti.nonUnitalJacobsonSubmodule F B := by
        rw [TauCeti.mem_nonUnitalJacobsonSubmodule]
        exact hjac_mem_snd v hvR
      have hsum : u.snd + v.snd = x := by
        have hsnd := congrArg (fun z : Unitization F B ↦ z.snd) huv
        simpa [Unitization.snd_add, Unitization.snd_inr] using hsnd
      exact Submodule.mem_sup.mpr ⟨u.snd, ⟨huI.2, hu_S⟩, v.snd, ⟨hvI.2, hv_R⟩, hsum⟩
    · exact sup_le inf_le_left inf_le_left
  refine ⟨S, hS_rad, hS_one, hcompl_S, hI_split,
    Disjoint.mono inf_le_right inf_le_right hcompl_S.disjoint⟩

end LeftIdealLevi

end Papers.arxiv_2101_02276

end
