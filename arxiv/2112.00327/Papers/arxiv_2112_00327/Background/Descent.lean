module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Papers.arxiv_2112_00327.Background.Algebra

import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Faithfully Flat Descent and the Grothendieck Amitsur Complex

This module formalizes Sections 2.19–2.20 (`AG_Paper.tex`, lines 736–772) of Nathaniel Gallup,
*Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`): Demazure–Gabriel Lemma
3.14 and the exactness of the Grothendieck Amitsur complex for faithfully flat ring homomorphisms.

## Main declarations

* Coface maps for `S ⊗[R] S` and `S ⊗[R] S ⊗[R] S`:
  `Algebra.TensorProduct.cofaceLeft`, `Algebra.TensorProduct.cofaceRight`,
  `Algebra.TensorProduct.cofaceThree₁`, `Algebra.TensorProduct.cofaceThree₂`,
  `Algebra.TensorProduct.cofaceThree₃`.
* Demazure–Gabriel Lemma 3.14 (`\label{lem: DG Lemma 3.14}`, line 742):
  `Module.FaithfullyFlat.isBaseChange_ker_sub_of_isAdapted`,
  `Module.FaithfullyFlat.kerSubBaseChangeEquiv`,
  `Module.FaithfullyFlat.kerSubBaseChangeEquiv_tmul`.
* Grothendieck Amitsur complex (`\label{thm: amitsur complex is exact for faithfully flat`
  `homomorphisms}`, line 761): `Module.amitsurBundle`, `Module.amitsurTerm`,
  `Module.amitsurZeroEquiv`, `Module.amitsurSuccEquiv`, `Module.amitsurDiff`,
  `Module.amitsurDiff_comp_zero`, `Module.FaithfullyFlat.amitsurDiff_zero_injective`,
  `Module.FaithfullyFlat.amitsurComplex_exact`, `Module.FaithfullyFlat.tmul_one_injective`,
  `Module.FaithfullyFlat.exact_tmul_one_rTensor`,
  `Module.FaithfullyFlat.exact_algebraMap_cofaceLeft_sub_cofaceRight`,
  `Module.FaithfullyFlat.mem_range_algebraMap_iff_tmul_one_eq_one_tmul`,
  `Module.FaithfullyFlat.exact_cofaceLeft_sub_cofaceRight_cofaceThree`.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open scoped _root_.TensorProduct

/-! ### 1. Coface Maps and Demazure–Gabriel Lemma 3.14 -/

section DemazureGabriel

section CofaceMaps

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Left coface `R`-algebra homomorphism `δ : S →ₐ[R] S ⊗[R] S` (`s ↦ s ⊗ₜ 1`). -/
def Algebra.TensorProduct.cofaceLeft : S →ₐ[R] S ⊗[R] S :=
  Algebra.TensorProduct.includeLeft

/-- Right coface `R`-algebra homomorphism `ε : S →ₐ[R] S ⊗[R] S` (`s ↦ 1 ⊗ₜ s`). -/
def Algebra.TensorProduct.cofaceRight : S →ₐ[R] S ⊗[R] S :=
  Algebra.TensorProduct.includeRight

/-- First triple-tensor coface `α : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S` (`s ⊗ₜ t ↦ s ⊗ₜ t ⊗ₜ 1`). -/
def Algebra.TensorProduct.cofaceThree₁ : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S :=
  Algebra.TensorProduct.includeLeft

/-- Middle triple-tensor coface `β : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S` (`s ⊗ₜ t ↦ s ⊗ₜ 1 ⊗ₜ t`). -/
def Algebra.TensorProduct.cofaceThree₂ : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S :=
  Algebra.TensorProduct.productMap
    ((Algebra.TensorProduct.includeLeft : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S).comp
      Algebra.TensorProduct.includeLeft)
    Algebra.TensorProduct.includeRight

/-- Last triple-tensor coface `γ : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S` (`s ⊗ₜ t ↦ 1 ⊗ₜ s ⊗ₜ t`). -/
def Algebra.TensorProduct.cofaceThree₃ : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S :=
  Algebra.TensorProduct.productMap
    ((Algebra.TensorProduct.includeLeft : S ⊗[R] S →ₐ[R] S ⊗[R] S ⊗[R] S).comp
      Algebra.TensorProduct.includeRight)
    Algebra.TensorProduct.includeRight

@[simp, grind =]
theorem Algebra.TensorProduct.cofaceLeft_apply (s : S) : cofaceLeft R S s = s ⊗ₜ[R] 1 := rfl

@[simp, grind =]
theorem Algebra.TensorProduct.cofaceRight_apply (s : S) : cofaceRight R S s = 1 ⊗ₜ[R] s := rfl

@[simp, grind =]
theorem Algebra.TensorProduct.cofaceThree₁_tmul (s t : S) :
    cofaceThree₁ R S (s ⊗ₜ[R] t) = s ⊗ₜ[R] t ⊗ₜ[R] 1 := rfl

@[simp, grind =]
theorem Algebra.TensorProduct.cofaceThree₂_tmul (s t : S) :
    cofaceThree₂ R S (s ⊗ₜ[R] t) = s ⊗ₜ[R] 1 ⊗ₜ[R] t := by simp [cofaceThree₂]

@[simp, grind =]
theorem Algebra.TensorProduct.cofaceThree₃_tmul (s t : S) :
    cofaceThree₃ R S (s ⊗ₜ[R] t) = 1 ⊗ₜ[R] s ⊗ₜ[R] t := by simp [cofaceThree₃]

end CofaceMaps

private noncomputable def tensorEndAlgHom (R S A M : Type*) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] : S ⊗[R] A →ₐ[R] Module.End R (S ⊗[R] M) :=
  Algebra.TensorProduct.lift
    (Algebra.lsmul R R (S ⊗[R] M))
    { toFun := fun a ↦ (Algebra.lsmul R R M a).lTensor S
      map_one' := by ext s m; simp
      map_mul' := fun a₁ a₂ ↦ by ext s m; simp [LinearMap.lTensor_tmul]
      map_zero' := by ext s m; simp
      map_add' := fun a₁ a₂ ↦ by ext s m; simp [LinearMap.lTensor_tmul]
      commutes' := fun r ↦ by
        ext s m
        simp [LinearMap.lTensor_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul'] }
    fun s' a' ↦ LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s m => simp [TensorProduct.smul_tmul']
      | add x y hx hy =>
        change s' • (LinearMap.lTensor S (Algebra.lsmul R R M a')) (x + y) =
          (LinearMap.lTensor S (Algebra.lsmul R R M a')) (s' • (x + y))
        rw [map_add, smul_add, smul_add, map_add]
        exact congrArg₂ (· + ·) hx hy

private theorem tensorEndAlgHom_tmul {R S A M : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (s' : S) (a' : A) (s : S) (m : M) :
    tensorEndAlgHom R S A M (s' ⊗ₜ[R] a') (s ⊗ₜ[R] m) = (s' * s) ⊗ₜ[R] (a' • m) := by
  change s' • ((Algebra.lsmul R R M a').lTensor S (s ⊗ₜ[R] m)) = (s' * s) ⊗ₜ[R] (a' • m)
  rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

private noncomputable def adaptedSplitEquiv {R S A B M P : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra R B]
    [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]
    (ι : S →ₐ[R] B) (ψ : A →ₐ[R] B) (ρ : B →ₐ[R] Module.End R (S ⊗[R] M))
    (hρψ : ∀ (a : A) (m : M), ρ (ψ a) (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] (a • m))
    (hρι : ∀ (s : S) (m : M), ρ (ι s) (1 ⊗ₜ[R] m) = s ⊗ₜ[R] m)
    {f : M →ₗ[R] P} (hf : RingHom.IsAdapted ψ.toRingHom f)
    (hfwd_ρ : ∀ (b : B) (s : S) (m : M),
      TensorProduct.lift (((Algebra.lsmul R R P).toLinearMap.comp ι.toLinearMap).compl₂ f)
        (ρ b (s ⊗ₜ[R] m)) = b • (ι s • f m)) :
    S ⊗[R] M ≃ₗ[R] P := by
  let _ : Module B (S ⊗[R] M) := Module.compHom (S ⊗[R] M) ρ.toRingHom
  let gQ : M →ₛₗ[ψ.toRingHom] (S ⊗[R] M) :=
    { toFun := fun m ↦ 1 ⊗ₜ[R] m
      map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add 1 m₁ m₂
      map_smul' := fun a m ↦ (hρψ a m).symm }
  let bwdQ_exists := hf.forall_existsUnique gQ
  let bwdQ : P →ₗ[B] (S ⊗[R] M) := Classical.choose bwdQ_exists
  have hbwdQ : ∀ m : M, bwdQ (f m) = 1 ⊗ₜ[R] m := (Classical.choose_spec bwdQ_exists).1
  let bwd : P →ₗ[R] S ⊗[R] M :=
    { toFun := bwdQ
      map_add' := bwdQ.map_add
      map_smul' := fun r p ↦ by
        rw [← algebraMap_smul B r p, bwdQ.map_smul]
        change ρ (algebraMap R B r) (bwdQ p) = r • bwdQ p
        rw [ρ.commutes r]; rfl }
  let fwd : S ⊗[R] M →ₗ[R] P :=
    TensorProduct.lift (((Algebra.lsmul R R P).toLinearMap.comp ι.toLinearMap).compl₂ f)
  have hfwd_smul : ∀ (b : B) (z : S ⊗[R] M), fwd (ρ b z) = b • fwd z := fun b z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s m => exact hfwd_ρ b s m
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · let compB : P →ₗ[B] P :=
      { toFun := fun p ↦ fwd (bwd p)
        map_add' := (fwd.comp bwd).map_add
        map_smul' := fun b p ↦
          (congrArg fwd (bwdQ.map_smul b p)).trans (hfwd_smul b (bwd p)) }
    let gP : M →ₛₗ[ψ.toRingHom] P :=
      { toFun := f, map_add' := hf.map_add, map_smul' := hf.map_smul }
    have huniq := (hf.forall_existsUnique gP).unique
      (y₁ := compB) (y₂ := LinearMap.id)
      (fun m ↦ by
        change fwd (bwdQ (f m)) = f m
        rw [hbwdQ m]
        change ι 1 • f m = f m
        rw [map_one, one_smul])
      (fun _ ↦ rfl)
    exact LinearMap.ext fun p ↦ LinearMap.congr_fun huniq p
  · ext s m
    change bwdQ (ι s • f m) = s ⊗ₜ[R] m
    rw [bwdQ.map_smul, hbwdQ m]
    exact hρι s m

private noncomputable def cofaceRightAdaptedEquiv {R S N K : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup K] [Module R K] [Module (S ⊗[R] S) K] [IsScalarTower R (S ⊗[R] S) K]
    {e : N →ₗ[R] K}
    (he : RingHom.IsAdapted (Algebra.TensorProduct.cofaceRight R S).toRingHom e) :
    S ⊗[R] N ≃ₗ[R] K :=
  adaptedSplitEquiv (Algebra.TensorProduct.cofaceLeft R S) (Algebra.TensorProduct.cofaceRight R S)
    (tensorEndAlgHom R S S N)
    (fun a m ↦ by
      change tensorEndAlgHom R S S N (1 ⊗ₜ[R] a) (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] (a • m)
      rw [tensorEndAlgHom_tmul, one_mul])
    (fun s m ↦ by
      change tensorEndAlgHom R S S N (s ⊗ₜ[R] 1) (1 ⊗ₜ[R] m) = s ⊗ₜ[R] m
      rw [tensorEndAlgHom_tmul, mul_one, one_smul]) he
    fun w s m ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul u v =>
        rw [tensorEndAlgHom_tmul]
        change ((u * s) ⊗ₜ[R] (1 : S)) • e (v • m) = (u ⊗ₜ[R] v) • ((s ⊗ₜ[R] (1 : S)) • e m)
        rw [he.map_smul, ← mul_smul, ← mul_smul]
        change ((u * s) ⊗ₜ[R] (1 : S) * (1 ⊗ₜ[R] v)) • e m =
          ((u ⊗ₜ[R] v) * (s ⊗ₜ[R] (1 : S))) • e m
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one]
      | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_smul]

private theorem injective_of_cofaceLeft_isAdapted {R S N K : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommGroup K] [Module R K] [Module (S ⊗[R] S) K]
    [IsScalarTower R (S ⊗[R] S) K] {d : N →ₗ[R] K}
    (hd : RingHom.IsAdapted (Algebra.TensorProduct.cofaceLeft R S).toRingHom d) :
    Function.Injective d := by
  let Φd : S ⊗[R] N ≃ₗ[R] K :=
    adaptedSplitEquiv (Algebra.TensorProduct.cofaceRight R S)
      (Algebra.TensorProduct.cofaceLeft R S)
      ((tensorEndAlgHom R S S N).comp (Algebra.TensorProduct.comm R S S).toAlgHom)
      (fun a m ↦ by
        change tensorEndAlgHom R S S N (1 ⊗ₜ[R] a) (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] (a • m)
        rw [tensorEndAlgHom_tmul, one_mul])
      (fun s m ↦ by
        change tensorEndAlgHom R S S N (s ⊗ₜ[R] 1) (1 ⊗ₜ[R] m) = s ⊗ₜ[R] m
        rw [tensorEndAlgHom_tmul, mul_one, one_smul]) hd
      fun w s m ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul u v =>
          change TensorProduct.lift
              (((Algebra.lsmul R R K).toLinearMap.comp
                (Algebra.TensorProduct.cofaceRight R S).toLinearMap).compl₂ d)
              (tensorEndAlgHom R S S N (v ⊗ₜ[R] u) (s ⊗ₜ[R] m)) =
            (u ⊗ₜ[R] v) • (((1 : S) ⊗ₜ[R] s) • d m)
          rw [tensorEndAlgHom_tmul]
          change ((1 : S) ⊗ₜ[R] (v * s)) • d (u • m) =
            (u ⊗ₜ[R] v) • (((1 : S) ⊗ₜ[R] s) • d m)
          rw [hd.map_smul, ← mul_smul, ← mul_smul]
          change (((1 : S) ⊗ₜ[R] (v * s)) * (u ⊗ₜ[R] (1 : S))) • d m =
            ((u ⊗ₜ[R] v) * ((1 : S) ⊗ₜ[R] s)) • d m
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one, mul_one]
        | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_smul]
  have hΦd : ∀ n : N, Φd (1 ⊗ₜ[R] n) = d n := fun n ↦ by
    change ((1 : S) ⊗ₜ[R] (1 : S)) • d n = d n
    rw [← Algebra.TensorProduct.one_def, one_smul]
  intro n₁ n₂ hn
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) N
  exact Φd.injective (by simpa [hΦd] using hn)

private noncomputable def cofaceThree₃AdaptedEquiv {R S K L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup K] [Module R K] [Module (S ⊗[R] S) K]
    [IsScalarTower R (S ⊗[R] S) K] [AddCommGroup L] [Module R L] [Module (S ⊗[R] S ⊗[R] S) L]
    [IsScalarTower R (S ⊗[R] S ⊗[R] S) L] {c : K →ₗ[R] L}
    (hc : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₃ R S).toRingHom c) :
    S ⊗[R] K ≃ₗ[R] L :=
  adaptedSplitEquiv
    ((Algebra.TensorProduct.cofaceThree₁ R S).comp (Algebra.TensorProduct.cofaceLeft R S))
    (Algebra.TensorProduct.cofaceThree₃ R S)
    ((tensorEndAlgHom R S (S ⊗[R] S) K).comp
      (Algebra.TensorProduct.assoc R R R S S S).toAlgHom)
    (fun w k ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul u v =>
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.cofaceThree₃_tmul, Algebra.TensorProduct.assoc_tmul,
          tensorEndAlgHom_tmul, one_mul]
      | add x y hx hy =>
        rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_smul, TensorProduct.tmul_add])
    (fun s k ↦ by
      change tensorEndAlgHom R S (S ⊗[R] S) K (s ⊗ₜ[R] (1 ⊗ₜ[R] 1)) (1 ⊗ₜ[R] k) = s ⊗ₜ[R] k
      rw [← Algebra.TensorProduct.one_def, tensorEndAlgHom_tmul, mul_one, one_smul]) hc
    fun z s k ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul w v =>
        induction w using TensorProduct.inductionOn with
        | tmul s' u =>
          change TensorProduct.lift
              (((Algebra.lsmul R R L).toLinearMap.comp
                ((Algebra.TensorProduct.cofaceThree₁ R S).comp
                  (Algebra.TensorProduct.cofaceLeft R S)).toLinearMap).compl₂ c)
              (tensorEndAlgHom R S (S ⊗[R] S) K (s' ⊗ₜ[R] (u ⊗ₜ[R] v)) (s ⊗ₜ[R] k)) =
            ((s' ⊗ₜ[R] u) ⊗ₜ[R] v) • (((s ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : S)) • c k)
          rw [tensorEndAlgHom_tmul]
          change (((s' * s) ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : S)) • c ((u ⊗ₜ[R] v) • k) =
            ((s' ⊗ₜ[R] u) ⊗ₜ[R] v) • (((s ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : S)) • c k)
          rw [hc.map_smul, ← mul_smul, ← mul_smul]
          change ((((s' * s) ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : S)) *
              (Algebra.TensorProduct.cofaceThree₃ R S (u ⊗ₜ[R] v))) • c k =
            (((s' ⊗ₜ[R] u) ⊗ₜ[R] v) * ((s ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : S))) • c k
          rw [Algebra.TensorProduct.cofaceThree₃_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, mul_one, one_mul]
        | add x y hx hy =>
          rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, map_add, hx, hy, add_smul]
      | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_smul]

section DGLemmaVars

variable {R S N K L : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup K] [Module R K] [Module (S ⊗[R] S) K] [IsScalarTower R (S ⊗[R] S) K]
  [AddCommGroup L] [Module R L] [Module (S ⊗[R] S ⊗[R] S) L]
  [IsScalarTower R (S ⊗[R] S ⊗[R] S) L]
  {d e : N →ₗ[R] K} {a b c : K →ₗ[R] L}

/-- **Demazure–Gabriel Lemma 3.14**: let `S` be a faithfully flat `R`-algebra, and let `N`, `K`,
`L` be modules over `S`, `S ⊗[R] S`, and `S ⊗[R] S ⊗[R] S` respectively. Suppose `d, e : N →ₗ[R] K`
are adapted to `δ = cofaceLeft R S` (`s ↦ s ⊗ₜ 1`) and `ε = cofaceRight R S` (`s ↦ 1 ⊗ₜ s`), and
`a, b, c : K →ₗ[R] L` are adapted to `α = cofaceThree₁ R S`, `β = cofaceThree₂ R S`, and
`γ = cofaceThree₃ R S`, satisfying `a ∘ₗ d = b ∘ₗ d`, `a ∘ₗ e = c ∘ₗ d`, and `b ∘ₗ e = c ∘ₗ e`.
Then `J = LinearMap.ker (d - e)` satisfies `IsBaseChange S J.subtype`. -/
theorem Module.FaithfullyFlat.isBaseChange_ker_sub_of_isAdapted
    (hd : RingHom.IsAdapted (Algebra.TensorProduct.cofaceLeft R S).toRingHom d)
    (he : RingHom.IsAdapted (Algebra.TensorProduct.cofaceRight R S).toRingHom e)
    (ha : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₁ R S).toRingHom a)
    (hb : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₂ R S).toRingHom b)
    (hc : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₃ R S).toRingHom c)
    (habd : a ∘ₗ d = b ∘ₗ d) (haecd : a ∘ₗ e = c ∘ₗ d) (hbce : b ∘ₗ e = c ∘ₗ e) :
    IsBaseChange S (LinearMap.ker (d - e)).subtype := by
  let J : Submodule R N := LinearMap.ker (d - e)
  let Φe : S ⊗[R] N ≃ₗ[R] K := cofaceRightAdaptedEquiv he
  have hΦe_tmul : ∀ (s : S) (n : N), Φe (s ⊗ₜ[R] n) = (s ⊗ₜ[R] (1 : S)) • e n := fun _ _ ↦ rfl
  have hΦe_smul : ∀ (s : S) (z : S ⊗[R] N), Φe (s • z) = (s ⊗ₜ[R] (1 : S)) • Φe z := fun s z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul t n =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hΦe_tmul, hΦe_tmul, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  let θR : N →ₗ[R] S ⊗[R] N := Φe.symm.toLinearMap ∘ₗ d
  have hΦe_θ : ∀ n : N, Φe (θR n) = d n := fun n ↦ Φe.apply_symm_apply (d n)
  have hθ_smul : ∀ (s : S) (n : N), θR (s • n) = s • θR n := fun s n ↦
    Φe.injective <| by rw [hΦe_θ, hΦe_smul, hΦe_θ, hd.map_smul]; rfl
  have hθ_inj : Function.Injective θR :=
    Φe.symm.injective.comp (injective_of_cofaceLeft_isAdapted hd)
  have hmem_J : ∀ n : N, n ∈ J ↔ θR n = 1 ⊗ₜ[R] n := fun n ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← hΦe_θ n]
    have he1 : e n = Φe (1 ⊗ₜ[R] n) := by
      rw [hΦe_tmul, ← Algebra.TensorProduct.one_def, one_smul]
    conv_lhs => rw [he1]
    exact Φe.injective.eq_iff
  let Φc : S ⊗[R] K ≃ₗ[R] L := cofaceThree₃AdaptedEquiv hc
  let Ψ : S ⊗[R] (S ⊗[R] N) ≃ₗ[R] L :=
    (TensorProduct.congr (LinearEquiv.refl R S) Φe).trans Φc
  have hΨ_tmul : ∀ (s : S) (z : S ⊗[R] N),
      Ψ (s ⊗ₜ[R] z) = (s ⊗ₜ[R] (1 : S) ⊗ₜ[R] (1 : S)) • c (Φe z) := fun _ _ ↦ rfl
  have hΨ_lhs : ∀ z : S ⊗[R] N, Ψ (θR.lTensor S z) = a (Φe z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s n =>
      rw [LinearMap.lTensor_tmul, hΨ_tmul, hΦe_θ, ← LinearMap.comp_apply c d, ← haecd,
        LinearMap.comp_apply, hΦe_tmul, ha.map_smul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  have hΨ_rhs : ∀ z : S ⊗[R] N, Ψ ((TensorProduct.mk R S N 1).lTensor S z) = b (Φe z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s n =>
      have h1 : Φe (1 ⊗ₜ[R] n) = e n := by
        rw [hΦe_tmul, ← Algebra.TensorProduct.one_def, one_smul]
      rw [LinearMap.lTensor_tmul, TensorProduct.mk_apply, hΨ_tmul, h1,
        ← LinearMap.comp_apply c e, ← hbce, LinearMap.comp_apply, hΦe_tmul, hb.map_smul]
      simp [Algebra.TensorProduct.cofaceThree₂_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  have hcoassoc : ∀ n : N, θR.lTensor S (θR n) = (TensorProduct.mk R S N 1).lTensor S (θR n) :=
    fun n ↦ Ψ.injective <| by rw [hΨ_lhs, hΨ_rhs, hΦe_θ]; exact LinearMap.congr_fun habd n
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  have hθ_lift : ∀ w : S ⊗[R] J, θR (J.subtype.liftBaseChange S w) = J.subtype.lTensor S w :=
    fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s j =>
        rw [LinearMap.liftBaseChange_tmul, hθ_smul, Submodule.coe_subtype, (hmem_J j.1).mp j.2,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.lTensor_tmul,
          Submodule.coe_subtype]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  refine ⟨fun w₁ w₂ hw ↦ ?_, fun n ↦ ?_⟩
  · apply Module.Flat.lTensor_preserves_injective_linearMap J.subtype J.subtype_injective
    rw [← hθ_lift, ← hθ_lift, hw]
  · have hexact : Function.Exact J.subtype (θR - TensorProduct.mk R S N 1) := fun x ↦ by
      change (θR - TensorProduct.mk R S N 1) x = 0 ↔ x ∈ Set.range J.subtype
      rw [LinearMap.sub_apply, sub_eq_zero, TensorProduct.mk_apply, ← hmem_J x]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact S hexact (θR n)).mp <| by
      change (θR - TensorProduct.mk R S N 1).lTensor S (θR n) = 0
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, hcoassoc n, sub_self]
    exact ⟨w, hθ_inj ((hθ_lift w).trans hw)⟩

/-- Bundled `S`-linear equivalence `S ⊗[R] LinearMap.ker (d - e) ≃ₗ[S] N` produced by
Demazure–Gabriel Lemma 3.14. -/
noncomputable def Module.FaithfullyFlat.kerSubBaseChangeEquiv
    (hd : RingHom.IsAdapted (Algebra.TensorProduct.cofaceLeft R S).toRingHom d)
    (he : RingHom.IsAdapted (Algebra.TensorProduct.cofaceRight R S).toRingHom e)
    (ha : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₁ R S).toRingHom a)
    (hb : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₂ R S).toRingHom b)
    (hc : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₃ R S).toRingHom c)
    (habd : a ∘ₗ d = b ∘ₗ d) (haecd : a ∘ₗ e = c ∘ₗ d) (hbce : b ∘ₗ e = c ∘ₗ e) :
    S ⊗[R] LinearMap.ker (d - e) ≃ₗ[S] N :=
  (Module.FaithfullyFlat.isBaseChange_ker_sub_of_isAdapted hd he ha hb hc habd haecd hbce).equiv

@[simp, grind =]
theorem Module.FaithfullyFlat.kerSubBaseChangeEquiv_tmul
    (hd : RingHom.IsAdapted (Algebra.TensorProduct.cofaceLeft R S).toRingHom d)
    (he : RingHom.IsAdapted (Algebra.TensorProduct.cofaceRight R S).toRingHom e)
    (ha : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₁ R S).toRingHom a)
    (hb : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₂ R S).toRingHom b)
    (hc : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₃ R S).toRingHom c)
    (habd : a ∘ₗ d = b ∘ₗ d) (haecd : a ∘ₗ e = c ∘ₗ d) (hbce : b ∘ₗ e = c ∘ₗ e)
    (s : S) (j : LinearMap.ker (d - e)) :
    Module.FaithfullyFlat.kerSubBaseChangeEquiv hd he ha hb hc habd haecd hbce (s ⊗ₜ[R] j) =
      s • (j : N) :=
  rfl

end DGLemmaVars

end DemazureGabriel

/-! ### 2. The Grothendieck Amitsur Complex -/

section AmitsurComplex

universe u v w

section AmitsurDefs

variable (R : Type u) (S : Type v) (M : Type w) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- Recursive degree-`n` carrier `M ⊗[R] S^{⊗ n}` (`0 ↦ ULift.{v} M`, `n + 1 ↦ term n ⊗[R] S`)
bundled with its `AddCommGroup` and `Module R` structures. -/
noncomputable def Module.amitsurBundle :
    ℕ → Σ (T : Type (max v w)) (_ : AddCommGroup T), Module R T
  | 0 => ⟨ULift.{v} M, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := Module.amitsurBundle n
    let _ := prev.2.1
    let _ := prev.2.2
    ⟨prev.1 ⊗[R] S, inferInstance, inferInstance⟩

/-- Degree-`n` term `M ⊗[R] S^{⊗ n}` of the Amitsur complex (`0 ↦ ULift.{v} M`,
`n + 1 ↦ amitsurTerm R S M n ⊗[R] S`). -/
def Module.amitsurTerm (n : ℕ) : Type (max v w) :=
  (Module.amitsurBundle R S M n).1

/-- Additive group structure on `Module.amitsurTerm R S M n`. -/
noncomputable instance Module.instAddCommGroupAmitsurTerm (n : ℕ) :
    AddCommGroup (Module.amitsurTerm R S M n) :=
  (Module.amitsurBundle R S M n).2.1

/-- `R`-module structure on `Module.amitsurTerm R S M n`. -/
noncomputable instance Module.instModuleAmitsurTerm (n : ℕ) :
    Module R (Module.amitsurTerm R S M n) :=
  (Module.amitsurBundle R S M n).2.2

/-- Canonical `R`-linear equivalence `amitsurTerm R S M (n + 1) ≃ₗ[R] amitsurTerm R S M n ⊗[R] S`
(whose underlying function is the identity). -/
noncomputable def Module.amitsurSuccEquiv (n : ℕ) :
    Module.amitsurTerm R S M (n + 1) ≃ₗ[R] Module.amitsurTerm R S M n ⊗[R] S where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem Module.amitsurSuccEquiv_apply (n : ℕ) (z : Module.amitsurTerm R S M (n + 1)) :
    Module.amitsurSuccEquiv R S M n z = z :=
  rfl

theorem Module.amitsurSuccEquiv_symm_apply (n : ℕ) (z : Module.amitsurTerm R S M n ⊗[R] S) :
    (Module.amitsurSuccEquiv R S M n).symm z = z :=
  rfl

/-- Canonical `R`-linear equivalence `amitsurTerm R S M 0 ≃ₗ[R] ULift.{v} M`. -/
noncomputable def Module.amitsurZeroEquiv :
    Module.amitsurTerm R S M 0 ≃ₗ[R] ULift.{v} M where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem Module.amitsurZeroEquiv_apply (z : Module.amitsurTerm R S M 0) :
    Module.amitsurZeroEquiv R S M z = z :=
  rfl

theorem Module.amitsurZeroEquiv_symm_apply (z : ULift.{v} M) :
    (Module.amitsurZeroEquiv R S M).symm z = z :=
  rfl

/-- Alternating coface differential `amitsurDiff R S M n : amitsurTerm R S M n →ₗ[R]
amitsurTerm R S M (n + 1)`. -/
noncomputable def Module.amitsurDiff :
    ∀ n : ℕ, Module.amitsurTerm R S M n →ₗ[R] Module.amitsurTerm R S M (n + 1)
  | 0 =>
    (Module.amitsurSuccEquiv R S M 0).symm.toLinearMap.comp
      (((TensorProduct.mk R (ULift.{v} M) S).flip 1).comp
        (Module.amitsurZeroEquiv R S M).toLinearMap)
  | n + 1 =>
    (Module.amitsurSuccEquiv R S M (n + 1)).symm.toLinearMap.comp
      ((TensorProduct.mk R (Module.amitsurTerm R S M (n + 1)) S).flip 1 -
        ((Module.amitsurDiff n).rTensor S).comp (Module.amitsurSuccEquiv R S M n).toLinearMap)

@[simp, grind =]
theorem Module.amitsurDiff_zero_apply (m : ULift.{v} M) :
    Module.amitsurDiff R S M 0 ((Module.amitsurZeroEquiv R S M).symm m) =
      (Module.amitsurSuccEquiv R S M 0).symm
        ((Module.amitsurZeroEquiv R S M).symm m ⊗ₜ[R] (1 : S)) := by
  change (Module.amitsurSuccEquiv R S M 0).symm
      (((TensorProduct.mk R (ULift.{v} M) S).flip 1)
        (Module.amitsurZeroEquiv R S M ((Module.amitsurZeroEquiv R S M).symm m))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp, grind =]
theorem Module.amitsurDiff_succ_tmul (n : ℕ) (x : Module.amitsurTerm R S M n) (s : S) :
    Module.amitsurDiff R S M (n + 1) ((Module.amitsurSuccEquiv R S M n).symm (x ⊗ₜ[R] s)) =
      (Module.amitsurSuccEquiv R S M (n + 1)).symm
        (((Module.amitsurSuccEquiv R S M n).symm (x ⊗ₜ[R] s)) ⊗ₜ[R] (1 : S) -
          (Module.amitsurDiff R S M n x) ⊗ₜ[R] s) := by
  change (Module.amitsurSuccEquiv R S M (n + 1)).symm
      (((Module.amitsurSuccEquiv R S M n).symm (x ⊗ₜ[R] s)) ⊗ₜ[R] (1 : S) -
        ((Module.amitsurDiff R S M n).rTensor S)
          (Module.amitsurSuccEquiv R S M n ((Module.amitsurSuccEquiv R S M n).symm (x ⊗ₜ[R] s)))) =
    _
  rw [LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul]

/-- `dⁿ⁺¹ ∘ dⁿ = 0` in every degree `n : ℕ` of the Amitsur complex. -/
theorem Module.amitsurDiff_comp_zero (n : ℕ) :
    (Module.amitsurDiff R S M (n + 1)).comp (Module.amitsurDiff R S M n) = 0 := by
  induction n with
  | zero =>
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨m, rfl⟩ := (Module.amitsurZeroEquiv R S M).symm.surjective z
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Module.amitsurDiff_zero_apply,
      Module.amitsurDiff_succ_tmul, ← Module.amitsurDiff_zero_apply, sub_self, map_zero]
  | succ n ih =>
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := (Module.amitsurSuccEquiv R S M n).symm.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul x s =>
      have hx : Module.amitsurDiff R S M (n + 1) (Module.amitsurDiff R S M n x) = 0 :=
        LinearMap.congr_fun ih x
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Module.amitsurDiff_succ_tmul R S M n x s,
        map_sub, map_sub, Module.amitsurDiff_succ_tmul R S M (n + 1),
        Module.amitsurDiff_succ_tmul R S M (n + 1), hx, TensorProduct.zero_tmul, sub_zero,
        Module.amitsurDiff_succ_tmul R S M n x s, map_sub, map_sub, TensorProduct.sub_tmul,
        map_sub, sub_sub_cancel, sub_self]
    | add u v hu hv =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_add] at hu hv ⊢
      rw [hu, hv, add_zero]

private noncomputable def amitsurContract (k : ℕ) :
    Module.amitsurTerm R S M (k + 1) ⊗[R] S →ₗ[R] Module.amitsurTerm R S M (k + 1) :=
  (Module.amitsurSuccEquiv R S M k).symm.toLinearMap.comp
    (((LinearMap.mul' R S).lTensor (Module.amitsurTerm R S M k)).comp
      ((TensorProduct.assoc R (Module.amitsurTerm R S M k) S S).toLinearMap.comp
        ((Module.amitsurSuccEquiv R S M k).toLinearMap.rTensor S)))

private theorem amitsurContract_tmul (k : ℕ) (x : Module.amitsurTerm R S M k) (a b : S) :
    amitsurContract R S M k
        (((Module.amitsurSuccEquiv R S M k).symm (x ⊗ₜ[R] a)) ⊗ₜ[R] b) =
      (Module.amitsurSuccEquiv R S M k).symm (x ⊗ₜ[R] (a * b)) := by
  change (Module.amitsurSuccEquiv R S M k).symm
      (((LinearMap.mul' R S).lTensor (Module.amitsurTerm R S M k))
        ((TensorProduct.assoc R (Module.amitsurTerm R S M k) S S)
          (((Module.amitsurSuccEquiv R S M k).toLinearMap.rTensor S)
            (((Module.amitsurSuccEquiv R S M k).symm (x ⊗ₜ[R] a)) ⊗ₜ[R] b)))) = _
  rw [LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]

end AmitsurDefs

section AmitsurExact

variable (R : Type u) (S : Type v) (M : Type w) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]

/-- **Grothendieck Amitsur Complex Exactness (degree `0`)**: `amitsurDiff R S M 0` is injective. -/
theorem Module.FaithfullyFlat.amitsurDiff_zero_injective :
    Function.Injective (Module.amitsurDiff R S M 0) := by
  have hret : (amitsurContract R S M 0).comp ((Module.amitsurDiff R S M 0).rTensor S) =
      (Module.amitsurSuccEquiv R S M 0).symm.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul m₀ s =>
      obtain ⟨m, rfl⟩ := (Module.amitsurZeroEquiv R S M).symm.surjective m₀
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, Module.amitsurDiff_zero_apply,
        amitsurContract_tmul, one_mul, LinearEquiv.coe_toLinearMap]
    | add x y hx hy =>
      rw [LinearMap.comp_apply, map_add, map_add, map_add]
      rw [LinearMap.comp_apply] at hx hy
      rw [hx, hy]
  have hinj_r : Function.Injective ((Module.amitsurDiff R S M 0).rTensor S) := fun u v huv ↦ by
    have h := congrArg (amitsurContract R S M 0) huv
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hret, LinearEquiv.coe_toLinearMap] at h
    exact (Module.amitsurSuccEquiv R S M 0).symm.injective h
  let e₁ := TensorProduct.comm R (Module.amitsurTerm R S M 0) S
  let e₂ := TensorProduct.comm R (Module.amitsurTerm R S M 1) S
  have hcomm : ∀ z : Module.amitsurTerm R S M 0 ⊗[R] S,
      e₂ ((Module.amitsurDiff R S M 0).rTensor S z) =
        (Module.amitsurDiff R S M 0).lTensor S (e₁ z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m s => rfl
    | add x y hx hy => simp [hx, hy]
  have hinj_l : Function.Injective ((Module.amitsurDiff R S M 0).lTensor S) := fun u v huv ↦ by
    apply e₁.symm.injective; apply hinj_r; apply e₂.injective
    simpa [hcomm (e₁.symm u), hcomm (e₁.symm v)] using huv
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective R S
    (Module.amitsurDiff R S M 0)).mp hinj_l

/-- **Grothendieck Amitsur Complex Exactness (all degrees `n : ℕ`)**. -/
theorem Module.FaithfullyFlat.amitsurComplex_exact (n : ℕ) :
    Function.Exact (Module.amitsurDiff R S M n) (Module.amitsurDiff R S M (n + 1)) := by
  refine Module.FaithfullyFlat.rTensor_reflects_exact R S _ _ ?_
  let H : Module.amitsurTerm R S M (n + 1) ⊗[R] S →ₗ[R]
      Module.amitsurTerm R S M (n + 1) ⊗[R] S :=
    ((Module.amitsurSuccEquiv R S M (n + 1)).toLinearMap.comp
        (amitsurContract R S M (n + 1))).comp
      ((Module.amitsurDiff R S M (n + 1)).rTensor S) +
      ((Module.amitsurDiff R S M n).rTensor S).comp
        ((Module.amitsurSuccEquiv R S M n).toLinearMap.comp (amitsurContract R S M n))
  have hhom : H = LinearMap.id := by
    refine TensorProduct.ext' fun z b ↦ ?_
    obtain ⟨w, rfl⟩ := (Module.amitsurSuccEquiv R S M n).symm.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul x a =>
      dsimp only [H]
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.rTensor_tmul,
        Module.amitsurDiff_succ_tmul, map_sub, TensorProduct.sub_tmul, map_sub, map_sub,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, amitsurContract_tmul,
        amitsurContract_tmul, amitsurContract_tmul, one_mul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul,
        LinearMap.id_apply, sub_add_cancel]
    | add u v hu hv =>
      rw [map_add, TensorProduct.add_tmul, map_add]
      rw [LinearMap.id_apply] at hu hv ⊢
      rw [hu, hv]
  intro y
  refine ⟨fun hy ↦ ⟨Module.amitsurSuccEquiv R S M n (amitsurContract R S M n y), ?_⟩, ?_⟩
  · have h := LinearMap.congr_fun hhom y
    dsimp only [H] at h
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply, hy, map_zero, map_zero, zero_add] at h
    exact h
  · rintro ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Module.amitsurDiff_comp_zero,
      LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- For a faithfully flat `R`-algebra `S` and any `R`-module `M`, `m ↦ m ⊗ₜ 1` is injective. -/
theorem Module.FaithfullyFlat.tmul_one_injective :
    Function.Injective ((TensorProduct.mk R M S).flip 1) := by
  intro m₁ m₂ hm
  have hinj := Module.FaithfullyFlat.amitsurDiff_zero_injective R S M
  let e : Module.amitsurTerm R S M 1 ≃ₗ[R] (M ⊗[R] S) :=
    (Module.amitsurSuccEquiv R S M 0).trans
      (TensorProduct.congr ((Module.amitsurZeroEquiv R S M).trans ULift.moduleEquiv)
        (LinearEquiv.refl R S))
  have hm' :
      e (Module.amitsurDiff R S M 0 ((Module.amitsurZeroEquiv R S M).symm (ULift.up m₁))) =
        e (Module.amitsurDiff R S M 0 ((Module.amitsurZeroEquiv R S M).symm (ULift.up m₂))) := by
    simp only [e, Module.amitsurDiff_zero_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, ULift.moduleEquiv_apply,
      LinearEquiv.refl_apply]
    exact hm
  exact congrArg (fun z ↦ ULift.down (Module.amitsurZeroEquiv R S M z)) (hinj (e.injective hm'))

/-- Low-degree Amitsur exactness `0 → M → M ⊗[R] S → (M ⊗[R] S) ⊗[R] S` without universe lift. -/
theorem Module.FaithfullyFlat.exact_tmul_one_rTensor :
    Function.Exact ((TensorProduct.mk R M S).flip 1)
      ((TensorProduct.mk R (M ⊗[R] S) S).flip 1 -
        ((TensorProduct.mk R M S).flip 1).rTensor S) := by
  have hex : Function.Exact (Module.amitsurDiff R S M 0) (Module.amitsurDiff R S M 1) :=
    Module.FaithfullyFlat.amitsurComplex_exact R S M 0
  let e₀ : Module.amitsurTerm R S M 0 ≃ₗ[R] M :=
    (Module.amitsurZeroEquiv R S M).trans ULift.moduleEquiv
  let e₁ : Module.amitsurTerm R S M 1 ≃ₗ[R] M ⊗[R] S :=
    (Module.amitsurSuccEquiv R S M 0).trans (TensorProduct.congr e₀ (LinearEquiv.refl R S))
  let e₂ : Module.amitsurTerm R S M 2 ≃ₗ[R] (M ⊗[R] S) ⊗[R] S :=
    (Module.amitsurSuccEquiv R S M 1).trans (TensorProduct.congr e₁ (LinearEquiv.refl R S))
  refine hex.of_ladder_linearEquiv_of_exact (e₁ := e₀) (e₂ := e₁) (e₃ := e₂)
    (LinearMap.ext fun z ↦ by
      obtain ⟨⟨m⟩, rfl⟩ := (Module.amitsurZeroEquiv R S M).symm.surjective z
      simp [e₀, e₁, Module.amitsurDiff_zero_apply])
    (LinearMap.ext fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := (Module.amitsurSuccEquiv R S M 0).symm.surjective z
  induction w using TensorProduct.inductionOn with
  | tmul m₀ s =>
    obtain ⟨⟨m⟩, rfl⟩ := (Module.amitsurZeroEquiv R S M).symm.surjective m₀
    simp [e₀, e₁, e₂, Module.amitsurDiff_zero_apply]
  | add x y hx hy =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add] at hx hy ⊢
    rw [hx, hy]

/-- Low-degree Amitsur exactness for `R →^{algebraMap} S →^{δ - ε} S ⊗[R] S`. -/
theorem Module.FaithfullyFlat.exact_algebraMap_cofaceLeft_sub_cofaceRight :
    Function.Exact (Algebra.linearMap R S)
      ((Algebra.TensorProduct.cofaceLeft R S).toLinearMap -
        (Algebra.TensorProduct.cofaceRight R S).toLinearMap) := by
  have hex := Module.FaithfullyFlat.exact_tmul_one_rTensor R S R
  let e₁ : R ⊗[R] S ≃ₗ[R] S := TensorProduct.lid R S
  let e₂ : (R ⊗[R] S) ⊗[R] S ≃ₗ[R] S ⊗[R] S := TensorProduct.congr e₁ (LinearEquiv.refl R S)
  refine hex.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl R R) (e₂ := e₁) (e₃ := e₂)
    (LinearMap.ext fun r ↦ by simp [e₁, Algebra.algebraMap_eq_smul_one])
    (TensorProduct.ext' fun r s ↦ ?_)
  change e₁ (r ⊗ₜ[R] s) ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] e₁ (r ⊗ₜ[R] s) =
    e₂ ((r ⊗ₜ[R] s) ⊗ₜ[R] (1 : S) - (r ⊗ₜ[R] (1 : S)) ⊗ₜ[R] s)
  rw [map_sub]
  simp only [e₁, e₂, LinearEquiv.refl_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- For faithfully flat `S` over `R`, `s ∈ Set.range (algebraMap R S) ↔ s ⊗ₜ 1 = 1 ⊗ₜ s`. -/
theorem Module.FaithfullyFlat.mem_range_algebraMap_iff_tmul_one_eq_one_tmul (s : S) :
    s ∈ Set.range (algebraMap R S) ↔ s ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] s := by
  have hex := Module.FaithfullyFlat.exact_algebraMap_cofaceLeft_sub_cofaceRight R S s
  simpa [LinearMap.mem_ker, sub_eq_zero, LinearMap.mem_range] using hex.symm

/-- Low-degree Amitsur exactness for `S →^{δ - ε} S ⊗[R] S →^{α - β + γ} S ⊗[R] S ⊗[R] S`. -/
theorem Module.FaithfullyFlat.exact_cofaceLeft_sub_cofaceRight_cofaceThree :
    Function.Exact
      ((Algebra.TensorProduct.cofaceLeft R S).toLinearMap -
        (Algebra.TensorProduct.cofaceRight R S).toLinearMap)
      ((Algebra.TensorProduct.cofaceThree₁ R S).toLinearMap -
        (Algebra.TensorProduct.cofaceThree₂ R S).toLinearMap +
        (Algebra.TensorProduct.cofaceThree₃ R S).toLinearMap) := by
  have hex : Function.Exact (Module.amitsurDiff R S R 1) (Module.amitsurDiff R S R 2) :=
    Module.FaithfullyFlat.amitsurComplex_exact R S R 1
  let e₀ : Module.amitsurTerm R S R 0 ≃ₗ[R] R :=
    (Module.amitsurZeroEquiv R S R).trans ULift.moduleEquiv
  let e₁ : Module.amitsurTerm R S R 1 ≃ₗ[R] S :=
    (Module.amitsurSuccEquiv R S R 0).trans
      ((TensorProduct.congr e₀ (LinearEquiv.refl R S)).trans (TensorProduct.lid R S))
  let e₂ : Module.amitsurTerm R S R 2 ≃ₗ[R] S ⊗[R] S :=
    (Module.amitsurSuccEquiv R S R 1).trans (TensorProduct.congr e₁ (LinearEquiv.refl R S))
  let e₃ : Module.amitsurTerm R S R 3 ≃ₗ[R] S ⊗[R] S ⊗[R] S :=
    (Module.amitsurSuccEquiv R S R 2).trans (TensorProduct.congr e₂ (LinearEquiv.refl R S))
  refine hex.of_ladder_linearEquiv_of_exact (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
    (LinearMap.ext fun z ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · obtain ⟨w, rfl⟩ := (Module.amitsurSuccEquiv R S R 0).symm.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul r₀ s =>
      obtain ⟨⟨r⟩, rfl⟩ := (Module.amitsurZeroEquiv R S R).symm.surjective r₀
      simp only [e₀, e₁, e₂, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, ULift.moduleEquiv_apply,
        LinearEquiv.refl_apply, TensorProduct.lid_tmul, LinearMap.sub_apply,
        AlgHom.toLinearMap_apply, Algebra.TensorProduct.cofaceLeft_apply,
        Algebra.TensorProduct.cofaceRight_apply, Module.amitsurDiff_succ_tmul,
        Module.amitsurDiff_zero_apply, map_sub]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add] at hx hy ⊢
      rw [hx, hy]
  · obtain ⟨w, rfl⟩ := (Module.amitsurSuccEquiv R S R 1).symm.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul u t =>
      obtain ⟨w', rfl⟩ := (Module.amitsurSuccEquiv R S R 0).symm.surjective u
      induction w' using TensorProduct.inductionOn with
      | tmul r₀ s =>
        obtain ⟨⟨r⟩, rfl⟩ := (Module.amitsurZeroEquiv R S R).symm.surjective r₀
        simp only [e₀, e₁, e₂, e₃, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul,
          ULift.moduleEquiv_apply, LinearEquiv.refl_apply, TensorProduct.lid_tmul,
          LinearMap.add_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.cofaceThree₁_tmul, Algebra.TensorProduct.cofaceThree₂_tmul,
          Algebra.TensorProduct.cofaceThree₃_tmul, Module.amitsurDiff_succ_tmul,
          Module.amitsurDiff_zero_apply, TensorProduct.sub_tmul, map_sub]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_sub_eq_add_sub,
          add_sub_right_comm]
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add,
          TensorProduct.add_tmul] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add] at hx hy ⊢
      rw [hx, hy]

end AmitsurExact

end AmitsurComplex

end Papers.arxiv_2112_00327

end
