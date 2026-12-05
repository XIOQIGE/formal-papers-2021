module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, Yunhe Sheng, "Representations
   and cohomologies of relative Rota-Baxter Lie algebras and applications", arXiv:2108.08294,
   https://arxiv.org/abs/2108.08294, DOI: https://doi.org/10.1016/j.jalgebra.2022.03.027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08294.Defs
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Cochains, Differentials, and Chevalley--Eilenberg Embedding

This module formalizes the cochain modules and coboundary operators (`deltaLieRep`, `dRelRBOp`,
`hMap`) for a relative Rota--Baxter Lie algebra `(g, V, T)` with coefficients in a representation
`(tau : W →ₗ[R] h, mu)` over any commutative ring `R`, and establishes `δ ∘ δ = 0`, `∂ ∘ ∂ = 0`,
and `∂ ∘ h_T + h_T ∘ δ = 0` via Chevalley--Eilenberg embeddings.

## Main declarations

* `Papers.arxiv_2108_08294.lieRepCochain`, `Papers.arxiv_2108_08294.relRBOpCochain`,
  `Papers.arxiv_2108_08294.relRBCochain`, `Papers.arxiv_2108_08294.relRBAdjCochain`,
  `Papers.arxiv_2108_08294.relRBCochainOneEquiv`: graded cochain modules and degree-1 equiv.
* `Papers.arxiv_2108_08294.deltaLieRep`, `Papers.arxiv_2108_08294.deltaLieRep_zero`,
  `Papers.arxiv_2108_08294.deltaLieRep_one_apply`,
  `Papers.arxiv_2108_08294.deltaLieRep_succ_fst`,
  `Papers.arxiv_2108_08294.deltaLieRep_succ_snd_apply`: differential `δ`.
* `Papers.arxiv_2108_08294.dRelRBOp`, `Papers.arxiv_2108_08294.dRelRBOp_zero`,
  `Papers.arxiv_2108_08294.dRelRBOp_one`, `Papers.arxiv_2108_08294.dRelRBOp_succ_apply`:
  relative Rota--Baxter operator differential `∂`.
* `Papers.arxiv_2108_08294.hMap`, `Papers.arxiv_2108_08294.hMap_zero`,
  `Papers.arxiv_2108_08294.hMap_one_apply`, `Papers.arxiv_2108_08294.hMap_succ_apply`:
  connecting homomorphism `h_T`.
* `Papers.arxiv_2108_08294.deltaLieRep_d`,
  `Papers.arxiv_2108_08294.deltaLieRep_comp_deltaLieRep`,
  `Papers.arxiv_2108_08294.dRelRBOp_d`, `Papers.arxiv_2108_08294.dRelRBOp_comp_dRelRBOp`,
  `Papers.arxiv_2108_08294.dRelRBOp_hMap_add_hMap_deltaLieRep`: squared-differential vanishing
  and anticommutativity theorems.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 3, lines 622--738):
* Equations (623--627, 662--665): `lieRepCochain`, `relRBOpCochain`, `relRBCochain`,
  `relRBAdjCochain`, `relRBCochainOneEquiv`.
* Equations (682--687, 724--725): `deltaLieRep`, `deltaLieRep_one_apply`, `deltaLieRep_succ_fst`,
  `deltaLieRep_succ_snd_apply`.
* Equations (690--693): `dRelRBOp`, `dRelRBOp_succ_apply`.
* Equations (698--699, 726): `hMap`, `hMap_one_apply`, `hMap_succ_apply`.
* Theorem 3.1 / Theorem 3.2 (``, lines 705--711): `deltaLieRep_d`,
  `dRelRBOp_d`, `dRelRBOp_hMap_add_hMap_deltaLieRep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

open LieAlgebra

/-! ### 1. Cochain Graded Modules -/

section Cochains

section CochainDefs

variable (R g V h W : Type*) [CommSemiring R] [AddCommMonoid g] [Module R g]
  [AddCommMonoid V] [Module R V] [AddCommMonoid h] [Module R h] [AddCommMonoid W] [Module R W]

/-- Degree-`n` cochains for `(g, V)` with values in `(h, W)`: `0` in degree `0`,
`(g →ₗ[R] h) × (V →ₗ[R] W)` in degree `1`, and
`(g [⋀^Fin (n + 2)]→ₗ[R] h) × (g [⋀^Fin (n + 1)]→ₗ[R] (V →ₗ[R] W))` in degree `n + 2`. -/
abbrev lieRepCochain : ℕ → Type _
  | 0 => Fin 0 → ((g →ₗ[R] h) × (V →ₗ[R] W))
  | 1 => (g →ₗ[R] h) × (V →ₗ[R] W)
  | n + 2 => (g [⋀^Fin (n + 2)]→ₗ[R] h) × (g [⋀^Fin (n + 1)]→ₗ[R] (V →ₗ[R] W))

/-- Degree-`n` cochains for the relative Rota--Baxter operator component: `0` in degrees `0` and
`1`, and `V [⋀^Fin (n + 1)]→ₗ[R] h` in degree `n + 2`. -/
abbrev relRBOpCochain : ℕ → Type _
  | 0 => Fin 0 → (V →ₗ[R] h)
  | 1 => Fin 0 → (V →ₗ[R] h)
  | n + 2 => V [⋀^Fin (n + 1)]→ₗ[R] h

/-- Degree-`n` cochains of a relative Rota--Baxter Lie algebra `(g, V, T)` with coefficients in a
representation `(tau : W →ₗ[R] h, mu)`. -/
abbrev relRBCochain (n : ℕ) : Type _ :=
  lieRepCochain R g V h W n × relRBOpCochain R V h n

/-- Degree-`n` cochains of `(g, V, T)` with coefficients in the adjoint representation. -/
abbrev relRBAdjCochain (n : ℕ) : Type _ :=
  relRBCochain R g V g V n

end CochainDefs

section CochainInstances

variable (R g V h W : Type*) [CommSemiring R] [AddCommMonoid g] [Module R g]
  [AddCommMonoid V] [Module R V] [AddCommGroup h] [Module R h] [AddCommGroup W] [Module R W]

/-- Additive commutative group structure on `lieRepCochain R g V h W n`. -/
instance (priority := 100) instAddCommGroupLieRepCochain :
    ∀ n : ℕ, AddCommGroup (lieRepCochain R g V h W n)
  | 0 => Pi.addCommGroup
  | 1 => inferInstanceAs (AddCommGroup ((g →ₗ[R] h) × (V →ₗ[R] W)))
  | _ + 2 => inferInstanceAs (AddCommGroup (_ × _))

/-- `R`-module structure on `lieRepCochain R g V h W n`. -/
instance (priority := 100) instModuleLieRepCochain :
    ∀ n : ℕ, Module R (lieRepCochain R g V h W n)
  | 0 => Pi.module _ _ _
  | 1 => inferInstanceAs (Module R ((g →ₗ[R] h) × (V →ₗ[R] W)))
  | _ + 2 => inferInstanceAs (Module R (_ × _))

/-- Additive commutative group structure on `relRBOpCochain R V h n`. -/
instance (priority := 100) instAddCommGroupRelRBOpCochain :
    ∀ n : ℕ, AddCommGroup (relRBOpCochain R V h n)
  | 0 => Pi.addCommGroup
  | 1 => Pi.addCommGroup
  | _ + 2 => AlternatingMap.instAddCommGroup

/-- `R`-module structure on `relRBOpCochain R V h n`. -/
instance (priority := 100) instModuleRelRBOpCochain :
    ∀ n : ℕ, Module R (relRBOpCochain R V h n)
  | 0 => Pi.module _ _ _
  | 1 => Pi.module _ _ _
  | _ + 2 => AlternatingMap.instModule

/-- Canonical `R`-linear equivalence identifying degree-`1` relative Rota--Baxter cochains with
`(g →ₗ[R] h) × (V →ₗ[R] W)`. -/
def relRBCochainOneEquiv : relRBCochain R g V h W 1 ≃ₗ[R] (g →ₗ[R] h) × (V →ₗ[R] W) where
  toFun p := p.1
  invFun f := (f, 0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `relRBCochainOneEquiv`. -/
theorem relRBCochainOneEquiv_apply (p : relRBCochain R g V h W 1) :
    relRBCochainOneEquiv R g V h W p = p.1 := by rfl

/-- Inverse evaluation of `relRBCochainOneEquiv`. -/
theorem relRBCochainOneEquiv_symm_apply (f : (g →ₗ[R] h) × (V →ₗ[R] W)) :
    (relRBCochainOneEquiv R g V h W).symm f = (f, 0) := by rfl

end CochainInstances

end Cochains

/-! ### 2. Differentials `δ`, `∂`, and `h_T` -/

section Differentials

section DeltaDef

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]

private def constZeroLM {M : Type*} [AddCommGroup M] [Module R M] :
    M →ₗ[R] g [⋀^Fin 0]→ₗ[R] M where
  toFun m := AlternatingMap.constOfIsEmpty R g (Fin 0) m
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] private theorem constZeroLM_apply {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) (v : Fin 0 → g) : constZeroLM (R := R) (g := g) m v = m := rfl

variable (mu : V →ₗ[R] h →ₗ[R] W)

private def deltaLieRepOne : lieRepCochain R g V h W 1 →ₗ[R] lieRepCochain R g V h W 2 where
  toFun f :=
    (TauCeti.LieModule.Cohomology.d R g h 1
      ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1),
      TauCeti.LieModule.Cohomology.d R g (V →ₗ[R] W) 0 (constZeroLM f.2) -
        mu.flip.compAlternatingMap
          ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1))
  map_add' _ _ := Prod.ext (by simp) (by ext x v; simp [add_apply, LinearMap.add_apply]; abel)
  map_smul' _ _ := Prod.ext (by simp)
    (by ext x v; simp [smul_apply, LinearMap.smul_apply, smul_sub])

private def deltaLieRepSucc (n : ℕ) :
    lieRepCochain R g V h W (n + 2) →ₗ[R] lieRepCochain R g V h W (n + 3) where
  toFun f :=
    (TauCeti.LieModule.Cohomology.d R g h (n + 2) f.1,
      TauCeti.LieModule.Cohomology.d R g (V →ₗ[R] W) (n + 1) f.2 +
        (-1 : ℤ) ^ (n + 2) • mu.flip.compAlternatingMap f.1)
  map_add' _ _ := Prod.ext (by simp)
    (by ext x v; simp [add_apply, smul_apply, LinearMap.add_apply, LinearMap.smul_apply]; abel)
  map_smul' r _ := Prod.ext (by simp)
    (by
      ext x v
      simp [smul_apply, LinearMap.smul_apply, smul_add, smul_comm ((-1 : ℤ) ^ (n + 2)) r])

/-- The differential `δ : lieRepCochain R g V h W n →ₗ[R] lieRepCochain R g V h W (n + 1)`
on the Lie-algebra-and-representation part of the cochain complex. -/
def deltaLieRep : (n : ℕ) → lieRepCochain R g V h W n →ₗ[R] lieRepCochain R g V h W (n + 1)
  | 0 => 0
  | 1 => deltaLieRepOne mu
  | n + 2 => deltaLieRepSucc mu n

/-- In degree `0`, `deltaLieRep` vanishes identically. -/
@[simp] theorem deltaLieRep_zero : deltaLieRep (g := g) mu 0 = 0 := by rfl

/-- First component of `deltaLieRep mu 1 f`. -/
theorem deltaLieRep_one_fst (f : lieRepCochain R g V h W 1) :
    (deltaLieRep mu 1 f).1 =
      TauCeti.LieModule.Cohomology.d R g h 1
        ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1) := by rfl

/-- Pointwise formula for the second component of `deltaLieRep mu 1 f`. -/
theorem deltaLieRep_one_snd_apply (f : lieRepCochain R g V h W 1) (x : Fin 1 → g) (v : V) :
    (deltaLieRep mu 1 f).2 x v = -mu v (f.1 (x 0)) + ⁅x 0, f.2 v⁆ - f.2 ⁅x 0, v⁆ := by
  have h0 : (deltaLieRep mu 1 f).2 x v =
      (TauCeti.LieModule.Cohomology.d R g (V →ₗ[R] W) 0 (constZeroLM f.2) x -
        mu.flip ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1 x)) v := by rfl
  rw [h0, LinearMap.sub_apply, TauCeti.LieModule.Cohomology.d_zero_apply,
    TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply, LieHom.lie_apply,
    LinearMap.flip_apply, constZeroLM_apply]
  abel

/-- Explicit characterization of `deltaLieRep mu 1 f`. -/
theorem deltaLieRep_one_apply (f : lieRepCochain R g V h W 1) :
    (deltaLieRep mu 1 f).1 =
        TauCeti.LieModule.Cohomology.d R g h 1
          ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1) ∧
      ∀ (x : g) (v : V), (deltaLieRep mu 1 f).2 ![x] v =
        -mu v (f.1 x) + ⁅x, f.2 v⁆ - f.2 ⁅x, v⁆ :=
  ⟨deltaLieRep_one_fst mu f, fun x v ↦ deltaLieRep_one_snd_apply mu f ![x] v⟩

/-- First component of `deltaLieRep mu (n + 2) f`. -/
theorem deltaLieRep_succ_fst {n : ℕ} (f : lieRepCochain R g V h W (n + 2)) :
    (deltaLieRep mu (n + 2) f).1 = TauCeti.LieModule.Cohomology.d R g h (n + 2) f.1 := by rfl

/-- Pointwise formula for the second component of `deltaLieRep mu (n + 2) f`. -/
theorem deltaLieRep_succ_snd_apply {n : ℕ} (f : lieRepCochain R g V h W (n + 2))
    (x : Fin (n + 2) → g) (v : V) :
    (deltaLieRep mu (n + 2) f).2 x v =
      (∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        f.2 (Matrix.vecCons ⁅x i.castSucc, x j.succ⁆
          (j.removeNth (i.castSucc.removeNth x))) v) -
        (-1 : ℤ) ^ (n + 1) • mu v (f.1 x) +
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (⁅x i, f.2 (i.removeNth x) v⁆ - f.2 (i.removeNth x) ⁅x i, v⁆) := by
  have h0 : (deltaLieRep mu (n + 2) f).2 x v =
      (TauCeti.LieModule.Cohomology.d R g (V →ₗ[R] W) (n + 1) f.2 x +
        (-1 : ℤ) ^ (n + 2) • mu.flip (f.1 x)) v := by rfl
  rw [h0, LinearMap.add_apply, TauCeti.LieModule.Cohomology.d_succ_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LieHom.lie_apply, pow_succ, mul_neg_one,
    neg_smul, LinearMap.neg_apply]
  abel

end DeltaDef

section HMapDef

variable {R g V h W : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private def evalVLM (u : V) : (V →ₗ[R] W) →ₗ[R] W :=
  ⟨⟨fun φ ↦ φ u, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] private theorem evalVLM_apply (u : V) (φ : V →ₗ[R] W) : evalVLM u φ = φ u := rfl

private def ofOneLM (φ : V →ₗ[R] h) : V [⋀^Fin 1]→ₗ[R] h where
  toFun v := φ (v 0)
  map_update_add' := fun {inst} v i a b ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 1)
    rw [Fin.eq_zero i]; simp [map_add]
  map_update_smul' := fun {inst} v i r a ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 1)
    rw [Fin.eq_zero i]; simp [map_smul]
  map_eq_zero_of_eq' _ i j _ hij := absurd (Subsingleton.elim i j) hij

@[simp] private theorem ofOneLM_apply (φ : V →ₗ[R] h) (v : Fin 1 → V) :
    ofOneLM φ v = φ (v 0) := rfl

variable (T : V →ₗ[R] g) (tau : W →ₗ[R] h)

private def hTauFamily {n : ℕ} (f_W : g [⋀^Fin (n + 1)]→ₗ[R] (V →ₗ[R] W)) :
    V →ₗ[R] V [⋀^Fin (n + 1)]→ₗ[R] h where
  toFun u := (tau ∘ₗ evalVLM u).compAlternatingMap (f_W.compLinearMap T)
  map_add' _ _ := by ext v; simp [map_add]
  map_smul' _ _ := by ext v; simp [map_smul]

@[simp] private theorem hTauFamily_apply {n : ℕ} (f_W : g [⋀^Fin (n + 1)]→ₗ[R] (V →ₗ[R] W))
    (u : V) (v : Fin (n + 1) → V) : hTauFamily T tau f_W u v = tau (f_W (T ∘ v) u) := rfl

private def hMapOne : lieRepCochain R g V h W 1 →ₗ[R] relRBOpCochain R V h 2 where
  toFun f := ofOneLM (tau ∘ₗ f.2 - f.1 ∘ₗ T)
  map_add' _ _ := by ext v; simp; abel
  map_smul' _ _ := by ext v; simp [smul_sub]

private def hMapSucc (n : ℕ) :
    lieRepCochain R g V h W (n + 2) →ₗ[R] relRBOpCochain R V h (n + 3) where
  toFun f := (-1 : ℤ) ^ (n + 2) • f.1.compLinearMap T +
    AlternatingMap.alternatizeUncurryFin (hTauFamily T tau f.2)
  map_add' _ _ := by
    ext v
    simp only [add_apply, smul_apply, AlternatingMap.compLinearMap_apply,
      AlternatingMap.alternatizeUncurryFin_apply, hTauFamily_apply, Prod.fst_add, Prod.snd_add,
      LinearMap.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r _ := by
    ext v
    simp only [add_apply, smul_apply, AlternatingMap.compLinearMap_apply,
      AlternatingMap.alternatizeUncurryFin_apply, hTauFamily_apply, Prod.smul_fst, Prod.smul_snd,
      LinearMap.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, smul_add,
      smul_comm ((-1 : ℤ) ^ _) r]

/-- The connecting map `h_T : lieRepCochain R g V h W n →ₗ[R] relRBOpCochain R V h (n + 1)`. -/
def hMap : (n : ℕ) → lieRepCochain R g V h W n →ₗ[R] relRBOpCochain R V h (n + 1)
  | 0 => 0
  | 1 => hMapOne T tau
  | n + 2 => hMapSucc T tau n

/-- In degree `0`, `hMap` vanishes identically. -/
@[simp] theorem hMap_zero : hMap (W := W) T tau 0 = 0 := by rfl

/-- Explicit formula for `hMap` in degree `1`. -/
theorem hMap_one_apply (f : lieRepCochain R g V h W 1) (v : Fin 1 → V) :
    hMap T tau 1 f v = -f.1 (T (v 0)) + tau (f.2 (v 0)) := by
  have h0 : hMap T tau 1 f v = (tau ∘ₗ f.2 - f.1 ∘ₗ T) (v 0) := by rfl
  rw [h0]; simp; abel

/-- Explicit formula for `hMap` in degrees `n + 2`. -/
theorem hMap_succ_apply {n : ℕ} (f : lieRepCochain R g V h W (n + 2)) (v : Fin (n + 2) → V) :
    hMap T tau (n + 2) f v =
      (-1 : ℤ) ^ (n + 2) • f.1 (T ∘ v) +
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • tau (f.2 (T ∘ i.removeNth v) (v i)) := by
  have h0 : hMap T tau (n + 2) f v = ((-1 : ℤ) ^ (n + 2) • f.1.compLinearMap T +
      AlternatingMap.alternatizeUncurryFin (hTauFamily T tau f.2)) v := by rfl
  rw [h0, add_apply, smul_apply, AlternatingMap.compLinearMap_apply,
    AlternatingMap.alternatizeUncurryFin_apply]
  rfl

end HMapDef

section SubAdjAndDRelRBOp

attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra

@[ext]
private structure SubAdjTargetMod {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (_T : V →ₗ[R] g) (_tau : W →ₗ[R] h) (_mu : V →ₗ[R] h →ₗ[R] W) where
  val : h

namespace SubAdjTargetMod

section Ops

variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}

private def toEquiv : SubAdjTargetMod T tau mu ≃ h := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance : AddCommGroup (SubAdjTargetMod T tau mu) := toEquiv.addCommGroup
private instance : Module R (SubAdjTargetMod T tau mu) :=
  { toEquiv with map_add' := fun _ _ ↦ rfl : SubAdjTargetMod T tau mu ≃+ h }.module R

@[simp] private theorem zero_val : (0 : SubAdjTargetMod T tau mu).val = 0 := rfl
@[simp] private theorem add_val (a b : SubAdjTargetMod T tau mu) : (a + b).val = a.val + b.val :=
  rfl
@[simp] private theorem zsmul_val (z : ℤ) (a : SubAdjTargetMod T tau mu) :
    (z • a).val = z • a.val := rfl
@[simp] private theorem smul_val (r : R) (a : SubAdjTargetMod T tau mu) :
    (r • a).val = r • a.val := rfl
@[simp] private theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → SubAdjTargetMod T tau mu) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical induction s using Finset.induction <;> simp [*]

private def ofH : h ≃ₗ[R] SubAdjTargetMod T tau mu where
  toFun := mk; invFun := val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private instance [LieRingModule g h] : Bracket (RelRBPreLie T) (SubAdjTargetMod T tau mu) where
  bracket u α := ⟨⁅T ((RelRBPreLie.ofRelRB T).symm u), α.val⁆ -
    tau (mu ((RelRBPreLie.ofRelRB T).symm u) α.val)⟩

@[simp] private theorem lie_val [LieRingModule g h] (u : RelRBPreLie T)
    (α : SubAdjTargetMod T tau mu) :
    ⁅u, α⁆.val = ⁅T ((RelRBPreLie.ofRelRB T).symm u), α.val⁆ -
      tau (mu ((RelRBPreLie.ofRelRB T).symm u) α.val) := rfl

end Ops

section LieAction

variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}

private instance [hT : IsRelRotaBaxterOp T] [hrep : IsRelRotaBaxterRep T tau mu] :
    LieRingModule (RelRBPreLie T) (SubAdjTargetMod T tau mu) where
  add_lie _ _ _ := by ext; simp [add_lie, map_add]; abel
  lie_add _ _ _ := by ext; simp [lie_add, map_add]; abel
  leibniz_lie u v α := by
    ext
    simp only [lie_val, RelRBPreLie.symm_lie, add_val, map_sub, lie_sub, sub_lie,
      LinearMap.sub_apply]
    generalize (RelRBPreLie.ofRelRB T).symm u = u'
    generalize (RelRBPreLie.ofRelRB T).symm v = v'
    have hjac := _root_.leibniz_lie (T u') (T v') α.val
    have hTsub : ⁅T ⁅T u', v'⁆, α.val⁆ - ⁅T ⁅T v', u'⁆, α.val⁆ = ⁅⁅T u', T v'⁆, α.val⁆ := by
      rw [← sub_lie, ← map_sub, ← hT.map_lie_relRB u' v']
    rw [hTsub, hrep.map_lie_tau u', hrep.map_lie_tau v', hrep.map_lie_mu (T u'),
      hrep.map_lie_mu (T v'), map_sub, map_sub, hjac]
    abel

private instance [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    LieModule R (RelRBPreLie T) (SubAdjTargetMod T tau mu) where
  smul_lie _ _ _ := by ext; simp [smul_lie, smul_sub]
  lie_smul _ _ _ := by ext; simp [lie_smul, smul_sub]

end LieAction

end SubAdjTargetMod

private def toSubAdjCochain {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) {k : ℕ} :
    (V [⋀^Fin k]→ₗ[R] h) ≃ₗ[R] ((RelRBPreLie T) [⋀^Fin k]→ₗ[R] SubAdjTargetMod T tau mu) where
  toFun θ := (SubAdjTargetMod.ofH (T := T) (tau := tau) (mu := mu)).toLinearMap.compAlternatingMap
    (θ.compLinearMap (RelRBPreLie.ofRelRBLinearEquiv T).symm.toLinearMap)
  invFun θ :=
    (SubAdjTargetMod.ofH (T := T) (tau := tau) (mu := mu)).symm.toLinearMap.compAlternatingMap
      (θ.compLinearMap (RelRBPreLie.ofRelRBLinearEquiv T).toLinearMap)
  left_inv _ := by ext v; simp
  right_inv _ := by ext v; simp
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

@[simp]
private theorem toSubAdjCochain_val {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) {k : ℕ}
    (θ : V [⋀^Fin k]→ₗ[R] h) (v : Fin k → RelRBPreLie T) :
    (toSubAdjCochain T tau mu θ v).val = θ ((RelRBPreLie.ofRelRB T).symm ∘ v) := by
  have h : (toSubAdjCochain T tau mu θ v).val =
      θ ((RelRBPreLie.ofRelRBLinearEquiv T).symm ∘ v) := by rfl
  rw [h]; congr 1; funext i; exact RelRBPreLie.ofRelRBLinearEquiv_symm_apply _

section DRBOpDef

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- The relative Rota--Baxter operator differential
`∂ : relRBOpCochain R V h n →ₗ[R] relRBOpCochain R V h (n + 1)`, defined in degrees `n + 2` as
the Chevalley--Eilenberg differential of `RelRBPreLie T` acting on `h`. -/
def dRelRBOp : (n : ℕ) → relRBOpCochain R V h n →ₗ[R] relRBOpCochain R V h (n + 1)
  | 0 => 0
  | 1 => 0
  | n + 2 => (toSubAdjCochain T tau mu).symm.toLinearMap.comp
      ((TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu) (n + 1)).comp
        (toSubAdjCochain T tau mu).toLinearMap)

/-- In degree `0`, `dRelRBOp` vanishes identically. -/
@[simp] theorem dRelRBOp_zero : dRelRBOp T tau mu 0 = 0 := by rfl

/-- In degree `1`, `dRelRBOp` vanishes identically. -/
@[simp] theorem dRelRBOp_one : dRelRBOp T tau mu 1 = 0 := by rfl

/-- Explicit formula for `dRelRBOp` in degrees `n + 2`. -/
theorem dRelRBOp_succ_apply {n : ℕ} (θ : relRBOpCochain R V h (n + 2)) (v : Fin (n + 2) → V) :
    dRelRBOp T tau mu (n + 2) θ v =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (⁅T (v i), θ (i.removeNth v)⁆ - tau (mu (v i) (θ (i.removeNth v))))) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          θ (Matrix.vecCons (⁅T (v i.castSucc), v j.succ⁆ - ⁅T (v j.succ), v i.castSucc⁆)
            (j.removeNth (i.castSucc.removeNth v))) := by
  have h0 : dRelRBOp T tau mu (n + 2) θ v =
      (TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu) (n + 1)
        (toSubAdjCochain T tau mu θ) (RelRBPreLie.ofRelRBLinearEquiv T ∘ v)).val := by rfl
  rw [h0, TauCeti.LieModule.Cohomology.d_succ_apply, SubAdjTargetMod.add_val]
  simp_rw [SubAdjTargetMod.sum_val]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SubAdjTargetMod.zsmul_val, SubAdjTargetMod.lie_val, toSubAdjCochain_val]
    have hrem : (RelRBPreLie.ofRelRB T).symm ∘
        i.removeNth (RelRBPreLie.ofRelRBLinearEquiv T ∘ v) = i.removeNth v := by
      funext k; simp [Fin.removeNth_apply, RelRBPreLie.ofRelRBLinearEquiv_apply]
    rw [hrem]; simp [RelRBPreLie.ofRelRBLinearEquiv_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SubAdjTargetMod.zsmul_val, toSubAdjCochain_val]
    congr 2; funext r
    cases r using Fin.cases <;> simp [Fin.removeNth_apply, RelRBPreLie.ofRelRBLinearEquiv_apply]

/-- The differential `∂` on relative Rota--Baxter operator cochains squares to zero. -/
theorem dRelRBOp_d (n : ℕ) (θ : relRBOpCochain R V h n) :
    dRelRBOp T tau mu (n + 1) (dRelRBOp T tau mu n θ) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      have h0 : dRelRBOp T tau mu (m + 3) (dRelRBOp T tau mu (m + 2) θ) =
          (toSubAdjCochain T tau mu).symm
            (TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu) (m + 2)
              (toSubAdjCochain T tau mu ((toSubAdjCochain T tau mu).symm
                (TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu)
                  (m + 1) (toSubAdjCochain T tau mu θ))))) := by rfl
      rw [h0, LinearEquiv.apply_symm_apply, TauCeti.LieModule.Cohomology.d_d, map_zero]

/-- Composition form of `dRelRBOp_d`: `∂^{n+1} ∘ₗ ∂^n = 0`. -/
theorem dRelRBOp_comp_dRelRBOp (n : ℕ) :
    (dRelRBOp T tau mu (n + 1)).comp (dRelRBOp T tau mu n) = 0 :=
  LinearMap.ext (dRelRBOp_d T tau mu n)

end DRBOpDef

end SubAdjAndDRelRBOp

end Differentials

/-! ### 3. Semidirect Chevalley--Eilenberg Embedding and Anticommutativity -/

section CEEmbedding

@[ext]
private structure SemidirectRepMod {R g V : Type*} (h W : Type*) [CommRing R] [LieRing g]
    [LieAlgebra R g] [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (mu : V →ₗ[R] h →ₗ[R] W)
    (_hmu : ∀ (x : g) (u : V) (α : h), mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆) where
  fst : h
  snd : W

namespace SemidirectRepMod

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  {mu : V →ₗ[R] h →ₗ[R] W}
  {hmu : ∀ (x : g) (u : V) (α : h), mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆}

private def toProd : SemidirectRepMod h W mu hmu ≃ h × W :=
  ⟨fun m ↦ (m.fst, m.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : AddCommGroup (SemidirectRepMod h W mu hmu) := toProd.addCommGroup
private instance : Module R (SemidirectRepMod h W mu hmu) :=
  { toProd with map_add' _ _ := rfl : SemidirectRepMod h W mu hmu ≃+ h × W }.module R
private instance : Bracket (SemidirectLie g V) (SemidirectRepMod h W mu hmu) :=
  ⟨fun z m ↦ ⟨⁅z.fst, m.fst⁆, ⁅z.fst, m.snd⁆ + mu z.snd m.fst⟩⟩

@[simp] private theorem zero_fst : (0 : SemidirectRepMod h W mu hmu).fst = 0 := rfl
@[simp] private theorem zero_snd : (0 : SemidirectRepMod h W mu hmu).snd = 0 := rfl
@[simp] private theorem add_fst (a b : SemidirectRepMod h W mu hmu) :
    (a + b).fst = a.fst + b.fst := rfl
@[simp] private theorem add_snd (a b : SemidirectRepMod h W mu hmu) :
    (a + b).snd = a.snd + b.snd := rfl
@[simp] private theorem sub_fst (a b : SemidirectRepMod h W mu hmu) :
    (a - b).fst = a.fst - b.fst := rfl
@[simp] private theorem sub_snd (a b : SemidirectRepMod h W mu hmu) :
    (a - b).snd = a.snd - b.snd := rfl
@[simp] private theorem neg_fst (a : SemidirectRepMod h W mu hmu) : (-a).fst = -a.fst := rfl
@[simp] private theorem neg_snd (a : SemidirectRepMod h W mu hmu) : (-a).snd = -a.snd := rfl
@[simp] private theorem zsmul_fst (z : ℤ) (m : SemidirectRepMod h W mu hmu) :
    (z • m).fst = z • m.fst := rfl
@[simp] private theorem zsmul_snd (z : ℤ) (m : SemidirectRepMod h W mu hmu) :
    (z • m).snd = z • m.snd := rfl
@[simp] private theorem smul_fst (r : R) (m : SemidirectRepMod h W mu hmu) :
    (r • m).fst = r • m.fst := rfl
@[simp] private theorem smul_snd (r : R) (m : SemidirectRepMod h W mu hmu) :
    (r • m).snd = r • m.snd := rfl
@[simp] private theorem lie_fst (z : SemidirectLie g V) (m : SemidirectRepMod h W mu hmu) :
    ⁅z, m⁆.fst = ⁅z.fst, m.fst⁆ := rfl
@[simp] private theorem lie_snd (z : SemidirectLie g V) (m : SemidirectRepMod h W mu hmu) :
    ⁅z, m⁆.snd = ⁅z.fst, m.snd⁆ + mu z.snd m.fst := rfl

private instance : LieRingModule (SemidirectLie g V) (SemidirectRepMod h W mu hmu) where
  add_lie _ _ _ := by ext <;> simp [add_lie, map_add]; abel
  lie_add _ _ _ := by ext <;> simp [lie_add, map_add]; abel
  leibniz_lie z₁ z₂ m := by
    ext
    · exact _root_.leibniz_lie _ _ _
    · have h1 := _root_.leibniz_lie z₁.fst z₂.fst m.snd
      have h2 := hmu z₁.fst z₂.snd m.fst
      have h3 := hmu z₂.fst z₁.snd m.fst
      simp only [lie_snd, lie_fst, SemidirectLie.lie_fst, SemidirectLie.lie_snd, add_snd,
        lie_add, map_sub, LinearMap.sub_apply, h1, h2, h3]; abel

private instance : LieModule R (SemidirectLie g V) (SemidirectRepMod h W mu hmu) where
  smul_lie _ _ _ := by ext <;> simp [smul_lie, smul_add]
  lie_smul _ _ _ := by ext <;> simp [lie_smul, smul_add]

@[simp] private theorem sum_fst {ι : Type*} (s : Finset ι)
    (f : ι → SemidirectRepMod h W mu hmu) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical induction s using Finset.induction <;> simp [*]

@[simp] private theorem sum_snd {ι : Type*} (s : Finset ι)
    (f : ι → SemidirectRepMod h W mu hmu) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical induction s using Finset.induction <;> simp [*]

end SemidirectRepMod

private lemma neg_one_pow_mul_eq_sub {n : ℕ} (k : Fin (n + 1)) :
    (-1 : ℤ) ^ n * (-1 : ℤ) ^ (k : ℕ) = (-1 : ℤ) ^ (n - (k : ℕ)) := by
  have hk : (k : ℕ) ≤ n := Fin.is_le k
  rw [← pow_add, show n + (k : ℕ) = (n - (k : ℕ)) + 2 * (k : ℕ) by omega, pow_add, pow_mul]; simp

private theorem semidirectLie_fst_comp_update {g V ι : Type*} [DecidableEq ι]
    (z : ι → SemidirectLie g V) (i : ι) (x : SemidirectLie g V) :
    SemidirectLie.fst ∘ Function.update z i x =
      Function.update (SemidirectLie.fst ∘ z) i x.fst := by
  ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]

private lemma removeNth_succ_vecCons {α : Type*} {n : ℕ} (j : Fin (n + 1)) (x : α)
    (u : Fin (n + 1) → α) :
    j.succ.removeNth (Matrix.vecCons x u) = Matrix.vecCons x (j.removeNth u) := by
  funext k; cases k using Fin.cases <;> simp [Fin.removeNth_apply, Matrix.vecCons]

section PsiEmbedding

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]

section PsiHelpers

variable (mu : V →ₗ[R] h →ₗ[R] W)
  (hmu : ∀ (x : g) (u : V) (α : h), mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆)

private def psiTerm {n : ℕ} (k : Fin (n + 1)) (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ SemidirectLie g V) W where
  toFun z := f_W (k.removeNth (SemidirectLie.fst ∘ z)) (z k).snd
  map_update_add' := fun {inst} z i x y ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
    rcases eq_or_ne i k with rfl | hik
    · simp [semidirectLie_fst_comp_update, Fin.removeNth_update]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp [semidirectLie_fst_comp_update, Fin.removeNth_update_succAbove]
  map_update_smul' := fun {inst} z i r x ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
    rcases eq_or_ne i k with rfl | hik
    · simp [semidirectLie_fst_comp_update, Fin.removeNth_update]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp [semidirectLie_fst_comp_update, Fin.removeNth_update_succAbove]

private def toSemidirectRepModLM : h × W →ₗ[R] SemidirectRepMod h W mu hmu :=
  ⟨⟨fun p ↦ ⟨p.1, p.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def psiAlt {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) :
    (SemidirectLie g V) [⋀^Fin (n + 1)]→ₗ[R] SemidirectRepMod h W mu hmu where
  toMultilinearMap := (toSemidirectRepModLM mu hmu).compMultilinearMap
    ((f_h.toMultilinearMap.compLinearMap fun _ ↦ (SemidirectLie.proj R).toLinearMap).prod
      (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • psiTerm k f_W))
  map_eq_zero_of_eq' z i j hv hij := by
    have ha : (SemidirectLie.fst ∘ z) i = (SemidirectLie.fst ∘ z) j :=
      congrArg SemidirectLie.fst hv
    have hb : (z i).snd = (z j).snd := congrArg SemidirectLie.snd hv
    ext
    · change f_h (fun k ↦ SemidirectLie.proj R (z k)) = 0
      simp_rw [SemidirectLie.proj_apply]
      exact f_h.map_eq_zero_of_eq (SemidirectLie.fst ∘ z) ha hij
    · change (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • psiTerm k f_W) z = 0
      simp only [sum_apply, smul_apply, psiTerm]
      calc ∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) •
              f_W (k.removeNth (SemidirectLie.fst ∘ z)) (z k).snd
        _ = (-1 : ℤ) ^ (n - (i : ℕ)) • f_W (i.removeNth (SemidirectLie.fst ∘ z)) (z i).snd +
              (-1 : ℤ) ^ (n - (j : ℕ)) •
                f_W (j.removeNth (SemidirectLie.fst ∘ z)) (z j).snd := by
            refine Fintype.sum_eq_add _ _ hij fun k ⟨hki, hkj⟩ ↦ ?_
            obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hki.symm
            obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkj.symm
            have heq' : k.removeNth (SemidirectLie.fst ∘ z) i' =
                k.removeNth (SemidirectLie.fst ∘ z) j' := by
              simp only [Fin.removeNth_apply, hi', hj']; exact ha
            rw [f_W.map_eq_zero_of_eq _ heq' (fun h ↦ hij (hi'.symm.trans (h ▸ hj'))),
              LinearMap.zero_apply, smul_zero]
        _ = (-1 : ℤ) ^ n •
              ((-1 : ℤ) ^ (i : ℕ) • ((evalVLM (z i).snd).compAlternatingMap f_W)
                (i.removeNth (SemidirectLie.fst ∘ z)) +
              (-1 : ℤ) ^ (j : ℕ) • ((evalVLM (z i).snd).compAlternatingMap f_W)
                (j.removeNth (SemidirectLie.fst ∘ z))) := by
            simp only [← neg_one_pow_mul_eq_sub, ← smul_smul, smul_add, hb,
              LinearMap.compAlternatingMap_apply, evalVLM_apply]
        _ = 0 := by
            rw [AlternatingMap.neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq _ ha hij,
              smul_zero]

private theorem psiAlt_fst {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) (z : Fin (n + 1) → SemidirectLie g V) :
    (psiAlt mu hmu f_h f_W z).fst = f_h (SemidirectLie.fst ∘ z) := by
  change f_h (fun k ↦ SemidirectLie.proj R (z k)) = _
  simp [SemidirectLie.proj_apply]; rfl

private theorem psiAlt_snd {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) (z : Fin (n + 1) → SemidirectLie g V) :
    (psiAlt mu hmu f_h f_W z).snd =
      ∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) •
        f_W (k.removeNth (SemidirectLie.fst ∘ z)) (z k).snd := by
  change (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • psiTerm k f_W) z = _
  simp [psiTerm]

private lemma psiAlt_curryLeft_zero_fst {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) (u : V) (z : Fin n → SemidirectLie g V) :
    ((psiAlt mu hmu f_h f_W).curryLeft ⟨0, u⟩ z).fst = 0 := by
  rw [AlternatingMap.curryLeft_apply_apply, psiAlt_fst]
  exact f_h.map_coord_zero 0 rfl

private lemma psiAlt_curryLeft_zero_snd {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) (u : V) (z : Fin n → SemidirectLie g V) :
    ((psiAlt mu hmu f_h f_W).curryLeft ⟨0, u⟩ z).snd =
      (-1 : ℤ) ^ n • f_W (SemidirectLie.fst ∘ z) u := by
  rw [AlternatingMap.curryLeft_apply_apply, psiAlt_snd, Fin.sum_univ_succ]
  have hfst : SemidirectLie.fst ∘ Matrix.vecCons (⟨0, u⟩ : SemidirectLie g V) z =
      Matrix.vecCons 0 (SemidirectLie.fst ∘ z) := by
    funext k; cases k using Fin.cases <;> rfl
  rw [Finset.sum_eq_zero, add_zero]
  · simp [hfst]
  · intro j _
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      rw [hfst, removeNth_succ_vecCons, f_W.map_coord_zero 0 rfl, LinearMap.zero_apply, smul_zero]

private lemma psiAlt_curryLeft_fst_zero {m : ℕ} (f_h : g [⋀^Fin (m + 2)]→ₗ[R] h)
    (f_W : g [⋀^Fin (m + 1)]→ₗ[R] (V →ₗ[R] W)) (x : g) :
    (psiAlt mu hmu f_h f_W).curryLeft ⟨x, 0⟩ =
      psiAlt mu hmu (f_h.curryLeft x) (f_W.curryLeft x) := by
  ext z
  · have hfst : SemidirectLie.fst ∘ Matrix.vecCons (⟨x, 0⟩ : SemidirectLie g V) z =
        Matrix.vecCons x (SemidirectLie.fst ∘ z) := by
      funext k; cases k using Fin.cases <;> rfl
    simp [psiAlt_fst, hfst]
  · rw [AlternatingMap.curryLeft_apply_apply, psiAlt_snd, psiAlt_snd, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, map_zero, smul_zero, zero_add, Matrix.cons_val_succ,
      Fin.val_succ, Nat.add_sub_add_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfst : SemidirectLie.fst ∘ Matrix.vecCons (⟨x, 0⟩ : SemidirectLie g V) z =
        Matrix.vecCons x (SemidirectLie.fst ∘ z) := by
      funext k; cases k using Fin.cases <;> rfl
    rw [hfst, removeNth_succ_vecCons]; rfl

private lemma lie_fst_zero_psiAlt {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) (x : g) :
    ⁅(⟨x, 0⟩ : SemidirectLie g V), psiAlt mu hmu f_h f_W⁆ =
      psiAlt mu hmu ⁅x, f_h⁆ ⁅x, f_W⁆ := by
  ext z
  · simp [AlternatingMap.lie_apply, psiAlt_fst, semidirectLie_fst_comp_update]
  · rw [AlternatingMap.lie_apply, SemidirectRepMod.sub_snd, SemidirectRepMod.lie_snd, map_zero,
      LinearMap.zero_apply, add_zero, SemidirectRepMod.sum_snd, psiAlt_snd]
    simp_rw [psiAlt_snd]
    rw [lie_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lie_zsmul]
    have hsplit : (∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) •
        f_W (k.removeNth (SemidirectLie.fst ∘ Function.update z i
          ⁅(⟨x, 0⟩ : SemidirectLie g V), z i⁆))
          (Function.update z i ⁅(⟨x, 0⟩ : SemidirectLie g V), z i⁆ k).snd) =
        (-1 : ℤ) ^ (n - (k : ℕ)) • (f_W (k.removeNth (SemidirectLie.fst ∘ z)) ⁅x, (z k).snd⁆ +
          ∑ j : Fin n, f_W (Function.update (k.removeNth (SemidirectLie.fst ∘ z)) j
              ⁅x, (k.removeNth (SemidirectLie.fst ∘ z)) j⁆) (z k).snd) := by
      rw [Fin.sum_univ_succAbove _ k, smul_add, Finset.smul_sum]
      congr 1
      · simp [semidirectLie_fst_comp_update, Fin.removeNth_update]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [semidirectLie_fst_comp_update, Fin.removeNth_update_succAbove,
          Function.update_of_ne (Fin.succAbove_ne k j).symm]
        simp [Fin.removeNth_apply]
    rw [hsplit, ← smul_sub]
    congr 1
    rw [AlternatingMap.lie_apply, LinearMap.sub_apply, LieHom.lie_apply, LinearMap.sum_apply]
    abel

private lemma lie_zero_snd_psiAlt_snd {n : ℕ} (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h)
    (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)) (u : V) (z : Fin (n + 1) → SemidirectLie g V) :
    (⁅(⟨0, u⟩ : SemidirectLie g V), psiAlt mu hmu f_h f_W⁆ z).snd =
      mu u (f_h (SemidirectLie.fst ∘ z)) +
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - (i : ℕ)) •
          f_W (i.removeNth (SemidirectLie.fst ∘ z)) ⁅(z i).fst, u⁆ := by
  rw [AlternatingMap.lie_apply, SemidirectRepMod.sub_snd, SemidirectRepMod.lie_snd, zero_lie,
    zero_add, psiAlt_fst, SemidirectRepMod.sum_snd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [psiAlt_snd, Fintype.sum_eq_single i]
  · rw [semidirectLie_fst_comp_update, Fin.removeNth_update]
    have hbr : (Function.update z i ⁅(⟨0, u⟩ : SemidirectLie g V), z i⁆ i).snd =
        -⁅(z i).fst, u⁆ := by simp [Function.update_self]
    rw [hbr, map_neg, smul_neg, neg_neg]
  · intro k hki
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hki.symm
    have h0 : k.removeNth (SemidirectLie.fst ∘
        Function.update z i ⁅(⟨0, u⟩ : SemidirectLie g V), z i⁆) r = 0 := by
      simp [Fin.removeNth_apply, hr]
    rw [f_W.map_coord_zero r h0, LinearMap.zero_apply, smul_zero]

private def psiCochain :
    (n : ℕ) → lieRepCochain R g V h W (n + 1) →ₗ[R]
      (SemidirectLie g V) [⋀^Fin (n + 1)]→ₗ[R] SemidirectRepMod h W mu hmu
  | 0 =>
    { toFun f := psiAlt mu hmu
        ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1) (constZeroLM f.2)
      map_add' _ _ := by ext z <;> simp [psiAlt_fst, psiAlt_snd]
      map_smul' _ _ := by ext z <;> simp [psiAlt_fst, psiAlt_snd] }
  | _ + 1 =>
    { toFun f := psiAlt mu hmu f.1 f.2
      map_add' _ _ := by ext z <;> simp [psiAlt_fst, psiAlt_snd, Finset.sum_add_distrib]
      map_smul' r _ := by
        ext z <;> simp [psiAlt_fst, psiAlt_snd, Finset.smul_sum, smul_comm r] }

private theorem psiCochain_zero_apply (f : lieRepCochain R g V h W 1) :
    psiCochain mu hmu 0 f = psiAlt mu hmu
      ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm f.1) (constZeroLM f.2) := rfl

private theorem psiCochain_succ_apply (m : ℕ) (f : lieRepCochain R g V h W (m + 2)) :
    psiCochain mu hmu (m + 1) f = psiAlt mu hmu f.1 f.2 := rfl

private lemma psiCochain_injective (n : ℕ) : Function.Injective (psiCochain mu hmu n) := by
  intro f₁ f₂ h
  cases n with
  | zero =>
    ext1
    · ext x
      have hf := congrArg (fun ω ↦ (ω (fun _ ↦ (⟨x, 0⟩ : SemidirectLie g V))).fst) h
      simpa [psiCochain, psiAlt_fst, TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply]
        using hf
    · ext v
      have hs := congrArg (fun ω ↦ (ω (fun _ ↦ (⟨0, v⟩ : SemidirectLie g V))).snd) h
      simpa [psiCochain, psiAlt_snd] using hs
  | succ m =>
    have hfst : ∀ {k : ℕ} (x : Fin k → g),
        (SemidirectLie.fst ∘ fun i ↦ (⟨x i, 0⟩ : SemidirectLie g V)) = x := fun _ ↦ rfl
    ext1
    · ext x
      have hf := congrArg (fun ω ↦ (ω (fun i ↦ (⟨x i, 0⟩ : SemidirectLie g V))).fst) h
      simpa [psiCochain, psiAlt_fst, hfst] using hf
    · ext x v
      have hs := congrArg
        (fun ω ↦ (ω.curryLeft (⟨0, v⟩ : SemidirectLie g V) (fun i ↦ ⟨x i, 0⟩)).snd) h
      change ((psiAlt mu hmu f₁.1 f₁.2).curryLeft ⟨0, v⟩ (fun i ↦ ⟨x i, 0⟩)).snd =
        ((psiAlt mu hmu f₂.1 f₂.2).curryLeft ⟨0, v⟩ (fun i ↦ ⟨x i, 0⟩)).snd at hs
      rw [psiAlt_curryLeft_zero_snd, psiAlt_curryLeft_zero_snd, hfst] at hs
      have hmul := congrArg (fun w : W ↦ (-1 : ℤ) ^ (m + 1) • w) hs
      simpa [smul_smul, ← pow_add, show (m + 1) + (m + 1) = 2 * (m + 1) by omega, pow_mul]
        using hmul

private lemma d_ce_psiAlt_eq :
    ∀ (n : ℕ) (f_h : g [⋀^Fin (n + 1)]→ₗ[R] h) (f_W : g [⋀^Fin n]→ₗ[R] (V →ₗ[R] W)),
      TauCeti.LieModule.Cohomology.d R (SemidirectLie g V) (SemidirectRepMod h W mu hmu)
          (n + 1) (psiAlt mu hmu f_h f_W) =
        psiAlt mu hmu (TauCeti.LieModule.Cohomology.d R g h (n + 1) f_h)
          (TauCeti.LieModule.Cohomology.d R g (V →ₗ[R] W) n f_W +
            (-1 : ℤ) ^ (n + 1) • mu.flip.compAlternatingMap f_h) := by
  intro n
  induction n with
  | zero =>
    intro f_h f_W
    have hIci : Finset.Ici (0 : Fin 1) = {0} := by decide
    have hfst1 : ∀ w : SemidirectLie g V, SemidirectLie.fst ∘ ![w] = ![w.fst] := fun w ↦ by
      funext i; fin_cases i; rfl
    have hr1f : ∀ a b : g, (1 : Fin 2).removeNth ![a, b] = ![a] := fun _ _ ↦ by
      funext i; fin_cases i; rfl
    have hr0f : ∀ a b : g, (0 : Fin 2).removeNth ![a, b] = ![b] := fun _ _ ↦ by
      funext i; fin_cases i; rfl
    ext z
    · obtain ⟨z₀, z₁, rfl⟩ : ∃ z₀ z₁, z = ![z₀, z₁] :=
        ⟨z 0, z 1, by funext i; fin_cases i <;> rfl⟩
      have hr1 : (1 : Fin 2).removeNth ![z₀, z₁] = ![z₀] := by funext i; fin_cases i; rfl
      have hfst : SemidirectLie.fst ∘ ![z₀, z₁] = ![z₀.fst, z₁.fst] := by
        funext i; fin_cases i <;> rfl
      rw [TauCeti.LieModule.Cohomology.d_succ_apply, psiAlt_fst,
        TauCeti.LieModule.Cohomology.d_succ_apply, hfst]
      simp [Fin.sum_univ_two, hIci, hr1, hr1f, hr0f, hfst1, psiAlt_fst]
    · obtain ⟨z₀, z₁, rfl⟩ : ∃ z₀ z₁, z = ![z₀, z₁] :=
        ⟨z 0, z 1, by funext i; fin_cases i <;> rfl⟩
      have hr0 : (0 : Fin 2).removeNth ![z₀, z₁] = ![z₁] := by funext i; fin_cases i; rfl
      have hr1 : (1 : Fin 2).removeNth ![z₀, z₁] = ![z₀] := by funext i; fin_cases i; rfl
      have hfst : SemidirectLie.fst ∘ ![z₀, z₁] = ![z₀.fst, z₁.fst] := by
        funext i; fin_cases i <;> rfl
      have h0 : ∀ u : Fin 0 → g, f_W u = f_W ![] := fun u ↦ congrArg f_W (Subsingleton.elim u ![])
      rw [TauCeti.LieModule.Cohomology.d_succ_apply, psiAlt_snd, hfst]
      simp [Fin.sum_univ_two, hIci, hr0, hr1, hr1f, hfst1, psiAlt_fst, psiAlt_snd,
        TauCeti.LieModule.Cohomology.d_zero_apply, add_apply, LieHom.lie_apply, h0]
      abel
  | succ m ih =>
    intro f_h f_W
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun a ↦ ?_)
    have ha : a = ⟨a.fst, 0⟩ + ⟨0, a.snd⟩ := by ext <;> simp
    rw [ha, map_add, map_add]
    congr 1
    · have hcur : ∀ (A B : g [⋀^Fin (m + 2)]→ₗ[R] (V →ₗ[R] W)) (c : ℤ) (x : g),
          (A + c • B).curryLeft x = A.curryLeft x + c • B.curryLeft x := fun _ _ _ _ ↦ by
        ext; rfl
      rw [TauCeti.LieModule.Cohomology.curryLeft_d_succ, psiAlt_curryLeft_fst_zero, ih,
        lie_fst_zero_psiAlt, psiAlt_curryLeft_fst_zero,
        TauCeti.LieModule.Cohomology.curryLeft_d_succ, hcur,
        TauCeti.LieModule.Cohomology.curryLeft_d_succ]
      ext z
      · simp [psiAlt_fst]
      · simp [psiAlt_snd, Finset.sum_add_distrib, sub_eq_add_neg, pow_succ, smul_add]
        abel
    · ext z
      · rw [TauCeti.LieModule.Cohomology.curryLeft_d_succ, sub_apply, SemidirectRepMod.sub_fst,
          AlternatingMap.lie_apply, SemidirectRepMod.sub_fst, SemidirectRepMod.lie_fst, zero_lie,
          zero_sub, psiAlt_curryLeft_zero_fst]
        have hzero : ∀ i : Fin (m + 2),
            (psiAlt mu hmu f_h f_W
              (Function.update z i ⁅(⟨0, a.snd⟩ : SemidirectLie g V), z i⁆)).fst = 0 :=
          fun i ↦ by rw [psiAlt_fst]; exact f_h.map_coord_zero i (by simp)
        have hd0 : (TauCeti.LieModule.Cohomology.d R (SemidirectLie g V)
            (SemidirectRepMod h W mu hmu) (m + 1)
            ((psiAlt mu hmu f_h f_W).curryLeft ⟨0, a.snd⟩) z).fst = 0 := by
          rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemidirectRepMod.add_fst]
          simp_rw [SemidirectRepMod.sum_fst]
          rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
          · intro i _; exact Finset.sum_eq_zero fun j _ ↦ by
              rw [SemidirectRepMod.zsmul_fst, psiAlt_curryLeft_zero_fst, smul_zero]
          · intro i _; rw [SemidirectRepMod.zsmul_fst, SemidirectRepMod.lie_fst,
              psiAlt_curryLeft_zero_fst, lie_zero, smul_zero]
        simp [hzero, hd0]
      · rw [TauCeti.LieModule.Cohomology.curryLeft_d_succ, sub_apply, SemidirectRepMod.sub_snd,
          lie_zero_snd_psiAlt_snd, psiAlt_curryLeft_zero_snd,
          TauCeti.LieModule.Cohomology.d_succ_apply, SemidirectRepMod.add_snd]
        simp_rw [SemidirectRepMod.sum_snd]
        have hact : (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ) •
            ⁅z i, (psiAlt mu hmu f_h f_W).curryLeft ⟨0, a.snd⟩ (i.removeNth z)⁆).snd) =
            (-1 : ℤ) ^ (m + 1) • ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
              ⁅(z i).fst, f_W (i.removeNth (SemidirectLie.fst ∘ z)) a.snd⁆ := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [SemidirectRepMod.zsmul_snd, SemidirectRepMod.lie_snd, psiAlt_curryLeft_zero_fst,
            map_zero, add_zero, psiAlt_curryLeft_zero_snd, lie_zsmul, smul_comm]; rfl
        have hbr : (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i, ((-1 : ℤ) ^ (i + j + 1 : ℕ) •
            (psiAlt mu hmu f_h f_W).curryLeft ⟨0, a.snd⟩
              (Matrix.vecCons ⁅z i.castSucc, z j.succ⁆
                (j.removeNth (i.castSucc.removeNth z)))).snd) =
            (-1 : ℤ) ^ (m + 1) • ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i,
              (-1 : ℤ) ^ (i + j + 1 : ℕ) •
                f_W (Matrix.vecCons ⁅(z i.castSucc).fst, (z j.succ).fst⁆
                  (j.removeNth (i.castSucc.removeNth (SemidirectLie.fst ∘ z)))) a.snd := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SemidirectRepMod.zsmul_snd, psiAlt_curryLeft_zero_snd, smul_comm]
          exact congrArg ((-1 : ℤ) ^ (m + 1) • (-1 : ℤ) ^ (i + j + 1 : ℕ) • ·)
            (congrArg (fun t ↦ f_W t a.snd) (funext fun r ↦ by cases r using Fin.cases <;> rfl))
        rw [hact, hbr, add_apply, smul_apply, LinearMap.compAlternatingMap_apply,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
          TauCeti.LieModule.Cohomology.d_succ_apply, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.sum_apply]
        simp_rw [← neg_one_pow_mul_eq_sub, ← smul_smul, ← Finset.smul_sum, LinearMap.sum_apply,
          LinearMap.smul_apply, LieHom.lie_apply, smul_add, smul_sub, Finset.sum_sub_distrib]
        have hpow1 : (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (m + 2) = 1 := by
          rw [← pow_add, show (m + 2) + (m + 2) = 2 * (m + 2) by omega, pow_mul]; norm_num
        have hpow2 : (-1 : ℤ) ^ (m + 2) = -(-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
        rw [smul_smul, hpow1, one_smul, hpow2, neg_smul, neg_smul, sub_eq_add_neg, neg_add,
          smul_sub, neg_sub]
        dsimp only [Function.comp_apply]
        abel

private lemma d_ce_psiCochain_eq (n : ℕ) (f : lieRepCochain R g V h W (n + 1)) :
    TauCeti.LieModule.Cohomology.d R (SemidirectLie g V) (SemidirectRepMod h W mu hmu) (n + 1)
      (psiCochain mu hmu n f) = psiCochain mu hmu (n + 1) (deltaLieRep mu (n + 1) f) := by
  cases n with
  | zero =>
    rw [psiCochain_zero_apply, d_ce_psiAlt_eq, psiCochain_succ_apply]
    refine congrArg (psiAlt mu hmu (deltaLieRep mu 1 f).1) ?_
    rw [pow_one, neg_one_smul, ← sub_eq_add_neg]; rfl
  | succ m =>
    rw [psiCochain_succ_apply, d_ce_psiAlt_eq, psiCochain_succ_apply]; rfl

end PsiHelpers

/-- The Lie-algebra-representation differential `δ` squares to zero for any `g`-equivariant
`mu : V →ₗ[R] h →ₗ[R] W`. -/
theorem deltaLieRep_d_of_map_lie_mu (mu : V →ₗ[R] h →ₗ[R] W)
    (hmu : ∀ (x : g) (u : V) (α : h), mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆)
    (n : ℕ) (f : lieRepCochain R g V h W n) :
    deltaLieRep mu (n + 1) (deltaLieRep mu n f) = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    apply psiCochain_injective mu hmu (k + 2)
    rw [← d_ce_psiCochain_eq, ← d_ce_psiCochain_eq, TauCeti.LieModule.Cohomology.d_d, map_zero]

/-- The Lie-algebra-representation differential `δ` squares to zero. -/
theorem deltaLieRep_d (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [hrep : IsRelRotaBaxterRep T tau mu] (n : ℕ) (f : lieRepCochain R g V h W n) :
    deltaLieRep mu (n + 1) (deltaLieRep mu n f) = 0 :=
  deltaLieRep_d_of_map_lie_mu mu hrep.map_lie_mu n f

/-- Composition form of `deltaLieRep_d`: `δ^{n+1} ∘ₗ δ^n = 0`. -/
theorem deltaLieRep_comp_deltaLieRep (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (deltaLieRep (g := g) (W := W) mu (n + 1)).comp (deltaLieRep mu n) = 0 :=
  LinearMap.ext (deltaLieRep_d T tau mu n)

end PsiEmbedding

section Anticommutativity

attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]

private def phiLieHom (T : V →ₗ[R] g) [hT : IsRelRotaBaxterOp T] :
    RelRBPreLie T →ₗ⁅R⁆ SemidirectLie g V where
  toFun v := ⟨T ((RelRBPreLie.ofRelRB T).symm v), (RelRBPreLie.ofRelRB T).symm v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' {u v} := by
    ext
    · rw [RelRBPreLie.symm_lie, SemidirectLie.lie_fst, ← hT.map_lie_relRB]
    · simp only [RelRBPreLie.symm_lie, SemidirectLie.lie_snd]

@[simp] private theorem phiLieHom_apply (T : V →ₗ[R] g) [IsRelRotaBaxterOp T]
    (v : RelRBPreLie T) :
    phiLieHom T v = ⟨T ((RelRBPreLie.ofRelRB T).symm v), (RelRBPreLie.ofRelRB T).symm v⟩ := rfl

section AntiHelpers

variable (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [hrep : IsRelRotaBaxterRep T tau mu]

private def piLinear :
    SemidirectRepMod h W mu hrep.map_lie_mu →ₗ[R] SubAdjTargetMod T tau mu where
  toFun m := ⟨m.fst - tau m.snd⟩
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [smul_sub]

@[simp] private theorem piLinear_val (m : SemidirectRepMod h W mu hrep.map_lie_mu) :
    (piLinear T tau mu m).val = m.fst - tau m.snd := rfl

variable [IsRelRotaBaxterOp T]

private theorem piLinear_lie (v : RelRBPreLie T)
    (m : SemidirectRepMod h W mu hrep.map_lie_mu) :
    piLinear T tau mu ⁅phiLieHom T v, m⁆ = ⁅v, piLinear T tau mu m⁆ := by
  ext
  simp only [piLinear_val, phiLieHom_apply, SemidirectRepMod.lie_fst, SemidirectRepMod.lie_snd,
    SubAdjTargetMod.lie_val, lie_sub, map_sub, map_add, hrep.map_lie_tau]
  abel

private def pullbackCE {k : ℕ}
    (ω : (SemidirectLie g V) [⋀^Fin k]→ₗ[R] SemidirectRepMod h W mu hrep.map_lie_mu) :
    (RelRBPreLie T) [⋀^Fin k]→ₗ[R] SubAdjTargetMod T tau mu :=
  (piLinear T tau mu).compAlternatingMap (ω.compLinearMap (phiLieHom T).toLinearMap)

@[simp] private theorem pullbackCE_apply {k : ℕ}
    (ω : (SemidirectLie g V) [⋀^Fin k]→ₗ[R] SemidirectRepMod h W mu hrep.map_lie_mu)
    (v : Fin k → RelRBPreLie T) :
    pullbackCE T tau mu ω v = piLinear T tau mu (ω (phiLieHom T ∘ v)) := rfl

private theorem d_pullbackCE {n : ℕ}
    (ω : (SemidirectLie g V) [⋀^Fin (n + 1)]→ₗ[R] SemidirectRepMod h W mu hrep.map_lie_mu) :
    TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu) (n + 1)
        (pullbackCE T tau mu ω) =
      pullbackCE T tau mu
        (TauCeti.LieModule.Cohomology.d R (SemidirectLie g V)
          (SemidirectRepMod h W mu hrep.map_lie_mu) (n + 1) ω) := by
  apply AlternatingMap.ext; intro v
  rw [TauCeti.LieModule.Cohomology.d_succ_apply, pullbackCE_apply,
    TauCeti.LieModule.Cohomology.d_succ_apply, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul]; exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (piLinear_lie T tau mu (v i) _).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, pullbackCE_apply]
    refine congrArg (fun u ↦ (-1 : ℤ) ^ (i + j + 1 : ℕ) • piLinear T tau mu (ω u))
      (funext fun r ↦ ?_)
    cases r using Fin.cases with
    | zero => simp [LieHom.map_lie]
    | succ r => rfl

private lemma pullbackCE_psiCochain (n : ℕ) (f : lieRepCochain R g V h W (n + 1)) :
    pullbackCE T tau mu (psiCochain mu hrep.map_lie_mu n f) =
      (-1 : ℤ) ^ (n + 1) • toSubAdjCochain T tau mu (hMap T tau (n + 1) f) := by
  ext v
  let u : Fin (n + 1) → V := (RelRBPreLie.ofRelRB T).symm ∘ v
  have hfst : SemidirectLie.fst ∘ (phiLieHom T ∘ v) = T ∘ u := rfl
  cases n with
  | zero =>
    rw [pullbackCE_apply, piLinear_val, psiCochain_zero_apply, psiAlt_fst, psiAlt_snd, hfst,
      TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply, smul_apply,
      SubAdjTargetMod.zsmul_val, toSubAdjCochain_val, hMap_one_apply]
    simp [u]; abel
  | succ m =>
    rw [pullbackCE_apply, piLinear_val, psiCochain_succ_apply, psiAlt_fst, psiAlt_snd,
      smul_apply, SubAdjTargetMod.zsmul_val, toSubAdjCochain_val, hfst, hMap_succ_apply]
    simp only [map_sum, smul_add, smul_smul, ← pow_add,
      show (m + 2) + (m + 2) = 2 * (m + 2) by omega, pow_mul, neg_one_sq, one_pow, one_smul,
      Finset.smul_sum]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsgn :
        -((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (k : ℕ)) = (-1 : ℤ) ^ (m + 1 + 1 + (k : ℕ)) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [map_zsmul, ← neg_one_pow_mul_eq_sub, ← neg_smul, hsgn]; rfl

end AntiHelpers

/-- Anticommutativity of `∂` and `h_T` with respect to `δ`: `∂ (h_T f) + h_T (δ f) = 0`. -/
theorem dRelRBOp_hMap_add_hMap_deltaLieRep (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) (f : lieRepCochain R g V h W n) :
    dRelRBOp T tau mu (n + 1) (hMap T tau n f) + hMap T tau (n + 1) (deltaLieRep mu n f) = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hpull := pullbackCE_psiCochain T tau mu (k + 1) (deltaLieRep mu (k + 1) f)
    rw [← d_ce_psiCochain_eq, ← d_pullbackCE, pullbackCE_psiCochain] at hpull
    have hd : TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu)
        (k + 1) (toSubAdjCochain T tau mu (hMap T tau (k + 1) f)) =
        toSubAdjCochain T tau mu (dRelRBOp T tau mu (k + 2) (hMap T tau (k + 1) f)) := by
      have h1 : dRelRBOp T tau mu (k + 2) (hMap T tau (k + 1) f) =
          (toSubAdjCochain T tau mu).symm
            (TauCeti.LieModule.Cohomology.d R (RelRBPreLie T) (SubAdjTargetMod T tau mu)
              (k + 1) (toSubAdjCochain T tau mu (hMap T tau (k + 1) f))) := by rfl
      rw [h1, LinearEquiv.apply_symm_apply]
    rw [map_zsmul, hd] at hpull
    have hsum : (-1 : ℤ) ^ (k + 1) • toSubAdjCochain T tau mu
        (dRelRBOp T tau mu (k + 2) (hMap T tau (k + 1) f) +
          hMap T tau (k + 2) (deltaLieRep mu (k + 1) f)) = 0 := by
      rw [map_add, smul_add, hpull, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    have hmul := congrArg (fun x ↦ (-1 : ℤ) ^ (k + 1) • x) hsum
    rw [smul_smul, ← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega, pow_mul,
      neg_one_sq, one_pow, one_smul, smul_zero] at hmul
    exact (toSubAdjCochain T tau mu).map_eq_zero_iff.mp hmul

end Anticommutativity

end CEEmbedding

end Papers.arxiv_2108_08294
