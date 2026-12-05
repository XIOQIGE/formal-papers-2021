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

public import Papers.arxiv_2108_08294.CohomologyCE
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cohomology of Relative Rota--Baxter Lie Algebras

This module completes the construction of the cochain complex and cohomology of a relative
Rota--Baxter Lie algebra `(g, V, T)` with coefficients in a representation
`(tau : W →ₗ[R] h, mu)` over an arbitrary commutative ring `R`, formalizing the full coboundary
operator `dRelRB` (`𝒟_R`), its adjoint specialization `dRelRBAdj` (`𝒟`), the semidirect product
subcomplex embedding proving `𝒟_R ∘ 𝒟_R = 0`, the cochain complexes and cohomology modules in
`ModuleCat R`, explicit quotient descriptions of cohomology, and concrete characterizations of
1-, 2-, and 3-cocycles.

## Main declarations

* `Papers.arxiv_2108_08294.dRelRB`, `Papers.arxiv_2108_08294.dRelRB_zero`,
  `Papers.arxiv_2108_08294.dRelRB_apply_fst`, `Papers.arxiv_2108_08294.dRelRB_apply_snd`,
  `Papers.arxiv_2108_08294.dRelRB_one_apply`, `Papers.arxiv_2108_08294.dRelRB_two_apply`:
  the full relative Rota--Baxter coboundary operator `𝒟_R(f, θ) = (δ f, ∂ θ + h_T f)`.
* `Papers.arxiv_2108_08294.dRelRBAdj`, `Papers.arxiv_2108_08294.dRelRBAdj_dRelRBAdj`,
  `Papers.arxiv_2108_08294.dRelRBAdj_comp_dRelRBAdj`: the adjoint coboundary operator `𝒟`
  and `𝒟 ∘ 𝒟 = 0`.
* `Papers.arxiv_2108_08294.semidirectCochainIncl`,
  `Papers.arxiv_2108_08294.semidirectCochainIncl_injective`,
  `Papers.arxiv_2108_08294.dRelRBAdj_semidirectCochainIncl`,
  `Papers.arxiv_2108_08294.dRelRB_dRelRB`, `Papers.arxiv_2108_08294.dRelRB_comp_dRelRB`:
  the injective subcomplex embedding into the semidirect product complex and `𝒟_R ∘ 𝒟_R = 0`.
* `Papers.arxiv_2108_08294.cochainComplex`, `Papers.arxiv_2108_08294.cohomology`,
  `Papers.arxiv_2108_08294.opCochainComplex`, `Papers.arxiv_2108_08294.opCohomology`,
  `Papers.arxiv_2108_08294.lieRepCochainComplex`, `Papers.arxiv_2108_08294.lieRepCohomology`,
  `Papers.arxiv_2108_08294.adjCochainComplex`, `Papers.arxiv_2108_08294.adjCohomology`:
  cochain complexes in `CochainComplex (ModuleCat R) ℕ` and cohomology modules.
* `Papers.arxiv_2108_08294.cohomologyEquivQuotient`,
  `Papers.arxiv_2108_08294.firstCohomologyEquivKer`,
  `Papers.arxiv_2108_08294.nontrivial_cohomology_of_exists`,
  `Papers.arxiv_2108_08294.nontrivial_opCohomology_of_exists`: concrete quotient descriptions
  and nontriviality criteria for cohomology.
* `Papers.arxiv_2108_08294.mem_ker_dRelRB_one_iff`,
  `Papers.arxiv_2108_08294.mem_ker_dRelRB_two_iff`,
  `Papers.arxiv_2108_08294.mem_ker_dRelRB_three_iff`: explicit componentwise equations for
  1-, 2-, and 3-cocycles.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 3.1, lines 622--738,
with low-degree cocycle equations also used in Section 4, lines 995--1067, and Section 5,
lines 1265--1332):
* Equations (630--631), Theorem 3.1 (``, lines 658--660): `dRelRBAdj`,
  `dRelRBAdj_dRelRBAdj`.
* Equation (``, lines 669--674), Theorem 3.2 (``,
  lines 705--711): `dRelRB`, `semidirectCochainIncl`, `dRelRBAdj_semidirectCochainIncl`,
  `dRelRB_dRelRB`.
* Definition 3.3 and Remark 3.4 (lines 712--719): `cochainComplex`, `cohomology`,
  `adjCochainComplex`, `adjCohomology`.
* Equations (``--``, lines 723--737): `mem_ker_dRelRB_one_iff`,
  `firstCohomologyEquivKer`.
* Section 4 (lines 1030--1066) and Section 5 (lines 1272--1332): `mem_ker_dRelRB_two_iff`,
  `mem_ker_dRelRB_three_iff`.

## Formalization Notes

None. (In `mem_ker_dRelRB_three_iff`, the `f_W` equation follows the compiled definition of `δ`
on lines 685--686; on line 1322 the displayed expansion writes `-f_{V_1}(z,x,\rho(y)u)` which by
skew-symmetry of `f_{V_1}` in its first two arguments equals `+f_{V_1}(x,z,\rho(y)u)`.)
-/

public section

namespace Papers.arxiv_2108_08294

open CategoryTheory LieAlgebra

/-! ### 1. Full Coboundary Operator `𝒟_R` and Adjoint Specialization `𝒟` -/

section Differential

section DRelRB

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- The coboundary operator `𝒟_R : relRBCochain R g V h W n →ₗ[R] relRBCochain R g V h W (n + 1)`
of a relative Rota--Baxter Lie algebra `(g, V, T)` with coefficients in `(tau, mu)`, sending
`(f, θ)` to `(δ f, ∂ θ + h_T f)`. -/
def dRelRB (n : ℕ) : relRBCochain R g V h W n →ₗ[R] relRBCochain R g V h W (n + 1) :=
  ((deltaLieRep mu n).comp (LinearMap.fst R _ _)).prod
    ((dRelRBOp T tau mu n).comp (LinearMap.snd R _ _) +
      (hMap T tau n).comp (LinearMap.fst R _ _))

/-- Definitional formula for `dRelRB T tau mu n c`. -/
theorem dRelRB_def (n : ℕ) (c : relRBCochain R g V h W n) :
    dRelRB T tau mu n c = (deltaLieRep mu n c.1, dRelRBOp T tau mu n c.2 + hMap T tau n c.1) := by
  rfl

/-- First component `(dRelRB T tau mu n c).1 = deltaLieRep mu n c.1`. -/
@[simp, grind =] theorem dRelRB_apply_fst (n : ℕ) (c : relRBCochain R g V h W n) :
    (dRelRB T tau mu n c).1 = deltaLieRep mu n c.1 := by rfl

/-- Second component `(dRelRB T tau mu n c).2 = dRelRBOp T tau mu n c.2 + hMap T tau n c.1`. -/
@[simp, grind =] theorem dRelRB_apply_snd (n : ℕ) (c : relRBCochain R g V h W n) :
    (dRelRB T tau mu n c).2 = dRelRBOp T tau mu n c.2 + hMap T tau n c.1 := by rfl

/-- In degree `0`, `dRelRB` vanishes identically. -/
@[simp] theorem dRelRB_zero : dRelRB T tau mu 0 = 0 := by
  refine LinearMap.ext fun c ↦ Prod.ext ?_ ?_
  · rw [dRelRB_apply_fst, deltaLieRep_zero, LinearMap.zero_apply]; rfl
  · rw [dRelRB_apply_snd, dRelRBOp_zero, hMap_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      add_zero]; rfl

/-- In degree `1`, `dRelRB T tau mu 1 c = (deltaLieRep mu 1 c.1, hMap T tau 1 c.1)` since
`dRelRBOp` vanishes in degree `1`. -/
theorem dRelRB_one_apply (c : relRBCochain R g V h W 1) :
    dRelRB T tau mu 1 c = (deltaLieRep mu 1 c.1, hMap T tau 1 c.1) := by
  refine Prod.ext (dRelRB_apply_fst T tau mu 1 c) ?_
  rw [dRelRB_apply_snd, dRelRBOp_one, LinearMap.zero_apply, zero_add]

end DRelRB

section AdjointDifferential

variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  (T : V →ₗ[R] g) [IsRelRotaBaxterOp T]

/-- The coboundary operator `𝒟` of a relative Rota--Baxter Lie algebra `(g, V, T)` with
coefficients in the adjoint representation `(T, adjMu R g V)`. -/
def dRelRBAdj (n : ℕ) : relRBAdjCochain R g V n →ₗ[R] relRBAdjCochain R g V (n + 1) :=
  dRelRB T T (adjMu R g V) n

/-- Definitional unfolding of `dRelRBAdj` as `dRelRB T T (adjMu R g V)`. -/
theorem dRelRBAdj_def (n : ℕ) : dRelRBAdj T n = dRelRB T T (adjMu R g V) n := by rfl

/-- In degree `0`, `dRelRBAdj` vanishes identically. -/
@[simp] theorem dRelRBAdj_zero : dRelRBAdj T 0 = 0 := dRelRB_zero T T (adjMu R g V)

/-- First component of `dRelRBAdj T n c`. -/
@[simp, grind =] theorem dRelRBAdj_apply_fst (n : ℕ) (c : relRBAdjCochain R g V n) :
    (dRelRBAdj T n c).1 = deltaLieRep (adjMu R g V) n c.1 := by rfl

/-- Second component of `dRelRBAdj T n c`. -/
@[simp, grind =] theorem dRelRBAdj_apply_snd (n : ℕ) (c : relRBAdjCochain R g V n) :
    (dRelRBAdj T n c).2 = dRelRBOp T T (adjMu R g V) n c.2 + hMap T T n c.1 := by rfl

/-- The adjoint coboundary operator `𝒟` squares to zero: `𝒟^{n+1} (𝒟^n c) = 0`. -/
theorem dRelRBAdj_dRelRBAdj (n : ℕ) (c : relRBAdjCochain R g V n) :
    dRelRBAdj T (n + 1) (dRelRBAdj T n c) = 0 := by
  refine Prod.ext (deltaLieRep_d T T (adjMu R g V) n c.1) ?_
  rw [dRelRBAdj_apply_snd, dRelRBAdj_apply_fst, dRelRBAdj_apply_snd, map_add, dRelRBOp_d,
    zero_add, dRelRBOp_hMap_add_hMap_deltaLieRep, Prod.snd_zero]

/-- Composition form of `dRelRBAdj_dRelRBAdj`: `𝒟^{n+1} ∘ₗ 𝒟^n = 0`. -/
theorem dRelRBAdj_comp_dRelRBAdj (n : ℕ) :
    (dRelRBAdj T (n + 1)).comp (dRelRBAdj T n) = 0 :=
  LinearMap.ext (dRelRBAdj_dRelRBAdj T n)

end AdjointDifferential

end Differential

/-! ### 2. Semidirect Subcomplex Embedding and `𝒟_R ∘ 𝒟_R = 0` -/

section SemidirectSubcomplex

section SemidirectHelpers

variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private def semidirectLieFstHom : SemidirectLie g h →+ g where
  toFun := SemidirectLie.fst; map_zero' := rfl; map_add' _ _ := rfl

private def semidirectLieSndHom : SemidirectLie g h →+ h where
  toFun := SemidirectLie.snd; map_zero' := rfl; map_add' _ _ := rfl

private def semidirectModFstHom (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    SemidirectMod T tau mu →+ V where
  toFun := SemidirectMod.fst
  map_zero' := SemidirectMod.zero_fst
  map_add' := SemidirectMod.add_fst

private def semidirectModSndHom (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    SemidirectMod T tau mu →+ W where
  toFun := SemidirectMod.snd
  map_zero' := SemidirectMod.zero_snd
  map_add' := SemidirectMod.add_snd

private lemma semidirectLie_sum_fst {ι : Type*} (s : Finset ι) (F : ι → SemidirectLie g h) :
    (∑ i ∈ s, F i).fst = ∑ i ∈ s, (F i).fst := map_sum semidirectLieFstHom F s

private lemma semidirectLie_sum_snd {ι : Type*} (s : Finset ι) (F : ι → SemidirectLie g h) :
    (∑ i ∈ s, F i).snd = ∑ i ∈ s, (F i).snd := map_sum semidirectLieSndHom F s

private lemma semidirectLie_zsmul_fst (z : ℤ) (x : SemidirectLie g h) :
    (z • x).fst = z • x.fst := map_zsmul semidirectLieFstHom z x

private lemma semidirectLie_zsmul_snd (z : ℤ) (x : SemidirectLie g h) :
    (z • x).snd = z • x.snd := map_zsmul semidirectLieSndHom z x

private lemma semidirectMod_sum_fst {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    {ι : Type*} (s : Finset ι) (F : ι → SemidirectMod T tau mu) :
    (∑ i ∈ s, F i).fst = ∑ i ∈ s, (F i).fst := map_sum (semidirectModFstHom T tau mu) F s

private lemma semidirectMod_sum_snd {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    {ι : Type*} (s : Finset ι) (F : ι → SemidirectMod T tau mu) :
    (∑ i ∈ s, F i).snd = ∑ i ∈ s, (F i).snd := map_sum (semidirectModSndHom T tau mu) F s

private lemma semidirectMod_zsmul_fst {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    (z : ℤ) (m : SemidirectMod T tau mu) : (z • m).fst = z • m.fst :=
  map_zsmul (semidirectModFstHom T tau mu) z m

private lemma semidirectMod_zsmul_snd {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    (z : ℤ) (m : SemidirectMod T tau mu) : (z • m).snd = z • m.snd :=
  map_zsmul (semidirectModSndHom T tau mu) z m

private def semidirectModFstLM (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    SemidirectMod T tau mu →ₗ[R] V :=
  (LinearMap.fst R V W).comp (SemidirectMod.ofProd T tau mu).symm.toLinearMap

@[simp] private lemma semidirectModFstLM_apply (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (m : SemidirectMod T tau mu) :
    semidirectModFstLM T tau mu m = m.fst := by simp [semidirectModFstLM]

private def semidirectInclH : h →ₗ[R] SemidirectLie g h where
  toFun α := ⟨0, α⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] private lemma semidirectInclH_apply (α : h) :
    semidirectInclH (R := R) (g := g) α = ⟨0, α⟩ := rfl

private def semidirectInclW (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    W →ₗ[R] SemidirectMod T tau mu :=
  (SemidirectMod.ofProd T tau mu).toLinearMap.comp (LinearMap.inr R V W)

@[simp] private lemma semidirectInclW_fst (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (ξ : W) : (semidirectInclW T tau mu ξ).fst = 0 := by
  simp [semidirectInclW]

@[simp] private lemma semidirectInclW_snd (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (ξ : W) : (semidirectInclW T tau mu ξ).snd = ξ := by
  simp [semidirectInclW]

private def semidirectHomLift (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    (V →ₗ[R] W) →ₗ[R] (SemidirectMod T tau mu →ₗ[R] SemidirectMod T tau mu) where
  toFun φ := (semidirectInclW T tau mu).comp (φ.comp (semidirectModFstLM T tau mu))
  map_add' _ _ := by ext m <;> simp
  map_smul' _ _ := by ext m <;> simp

@[simp] private lemma semidirectHomLift_fst (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (φ : V →ₗ[R] W) (m : SemidirectMod T tau mu) :
    (semidirectHomLift T tau mu φ m).fst = 0 := by
  simp [semidirectHomLift]

@[simp] private lemma semidirectHomLift_snd (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (φ : V →ₗ[R] W) (m : SemidirectMod T tau mu) :
    (semidirectHomLift T tau mu φ m).snd = φ m.fst := by
  simp [semidirectHomLift]

end SemidirectHelpers

section SemidirectInclDef

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Canonical `R`-linear inclusion of degree-`n` cochains with coefficients in `(tau, mu)` into
adjoint cochains of the semidirect product relative Rota--Baxter Lie algebra
`(SemidirectLie g h, SemidirectMod T tau mu, semidirectRelRB T tau mu)`. -/
def semidirectCochainIncl (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    (n : ℕ) → relRBCochain R g V h W n →ₗ[R]
      relRBAdjCochain R (SemidirectLie g h) (SemidirectMod T tau mu) n
  | 0 => 0
  | 1 =>
    { toFun c :=
        (((semidirectInclH (R := R) (g := g)).comp
            (c.1.1.comp (SemidirectLie.proj R).toLinearMap),
          semidirectHomLift T tau mu c.1.2), 0)
      map_add' _ _ := Prod.ext (Prod.ext (by ext z <;> simp) (by ext m <;> simp))
        (Subsingleton.elim _ _)
      map_smul' _ _ := Prod.ext (Prod.ext (by ext z <;> simp) (by ext m <;> simp))
        (Subsingleton.elim _ _) }
  | _ + 2 =>
    { toFun c :=
        (((semidirectInclH (R := R) (g := g)).compAlternatingMap
            (c.1.1.compLinearMap (SemidirectLie.proj R).toLinearMap),
          (semidirectHomLift T tau mu).compAlternatingMap
            (c.1.2.compLinearMap (SemidirectLie.proj R).toLinearMap)),
          (semidirectInclH (R := R) (g := g)).compAlternatingMap
            (c.2.compLinearMap (semidirectModFstLM T tau mu)))
      map_add' _ _ := Prod.ext (Prod.ext (by ext z <;> simp) (by ext z m <;> simp))
        (by ext m <;> simp)
      map_smul' _ _ := Prod.ext (Prod.ext (by ext z <;> simp) (by ext z m <;> simp))
        (by ext m <;> simp) }

/-- In degree `0`, `semidirectCochainIncl` vanishes identically. -/
@[simp] theorem semidirectCochainIncl_zero (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) : semidirectCochainIncl T tau mu 0 = 0 := by rfl

private lemma semidirectCochainIncl_one_fst_fst (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (c : relRBCochain R g V h W 1) (z : SemidirectLie g h) :
    (semidirectCochainIncl T tau mu 1 c).1.1 z = ⟨0, c.1.1 z.fst⟩ := by
  change semidirectInclH (R := R) (g := g) (c.1.1 (SemidirectLie.proj R z)) = _
  rw [semidirectInclH_apply, SemidirectLie.proj_apply]

private lemma semidirectCochainIncl_one_fst_snd (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (c : relRBCochain R g V h W 1) (m : SemidirectMod T tau mu) :
    (semidirectCochainIncl T tau mu 1 c).1.2 m = semidirectInclW T tau mu (c.1.2 m.fst) := by
  change semidirectHomLift T tau mu c.1.2 m = _; ext <;> simp

private lemma semidirectCochainIncl_succ_fst_fst (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) {k : ℕ} (c : relRBCochain R g V h W (k + 2))
    (z : Fin (k + 2) → SemidirectLie g h) :
    (semidirectCochainIncl T tau mu (k + 2) c).1.1 z = ⟨0, c.1.1 (SemidirectLie.fst ∘ z)⟩ := by
  change semidirectInclH (R := R) (g := g) (c.1.1 ((SemidirectLie.proj R).toLinearMap ∘ z)) = _
  have hc : (SemidirectLie.proj R).toLinearMap ∘ z = SemidirectLie.fst ∘ z :=
    funext fun i ↦ SemidirectLie.proj_apply (z i)
  rw [hc, semidirectInclH_apply]

private lemma semidirectCochainIncl_succ_fst_snd (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) {k : ℕ} (c : relRBCochain R g V h W (k + 2))
    (z : Fin (k + 1) → SemidirectLie g h) (m : SemidirectMod T tau mu) :
    (semidirectCochainIncl T tau mu (k + 2) c).1.2 z m =
      semidirectInclW T tau mu (c.1.2 (SemidirectLie.fst ∘ z) m.fst) := by
  change semidirectHomLift T tau mu (c.1.2 ((SemidirectLie.proj R).toLinearMap ∘ z)) m = _
  have hc : (SemidirectLie.proj R).toLinearMap ∘ z = SemidirectLie.fst ∘ z :=
    funext fun i ↦ SemidirectLie.proj_apply (z i)
  rw [hc]; ext <;> simp

private lemma semidirectCochainIncl_succ_snd (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) {k : ℕ} (c : relRBCochain R g V h W (k + 2))
    (m : Fin (k + 1) → SemidirectMod T tau mu) :
    (semidirectCochainIncl T tau mu (k + 2) c).2 m = ⟨0, c.2 (SemidirectMod.fst ∘ m)⟩ := by
  change semidirectInclH (R := R) (g := g) (c.2 (semidirectModFstLM T tau mu ∘ m)) = _
  have hc : semidirectModFstLM T tau mu ∘ m = SemidirectMod.fst ∘ m :=
    funext fun i ↦ semidirectModFstLM_apply T tau mu (m i)
  rw [hc, semidirectInclH_apply]

/-- The cochain inclusion `semidirectCochainIncl` into the semidirect product complex is injective
in every degree `n`. -/
theorem semidirectCochainIncl_injective (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (n : ℕ) :
    Function.Injective (semidirectCochainIncl T tau mu n) := by
  intro c₁ c₂ hEq
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    cases n with
    | zero =>
      refine Prod.ext (Prod.ext ?_ ?_) (Subsingleton.elim _ _)
      · ext x
        have hx := congrArg (fun c ↦ (c.1.1 (⟨x, 0⟩ : SemidirectLie g h)).snd) hEq
        rw [semidirectCochainIncl_one_fst_fst, semidirectCochainIncl_one_fst_fst] at hx; exact hx
      · ext v
        have hv := congrArg (fun c ↦ (c.1.2 (SemidirectMod.ofProd T tau mu (v, 0))).snd) hEq
        rw [semidirectCochainIncl_one_fst_snd, semidirectCochainIncl_one_fst_snd,
          semidirectInclW_snd, semidirectInclW_snd, SemidirectMod.ofProd_fst] at hv; exact hv
    | succ m =>
      have hfstG : ∀ {k : ℕ} (x : Fin k → g),
          (SemidirectLie.fst ∘ fun i ↦ (⟨x i, 0⟩ : SemidirectLie g h)) = x := fun _ ↦ rfl
      have hfstM : ∀ {k : ℕ} (v : Fin k → V),
          (SemidirectMod.fst ∘ fun i ↦ SemidirectMod.ofProd T tau mu (v i, 0)) = v :=
        fun _ ↦ funext fun _ ↦ SemidirectMod.ofProd_fst _
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext x
        have hx := congrArg
          (fun c ↦ (c.1.1 (fun i ↦ (⟨x i, 0⟩ : SemidirectLie g h))).snd) hEq
        rw [semidirectCochainIncl_succ_fst_fst, semidirectCochainIncl_succ_fst_fst, hfstG] at hx
        exact hx
      · ext x v
        have hxv := congrArg (fun c ↦
          (c.1.2 (fun i ↦ (⟨x i, 0⟩ : SemidirectLie g h))
            (SemidirectMod.ofProd T tau mu (v, 0))).snd) hEq
        rw [semidirectCochainIncl_succ_fst_snd, semidirectCochainIncl_succ_fst_snd,
          semidirectInclW_snd, semidirectInclW_snd, hfstG, SemidirectMod.ofProd_fst] at hxv
        exact hxv
      · ext v
        have hv := congrArg
          (fun c ↦ (c.2 (fun i ↦ SemidirectMod.ofProd T tau mu (v i, 0))).snd) hEq
        rw [semidirectCochainIncl_succ_snd, semidirectCochainIncl_succ_snd, hfstM] at hv; exact hv

end SemidirectInclDef

section SemidirectIntertwine

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]

private lemma d_ce_semidirectInclH {k : ℕ} (ω : g [⋀^Fin (k + 1)]→ₗ[R] h) :
    TauCeti.LieModule.Cohomology.d R (SemidirectLie g h) (SemidirectLie g h) (k + 1)
        ((semidirectInclH (R := R) (g := g)).compAlternatingMap
          (ω.compLinearMap (SemidirectLie.proj R).toLinearMap)) =
      (semidirectInclH (R := R) (g := g)).compAlternatingMap
        ((TauCeti.LieModule.Cohomology.d R g h (k + 1) ω).compLinearMap
          (SemidirectLie.proj R).toLinearMap) := by
  ext z
  · rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemidirectLie.add_fst,
      semidirectLie_sum_fst, semidirectLie_sum_fst]
    simp [semidirectLie_sum_fst]
  · rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemidirectLie.add_snd,
      semidirectLie_sum_snd, semidirectLie_sum_snd,
      LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      semidirectInclH_apply, TauCeti.LieModule.Cohomology.d_succ_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrem : (fun r ↦ SemidirectLie.proj R (i.removeNth z r)) =
          i.removeNth (fun r ↦ SemidirectLie.proj R (z r)) :=
        funext fun _ ↦ by simp [Fin.removeNth_apply]
      rw [semidirectLie_zsmul_snd, SemidirectLie.lie_snd,
        LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
        semidirectInclH_apply, zero_lie, sub_zero]
      change (-1 : ℤ) ^ (i : ℕ) •
          ⁅(z i).fst, ω (fun r ↦ SemidirectLie.proj R (i.removeNth z r))⁆ =
        (-1 : ℤ) ^ (i : ℕ) • ⁅SemidirectLie.proj R (z i),
          ω (i.removeNth (fun r ↦ SemidirectLie.proj R (z r)))⁆
      rw [hrem, SemidirectLie.proj_apply]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [semidirectLie_sum_snd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcons : (fun r ↦ (SemidirectLie.proj R).toLinearMap
            (Matrix.vecCons ⁅z i.castSucc, z j.succ⁆ (j.removeNth (i.castSucc.removeNth z)) r)) =
          Matrix.vecCons ⁅(SemidirectLie.proj R).toLinearMap (z i.castSucc),
              (SemidirectLie.proj R).toLinearMap (z j.succ)⁆
            (j.removeNth (i.castSucc.removeNth
              (fun r ↦ (SemidirectLie.proj R).toLinearMap (z r)))) :=
        funext fun r ↦ by cases r using Fin.cases <;> simp [Fin.removeNth_apply]
      rw [semidirectLie_zsmul_snd, LinearMap.compAlternatingMap_apply,
        AlternatingMap.compLinearMap_apply, semidirectInclH_apply]
      change (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (fun r ↦ (SemidirectLie.proj R).toLinearMap
            (Matrix.vecCons ⁅z i.castSucc, z j.succ⁆
              (j.removeNth (i.castSucc.removeNth z)) r)) = _
      rw [hcons]

/-- The inclusion `semidirectCochainIncl` intertwines `dRelRB` with the adjoint differential
`dRelRBAdj` of `semidirectRelRB T tau mu`, exhibiting `(C^•(g, ρ, T; ρ_h, ρ_W, μ), 𝒟_R)` as a
subcomplex of `(C^•(g ⋉ h, ϱ, T + τ), 𝒟)`. -/
theorem dRelRBAdj_semidirectCochainIncl (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) (c : relRBCochain R g V h W n) :
    dRelRBAdj (semidirectRelRB T tau mu) n (semidirectCochainIncl T tau mu n c) =
      semidirectCochainIncl T tau mu (n + 1) (dRelRB T tau mu n c) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      change dRelRBAdj (semidirectRelRB T tau mu) 1 (semidirectCochainIncl T tau mu 1 c) =
        semidirectCochainIncl T tau mu 2 (dRelRB T tau mu 1 c)
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [dRelRBAdj_apply_fst, deltaLieRep_one_fst]
        have hone : (TauCeti.LieModule.Cohomology.oneCochainEquiv R
              (SemidirectLie g h) (SemidirectLie g h)).symm
              (semidirectCochainIncl T tau mu 1 c).1.1 =
            (semidirectInclH (R := R) (g := g)).compAlternatingMap
              (((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm c.1.1).compLinearMap
                (SemidirectLie.proj R).toLinearMap) := by
          ext z
          · rw [TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply,
              semidirectCochainIncl_one_fst_fst]; simp
          · rw [TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply,
              semidirectCochainIncl_one_fst_fst]; simp
        rw [hone, d_ce_semidirectInclH]
        ext z
        · rw [semidirectCochainIncl_succ_fst_fst (k := 0)]; simp
        · rw [semidirectCochainIncl_succ_fst_fst (k := 0), dRelRB_apply_fst, deltaLieRep_one_fst]
          have hc : (fun i ↦ (SemidirectLie.proj R).toLinearMap (z i)) =
              SemidirectLie.fst ∘ z := funext fun i ↦ SemidirectLie.proj_apply (z i)
          simpa using congrArg (TauCeti.LieModule.Cohomology.d R g h 1
            ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm c.1.1)) hc
      · ext z m
        · rw [dRelRBAdj_apply_fst, deltaLieRep_one_snd_apply,
            semidirectCochainIncl_succ_fst_snd (k := 0), semidirectInclW_fst,
            semidirectCochainIncl_one_fst_fst, semidirectCochainIncl_one_fst_snd,
            semidirectCochainIncl_one_fst_snd]; simp
        · rw [dRelRBAdj_apply_fst, deltaLieRep_one_snd_apply,
            semidirectCochainIncl_succ_fst_snd (k := 0), semidirectInclW_snd, dRelRB_apply_fst,
            deltaLieRep_one_snd_apply, semidirectCochainIncl_one_fst_fst,
            semidirectCochainIncl_one_fst_snd, semidirectCochainIncl_one_fst_snd]; simp
      · ext m
        · rw [dRelRBAdj_apply_snd, dRelRBOp_one, LinearMap.zero_apply, zero_add, hMap_one_apply,
            semidirectCochainIncl_succ_snd (k := 0), semidirectCochainIncl_one_fst_fst,
            semidirectCochainIncl_one_fst_snd]; simp
        · rw [dRelRBAdj_apply_snd, dRelRBOp_one, LinearMap.zero_apply, zero_add, hMap_one_apply,
            semidirectCochainIncl_succ_snd (k := 0), dRelRB_apply_snd, add_apply, dRelRBOp_one,
            LinearMap.zero_apply, zero_apply, zero_add, hMap_one_apply,
            semidirectCochainIncl_one_fst_fst, semidirectCochainIncl_one_fst_snd]; simp
    | succ k =>
      change dRelRBAdj (semidirectRelRB T tau mu) (k + 2)
          (semidirectCochainIncl T tau mu (k + 2) c) =
        semidirectCochainIncl T tau mu (k + 3) (dRelRB T tau mu (k + 2) c)
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [dRelRBAdj_apply_fst, deltaLieRep_succ_fst]
        have hcomp : (semidirectCochainIncl T tau mu (k + 2) c).1.1 =
            (semidirectInclH (R := R) (g := g)).compAlternatingMap
              (c.1.1.compLinearMap (SemidirectLie.proj R).toLinearMap) := by
          ext z
          · rw [semidirectCochainIncl_succ_fst_fst]; simp
          · rw [semidirectCochainIncl_succ_fst_fst]
            have hc : SemidirectLie.fst ∘ z =
                (fun i ↦ (SemidirectLie.proj R).toLinearMap (z i)) :=
              funext fun i ↦ (SemidirectLie.proj_apply (z i)).symm
            simpa using congrArg c.1.1 hc
        rw [hcomp, d_ce_semidirectInclH]
        ext z
        · rw [semidirectCochainIncl_succ_fst_fst (k := k + 1)]; simp
        · rw [semidirectCochainIncl_succ_fst_fst (k := k + 1), dRelRB_apply_fst,
            deltaLieRep_succ_fst]
          have hc : (fun i ↦ (SemidirectLie.proj R).toLinearMap (z i)) =
              SemidirectLie.fst ∘ z := funext fun i ↦ SemidirectLie.proj_apply (z i)
          simpa using congrArg (TauCeti.LieModule.Cohomology.d R g h (k + 2) c.1.1) hc
      · ext z m
        · rw [dRelRBAdj_apply_fst, deltaLieRep_succ_snd_apply,
            semidirectCochainIncl_succ_fst_snd (k := k + 1), semidirectInclW_fst,
            SemidirectMod.add_fst, SemidirectMod.sub_fst, semidirectMod_sum_fst,
            semidirectMod_sum_fst, semidirectMod_zsmul_fst, adjMu_apply, SemidirectMod.neg_fst,
            SemidirectMod.lie_fst, semidirectCochainIncl_succ_fst_fst, zero_lie, neg_zero,
            smul_zero, sub_zero]
          have h1 : ∀ i : Fin (k + 1), (∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
              (semidirectCochainIncl T tau mu (k + 2) c).1.2
                (Matrix.vecCons ⁅z i.castSucc, z j.succ⁆
                  (j.removeNth (i.castSucc.removeNth z))) m).fst = 0 := fun i ↦ by
            rw [semidirectMod_sum_fst]
            exact Finset.sum_eq_zero fun j _ ↦ by
              rw [semidirectMod_zsmul_fst, semidirectCochainIncl_succ_fst_snd,
                semidirectInclW_fst, smul_zero]
          have h2 : ∀ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ) •
              (⁅z i, (semidirectCochainIncl T tau mu (k + 2) c).1.2 (i.removeNth z) m⁆ -
                (semidirectCochainIncl T tau mu (k + 2) c).1.2 (i.removeNth z) ⁅z i, m⁆)).fst =
              0 := fun i ↦ by
            rw [semidirectMod_zsmul_fst, SemidirectMod.sub_fst, SemidirectMod.lie_fst,
              semidirectCochainIncl_succ_fst_snd, semidirectCochainIncl_succ_fst_snd,
              semidirectInclW_fst, semidirectInclW_fst, lie_zero, sub_self, smul_zero]
          simp [h1, h2]
        · rw [dRelRBAdj_apply_fst, deltaLieRep_succ_snd_apply,
            semidirectCochainIncl_succ_fst_snd (k := k + 1), semidirectInclW_snd,
            dRelRB_apply_fst, deltaLieRep_succ_snd_apply, SemidirectMod.add_snd,
            SemidirectMod.sub_snd, semidirectMod_sum_snd, semidirectMod_sum_snd]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [semidirectMod_sum_snd]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hcons : SemidirectLie.fst ∘
                    Matrix.vecCons ⁅z i.castSucc, z j.succ⁆
                      (j.removeNth (i.castSucc.removeNth z)) =
                  Matrix.vecCons ⁅(SemidirectLie.fst ∘ z) i.castSucc,
                      (SemidirectLie.fst ∘ z) j.succ⁆
                    (j.removeNth (i.castSucc.removeNth (SemidirectLie.fst ∘ z))) :=
                funext fun r ↦ by cases r using Fin.cases <;> simp [Fin.removeNth_apply]
              rw [semidirectMod_zsmul_snd, semidirectCochainIncl_succ_fst_snd,
                semidirectInclW_snd, hcons]
            · rw [semidirectMod_zsmul_snd, adjMu_apply, SemidirectMod.neg_snd,
                SemidirectMod.lie_snd, semidirectCochainIncl_succ_fst_fst]; simp
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hrem : SemidirectLie.fst ∘ i.removeNth z = i.removeNth (SemidirectLie.fst ∘ z) :=
              funext fun _ ↦ by simp [Fin.removeNth_apply]
            rw [semidirectMod_zsmul_snd, SemidirectMod.sub_snd, SemidirectMod.lie_snd,
              semidirectCochainIncl_succ_fst_snd, semidirectCochainIncl_succ_fst_snd,
              semidirectInclW_fst, semidirectInclW_snd, semidirectInclW_snd, map_zero,
              LinearMap.zero_apply, sub_zero, SemidirectMod.lie_fst, hrem]; rfl
      · ext m
        · rw [dRelRBAdj_apply_snd, add_apply, SemidirectLie.add_fst, dRelRBOp_succ_apply,
            hMap_succ_apply, semidirectCochainIncl_succ_snd (k := k + 1), SemidirectLie.add_fst,
            SemidirectLie.add_fst, semidirectLie_sum_fst, semidirectLie_sum_fst,
            semidirectLie_sum_fst, semidirectLie_zsmul_fst, semidirectCochainIncl_succ_fst_fst,
            smul_zero, zero_add]
          have h1 : ∀ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ) •
              (⁅semidirectRelRB T tau mu (m i),
                  (semidirectCochainIncl T tau mu (k + 2) c).2 (i.removeNth m)⁆ -
                semidirectRelRB T tau mu
                  (adjMu R (SemidirectLie g h) (SemidirectMod T tau mu) (m i)
                    ((semidirectCochainIncl T tau mu (k + 2) c).2 (i.removeNth m))))).fst = 0 :=
            fun i ↦ by
              rw [semidirectLie_zsmul_fst, SemidirectLie.sub_fst, SemidirectLie.lie_fst,
                semidirectRelRB_apply, semidirectRelRB_apply, adjMu_apply, SemidirectMod.neg_fst,
                SemidirectMod.lie_fst, semidirectCochainIncl_succ_snd, lie_zero, zero_lie,
                neg_zero, map_zero, sub_self, smul_zero]
          have h2 : ∀ i : Fin (k + 1), (∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
              (semidirectCochainIncl T tau mu (k + 2) c).2
                (Matrix.vecCons (⁅semidirectRelRB T tau mu (m i.castSucc), m j.succ⁆ -
                    ⁅semidirectRelRB T tau mu (m j.succ), m i.castSucc⁆)
                  (j.removeNth (i.castSucc.removeNth m)))).fst = 0 := fun i ↦ by
            rw [semidirectLie_sum_fst]
            exact Finset.sum_eq_zero fun j _ ↦ by
              rw [semidirectLie_zsmul_fst, semidirectCochainIncl_succ_snd, smul_zero]
          have h3 : ∀ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ) •
              semidirectRelRB T tau mu ((semidirectCochainIncl T tau mu (k + 2) c).1.2
                (semidirectRelRB T tau mu ∘ i.removeNth m) (m i))).fst = 0 := fun i ↦ by
            rw [semidirectLie_zsmul_fst, semidirectRelRB_apply,
              semidirectCochainIncl_succ_fst_snd, semidirectInclW_fst, map_zero, smul_zero]
          simp only [h1, h2, h3, Finset.sum_const_zero, add_zero]
        · rw [dRelRBAdj_apply_snd, add_apply, SemidirectLie.add_snd, dRelRBOp_succ_apply,
            hMap_succ_apply, semidirectCochainIncl_succ_snd (k := k + 1), dRelRB_apply_snd,
            add_apply, dRelRBOp_succ_apply, hMap_succ_apply, SemidirectLie.add_snd,
            SemidirectLie.add_snd, semidirectLie_sum_snd, semidirectLie_sum_snd,
            semidirectLie_sum_snd]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hrem : SemidirectMod.fst ∘ i.removeNth m =
                  i.removeNth (SemidirectMod.fst ∘ m) :=
                funext fun _ ↦ by simp [Fin.removeNth_apply]
              rw [semidirectLie_zsmul_snd, SemidirectLie.sub_snd, SemidirectLie.lie_snd,
                semidirectCochainIncl_succ_snd, semidirectRelRB_apply, semidirectRelRB_apply,
                adjMu_apply, SemidirectMod.neg_snd, SemidirectMod.lie_snd, hrem]; simp
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [semidirectLie_sum_snd]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hcons : SemidirectMod.fst ∘
                    Matrix.vecCons (⁅semidirectRelRB T tau mu (m i.castSucc), m j.succ⁆ -
                        ⁅semidirectRelRB T tau mu (m j.succ), m i.castSucc⁆)
                      (j.removeNth (i.castSucc.removeNth m)) =
                  Matrix.vecCons
                    (⁅T ((SemidirectMod.fst ∘ m) i.castSucc), (SemidirectMod.fst ∘ m) j.succ⁆ -
                      ⁅T ((SemidirectMod.fst ∘ m) j.succ), (SemidirectMod.fst ∘ m) i.castSucc⁆)
                    (j.removeNth (i.castSucc.removeNth (SemidirectMod.fst ∘ m))) :=
                funext fun r ↦ by cases r using Fin.cases <;> simp [Fin.removeNth_apply]
              rw [semidirectLie_zsmul_snd, semidirectCochainIncl_succ_snd, hcons]
          · congr 1
            · have hT : SemidirectLie.fst ∘ (semidirectRelRB T tau mu ∘ m) =
                  T ∘ (SemidirectMod.fst ∘ m) := funext fun _ ↦ by simp
              rw [semidirectLie_zsmul_snd, semidirectCochainIncl_succ_fst_fst, hT]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hTrem : SemidirectLie.fst ∘ (semidirectRelRB T tau mu ∘ i.removeNth m) =
                  T ∘ i.removeNth (SemidirectMod.fst ∘ m) :=
                funext fun _ ↦ by simp [Fin.removeNth_apply]
              rw [semidirectLie_zsmul_snd, semidirectRelRB_apply,
                semidirectCochainIncl_succ_fst_snd, semidirectInclW_snd, hTrem]; rfl

/-- Composition form of `dRelRBAdj_semidirectCochainIncl`. -/
theorem dRelRBAdj_comp_semidirectCochainIncl (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (dRelRBAdj (semidirectRelRB T tau mu) n).comp (semidirectCochainIncl T tau mu n) =
      (semidirectCochainIncl T tau mu (n + 1)).comp (dRelRB T tau mu n) :=
  LinearMap.ext (dRelRBAdj_semidirectCochainIncl T tau mu n)

/-- The coboundary operator `𝒟_R` of `(g, V, T)` with coefficients in `(tau, mu)` squares to zero:
`𝒟_R^{n+1} (𝒟_R^n c) = 0`, proved via the injective subcomplex embedding into the semidirect
product complex `(g ⋉ h, V ⊕ W, T + τ)`. -/
theorem dRelRB_dRelRB (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) (c : relRBCochain R g V h W n) :
    dRelRB T tau mu (n + 1) (dRelRB T tau mu n c) = 0 := by
  apply semidirectCochainIncl_injective T tau mu (n + 2)
  rw [map_zero, ← dRelRBAdj_semidirectCochainIncl, ← dRelRBAdj_semidirectCochainIncl,
    dRelRBAdj_dRelRBAdj]

/-- Composition form of `dRelRB_dRelRB`: `𝒟_R^{n+1} ∘ₗ 𝒟_R^n = 0`. -/
theorem dRelRB_comp_dRelRB (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (dRelRB T tau mu (n + 1)).comp (dRelRB T tau mu n) = 0 :=
  LinearMap.ext (dRelRB_dRelRB T tau mu n)

end SemidirectIntertwine

end SemidirectSubcomplex

/-! ### 3. Cochain Complexes and Cohomology in `ModuleCat` -/

section Complexes

universe u v

variable {R : Type u} {g V h W : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]

private noncomputable def ofComplexHomologyEquivQuotient
    (X : ℕ → Type v) [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (d : ∀ n, X n →ₗ[R] X (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0) (n : ℕ) :
    (CochainComplex.of (fun k ↦ ModuleCat.of R (X k)) (fun k ↦ ModuleCat.ofHom (d k))
        (fun k ↦ by rw [← ModuleCat.ofHom_comp, hd k, ModuleCat.ofHom_zero])).homology (n + 1)
      ≃ₗ[R]
      LinearMap.ker (d (n + 1)) ⧸
        LinearMap.range ((d n).codRestrict (LinearMap.ker (d (n + 1)))
          (fun x ↦ LinearMap.congr_fun (hd n) x)) := by
  let K := CochainComplex.of (fun k ↦ ModuleCat.of R (X k)) (fun k ↦ ModuleCat.ofHom (d k))
    (fun k ↦ by rw [← ModuleCat.ofHom_comp, hd k, ModuleCat.ofHom_zero])
  let S₀ := ShortComplex.moduleCatMk (d n) (d (n + 1)) (hd n)
  have hdK : ∀ j, K.d j (j + 1) = ModuleCat.ofHom (d j) := fun j ↦ by dsimp only [K]; simp
  let eSc : K.sc' n (n + 1) (n + 2) ≅ S₀ :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ ModuleCat.ofHom (d n) = K.d n (n + 1) ≫ 𝟙 _
        rw [hdK]; simp)
      (by
        change 𝟙 _ ≫ ModuleCat.ofHom (d (n + 1)) = K.d (n + 1) (n + 2) ≫ 𝟙 _
        rw [hdK]; simp)
  exact ((K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso eSc) ≪≫ S₀.moduleCatHomologyIso).toLinearEquiv

private lemma nontrivial_of_quotient_equiv {M N K : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K] {f : M →ₗ[R] N} {g : N →ₗ[R] K}
    (hfg : ∀ x, g (f x) = 0) {H : Type*} [AddCommGroup H] [Module R H]
    (e : H ≃ₗ[R] LinearMap.ker g ⧸ LinearMap.range (f.codRestrict (LinearMap.ker g) hfg))
    (x : N) (hx_ker : g x = 0) (hx_not_range : x ∉ LinearMap.range f) : Nontrivial H := by
  let p := LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)
  have hq : (Submodule.Quotient.mk ⟨x, hx_ker⟩ : LinearMap.ker g ⧸ p) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h0
    obtain ⟨b, hb⟩ := h0
    exact hx_not_range ⟨b, congrArg Subtype.val hb⟩
  have : Nontrivial (LinearMap.ker g ⧸ p) := ⟨⟨Submodule.Quotient.mk ⟨x, hx_ker⟩, 0, hq⟩⟩
  exact e.symm.injective.nontrivial

section General

variable (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)

/-- The cochain complex `(C^•(g, ρ, T; ρ_h, ρ_W, μ), 𝒟_R)` in `CochainComplex (ModuleCat R) ℕ`
of a relative Rota--Baxter Lie algebra `(g, V, T)` with coefficients in `(tau, mu)`. -/
@[expose] noncomputable def cochainComplex [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (relRBCochain R g V h W n))
    (fun n ↦ ModuleCat.ofHom (dRelRB T tau mu n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, dRelRB_comp_dRelRB, ModuleCat.ofHom_zero]

/-- Degree-`n` term of `cochainComplex T tau mu`. -/
@[simp] theorem cochainComplex_X [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (cochainComplex T tau mu).X n = ModuleCat.of R (relRBCochain R g V h W n) := rfl

/-- Differential of `cochainComplex T tau mu` from degree `n` to degree `n + 1`. -/
@[simp] theorem cochainComplex_d_succ [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) :
    (cochainComplex T tau mu).d n (n + 1) = ModuleCat.ofHom (dRelRB T tau mu n) := by
  dsimp only [cochainComplex]; simp

/-- The `n`-th cohomology module `ℋ^n(g, ρ, T; ρ_h, ρ_W, μ)` of `(g, V, T)` with coefficients in
`(tau, mu)`. -/
noncomputable abbrev cohomology [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    ModuleCat.{v} R :=
  (cochainComplex T tau mu).homology n

/-- The operator subcomplex `(C̃^•(T; ρ_h, μ), ∂)` in `CochainComplex (ModuleCat R) ℕ`. -/
@[expose] noncomputable def opCochainComplex [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (relRBOpCochain R V h n))
    (fun n ↦ ModuleCat.ofHom (dRelRBOp T tau mu n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, dRelRBOp_comp_dRelRBOp, ModuleCat.ofHom_zero]

/-- Degree-`n` term of `opCochainComplex T tau mu`. -/
@[simp] theorem opCochainComplex_X [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (opCochainComplex T tau mu).X n = ModuleCat.of R (relRBOpCochain R V h n) := rfl

/-- Differential of `opCochainComplex T tau mu` from degree `n` to degree `n + 1`. -/
@[simp] theorem opCochainComplex_d_succ [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) :
    (opCochainComplex T tau mu).d n (n + 1) = ModuleCat.ofHom (dRelRBOp T tau mu n) := by
  dsimp only [opCochainComplex]; simp

/-- The `n`-th cohomology module `ℋ^n(T; ρ_h, μ)` of the relative Rota--Baxter operator `T` with
coefficients in `(tau, mu)`. -/
noncomputable abbrev opCohomology [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    ModuleCat.{v} R :=
  (opCochainComplex T tau mu).homology n

/-- The quotient LieRep cochain complex `(C̄^•(g, ρ; ρ_h, ρ_W), δ)` in
`CochainComplex (ModuleCat R) ℕ`. -/
@[expose] noncomputable def lieRepCochainComplex [IsRelRotaBaxterRep T tau mu] :
    CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (lieRepCochain R g V h W n))
    (fun n ↦ ModuleCat.ofHom (deltaLieRep mu n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, deltaLieRep_comp_deltaLieRep T tau mu, ModuleCat.ofHom_zero]

/-- Degree-`n` term of `lieRepCochainComplex T tau mu`. -/
@[simp] theorem lieRepCochainComplex_X [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (lieRepCochainComplex T tau mu).X n = ModuleCat.of R (lieRepCochain R g V h W n) := rfl

/-- Differential of `lieRepCochainComplex T tau mu` from degree `n` to degree `n + 1`. -/
@[simp] theorem lieRepCochainComplex_d_succ [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (lieRepCochainComplex T tau mu).d n (n + 1) = ModuleCat.ofHom (deltaLieRep mu n) := by
  dsimp only [lieRepCochainComplex]; simp

/-- The `n`-th cohomology module `ℋ^n(g, ρ; ρ_h, ρ_W)` of the LieRep pair `(g, V)` with
coefficients in `(h, W, mu)`. -/
noncomputable abbrev lieRepCohomology [IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    ModuleCat.{v} R :=
  (lieRepCochainComplex T tau mu).homology n

/-- Explicit `R`-linear equivalence identifying `cohomology T tau mu (n + 1)` with the concrete
quotient of `(n + 1)`-cocycles `ker 𝒟_R^{n+1}` by `(n + 1)`-coboundaries `range 𝒟_R^n`. -/
noncomputable def cohomologyEquivQuotient [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) :
    cohomology T tau mu (n + 1) ≃ₗ[R]
      LinearMap.ker (dRelRB T tau mu (n + 1)) ⧸
        LinearMap.range ((dRelRB T tau mu n).codRestrict
          (LinearMap.ker (dRelRB T tau mu (n + 1))) (dRelRB_dRelRB T tau mu n)) :=
  ofComplexHomologyEquivQuotient (relRBCochain R g V h W) (dRelRB T tau mu)
    (dRelRB_comp_dRelRB T tau mu) n

/-- Explicit `R`-linear equivalence identifying `opCohomology T tau mu (n + 1)` with the concrete
quotient of `(n + 1)`-cocycles `ker ∂^{n+1}` by `(n + 1)`-coboundaries `range ∂^n`. -/
noncomputable def opCohomologyEquivQuotient [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) :
    opCohomology T tau mu (n + 1) ≃ₗ[R]
      LinearMap.ker (dRelRBOp T tau mu (n + 1)) ⧸
        LinearMap.range ((dRelRBOp T tau mu n).codRestrict
          (LinearMap.ker (dRelRBOp T tau mu (n + 1))) (dRelRBOp_d T tau mu n)) :=
  ofComplexHomologyEquivQuotient (relRBOpCochain R V h) (dRelRBOp T tau mu)
    (dRelRBOp_comp_dRelRBOp T tau mu) n

/-- Two `(n + 1)`-cocycles represent the same class in the concrete cohomology quotient if and
only if their difference lies in `LinearMap.range (dRelRB T tau mu n)`. -/
theorem cohomologyQuotientMk_eq_iff [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] {n : ℕ}
    (x y : LinearMap.ker (dRelRB T tau mu (n + 1))) :
    (Submodule.Quotient.mk x :
        LinearMap.ker (dRelRB T tau mu (n + 1)) ⧸
          LinearMap.range ((dRelRB T tau mu n).codRestrict
            (LinearMap.ker (dRelRB T tau mu (n + 1))) (dRelRB_dRelRB T tau mu n))) =
      Submodule.Quotient.mk y ↔
        ∃ b : relRBCochain R g V h W n,
          dRelRB T tau mu n b = (x : relRBCochain R g V h W (n + 1)) - y := by
  rw [Submodule.Quotient.eq, LinearMap.mem_range]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- Since `C^0 = 0` and there are no 1-coboundaries, the first cohomology module
`cohomology T tau mu 1` is `R`-linearly equivalent to the module of 1-cocycles
`LinearMap.ker (dRelRB T tau mu 1)`. -/
noncomputable def firstCohomologyEquivKer [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    cohomology T tau mu 1 ≃ₗ[R] LinearMap.ker (dRelRB T tau mu 1) :=
  (cohomologyEquivQuotient T tau mu 0).trans <|
    Submodule.quotEquivOfEqBot _ <| le_bot_iff.mp fun x hx ↦ by
      obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hx
      change ((dRelRB T tau mu 0).codRestrict _ _ b) = 0
      ext1; simp

/-- Any `(n + 1)`-cocycle in `ker (dRelRB T tau mu (n + 1))` not in `range (dRelRB T tau mu n)`
witnesses nontriviality of `cohomology T tau mu (n + 1)`. -/
theorem nontrivial_cohomology_of_exists [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    {n : ℕ} (c : relRBCochain R g V h W (n + 1))
    (hc_ker : dRelRB T tau mu (n + 1) c = 0)
    (hc_not_range : c ∉ LinearMap.range (dRelRB T tau mu n)) :
    Nontrivial (cohomology T tau mu (n + 1)) :=
  nontrivial_of_quotient_equiv (dRelRB_dRelRB T tau mu n) (cohomologyEquivQuotient T tau mu n)
    c hc_ker hc_not_range

/-- Any `(n + 1)`-cocycle in `ker (dRelRBOp T tau mu (n + 1))` not in
`range (dRelRBOp T tau mu n)` witnesses nontriviality of `opCohomology T tau mu (n + 1)`. -/
theorem nontrivial_opCohomology_of_exists [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    {n : ℕ} (θ : relRBOpCochain R V h (n + 1))
    (hθ_ker : dRelRBOp T tau mu (n + 1) θ = 0)
    (hθ_not_range : θ ∉ LinearMap.range (dRelRBOp T tau mu n)) :
    Nontrivial (opCohomology T tau mu (n + 1)) :=
  nontrivial_of_quotient_equiv (dRelRBOp_d T tau mu n) (opCohomologyEquivQuotient T tau mu n)
    θ hθ_ker hθ_not_range

end General

section AdjointComplex

variable (T : V →ₗ[R] g) [IsRelRotaBaxterOp T]

/-- The cochain complex `(C^•(g, ρ, T), 𝒟)` of `(g, V, T)` with coefficients in the adjoint
representation `(T, adjMu R g V)`. -/
@[expose] noncomputable def adjCochainComplex : CochainComplex (ModuleCat.{v} R) ℕ :=
  cochainComplex T T (adjMu R g V)

/-- Definitional equality `adjCochainComplex T = cochainComplex T T (adjMu R g V)`. -/
theorem adjCochainComplex_def : adjCochainComplex T = cochainComplex T T (adjMu R g V) := rfl

/-- Degree-`n` term of `adjCochainComplex T`. -/
@[simp] theorem adjCochainComplex_X (n : ℕ) :
    (adjCochainComplex T).X n = ModuleCat.of R (relRBAdjCochain R g V n) := rfl

/-- Differential of `adjCochainComplex T` from degree `n` to degree `n + 1`. -/
@[simp] theorem adjCochainComplex_d_succ (n : ℕ) :
    (adjCochainComplex T).d n (n + 1) = ModuleCat.ofHom (dRelRBAdj T n) := by
  dsimp only [adjCochainComplex]; rw [cochainComplex_d_succ, ← dRelRBAdj_def]

/-- The `n`-th cohomology module `ℋ^n(g, ρ, T)` of `(g, V, T)` with coefficients in the adjoint
representation, reducing `cohomology` to the adjoint cohomology when `(tau, mu) = (T, adjMu)`. -/
noncomputable abbrev adjCohomology (n : ℕ) : ModuleCat.{v} R :=
  (adjCochainComplex T).homology n

end AdjointComplex

end Complexes

/-! ### 4. Low-Degree Differential Formulas and Cocycle Characterizations -/

section LowDegree

private lemma vecOne_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma vecTwo_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vecThree_eq {α : Type*} (v : Fin 3 → α) : v = ![v 0, v 1, v 2] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vecFour_eq {α : Type*} (v : Fin 4 → α) : v = ![v 0, v 1, v 2, v 3] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma doubleSum_one {M : Type*} [AddCommGroup M] (F : Fin 1 → Fin 1 → M) :
    (∑ i : Fin 1, ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) • F i j) = -F 0 0 := by
  have h0 : Finset.Ici (0 : Fin 1) = {0} := by decide
  rw [Fin.sum_univ_one, h0, Finset.sum_singleton]; norm_num

private lemma doubleSum_two {M : Type*} [AddCommGroup M] (F : Fin 2 → Fin 2 → M) :
    (∑ i : Fin 2, ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) • F i j) =
      -F 0 0 + F 0 1 - F 1 1 := by
  have h0 : Finset.Ici (0 : Fin 2) = Finset.univ := by decide
  have h1 : Finset.Ici (1 : Fin 2) = {1} := by decide
  rw [Fin.sum_univ_two, h0, Fin.sum_univ_two, h1, Finset.sum_singleton]
  norm_num; abel

private lemma doubleSum_three {M : Type*} [AddCommGroup M] (F : Fin 3 → Fin 3 → M) :
    (∑ i : Fin 3, ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) • F i j) =
      -F 0 0 + F 0 1 - F 0 2 - F 1 1 + F 1 2 - F 2 2 := by
  have h0 : Finset.Ici (0 : Fin 3) = Finset.univ := by decide
  have h1 : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
  have h2 : Finset.Ici (2 : Fin 3) = {2} := by decide
  rw [Fin.sum_univ_three, h0, Fin.sum_univ_three, h1, Finset.sum_pair (by decide),
    h2, Finset.sum_singleton]
  norm_num; abel

private lemma altSum_two {M : Type*} [AddCommGroup M] (F : Fin 2 → M) :
    (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • F i) = F 0 - F 1 := by
  rw [Fin.sum_univ_two]; norm_num; abel

private lemma altSum_three {M : Type*} [AddCommGroup M] (F : Fin 3 → M) :
    (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • F i) = F 0 - F 1 + F 2 := by
  rw [Fin.sum_univ_three]; norm_num; abel

private lemma altSum_four {M : Type*} [AddCommGroup M] (F : Fin 4 → M) :
    (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • F i) = F 0 - F 1 + F 2 - F 3 := by
  rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]; norm_num; abel

private lemma vecCons_removeNth_two {α : Type*} (a x y : α) :
    Matrix.vecCons a ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth ![x, y])) = ![a] :=
  funext fun k ↦ by fin_cases k; rfl

private lemma vecCons_removeNth_three_00 {α : Type*} (a x y z : α) :
    Matrix.vecCons a ((0 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth ![x, y, z])) =
      ![a, z] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_three_01 {α : Type*} (a x y z : α) :
    Matrix.vecCons a ((1 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth ![x, y, z])) =
      ![a, y] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_three_11 {α : Type*} (a x y z : α) :
    Matrix.vecCons a ((1 : Fin 2).removeNth ((1 : Fin 2).castSucc.removeNth ![x, y, z])) =
      ![a, x] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_four_00 {α : Type*} (a x y z w : α) :
    Matrix.vecCons a ((0 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth ![x, y, z, w])) =
      ![a, z, w] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_four_01 {α : Type*} (a x y z w : α) :
    Matrix.vecCons a ((1 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth ![x, y, z, w])) =
      ![a, y, w] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_four_02 {α : Type*} (a x y z w : α) :
    Matrix.vecCons a ((2 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth ![x, y, z, w])) =
      ![a, y, z] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_four_11 {α : Type*} (a x y z w : α) :
    Matrix.vecCons a ((1 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth ![x, y, z, w])) =
      ![a, x, w] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_four_12 {α : Type*} (a x y z w : α) :
    Matrix.vecCons a ((2 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth ![x, y, z, w])) =
      ![a, x, z] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma vecCons_removeNth_four_22 {α : Type*} (a x y z w : α) :
    Matrix.vecCons a ((2 : Fin 3).removeNth ((2 : Fin 3).castSucc.removeNth ![x, y, z, w])) =
      ![a, x, y] :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma removeNth_two_zero {α : Type*} (x y : α) :
    (0 : Fin 2).removeNth ![x, y] = ![y] := funext fun i ↦ by fin_cases i; rfl

private lemma removeNth_two_one {α : Type*} (x y : α) :
    (1 : Fin 2).removeNth ![x, y] = ![x] := funext fun i ↦ by fin_cases i; rfl

private lemma removeNth_three_zero {α : Type*} (x y z : α) :
    (0 : Fin 3).removeNth ![x, y, z] = ![y, z] := funext fun i ↦ by fin_cases i <;> rfl

private lemma removeNth_three_one {α : Type*} (x y z : α) :
    (1 : Fin 3).removeNth ![x, y, z] = ![x, z] := funext fun i ↦ by fin_cases i <;> rfl

private lemma removeNth_three_two {α : Type*} (x y z : α) :
    (2 : Fin 3).removeNth ![x, y, z] = ![x, y] := funext fun i ↦ by fin_cases i <;> rfl

private lemma removeNth_four_zero {α : Type*} (x y z w : α) :
    (0 : Fin 4).removeNth ![x, y, z, w] = ![y, z, w] := funext fun i ↦ by fin_cases i <;> rfl

private lemma removeNth_four_one {α : Type*} (x y z w : α) :
    (1 : Fin 4).removeNth ![x, y, z, w] = ![x, z, w] := funext fun i ↦ by fin_cases i <;> rfl

private lemma removeNth_four_two {α : Type*} (x y z w : α) :
    (2 : Fin 4).removeNth ![x, y, z, w] = ![x, y, w] := funext fun i ↦ by fin_cases i <;> rfl

private lemma removeNth_four_three {α : Type*} (x y z w : α) :
    (3 : Fin 4).removeNth ![x, y, z, w] = ![x, y, z] := funext fun i ↦ by fin_cases i <;> rfl

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- Pointwise evaluation of `(dRelRB T tau mu 1 c).1.1` on `![x, y]`. -/
theorem dRelRB_one_fst_fst_apply (c : relRBCochain R g V h W 1) (x y : g) :
    (dRelRB T tau mu 1 c).1.1 ![x, y] = ⁅x, c.1.1 y⁆ - ⁅y, c.1.1 x⁆ - c.1.1 ⁅x, y⁆ := by
  rw [dRelRB_apply_fst, deltaLieRep_one_fst, TauCeti.LieModule.Cohomology.d_succ_apply,
    altSum_two, doubleSum_one, removeNth_two_zero, removeNth_two_one, vecCons_removeNth_two]
  simp [TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply]; abel

/-- Pointwise evaluation of `(dRelRB T tau mu 1 c).1.2` on `![x]` and `v`. -/
theorem dRelRB_one_fst_snd_apply (c : relRBCochain R g V h W 1) (x : g) (v : V) :
    (dRelRB T tau mu 1 c).1.2 ![x] v = -mu v (c.1.1 x) + ⁅x, c.1.2 v⁆ - c.1.2 ⁅x, v⁆ :=
  deltaLieRep_one_snd_apply mu c.1 ![x] v

/-- Pointwise evaluation of `(dRelRB T tau mu 1 c).2` on `![v]`. -/
theorem dRelRB_one_snd_apply (c : relRBCochain R g V h W 1) (v : V) :
    (dRelRB T tau mu 1 c).2 ![v] = -c.1.1 (T v) + tau (c.1.2 v) := by
  rw [dRelRB_apply_snd, dRelRBOp_one, LinearMap.zero_apply, zero_add, hMap_one_apply]; rfl

/-- Characterization of 1-cocycles `(f_h, f_W)` in `LinearMap.ker (dRelRB T tau mu 1)`:
`d_CE f_h = 0`, `-μ(v) f_h(x) + ⁅x, f_W v⁆ - f_W ⁅x, v⁆ = 0`, and `-f_h (T v) + τ (f_W v) = 0`. -/
theorem mem_ker_dRelRB_one_iff (c : relRBCochain R g V h W 1) :
    c ∈ LinearMap.ker (dRelRB T tau mu 1) ↔
      TauCeti.LieModule.Cohomology.d R g h 1
          ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g h).symm c.1.1) = 0 ∧
        (∀ (x : g) (v : V), -mu v (c.1.1 x) + ⁅x, c.1.2 v⁆ - c.1.2 ⁅x, v⁆ = 0) ∧
        (∀ v : V, -c.1.1 (T v) + tau (c.1.2 v) = 0) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.ext_iff, dRelRB_apply_fst, deltaLieRep_one_fst,
    Prod.fst_zero, Prod.fst_zero, Prod.snd_zero, Prod.snd_zero, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hW, hT⟩ ↦ ⟨fun x v ↦ ?_, fun v ↦ ?_⟩,
    fun ⟨hW, hT⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← dRelRB_one_fst_snd_apply T tau mu c x v, dRelRB_apply_fst, hW]; rfl
  · rw [← dRelRB_one_snd_apply T tau mu c v, hT]; rfl
  · ext x v; rw [vecOne_eq x, deltaLieRep_one_snd_apply]; exact hW (x 0) v
  · ext v; rw [vecOne_eq v, dRelRB_one_snd_apply]; exact hT (v 0)

/-- Fully pointwise characterization of 1-cocycles in `LinearMap.ker (dRelRB T tau mu 1)`. -/
theorem mem_ker_dRelRB_one_iff_pointwise (c : relRBCochain R g V h W 1) :
    c ∈ LinearMap.ker (dRelRB T tau mu 1) ↔
      (∀ x y : g, ⁅x, c.1.1 y⁆ - ⁅y, c.1.1 x⁆ - c.1.1 ⁅x, y⁆ = 0) ∧
        (∀ (x : g) (v : V), -mu v (c.1.1 x) + ⁅x, c.1.2 v⁆ - c.1.2 ⁅x, v⁆ = 0) ∧
        (∀ v : V, -c.1.1 (T v) + tau (c.1.2 v) = 0) := by
  rw [mem_ker_dRelRB_one_iff]
  refine and_congr_left fun _ ↦ ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · rw [← dRelRB_one_fst_fst_apply T tau mu c x y, dRelRB_apply_fst, deltaLieRep_one_fst, h]; rfl
  · ext v
    rw [vecTwo_eq v, ← deltaLieRep_one_fst mu c.1, ← dRelRB_apply_fst T tau mu 1 c,
      dRelRB_one_fst_fst_apply]
    exact h (v 0) (v 1)

/-- Pointwise evaluation of `(dRelRB T tau mu 2 c).1.1` on `![x, y, z]`. -/
theorem dRelRB_two_fst_fst_apply (c : relRBCochain R g V h W 2) (x y z : g) :
    (dRelRB T tau mu 2 c).1.1 ![x, y, z] =
      ⁅x, c.1.1 ![y, z]⁆ - ⁅y, c.1.1 ![x, z]⁆ + ⁅z, c.1.1 ![x, y]⁆ -
        c.1.1 ![⁅x, y⁆, z] + c.1.1 ![⁅x, z⁆, y] - c.1.1 ![⁅y, z⁆, x] := by
  rw [dRelRB_apply_fst, deltaLieRep_succ_fst, TauCeti.LieModule.Cohomology.d_succ_apply,
    altSum_three, doubleSum_two, removeNth_three_zero, removeNth_three_one, removeNth_three_two,
    vecCons_removeNth_three_00, vecCons_removeNth_three_01, vecCons_removeNth_three_11]
  have hv0 : (![x, y, z] : Fin 3 → g) 0 = x := rfl
  have hv1 : (![x, y, z] : Fin 3 → g) 1 = y := rfl
  have hv2 : (![x, y, z] : Fin 3 → g) 2 = z := rfl
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    hv0, hv1, hv2]; abel

/-- Pointwise evaluation of `(dRelRB T tau mu 2 c).1.2` on `![x, y]` and `u`. -/
theorem dRelRB_two_fst_snd_apply (c : relRBCochain R g V h W 2) (x y : g) (u : V) :
    (dRelRB T tau mu 2 c).1.2 ![x, y] u =
      -c.1.2 ![⁅x, y⁆] u + mu u (c.1.1 ![x, y]) +
        ⁅x, c.1.2 ![y] u⁆ - c.1.2 ![y] ⁅x, u⁆ - ⁅y, c.1.2 ![x] u⁆ + c.1.2 ![x] ⁅y, u⁆ := by
  rw [dRelRB_apply_fst, deltaLieRep_succ_snd_apply, doubleSum_one, altSum_two,
    removeNth_two_zero, removeNth_two_one, vecCons_removeNth_two]
  norm_num; abel

/-- Pointwise evaluation of `(dRelRB T tau mu 2 c).2` on `![u, v]`. -/
theorem dRelRB_two_snd_apply (c : relRBCochain R g V h W 2) (u v : V) :
    (dRelRB T tau mu 2 c).2 ![u, v] =
      ⁅T u, c.2 ![v]⁆ - ⁅T v, c.2 ![u]⁆ - tau (mu u (c.2 ![v])) + tau (mu v (c.2 ![u])) -
        c.2 ![⁅T u, v⁆ - ⁅T v, u⁆] + c.1.1 ![T u, T v] +
        tau (c.1.2 ![T v] u) - tau (c.1.2 ![T u] v) := by
  have hT2 : T ∘ ![u, v] = ![T u, T v] := funext fun k ↦ by fin_cases k <;> rfl
  have hT1v : T ∘ ![v] = ![T v] := funext fun k ↦ by fin_cases k; rfl
  have hT1u : T ∘ ![u] = ![T u] := funext fun k ↦ by fin_cases k; rfl
  rw [dRelRB_apply_snd, add_apply, dRelRBOp_succ_apply, hMap_succ_apply, altSum_two,
    doubleSum_one, altSum_two, removeNth_two_zero, removeNth_two_one, hT2, hT1v, hT1u,
    vecCons_removeNth_two]
  norm_num; abel

/-- Combined componentwise formula for `dRelRB T tau mu 2 c`. -/
theorem dRelRB_two_apply (c : relRBCochain R g V h W 2) :
    (∀ x y z : g, (dRelRB T tau mu 2 c).1.1 ![x, y, z] =
        ⁅x, c.1.1 ![y, z]⁆ - ⁅y, c.1.1 ![x, z]⁆ + ⁅z, c.1.1 ![x, y]⁆ -
          c.1.1 ![⁅x, y⁆, z] + c.1.1 ![⁅x, z⁆, y] - c.1.1 ![⁅y, z⁆, x]) ∧
      (∀ (x y : g) (u : V), (dRelRB T tau mu 2 c).1.2 ![x, y] u =
        -c.1.2 ![⁅x, y⁆] u + mu u (c.1.1 ![x, y]) +
          ⁅x, c.1.2 ![y] u⁆ - c.1.2 ![y] ⁅x, u⁆ - ⁅y, c.1.2 ![x] u⁆ + c.1.2 ![x] ⁅y, u⁆) ∧
      (∀ u v : V, (dRelRB T tau mu 2 c).2 ![u, v] =
        ⁅T u, c.2 ![v]⁆ - ⁅T v, c.2 ![u]⁆ - tau (mu u (c.2 ![v])) + tau (mu v (c.2 ![u])) -
          c.2 ![⁅T u, v⁆ - ⁅T v, u⁆] + c.1.1 ![T u, T v] +
          tau (c.1.2 ![T v] u) - tau (c.1.2 ![T u] v)) :=
  ⟨dRelRB_two_fst_fst_apply T tau mu c, dRelRB_two_fst_snd_apply T tau mu c,
    dRelRB_two_snd_apply T tau mu c⟩

/-- Explicit componentwise characterization of 2-cocycles `(ω, ϖ, χ)` in
`LinearMap.ker (dRelRB T tau mu 2)`. -/
theorem mem_ker_dRelRB_two_iff (c : relRBCochain R g V h W 2) :
    c ∈ LinearMap.ker (dRelRB T tau mu 2) ↔
      (∀ x y z : g,
        ⁅x, c.1.1 ![y, z]⁆ - ⁅y, c.1.1 ![x, z]⁆ + ⁅z, c.1.1 ![x, y]⁆ -
          c.1.1 ![⁅x, y⁆, z] + c.1.1 ![⁅x, z⁆, y] - c.1.1 ![⁅y, z⁆, x] = 0) ∧
      (∀ (x y : g) (u : V),
        -c.1.2 ![⁅x, y⁆] u + mu u (c.1.1 ![x, y]) +
          ⁅x, c.1.2 ![y] u⁆ - c.1.2 ![y] ⁅x, u⁆ - ⁅y, c.1.2 ![x] u⁆ + c.1.2 ![x] ⁅y, u⁆ = 0) ∧
      (∀ u v : V,
        ⁅T u, c.2 ![v]⁆ - ⁅T v, c.2 ![u]⁆ - tau (mu u (c.2 ![v])) + tau (mu v (c.2 ![u])) -
          c.2 ![⁅T u, v⁆ - ⁅T v, u⁆] + c.1.1 ![T u, T v] +
          tau (c.1.2 ![T v] u) - tau (c.1.2 ![T u] v) = 0) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.ext_iff, Prod.fst_zero, Prod.fst_zero, Prod.snd_zero,
    Prod.snd_zero]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun x y z ↦ ?_, fun x y u ↦ ?_, fun u v ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [← dRelRB_two_fst_fst_apply T tau mu c x y z, h1]; rfl
  · rw [← dRelRB_two_fst_snd_apply T tau mu c x y u, h2]; rfl
  · rw [← dRelRB_two_snd_apply T tau mu c u v, h3]; rfl
  · ext v; rw [vecThree_eq v, dRelRB_two_fst_fst_apply]; exact h1 (v 0) (v 1) (v 2)
  · ext v u; rw [vecTwo_eq v, dRelRB_two_fst_snd_apply]; exact h2 (v 0) (v 1) u
  · ext v; rw [vecTwo_eq v, dRelRB_two_snd_apply]; exact h3 (v 0) (v 1)

/-- Pointwise evaluation of `(dRelRB T tau mu 3 c).1.1` on `![x, y, z, w]`. -/
theorem dRelRB_three_fst_fst_apply (c : relRBCochain R g V h W 3) (x y z w : g) :
    (dRelRB T tau mu 3 c).1.1 ![x, y, z, w] =
      ⁅x, c.1.1 ![y, z, w]⁆ - ⁅y, c.1.1 ![x, z, w]⁆ + ⁅z, c.1.1 ![x, y, w]⁆ -
        ⁅w, c.1.1 ![x, y, z]⁆ - c.1.1 ![⁅x, y⁆, z, w] + c.1.1 ![⁅x, z⁆, y, w] -
        c.1.1 ![⁅x, w⁆, y, z] - c.1.1 ![⁅y, z⁆, x, w] + c.1.1 ![⁅y, w⁆, x, z] -
        c.1.1 ![⁅z, w⁆, x, y] := by
  rw [dRelRB_apply_fst, deltaLieRep_succ_fst, TauCeti.LieModule.Cohomology.d_succ_apply,
    altSum_four, doubleSum_three, removeNth_four_zero, removeNth_four_one, removeNth_four_two,
    removeNth_four_three, vecCons_removeNth_four_00, vecCons_removeNth_four_01,
    vecCons_removeNth_four_02, vecCons_removeNth_four_11, vecCons_removeNth_four_12,
    vecCons_removeNth_four_22]
  have hv0 : (![x, y, z, w] : Fin 4 → g) 0 = x := rfl
  have hv1 : (![x, y, z, w] : Fin 4 → g) 1 = y := rfl
  have hv2 : (![x, y, z, w] : Fin 4 → g) 2 = z := rfl
  have hv3 : (![x, y, z, w] : Fin 4 → g) 3 = w := rfl
  have hcs2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
  have hs2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
  simp only [Fin.castSucc_zero, Fin.castSucc_one, hcs2, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2, hv0, hv1, hv2, hv3]; abel

/-- Pointwise evaluation of `(dRelRB T tau mu 3 c).1.2` on `![x, y, z]` and `u`. -/
theorem dRelRB_three_fst_snd_apply (c : relRBCochain R g V h W 3) (x y z : g) (u : V) :
    (dRelRB T tau mu 3 c).1.2 ![x, y, z] u =
      -c.1.2 ![⁅x, y⁆, z] u + c.1.2 ![⁅x, z⁆, y] u - c.1.2 ![⁅y, z⁆, x] u -
        mu u (c.1.1 ![x, y, z]) + ⁅x, c.1.2 ![y, z] u⁆ - c.1.2 ![y, z] ⁅x, u⁆ -
        ⁅y, c.1.2 ![x, z] u⁆ + c.1.2 ![x, z] ⁅y, u⁆ + ⁅z, c.1.2 ![x, y] u⁆ -
        c.1.2 ![x, y] ⁅z, u⁆ := by
  rw [dRelRB_apply_fst, deltaLieRep_succ_snd_apply, doubleSum_two, altSum_three,
    removeNth_three_zero, removeNth_three_one, removeNth_three_two, vecCons_removeNth_three_00,
    vecCons_removeNth_three_01, vecCons_removeNth_three_11]
  norm_num; abel

/-- Pointwise evaluation of `(dRelRB T tau mu 3 c).2` on `![v₁, v₂, v₃]`. -/
theorem dRelRB_three_snd_apply (c : relRBCochain R g V h W 3) (v₁ v₂ v₃ : V) :
    (dRelRB T tau mu 3 c).2 ![v₁, v₂, v₃] =
      ⁅T v₁, c.2 ![v₂, v₃]⁆ - ⁅T v₂, c.2 ![v₁, v₃]⁆ + ⁅T v₃, c.2 ![v₁, v₂]⁆ -
        tau (mu v₁ (c.2 ![v₂, v₃])) + tau (mu v₂ (c.2 ![v₁, v₃])) -
        tau (mu v₃ (c.2 ![v₁, v₂])) - c.2 ![⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆, v₃] +
        c.2 ![⁅T v₁, v₃⁆ - ⁅T v₃, v₁⁆, v₂] - c.2 ![⁅T v₂, v₃⁆ - ⁅T v₃, v₂⁆, v₁] -
        c.1.1 ![T v₁, T v₂, T v₃] + tau (c.1.2 ![T v₂, T v₃] v₁) -
        tau (c.1.2 ![T v₁, T v₃] v₂) + tau (c.1.2 ![T v₁, T v₂] v₃) := by
  have hT3 : T ∘ ![v₁, v₂, v₃] = ![T v₁, T v₂, T v₃] := funext fun k ↦ by fin_cases k <;> rfl
  have hT23 : T ∘ ![v₂, v₃] = ![T v₂, T v₃] := funext fun k ↦ by fin_cases k <;> rfl
  have hT13 : T ∘ ![v₁, v₃] = ![T v₁, T v₃] := funext fun k ↦ by fin_cases k <;> rfl
  have hT12 : T ∘ ![v₁, v₂] = ![T v₁, T v₂] := funext fun k ↦ by fin_cases k <;> rfl
  rw [dRelRB_apply_snd, add_apply, dRelRBOp_succ_apply, hMap_succ_apply, altSum_three,
    doubleSum_two, altSum_three, removeNth_three_zero, removeNth_three_one, removeNth_three_two,
    hT3, hT23, hT13, hT12, vecCons_removeNth_three_00, vecCons_removeNth_three_01,
    vecCons_removeNth_three_11]
  norm_num; abel

/-- Explicit componentwise characterization of 3-cocycles `((f_h, f_W), θ)` in
`LinearMap.ker (dRelRB T tau mu 3)`. -/
theorem mem_ker_dRelRB_three_iff (c : relRBCochain R g V h W 3) :
    c ∈ LinearMap.ker (dRelRB T tau mu 3) ↔
      (∀ x y z w : g,
        ⁅x, c.1.1 ![y, z, w]⁆ - ⁅y, c.1.1 ![x, z, w]⁆ + ⁅z, c.1.1 ![x, y, w]⁆ -
          ⁅w, c.1.1 ![x, y, z]⁆ - c.1.1 ![⁅x, y⁆, z, w] + c.1.1 ![⁅x, z⁆, y, w] -
          c.1.1 ![⁅x, w⁆, y, z] - c.1.1 ![⁅y, z⁆, x, w] + c.1.1 ![⁅y, w⁆, x, z] -
          c.1.1 ![⁅z, w⁆, x, y] = 0) ∧
      (∀ (x y z : g) (u : V),
        -c.1.2 ![⁅x, y⁆, z] u + c.1.2 ![⁅x, z⁆, y] u - c.1.2 ![⁅y, z⁆, x] u -
          mu u (c.1.1 ![x, y, z]) + ⁅x, c.1.2 ![y, z] u⁆ - c.1.2 ![y, z] ⁅x, u⁆ -
          ⁅y, c.1.2 ![x, z] u⁆ + c.1.2 ![x, z] ⁅y, u⁆ + ⁅z, c.1.2 ![x, y] u⁆ -
          c.1.2 ![x, y] ⁅z, u⁆ = 0) ∧
      (∀ v₁ v₂ v₃ : V,
        ⁅T v₁, c.2 ![v₂, v₃]⁆ - ⁅T v₂, c.2 ![v₁, v₃]⁆ + ⁅T v₃, c.2 ![v₁, v₂]⁆ -
          tau (mu v₁ (c.2 ![v₂, v₃])) + tau (mu v₂ (c.2 ![v₁, v₃])) -
          tau (mu v₃ (c.2 ![v₁, v₂])) - c.2 ![⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆, v₃] +
          c.2 ![⁅T v₁, v₃⁆ - ⁅T v₃, v₁⁆, v₂] - c.2 ![⁅T v₂, v₃⁆ - ⁅T v₃, v₂⁆, v₁] -
          c.1.1 ![T v₁, T v₂, T v₃] + tau (c.1.2 ![T v₂, T v₃] v₁) -
          tau (c.1.2 ![T v₁, T v₃] v₂) + tau (c.1.2 ![T v₁, T v₂] v₃) = 0) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.ext_iff, Prod.fst_zero, Prod.fst_zero, Prod.snd_zero,
    Prod.snd_zero]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun x y z w ↦ ?_, fun x y z u ↦ ?_, fun v₁ v₂ v₃ ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [← dRelRB_three_fst_fst_apply T tau mu c x y z w, h1]; rfl
  · rw [← dRelRB_three_fst_snd_apply T tau mu c x y z u, h2]; rfl
  · rw [← dRelRB_three_snd_apply T tau mu c v₁ v₂ v₃, h3]; rfl
  · ext v; rw [vecFour_eq v, dRelRB_three_fst_fst_apply]; exact h1 (v 0) (v 1) (v 2) (v 3)
  · ext v u; rw [vecThree_eq v, dRelRB_three_fst_snd_apply]; exact h2 (v 0) (v 1) (v 2) u
  · ext v; rw [vecThree_eq v, dRelRB_three_snd_apply]; exact h3 (v 0) (v 1) (v 2)

end LowDegree

end Papers.arxiv_2108_08294
