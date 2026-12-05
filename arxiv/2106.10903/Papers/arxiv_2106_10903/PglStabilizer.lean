module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Yan, Junling Zhou, "Infinite
   Families of Linear Codes Supporting More t-Designs", arXiv:2106.10903,
   https://arxiv.org/abs/2106.10903, DOI: https://doi.org/10.1109/tit.2022.3156072. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.CircleGeometry.MinkowskiPlane.ProjectiveLine
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Setwise Stabilizer $\mathrm{Stab}_{U_{q+1}} \le \mathrm{PGL}(2, q^2)$

This module formalizes the projective-group stabilizer theory underlying Section 5.2 of
Qianqian Yan and Junling Zhou (`arXiv:2106.10903`) over finite fields $F = \mathrm{GF}(q)$ and
$E = \mathrm{GF}(q^2)$ with $q = 2^m$:
1. The projective embedding `unitCircleToProj` of $U_{q+1}$ into $\mathbb{P}_E(E^2)$, its image
   `unitCircleProjSet`, the setwise stabilizer `stabUnitCircle` in $\mathrm{PGL}(2, E)$, and its
   faithful induced action on $U_{q+1}$.
2. The canonical embedding `pglMap` of $\mathrm{PGL}(2, F)$ into $\mathrm{PGL}(2, E)$, conjugacy of
   `pglMap.range` and `stabUnitCircle` in $\mathrm{PGL}(2, E)$, the equivariant equivalence
   `(stabUnitCircleMulEquivPGL, unitCircleEquivProjLine)`, and $3$-fold transitivity /
   $3$-homogeneity on $U_{q+1}$ (`Proposition 5.7`).
3. Generation of `stabUnitCircle` by rotations `stabRot`, inversion `stabInv`, and Möbius maps
   `stabMobius` (`Lemma 5.6`).

The Section 5.3 fixed-point/cycle classification and Alltop short-orbit family live in
`Papers.arxiv_2106_10903.PglAlltop` and `Papers.arxiv_2106_10903.PglAlltopCount`.

## Main declarations

* `instFintypeProjectiveLine`, `unitCircleToProj`, `unitCircleProjSet`, `stabUnitCircle`,
  `instMulActionStabUnitCircle`, `stabUnitCircle_faithfulSMul`
* `pglMap`, `exists_conj_pglMap_range_eq_stabUnitCircle`, `stabUnitCircleMulEquivPGL`,
  `unitCircleEquivProjLine`, `exists_stabUnitCircle_image_eq_of_card_three`
* `stabRot`, `stabInv`, `stabMobius`, `stabGenerators`, `closure_stabGenerators_eq_top`,
  `stabUnitCircle_eq_closure`

## Source correspondence

* `main.tex`, Subsection 5.2, lines 834–847:
  - Definition of $\mathrm{Stab}_{U_{q+1}}$ (line 834): `unitCircleToProj`, `unitCircleProjSet`,
    `stabUnitCircle`, `instMulActionStabUnitCircle`.
  - Lemma ``: `stabRot`, `stabInv`, `stabMobius`, `stabGenerators`,
    `closure_stabGenerators_eq_top`, `stabUnitCircle_eq_closure`.
  - Proposition ``: `pglMap`, `exists_conj_pglMap_range_eq_stabUnitCircle`,
    `stabUnitCircleMulEquivPGL`, `unitCircleEquivProjLine`, `unitCircleEquivProjLine_smul`,
    `stabUnitCircle_isMultiplyPretransitive_three`,
    `exists_stabUnitCircle_image_eq_of_card_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10903

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

/-- Scoped `Fintype` structure on the projective line `ℙ F (Fin 2 → F)` over a finite field. -/
noncomputable scoped instance instFintypeProjectiveLine (F : Type*) [Field F] [Fintype F] :
    Fintype (ℙ F (Fin 2 → F)) :=
  Fintype.ofFinite (ℙ F (Fin 2 → F))

/-! ### 1. Projective Embedding of $U_{q+1}$ and the Setwise Stabilizer $\mathrm{Stab}_{U_{q+1}}$ -/

section UnitCircleStabilizer

variable {F E : Type*} [Fintype F] [Field E]

variable (F E) in
/-- Embedding of the $(|F| + 1)$-st roots of unity $U_{|F|+1} \le E^\times$ into $\mathbb{P}_E(E^2)$
sending $u \mapsto [u : 1]$. -/
@[expose] def unitCircleToProj : rootsOfUnity (Fintype.card F + 1) E ↪ ℙ E (Fin 2 → E) where
  toFun u := Projectivization.mk E ![((u : Eˣ) : E), 1] (by simp)
  inj' u₁ u₂ h := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp h
    have hc1 : c = 1 := by simpa using congrFun hc 1
    exact (rootsOfUnity.coe_injective (by simpa [hc1] using congrFun hc 0)).symm

variable (F E) in
theorem unitCircleToProj_def (u : rootsOfUnity (Fintype.card F + 1) E) :
    unitCircleToProj F E u = Projectivization.mk E ![((u : Eˣ) : E), 1] (by simp) := rfl

@[grind =]
theorem unitCircleToProj_eq_projChart (u : rootsOfUnity (Fintype.card F + 1) E) :
    unitCircleToProj F E u = CircleGeometry.projChart (((u : Eˣ) : E)) := by
  rw [unitCircleToProj_def, CircleGeometry.projChart_def]

variable (F E) in
/-- The image of $U_{|F|+1}$ inside $\mathbb{P}_E(E^2)$ under `unitCircleToProj`. -/
@[expose] def unitCircleProjSet : Set (ℙ E (Fin 2 → E)) := Set.range (unitCircleToProj F E)

variable (F E) in
theorem unitCircleProjSet_def : unitCircleProjSet F E = Set.range (unitCircleToProj F E) := rfl

@[simp, grind =]
theorem mem_unitCircleProjSet_iff {p : ℙ E (Fin 2 → E)} :
    p ∈ unitCircleProjSet F E ↔
      ∃ u : rootsOfUnity (Fintype.card F + 1) E, unitCircleToProj F E u = p := Iff.rfl

theorem unitCircleToProj_mem_unitCircleProjSet (u : rootsOfUnity (Fintype.card F + 1) E) :
    unitCircleToProj F E u ∈ unitCircleProjSet F E := ⟨u, rfl⟩

variable (F E) in
/-- The setwise stabilizer $\mathrm{Stab}_{U_{|F|+1}} \le \mathrm{PGL}(2, E)$ of
`unitCircleProjSet F E` under the projective action on $\mathbb{P}_E(E^2)$. -/
@[expose] def stabUnitCircle : Subgroup PGL(2, E) :=
  MulAction.stabilizer PGL(2, E) (unitCircleProjSet F E)

variable (F E) in
theorem stabUnitCircle_def :
    stabUnitCircle F E = MulAction.stabilizer PGL(2, E) (unitCircleProjSet F E) := rfl

@[grind =]
theorem mem_stabUnitCircle_iff {g : PGL(2, E)} :
    g ∈ stabUnitCircle F E ↔ g • unitCircleProjSet F E = unitCircleProjSet F E := Iff.rfl

variable (F E) in
/-- Induced left action of `stabUnitCircle F E` on `rootsOfUnity (Fintype.card F + 1) E` pulled back
along the injective map `unitCircleToProj F E`. -/
noncomputable instance instMulActionStabUnitCircle :
    MulAction (stabUnitCircle F E) (rootsOfUnity (Fintype.card F + 1) E) where
  smul g u := Classical.choose
    ((MulAction.mem_stabilizer_set.mp g.2 (unitCircleToProj F E u)).mpr ⟨u, rfl⟩)
  one_smul u := (unitCircleToProj F E).injective <|
    (Classical.choose_spec ((MulAction.mem_stabilizer_set.mp (1 : stabUnitCircle F E).2
      (unitCircleToProj F E u)).mpr ⟨u, rfl⟩)).trans (one_smul PGL(2, E) _)
  mul_smul g₁ g₂ u := (unitCircleToProj F E).injective <| by
    let h₁₂ := Classical.choose_spec
      ((MulAction.mem_stabilizer_set.mp (g₁ * g₂).2 (unitCircleToProj F E u)).mpr ⟨u, rfl⟩)
    let u₂ := Classical.choose
      ((MulAction.mem_stabilizer_set.mp g₂.2 (unitCircleToProj F E u)).mpr ⟨u, rfl⟩)
    let h₂ := Classical.choose_spec
      ((MulAction.mem_stabilizer_set.mp g₂.2 (unitCircleToProj F E u)).mpr ⟨u, rfl⟩)
    let h₁ := Classical.choose_spec
      ((MulAction.mem_stabilizer_set.mp g₁.2 (unitCircleToProj F E u₂)).mpr ⟨u₂, rfl⟩)
    exact h₁₂.trans ((mul_smul g₁.1 g₂.1 _).trans ((congrArg (g₁.1 • ·) h₂.symm).trans h₁.symm))

@[simp, grind =]
theorem unitCircleToProj_smul
    (g : stabUnitCircle F E) (u : rootsOfUnity (Fintype.card F + 1) E) :
    unitCircleToProj F E (g • u) = g.1 • unitCircleToProj F E u :=
  Classical.choose_spec
    ((MulAction.mem_stabilizer_set.mp g.2 (unitCircleToProj F E u)).mpr ⟨u, rfl⟩)

end UnitCircleStabilizer

/-! ### Finite-Field Characteristic-2 and Unit-Circle Cardinality Helpers -/

section FiniteFieldHelpers

private lemma pgl_pos_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : 1 ≤ k := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  by_contra hk; obtain rfl : k = 0 := by omega
  simp at hK; omega

private lemma pgl_two_le_card_of_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : 2 ≤ Fintype.card K :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (pgl_pos_of_card_eq_two_pow hK)
    _ = Fintype.card K := hK.symm

private lemma pgl_charP_two_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : CharP K 2 := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card K p
  have hdvd : p ∣ 2 ^ k := hK ▸ hn ▸ dvd_pow_self p n.ne_zero
  have hp2 : p = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hp hdvd)).resolve_left hp.ne_one
  exact hp2 ▸ inferInstance

private lemma pgl_add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (a b : R) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq', ← pow_mul, ← pow_mul, two_mul,
      CharTwo.add_self_eq_zero, zero_mul, add_zero]

private lemma pgl_card_rootsOfUnity_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    Nat.card (rootsOfUnity (Fintype.card F + 1) E) = Fintype.card F + 1 := by
  classical
  have hq2 : 2 ≤ Fintype.card F := pgl_two_le_card_of_eq_two_pow hF
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hsq1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
  let _ : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  let φ : Eˣ →* Eˣ := powMonoidHom (Fintype.card F + 1)
  have hker : φ.ker = rootsOfUnity (Fintype.card F + 1) E :=
    (rootsOfUnity_eq_ker (M := E) (k := Fintype.card F + 1)).symm
  have hrange_le : φ.range ≤ rootsOfUnity (Fintype.card F - 1) E := by
    rintro _ ⟨u, rfl⟩
    rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul]
    have hmul : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card Eˣ := by
      rw [Fintype.card_units, hE, ← hF]; zify [hq1, hsq1]; ring
    rw [hmul, pow_card_eq_one]
  have hle₁ : Nat.card (rootsOfUnity (Fintype.card F + 1) E) ≤ Fintype.card F + 1 :=
    card_rootsOfUnity _ _
  have hle₂ : Nat.card φ.range ≤ Fintype.card F - 1 :=
    (Subgroup.card_le_of_le hrange_le).trans (card_rootsOfUnity _ _)
  have hprod : Nat.card (rootsOfUnity (Fintype.card F + 1) E) * Nat.card φ.range =
      (Fintype.card F + 1) * (Fintype.card F - 1) := by
    have h1 := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker,
      Nat.card_eq_fintype_card (α := Eˣ), Fintype.card_units, hE, ← hF] at h1
    exact h1.trans (by zify [hq1, hsq1]; ring)
  by_contra hne
  have hlt : Nat.card (rootsOfUnity (Fintype.card F + 1) E) ≤ Fintype.card F := by omega
  have hmul_le := Nat.mul_le_mul hlt hle₂
  have hsub_pos : 1 ≤ Fintype.card F - 1 := by omega
  nlinarith

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, the action of `stabUnitCircle F E` on
`rootsOfUnity (Fintype.card F + 1) E` is faithful. -/
theorem stabUnitCircle_faithfulSMul {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    FaithfulSMul (stabUnitCircle F E) (rootsOfUnity (Fintype.card F + 1) E) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    classical
    have hq2 : 2 ≤ Fintype.card F := pgl_two_le_card_of_eq_two_pow hF
    have hcard : 3 ≤ Nat.card (rootsOfUnity (Fintype.card F + 1) E) := by
      rw [pgl_card_rootsOfUnity_eq hF hE]; omega
    let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
    let _ : Fintype (rootsOfUnity (Fintype.card F + 1) E) :=
      Fintype.ofFinite (rootsOfUnity (Fintype.card F + 1) E)
    have hfcard : 3 ≤ (Finset.univ : Finset (rootsOfUnity (Fintype.card F + 1) E)).card := by
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
    obtain ⟨s, _, hs3⟩ := Finset.exists_subset_card_eq hfcard
    obtain ⟨u₁, u₂, u₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hs3
    have hinj := (unitCircleToProj F E).injective
    have hp (u : rootsOfUnity (Fintype.card F + 1) E) :
        g₁.1 • unitCircleToProj F E u = g₂.1 • unitCircleToProj F E u := by
      rw [← unitCircleToProj_smul, ← unitCircleToProj_smul, h u]
    apply Subtype.ext
    exact (CircleGeometry.existsUnique_pgl_smul_three (hinj.ne h₁₂) (hinj.ne h₁₃) (hinj.ne h₂₃)
      ((MulAction.injective g₂.1).ne (hinj.ne h₁₂))
      ((MulAction.injective g₂.1).ne (hinj.ne h₁₃))
      ((MulAction.injective g₂.1).ne (hinj.ne h₂₃))).unique
      ⟨hp u₁, hp u₂, hp u₃⟩ ⟨rfl, rfl, rfl⟩

end FiniteFieldHelpers

/-! ### 2. Conjugacy of $\mathrm{Stab}_{U_{q+1}}$ with $\mathrm{PGL}(2, F)$ and $3$-Homogeneity -/

section PGLMap

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F E) in
/-- Canonical group homomorphism $\mathrm{PGL}(2, F) \to^* \mathrm{PGL}(2, E)$ induced by
`algebraMap F E`. -/
@[expose] def pglMap : PGL(2, F) →* PGL(2, E) :=
  Matrix.ProjGenLinGroup.map (algebraMap F E)

variable (F E) in
theorem pglMap_def : pglMap F E = Matrix.ProjGenLinGroup.map (algebraMap F E) := rfl

variable (F E) in
@[simp, grind =]
theorem pglMap_mk (g : GL (Fin 2) F) :
    pglMap F E (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap F E) g) := rfl

variable (F E) in
/-- Over any field extension $E / F$, the homomorphism `pglMap F E` is injective. -/
theorem pglMap_injective : Function.Injective (pglMap F E) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  have hx' : (Matrix.ProjGenLinGroup.mk (1 : GL (Fin 2) E) : PGL(2, E)) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap F E) g) := by
    simpa [pglMap_mk] using hx.symm
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hx'
  rw [one_mul] at hu
  have hinj := (algebraMap F E).injective
  have hmat := Matrix.ext_iff.mpr (Units.ext_iff.mp hu.symm)
  have hg01 : g 0 1 = 0 := hinj (by simpa [Matrix.GeneralLinearGroup.coe_scalar] using hmat 0 1)
  have hg10 : g 1 0 = 0 := hinj (by simpa [Matrix.GeneralLinearGroup.coe_scalar] using hmat 1 0)
  have hg00 : algebraMap F E (g 0 0) = u.1 := by
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using hmat 0 0
  have hg11 : g 1 1 = g 0 0 := hinj <| by
    have h11 : algebraMap F E (g 1 1) = u.1 := by
      simpa [Matrix.GeneralLinearGroup.coe_scalar] using hmat 1 1
    exact h11.trans hg00.symm
  have ha0 : g 0 0 ≠ 0 := fun h0 ↦ u.ne_zero (by simpa [h0] using hg00.symm)
  have hg_scal : g = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (g 0 0) ha0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, hg01, hg10, hg11]
  rw [hg_scal, Matrix.ProjGenLinGroup.mk_scalar]

variable (F E) in
private def pgl_vecExtend : (Fin 2 → F) →ₛₗ[algebraMap F E] (Fin 2 → E) where
  toFun v i := algebraMap F E (v i)
  map_add' _ _ := funext fun _ ↦ map_add (algebraMap F E) _ _
  map_smul' _ _ := funext fun _ ↦ map_mul (algebraMap F E) _ _

private lemma pgl_vecExtend_injective : Function.Injective (pgl_vecExtend F E) :=
  fun _ _ h ↦ funext fun i ↦ (algebraMap F E).injective (congrFun h i)

variable (F E) in
private def pgl_projExtend : ℙ F (Fin 2 → F) ↪ ℙ E (Fin 2 → E) where
  toFun := Projectivization.map (pgl_vecExtend F E) pgl_vecExtend_injective
  inj' p₁ p₂ h := by
    induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
    induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp h
    have hex : ∃ i : Fin 2, v₂ i ≠ 0 := by by_contra! hall; exact hv₂ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hci : c = algebraMap F E (v₁ i₀ / v₂ i₀) := by
      have h0 := congrFun hc i₀
      simp only [Pi.smul_apply, smul_eq_mul, pgl_vecExtend, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rwa [map_div₀, eq_div_iff ((map_ne_zero (algebraMap F E)).mpr hi₀)]
    refine (Projectivization.mk_eq_mk_iff' F v₁ v₂ hv₁ hv₂).mpr ⟨v₁ i₀ / v₂ i₀, funext fun j ↦ ?_⟩
    exact (algebraMap F E).injective (by simpa [pgl_vecExtend, hci] using congrFun hc j)

private lemma pgl_projExtend_smul (M : PGL(2, F)) (p : ℙ F (Fin 2 → F)) :
    pgl_projExtend F E (M • p) = pglMap F E M • pgl_projExtend F E p := by
  induction M using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  induction p using Projectivization.ind with | h v hv =>
  change Projectivization.map (pgl_vecExtend F E) pgl_vecExtend_injective
      (Matrix.ProjGenLinGroup.mk g • Projectivization.mk F v hv) =
    pglMap F E (Matrix.ProjGenLinGroup.mk g) •
      Projectivization.map (pgl_vecExtend F E) pgl_vecExtend_injective (Projectivization.mk F v hv)
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.map_mk, pglMap_mk, Projectivization.map_mk,
    Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext <| Fin.forall_fin_two.mpr
    ⟨by simp [pgl_vecExtend, Units.smul_def, Matrix.mulVec, dotProduct],
     by simp [pgl_vecExtend, Units.smul_def, Matrix.mulVec, dotProduct]⟩⟩

private lemma pgl_projExtend_projInfty :
    pgl_projExtend F E (CircleGeometry.projInfty F) = CircleGeometry.projInfty E := by
  rw [CircleGeometry.projInfty_def, CircleGeometry.projInfty_def]
  change Projectivization.map (pgl_vecExtend F E) pgl_vecExtend_injective
      (Projectivization.mk F ![1, 0] _) = Projectivization.mk E ![1, 0] _
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext <| Fin.forall_fin_two.mpr ⟨by simp [pgl_vecExtend], by simp [pgl_vecExtend]⟩⟩

private lemma pgl_projExtend_projChart (x : F) :
    pgl_projExtend F E (CircleGeometry.projChart x) =
      CircleGeometry.projChart (algebraMap F E x) := by
  rw [CircleGeometry.projChart_def, CircleGeometry.projChart_def]
  change Projectivization.map (pgl_vecExtend F E) pgl_vecExtend_injective
      (Projectivization.mk F ![x, 1] _) = Projectivization.mk E ![algebraMap F E x, 1] _
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext <| Fin.forall_fin_two.mpr ⟨by simp [pgl_vecExtend], by simp [pgl_vecExtend]⟩⟩

private lemma pgl_eq_projInfty_or_exists_projChart {K : Type*} [Field K] (p : ℙ K (Fin 2 → K)) :
    p = CircleGeometry.projInfty K ∨ ∃ x : K, p = CircleGeometry.projChart x := by
  induction p using Projectivization.ind with | h v hv =>
  by_cases hv1 : v 1 = 0
  · left; rw [CircleGeometry.projInfty_def]
    exact (Projectivization.mk_eq_mk_iff' K v ![1, 0] hv _).mpr
      ⟨v 0, funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp [hv1]⟩⟩
  · right; refine ⟨v 0 / v 1, ?_⟩; rw [CircleGeometry.projChart_def]
    exact (Projectivization.mk_eq_mk_iff' K v ![v 0 / v 1, 1] hv _).mpr
      ⟨v 1, funext <| Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel₀ _ hv1], by simp⟩⟩

private lemma pgl_stabilizer_range_projExtend :
    MulAction.stabilizer PGL(2, E) (Set.range (pgl_projExtend F E)) = (pglMap F E).range := by
  ext h
  rw [MulAction.mem_stabilizer_set, MonoidHom.mem_range]
  refine ⟨fun hh ↦ ?_, fun ⟨M, hM⟩ b ↦ ?_⟩
  · obtain ⟨q₁, hq₁⟩ := (hh (pgl_projExtend F E (CircleGeometry.projInfty F))).mpr ⟨_, rfl⟩
    obtain ⟨q₂, hq₂⟩ := (hh (pgl_projExtend F E (CircleGeometry.projChart 0))).mpr ⟨_, rfl⟩
    obtain ⟨q₃, hq₃⟩ := (hh (pgl_projExtend F E (CircleGeometry.projChart 1))).mpr ⟨_, rfl⟩
    have hinj := (pgl_projExtend F E).injective
    have hm_inj : Function.Injective (h • · : ℙ E (Fin 2 → E) → ℙ E (Fin 2 → E)) :=
      MulAction.injective h
    have hd₁₂ : q₁ ≠ q₂ := fun heq ↦ CircleGeometry.projInfty_ne_projZero (F := F) <|
      hinj <| hm_inj <| hq₁.symm.trans ((congrArg (pgl_projExtend F E) heq).trans hq₂)
    have hd₁₃ : q₁ ≠ q₃ := fun heq ↦ CircleGeometry.projInfty_ne_projOne (F := F) <|
      hinj <| hm_inj <| hq₁.symm.trans ((congrArg (pgl_projExtend F E) heq).trans hq₃)
    have hd₂₃ : q₂ ≠ q₃ := fun heq ↦ CircleGeometry.projZero_ne_projOne (F := F) <|
      hinj <| hm_inj <| hq₂.symm.trans ((congrArg (pgl_projExtend F E) heq).trans hq₃)
    obtain ⟨M, ⟨hM₁, hM₂, hM₃⟩, -⟩ := CircleGeometry.existsUnique_pgl_smul_three
      (CircleGeometry.projInfty_ne_projZero (F := F))
      (CircleGeometry.projInfty_ne_projOne (F := F))
      (CircleGeometry.projZero_ne_projOne (F := F)) hd₁₂ hd₁₃ hd₂₃
    refine ⟨M, inv_mul_eq_one.mp <| CircleGeometry.pgl_eq_one_of_fix_ref (F := E) ?_ ?_ ?_⟩
    · rw [mul_smul, ← pgl_projExtend_projInfty (F := F), ← hq₁, ← hM₁, pgl_projExtend_smul,
        inv_smul_smul]
    · rw [← CircleGeometry.projChart_zero, mul_smul, ← map_zero (algebraMap F E),
        ← pgl_projExtend_projChart, ← hq₂, ← hM₂, CircleGeometry.projChart_zero,
        pgl_projExtend_smul, inv_smul_smul]
    · rw [← CircleGeometry.projChart_one, mul_smul, ← map_one (algebraMap F E),
        ← pgl_projExtend_projChart, ← hq₃, ← hM₃, CircleGeometry.projChart_one,
        pgl_projExtend_smul, inv_smul_smul]
  · subst hM
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨M⁻¹ • p, by rw [pgl_projExtend_smul, map_inv, hp, inv_smul_smul]⟩,
      fun ⟨p, hp⟩ ↦ ⟨M • p, by rw [pgl_projExtend_smul, hp]⟩⟩

end PGLMap

section ConjugacyAndEquivariance

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}

omit [Fintype E] in
private lemma pgl_mem_range_algebraMap_iff (y : E) :
    y ∈ Set.range (algebraMap F E) ↔ y ^ Fintype.card F = y := by
  classical
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  let s₁ : Finset E := Finset.univ.image (algebraMap F E)
  let P : Polynomial E := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hdeg : P.natDegree = Fintype.card F := Polynomial.natDegree_X_pow_sub_X hq1
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  let s₂ : Finset E := P.roots.toFinset
  have hsub : s₁ ⊆ s₂ := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hcard₁ : s₁.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
  have hcard₂ : s₂.card ≤ Fintype.card F :=
    (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg.le)
  have heq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hsub (hcard₂.trans_eq hcard₁.symm)
  simpa [s₁, s₂, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, P, sub_eq_zero] using
    (show y ∈ s₁ ↔ y ∈ s₂ by rw [heq])

private lemma pgl_exists_cayley_smul_eq
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    ∃ c : PGL(2, E), c • Set.range (pgl_projExtend F E) = unitCircleProjSet F E := by
  classical
  have _ : CharP E 2 :=
    pgl_charP_two_of_card_eq_two_pow (by rw [hE, ← pow_mul] : Fintype.card E = 2 ^ (m * 2))
  have hq2 : 2 ≤ Fintype.card F := pgl_two_le_card_of_eq_two_pow hF
  have hlt : (Finset.univ.image (algebraMap F E)).card < (Finset.univ : Finset E).card := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ,
      Finset.card_univ, hE, ← hF]; nlinarith
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hγ_range : γ ∉ Set.range (algebraMap F E) := by simpa using hγ
  have hγ_pow_ne : γ ^ Fintype.card F ≠ γ :=
    mt (pgl_mem_range_algebraMap_iff (F := F) γ).mpr hγ_range
  have hγ_pow_sq : (γ ^ Fintype.card F) ^ Fintype.card F = γ := by
    rw [← pow_mul, ← sq, hF, ← hE]; exact FiniteField.pow_card γ
  let C : Matrix (Fin 2) (Fin 2) E := Matrix.of ![![1, γ], ![1, γ ^ Fintype.card F]]
  have hdetC : C.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simpa [C, sub_eq_zero, eq_comm] using hγ_pow_ne
  let gC : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk'' C (isUnit_iff_ne_zero.mpr hdetC)
  let c : PGL(2, E) := Matrix.ProjGenLinGroup.mk gC
  have hmap_mem : ∀ p : ℙ F (Fin 2 → F), c • pgl_projExtend F E p ∈ unitCircleProjSet F E := by
    intro p
    let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
    rcases pgl_eq_projInfty_or_exists_projChart p with rfl | ⟨x, rfl⟩
    · rw [pgl_projExtend_projInfty]
      refine ⟨1, ?_⟩
      change unitCircleToProj F E 1 = Matrix.ProjGenLinGroup.mk gC • CircleGeometry.projInfty E
      rw [unitCircleToProj_def, CircleGeometry.projInfty_def, Projectivization.PGL.mk_smul_mk,
        Projectivization.mk_eq_mk_iff']
      exact ⟨1, funext <| Fin.forall_fin_two.mpr
        ⟨by simp [gC, C, Units.smul_def], by simp [gC, C, Units.smul_def]⟩⟩
    · rw [pgl_projExtend_projChart]
      let xE : E := algebraMap F E x
      have hxγ : xE + γ ≠ 0 := fun h0 ↦ hγ_range ⟨x, CharTwo.add_eq_zero.mp h0⟩
      have hxγq : xE + γ ^ Fintype.card F ≠ 0 := fun h0 ↦
        hγ_pow_ne <| (hγ_pow_sq.symm.trans <|
          (pgl_mem_range_algebraMap_iff (F := F) (γ ^ Fintype.card F)).mp
            ⟨x, CharTwo.add_eq_zero.mp h0⟩).symm
      let w : E := (xE + γ) / (xE + γ ^ Fintype.card F)
      have hw_pow : w ^ (Fintype.card F + 1) = 1 := by
        have hxEq : xE ^ Fintype.card F = xE := by simp only [xE, ← map_pow, FiniteField.pow_card]
        have hnum_q : (xE + γ) ^ Fintype.card F = xE + γ ^ Fintype.card F := by
          rw [hF, pgl_add_pow_two_pow, ← hF, hxEq]
        have hden_q : (xE + γ ^ Fintype.card F) ^ Fintype.card F = xE + γ := by
          rw [hF, pgl_add_pow_two_pow, ← hF, hxEq, hγ_pow_sq]
        rw [pow_succ, div_pow, hnum_q, hden_q]
        change ((xE + γ ^ Fintype.card F) / (xE + γ)) *
          ((xE + γ) / (xE + γ ^ Fintype.card F)) = 1
        field_simp [hxγ, hxγq]
      let u : rootsOfUnity (Fintype.card F + 1) E := rootsOfUnity.mkOfPowEq w hw_pow
      refine ⟨u, ?_⟩
      change unitCircleToProj F E u = Matrix.ProjGenLinGroup.mk gC • CircleGeometry.projChart xE
      rw [unitCircleToProj_eq_projChart, rootsOfUnity.coe_mkOfPowEq, CircleGeometry.projChart_def,
        CircleGeometry.projChart_def, Projectivization.PGL.mk_smul_mk,
        Projectivization.mk_eq_mk_iff']
      exact ⟨(xE + γ ^ Fintype.card F)⁻¹, funext <| Fin.forall_fin_two.mpr
        ⟨by simp [gC, C, w, div_eq_mul_inv, mul_comm, Units.smul_def],
         by simp [gC, C, hxγq, Units.smul_def]⟩⟩
  refine ⟨c, Set.eq_of_subset_of_ncard_le (by rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩; exact hmap_mem p) ?_
    (Set.toFinite _)⟩
  have hnc₁ : (unitCircleProjSet F E).ncard = Fintype.card F + 1 := by
    rw [unitCircleProjSet_def, Set.ncard_range_of_injective (unitCircleToProj F E).injective]
    exact pgl_card_rootsOfUnity_eq hF hE
  have heq_set : c • Set.range (pgl_projExtend F E) =
      Set.range (fun p : ℙ F (Fin 2 → F) ↦ c • pgl_projExtend F E p) := by
    ext z; simp [Set.mem_smul_set]
  have hnc₂ : (c • Set.range (pgl_projExtend F E)).ncard = Fintype.card F + 1 := by
    rw [heq_set, Set.ncard_range_of_injective (f := fun p ↦ c • pgl_projExtend F E p)
        ((MulAction.injective c).comp (pgl_projExtend F E).injective),
      Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F),
      Nat.card_eq_fintype_card]
  omega

private noncomputable def pgl_cayleyElem
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) : PGL(2, E) :=
  Classical.choose (pgl_exists_cayley_smul_eq hF hE)

private lemma pgl_cayleyElem_spec
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    pgl_cayleyElem hF hE • Set.range (pgl_projExtend F E) = unitCircleProjSet F E :=
  Classical.choose_spec (pgl_exists_cayley_smul_eq hF hE)

private lemma pgl_conj_range_eq_stabUnitCircle
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    Subgroup.map (MulAut.conj (pgl_cayleyElem hF hE)).toMonoidHom (pglMap F E).range =
      stabUnitCircle F E := by
  ext k
  rw [Subgroup.mem_map, ← pgl_stabilizer_range_projExtend, stabUnitCircle_def,
    ← pgl_cayleyElem_spec hF hE, MulAction.mem_stabilizer_iff]
  refine ⟨?_, fun hk ↦ ⟨(pgl_cayleyElem hF hE)⁻¹ * k * pgl_cayleyElem hF hE,
    MulAction.mem_stabilizer_iff.mpr ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hx]
  · calc ((pgl_cayleyElem hF hE)⁻¹ * k * pgl_cayleyElem hF hE) • Set.range (pgl_projExtend F E)
      _ = (pgl_cayleyElem hF hE)⁻¹ •
          (k • (pgl_cayleyElem hF hE • Set.range (pgl_projExtend F E))) := by simp [mul_smul]
      _ = Set.range (pgl_projExtend F E) := by rw [hk, inv_smul_smul]
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, the image of $\mathrm{PGL}(2, F)$ in $\mathrm{PGL}(2, E)$
is conjugate in $\mathrm{PGL}(2, E)$ to `stabUnitCircle F E`. -/
theorem exists_conj_pglMap_range_eq_stabUnitCircle
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    ∃ g : PGL(2, E),
      Subgroup.map (MulAut.conj g).toMonoidHom (pglMap F E).range = stabUnitCircle F E :=
  ⟨pgl_cayleyElem hF hE, pgl_conj_range_eq_stabUnitCircle hF hE⟩

private lemma pgl_exists_projExtend_of_unitCircle
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    ∃ p : ℙ F (Fin 2 → F),
      pgl_cayleyElem hF hE • pgl_projExtend F E p = unitCircleToProj F E u := by
  have hmem : unitCircleToProj F E u ∈ pgl_cayleyElem hF hE • Set.range (pgl_projExtend F E) := by
    rw [pgl_cayleyElem_spec hF hE]; exact ⟨u, rfl⟩
  rcases hmem with ⟨_, ⟨p, rfl⟩, hp⟩; exact ⟨p, hp⟩

private lemma pgl_exists_unitCircle_of_projExtend
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (p : ℙ F (Fin 2 → F)) :
    ∃ u : rootsOfUnity (Fintype.card F + 1) E,
      unitCircleToProj F E u = pgl_cayleyElem hF hE • pgl_projExtend F E p := by
  change pgl_cayleyElem hF hE • pgl_projExtend F E p ∈ unitCircleProjSet F E
  rw [← pgl_cayleyElem_spec hF hE]; exact ⟨_, ⟨p, rfl⟩, rfl⟩

/-- Group isomorphism $\mathrm{Stab}_{U_{q+1}} \simeq^* \mathrm{PGL}(2, F)$ induced by Cayley
conjugation when $|F| = 2^m$ and $|E| = (2^m)^2$. -/
noncomputable def stabUnitCircleMulEquivPGL
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    stabUnitCircle F E ≃* PGL(2, F) :=
  let φ : PGL(2, F) →* PGL(2, E) :=
    (MulAut.conj (pgl_cayleyElem hF hE)).toMonoidHom.comp (pglMap F E)
  have hφ_inj : Function.Injective φ :=
    (MulAut.conj _).injective.comp (pglMap_injective F E)
  have hrange : φ.range = stabUnitCircle F E := by
    rw [MonoidHom.range_comp]; exact pgl_conj_range_eq_stabUnitCircle hF hE
  ((MonoidHom.ofInjective hφ_inj).trans (MulEquiv.subgroupCongr hrange)).symm

/-- Bijection $U_{q+1} \simeq \mathbb{P}_F(F^2)$ intertwining the action of `stabUnitCircle F E`
with the projective action of $\mathrm{PGL}(2, F)$ when $|F| = 2^m$ and $|E| = (2^m)^2$. -/
noncomputable def unitCircleEquivProjLine
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    rootsOfUnity (Fintype.card F + 1) E ≃ ℙ F (Fin 2 → F) where
  toFun u := Classical.choose (pgl_exists_projExtend_of_unitCircle hF hE u)
  invFun p := Classical.choose (pgl_exists_unitCircle_of_projExtend hF hE p)
  left_inv u := (unitCircleToProj F E).injective <|
    (Classical.choose_spec (pgl_exists_unitCircle_of_projExtend hF hE _)).trans
      (Classical.choose_spec (pgl_exists_projExtend_of_unitCircle hF hE u))
  right_inv p := ((MulAction.injective (pgl_cayleyElem hF hE)).comp
      (pgl_projExtend F E).injective) <|
    (Classical.choose_spec (pgl_exists_projExtend_of_unitCircle hF hE _)).trans
      (Classical.choose_spec (pgl_exists_unitCircle_of_projExtend hF hE p))

@[simp, grind =]
theorem unitCircleEquivProjLine_smul
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (g : stabUnitCircle F E) (u : rootsOfUnity (Fintype.card F + 1) E) :
    unitCircleEquivProjLine hF hE (g • u) =
      stabUnitCircleMulEquivPGL hF hE g • unitCircleEquivProjLine hF hE u := by
  let M := stabUnitCircleMulEquivPGL hF hE g
  have hg_eq : g.1 = pgl_cayleyElem hF hE * pglMap F E M * (pgl_cayleyElem hF hE)⁻¹ := by
    have hsymm := (stabUnitCircleMulEquivPGL hF hE).symm_apply_apply g
    exact (congrArg Subtype.val hsymm).symm
  have hcay (v : rootsOfUnity (Fintype.card F + 1) E) :
      pgl_cayleyElem hF hE • pgl_projExtend F E (unitCircleEquivProjLine hF hE v) =
        unitCircleToProj F E v :=
    Classical.choose_spec (pgl_exists_projExtend_of_unitCircle hF hE v)
  apply ((MulAction.injective (pgl_cayleyElem hF hE)).comp (pgl_projExtend F E).injective)
  change pgl_cayleyElem hF hE • pgl_projExtend F E (unitCircleEquivProjLine hF hE (g • u)) =
    pgl_cayleyElem hF hE • pgl_projExtend F E (M • unitCircleEquivProjLine hF hE u)
  rw [hcay (g • u), unitCircleToProj_smul, hg_eq, pgl_projExtend_smul, ← hcay u]
  simp [mul_smul]

/-- Over any field $K$, $\mathrm{PGL}(2, K)$ acts $3$-transitively on $\mathbb{P}_K(K^2)$. -/
theorem pgl_isMultiplyPretransitive_three (K : Type*) [Field K] :
    MulAction.IsMultiplyPretransitive PGL(2, K) (ℙ K (Fin 2 → K)) 3 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨M, ⟨h0, h1, h2⟩, -⟩ := CircleGeometry.existsUnique_pgl_smul_three
    (x.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (x.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (x.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (y.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (y.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (y.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  exact ⟨M, by ext i; fin_cases i <;> assumption⟩

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, `stabUnitCircle F E` acts $3$-transitively on
`rootsOfUnity (Fintype.card F + 1) E`. -/
theorem stabUnitCircle_isMultiplyPretransitive_three
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    MulAction.IsMultiplyPretransitive
      (stabUnitCircle F E) (rootsOfUnity (Fintype.card F + 1) E) 3 := by
  let e := unitCircleEquivProjLine hF hE
  let φ := stabUnitCircleMulEquivPGL hF hE
  let f : ℙ F (Fin 2 → F) →ₑ[φ.symm] rootsOfUnity (Fintype.card F + 1) E :=
    { toFun := e.symm, map_smul' := fun M p ↦ e.injective (by simp [e, φ]) }
  have _ := pgl_isMultiplyPretransitive_three F
  exact MulAction.IsPretransitive.of_embedding (f := f) e.symm.surjective

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, `stabUnitCircle F E` acts $3$-homogeneously on
$3$-element subsets of `rootsOfUnity (Fintype.card F + 1) E`. -/
theorem exists_stabUnitCircle_image_eq_of_card_three
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {T₁ T₂ : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3) :
    ∃ g : stabUnitCircle F E, (by classical exact T₁.image (g • ·)) = T₂ := by
  classical
  obtain ⟨a₀, a₁, a₂, ha₀₁, ha₀₂, ha₁₂, rfl⟩ := Finset.card_eq_three.mp hT₁
  obtain ⟨b₀, b₁, b₂, hb₀₁, hb₀₂, hb₁₂, rfl⟩ := Finset.card_eq_three.mp hT₂
  let x : Fin 3 ↪ rootsOfUnity (Fintype.card F + 1) E :=
    ⟨![a₀, a₁, a₂], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto⟩
  let y : Fin 3 ↪ rootsOfUnity (Fintype.card F + 1) E :=
    ⟨![b₀, b₁, b₂], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto⟩
  obtain ⟨g, hg⟩ := MulAction.isMultiplyPretransitive_iff.mp
    (stabUnitCircle_isMultiplyPretransitive_three hF hE) x y
  have hg0 : g • a₀ = b₀ := congrArg (· 0) hg
  have hg1 : g • a₁ = b₁ := congrArg (· 1) hg
  have hg2 : g • a₂ = b₂ := congrArg (· 2) hg
  exact ⟨g, by simp [hg0, hg1, hg2]⟩

end ConjugacyAndEquivariance

/-! ### 3. Linear-Fractional Generators of $\mathrm{Stab}_{U_{q+1}}$ (Lemma 5.6) -/

section Generators

section RotAndInv

variable {F E : Type*} [Fintype F] [Field E]

private noncomputable def pgl_rotGL (u : Eˣ) : GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![u.1, 0], ![0, 1]]) (by simp [Matrix.det_fin_two])

private lemma pgl_rotPGL_smul_unitCircle (u₀ u : rootsOfUnity (Fintype.card F + 1) E) :
    (Matrix.ProjGenLinGroup.mk (pgl_rotGL (u₀ : Eˣ)) : PGL(2, E)) • unitCircleToProj F E u =
      unitCircleToProj F E (u₀ * u) := by
  rw [unitCircleToProj_def, unitCircleToProj_def, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext <| Fin.forall_fin_two.mpr
    ⟨by simp [pgl_rotGL, Units.smul_def, mul_comm], by simp [pgl_rotGL, Units.smul_def]⟩⟩

/-- Rotation generator $u \mapsto u_0 u$ of `stabUnitCircle F E` represented by
`Matrix.of ![![u₀, 0], ![0, 1]]`. -/
noncomputable def stabRot (u₀ : rootsOfUnity (Fintype.card F + 1) E) : stabUnitCircle F E :=
  ⟨Matrix.ProjGenLinGroup.mk (pgl_rotGL (u₀ : Eˣ)), MulAction.mem_stabilizer_set.mpr fun b ↦ by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u₀⁻¹ * u, ?_⟩,
      fun ⟨u, hu⟩ ↦ ⟨u₀ * u, by rw [← hu, pgl_rotPGL_smul_unitCircle]⟩⟩
    apply (MulAction.injective (Matrix.ProjGenLinGroup.mk (pgl_rotGL (u₀ : Eˣ)) : PGL(2, E)))
    change (Matrix.ProjGenLinGroup.mk (pgl_rotGL (u₀ : Eˣ)) : PGL(2, E)) •
      unitCircleToProj F E (u₀⁻¹ * u) = _
    rw [pgl_rotPGL_smul_unitCircle, mul_inv_cancel_left, hu]⟩

@[simp, grind =]
theorem stabRot_smul (u₀ u : rootsOfUnity (Fintype.card F + 1) E) :
    stabRot u₀ • u = u₀ * u :=
  (unitCircleToProj F E).injective <|
    (unitCircleToProj_smul (stabRot u₀) u).trans (pgl_rotPGL_smul_unitCircle u₀ u)

variable (E) in
private noncomputable def pgl_invGL : GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![(0 : E), 1], ![1, 0]])
    (by simp [Matrix.det_fin_two])

private lemma pgl_invPGL_mul_self :
    (Matrix.ProjGenLinGroup.mk (pgl_invGL E) : PGL(2, E)) *
      Matrix.ProjGenLinGroup.mk (pgl_invGL E) = 1 := by
  rw [← map_mul]; convert Matrix.ProjGenLinGroup.mk_one using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [pgl_invGL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pgl_invPGL_smul_unitCircle (u : rootsOfUnity (Fintype.card F + 1) E) :
    (Matrix.ProjGenLinGroup.mk (pgl_invGL E) : PGL(2, E)) • unitCircleToProj F E u =
      unitCircleToProj F E u⁻¹ := by
  rw [unitCircleToProj_def, unitCircleToProj_def, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff']
  exact ⟨((u : Eˣ) : E), funext <| Fin.forall_fin_two.mpr
    ⟨by simp [pgl_invGL, Units.smul_def], by simp [pgl_invGL, Units.smul_def]⟩⟩

/-- Inversion generator $u \mapsto u^{-1}$ of `stabUnitCircle F E` represented by
`Matrix.of ![![0, 1], ![1, 0]]`. -/
noncomputable def stabInv : stabUnitCircle F E :=
  ⟨Matrix.ProjGenLinGroup.mk (pgl_invGL E), MulAction.mem_stabilizer_set.mpr fun b ↦ by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u⁻¹, ?_⟩,
      fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, pgl_invPGL_smul_unitCircle]⟩⟩
    calc unitCircleToProj F E u⁻¹
      _ = (Matrix.ProjGenLinGroup.mk (pgl_invGL E) : PGL(2, E)) • unitCircleToProj F E u :=
          (pgl_invPGL_smul_unitCircle u).symm
      _ = (Matrix.ProjGenLinGroup.mk (pgl_invGL E) *
            Matrix.ProjGenLinGroup.mk (pgl_invGL E) : PGL(2, E)) • b := by rw [hu, mul_smul]
      _ = b := by rw [pgl_invPGL_mul_self, one_smul]⟩

@[simp, grind =]
theorem stabInv_smul (u : rootsOfUnity (Fintype.card F + 1) E) :
    (stabInv : stabUnitCircle F E) • u = u⁻¹ :=
  (unitCircleToProj F E).injective <|
    (unitCircleToProj_smul (stabInv (F := F) (E := E)) u).trans (pgl_invPGL_smul_unitCircle u)

@[simp]
theorem stabInv_mul_self : (stabInv : stabUnitCircle F E) * stabInv = 1 :=
  Subtype.ext (pgl_invPGL_mul_self (E := E))

@[simp]
theorem stabInv_inv : (stabInv : stabUnitCircle F E)⁻¹ = stabInv :=
  inv_eq_of_mul_eq_one_right stabInv_mul_self

end RotAndInv

section MobiusAndClosure

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] {m : ℕ}

/-- For $c \in E^\times \setminus U_{q+1}$ and $u \in U_{q+1}$, the denominator $c u + 1$ is
nonzero. -/
theorem stabMobius_denom_ne_zero
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    c * ((u : Eˣ) : E) + 1 ≠ 0 := by
  have _ : CharP E 2 :=
    pgl_charP_two_of_card_eq_two_pow (by rw [hE, ← pow_mul] : Fintype.card E = 2 ^ (m * 2))
  have _ := pgl_pos_of_card_eq_two_pow hF
  let c' : Eˣ := Units.mk0 c hc0
  have hc'_notMem : c' ∉ rootsOfUnity (Fintype.card F + 1) E := by
    rwa [mem_rootsOfUnity', Units.val_mk0]
  intro h0
  have hc'_eq : c' = (u⁻¹ : rootsOfUnity (Fintype.card F + 1) E).1 :=
    eq_inv_of_mul_eq_one_left (Units.ext (CharTwo.add_eq_zero.mp h0))
  exact hc'_notMem (hc'_eq ▸ (u⁻¹ : rootsOfUnity (Fintype.card F + 1) E).2)

private noncomputable def pgl_mobiusGL
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1) : GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.of ![![1, ((Units.mk0 c hc0 : Eˣ) : E) ^ Fintype.card F],
      ![((Units.mk0 c hc0 : Eˣ) : E), 1]])
    (isUnit_iff_ne_zero.mpr <| by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0,
        mul_one, ← pow_succ, sub_ne_zero]
      exact hc1.symm)

omit [Field F] in
private lemma pgl_mobiusPGL_mul_self
    (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1) :
    (Matrix.ProjGenLinGroup.mk (pgl_mobiusGL (F := F) hc0 hc1) : PGL(2, E)) *
      Matrix.ProjGenLinGroup.mk (pgl_mobiusGL (F := F) hc0 hc1) = 1 := by
  have _ : CharP E 2 :=
    pgl_charP_two_of_card_eq_two_pow (by rw [hE, ← pow_mul] : Fintype.card E = 2 ^ (m * 2))
  have hd : 1 + c ^ (Fintype.card F + 1) ≠ 0 := fun h0 ↦
    hc1 (CharTwo.add_eq_zero.mp (add_comm (1 : E) _ ▸ h0))
  rw [← map_mul, ← Matrix.ProjGenLinGroup.mk_scalar (Units.mk0 (1 + c ^ (Fintype.card F + 1)) hd)]
  congr 1; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl_mobiusGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      pow_succ, mul_comm, CharTwo.add_self_eq_zero, add_comm]

private lemma pgl_mobius_val_pow_eq_one
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    ((((u : Eˣ) : E) + c ^ Fintype.card F) / (c * ((u : Eˣ) : E) + 1)) ^
      (Fintype.card F + 1) = 1 := by
  have _ : CharP E 2 :=
    pgl_charP_two_of_card_eq_two_pow (by rw [hE, ← pow_mul] : Fintype.card E = 2 ^ (m * 2))
  have hq2 : 2 ≤ Fintype.card F := pgl_two_le_card_of_eq_two_pow hF
  have hA : c * ((u : Eˣ) : E) + 1 ≠ 0 := stabMobius_denom_ne_zero hF hE hc0 hc1 u
  let z : E := ((u : Eˣ) : E)
  let A : E := c * z + 1
  have hz_pow : z ^ (Fintype.card F + 1) = 1 := (mem_rootsOfUnity' _ _).mp u.2
  have hnum_eq : z + c ^ Fintype.card F = z * A ^ Fintype.card F := by
    have hAq : A ^ Fintype.card F = c ^ Fintype.card F * z ^ Fintype.card F + 1 := by
      dsimp only [A]; rw [hF, pgl_add_pow_two_pow, ← hF, mul_pow, one_pow]
    rw [hAq, mul_add, mul_one, ← mul_assoc, mul_comm z (c ^ Fintype.card F), mul_assoc,
      ← pow_succ', hz_pow, mul_one, add_comm]
  have hquot : (z + c ^ Fintype.card F) / A = z * A ^ (Fintype.card F - 1) := by
    rw [hnum_eq, mul_div_assoc]; congr 1
    have hsplit : A ^ Fintype.card F = A ^ (Fintype.card F - 1) * A := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsplit, mul_div_cancel_right₀ _ hA]
  change ((z + c ^ Fintype.card F) / A) ^ (Fintype.card F + 1) = 1
  rw [hquot, mul_pow, hz_pow, one_mul, ← pow_mul]
  have hexp : (Fintype.card F - 1) * (Fintype.card F + 1) = Fintype.card E - 1 := by
    rw [hE, ← hF]; have hq1 : 1 ≤ Fintype.card F := by omega
    have hsq1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
    zify [hq1, hsq1]; ring
  rw [hexp]; exact FiniteField.pow_card_sub_one_eq_one A hA

private lemma pgl_mobiusPGL_smul_unitCircle [NeZero (Fintype.card F + 1)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    (Matrix.ProjGenLinGroup.mk (pgl_mobiusGL (F := F) hc0 hc1) : PGL(2, E)) •
        unitCircleToProj F E u =
      unitCircleToProj F E
        (rootsOfUnity.mkOfPowEq _ (pgl_mobius_val_pow_eq_one hF hE hc0 hc1 u)) := by
  have hA : c * ((u : Eˣ) : E) + 1 ≠ 0 := stabMobius_denom_ne_zero hF hE hc0 hc1 u
  rw [unitCircleToProj_eq_projChart, unitCircleToProj_eq_projChart,
    rootsOfUnity.coe_mkOfPowEq, CircleGeometry.projChart_def, CircleGeometry.projChart_def,
    Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨c * ((u : Eˣ) : E) + 1, funext <| Fin.forall_fin_two.mpr
    ⟨by simp [pgl_mobiusGL, mul_div_cancel₀ _ hA, Units.smul_def],
     by simp [pgl_mobiusGL, mul_comm, Units.smul_def]⟩⟩

/-- Möbius generator $u \mapsto \frac{u + c^q}{c u + 1}$ of `stabUnitCircle F E` for
$c \in E^\times \setminus U_{q+1}$, represented by
`Matrix.of ![![1, c ^ Fintype.card F], ![c, 1]]`. -/
noncomputable def stabMobius
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1) :
    stabUnitCircle F E :=
  ⟨Matrix.ProjGenLinGroup.mk (pgl_mobiusGL (F := F) hc0 hc1),
    MulAction.mem_stabilizer_set.mpr fun b ↦ by
      let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
      let M : PGL(2, E) := Matrix.ProjGenLinGroup.mk (pgl_mobiusGL (F := F) hc0 hc1)
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨rootsOfUnity.mkOfPowEq _
          (pgl_mobius_val_pow_eq_one hF hE hc0 hc1 u), ?_⟩,
        fun ⟨u, hu⟩ ↦ ⟨rootsOfUnity.mkOfPowEq _
          (pgl_mobius_val_pow_eq_one hF hE hc0 hc1 u), ?_⟩⟩
      · calc unitCircleToProj F E _
          _ = M • unitCircleToProj F E u := (pgl_mobiusPGL_smul_unitCircle hF hE hc0 hc1 u).symm
          _ = (M * M) • b := by rw [hu, mul_smul]
          _ = b := by rw [pgl_mobiusPGL_mul_self (F := F) hE hc0 hc1, one_smul]
      · rw [← hu, pgl_mobiusPGL_smul_unitCircle hF hE hc0 hc1 u]⟩

@[simp, grind =]
theorem coe_stabMobius_smul
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    (((stabMobius hF hE hc0 hc1 • u : rootsOfUnity (Fintype.card F + 1) E) : Eˣ) : E) =
      (((u : Eˣ) : E) + c ^ Fintype.card F) / (c * ((u : Eˣ) : E) + 1) := by
  let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
  have heq : stabMobius hF hE hc0 hc1 • u =
      rootsOfUnity.mkOfPowEq _ (pgl_mobius_val_pow_eq_one hF hE hc0 hc1 u) :=
    (unitCircleToProj F E).injective <|
      (unitCircleToProj_smul _ u).trans (pgl_mobiusPGL_smul_unitCircle hF hE hc0 hc1 u)
  rw [heq, rootsOfUnity.coe_mkOfPowEq]

/-- The generating set of `stabUnitCircle F E` consisting of rotations `stabRot`, inversion
`stabInv`, and Möbius transformations `stabMobius`. -/
@[expose] noncomputable def stabGenerators
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    Set (stabUnitCircle F E) :=
  Set.range (stabRot (F := F) (E := E)) ∪ {stabInv} ∪
    {g | ∃ (c : E) (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1),
      g = stabMobius hF hE hc0 hc1}

theorem stabGenerators_def
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    stabGenerators hF hE =
      Set.range (stabRot (F := F) (E := E)) ∪ {stabInv} ∪
        {g | ∃ (c : E) (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1),
          g = stabMobius hF hE hc0 hc1} := rfl

@[simp, grind =]
theorem mem_stabGenerators_iff
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {g : stabUnitCircle F E} :
    g ∈ stabGenerators hF hE ↔
      (∃ u₀, stabRot u₀ = g) ∨ g = stabInv ∨
        ∃ (c : E) (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1),
          g = stabMobius hF hE hc0 hc1 := by
  simp only [stabGenerators_def, Set.mem_union, Set.mem_range, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc]

private lemma stabUnitCircle_eq_stabRot_of_fix_projZero
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    {k : stabUnitCircle F E} (hk0 : k.1 • CircleGeometry.projZero E = CircleGeometry.projZero E) :
    k = stabRot (k • 1) := by
  classical
  have _ : CharP E 2 :=
    pgl_charP_two_of_card_eq_two_pow (by rw [hE, ← pow_mul] : Fintype.card E = 2 ^ (m * 2))
  set k' : stabUnitCircle F E := stabRot (k • 1)⁻¹ * k
  suffices hk' : k' = 1 by
    have hmul : k = stabRot (k • 1) * k' := by
      apply (stabUnitCircle_faithfulSMul hF hE).eq_of_smul_eq_smul
      intro u; simp [k', mul_smul]
    exact hmul.trans (by rw [hk', mul_one])
  have hk'0 : k'.1 • CircleGeometry.projZero E = CircleGeometry.projZero E := by
    rw [Subgroup.coe_mul, mul_smul, hk0]
    change Matrix.ProjGenLinGroup.mk (pgl_rotGL _) • CircleGeometry.projZero E = _
    rw [CircleGeometry.projZero_def, Projectivization.PGL.mk_smul_mk,
      Projectivization.mk_eq_mk_iff']
    exact ⟨1, funext <| Fin.forall_fin_two.mpr
      ⟨by simp [pgl_rotGL, Units.smul_def], by simp [pgl_rotGL, Units.smul_def]⟩⟩
  have hk'1 : k' • (1 : rootsOfUnity (Fintype.card F + 1) E) = 1 := by simp [k', mul_smul]
  obtain ⟨M, hM⟩ := Matrix.ProjGenLinGroup.mk_surjective k'.1
  have hM0 : (Matrix.ProjGenLinGroup.mk M : PGL(2, E)) • CircleGeometry.projZero E =
      CircleGeometry.projZero E := hM ▸ hk'0
  rw [CircleGeometry.projZero_def, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff] at hM0
  obtain ⟨s₀, hs₀⟩ := hM0
  have hβ : M 0 1 = 0 := by
    simpa [Units.smul_def, Matrix.mulVec, dotProduct] using (congrFun hs₀ 0).symm
  have hδ : M 1 1 ≠ 0 := by
    have hs1 : s₀.1 = M 1 1 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct] using congrFun hs₀ 1
    exact hs1 ▸ s₀.ne_zero
  have hrel (u : rootsOfUnity (Fintype.card F + 1) E) :
      (M 1 0 * ((u : Eˣ) : E) + M 1 1) *
        (((k' • u : rootsOfUnity (Fintype.card F + 1) E) : Eˣ) : E) =
      M 0 0 * ((u : Eˣ) : E) := by
    have hsmul : (Matrix.ProjGenLinGroup.mk M : PGL(2, E)) • unitCircleToProj F E u =
        unitCircleToProj F E (k' • u) := by rw [hM, unitCircleToProj_smul]
    rw [unitCircleToProj_def, unitCircleToProj_def, Projectivization.PGL.mk_smul_mk,
      Projectivization.mk_eq_mk_iff'] at hsmul
    obtain ⟨s, hs⟩ := hsmul
    have hs1 : s = M 1 0 * ((u : Eˣ) : E) + M 1 1 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct] using congrFun hs 1
    simpa [hs1, hβ, Units.smul_def, Matrix.mulVec, dotProduct] using congrFun hs 0
  have hα : M 0 0 = M 1 0 + M 1 1 := by simpa [hk'1] using (hrel 1).symm
  have hlin {u : rootsOfUnity (Fintype.card F + 1) E} (hu1 : u ≠ 1) :
      M 1 1 ^ Fintype.card F * M 1 0 * ((u : Eˣ) : E) = M 1 0 ^ Fintype.card F * M 1 1 := by
    let z : E := ((u : Eˣ) : E)
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [z] using rootsOfUnity.coe_injective.ne hu1)
    have hz_pow : z ^ (Fintype.card F + 1) = 1 := (mem_rootsOfUnity' _ _).mp u.2
    have hw_pow : (((k' • u : rootsOfUnity (Fintype.card F + 1) E) : Eˣ) : E) ^
        (Fintype.card F + 1) = 1 := (mem_rootsOfUnity' _ _).mp (k' • u).2
    have hpow := congrArg (· ^ (Fintype.card F + 1)) (hrel u)
    rw [mul_pow, hw_pow, mul_one, mul_pow, hz_pow, mul_one, hα] at hpow
    have hmul_z := congrArg (z * ·) hpow
    have hexp1 : (M 1 0 * z + M 1 1) ^ (Fintype.card F + 1) =
        (M 1 0 ^ Fintype.card F * z ^ Fintype.card F + M 1 1 ^ Fintype.card F) *
          (M 1 0 * z + M 1 1) := by
      rw [pow_succ, hF, pgl_add_pow_two_pow, ← hF, mul_pow]
    have hexp2 : (M 1 0 + M 1 1) ^ (Fintype.card F + 1) =
        (M 1 0 ^ Fintype.card F + M 1 1 ^ Fintype.card F) * (M 1 0 + M 1 1) := by
      rw [pow_succ, hF, pgl_add_pow_two_pow, ← hF]
    rw [hexp1, hexp2] at hmul_z
    have hlhs : z * ((M 1 0 ^ Fintype.card F * z ^ Fintype.card F + M 1 1 ^ Fintype.card F) *
        (M 1 0 * z + M 1 1)) =
        (M 1 0 ^ Fintype.card F + M 1 1 ^ Fintype.card F * z) * (M 1 0 * z + M 1 1) := by
      calc z * ((M 1 0 ^ Fintype.card F * z ^ Fintype.card F + M 1 1 ^ Fintype.card F) *
            (M 1 0 * z + M 1 1))
        _ = (M 1 0 ^ Fintype.card F * (z * z ^ Fintype.card F) +
              M 1 1 ^ Fintype.card F * z) * (M 1 0 * z + M 1 1) := by ring
        _ = (M 1 0 ^ Fintype.card F + M 1 1 ^ Fintype.card F * z) * (M 1 0 * z + M 1 1) := by
              rw [← pow_succ', hz_pow, mul_one]
    rw [hlhs] at hmul_z
    have hfac : (z - 1) * (M 1 1 ^ Fintype.card F * M 1 0 * z - M 1 0 ^ Fintype.card F * M 1 1) =
        (M 1 0 ^ Fintype.card F + M 1 1 ^ Fintype.card F * z) * (M 1 0 * z + M 1 1) -
          z * ((M 1 0 ^ Fintype.card F + M 1 1 ^ Fintype.card F) * (M 1 0 + M 1 1)) := by ring
    have h0 : (z - 1) *
        (M 1 1 ^ Fintype.card F * M 1 0 * z - M 1 0 ^ Fintype.card F * M 1 1) = 0 := by
      rw [hfac, hmul_z, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hz1)
  have hγ : M 1 0 = 0 := by
    let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
    let _ : Fintype (rootsOfUnity (Fintype.card F + 1) E) :=
      Fintype.ofFinite (rootsOfUnity (Fintype.card F + 1) E)
    have hq2 : 2 ≤ Fintype.card F := pgl_two_le_card_of_eq_two_pow hF
    have hcard_er : 2 ≤ (Finset.univ.erase (1 : rootsOfUnity (Fintype.card F + 1) E)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, pgl_card_rootsOfUnity_eq hF hE]; omega
    obtain ⟨s, hs_sub, hs2⟩ := Finset.exists_subset_card_eq hcard_er
    obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hs2
    have hu₁ : u₁ ≠ 1 := Finset.ne_of_mem_erase (hs_sub (Finset.mem_insert_self u₁ {u₂}))
    have hu₂ : u₂ ≠ 1 := Finset.ne_of_mem_erase (hs_sub (Finset.mem_insert_of_mem (by simp)))
    have hsub := congrArg₂ (· - ·) (hlin hu₁) (hlin hu₂)
    simp only [sub_self, ← mul_sub] at hsub
    have hne_z : ((u₁ : Eˣ) : E) - ((u₂ : Eˣ) : E) ≠ 0 :=
      sub_ne_zero.mpr (rootsOfUnity.coe_injective.ne hu₁₂)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne_z)).resolve_left
      (pow_ne_zero _ hδ)
  have hscal : M = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (M 1 1) hδ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, hα, hβ, hγ]
  apply Subtype.ext; change k'.1 = 1; rw [← hM, hscal, Matrix.ProjGenLinGroup.mk_scalar]

/-- For $|F| = 2^m$ and $|E| = (2^m)^2$, the rotations `stabRot`, inversion `stabInv`, and Möbius
maps `stabMobius` generate `stabUnitCircle F E` (Lemma 5.6). -/
theorem closure_stabGenerators_eq_top
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    Subgroup.closure (stabGenerators hF hE) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let H := Subgroup.closure (stabGenerators hF hE)
  have hrot_mem (u₀ : rootsOfUnity (Fintype.card F + 1) E) : stabRot u₀ ∈ H :=
    Subgroup.subset_closure ((mem_stabGenerators_iff hF hE).mpr (Or.inl ⟨u₀, rfl⟩))
  have hinv_mem : (stabInv : stabUnitCircle F E) ∈ H :=
    Subgroup.subset_closure ((mem_stabGenerators_iff hF hE).mpr (Or.inr (Or.inl rfl)))
  have hmob_mem {c : E} (hc0 : c ≠ 0) (hc1 : c ^ (Fintype.card F + 1) ≠ 1) :
      stabMobius hF hE hc0 hc1 ∈ H :=
    Subgroup.subset_closure
      ((mem_stabGenerators_iff hF hE).mpr (Or.inr (Or.inr ⟨c, hc0, hc1, rfl⟩)))
  have hzero_notMem : CircleGeometry.projZero E ∉ unitCircleProjSet F E := by
    rintro ⟨u, hu⟩
    rw [unitCircleToProj_eq_projChart, ← CircleGeometry.projChart_zero,
      CircleGeometry.projChart_inj] at hu
    exact (u : Eˣ).ne_zero hu
  have hp_notMem : g.1 • CircleGeometry.projZero E ∉ unitCircleProjSet F E :=
    mt (MulAction.mem_stabilizer_set.mp g.2 _).mp hzero_notMem
  rcases pgl_eq_projInfty_or_exists_projChart (g.1 • CircleGeometry.projZero E) with hInf | ⟨w, hw⟩
  · have hfix : ((stabInv : stabUnitCircle F E) * g).1 • CircleGeometry.projZero E =
        CircleGeometry.projZero E := by
      rw [Subgroup.coe_mul, mul_smul, hInf]
      change Matrix.ProjGenLinGroup.mk (pgl_invGL E) • CircleGeometry.projInfty E =
        CircleGeometry.projZero E
      rw [CircleGeometry.projInfty_def, CircleGeometry.projZero_def,
        Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, funext <| Fin.forall_fin_two.mpr
        ⟨by simp [pgl_invGL, Units.smul_def], by simp [pgl_invGL, Units.smul_def]⟩⟩
    have hmem : (stabInv : stabUnitCircle F E) * g ∈ H := by
      rw [stabUnitCircle_eq_stabRot_of_fix_projZero hF hE hfix]; exact hrot_mem _
    have hg : g = (stabInv : stabUnitCircle F E)⁻¹ * ((stabInv : stabUnitCircle F E) * g) := by
      group
    rw [hg]; exact H.mul_mem (H.inv_mem hinv_mem) hmem
  · by_cases hw0 : w = 0
    · subst hw0; rw [CircleGeometry.projChart_zero] at hw
      rw [stabUnitCircle_eq_stabRot_of_fix_projZero hF hE hw]; exact hrot_mem _
    · have hw1 : w ^ (Fintype.card F + 1) ≠ 1 := fun h1 ↦ by
        let _ : NeZero (Fintype.card F + 1) := ⟨Nat.succ_ne_zero _⟩
        refine hp_notMem ⟨rootsOfUnity.mkOfPowEq w h1, ?_⟩
        rw [hw, unitCircleToProj_eq_projChart, rootsOfUnity.coe_mkOfPowEq]
      let c : E := w ^ Fintype.card F
      have hc0 : c ≠ 0 := pow_ne_zero _ hw0
      have hcq : c ^ Fintype.card F = w := by
        dsimp only [c]; rw [← pow_mul, ← sq, hF, ← hE]; exact FiniteField.pow_card w
      have hc1 : c ^ (Fintype.card F + 1) ≠ 1 := fun h1 ↦ hw1 <| by
        have hpow : (c ^ (Fintype.card F + 1)) ^ Fintype.card F = 1 := by rw [h1, one_pow]
        rwa [← pow_mul, mul_comm, pow_mul, hcq] at hpow
      let mc := stabMobius hF hE hc0 hc1
      have hmc0 : mc.1 • CircleGeometry.projZero E = CircleGeometry.projChart w := by
        change Matrix.ProjGenLinGroup.mk (pgl_mobiusGL (F := F) hc0 hc1) •
          CircleGeometry.projZero E = CircleGeometry.projChart w
        rw [CircleGeometry.projZero_def, CircleGeometry.projChart_def,
          Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, funext <| Fin.forall_fin_two.mpr
          ⟨by simp [pgl_mobiusGL, Units.smul_def, hcq],
           by simp [pgl_mobiusGL, Units.smul_def]⟩⟩
      have hfix : (mc⁻¹ * g).1 • CircleGeometry.projZero E = CircleGeometry.projZero E := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hw, ← hmc0, inv_smul_smul]
      have hmem : mc⁻¹ * g ∈ H := by
        rw [stabUnitCircle_eq_stabRot_of_fix_projZero hF hE hfix]; exact hrot_mem _
      have hg : g = mc * (mc⁻¹ * g) := by group
      rw [hg]; exact H.mul_mem (hmob_mem hc0 hc1) hmem

/-- Subgroup equality in $\mathrm{PGL}(2, E)$ expressing `stabUnitCircle F E` as the closure of the
three linear-fractional generator families (Lemma 5.6). -/
theorem stabUnitCircle_eq_closure
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    stabUnitCircle F E =
      Subgroup.closure
        ((Subtype.val : stabUnitCircle F E → PGL(2, E)) '' stabGenerators hF hE) := by
  have hcl := congrArg (Subgroup.map (stabUnitCircle F E).subtype)
    (closure_stabGenerators_eq_top hF hE)
  rw [MonoidHom.map_closure, Subgroup.coe_subtype] at hcl
  refine Eq.trans ?_ hcl.symm
  ext x; simp

end MobiusAndClosure

end Generators

end Papers.arxiv_2106_10903
