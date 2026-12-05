module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_02610.BaerCorollaries
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Benchmark Sharpness and Lie Algebra Examples

Concrete non-Lie (`CyclicLeibniz ℚ`) and Lie (`TauCeti.heisenberg ℚ`) benchmark witnesses
accompanying Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
algebras* (`main.tex`, Sections 2–3; `arXiv:2105.02610v1` dated
`2021-05-06`):

1. `Papers.arxiv_2105_02610.cyclicLeibniz_corollary_2_1_and_3_1_sharp`: sharpness
   (`1 = 1 ^ 2 = 2 ^ 0 * 1 ^ 2`) of `Papers.arxiv_2105_02610.corollary_2_1` and
   `Papers.arxiv_2105_02610.corollary_3_1` on `CyclicLeibniz ℚ`.
2. `Papers.arxiv_2105_02610.heisenberg_corollary_2_2_and_3_2_witness`: explicit evaluation of
   `Papers.arxiv_2105_02610.corollary_2_2` and `Papers.arxiv_2105_02610.corollary_3_2` on
   `TauCeti.heisenberg ℚ` (`dim(L / Z(L)) = 2`, `dim [L, L] = 1 ≤ 3`).
3. `Papers.arxiv_2105_02610.hegarty_corollary_2_3_and_2_4_witness`: explicit instantiation of
   `Papers.arxiv_2105_02610.corollary_2_3` on `CyclicLeibniz ℚ` (`dim(L / A_L(Der(L))) = 2`,
   `dim [L, Der(L)] = 2 ≤ 2 * (2 + 1)`) and `Papers.arxiv_2105_02610.corollary_2_4` on
   `TauCeti.heisenberg ℚ` (`dim(H / ⋂ α, ker α) = 3`, `dim(⨆ α, range α) = 3 ≤ 3 * (3 + 1) / 2`).

## Main declarations

- `Papers.arxiv_2105_02610.cyclicLeibniz_corollary_2_1_and_3_1_sharp`
- `Papers.arxiv_2105_02610.heisenberg_corollary_2_2_and_3_2_witness`
- `Papers.arxiv_2105_02610.hegarty_corollary_2_3_and_2_4_witness`

## Source correspondence

- `main.tex`, Section 2 (lines 158–178) and Section 3
  (lines 212–220):
  `Papers.arxiv_2105_02610.cyclicLeibniz_corollary_2_1_and_3_1_sharp`,
  `Papers.arxiv_2105_02610.heisenberg_corollary_2_2_and_3_2_witness`,
  `Papers.arxiv_2105_02610.hegarty_corollary_2_3_and_2_4_witness`.
-/

public section

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

/-! ### 1. Sharpness on `CyclicLeibniz ℚ` -/

/-- On the non-Lie cyclic algebra `CyclicLeibniz ℚ`, `L ⧸ center ℚ L` has dimension `1` and
`derivedIdeal ℚ L` (`= γ_2(L)`) has dimension `1`, attaining exact equality in both
`Papers.arxiv_2105_02610.corollary_2_1` (`1 = 1 ^ 2`) and
`Papers.arxiv_2105_02610.corollary_3_1` at `k = 1` (`1 = 2 ^ (1 - 1) * 1 ^ (1 + 1)`). -/
theorem cyclicLeibniz_corollary_2_1_and_3_1_sharp :
    Module.finrank ℚ (CyclicLeibniz ℚ ⧸ center ℚ (CyclicLeibniz ℚ)) = 1 ∧
      Module.finrank ℚ (derivedIdeal ℚ (CyclicLeibniz ℚ)) = 1 ∧
      Module.finrank ℚ (derivedIdeal ℚ (CyclicLeibniz ℚ)) =
        (Module.finrank ℚ (CyclicLeibniz ℚ ⧸ center ℚ (CyclicLeibniz ℚ))) ^ 2 ∧
      Module.finrank ℚ
          (lowerCentralSeries ℚ (CyclicLeibniz ℚ) ((1 + 1 : ℕ) : Ordinal.{0})) =
        2 ^ (1 - 1) *
          (Module.finrank ℚ
            (CyclicLeibniz ℚ ⧸ upperCentralSeries ℚ (CyclicLeibniz ℚ) (1 : ℕ))) ^ (1 + 1) := by
  let Z₁ := center ℚ (CyclicLeibniz ℚ)
  let eQuot : (CyclicLeibniz ℚ ⧸ Z₁) ≃ₗ[ℚ] ℚ :=
    quotEquivOfRetract Z₁.toSubmodule (LinearMap.fst ℚ ℚ ℚ) (LinearMap.inl ℚ ℚ ℚ)
      (fun _ hx ↦ (CyclicLeibniz.mem_center_iff ℚ).mp hx)
      (fun _ ↦ rfl)
      (fun x ↦ (CyclicLeibniz.mem_center_iff ℚ).mpr (sub_self x.1))
  have hQuot : Module.finrank ℚ (CyclicLeibniz ℚ ⧸ Z₁) = 1 :=
    eQuot.finrank_eq.trans (Module.finrank_self ℚ)
  have hDerivedEq : (derivedIdeal ℚ (CyclicLeibniz ℚ)).toSubmodule =
      LinearMap.range (CyclicLeibniz.inr ℚ) := by
    refine le_antisymm ?_ ?_
    · rw [derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
      intro u _ v _; exact ⟨u.1 * v.1, rfl⟩
    · rintro _ ⟨b, rfl⟩
      change CyclicLeibniz.mk 0 b ∈ derivedIdeal ℚ (CyclicLeibniz ℚ)
      have hb : CyclicLeibniz.mk (0 : ℚ) b =
          ⁅CyclicLeibniz.mk (1 : ℚ) 0, CyclicLeibniz.mk b 0⁆ := by simp
      rw [hb]
      exact lie_mem_derivedIdeal _ _
  have hInrInj : Function.Injective (CyclicLeibniz.inr ℚ) := fun _ _ h ↦ congrArg Prod.snd h
  let eDerived : derivedIdeal ℚ (CyclicLeibniz ℚ) ≃ₗ[ℚ] ℚ :=
    (LinearEquiv.ofEq _ _ hDerivedEq).trans (LinearEquiv.ofInjective _ hInrInj).symm
  have hDerived : Module.finrank ℚ (derivedIdeal ℚ (CyclicLeibniz ℚ)) = 1 :=
    eDerived.finrank_eq.trans (Module.finrank_self ℚ)
  have hUpper1 : upperCentralSeries ℚ (CyclicLeibniz ℚ) (1 : ℕ) = Z₁ := by
    rw [Nat.cast_one, upperCentralSeries_one]
  let eUpper1 : (CyclicLeibniz ℚ ⧸ upperCentralSeries ℚ (CyclicLeibniz ℚ) (1 : ℕ)) ≃ₗ[ℚ]
      (CyclicLeibniz ℚ ⧸ Z₁) :=
    Submodule.quotEquivOfEq _ _ (congrArg LeftLeibnizIdeal.toSubmodule hUpper1)
  have hLower2 : lowerCentralSeries ℚ (CyclicLeibniz ℚ) ((1 + 1 : ℕ) : Ordinal.{0}) =
      (derivedIdeal ℚ (CyclicLeibniz ℚ)).toSubmodule := by
    rw [show ((1 + 1 : ℕ) : Ordinal.{0}) = 2 by norm_num, lowerCentralSeries_two]
  let eLower2 : lowerCentralSeries ℚ (CyclicLeibniz ℚ) ((1 + 1 : ℕ) : Ordinal.{0}) ≃ₗ[ℚ]
      derivedIdeal ℚ (CyclicLeibniz ℚ) :=
    LinearEquiv.ofEq _ _ hLower2
  refine ⟨hQuot, hDerived, ?_, ?_⟩
  · rw [hDerived, hQuot]; rfl
  · rw [eLower2.finrank_eq, eUpper1.finrank_eq, hDerived, hQuot]; rfl

/-! ### 2. Heisenberg Lie algebra and Hegarty benchmarks -/

section HeisenbergBenchmark

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On the 3-dimensional Heisenberg Lie algebra `TauCeti.heisenberg ℚ`, the central quotient
`L ⧸ LieAlgebra.center ℚ L` (`= L ⧸ (⊥ : LieIdeal ℚ L).ucs 1`) has dimension `2`, and both
`LieAlgebra.derivedSeries ℚ L 1` and `LieModule.lowerCentralSeries ℚ L L 1` have dimension
`1 = 2 * (2 - 1) / 2 ≤ 2 * (2 + 1) / 2`, instantiating `Papers.arxiv_2105_02610.corollary_2_2`
and `Papers.arxiv_2105_02610.corollary_3_2`. -/
theorem heisenberg_corollary_2_2_and_3_2_witness :
    let H := TauCeti.heisenberg ℚ
    Module.finrank ℚ (H ⧸ LieAlgebra.center ℚ H) = 2 ∧
      Module.finrank ℚ (LieAlgebra.derivedSeries ℚ H 1) = 1 ∧
      Module.finrank ℚ (LieAlgebra.derivedSeries ℚ H 1) ≤
        Module.finrank ℚ (H ⧸ LieAlgebra.center ℚ H) *
          (Module.finrank ℚ (H ⧸ LieAlgebra.center ℚ H) + 1) / 2 ∧
      Module.finrank ℚ (H ⧸ (⊥ : LieIdeal ℚ H).ucs 1) = 2 ∧
      Module.finrank ℚ (LieModule.lowerCentralSeries ℚ H H 1) = 1 ∧
      Module.finrank ℚ (LieModule.lowerCentralSeries ℚ H H 1) ≤
        (Module.finrank ℚ (H ⧸ (⊥ : LieIdeal ℚ H).ucs 1)) ^ 1 *
          (Module.finrank ℚ (H ⧸ (⊥ : LieIdeal ℚ H).ucs 1) + 1) / 2 := by
  intro H
  have hRankSpan : Module.finrank ℚ (ℚ ∙ TauCeti.heisenbergZ ℚ) = 1 :=
    finrank_span_singleton TauCeti.heisenbergZ_ne_zero
  let eCenter : LieAlgebra.center ℚ H ≃ₗ[ℚ] ↥(ℚ ∙ TauCeti.heisenbergZ ℚ) :=
    LinearEquiv.ofEq _ _ (TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ ℚ)
  have hRankCenter : Module.finrank ℚ (LieAlgebra.center ℚ H) = 1 :=
    eCenter.finrank_eq.trans hRankSpan
  have hQuotCenter : Module.finrank ℚ (H ⧸ LieAlgebra.center ℚ H) = 2 := by
    have hAdd := Submodule.finrank_quotient_add_finrank (LieAlgebra.center ℚ H).toSubmodule
    rw [TauCeti.finrank_heisenberg] at hAdd
    change Module.finrank ℚ (H ⧸ LieAlgebra.center ℚ H) +
      Module.finrank ℚ (LieAlgebra.center ℚ H) = 3 at hAdd
    omega
  let eLCS1 : LieModule.lowerCentralSeries ℚ H H 1 ≃ₗ[ℚ] ↥(ℚ ∙ TauCeti.heisenbergZ ℚ) :=
    LinearEquiv.ofEq _ _
      (TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ ℚ)
  have hRankLCS1 : Module.finrank ℚ (LieModule.lowerCentralSeries ℚ H H 1) = 1 :=
    eLCS1.finrank_eq.trans hRankSpan
  have hDerivedEq : (LieAlgebra.derivedSeries ℚ H 1).toSubmodule =
      (LieModule.lowerCentralSeries ℚ H H 1).toSubmodule := by
    rw [← LeftLeibnizAlgebra.derivedIdeal_toSubmodule_eq_derivedSeries_one,
      ← LeftLeibnizAlgebra.lowerCentralSeries_two,
      ← show ((1 + 1 : ℕ) : Ordinal.{0}) = 2 by norm_num,
      LeftLeibnizAlgebra.lowerCentralSeries_nat_succ_eq_lieLowerCentralSeries]
  let eDerived : LieAlgebra.derivedSeries ℚ H 1 ≃ₗ[ℚ] LieModule.lowerCentralSeries ℚ H H 1 :=
    LinearEquiv.ofEq _ _ hDerivedEq
  have hRankDerived : Module.finrank ℚ (LieAlgebra.derivedSeries ℚ H 1) = 1 :=
    eDerived.finrank_eq.trans hRankLCS1
  have hUcs1 : ((⊥ : LieIdeal ℚ H).ucs 1).toSubmodule = (LieAlgebra.center ℚ H).toSubmodule := by
    rw [← LeftLeibnizAlgebra.upperCentralSeries_nat_eq_ucs, Nat.cast_one,
      LeftLeibnizAlgebra.upperCentralSeries_one,
      LeftLeibnizAlgebra.center_toSubmodule_eq_lieCenter]
  let eUcs1 : (H ⧸ (⊥ : LieIdeal ℚ H).ucs 1) ≃ₗ[ℚ] (H ⧸ LieAlgebra.center ℚ H) :=
    Submodule.quotEquivOfEq _ _ hUcs1
  have hQuotUcs1 : Module.finrank ℚ (H ⧸ (⊥ : LieIdeal ℚ H).ucs 1) = 2 :=
    eUcs1.finrank_eq.trans hQuotCenter
  refine ⟨hQuotCenter, hRankDerived, ?_, hQuotUcs1, hRankLCS1, ?_⟩
  · rw [hRankDerived, hQuotCenter]; omega
  · rw [hRankLCS1, hQuotUcs1]; omega

/-- Explicit instantiation of Hegarty's corollaries `Papers.arxiv_2105_02610.corollary_2_3` on
`CyclicLeibniz ℚ` (`dim(L / A_L(Der(L))) = 2`, `dim [L, Der(L)] = 2 ≤ 2 * (2 + 1)`) and
`Papers.arxiv_2105_02610.corollary_2_4` on `TauCeti.heisenberg ℚ`
(`dim(H / ⋂ α, ker α) = 3`, `dim(⨆ α, range α) = 3 ≤ 3 * (3 + 1) / 2` via the scaling
derivations `(x, y, z) ↦ (x, 0, z)` and `(x, y, z) ↦ (0, y, z)`). -/
theorem hegarty_corollary_2_3_and_2_4_witness :
    let L := CyclicLeibniz ℚ
    let DTop : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ L) := ⊤
    let H := TauCeti.heisenberg ℚ
    Module.finrank ℚ (L ⧸ dCenter L DTop le_top) = 2 ∧
      Module.finrank ℚ (dDerived L DTop) = 2 ∧
      Module.finrank ℚ (dDerived L DTop) ≤
        Module.finrank ℚ (L ⧸ dCenter L DTop le_top) *
          (Module.finrank ℚ (L ⧸ dCenter L DTop le_top) + 1) ∧
      Module.finrank ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) = 3 ∧
      Module.finrank ℚ ↥(⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H)) = 3 ∧
      Module.finrank ℚ ↥(⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H)) ≤
        Module.finrank ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) *
          (Module.finrank ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) + 1) /
          2 := by
  intro L DTop H
  let eL : L ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x ↦ ![x.1, x.2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ CyclicLeibniz.mk (v 0) (v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  have hFinL : Module.finrank ℚ L = 2 := eL.finrank_eq.trans (Module.finrank_fin_fun ℚ)
  have hDCenterEq : (dCenter L DTop le_top).toSubmodule = (⊥ : Submodule ℚ L) := by
    rw [CyclicLeibniz.dCenter_top_eq_bot_rat, LeftLeibnizIdeal.bot_toSubmodule]
  let eQuotL : (L ⧸ dCenter L DTop le_top) ≃ₗ[ℚ] L :=
    (Submodule.quotEquivOfEq _ _ hDCenterEq).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
  have hFinQuotL : FiniteDimensional ℚ (L ⧸ dCenter L DTop le_top) :=
    eQuotL.symm.finiteDimensional
  have hRankQuotL : Module.finrank ℚ (L ⧸ dCenter L DTop le_top) = 2 :=
    eQuotL.finrank_eq.trans hFinL
  let eDerivedL : dDerived L DTop ≃ₗ[ℚ] L :=
    LinearEquiv.ofTop (dDerived L DTop) CyclicLeibniz.dDerived_top_eq_top_rat
  have hRankDerivedL : Module.finrank ℚ (dDerived L DTop) = 2 :=
    eDerivedL.finrank_eq.trans hFinL
  have hBoundL :
      Module.finrank ℚ (dDerived L DTop) ≤
        Module.finrank ℚ (L ⧸ dCenter L DTop le_top) *
          (Module.finrank ℚ (L ⧸ dCenter L DTop le_top) + 1) :=
    (corollary_2_3 (F := ℚ) (L := L)).2
  let coord : H →ₗ[ℚ] (Fin 3 → ℚ) := (TauCeti.heisenbergEquivFun ℚ).toLinearMap
  have hCoordX : coord (TauCeti.heisenbergX ℚ) = ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [coord, H]
  have hCoordY : coord (TauCeti.heisenbergY ℚ) = ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [coord, H]
  have hCoordZ : coord (TauCeti.heisenbergZ ℚ) = ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [coord, H]
  have hLie (A B : H) :
      ⁅A, B⁆ = (coord A 0 * coord B 1 - coord B 0 * coord A 1) • TauCeti.heisenbergZ ℚ := by
    rw [TauCeti.lie_eq_smul_heisenbergZ A B]
    simp only [coord, H, LinearEquiv.coe_coe, TauCeti.heisenbergEquivFun_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  let δ₁Map : H →ₗ[ℚ] H :=
    { toFun := fun A ↦
        coord A 0 • TauCeti.heisenbergX ℚ + coord A 2 • TauCeti.heisenbergZ ℚ
      map_add' := fun A B ↦ by
        simp only [map_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun r A ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hδ₁Z : δ₁Map (TauCeti.heisenbergZ ℚ) = TauCeti.heisenbergZ ℚ := by
    change coord (TauCeti.heisenbergZ ℚ) 0 • TauCeti.heisenbergX ℚ +
        coord (TauCeti.heisenbergZ ℚ) 2 • TauCeti.heisenbergZ ℚ =
      TauCeti.heisenbergZ ℚ
    simp [hCoordZ]
  let δ₁ : LieDerivation ℚ H H :=
    ⟨δ₁Map, fun A B ↦ by
      have hAB : δ₁Map ⁅A, B⁆ =
          (coord A 0 * coord B 1 - coord B 0 * coord A 1) • TauCeti.heisenbergZ ℚ := by
        rw [hLie A B, map_smul, hδ₁Z]
      have hAX : ⁅A, TauCeti.heisenbergX ℚ⁆ = -(coord A 1) • TauCeti.heisenbergZ ℚ := by
        rw [hLie]
        simp [hCoordX]
      have h1 : ⁅A, δ₁Map B⁆ = -(coord B 0 * coord A 1) • TauCeti.heisenbergZ ℚ := by
        change ⁅A, coord B 0 • TauCeti.heisenbergX ℚ + coord B 2 • TauCeti.heisenbergZ ℚ⁆ = _
        rw [lie_add, lie_smul, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, add_zero, hAX,
          neg_smul, smul_neg, smul_smul, ← neg_smul]
      have h2 : ⁅B, δ₁Map A⁆ = -(coord A 0 * coord B 1) • TauCeti.heisenbergZ ℚ := by
        have hBX : ⁅B, TauCeti.heisenbergX ℚ⁆ = -(coord B 1) • TauCeti.heisenbergZ ℚ := by
          rw [hLie]
          simp [hCoordX]
        change ⁅B, coord A 0 • TauCeti.heisenbergX ℚ + coord A 2 • TauCeti.heisenbergZ ℚ⁆ = _
        rw [lie_add, lie_smul, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, add_zero, hBX,
          neg_smul, smul_neg, smul_smul, ← neg_smul]
      rw [hAB, h1, h2, ← sub_smul]
      congr 1
      ring⟩
  let δ₂Map : H →ₗ[ℚ] H :=
    { toFun := fun A ↦
        coord A 1 • TauCeti.heisenbergY ℚ + coord A 2 • TauCeti.heisenbergZ ℚ
      map_add' := fun A B ↦ by
        simp only [map_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun r A ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hδ₂Z : δ₂Map (TauCeti.heisenbergZ ℚ) = TauCeti.heisenbergZ ℚ := by
    change coord (TauCeti.heisenbergZ ℚ) 1 • TauCeti.heisenbergY ℚ +
        coord (TauCeti.heisenbergZ ℚ) 2 • TauCeti.heisenbergZ ℚ =
      TauCeti.heisenbergZ ℚ
    simp [hCoordZ]
  let δ₂ : LieDerivation ℚ H H :=
    ⟨δ₂Map, fun A B ↦ by
      have hAB : δ₂Map ⁅A, B⁆ =
          (coord A 0 * coord B 1 - coord B 0 * coord A 1) • TauCeti.heisenbergZ ℚ := by
        rw [hLie A B, map_smul, hδ₂Z]
      have hAY : ⁅A, TauCeti.heisenbergY ℚ⁆ = coord A 0 • TauCeti.heisenbergZ ℚ := by
        rw [hLie]
        simp [hCoordY]
      have h1 : ⁅A, δ₂Map B⁆ = (coord A 0 * coord B 1) • TauCeti.heisenbergZ ℚ := by
        change ⁅A, coord B 1 • TauCeti.heisenbergY ℚ + coord B 2 • TauCeti.heisenbergZ ℚ⁆ = _
        rw [lie_add, lie_smul, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, add_zero, hAY,
          smul_smul, mul_comm]
      have h2 : ⁅B, δ₂Map A⁆ = (coord B 0 * coord A 1) • TauCeti.heisenbergZ ℚ := by
        have hBY : ⁅B, TauCeti.heisenbergY ℚ⁆ = coord B 0 • TauCeti.heisenbergZ ℚ := by
          rw [hLie]
          simp [hCoordY]
        change ⁅B, coord A 1 • TauCeti.heisenbergY ℚ + coord A 2 • TauCeti.heisenbergZ ℚ⁆ = _
        rw [lie_add, lie_smul, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, add_zero, hBY,
          smul_smul, mul_comm]
      rw [hAB, h1, h2, ← sub_smul]⟩
  have hInfKer : (⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    rw [Submodule.mem_iInf] at hA
    have h1 : δ₁ A = 0 := LinearMap.mem_ker.mp (hA δ₁)
    have h2 : δ₂ A = 0 := LinearMap.mem_ker.mp (hA δ₂)
    have h01 : coord A 0 = 0 := by
      have hv := congrArg (fun M : H ↦ coord M 0) h1
      change coord (coord A 0 • TauCeti.heisenbergX ℚ + coord A 2 • TauCeti.heisenbergZ ℚ) 0 =
        coord 0 0 at hv
      simpa [map_add, map_smul, hCoordX, hCoordZ] using hv
    have h02 : coord A 2 = 0 := by
      have hv := congrArg (fun M : H ↦ coord M 2) h1
      change coord (coord A 0 • TauCeti.heisenbergX ℚ + coord A 2 • TauCeti.heisenbergZ ℚ) 2 =
        coord 0 2 at hv
      simpa [map_add, map_smul, hCoordX, hCoordZ] using hv
    have h12 : coord A 1 = 0 := by
      have hv := congrArg (fun M : H ↦ coord M 1) h2
      change coord (coord A 1 • TauCeti.heisenbergY ℚ + coord A 2 • TauCeti.heisenbergZ ℚ) 1 =
        coord 0 1 at hv
      simpa [map_add, map_smul, hCoordY, hCoordZ] using hv
    rw [Submodule.mem_bot]
    exact (TauCeti.heisenbergEquivFun ℚ).injective (by
      rw [map_zero]
      ext i
      fin_cases i
      · exact h01
      · exact h12
      · exact h02)
  have hSupRange : (⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H)) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    have hX : TauCeti.heisenbergX ℚ ∈
        ⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H) :=
      Submodule.mem_iSup_of_mem δ₁ ⟨TauCeti.heisenbergX ℚ, by
        change coord (TauCeti.heisenbergX ℚ) 0 • TauCeti.heisenbergX ℚ +
            coord (TauCeti.heisenbergX ℚ) 2 • TauCeti.heisenbergZ ℚ =
          TauCeti.heisenbergX ℚ
        simp [hCoordX]⟩
    have hY : TauCeti.heisenbergY ℚ ∈
        ⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H) :=
      Submodule.mem_iSup_of_mem δ₂ ⟨TauCeti.heisenbergY ℚ, by
        change coord (TauCeti.heisenbergY ℚ) 1 • TauCeti.heisenbergY ℚ +
            coord (TauCeti.heisenbergY ℚ) 2 • TauCeti.heisenbergZ ℚ =
          TauCeti.heisenbergY ℚ
        simp [hCoordY]⟩
    have hZ : TauCeti.heisenbergZ ℚ ∈
        ⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H) :=
      Submodule.mem_iSup_of_mem δ₁ ⟨TauCeti.heisenbergZ ℚ, by
        change coord (TauCeti.heisenbergZ ℚ) 0 • TauCeti.heisenbergX ℚ +
            coord (TauCeti.heisenbergZ ℚ) 2 • TauCeti.heisenbergZ ℚ =
          TauCeti.heisenbergZ ℚ
        simp [hCoordZ]⟩
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hY))
      (Submodule.smul_mem _ _ hZ)
  let eQuotH :
      (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) ≃ₗ[ℚ] H :=
    (Submodule.quotEquivOfEq _ _ hInfKer).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
  have hFinQuotH :
      FiniteDimensional ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) :=
    eQuotH.symm.finiteDimensional
  have hRankQuotH :
      Module.finrank ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) = 3 :=
    eQuotH.finrank_eq.trans (TauCeti.finrank_heisenberg ℚ)
  let eRangeH :
      ↥(⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H)) ≃ₗ[ℚ] H :=
    LinearEquiv.ofTop _ hSupRange
  have hRankRangeH :
      Module.finrank ℚ ↥(⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H)) = 3 :=
    eRangeH.finrank_eq.trans (TauCeti.finrank_heisenberg ℚ)
  have hBoundH :
      Module.finrank ℚ ↥(⨆ α : LieDerivation ℚ H H, LinearMap.range (α : H →ₗ[ℚ] H)) ≤
        Module.finrank ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) *
          (Module.finrank ℚ (H ⧸ ⨅ α : LieDerivation ℚ H H, LinearMap.ker (α : H →ₗ[ℚ] H)) + 1) /
          2 :=
    (corollary_2_4 (F := ℚ) (L := H)).2
  exact ⟨hRankQuotL, hRankDerivedL, hBoundL, hRankQuotH, hRankRangeH, hBoundH⟩

end HeisenbergBenchmark

end Papers.arxiv_2105_02610
