module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Gabriella Szőke, "Topological full
   groups of line-like minimal group actions are amenable", arXiv:2101.02042,
   https://arxiv.org/abs/2101.02042. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02042.DihedralAction
public import Papers.arxiv_2101_02042.GrigorchukOrbit
public import Papers.arxiv_2101_02042.MainTheorem

import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses
import TauCeti.GroupTheory.Amenable.Average

/-!
# Corollaries: Grigorchuk Group (Matte Bon) and Fragmentations (Nekrashevych)

Formalization of Corollaries 1.2 and 1.3 in Section 1 of Szőke,
*"Topological full groups of line-like minimal group actions are amenable"* (`arXiv:2101.02042v1`),
under standard Lean axioms:

- **Corollary 1.2 (Matte Bon, `grigorchukGroup_topologicalFullGroup_hasFoelnerSets`,
  `grigorchukGroup_topologicalFullGroup_amenable`)**: the topological full group of the First
  Grigorchuk group `TreeAut.Fin2.grigorchukGroup` acting minimally on the binary tree boundary
  `ℕ → Fin 2` has Følner sets and is amenable for any group topology.
- **Corollary 1.3 (Nekrashevych, `nekrashevych_fragmentation_topologicalFullGroup_hasFoelnerSets`,
  `nekrashevych_fragmentation_topologicalFullGroup_amenable`)**: for any fragmentations `A, B`
  of the canonical Coxeter generators `DihedralGroup.sr 0` and `DihedralGroup.sr 1` of a minimal
  continuous action of `DihedralGroup 0` ($D_\infty$) on a Cantor space `X`, the topological full
  group of `G = ⟨A, B⟩` acting on `X` has Følner sets and is amenable for any group topology.
- **Non-vacuity (`exists_nonvacuous_nekrashevych_fragmentation`)**: concrete minimal continuous
  `DihedralGroup 0`-action on `ℕ → Bool` (by bitwise negation and the dyadic odometer) together
  with a nontrivial `4`-element fragmentation `A` and `2`-element fragmentation `B` satisfying all
  hypotheses of Corollary 1.3.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2101_02042

section GrigorchukCorollary

/-- **Corollary 1.2 (Matte Bon, `HasFoelnerSets` form)**: the topological full group of the First
Grigorchuk group acting on the boundary `ℕ → Fin 2` of the binary rooted tree has Følner sets. -/
theorem grigorchukGroup_topologicalFullGroup_hasFoelnerSets :
    TauCeti.HasFoelnerSets
      (MulAction.topologicalFullGroup TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2)) := by
  have _ : ContinuousConstSMul TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2) :=
    continuousConstSMul_grigorchukGroup_infWord
  have _ : MulAction.IsMinimal TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2) :=
    isMinimal_grigorchukGroup_infWord
  exact topologicalFullGroup_hasFoelnerSets_of_orbit_intQuasiIsometry
    grigorchukGens.finite_toSet closure_grigorchukGens_eq_top zerosInfWord
    intQuasiIsometry_grayIndexOrbit

/-- **Corollary 1.2 (Matte Bon, `Amenable` form)**: the topological full group of the First
Grigorchuk group acting on the boundary `ℕ → Fin 2` of the binary rooted tree is amenable for any
group topology. -/
theorem grigorchukGroup_topologicalFullGroup_amenable
    (τ : TopologicalSpace
      (MulAction.topologicalFullGroup TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2)))
    (hτ : @IsTopologicalGroup
      (MulAction.topologicalFullGroup TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2)) τ _) :
    @TauCeti.Amenable
      (MulAction.topologicalFullGroup TreeAut.Fin2.grigorchukGroup (ℕ → Fin 2)) _ τ hτ :=
  let _ := τ
  let _ := hτ
  TauCeti.Amenable.of_hasFoelnerSets grigorchukGroup_topologicalFullGroup_hasFoelnerSets

end GrigorchukCorollary

section NekrashevychCorollary

/-- **Corollary 1.3 (Nekrashevych, `HasFoelnerSets` form)**: for any fragmentations `A, B` of a
minimal continuous action of the infinite dihedral group `DihedralGroup 0` (`D_∞ = ⟨sr 0, sr 1⟩`)
on a Cantor space `X`, the topological full group of `G = ⟨A ∪ B⟩` acting on `X` has Følner
sets. -/
theorem nekrashevych_fragmentation_topologicalFullGroup_hasFoelnerSets {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [MulAction (DihedralGroup 0) X] [ContinuousConstSMul (DihedralGroup 0) X]
    [MulAction.IsMinimal (DihedralGroup 0) X]
    {A B : Subgroup (X ≃ₜ X)}
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B) :
    TauCeti.HasFoelnerSets
      (MulAction.topologicalFullGroup
        (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) X) := by
  let G := Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))
  have _ : ContinuousConstSMul G X := ⟨fun g ↦ g.1.continuous⟩
  have _ : MulAction.IsMinimal G X := isMinimal_closure_union_of_isFragmentation hA hB
  obtain ⟨x₀, hqi⟩ := exists_orbit_isQuasiIsometric_closure_union hA hB
  exact topologicalFullGroup_hasFoelnerSets_of_orbit_isQuasiIsometric_int
    (finite_preimage_union_of_isFragmentation hA hB) (closure_preimage_union_eq_top A B) x₀ hqi

/-- **Corollary 1.3 (Nekrashevych, `Amenable` form)**: for any fragmentations `A, B` of a
minimal continuous action of the infinite dihedral group `DihedralGroup 0` (`D_∞ = ⟨sr 0, sr 1⟩`)
on a Cantor space `X`, the topological full group of `G = ⟨A ∪ B⟩` acting on `X` is amenable for
any group topology. -/
theorem nekrashevych_fragmentation_topologicalFullGroup_amenable {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [MulAction (DihedralGroup 0) X] [ContinuousConstSMul (DihedralGroup 0) X]
    [MulAction.IsMinimal (DihedralGroup 0) X]
    {A B : Subgroup (X ≃ₜ X)}
    (hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A)
    (hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B)
    (τ : TopologicalSpace
      (MulAction.topologicalFullGroup
        (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) X))
    (hτ : @IsTopologicalGroup
      (MulAction.topologicalFullGroup
        (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) X) τ _) :
    @TauCeti.Amenable
      (MulAction.topologicalFullGroup
        (Subgroup.closure ((A : Set (X ≃ₜ X)) ∪ (B : Set (X ≃ₜ X)))) X) _ τ hτ :=
  let _ := τ
  let _ := hτ
  TauCeti.Amenable.of_hasFoelnerSets
    (nekrashevych_fragmentation_topologicalFullGroup_hasFoelnerSets hA hB)

end NekrashevychCorollary

section NonVacuityWitness

private def bitNotHomeo : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := !x n
  invFun x n := !x n
  left_inv x := funext fun n ↦ Bool.not_not (x n)
  right_inv x := funext fun n ↦ Bool.not_not (x n)
  continuous_toFun := continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)
  continuous_invFun :=
    continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

private lemma bitNotHomeo_sq : bitNotHomeo * bitNotHomeo = 1 := by
  ext x n; exact Bool.not_not (x n)

private lemma bitNotHomeo_conj_odometer :
    bitNotHomeo * PiNat.odometer * bitNotHomeo = PiNat.odometer⁻¹ := by
  ext x n
  change (!(PiNat.odometer (fun m ↦ !x m) n)) = PiNat.odometer.symm x n
  exact (PiNat.odometer_symm_apply x n).symm

private lemma bitNotHomeo_conj_odometer_zpow (k : ℤ) :
    bitNotHomeo * (PiNat.odometer ^ k) * bitNotHomeo = PiNat.odometer ^ (-k) := by
  let c : ((ℕ → Bool) ≃ₜ (ℕ → Bool)) →* ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
    { toFun := fun h ↦ bitNotHomeo * h * bitNotHomeo
      map_one' := by simp [bitNotHomeo_sq]
      map_mul' := fun h₁ h₂ ↦ by
        calc bitNotHomeo * (h₁ * h₂) * bitNotHomeo
            = bitNotHomeo * h₁ * (bitNotHomeo * bitNotHomeo) * h₂ * bitNotHomeo := by
                rw [bitNotHomeo_sq, mul_one]; group
          _ = (bitNotHomeo * h₁ * bitNotHomeo) * (bitNotHomeo * h₂ * bitNotHomeo) := by
                group }
  have hc := map_zpow c PiNat.odometer k
  simpa [c, bitNotHomeo_conj_odometer, zpow_neg] using hc

private def dihedralOdoHom : DihedralGroup 0 →* ((ℕ → Bool) ≃ₜ (ℕ → Bool)) where
  toFun
    | DihedralGroup.r k => PiNat.odometer ^ (ZMod.cast k : ℤ)
    | DihedralGroup.sr k => bitNotHomeo * (PiNat.odometer ^ (ZMod.cast k : ℤ))
  map_one' := by
    change PiNat.odometer ^ (ZMod.cast (0 : ZMod 0) : ℤ) = 1
    simp
  map_mul' g₁ g₂ := by
    have hadd (a b : ZMod 0) : (ZMod.cast (a + b) : ℤ) = ZMod.cast a + ZMod.cast b := rfl
    have hsub (a b : ZMod 0) : (ZMod.cast (a - b) : ℤ) = ZMod.cast a - ZMod.cast b := rfl
    rcases g₁ with i | i <;> rcases g₂ with j | j
    · change PiNat.odometer ^ (ZMod.cast (i + j) : ℤ) =
          (PiNat.odometer ^ (ZMod.cast i : ℤ)) * (PiNat.odometer ^ (ZMod.cast j : ℤ))
      rw [hadd, zpow_add]
    · change bitNotHomeo * (PiNat.odometer ^ (ZMod.cast (j - i) : ℤ)) =
          (PiNat.odometer ^ (ZMod.cast i : ℤ)) *
            (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast j : ℤ)))
      have hij : (ZMod.cast (j - i) : ℤ) = -(ZMod.cast i : ℤ) + (ZMod.cast j : ℤ) := by
        rw [hsub]; ring
      have hconj' :
          (PiNat.odometer ^ (ZMod.cast i : ℤ)) * bitNotHomeo =
            bitNotHomeo * (PiNat.odometer ^ (-(ZMod.cast i : ℤ))) := by
        calc (PiNat.odometer ^ (ZMod.cast i : ℤ)) * bitNotHomeo
            = (bitNotHomeo * bitNotHomeo) * (PiNat.odometer ^ (ZMod.cast i : ℤ)) *
                bitNotHomeo := by rw [bitNotHomeo_sq, one_mul]
          _ = bitNotHomeo * (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast i : ℤ)) *
                bitNotHomeo) := by group
          _ = bitNotHomeo * (PiNat.odometer ^ (-(ZMod.cast i : ℤ))) := by
                rw [bitNotHomeo_conj_odometer_zpow]
      calc bitNotHomeo * (PiNat.odometer ^ (ZMod.cast (j - i) : ℤ))
          = bitNotHomeo * (PiNat.odometer ^ (-(ZMod.cast i : ℤ)) *
              PiNat.odometer ^ (ZMod.cast j : ℤ)) := by rw [hij, zpow_add]
        _ = (bitNotHomeo * (PiNat.odometer ^ (-(ZMod.cast i : ℤ)))) *
              (PiNat.odometer ^ (ZMod.cast j : ℤ)) := by rw [← mul_assoc]
        _ = ((PiNat.odometer ^ (ZMod.cast i : ℤ)) * bitNotHomeo) *
              (PiNat.odometer ^ (ZMod.cast j : ℤ)) := by rw [← hconj']
        _ = (PiNat.odometer ^ (ZMod.cast i : ℤ)) *
              (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast j : ℤ))) := by rw [mul_assoc]
    · change bitNotHomeo * (PiNat.odometer ^ (ZMod.cast (i + j) : ℤ)) =
          (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast i : ℤ))) *
            (PiNat.odometer ^ (ZMod.cast j : ℤ))
      rw [hadd, zpow_add, mul_assoc]
    · change PiNat.odometer ^ (ZMod.cast (j - i) : ℤ) =
          (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast i : ℤ))) *
            (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast j : ℤ)))
      have hij : (ZMod.cast (j - i) : ℤ) = -(ZMod.cast i : ℤ) + (ZMod.cast j : ℤ) := by
        rw [hsub]; ring
      calc PiNat.odometer ^ (ZMod.cast (j - i) : ℤ)
          = (PiNat.odometer ^ (-(ZMod.cast i : ℤ))) *
              (PiNat.odometer ^ (ZMod.cast j : ℤ)) := by rw [hij, zpow_add]
        _ = (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast i : ℤ)) * bitNotHomeo) *
              (PiNat.odometer ^ (ZMod.cast j : ℤ)) := by rw [bitNotHomeo_conj_odometer_zpow]
        _ = (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast i : ℤ))) *
              (bitNotHomeo * (PiNat.odometer ^ (ZMod.cast j : ℤ))) := by group

private lemma isClopen_eq01 : IsClopen {y : ℕ → Bool | y 0 = y 1} :=
  (isClopen_discrete {p : Bool × Bool | p.1 = p.2}).preimage
    (f := fun y : ℕ → Bool ↦ (y 0, y 1))
    ((continuous_apply 0).prodMk (continuous_apply 1))

private def fragEven : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x := if x 0 = x 1 then bitNotHomeo x else x
  invFun x := if x 0 = x 1 then bitNotHomeo x else x
  left_inv x := by
    by_cases h : x 0 = x 1
    · simp [h, bitNotHomeo]
    · simp [h]
  right_inv x := by
    by_cases h : x 0 = x 1
    · simp [h, bitNotHomeo]
    · simp [h]
  continuous_toFun := by
    have hcond : ∀ x : ℕ → Bool, x ∈ frontier {y : ℕ → Bool | y 0 = y 1} →
        bitNotHomeo x = x := fun x hx ↦ by
      rw [isClopen_eq01.frontier_eq] at hx
      exact False.elim hx
    change Continuous (fun x : ℕ → Bool ↦ if x ∈ {y : ℕ → Bool | y 0 = y 1} then
      bitNotHomeo x else x)
    exact Continuous.if hcond bitNotHomeo.continuous continuous_id
  continuous_invFun := by
    have hcond : ∀ x : ℕ → Bool, x ∈ frontier {y : ℕ → Bool | y 0 = y 1} →
        bitNotHomeo x = x := fun x hx ↦ by
      rw [isClopen_eq01.frontier_eq] at hx
      exact False.elim hx
    change Continuous (fun x : ℕ → Bool ↦ if x ∈ {y : ℕ → Bool | y 0 = y 1} then
      bitNotHomeo x else x)
    exact Continuous.if hcond bitNotHomeo.continuous continuous_id

private def fragOdd : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x := if x 0 ≠ x 1 then bitNotHomeo x else x
  invFun x := if x 0 ≠ x 1 then bitNotHomeo x else x
  left_inv x := by
    by_cases h : x 0 ≠ x 1
    · simp [h, bitNotHomeo]
    · simp [h]
  right_inv x := by
    by_cases h : x 0 ≠ x 1
    · simp [h, bitNotHomeo]
    · simp [h]
  continuous_toFun := by
    have hcond : ∀ x : ℕ → Bool, x ∈ frontier {y : ℕ → Bool | y 0 ≠ y 1} →
        bitNotHomeo x = x := fun x hx ↦ by
      change x ∈ frontier ({y : ℕ → Bool | y 0 = y 1}ᶜ) at hx
      rw [isClopen_eq01.compl.frontier_eq] at hx
      exact False.elim hx
    change Continuous (fun x : ℕ → Bool ↦ if x ∈ {y : ℕ → Bool | y 0 ≠ y 1} then
      bitNotHomeo x else x)
    exact Continuous.if hcond bitNotHomeo.continuous continuous_id
  continuous_invFun := by
    have hcond : ∀ x : ℕ → Bool, x ∈ frontier {y : ℕ → Bool | y 0 ≠ y 1} →
        bitNotHomeo x = x := fun x hx ↦ by
      change x ∈ frontier ({y : ℕ → Bool | y 0 = y 1}ᶜ) at hx
      rw [isClopen_eq01.compl.frontier_eq] at hx
      exact False.elim hx
    change Continuous (fun x : ℕ → Bool ↦ if x ∈ {y : ℕ → Bool | y 0 ≠ y 1} then
      bitNotHomeo x else x)
    exact Continuous.if hcond bitNotHomeo.continuous continuous_id

private lemma fragEven_sq : fragEven * fragEven = 1 := by
  ext x n
  change fragEven (fragEven x) n = x n
  exact congrFun (fragEven.left_inv x) n

private lemma fragOdd_sq : fragOdd * fragOdd = 1 := by
  ext x n
  change fragOdd (fragOdd x) n = x n
  exact congrFun (fragOdd.left_inv x) n

private lemma fragEven_mul_fragOdd : fragEven * fragOdd = bitNotHomeo := by
  ext x n
  change fragEven (fragOdd x) n = bitNotHomeo x n
  by_cases h : x 0 = x 1
  · simp [fragEven, fragOdd, h, bitNotHomeo]
  · simp [fragEven, fragOdd, h, bitNotHomeo]

private lemma fragOdd_mul_fragEven : fragOdd * fragEven = bitNotHomeo := by
  ext x n
  change fragOdd (fragEven x) n = bitNotHomeo x n
  by_cases h : x 0 = x 1
  · simp [fragEven, fragOdd, h, bitNotHomeo]
  · simp [fragEven, fragOdd, h, bitNotHomeo]

private lemma fragEven_mul_bitNot : fragEven * bitNotHomeo = fragOdd := by
  rw [← fragEven_mul_fragOdd, ← mul_assoc, fragEven_sq, one_mul]

private lemma bitNot_mul_fragEven : bitNotHomeo * fragEven = fragOdd := by
  rw [← fragOdd_mul_fragEven, mul_assoc, fragEven_sq, mul_one]

private lemma fragOdd_mul_bitNot : fragOdd * bitNotHomeo = fragEven := by
  rw [← fragOdd_mul_fragEven, ← mul_assoc, fragOdd_sq, one_mul]

private lemma bitNot_mul_fragOdd : bitNotHomeo * fragOdd = fragEven := by
  rw [← fragEven_mul_fragOdd, mul_assoc, fragOdd_sq, mul_one]

/-- **Non-vacuity witness for Corollary 1.3 (Nekrashevych)**: the Cantor space `ℕ → Bool` admits
a minimal continuous action of `DihedralGroup 0` (via bitwise negation and `PiNat.odometer`) and
genuine fragmentations `A, B` (with `2 < Nat.card A`) satisfying all hypotheses of
`nekrashevych_fragmentation_topologicalFullGroup_hasFoelnerSets`. -/
theorem exists_nonvacuous_nekrashevych_fragmentation :
    ∃ (mX : MulAction (DihedralGroup 0) (ℕ → Bool))
      (hc : @ContinuousConstSMul (DihedralGroup 0) (ℕ → Bool) _ mX.toSMul),
      @MulAction.IsMinimal (DihedralGroup 0) (ℕ → Bool) _ _ mX ∧
      ∃ (A B : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool))),
        2 < Nat.card A ∧
        (@IsFragmentation (ℕ → Bool) _
          (@Homeomorph.smul (ℕ → Bool) (DihedralGroup 0) _ _ mX hc (DihedralGroup.sr 0)) A) ∧
        (@IsFragmentation (ℕ → Bool) _
          (@Homeomorph.smul (ℕ → Bool) (DihedralGroup 0) _ _ mX hc (DihedralGroup.sr 1)) B) ∧
        TauCeti.HasFoelnerSets
          (MulAction.topologicalFullGroup
            (Subgroup.closure ((A : Set ((ℕ → Bool) ≃ₜ (ℕ → Bool))) ∪
              (B : Set ((ℕ → Bool) ≃ₜ (ℕ → Bool))))) (ℕ → Bool)) := by
  let mX : MulAction (DihedralGroup 0) (ℕ → Bool) := MulAction.compHom (ℕ → Bool) dihedralOdoHom
  let hc : @ContinuousConstSMul (DihedralGroup 0) (ℕ → Bool) _ mX.toSMul :=
    ⟨fun g ↦ (dihedralOdoHom g).continuous⟩
  let _ := mX
  let _ := hc
  have hm : MulAction.IsMinimal (DihedralGroup 0) (ℕ → Bool) := ⟨fun x ↦ by
    let _ : AddAction ℤ (ℕ → Bool) := Dynamics.odometerAddAction
    have _ : AddAction.IsMinimal ℤ (ℕ → Bool) := Dynamics.isMinimal_odometerAddAction
    have hdense : Dense (AddAction.orbit ℤ x) := AddAction.dense_orbit ℤ x
    refine hdense.mono fun y hy ↦ ?_
    obtain ⟨k, hk⟩ := AddAction.mem_orbit_iff.mp hy
    refine ⟨DihedralGroup.r (k : ZMod 0), ?_⟩
    change (PiNat.odometer ^ k) x = y
    exact (Dynamics.odometerAddAction_vadd k x).symm.trans hk⟩
  have _ := hm
  let A : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) := Subgroup.closure {fragEven, fragOdd}
  let B : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
    Subgroup.zpowers (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0))
  have hA_mem : ∀ h ∈ A, h = 1 ∨ h = fragEven ∨ h = fragOdd ∨ h = bitNotHomeo := by
    intro h hh
    refine Subgroup.closure_induction
      (p := fun k _ ↦ k = 1 ∨ k = fragEven ∨ k = fragOdd ∨ k = bitNotHomeo)
      (fun k hk ↦ by
        rcases hk with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))
      (Or.inl rfl)
      (fun _ _ _ _ ih₁ ih₂ ↦ by
        rcases ih₁ with rfl | rfl | rfl | rfl <;> rcases ih₂ with rfl | rfl | rfl | rfl <;>
          simp [fragEven_sq, fragOdd_sq, bitNotHomeo_sq, fragEven_mul_fragOdd,
            fragOdd_mul_fragEven, fragEven_mul_bitNot, bitNot_mul_fragEven,
            fragOdd_mul_bitNot, bitNot_mul_fragOdd])
      (fun k _ ih ↦ by
        rcases ih with rfl | rfl | rfl | rfl
        · simp
        · rw [inv_eq_of_mul_eq_one_left fragEven_sq]; exact Or.inr (Or.inl rfl)
        · rw [inv_eq_of_mul_eq_one_left fragOdd_sq]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [inv_eq_of_mul_eq_one_left bitNotHomeo_sq]; exact Or.inr (Or.inr (Or.inr rfl)))
      hh
  have hfinA : Finite A := by
    have hsub : (A : Set ((ℕ → Bool) ≃ₜ (ℕ → Bool))) ⊆ {1, fragEven, fragOdd, bitNotHomeo} :=
      fun h hh ↦ hA_mem h hh
    exact Set.Finite.to_subtype
      ((((Set.finite_singleton _).insert _).insert _).insert _ |>.subset hsub)
  have hsmul0 : Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0) = bitNotHomeo := by
    ext x n
    change dihedralOdoHom (DihedralGroup.sr 0) x n = bitNotHomeo x n
    simp [dihedralOdoHom]
  have hA : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 0 : DihedralGroup 0)) A := by
    rw [hsmul0, isFragmentation_iff]
    refine ⟨hfinA, fun h hh x ↦ ?_, fun x ↦ ⟨bitNotHomeo, ?_, rfl⟩⟩
    · rcases hA_mem h hh with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · by_cases h : x 0 = x 1 <;> simp [fragEven, h]
      · by_cases h : x 0 ≠ x 1 <;> simp [fragOdd, h]
      · exact Or.inr rfl
    · rw [← fragEven_mul_fragOdd]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  let b : (ℕ → Bool) ≃ₜ (ℕ → Bool) := Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)
  have hb_sq : b * b = 1 := by
    apply Homeomorph.ext
    intro x
    change (DihedralGroup.sr 1 : DihedralGroup 0) •
        ((DihedralGroup.sr 1 : DihedralGroup 0) • x) = x
    rw [← mul_smul, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero, one_smul]
  have hB_mem : ∀ h ∈ B, h = 1 ∨ h = b := fun h hh ↦ by
    have hcl : B = Subgroup.closure ({b} : Set ((ℕ → Bool) ≃ₜ (ℕ → Bool))) :=
      Subgroup.zpowers_eq_closure b
    rw [hcl] at hh
    refine Subgroup.closure_induction (p := fun k _ ↦ k = 1 ∨ k = b)
      (fun k hk ↦ Or.inr (Set.mem_singleton_iff.mp hk)) (Or.inl rfl)
      (fun _ _ _ _ ih₁ ih₂ ↦ by
        rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl <;> simp [hb_sq])
      (fun k _ ih ↦ by
        rcases ih with rfl | rfl
        · simp
        · rw [inv_eq_of_mul_eq_one_left hb_sq]; exact Or.inr rfl) hh
  have hfinB : Finite B := Set.Finite.to_subtype
    (((Set.finite_singleton b).insert (1 : (ℕ → Bool) ≃ₜ (ℕ → Bool))).subset fun h hh ↦
      hB_mem h hh)
  have hB : IsFragmentation (Homeomorph.smul (DihedralGroup.sr 1 : DihedralGroup 0)) B := by
    rw [isFragmentation_iff]
    refine ⟨hfinB, fun h hh x ↦ ?_, fun x ↦ ⟨b, Subgroup.mem_zpowers b, rfl⟩⟩
    rcases hB_mem h hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcardA : 2 < Nat.card A := by
    let x₀ : ℕ → Bool := fun _ ↦ false
    let x₁ : ℕ → Bool := fun n ↦ decide (n = 0)
    have h1_even : (1 : A) ≠ ⟨fragEven, Subgroup.subset_closure (by simp)⟩ := fun h ↦ by
      have hx := congrArg (fun u : A ↦ u.1 x₀ 0) h
      simp [fragEven, x₀, bitNotHomeo] at hx
    have h1_odd : (1 : A) ≠ ⟨fragOdd, Subgroup.subset_closure (by simp)⟩ := fun h ↦ by
      have hx := congrArg (fun u : A ↦ u.1 x₁ 0) h
      simp [fragOdd, x₁, bitNotHomeo] at hx
    have heven_odd : (⟨fragEven, Subgroup.subset_closure (by simp)⟩ : A) ≠
        ⟨fragOdd, Subgroup.subset_closure (by simp)⟩ := fun h ↦ by
      have hx := congrArg (fun u : A ↦ u.1 x₀ 0) h
      simp [fragEven, fragOdd, x₀, bitNotHomeo] at hx
    let f : Fin 3 → A := ![1, ⟨fragEven, Subgroup.subset_closure (by simp)⟩,
      ⟨fragOdd, Subgroup.subset_closure (by simp)⟩]
    have hf : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h1_even | exact absurd hij h1_odd |
          exact absurd hij heven_odd | exact absurd hij.symm h1_even |
          exact absurd hij.symm h1_odd | exact absurd hij.symm heven_odd
    have _ : Finite A := hfinA
    have _ : Fintype A := Fintype.ofFinite A
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at hle
    rw [Nat.card_eq_fintype_card]
    omega
  exact ⟨mX, hc, hm, A, B, hcardA, hA, hB,
    nekrashevych_fragmentation_topologicalFullGroup_hasFoelnerSets hA hB⟩

end NonVacuityWitness

end Papers.arxiv_2101_02042

end

end
