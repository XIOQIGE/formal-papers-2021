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

public import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient
public import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2106_03247.InvariantVectorsCore
public import Papers.arxiv_2106_03247.TrivialQuotient
public import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard

/-!
# Invariant Vector Dimensions for Generalized Hyperbolic Planes (Theorem 5.4)

Section 5 (`\label{InvVect}`) generalized hyperbolic plane theorem of Shaul Zemel, *Integral Bases
and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- `finrank_weilInvariantSubspace_hyperbolic`: Theorem 5.4 (`\label{hypplane}`), expressing
  `dim ℂ[H(G)]^{inv}` as `∑_{0 < m ∣ n} isoSubgroupCount G (ℤ/nℤ × ℤ/mℤ) * φ(m)` for every
  finite abelian group `G`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex CongruenceSubgroup ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

/-! ## Hyperbolic Axis Basis, Congruence Descent, and Theorem 5.4 (`\label{hypplane}`) -/

section HyperbolicPlaneInvariants

private lemma weilInner_sum_right' {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [FiniteQuadraticModule.weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using
    Finset.sum_comm

private def axisElt {G : Type u} [AddCommGroup G] [Finite G] (χ : CharacterModule G) :
    (hyperbolic G).carrier :=
  (0, χ)

private noncomputable def hyperbolicAxisBasis (G : Type u) [AddCommGroup G] [Finite G] :
    Module.Basis (CharacterModule G × CharacterModule G) ℂ (hyperbolic G → ℂ) :=
  let _ : Fintype (CharacterModule G × CharacterModule G) := Fintype.ofFinite _
  let H : AddSubgroup (hyperbolic G) :=
    (⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G))
  let v : (CharacterModule G × CharacterModule G) → (hyperbolic G → ℂ) :=
    fun p ↦ vecH (hyperbolic G) H (axisElt p.1) (axisElt p.2)
  have hSelf : (hyperbolic G).toFiniteBilinearModule.orthogonalComplement H = H := by
    have hL := (isLagrangian_hyperbolic_top_prod_bot G).toFiniteBilinearModule (hyperbolic G)
    exact ((hyperbolic G).toFiniteBilinearModule.isLagrangian_def H).mp hL |>.symm
  have hortho : ∀ p q : CharacterModule G × CharacterModule G,
      (hyperbolic G).weilInner (v p) (v q) =
        @ite ℂ (p = q) (Classical.propDecidable _) 1 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl]
      exact weilInner_vecH_self H (axisElt p.1) (axisElt p.2)
    · rw [ite_eq_right hpq]
      dsimp only [v]
      rw [weilInner_vecH, ite_eq_right]
      rintro ⟨h1, h2⟩
      rw [hSelf] at h2
      have hq2 : q.2 = p.2 := sub_eq_zero.mp (AddSubgroup.mem_prod.mp h1).2
      have hq1 : p.1 = q.1 := sub_eq_zero.mp (AddSubgroup.mem_prod.mp h2).2
      exact hpq (Prod.ext hq1 hq2.symm)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have h0 : (hyperbolic G).weilInner (v p) (∑ q, c q • v q) = 0 := by
      rw [hc, weilInner_zero_right]
    simp_rw [weilInner_sum_right', weilInner_smul_right, hortho] at h0
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
    simpa using h0
  have hcard : Fintype.card (CharacterModule G × CharacterModule G) =
      Module.finrank ℂ (hyperbolic G → ℂ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, natCard_characterModule, ← pow_two,
      ← natCard_hyperbolic G, (hyperbolic G).finrank_fun_eq_natCard]
  basisOfLinearIndependentOfCardEqFinrank hli hcard

private theorem hyperbolicAxisBasis_apply {G : Type u} [AddCommGroup G] [Finite G]
    (p : CharacterModule G × CharacterModule G) :
    hyperbolicAxisBasis G p =
      vecH (hyperbolic G) ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G)))
        (axisElt p.1) (axisElt p.2) := by
  let _ : Fintype (CharacterModule G × CharacterModule G) := Fintype.ofFinite _
  dsimp only [hyperbolicAxisBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) p

private theorem hyperbolic_heven (G : Type u) [AddCommGroup G] [Finite G] :
    (4 : ℕ) • (hyperbolic G).gaussSign = 0 := by
  simp [gaussSign_hyperbolic]

private theorem hyperbolic_isSelfDual_top_prod_bot (G : Type u) [AddCommGroup G] [Finite G] :
    IsSelfDual (hyperbolic G) ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G))) :=
  ((hyperbolic G).toFiniteBilinearModule.isLagrangian_def _).mp
    ((isLagrangian_hyperbolic_top_prod_bot G).toFiniteBilinearModule (hyperbolic G)) |>.symm

private theorem weilRepSL2Z_hyperbolic_axisBasis {G : Type u} [AddCommGroup G] [Finite G]
    (M : SL(2, ℤ)) (p : CharacterModule G × CharacterModule G) :
    weilRepSL2Z (isNondegenerate_hyperbolic G) (hyperbolic_heven G) M (hyperbolicAxisBasis G p) =
      hyperbolicAxisBasis G (sl2zVecAct M p) := by
  let H : AddSubgroup (hyperbolic G) :=
    (⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G))
  have hIso : (hyperbolic G).IsIsotropic H := (isLagrangian_hyperbolic_top_prod_bot G).isIsotropic
  have hSelf := hyperbolic_isSelfDual_top_prod_bot G
  have hweq := weilRepSL2Z_selfDual_isIsotropic (isNondegenerate_hyperbolic G) hIso hSelf M
    (axisElt p.1, axisElt p.2)
  have hc0 : cocycleQ (hyperbolic G) M (axisElt p.1, axisElt p.2) = 0 := by
    rw [cocycleQ_def, hyperbolic_quadratic, hyperbolic_quadratic, hyperbolic_pairing]
    simp [axisElt]
  have hact : sl2zVecAct M (axisElt p.1, axisElt p.2) =
      (axisElt (sl2zVecAct M p).1, axisElt (sl2zVecAct M p).2) := by
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
    · change (M 0 0 : ℤ) • (0 : G) + (M 0 1 : ℤ) • (0 : G) = 0; simp
    · change (M 1 0 : ℤ) • (0 : G) + (M 1 1 : ℤ) • (0 : G) = 0; simp
  rw [hc0, AddChar.map_zero_eq_one, one_smul, hact] at hweq
  simpa only [hyperbolicAxisBasis_apply] using hweq

private lemma character_exponent_nsmul_eq_zero (G : Type u) [AddCommGroup G]
    (χ : CharacterModule G) : AddMonoid.exponent G • χ = 0 := by
  ext x
  change AddMonoid.exponent G • χ x = 0
  rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero x, map_zero]

private theorem gamma_exponent_le_ker_weilRepSL2Z_hyperbolic (G : Type u) [AddCommGroup G]
    [Finite G] {M : SL(2, ℤ)} (hM : M ∈ Gamma (AddMonoid.exponent G)) :
    weilRepSL2Z (isNondegenerate_hyperbolic G) (hyperbolic_heven G) M = LinearMap.id := by
  apply (hyperbolicAxisBasis G).ext
  intro p
  rw [weilRepSL2Z_hyperbolic_axisBasis, LinearMap.id_apply]
  congr 1
  rw [← slZModVecAct_map_intCast (character_exponent_nsmul_eq_zero G),
    Gamma_mem'.mp hM, slZModVecAct_one (character_exponent_nsmul_eq_zero G)]

private noncomputable def hyperbolicWeilRepZMod (G : Type u) [AddCommGroup G] [Finite G] :
    Representation ℂ (SL(2, ZMod (AddMonoid.exponent G))) (hyperbolic G → ℂ) :=
  (QuotientGroup.lift (Gamma (AddMonoid.exponent G))
    (weilRepSL2Z (isNondegenerate_hyperbolic G) (hyperbolic_heven G))
    fun _ hM ↦ gamma_exponent_le_ker_weilRepSL2Z_hyperbolic G hM).comp
      (quotientGammaMulEquiv (AddMonoid.exponent G)).symm.toMonoidHom

private theorem hyperbolicWeilRepZMod_map {G : Type u} [AddCommGroup G] [Finite G] (M : SL(2, ℤ)) :
    hyperbolicWeilRepZMod G (M.map (Int.castRingHom (ZMod (AddMonoid.exponent G)))) =
      weilRepSL2Z (isNondegenerate_hyperbolic G) (hyperbolic_heven G) M := by
  rw [hyperbolicWeilRepZMod, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← quotientGammaMulEquiv_mk, (quotientGammaMulEquiv (AddMonoid.exponent G)).symm_apply_apply]
  rfl

private theorem invariants_hyperbolicWeilRepZMod (G : Type u) [AddCommGroup G] [Finite G] :
    (hyperbolicWeilRepZMod G).invariants =
      weilInvariantSubspace (hyperbolic G) (isNondegenerate_hyperbolic G) := by
  rw [weilInvariantSubspace_eq_invariants_weilRepSL2Z (isNondegenerate_hyperbolic G)
    (hyperbolic_heven G)]
  ext f
  simp only [Representation.mem_invariants]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · rw [← hyperbolicWeilRepZMod_map]; exact h _
  · obtain ⟨M₀, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective M
    rw [hyperbolicWeilRepZMod_map]; exact h M₀

private theorem hyperbolicWeilRepZMod_axisBasis {G : Type u} [AddCommGroup G] [Finite G]
    (M : SL(2, ZMod (AddMonoid.exponent G))) (p : CharacterModule G × CharacterModule G) :
    hyperbolicWeilRepZMod G M (hyperbolicAxisBasis G p) =
      hyperbolicAxisBasis G (slZModVecAct (AddMonoid.exponent G) M p) := by
  obtain ⟨M₀, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective M
  rw [hyperbolicWeilRepZMod_map, weilRepSL2Z_hyperbolic_axisBasis,
    slZModVecAct_map_intCast (character_exponent_nsmul_eq_zero G)]

private theorem character_hyperbolicWeilRepZMod (G : Type u) [AddCommGroup G] [Finite G]
    (M : SL(2, ZMod (AddMonoid.exponent G))) :
    let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
    (hyperbolicWeilRepZMod G).character M =
      (Nat.card (MulAction.fixedBy (CharacterModule G × CharacterModule G) M) : ℂ) := by
  classical
  let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
  let _ : Fintype (CharacterModule G × CharacterModule G) := Fintype.ofFinite _
  let _ : Fintype (MulAction.fixedBy (CharacterModule G × CharacterModule G) M) :=
    Fintype.ofFinite _
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (hyperbolicAxisBasis G),
    Matrix.trace]
  change ∑ p, LinearMap.toMatrix (hyperbolicAxisBasis G) (hyperbolicAxisBasis G)
    (hyperbolicWeilRepZMod G M) p p = _
  simp_rw [LinearMap.toMatrix_apply, hyperbolicWeilRepZMod_axisBasis,
    show ∀ p : CharacterModule G × CharacterModule G,
      (hyperbolicAxisBasis G).repr
        (hyperbolicAxisBasis G (slZModVecAct (AddMonoid.exponent G) M p)) p =
        if slZModVecAct (AddMonoid.exponent G) M p = p then (1 : ℂ) else 0 from fun p ↦ by
      rw [(hyperbolicAxisBasis G).repr_self, Finsupp.single_apply]]
  rw [Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      invFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private theorem finrank_weilInvariantSubspace_hyperbolic_eq_card_orbits_char (G : Type u)
    [AddCommGroup G] [Finite G] :
    let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
    Module.finrank ℂ (weilInvariantSubspace (hyperbolic G) (isNondegenerate_hyperbolic G)) =
      Nat.card (MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G)))
        (CharacterModule G × CharacterModule G)) := by
  classical
  let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
  let N := AddMonoid.exponent G
  let _ : Fintype SL(2, ZMod N) := Fintype.ofFinite _
  let _ : Fintype (CharacterModule G × CharacterModule G) := Fintype.ofFinite _
  let _ : ∀ g : SL(2, ZMod N),
      Fintype (MulAction.fixedBy (CharacterModule G × CharacterModule G) g) :=
    fun _ ↦ Fintype.ofFinite _
  let _ : Invertible (Nat.card SL(2, ZMod N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let Ω := MulAction.orbitRel.Quotient SL(2, ZMod N) (CharacterModule G × CharacterModule G)
  let _ : Fintype Ω := Fintype.ofFinite _
  have hchar := (hyperbolicWeilRepZMod G).card_inv_mul_sum_char_eq_finrank
  rw [invariants_hyperbolicWeilRepZMod] at hchar
  have hsum : ∑ M : SL(2, ZMod N), (hyperbolicWeilRepZMod G).character M =
      (Nat.card Ω : ℂ) * (Nat.card SL(2, ZMod N) : ℂ) := by
    simp_rw [character_hyperbolicWeilRepZMod G]
    have hfix : ∀ M : SL(2, ZMod N),
        Nat.card (MulAction.fixedBy (CharacterModule G × CharacterModule G) M) =
          Fintype.card (MulAction.fixedBy (CharacterModule G × CharacterModule G) M) :=
      fun _ ↦ Nat.card_eq_fintype_card
    simp_rw [hfix, ← Nat.cast_sum, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
      Nat.cast_mul, ← Nat.card_eq_fintype_card]
    rfl
  rw [hsum, mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_one]
    at hchar
  exact Nat.cast_injective hchar.symm

private noncomputable def piCharacterModuleEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] :
    (∀ i, CharacterModule (F i)) ≃+ CharacterModule (∀ i, F i) where
  toFun ψ :=
    { toFun := fun x ↦ ∑ i, ψ i (x i)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add, Finset.sum_add_distrib] }
  invFun χ i :=
    { toFun := fun y ↦ χ (Pi.single i y)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [Pi.single_add, map_add] }
  left_inv ψ := funext fun i ↦ CharacterModule.ext (F i) fun y ↦ by
    change ∑ j, ψ j (Pi.single i y j) = ψ i y
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  right_inv χ := CharacterModule.ext (∀ i, F i) fun x ↦ by
    change ∑ i, χ (Pi.single i (x i)) = χ x
    rw [← map_sum, Finset.univ_sum_single]
  map_add' ψ₁ ψ₂ := CharacterModule.ext (∀ i, F i) fun x ↦ by
    change ∑ i, (ψ₁ i (x i) + ψ₂ i (x i)) = (∑ i, ψ₁ i (x i)) + ∑ i, ψ₂ i (x i)
    rw [Finset.sum_add_distrib]

private theorem nonempty_addEquiv_characterModule (G : Type u) [AddCommGroup G] [Finite G] :
    Nonempty (CharacterModule G ≃+ G) := by
  classical
  obtain ⟨e₁⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  let d := AddCommGroup.invariantFactors G
  have hd := AddCommGroup.isInvariantFactorChain_invariantFactors G
  have hnz : ∀ i : Fin d.length, NeZero d[i] := fun i ↦ ⟨(hd.pos (List.getElem_mem i.2)).ne'⟩
  have e₂ : (∀ i : Fin d.length, ZMod d[i]) ≃+ (∀ i : Fin d.length, CharacterModule (ZMod d[i])) :=
    AddEquiv.piCongrRight fun i ↦
      (FiniteBilinearModule.zmodStandard d[i]).adjointEquiv
        (FiniteBilinearModule.isNondegenerate_zmodStandard d[i])
  let e₃ := e₂.trans (piCharacterModuleEquiv fun i : Fin d.length ↦ ZMod d[i])
  let e₄ : CharacterModule (∀ i : Fin d.length, ZMod d[i]) ≃+ CharacterModule G :=
    { toFun := fun χ ↦ χ.comp e₁.toAddMonoidHom
      invFun := fun ψ ↦ ψ.comp e₁.symm.toAddMonoidHom
      left_inv := fun χ ↦ CharacterModule.ext _ fun v ↦ by
        change χ (e₁ (e₁.symm v)) = χ v; rw [e₁.apply_symm_apply]
      right_inv := fun ψ ↦ CharacterModule.ext _ fun g ↦ by
        change ψ (e₁.symm (e₁ g)) = ψ g; rw [e₁.symm_apply_apply]
      map_add' := fun _ _ ↦ CharacterModule.ext _ fun _ ↦ rfl }
  exact ⟨(e₁.trans (e₃.trans e₄)).symm⟩

private theorem card_orbits_char_eq_card_orbits_group (G : Type u) [AddCommGroup G] [Finite G] :
    let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
    let _ := slZModVecMulAction (AddMonoid.exponent_nsmul_eq_zero (G := G))
    Nat.card (MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G)))
        (CharacterModule G × CharacterModule G)) =
      Nat.card (MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G))) (G × G)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_characterModule G
  let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
  let _ := slZModVecMulAction (AddMonoid.exponent_nsmul_eq_zero (G := G))
  let N := AddMonoid.exponent G
  let eqv : (CharacterModule G × CharacterModule G) ≃ (G × G) :=
    (e.prodCongr e).toEquiv
  have heq : ∀ M (v : CharacterModule G × CharacterModule G),
      eqv (slZModVecAct N M v) = slZModVecAct N M (eqv v) := fun M v ↦
    map_slZModVecAct N (e : CharacterModule G →+ G) M v
  exact @Nat.card_congr _ _ (@Quotient.congr _ _ (@MulAction.orbitRel _ _ _ _)
    (@MulAction.orbitRel _ _ _ _) eqv fun a b ↦
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, by
      change slZModVecAct N M (eqv b) = eqv a; rw [← heq]; exact congrArg eqv hM⟩,
     fun ⟨M, hM⟩ ↦ ⟨M, eqv.injective <| by
       change eqv (slZModVecAct N M b) = eqv a; rw [heq]; exact hM⟩⟩)

private def genSubgroup {G : Type u} [AddCommGroup G] (v : G × G) : AddSubgroup G :=
  AddSubgroup.closure ({v.1, v.2} : Set G)

private lemma genSubgroup_slZModVecAct {G : Type u} [AddCommGroup G]
    (M : SL(2, ZMod (AddMonoid.exponent G))) (v : G × G) :
    genSubgroup (slZModVecAct (AddMonoid.exponent G) M v) = genSubgroup v :=
  closure_slZModVecAct (AddMonoid.exponent_nsmul_eq_zero (G := G)) M v

private abbrev genPairIn {G : Type u} [AddCommGroup G] (K : AddSubgroup G) : Type u :=
  {v : K × K // AddSubgroup.closure ({v.1, v.2} : Set K) = ⊤}

@[instance_reducible]
private noncomputable def genPairInMulAction {G : Type u} [AddCommGroup G]
    (K : AddSubgroup G) :
    MulAction (SL(2, ZMod (AddMonoid.exponent G))) (genPairIn K) where
  smul M v := ⟨slZModVecAct (AddMonoid.exponent G) M v.1, by
    have hexpK : ∀ x : K, AddMonoid.exponent G • x = 0 := fun x ↦
      Subtype.ext (AddMonoid.exponent_nsmul_eq_zero x.1)
    rw [closure_slZModVecAct hexpK, v.2]⟩
  one_smul v := Subtype.ext (slZModVecAct_one (fun x ↦ Subtype.ext
    (AddMonoid.exponent_nsmul_eq_zero x.1)) v.1)
  mul_smul M₁ M₂ v := Subtype.ext (slZModVecAct_mul (fun x ↦ Subtype.ext
    (AddMonoid.exponent_nsmul_eq_zero x.1)) M₁ M₂ v.1)

private lemma addSubgroup_map_subtype_top {G : Type u} [AddCommGroup G] (K : AddSubgroup G) :
    (⊤ : AddSubgroup K).map K.subtype = K := by
  ext x; simp

private noncomputable def orbitQuotientGroupSigmaEquiv (G : Type u) [AddCommGroup G] :
    let _ := slZModVecMulAction (AddMonoid.exponent_nsmul_eq_zero (G := G))
    MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G))) (G × G) ≃
      Σ K : AddSubgroup G,
        let _ := genPairInMulAction K
        MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G))) (genPairIn K) := by
  let _ := slZModVecMulAction (AddMonoid.exponent_nsmul_eq_zero (G := G))
  let N := AddMonoid.exponent G
  have hmem : ∀ v : G × G, v.1 ∈ genSubgroup v ∧ v.2 ∈ genSubgroup v := fun v ↦
    ⟨AddSubgroup.subset_closure (Or.inl rfl), AddSubgroup.subset_closure (Or.inr rfl)⟩
  have htop : ∀ v : G × G, AddSubgroup.closure
      ({⟨v.1, (hmem v).1⟩, ⟨v.2, (hmem v).2⟩} : Set (genSubgroup v)) = ⊤ := fun v ↦ by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ hx_top
    clear hx_top
    change x ∈ AddSubgroup.closure ({v.1, v.2} : Set G) at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact AddSubgroup.subset_closure (Or.inl rfl)
      · exact AddSubgroup.subset_closure (Or.inr rfl)
    | zero => exact AddSubgroup.zero_mem _
    | add a b ha hb iha ihb => exact AddSubgroup.add_mem _ iha ihb
    | neg a ha ih => exact AddSubgroup.neg_mem _ ih
  let ePair : (G × G) ≃ Σ K : AddSubgroup G, genPairIn K :=
    { toFun := fun v ↦ ⟨genSubgroup v, ⟨(⟨v.1, (hmem v).1⟩, ⟨v.2, (hmem v).2⟩), htop v⟩⟩
      invFun := fun ⟨_, v⟩ ↦ (v.1.1.1, v.1.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨K, ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩⟩ ↦ by
        have hK : genSubgroup (a, b) = K := by
          have hmap := congrArg (AddSubgroup.map K.subtype) hab
          rw [AddMonoidHom.map_closure, Set.image_pair, addSubgroup_map_subtype_top K] at hmap
          exact hmap
        cases hK
        rfl }
  have hsigma_orbit : ∀ {K₁ K₂ : AddSubgroup G} (hK : K₁ = K₂)
      (a₁ : genPairIn K₁) (a₂ : genPairIn K₂) (M : SL(2, ZMod N)),
      slZModVecAct N M (a₂.1.1.1, a₂.1.2.1) = (a₁.1.1.1, a₁.1.2.1) →
      (⟨K₁, @Quotient.mk _ (@MulAction.orbitRel _ _ _ (genPairInMulAction K₁)) a₁⟩ :
        Σ K : AddSubgroup G, let _ := genPairInMulAction K
          MulAction.orbitRel.Quotient SL(2, ZMod N) (genPairIn K)) =
      ⟨K₂, @Quotient.mk _ (@MulAction.orbitRel _ _ _ (genPairInMulAction K₂)) a₂⟩ := by
    rintro K₁ _ rfl a₁ a₂ M hM
    congr 1
    apply Quotient.sound
    refine ⟨M, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · exact congrArg Prod.fst hM
    · exact congrArg Prod.snd hM
  refine
    { toFun := Quotient.lift (fun v ↦ ⟨genSubgroup v,
        @Quotient.mk _ (@MulAction.orbitRel _ _ _ (genPairInMulAction (genSubgroup v)))
          (ePair v).2⟩) fun a b ⟨M, hM⟩ ↦ ?_
      invFun := fun ⟨K, q⟩ ↦ @Quotient.liftOn _ _ (@MulAction.orbitRel _ _ _ (genPairInMulAction K))
        q (fun v ↦ Quotient.mk _ (v.1.1.1, v.1.2.1)) fun v w ⟨M, hM⟩ ↦ Quotient.sound ⟨M, by
          change slZModVecAct N M (w.1.1.1, w.1.2.1) = (v.1.1.1, v.1.2.1)
          have hw := congrArg Subtype.val hM
          exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hw))
            (congrArg Subtype.val (congrArg Prod.snd hw))⟩
      left_inv := Quotient.ind fun v ↦ rfl
      right_inv := fun ⟨K, q⟩ ↦ by
        rcases Quotient.exists_rep q with ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hv⟩, rfl⟩
        have hK : genSubgroup (a, b) = K := by
          have hmap := congrArg (AddSubgroup.map K.subtype) hv
          rw [AddMonoidHom.map_closure, Set.image_pair, addSubgroup_map_subtype_top K] at hmap
          exact hmap
        exact hsigma_orbit hK (ePair (a, b)).2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), hv⟩ 1
          (slZModVecAct_one (AddMonoid.exponent_nsmul_eq_zero (G := G)) (a, b)) }
  have hgen : genSubgroup b = genSubgroup a := by
    rw [← hM]; exact (genSubgroup_slZModVecAct M b).symm
  exact hsigma_orbit hgen.symm (ePair a).2 (ePair b).2 M hM

private lemma exponent_zmod_prod_eq {n m : ℕ} (hn : 0 < n) (hmn : m ∣ n) :
    AddMonoid.exponent (ZMod n × ZMod m) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  apply Nat.dvd_antisymm
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    exact zmod_prod_nsmul_eq_zero hmn
  · have hd : addOrderOf ((1 : ZMod n), (0 : ZMod m)) ∣
        AddMonoid.exponent (ZMod n × ZMod m) :=
      AddMonoid.addOrder_dvd_exponent _
    have hord : addOrderOf ((1 : ZMod n), (0 : ZMod m)) = n := by
      apply Nat.dvd_antisymm
      · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by ext <;> simp [nsmul_eq_mul])
      · have hzero := addOrderOf_nsmul_eq_zero (x := ((1 : ZMod n), (0 : ZMod m)))
        have hfst := congrArg Prod.fst hzero
        change addOrderOf ((1 : ZMod n), (0 : ZMod m)) • (1 : ZMod n) = 0 at hfst
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hfst
        exact hfst
    rwa [hord] at hd

private lemma exists_zmod_pair_of_list {K : Type*} [AddCommGroup K] (d : List ℕ)
    (hlen : d.length ≤ 2) (hchain : AddCommGroup.IsInvariantFactorChain d)
    (e : K ≃+ (∀ i : Fin d.length, ZMod d[i])) :
    ∃ p : ℕ × ℕ, (0 < p.1 ∧ 0 < p.2 ∧ p.2 ∣ p.1) ∧ Nonempty (K ≃+ ZMod p.1 × ZMod p.2) := by
  rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · refine ⟨(1, 1), ⟨zero_lt_one, zero_lt_one, dvd_rfl⟩, ⟨e.trans ?_⟩⟩
    have : Subsingleton (∀ i : Fin ([] : List ℕ).length, ZMod [][i]) :=
      ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    let e0 : (∀ i : Fin ([] : List ℕ).length, ZMod [][i]) ≃+ ZMod 1 × ZMod 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ rfl }
    exact e0
  · have ha : 1 < a := hchain.one_lt List.mem_cons_self
    refine ⟨(a, 1), ⟨Nat.zero_lt_of_lt ha, zero_lt_one, one_dvd a⟩, ⟨e.trans ?_⟩⟩
    let e1 : (∀ i : Fin [a].length, ZMod [a][i]) ≃+ ZMod a × ZMod 1 :=
      { toFun := fun f ↦ (f 0, 0)
        invFun := fun p ⟨k, hk⟩ ↦ match k, hk with
          | 0, _ => p.1
          | k + 1, hk => False.elim (by simp only [List.length_singleton] at hk; omega)
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
        map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm }
    exact e1
  · have ha : 1 < a := hchain.one_lt List.mem_cons_self
    have hb : 1 < b := hchain.one_lt (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : a ∣ b := (AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp hchain).2.1
    refine ⟨(b, a), ⟨Nat.zero_lt_of_lt hb, Nat.zero_lt_of_lt ha, hab⟩, ⟨e.trans ?_⟩⟩
    let e2 : (∀ i : Fin [a, b].length, ZMod [a, b][i]) ≃+ ZMod b × ZMod a :=
      { toFun := fun f ↦ (f 1, f 0)
        invFun := fun p ⟨k, hk⟩ ↦ match k, hk with
          | 0, _ => p.2
          | 1, _ => p.1
          | k + 2, hk => False.elim (by simp only [List.length_cons, List.length_nil] at hk; omega)
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact e2
  · simp at hlen

private lemma exists_unique_zmod_pair_of_rank_le_two (K : Type*) [AddCommGroup K] [Finite K]
    (hrank : AddGroup.rank K ≤ 2) :
    ∃! p : ℕ × ℕ, (0 < p.1 ∧ 0 < p.2 ∧ p.2 ∣ p.1) ∧ Nonempty (K ≃+ ZMod p.1 × ZMod p.2) := by
  have hlen : (AddCommGroup.invariantFactors K).length ≤ 2 := by
    rwa [← AddCommGroup.rank_eq_length_invariantFactors K]
  have hchain := AddCommGroup.isInvariantFactorChain_invariantFactors K
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors K
  have hex := exists_zmod_pair_of_list (AddCommGroup.invariantFactors K) hlen hchain e
  obtain ⟨⟨n₀, m₀⟩, ⟨⟨hn₀, hm₀, hmn₀⟩, ⟨e₀⟩⟩⟩ := hex
  dsimp only at hn₀ hm₀ hmn₀ e₀
  refine ⟨(n₀, m₀), ⟨⟨hn₀, hm₀, hmn₀⟩, ⟨e₀⟩⟩, ?_⟩
  rintro ⟨n₁, m₁⟩ ⟨⟨hn₁, hm₁, hmn₁⟩, ⟨e₁⟩⟩
  dsimp only at hn₁ hm₁ hmn₁ e₁
  have : NeZero n₀ := ⟨hn₀.ne'⟩
  have : NeZero m₀ := ⟨hm₀.ne'⟩
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have : NeZero m₁ := ⟨hm₁.ne'⟩
  have heq : (ZMod n₀ × ZMod m₀) ≃+ (ZMod n₁ × ZMod m₁) := e₀.symm.trans e₁
  have hn_eq : n₀ = n₁ := by
    rw [← exponent_zmod_prod_eq hn₀ hmn₀, ← exponent_zmod_prod_eq hn₁ hmn₁]
    exact AddMonoid.exponent_eq_of_addEquiv heq
  have hcard_eq : n₀ * m₀ = n₁ * m₁ := by
    have hc := Nat.card_congr heq.toEquiv
    rwa [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
      at hc
  have hm_eq : m₀ = m₁ := Nat.mul_left_cancel hn₀ (hcard_eq.trans (by rw [hn_eq]))
  exact Prod.ext hn_eq.symm hm_eq.symm

private lemma sl2_zmod_map_castHom_surjective {n N : ℕ} (hdvd : n ∣ N) :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (n := Fin 2) (ZMod.castHom hdvd (ZMod n)) :
        SL(2, ZMod N) →* SL(2, ZMod n)) := by
  intro A
  obtain ⟨A₀, hA₀⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective A
  refine ⟨A₀.map (Int.castRingHom (ZMod N)), ?_⟩
  ext i j
  have hA₀' := congrArg (fun X : SL(2, ZMod n) ↦ X i j) hA₀
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    RingHom.coe_coe, Int.coe_castRingHom, map_intCast] using hA₀'

private lemma nonempty_genPairIn_of_addEquiv_zmod_prod {G : Type u} [AddCommGroup G]
    (K : AddSubgroup G) {n m : ℕ} (e : K ≃+ ZMod n × ZMod m) : Nonempty (genPairIn K) := by
  refine ⟨⟨(e.symm (1, 0), e.symm (0, 1)), ?_⟩⟩
  rw [eq_top_iff]
  rintro x _
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e x).1
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (e x).2
  have hex : e x = a • ((1 : ZMod n), (0 : ZMod m)) + b • ((0 : ZMod n), (1 : ZMod m)) := by
    ext <;> simp [ha, hb, zsmul_eq_mul]
  have hx : x = a • e.symm (1, 0) + b • e.symm (0, 1) :=
    e.injective (by rw [map_add, map_zsmul, map_zsmul, e.apply_symm_apply, e.apply_symm_apply, hex])
  rw [hx]
  exact AddSubgroup.add_mem _
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl rfl)) a)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) b)

private theorem card_orbits_genPairIn_eq_totient {G : Type u} [AddCommGroup G]
    (K : AddSubgroup G) {n m : ℕ} (hm : 0 < m) (hmn : m ∣ n) (e : K ≃+ ZMod n × ZMod m) :
    let _ := genPairInMulAction K
    Nat.card (MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G))) (genPairIn K)) =
      m.totient := by
  dsimp only
  let _ := genPairInMulAction K
  let _ := generatingPairMulAction hmn
  let N := AddMonoid.exponent G
  have hdn : n ∣ N := by
    have hN : N • e.symm ((1 : ZMod n), (0 : ZMod m)) = 0 := by
      apply Subtype.ext
      exact AddMonoid.exponent_nsmul_eq_zero (e.symm (1, 0)).1
    have heN := congrArg (fun p : ZMod n × ZMod m ↦ p.1) (map_nsmul e N (e.symm (1, 0)))
    rw [e.apply_symm_apply, hN, map_zero] at heN
    symm at heN
    change N • (1 : ZMod n) = 0 at heN
    rw [nsmul_eq_mul, mul_one] at heN
    exact (ZMod.natCast_eq_zero_iff N n).mp heN
  let ePair : genPairIn K ≃ generatingPairSet n m :=
    { toFun := fun v ↦
        have hv : AddSubgroup.closure ({e v.1.1, e v.1.2} : Set (ZMod n × ZMod m)) = ⊤ := by
          rw [show ({e v.1.1, e v.1.2} : Set (ZMod n × ZMod m)) = (e : K →+ ZMod n × ZMod m) ''
              {v.1.1, v.1.2} from (Set.image_pair _ _ _).symm,
            ← AddMonoidHom.map_closure, v.2, AddSubgroup.map_top_of_surjective _ e.surjective]
        ⟨(e v.1.1, e v.1.2), hv⟩
      invFun := fun w ↦ ⟨(e.symm w.1.1, e.symm w.1.2), by
        rw [show ({e.symm w.1.1, e.symm w.1.2} : Set K) = (e.symm : ZMod n × ZMod m →+ K) ''
            {w.1.1, w.1.2} from (Set.image_pair _ _ _).symm,
          ← AddMonoidHom.map_closure, w.2,
          AddSubgroup.map_top_of_surjective _ e.symm.surjective]⟩
      left_inv := fun v ↦ Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
      right_inv := fun w ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)) }
  have hact : ∀ (M : SL(2, ZMod N)) (v : genPairIn K),
      ePair (M • v) = (M.map (ZMod.castHom hdn (ZMod n))) • (ePair v) := fun M v ↦ by
    apply Subtype.ext
    change ((e : K →+ ZMod n × ZMod m) (slZModVecAct N M v.1).1,
        (e : K →+ ZMod n × ZMod m) (slZModVecAct N M v.1).2) =
      slZModVecAct n (M.map (ZMod.castHom hdn (ZMod n))) (e v.1.1, e v.1.2)
    rw [map_slZModVecAct N (e : K →+ ZMod n × ZMod m) M v.1,
      slZModVecAct_map_castHom hdn (zmod_prod_nsmul_eq_zero hmn)]
    rfl
  have hq : MulAction.orbitRel.Quotient SL(2, ZMod N) (genPairIn K) ≃
      MulAction.orbitRel.Quotient SL(2, ZMod n) (generatingPairSet n m) :=
    @Quotient.congr _ _ (@MulAction.orbitRel _ _ _ (genPairInMulAction K))
      (@MulAction.orbitRel _ _ _ (generatingPairMulAction hmn)) ePair fun a b ↦ by
    refine ⟨fun ⟨M, hM⟩ ↦ ⟨M.map (ZMod.castHom hdn (ZMod n)), ?_⟩, fun ⟨A, hA⟩ ↦ ?_⟩
    · exact (hact M b).symm.trans (congrArg ePair hM)
    · obtain ⟨M, rfl⟩ := sl2_zmod_map_castHom_surjective hdn A
      exact ⟨M, ePair.injective ((hact M b).trans hA)⟩
  rw [@Nat.card_congr _ _ hq]
  have hres := sl2_zmod_generatingPair_card_orbits hm hmn
  dsimp only at hres
  exact hres

/-- **Theorem 5.4 (`\label{hypplane}`)**: for every finite abelian group `G`, the invariant subspace
`ℂ[H(G)]^{inv}` of the Weil representation on the generalized hyperbolic plane `H(G)` has dimension
`∑_{0 < m ∣ n} S_{n,m}(G) φ(m)`, where `S_{n,m}(G)` counts subgroups of `G` isomorphic to
`ℤ/nℤ × ℤ/mℤ`. -/
theorem finrank_weilInvariantSubspace_hyperbolic (G : Type u) [AddCommGroup G] [Finite G] :
    Module.finrank ℂ (weilInvariantSubspace (hyperbolic G) (isNondegenerate_hyperbolic G)) =
      ∑ n ∈ (Nat.card G).divisors, ∑ m ∈ n.divisors,
        AddCommGroup.isoSubgroupCount G (ZMod n × ZMod m) * m.totient := by
  classical
  let _ := slZModVecMulAction (character_exponent_nsmul_eq_zero G)
  let _ := slZModVecMulAction (AddMonoid.exponent_nsmul_eq_zero (G := G))
  let _ : Fintype (AddSubgroup G) := Fintype.ofFinite _
  let _ : ∀ K : AddSubgroup G, Fintype (let _ := genPairInMulAction K
      MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G))) (genPairIn K)) :=
    fun _ ↦ Fintype.ofFinite _
  have h1 := finrank_weilInvariantSubspace_hyperbolic_eq_card_orbits_char G
  dsimp only at h1
  have h2 := card_orbits_char_eq_card_orbits_group G
  dsimp only at h2
  rw [h2, @Nat.card_congr _ _ (orbitQuotientGroupSigmaEquiv G)] at h1
  have hsigma : Nat.card (Σ K : AddSubgroup G,
        let _ := genPairInMulAction K
        MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G))) (genPairIn K)) =
      ∑ K : AddSubgroup G,
        let _ := genPairInMulAction K
        Nat.card (MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G)))
          (genPairIn K)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun K _ ↦ (Nat.card_eq_fintype_card).symm
  rw [hsigma] at h1
  rw [h1]
  have hiso : ∀ n m : ℕ, AddCommGroup.isoSubgroupCount G (ZMod n × ZMod m) =
      ∑ K : AddSubgroup G, if Nonempty (K ≃+ ZMod n × ZMod m) then 1 else 0 := fun n m ↦ by
    rw [AddCommGroup.isoSubgroupCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
  simp_rw [hiso, Finset.sum_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_comm (t := (Finset.univ : Finset (AddSubgroup G)))]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hne : Nonempty (genPairIn K)
  · obtain ⟨v⟩ := hne
    have hrank : AddGroup.rank K ≤ 2 := by
      let S : Finset K := {v.1.1, v.1.2}
      have hcl : AddSubgroup.closure (S : Set K) = ⊤ := by simpa [S] using v.2
      exact (AddGroup.rank_le hcl).trans Finset.card_le_two
    obtain ⟨⟨n₀, m₀⟩, ⟨⟨hn₀_pos, hm₀, hmn₀⟩, ⟨e₀⟩⟩, huniq⟩ :=
      exists_unique_zmod_pair_of_rank_le_two K hrank
    dsimp only at hn₀_pos hm₀ hmn₀ e₀
    have : NeZero n₀ := ⟨hn₀_pos.ne'⟩
    have : NeZero m₀ := ⟨hm₀.ne'⟩
    have hn₀_mem : n₀ ∈ (Nat.card G).divisors := by
      refine Nat.mem_divisors.mpr ⟨?_, Nat.card_pos.ne'⟩
      have hcardK : n₀ * m₀ = Nat.card K := by
        rw [Nat.card_congr e₀.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
      exact dvd_trans (dvd_mul_right n₀ m₀) (hcardK ▸ AddSubgroup.card_addSubgroup_dvd_card K)
    have hm₀_mem : m₀ ∈ n₀.divisors := Nat.mem_divisors.mpr ⟨hmn₀, hn₀_pos.ne'⟩
    rw [card_orbits_genPairIn_eq_totient K hm₀ hmn₀ e₀]
    symm
    rw [Finset.sum_eq_single n₀]
    · rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left]
        exact ⟨e₀⟩
      · intro m hm_mem hm_ne
        rw [ite_eq_right]
        rintro ⟨em⟩
        have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm_mem
        have hmn : m ∣ n₀ := Nat.dvd_of_mem_divisors hm_mem
        have hpeq := huniq (n₀, m) ⟨⟨hn₀_pos, hm_pos, hmn⟩, ⟨em⟩⟩
        exact hm_ne (congrArg Prod.snd hpeq)
      · intro h; exact absurd hm₀_mem h
    · intro n hn_mem hn_ne
      refine Finset.sum_eq_zero fun m hm_mem ↦ ?_
      rw [ite_eq_right]
      rintro ⟨em⟩
      have hn_pos : 0 < n := Nat.pos_of_mem_divisors hn_mem
      have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm_mem
      have hmn : m ∣ n := Nat.dvd_of_mem_divisors hm_mem
      have hpeq := huniq (n, m) ⟨⟨hn_pos, hm_pos, hmn⟩, ⟨em⟩⟩
      exact hn_ne (congrArg Prod.fst hpeq)
    · intro h; exact absurd hn₀_mem h
  · have his : IsEmpty (genPairIn K) := not_nonempty_iff.mp hne
    let _ := genPairInMulAction K
    have hisq : IsEmpty (MulAction.orbitRel.Quotient (SL(2, ZMod (AddMonoid.exponent G)))
        (genPairIn K)) := ⟨Quotient.ind fun v ↦ isEmptyElim v⟩
    rw [Nat.card_of_isEmpty]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨e⟩
    exact hne (nonempty_genPairIn_of_addEquiv_zmod_prod K e)

end HyperbolicPlaneInvariants

end Papers.arxiv_2106_03247
