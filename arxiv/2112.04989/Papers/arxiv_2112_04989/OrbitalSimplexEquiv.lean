module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04989.OrbitalSimplexSystem

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sum-Rank Simplex Codes: Universal Weight Formula, Conjugacy Equivalence, and Orbit Bound

Formalization of Theorem 6.8(3), Proposition 6.9, and Corollary `cor:number_inequivalent_simplex`
(Section 6.2) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of
one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean
axioms. Continued in `OrbitalSimplex.lean` with Example 6.7 (`ex:simplex`).

## Main declarations

* `embeddedRankSystem`, `IsSimplexSumRankCode.isOneWeight_associatedRankCode` (Theorem 6.8(3))
* `areEquivalentSystems_simplexSystem_conj`, `areSumRankEquivalent_simplex_conj`,
  `exists_standard_simplex_equivalent` (Proposition 6.9)
* `SimplexCodeEntry`, `simplexCodeSetoid`, `SimplexCodeClass`, `GrassmannScaledSubspace`,
  `GrassmannSingerOrbit`, `natCard_simplexCodeClass_le_orbits`
  (Corollary 6.10 / `cor:number_inequivalent_simplex`)

## Source correspondence

* `main.tex` (Section 6.2, Theorem 6.8(3), Proposition 6.9,
  and Corollary `cor:number_inequivalent_simplex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix Polynomial
open scoped LinearAlgebra.Projectivization

/-! ### 1. Universal associated rank-code weight formula (Theorem 6.8(3)) -/

section Theorem68Weight

/-- The $[n, s]_{E/F}$ rank-metric system $\widetilde{\mathcal{U}} \le E^s$ derived from an
$F$-subspace $\mathcal{U} \le E^k$ via an $E$-linear isomorphism
$\mathrm{emb} : \langle \mathcal{U} \rangle_E \simeq_E E^s$ (Section 6.2). -/
def embeddedRankSystem {F E : Type*} [Field F] [Field E] [Algebra F E] {k s : ℕ}
    (U : Submodule F (Fin k → E))
    (emb : ↥(Submodule.span E (U : Set (Fin k → E))) ≃ₗ[E] (Fin s → E)) :
    Fin 1 → Submodule F (Fin s → E) :=
  fun _ ↦ (U.comap ((Submodule.span E (U : Set (Fin k → E))).restrictScalars F).subtype).map
    (emb.restrictScalars F).toLinearMap

private def dotProductForm {E : Type*} [CommSemiring E] {m : ℕ} (w : Fin m → E) :
    (Fin m → E) →ₗ[E] E where
  toFun z := w ⬝ᵥ z
  map_add' := dotProduct_add w
  map_smul' c z := by simp [dotProduct_smul]

private lemma sum_vecRank_eq_of_areSumRankEquivalent_singleBlock
    {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} (hn : 1 ≤ n)
    {C₁ C₂ : Submodule E (VecSumRank E (fun _ : Fin 1 ↦ n))}
    (heq : AreSumRankEquivalent F C₁ C₂) [Fintype C₁] [Fintype C₂] :
    ∑ x : C₁, vecRank F (x.1 0) = ∑ y : C₂, vecRank F (y.1 0) := by
  obtain ⟨a, A, π, hmap⟩ := (areSumRankEquivalent_iff_exists_isoEquiv (fun _ ↦ hn) C₁ C₂).mp heq
  let T := sumRankIsoEquiv a A π
  let eC : C₁ ≃ C₂ :=
    { toFun := fun x ↦ ⟨T x.1, hmap ▸ Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨T.symm y.1, by
        have hy : y.1 ∈ C₁.map T.toLinearMap := hmap ▸ y.2
        rwa [Submodule.mem_map_equiv] at hy⟩
      left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (T.apply_symm_apply y.1) }
  refine Fintype.sum_equiv eC _ _ fun x ↦ ?_
  simpa [vecSumRankWeight_def, eC, T] using
    (vecSumRankWeight_sumRankIsoEquiv (F := F) a A π x.1).symm

/-- **Theorem 6.8(3) (universal constant weight formula)**: let $\mathcal{U} \le E^k$ be an
$n$-dimensional $F$-subspace ($1 \le n$) with $s = \dim_E \langle \mathcal{U} \rangle_E$, let
$\mathrm{emb} : \langle \mathcal{U} \rangle_E \simeq_E E^s$ be any $E$-linear embedding giving
`embeddedRankSystem U emb`, and let $\widetilde{\mathcal{C}}$ be **any** associated $[n, s]_{E/F}$
rank-metric code (`C̃ ∈ Φ([Ũ])`). Then **every** sum-rank $n$-simplex code $C$ associated with
$(\mathcal{G}, \mathcal{U})$ has constant nonzero sum-rank weight
$w = (|E|^{k - s} \sum_{x \in \widetilde{\mathcal{C}}} \mathrm{rk}_F(x_0)) / (|E| - 1)$. -/
theorem IsSimplexSumRankCode.isOneWeight_associatedRankCode
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k n s : ℕ}
    {G : Subgroup (GL (Fin k) E)} {hG : SingerCycle.IsSingerSubgroup G}
    {U : Submodule F (Fin k → E)}
    {C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n))}
    (hC : IsSimplexSumRankCode F hG U C)
    (hs : Module.finrank E (Submodule.span E (U : Set (Fin k → E))) = s)
    (emb : ↥(Submodule.span E (U : Set (Fin k → E))) ≃ₗ[E] (Fin s → E))
    {C_tilde : Submodule E (VecSumRank E (fun _ : Fin 1 ↦ n))}
    (hnd_tilde : IsVecSumRankNondegenerate F C_tilde)
    (hs_tilde : Module.finrank E C_tilde = s)
    (hsys_tilde : AreEquivalentSystems F E
      (systemOfGeneratorMatrix F (chooseBlockGenMatrix hs_tilde))
      (embeddedRankSystem U emb))
    [Fintype C_tilde] :
    IsOneWeight F C
      ((Nat.card E ^ (k - s) * ∑ x : C_tilde, vecRank F (x.1 0)) / (Nat.card E - 1)) := by
  classical
  obtain ⟨hn, hdimU, hndC, hkC, hsysC⟩ := hC
  have _ : Module.Finite F (Fin k → E) :=
    Module.Finite.of_basis (Module.Basis.ofVectorSpace F (Fin k → E))
  let b : Module.Basis (Fin n) F U := Module.finBasisOfFinrankEq F U hdimU
  have hcan := isSimplexSumRankCode_canonicalSimplexCode hG b hn
  let C₀ := canonicalSimplexCode hG b
  have heq_C : AreSumRankEquivalent F C C₀ := by
    rw [areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ hn) hndC hcan.2.2.2.2.1
      hcan.2.2.2.2.2.choose (chooseBlockGenMatrix_spec hkC)
      (chooseBlockGenMatrix_spec hcan.2.2.2.2.2.choose)]
    exact hsysC.trans hcan.2.2.2.2.2.choose_spec.symm
  let D₀ := canonicalAssociatedRankCode b
  let _ : Fintype D₀ := Fintype.ofFinite D₀
  let _ : Fintype (ℙ E D₀) := Fintype.ofFinite _
  have hwt_C₀ : ∀ c₀ ∈ C₀, c₀ ≠ 0 →
      vecSumRankWeight F c₀ = Nat.card E ^ (k - s) * ∑ P : ℙ E D₀, vecRank F P.rep.1 := by
    intro c₀ hc₀ hc₀0
    obtain ⟨e, he_zero, he_supp⟩ := canonicalSimplex_vecSumRankSupport_rearrangement hG b hc₀ hc₀0
    have hs_eq : Module.finrank E (Submodule.span E (U : Set (Fin k → E))) = s := hs
    rw [vecSumRankWeight_def, ← Fintype.sum_equiv e (fun x ↦ vecRank F (c₀ (e x)))
      (fun i ↦ vecRank F (c₀ i)) (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hz0 : ∑ z, vecRank F (c₀ (e (Sum.inl z))) = 0 := Finset.sum_eq_zero fun z _ ↦ by
      rw [← finrank_vecBlockSupport]; change Module.finrank F (vecSumRankSupport F c₀ _) = 0
      rw [he_zero z, finrank_bot]
    rw [hz0, zero_add, Fintype.sum_prod_type]
    have hprod : ∀ m Q, vecRank F (c₀ (e (Sum.inr (m, Q)))) = vecRank F Q.rep.1 := fun m Q ↦ by
      rw [← finrank_vecBlockSupport, ← finrank_vecBlockSupport]
      change Module.finrank F ↥(vecSumRankSupport F c₀ (e (Sum.inr (m, Q)))) = _
      rw [he_supp m Q]
    simp_rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hs_eq]
    congr 1
  let S := Submodule.span E (U : Set (Fin k → E))
  have hbS (j : Fin n) : (b j).1 ∈ S := Submodule.subset_span (SetLike.mem_coe.mpr (b j).2)
  let G_tilde0 : (i : Fin 1) → Matrix (Fin s) (Fin n) E := fun _ ↦
    Matrix.of fun r j ↦ emb ⟨(b j).1, hbS j⟩ r
  let C_tilde0 : Submodule E (VecSumRank E (fun _ : Fin 1 ↦ n)) :=
    (blockMatrix G_tilde0).generatedBy.comap vecFlatEquiv.toLinearMap
  let _ : Fintype C_tilde0 := Fintype.ofFinite C_tilde0
  have hG_tilde0 : (flatCode C_tilde0).IsGeneratorMatrix (blockMatrix G_tilde0) := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]; ext y; simp [C_tilde0, mem_flatCode_iff]
  have hli_tilde0 (i : Fin 1) : LinearIndependent F (G_tilde0 i).col := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum_emb : emb ⟨∑ j : Fin n, g j • (b j).1, Submodule.sum_mem _ fun j _ ↦
        (S.restrictScalars F).smul_mem (g j) (hbS j)⟩ = 0 := by
      ext r
      have hr : ∑ j : Fin n, algebraMap F E (g j) * emb ⟨(b j).1, hbS j⟩ r = 0 := by
        simpa [G_tilde0, Matrix.col_apply, Algebra.smul_def] using congrFun hg r
      have hlin : emb ⟨∑ j : Fin n, g j • (b j).1, Submodule.sum_mem _ fun j _ ↦
          (S.restrictScalars F).smul_mem (g j) (hbS j)⟩ r =
          ∑ j : Fin n, algebraMap F E (g j) * emb ⟨(b j).1, hbS j⟩ r := by
        have hsub_sum : (⟨∑ j : Fin n, g j • (b j).1, Submodule.sum_mem _ fun j _ ↦
            (S.restrictScalars F).smul_mem (g j) (hbS j)⟩ : S) =
            ∑ j : Fin n, algebraMap F E (g j) • ⟨(b j).1, hbS j⟩ := by
          apply Subtype.ext; dsimp only; rw [Submodule.coe_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ext l; simp [Algebra.smul_def]
        rw [hsub_sum, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hlin, hr]; rfl
    have hzeroS := emb.injective (hsum_emb.trans emb.map_zero.symm)
    have hsum0 : ∑ j : Fin n, g j • b j = 0 := Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using
        congrArg Subtype.val hzeroS)
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) g hsum0
  have hnd_tilde0 : IsVecSumRankNondegenerate F C_tilde0 :=
    isVecSumRankNondegenerate_of_generatorMatrix_col_linearIndependent G_tilde0 hG_tilde0 hli_tilde0
  have hsys_tilde0 : systemOfGeneratorMatrix F G_tilde0 = embeddedRankSystem U emb := by
    ext i z; rw [systemOfGeneratorMatrix_apply, genBlockSubspace_def, embeddedRankSystem]
    have hcol : Set.range (G_tilde0 i).col =
        (emb.restrictScalars F).toLinearMap ''
          Set.range (fun j : Fin n ↦ (⟨(b j).1, hbS j⟩ : S)) := by
      ext w; simp only [Set.mem_image, Set.mem_range, G_tilde0]; constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    rw [hcol, ← Submodule.map_span]
    have hspan_S : Submodule.span F (Set.range fun j : Fin n ↦ (⟨(b j).1, hbS j⟩ : S)) =
        U.comap (S.restrictScalars F).subtype := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨j, rfl⟩; exact (b j).2
      · intro ⟨y, hyS⟩ hyU
        have hsub : (∑ j : Fin n, b.repr ⟨y, hyU⟩ j • b j) = ⟨y, hyU⟩ := b.sum_repr ⟨y, hyU⟩
        have heq_S : (⟨y, hyS⟩ : S) =
            ∑ j : Fin n, b.repr ⟨y, hyU⟩ j • (⟨(b j).1, hbS j⟩ : S) := by
          apply Subtype.ext; dsimp only
          have hs := congrArg Subtype.val hsub.symm
          rw [Submodule.coe_sum] at hs
          rw [Submodule.coe_sum]
          simpa [Submodule.coe_smul_of_tower] using hs
        rw [heq_S]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hspan_S]
  have hproj_eq : C_tilde0.map (LinearMap.proj (R := E) (0 : Fin 1)) = D₀ := by
    change _ = (Matrix.of (fun r (j : Fin n) ↦ (b j).1 r)).generatedBy
    ext y; simp only [Submodule.mem_map, LinearMap.proj_apply, C_tilde0, Submodule.mem_comap,
      LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨x, ⟨w, hw⟩, rfl⟩
      obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
      let fAll : (Fin k → E) →ₗ[E] E :=
        (((dotProductForm w).comp emb.toLinearMap).coprod (0 : K →ₗ[E] E)).comp
          (Submodule.prodEquivOfIsCompl S K hK).symm.toLinearMap
      refine ⟨fun r ↦ fAll (Pi.single r 1), funext fun j ↦ ?_⟩
      have hbj : (∑ r : Fin k, fAll (Pi.single r 1) * (b j).1 r) = fAll (b j).1 := by
        have hsum_bj : (b j).1 = ∑ r : Fin k, (b j).1 r • Pi.single r (1 : E) := by
          ext r; simp [Pi.single_apply]
        conv_rhs => rw [hsum_bj, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      have hext_bj : fAll (b j).1 = w ⬝ᵥ emb ⟨(b j).1, hbS j⟩ := by
        have hsymm : (Submodule.prodEquivOfIsCompl S K hK).symm (b j).1 =
            (⟨(b j).1, hbS j⟩, 0) := by
          apply (Submodule.prodEquivOfIsCompl S K hK).injective
          rw [LinearEquiv.apply_symm_apply]
          change _ = S.subtype ⟨(b j).1, hbS j⟩ + K.subtype 0
          rw [map_zero, add_zero]; rfl
        change (((dotProductForm w).comp emb.toLinearMap).coprod (0 : K →ₗ[E] E))
          ((Submodule.prodEquivOfIsCompl S K hK).symm (b j).1) = _
        rw [hsymm, LinearMap.coprod_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.zero_apply, add_zero]
        rfl
      have hwj : (w ᵥ* blockMatrix G_tilde0) ⟨0, j⟩ = x 0 j := congrFun hw ⟨0, j⟩
      simpa [vecMul, dotProduct, G_tilde0, Matrix.of_apply, hbj, hext_bj] using hwj
    · rintro ⟨v, rfl⟩
      let fEs : (Fin s → E) →ₗ[E] E :=
        ((dotProductForm v).comp S.subtype).comp emb.symm.toLinearMap
      let w : Fin s → E := fun r ↦ fEs (Pi.single r 1)
      have hw_dot (z : Fin s → E) : w ⬝ᵥ z = fEs z := by
        have hz : z = ∑ r : Fin s, z r • Pi.single r (1 : E) := by ext r; simp [Pi.single_apply]
        conv_rhs => rw [hz, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      refine ⟨fun _ ↦ v ᵥ* Matrix.of (fun r j ↦ (b j).1 r), ⟨w, ?_⟩, rfl⟩
      ext ⟨i₀, j⟩; fin_cases i₀
      have hw_bj : w ⬝ᵥ emb ⟨(b j).1, hbS j⟩ = v ⬝ᵥ (b j).1 := by
        rw [hw_dot]; simp [fEs, dotProductForm]
      simpa [vecMul, dotProduct, G_tilde0, Matrix.of_apply] using hw_bj
  let eProj0 : VecSumRank E (fun _ : Fin 1 ↦ n) ≃ₗ[E] (Fin n → E) :=
    LinearEquiv.funUnique (Fin 1) E (Fin n → E)
  have heProj0_map : C_tilde0.map eProj0.toLinearMap = D₀ := hproj_eq
  have hs_tilde0 : Module.finrank E C_tilde0 = s := by
    rw [← eProj0.finrank_map_eq C_tilde0, heProj0_map,
      (finrank_ker_basisMat_add_finrank_span b).2, hs]
  have heq_tilde : AreSumRankEquivalent F C_tilde C_tilde0 := by
    rw [areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ hn) hnd_tilde hnd_tilde0
      hs_tilde0 (chooseBlockGenMatrix_spec hs_tilde) hG_tilde0, hsys_tilde0]
    exact hsys_tilde
  have hsum_tilde : ∑ x : C_tilde, vecRank F (x.1 0) = ∑ x : D₀, vecRank F x.1 := by
    rw [sum_vecRank_eq_of_areSumRankEquivalent_singleBlock hn heq_tilde]
    let eSub : C_tilde0 ≃ D₀ :=
      { toFun := fun x ↦ ⟨x.1 0, by rw [← heProj0_map]; exact Submodule.mem_map_of_mem x.2⟩
        invFun := fun y ↦ ⟨fun _ ↦ y.1, by
          have hy : y.1 ∈ C_tilde0.map eProj0.toLinearMap := by rw [heProj0_map]; exact y.2
          rwa [Submodule.mem_map_equiv] at hy⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact Fintype.sum_equiv eSub _ _ fun _ ↦ rfl
  have hq : 2 ≤ Nat.card E := Finite.one_lt_card
  have htarget_eq : (Nat.card E ^ (k - s) * ∑ x : C_tilde, vecRank F (x.1 0)) / (Nat.card E - 1) =
      Nat.card E ^ (k - s) * ∑ P : ℙ E D₀, vecRank F P.rep.1 := by
    rw [hsum_tilde, sum_vecRank_submodule_eq_mul_proj F D₀,
      show Nat.card E ^ (k - s) * ((Nat.card E - 1) * ∑ P : ℙ E D₀, vecRank F P.rep.1) =
        (Nat.card E ^ (k - s) * ∑ P : ℙ E D₀, vecRank F P.rep.1) * (Nat.card E - 1) by ring,
      Nat.mul_div_left _ (by omega)]
  rw [htarget_eq, isOneWeight_def]
  obtain ⟨a, A, π, hmapC⟩ :=
    (areSumRankEquivalent_iff_exists_isoEquiv (fun _ ↦ hn) C C₀).mp heq_C
  intro c hc hc0
  rw [← vecSumRankWeight_sumRankIsoEquiv a A π c]
  exact hwt_C₀ _ (hmapC ▸ Submodule.mem_map_of_mem hc)
    ((LinearEquiv.map_ne_zero_iff (sumRankIsoEquiv a A π)).mpr hc0)

end Theorem68Weight

/-! ### 2. Conjugacy equivalence (Proposition 6.9) and Singer-orbit bound (Corollary 6.10) -/

section ConjugacyAndOrbits

/-- **Proposition 6.9 (system level)**: if $\mathcal{G} = B \mathcal{H} B^{-1}$ in
$\mathrm{GL}_k(E)$, then the simplex orbital systems `simplexSystem hG U` and
`simplexSystem hH (phiSubspace B U)` are sum-rank equivalent. -/
theorem areEquivalentSystems_simplexSystem_conj
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k : ℕ}
    {G H : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (hH : SingerCycle.IsSingerSubgroup H) (B : GL (Fin k) E)
    (hconj : G = H.map (MulAut.conj B).toMonoidHom)
    (U : Submodule F (Fin k → E)) :
    AreEquivalentSystems F E (simplexSystem hG U) (simplexSystem hH (phiSubspace B U)) := by
  let NG : Subgroup G := (SingerCycle.scalarGLSubgroup k E).subgroupOf G
  let NH : Subgroup H := (SingerCycle.scalarGLSubgroup k E).subgroupOf H
  have hmemG (h : H) : MulAut.conj B h.1 ∈ G := hconj ▸ Subgroup.mem_map_of_mem _ h.2
  have hmemH (g : G) : MulAut.conj B⁻¹ g.1 ∈ H := by
    have hg : g.1 ∈ H.map (MulAut.conj B).toMonoidHom := hconj ▸ g.2
    obtain ⟨h, hh, hheq⟩ := Subgroup.mem_map.mp hg
    rw [← hheq]; simpa [MulAut.conj_apply, mul_assoc] using hh
  let conjQ : (H ⧸ NH) ≃ (G ⧸ NG) :=
    { toFun := Quotient.map' (fun h ↦ ⟨MulAut.conj B h.1, hmemG h⟩) fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        obtain ⟨c, hc⟩ := hxy; refine ⟨c, ?_⟩
        have hc' : Matrix.GeneralLinearGroup.scalar (Fin k) c = x.1⁻¹ * y.1 := hc
        change Matrix.GeneralLinearGroup.scalar (Fin k) c =
          (MulAut.conj B x.1)⁻¹ * MulAut.conj B y.1
        rw [← map_inv, ← map_mul, ← hc', MulAut.conj_apply,
          (Matrix.GeneralLinearGroup.scalar_commute c B).symm, mul_inv_cancel_right]
      invFun := Quotient.map' (fun g ↦ ⟨MulAut.conj B⁻¹ g.1, hmemH g⟩) fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        obtain ⟨c, hc⟩ := hxy; refine ⟨c, ?_⟩
        have hc' : Matrix.GeneralLinearGroup.scalar (Fin k) c = x.1⁻¹ * y.1 := hc
        change Matrix.GeneralLinearGroup.scalar (Fin k) c =
          (MulAut.conj B⁻¹ x.1)⁻¹ * MulAut.conj B⁻¹ y.1
        rw [← map_inv, ← map_mul, ← hc', MulAut.conj_apply,
          (Matrix.GeneralLinearGroup.scalar_commute c B⁻¹).symm, mul_inv_cancel_right]
      left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ Quotient.sound' (by
        rw [QuotientGroup.leftRel_apply]
        exact ⟨1, by ext r s; simp [MulAut.conj_apply, mul_assoc]⟩)
      right_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ Quotient.sound' (by
        rw [QuotientGroup.leftRel_apply]
        exact ⟨1, by ext r s; simp [MulAut.conj_apply, mul_assoc]⟩) }
  let eG := simplexQuotientEquivFin hG
  let eH := simplexQuotientEquivFin hH
  let σ : Equiv.Perm (Fin (simplexBlockCount E k)) := eG.trans (conjQ.symm.trans eH.symm)
  have hrel (i : Fin (simplexBlockCount E k)) :
      ∃ c : Eˣ, (Quotient.out (eG i) : G).1 =
        Matrix.GeneralLinearGroup.scalar (Fin k) c *
          (B * (Quotient.out (eH (σ i)) : H).1 * B⁻¹) := by
    have hmk : conjQ (QuotientGroup.mk (s := NH) (Quotient.out (eH (σ i)))) =
        QuotientGroup.mk (s := NG) (Quotient.out (eG i)) := by
      rw [show QuotientGroup.mk (s := NH) (Quotient.out (eH (σ i))) = eH (σ i) from
        Quotient.out_eq _, show QuotientGroup.mk (s := NG) (Quotient.out (eG i)) = eG i from
        Quotient.out_eq _]
      simp [σ]
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hmk
    refine ⟨c, ?_⟩
    have hc' : (MulAut.conj B (Quotient.out (eH (σ i)) : H).1)⁻¹ * (Quotient.out (eG i) : G).1 =
        Matrix.GeneralLinearGroup.scalar (Fin k) c := hc.symm
    calc (Quotient.out (eG i) : G).1
      _ = MulAut.conj B (Quotient.out (eH (σ i)) : H).1 *
            ((MulAut.conj B (Quotient.out (eH (σ i)) : H).1)⁻¹ * (Quotient.out (eG i) : G).1) := by
          group
      _ = (B * (Quotient.out (eH (σ i)) : H).1 * B⁻¹) *
            Matrix.GeneralLinearGroup.scalar (Fin k) c := by rw [hc', MulAut.conj_apply]
      _ = _ := (Matrix.GeneralLinearGroup.scalar_commute c _).symm
  choose a ha using hrel
  refine ⟨phiVecLinearEquiv E B, a, σ, fun i ↦ ?_⟩
  have hmapB : ∀ W : Submodule F (Fin k → E),
      W.map ((phiVecLinearEquiv E B).restrictScalars F).toLinearMap = phiSubspace B W :=
    fun W ↦ rfl
  rw [hmapB, simplexSystem_apply, ← phiSubspace_mul, ha i]
  have hmul_eq : Matrix.GeneralLinearGroup.scalar (Fin k) (a i) *
      (B * (Quotient.out (eH (σ i)) : H).1 * B⁻¹) * B =
      B * (Quotient.out (eH (σ i)) : H).1 * Matrix.GeneralLinearGroup.scalar (Fin k) (a i) := by
    calc Matrix.GeneralLinearGroup.scalar (Fin k) (a i) *
          (B * (Quotient.out (eH (σ i)) : H).1 * B⁻¹) * B
      _ = Matrix.GeneralLinearGroup.scalar (Fin k) (a i) *
            (B * (Quotient.out (eH (σ i)) : H).1) := by group
      _ = (B * (Quotient.out (eH (σ i)) : H).1) *
            Matrix.GeneralLinearGroup.scalar (Fin k) (a i) :=
          Matrix.GeneralLinearGroup.scalar_commute (a i) _
  rw [hmul_eq, phiSubspace_mul, phiSubspace_mul, ← simplexSystem_apply, phiSubspace_scalarGL]

/-- **Proposition 6.9**: if $\mathcal{G} = B \mathcal{H} B^{-1}$ in $\mathrm{GL}_k(E)$, then any
sum-rank $n$-simplex code $C_1$ associated with $(\mathcal{G}, \mathcal{U})$ is sum-rank equivalent
to any sum-rank $n$-simplex code $C_2$ associated with $(\mathcal{H}, \phi_{\mathcal{G}}(B,
\mathcal{U}))$. -/
theorem areSumRankEquivalent_simplex_conj
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k n : ℕ}
    {G H : Subgroup (GL (Fin k) E)} {hG : SingerCycle.IsSingerSubgroup G}
    {hH : SingerCycle.IsSingerSubgroup H} (B : GL (Fin k) E)
    (hconj : G = H.map (MulAut.conj B).toMonoidHom)
    {U : Submodule F (Fin k → E)}
    {C₁ C₂ : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n))}
    (hC₁ : IsSimplexSumRankCode F hG U C₁)
    (hC₂ : IsSimplexSumRankCode F hH (phiSubspace B U) C₂) :
    AreSumRankEquivalent F C₁ C₂ := by
  obtain ⟨hn, _, hnd₁, hk₁, hsys₁⟩ := hC₁
  obtain ⟨_, _, hnd₂, hk₂, hsys₂⟩ := hC₂
  rw [areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ hn) hnd₁ hnd₂ hk₂
    (chooseBlockGenMatrix_spec hk₁) (chooseBlockGenMatrix_spec hk₂)]
  exact hsys₁.trans ((areEquivalentSystems_simplexSystem_conj hG hH B hconj U).trans hsys₂.symm)

/-- Every sum-rank $n$-simplex code is sum-rank equivalent to a standard $n$-simplex code over
$\mathcal{H}_P = \langle M_P \rangle$ for any chosen primitive irreducible polynomial
$P \in E[X]$ of degree $d + 1$. -/
theorem exists_standard_simplex_equivalent
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {d n : ℕ}
    {G : Subgroup (GL (Fin (d + 1)) E)} {hG : SingerCycle.IsSingerSubgroup G}
    {U : Submodule F (Fin (d + 1) → E)}
    {C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E (d + 1)) ↦ n))}
    (hC : IsSimplexSumRankCode F hG U C)
    {P : E[X]} (hP : P.IsPrimitiveIrreducible) (hd : P.natDegree = d + 1)
    (h0 : IsUnit (P.coeff 0)) :
    ∃ (V : Submodule F (Fin (d + 1) → E))
      (C_std : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E (d + 1)) ↦ n))),
      Module.finrank F V = n ∧
      IsStandardSimplexSumRankCode F hP hd h0 V C_std ∧
      AreSumRankEquivalent F C C_std := by
  classical
  obtain ⟨B, hconj⟩ := hG.exists_conj_companionGL hP hd h0
  let hHp := SingerCycle.isSingerSubgroup_zpowers_companionGL hP hd h0
  let V := phiSubspace B U
  have hdimV : Module.finrank F V = n := (finrank_phiSubspace B U).trans hC.2.1
  have _ : Module.Finite F (Fin (d + 1) → E) :=
    Module.Finite.of_basis (Module.Basis.ofVectorSpace F (Fin (d + 1) → E))
  let bV : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hdimV
  let C_std := canonicalSimplexCode hHp bV
  have hstd : IsStandardSimplexSumRankCode F hP hd h0 V C_std :=
    (isSimplexSumRankCode_canonicalSimplexCode hHp bV hC.1).2.2
  exact ⟨V, C_std, hdimV, hstd, areSumRankEquivalent_simplex_conj B hconj hC hstd⟩

/-- Subtype of all sum-rank $n$-simplex codes in `VecSumRank E (n, ..., n)` over $E^k$. -/
def SimplexCodeEntry (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] (k n : ℕ) :
    Type _ :=
  {C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n)) //
    ∃ (G : Subgroup (GL (Fin k) E)) (hG : SingerCycle.IsSingerSubgroup G)
      (U : Submodule F (Fin k → E)), IsSimplexSumRankCode F hG U C}

/-- Sum-rank equivalence setoid on `SimplexCodeEntry F E k n`. -/
def simplexCodeSetoid (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] (k n : ℕ) :
    Setoid (SimplexCodeEntry F E k n) where
  r x y := AreSumRankEquivalent F x.1 y.1
  iseqv :=
    { refl := fun x ↦ AreSumRankEquivalent.refl x.1
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Equivalence classes of sum-rank $n$-simplex codes modulo `AreSumRankEquivalent`. -/
abbrev SimplexCodeClass (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] (k n : ℕ) :=
  Quotient (simplexCodeSetoid F E k n)

/-- The projective Grassmannian of $n$-dimensional $F$-subspaces of $E^k$ modulo $E^\times$-scaling
(domain of $\phi_{\mathcal{G}}^{1,n}$ in Section 6). -/
def GrassmannScaledSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] (k n : ℕ) : Type _ :=
  {q : ScaledSubspace F E k //
    ∃ U : Submodule F (Fin k → E), Module.finrank F U = n ∧
      Quotient.mk (scaledSubspaceSetoid F E k) U = q}

instance instMulActionGrassmannScaledSubspace (F E : Type*) [Field F] [Field E] [Algebra F E]
    (k n : ℕ) (H : Subgroup (GL (Fin k) E)) :
    MulAction H (GrassmannScaledSubspace F E k n) where
  smul h q := ⟨h.1 • q.1, by
    obtain ⟨U, hdim, hqU⟩ := q.2
    exact ⟨phiSubspace h.1⁻¹ U, (finrank_phiSubspace _ U).trans hdim,
      by rw [← hqU]; rfl⟩⟩
  one_smul q := Subtype.ext (one_smul (GL (Fin k) E) q.1)
  mul_smul h₁ h₂ q := Subtype.ext (mul_smul h₁.1 h₂.1 q.1)

/-- Set of orbits of the orbital action $\phi_{H}^{1,n}$ on $n$-dimensional $F$-subspaces of $E^k$
modulo $E^\times$-scaling. -/
abbrev GrassmannSingerOrbit (F E : Type*) [Field F] [Field E] [Algebra F E] {k : ℕ} (n : ℕ)
    (H : Subgroup (GL (Fin k) E)) :=
  MulAction.orbitRel.Quotient H (GrassmannScaledSubspace F E k n)

/-- **Corollary 6.10 (`cor:number_inequivalent_simplex`)**: for any fixed Singer subgroup
$\mathcal{H} \le \mathrm{GL}_k(E)$ (such as $\mathcal{H}_p = \langle M_p \rangle$), the number of
sum-rank equivalence classes of $n$-simplex codes over $E / F$ is at most the number of orbits of
the action $\phi_{\mathcal{H}}^{1,n}$ on $n$-dimensional $F$-subspaces of $E^k$ modulo $E^\times$.
-/
theorem natCard_simplexCodeClass_le_orbits
    (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] {k : ℕ} (n : ℕ)
    {H : Subgroup (GL (Fin k) E)} (hH : SingerCycle.IsSingerSubgroup H) :
    Nat.card (SimplexCodeClass F E k n) ≤ Nat.card (GrassmannSingerOrbit F E n H) := by
  classical
  by_cases hn : 1 ≤ n
  · have _ : Module.Finite F (Fin k → E) :=
      Module.Finite.of_basis (Module.Basis.ofVectorSpace F (Fin k → E))
    let mkCode (U : Submodule F (Fin k → E)) (hdim : Module.finrank F U = n) :
        SimplexCodeEntry F E k n :=
      let b : Module.Basis (Fin n) F U := Module.finBasisOfFinrankEq F U hdim
      ⟨canonicalSimplexCode hH b,
        ⟨H, hH, U, (isSimplexSumRankCode_canonicalSimplexCode hH b hn).2.2⟩⟩
    have hmk_scale {U V : Submodule F (Fin k → E)} (hU : Module.finrank F U = n)
        (hV : Module.finrank F V = n) (hr : (scaledSubspaceSetoid F E k).r U V) :
        AreSumRankEquivalent F (mkCode U hU).1 (mkCode V hV).1 := by
      obtain ⟨c, rfl⟩ := hr
      have h1 := (isSimplexSumRankCode_canonicalSimplexCode hH
        (Module.finBasisOfFinrankEq F U hU) hn).2.2
      have h2 := (isSimplexSumRankCode_canonicalSimplexCode hH
        (Module.finBasisOfFinrankEq F
          (U.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F))
          hV) hn).2.2
      rw [areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ hn) h1.2.2.1 h2.2.2.1
        h2.2.2.2.choose (chooseBlockGenMatrix_spec h1.2.2.2.choose)
        (chooseBlockGenMatrix_spec h2.2.2.2.choose)]
      refine h1.2.2.2.choose_spec.trans (AreEquivalentSystems.trans ?_ h2.2.2.2.choose_spec.symm)
      refine ⟨LinearEquiv.refl E (Fin k → E), fun _ ↦ c⁻¹, Equiv.refl _, fun i ↦ ?_⟩
      have hmap_id : (simplexSystem hH U i).map
          ((LinearEquiv.refl E (Fin k → E)).restrictScalars F).toLinearMap =
          simplexSystem hH U i := by ext x; simp
      rw [hmap_id, simplexSystem_apply, simplexSystem_apply]
      let Ai : GL (Fin k) E := ((Quotient.out (simplexQuotientEquivFin hH i) : H) : GL (Fin k) E)
      have hcomm : ∀ d : Eˣ, ∀ W : Submodule F (Fin k → E),
          phiSubspace Ai (W.map (((d : E) • (LinearMap.id :
            (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)) =
          (phiSubspace Ai W).map (((d : E) • (LinearMap.id :
            (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) := fun d W ↦ by
        rw [phiSubspace_def, phiSubspace_def, ← Submodule.map_comp, ← Submodule.map_comp]
        congr 1; ext x r; simp [phiVec_apply, Matrix.smul_vecMul]
      rw [Equiv.refl_apply, hcomm c U, ← Submodule.map_comp]
      change phiSubspace Ai U = Submodule.map _ (phiSubspace Ai U)
      symm; convert Submodule.map_id (phiSubspace Ai U) using 2
      ext x r; simp
    let toClass : GrassmannScaledSubspace F E k n → SimplexCodeClass F E k n := fun q ↦
      Quotient.mk (simplexCodeSetoid F E k n)
        (mkCode q.2.choose q.2.choose_spec.1)
    have htoClass_mk (U : Submodule F (Fin k → E)) (hU : Module.finrank F U = n) :
        toClass ⟨Quotient.mk (scaledSubspaceSetoid F E k) U, ⟨U, hU, rfl⟩⟩ =
          Quotient.mk (simplexCodeSetoid F E k n) (mkCode U hU) := by
      apply Quotient.sound
      have hrel : (scaledSubspaceSetoid F E k).r
          (⟨Quotient.mk (scaledSubspaceSetoid F E k) U, ⟨U, hU, rfl⟩⟩ :
            GrassmannScaledSubspace F E k n).2.choose U :=
        Quotient.exact (⟨Quotient.mk (scaledSubspaceSetoid F E k) U, ⟨U, hU, rfl⟩⟩ :
          GrassmannScaledSubspace F E k n).2.choose_spec.2
      exact hmk_scale _ hU hrel
    let descMap : GrassmannSingerOrbit F E n H → SimplexCodeClass F E k n :=
      Quotient.lift toClass fun q₁ q₂ hrel ↦ by
        obtain ⟨h, hh⟩ := hrel
        obtain ⟨U, hU, hq₂⟩ := q₂.2
        have hUh : Module.finrank F (phiSubspace h.1⁻¹ U) = n := (finrank_phiSubspace _ U).trans hU
        have hq₁ : q₁ = ⟨Quotient.mk (scaledSubspaceSetoid F E k) (phiSubspace h.1⁻¹ U),
            ⟨phiSubspace h.1⁻¹ U, hUh, rfl⟩⟩ := by
          apply Subtype.ext; rw [← hh]
          change (h : H).1 • q₂.1 = _; rw [← hq₂, smul_scaledSubspace_mk]
        have hq₂' : q₂ = ⟨Quotient.mk (scaledSubspaceSetoid F E k) U, ⟨U, hU, rfl⟩⟩ :=
          Subtype.ext hq₂.symm
        rw [hq₁, hq₂', htoClass_mk (phiSubspace h.1⁻¹ U) hUh, htoClass_mk U hU]
        apply Quotient.sound
        change AreSumRankEquivalent F (mkCode (phiSubspace h.1⁻¹ U) hUh).1 (mkCode U hU).1
        have hc1 := (isSimplexSumRankCode_canonicalSimplexCode hH
          (Module.finBasisOfFinrankEq F (phiSubspace h.1⁻¹ U) hUh) hn).2.2
        have hc2 := (isSimplexSumRankCode_canonicalSimplexCode hH
          (Module.finBasisOfFinrankEq F U hU) hn).2.2
        rw [areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ hn) hc1.2.2.1 hc2.2.2.1
          hc2.2.2.2.choose (chooseBlockGenMatrix_spec hc1.2.2.2.choose)
          (chooseBlockGenMatrix_spec hc2.2.2.2.choose)]
        refine hc1.2.2.2.choose_spec.trans (AreEquivalentSystems.trans ?_
          hc2.2.2.2.choose_spec.symm)
        have hperm : ∀ i, phiSubspace h.1⁻¹ (simplexSystem hH U i) =
            simplexSystem hH (phiSubspace h.1⁻¹ U) i := fun i ↦ by
          rw [simplexSystem_apply, simplexSystem_apply, ← phiSubspace_mul, ← phiSubspace_mul]
          have hcomm_sub : ((Quotient.out (simplexQuotientEquivFin hH i) : H) : GL (Fin k) E) *
              h.1⁻¹ = h.1⁻¹ *
                ((Quotient.out (simplexQuotientEquivFin hH i) : H) : GL (Fin k) E) := by
            let _ := hH.isCyclic
            exact congrArg Subtype.val
              (IsCyclic.commGroup.mul_comm (Quotient.out (simplexQuotientEquivFin hH i)) h⁻¹)
          rw [hcomm_sub]
        obtain ⟨σ, a, hσa⟩ := simplexSystem_exists_perm_phiSubspace hH U (H.inv_mem h.2)
        refine ⟨LinearEquiv.refl E (Fin k → E), a, σ, fun i ↦ ?_⟩
        have hmap_id : (simplexSystem hH (phiSubspace h.1⁻¹ U) i).map
            ((LinearEquiv.refl E (Fin k → E)).restrictScalars F).toLinearMap =
            simplexSystem hH (phiSubspace h.1⁻¹ U) i := by ext x; simp
        rw [hmap_id, ← hperm i, hσa i]
    have hsurj : Function.Surjective descMap := by
      intro cClass
      induction cClass using Quotient.ind with | _ entry =>
      obtain ⟨G, hG, U, hC⟩ := entry.2
      obtain ⟨B, hconj⟩ := hG.isConj hH
      let V := phiSubspace B U
      have hV : Module.finrank F V = n := (finrank_phiSubspace B U).trans hC.2.1
      let qV : GrassmannScaledSubspace F E k n :=
        ⟨Quotient.mk (scaledSubspaceSetoid F E k) V, ⟨V, hV, rfl⟩⟩
      refine ⟨Quotient.mk (MulAction.orbitRel H _) qV, ?_⟩
      change toClass qV = Quotient.mk (simplexCodeSetoid F E k n) entry
      rw [htoClass_mk V hV]
      apply Quotient.sound
      exact (areSumRankEquivalent_simplex_conj B hconj hC
        (isSimplexSumRankCode_canonicalSimplexCode hH (Module.finBasisOfFinrankEq F V hV) hn).2.2
        ).symm
    have _ : Finite F := Finite.of_injective _ (RingHom.injective (algebraMap F E))
    have _ : Finite (Submodule F (Fin k → E)) :=
      Finite.of_injective SetLike.coe SetLike.coe_injective
    have _ : Finite (ScaledSubspace F E k) := Quotient.finite _
    have _ : Finite (GrassmannScaledSubspace F E k n) := Subtype.finite
    have _ : Finite (GrassmannSingerOrbit F E n H) := Quotient.finite _
    exact Nat.card_le_card_of_surjective descMap hsurj
  · have hemp : IsEmpty (SimplexCodeClass F E k n) := ⟨fun q ↦ by
      induction q using Quotient.ind with | _ entry =>
      exact hn entry.2.choose_spec.choose_spec.choose_spec.1⟩
    let _ : Fintype (SimplexCodeClass F E k n) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]; exact Nat.zero_le _

end ConjugacyAndOrbits

end Papers.arxiv_2112_04989
