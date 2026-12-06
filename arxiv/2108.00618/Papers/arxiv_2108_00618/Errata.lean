module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.BierFans
public import Papers.arxiv_2108_00618.BistellarVolume
public import Papers.arxiv_2108_00618.HypersimplexDuality
public import Papers.arxiv_2108_00618.KSubmodularPolytopality

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Refuted Literal Paper Claims (`README.md#formalization-notes`)

Genuine-carrier disproofs under standard Lean axioms of the seven substantive errata in
`arXiv:2108.00618v1` (`bier_fans-3.tex`), plus a non-vacuity witness
(`isEquiangularCircuit_sqrt_smul_stdCircuit`) for `IsEquiangularCircuit`.

## Main declarations

- `Papers.arxiv_2108_00618.refute_eqn_preposet_reflGen_isPreposet` (`bier_fans-3.tex:166-170`)
- `Papers.arxiv_2108_00618.refute_thm_star_faithfulness_eq_two` (`bier_fans-3.tex:187, 191`)
- `Papers.arxiv_2108_00618.refute_prop_vol_3_cases_sign_and_inclusion`,
  `Papers.arxiv_2108_00618.refute_prop_vol_3_cases_gt_direction` (`bier_fans-3.tex:334, 359`)
- `Papers.arxiv_2108_00618.refute_prop_max_vol_minimal_uniqueness_eq_two`
  (`bier_fans-3.tex:375`)
- `Papers.arxiv_2108_00618.refute_prop8_properFace_card_half` (`bier_fans-3.tex:431-435`)
- `Papers.arxiv_2108_00618.isEquiangularCircuit_sqrt_smul_stdCircuit`,
  `Papers.arxiv_2108_00618.refute_sec3_general_circuit_polar_identities`,
  `Papers.arxiv_2108_00618.refute_cor11_oneSidedPolar_bound_one`
  (`bier_fans-3.tex:484-541`)
- `Papers.arxiv_2108_00618.LiteralPaperKSubmodular`,
  `Papers.arxiv_2108_00618.refute_def_K_submodular_literal_not_necessary`,
  `Papers.arxiv_2108_00618.refute_def_K_submodular_literal_not_sufficient`
  (`bier_fans-3.tex:614`)
- `Papers.arxiv_2108_00618.refute_cor19_literal_both` (`bier_fans-3.tex:660-662`)
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function MeasureTheory Set
open scoped BigOperators Pointwise RealInnerProductSpace

section Helpers

private def singletonComplex {n : ℕ} (a : Fin n) : PreAbstractSimplicialComplex (Fin n) where
  faces := {({a} : Finset (Fin n))}
  isRelLowerSet_faces := fun {_} h ↦ ⟨by subst h; exact Finset.singleton_nonempty a,
    fun {_} hsub hne ↦ by
      subst h; rwa [Finset.subset_singleton_iff, or_iff_right hne.ne_empty] at hsub⟩

private lemma mem_singletonComplex_iff {n : ℕ} {a : Fin n} {S : Finset (Fin n)} :
    S ∈ singletonComplex a ↔ S = {a} := by
  rfl

private lemma isProperComplex_singletonComplex {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    IsProperComplex (singletonComplex a) :=
  isProperComplex_iff.mpr ⟨by omega, fun h ↦ by
    have hc := congrArg Finset.card (mem_singletonComplex_iff.mp h)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc; omega⟩

private lemma isProperComplex_bot {n : ℕ} (hn : 1 ≤ n) :
    IsProperComplex (⊥ : PreAbstractSimplicialComplex (Fin n)) :=
  isProperComplex_iff.mpr ⟨hn, fun h ↦ by cases h⟩

private lemma mem_bierVertices_inr_singleton_compl {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (k : Fin n) (hk : ({k} : Finset (Fin n))ᶜ ∉ K) :
    Sum.inr k ∈ bierVertices K :=
  mem_bierVertices_inr_of_notMem_subset
    (Finset.card_pos.mp (by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega))
    hk (Finset.notMem_compl.mpr (Finset.mem_singleton_self k))

end Helpers

/-! ### 1. Section 1.1 Eq. (3) (`bier_fans-3.tex:166-170`) -/

section Erratum1Preposet

/-- **Discrepancy 1** (Eq. (3), `bier_fans-3.tex:166-170`): the reflexive closure
`Relation.ReflGen (bierGenRel τ)` is not transitive in general, hence fails `IsPreposet`. -/
theorem refute_eqn_preposet_reflGen_isPreposet :
    ∃ (K : PreAbstractSimplicialComplex (Fin 3)) (_ : IsProperComplex K)
      (τ : BierExtendedFace K),
      τ.toFinset ∈ bierSphere K ∧ ¬ IsPreposet (Relation.ReflGen (bierGenRel τ)) := by
  let K := singletonComplex (0 : Fin 3)
  have hK : IsProperComplex K := isProperComplex_singletonComplex (by decide) 0
  have h0f : (({0} : Finset (Fin 3)) : Set (Fin 3)) ∈ K.faceIdeal :=
    PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr rfl)
  have h2d : (({2} : Finset (Fin 3)) : Set (Fin 3)) ∈ K.alexanderDual.faceIdeal :=
    PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr
      (PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff.mpr
        ⟨Finset.singleton_nonempty 2, by decide, fun hm ↦
          absurd (congrArg Finset.card (mem_singletonComplex_iff.mp hm)) (by decide)⟩))
  have hdisj : Disjoint ({0} : Finset (Fin 3)) {2} := by decide
  let τ : BierExtendedFace K := ⟨{0}, {2}, h0f, h2d, hdisj⟩
  refine ⟨K, hK, τ, ?_, fun hPre ↦ ?_⟩
  · rw [BierExtendedFace.toFinset_def, bierSphere_def, disjSum_mem_deletedJoin_iff]
    exact ⟨.inl (Finset.singleton_nonempty 0),
      .inr (mem_singletonComplex_iff.mpr rfl),
      .inr ((PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp h2d).resolve_left
        (Finset.singleton_ne_empty 2)), hdisj⟩
  · have h1r : (1 : Fin 3) ∈ τ.rest := by
      rw [τ.mem_rest_iff]; dsimp [τ]; exact ⟨by decide, by decide⟩
    have h01 : Relation.ReflGen (bierGenRel τ) 0 1 :=
      .single ((bierGenRel_iff τ).mpr (.inl ⟨Finset.mem_singleton_self 0, h1r⟩))
    have h12 : Relation.ReflGen (bierGenRel τ) 1 2 :=
      .single ((bierGenRel_iff τ).mpr (.inr (.inr ⟨h1r, Finset.mem_singleton_self 2⟩)))
    have h02 := (isPreposet_iff.mp hPre).2 0 1 2 h01 h12
    cases h02 with
    | single hr =>
      rcases (bierGenRel_iff τ).mp hr with ⟨_, hb⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ <;>
        have hrm := τ.mem_rest_iff.mp hb
      · exact hrm.2 (Finset.mem_singleton_self 2)
      · exact hrm.1 (Finset.mem_singleton_self 0)
      · exact hrm.1 (Finset.mem_singleton_self 0)

end Erratum1Preposet

/-! ### 2. Theorem 1 faithfulness (`bier_fans-3.tex:187, 191`) -/

section Erratum2Faithfulness

/-- **Discrepancy 2** (Theorem 1, `bier_fans-3.tex:187, 191`): faithfulness of `Fan(K)` fails
at `n = 2` (sharply resolved for `n ≠ 2` in `bierFan_injective`). -/
theorem refute_thm_star_faithfulness_eq_two :
    ∃ (K₁ K₂ : PreAbstractSimplicialComplex (Fin 2))
      (hK₁ : IsProperComplex K₁) (hK₂ : IsProperComplex K₂),
      K₁ ≠ K₂ ∧ bierFan hK₁ = bierFan hK₂ :=
  exists_ne_bierFan_eq_two

end Erratum2Faithfulness

/-! ### 3. Proposition 4 sign and inclusion (`bier_fans-3.tex:334, 359`) -/

section Erratum3BistellarVolume

/-- **Discrepancy 3a** (Proposition 4, `bier_fans-3.tex:334, 359`): inserting `B = {0}`
into `⊥` on `Fin 3` (`|B| = 1 < 2 = |C|`) increases `Star(K)` and its volume by `+Vol₀`, refuting
the printed sign `(|B| - |C|) Vol₀` and the inclusion direction `|B| > |C|`. -/
theorem refute_prop_vol_3_cases_sign_and_inclusion :
    let K : PreAbstractSimplicialComplex (Fin 3) := ⊥
    let B : Finset (Fin 3) := {0}
    have hBne : B.Nonempty := Finset.singleton_nonempty 0
    have hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin 3)) : Set (Fin 3)) ∈ K.faceIdeal := by
      intro i hi; rw [Finset.mem_singleton.mp hi, Finset.erase_singleton]; simp
    let K' := insertMinimalNonFace K B hBne hBmin
    let b := stdCircuit (n := 3)
    volume.real (starBody b K') - volume.real (starBody b K) ≠
      ((B.card : ℝ) - ((Bᶜ : Finset (Fin 3)).card : ℝ)) * simplexBaseVol b ∧
    (starBody b K ⊂ starBody b K' ∧ ¬ ((Bᶜ : Finset (Fin 3)).card < B.card)) := by
  intro K B hBne hBmin K' b
  have hK : IsProperComplex K := isProperComplex_bot (by decide)
  have hb : IsCircuit b := isCircuit_stdCircuit (by decide)
  have hBK : B ∉ K := fun h ↦ by cases h
  have hBu : B ≠ Finset.univ := by decide
  have hvol := volumeReal_starBody_insertMinimalNonFace_sub (by decide) hb hK hBne hBmin hBK hBu
  have hpos := simplexBaseVol_pos (E := ConvexBody.zeroSumSubspace 3) (by decide) hb
  have hsub := (starBody_ssubset_insertMinimalNonFace_iff (by decide) hb hK hBne hBmin hBK hBu).mpr
    (by decide : B.card < (Bᶜ : Finset (Fin 3)).card)
  have hcards : (B.card : ℝ) = 1 ∧ ((Bᶜ : Finset (Fin 3)).card : ℝ) = 2 := by
    constructor <;> norm_num [B, show (Bᶜ : Finset (Fin 3)).card = 2 by decide]
  refine ⟨?_, hsub, by decide⟩
  rw [hvol, hcards.1, hcards.2]; linarith

/-- **Discrepancy 3b** (Proposition 4, `bier_fans-3.tex:359`): for `K = {{0}, {1}}` and
`B = {0, 1}` on `Fin 3`, `|B| = 2 > 1 = |C|`, yet `Star(K) ⊂neq Star(K')` fails. -/
theorem refute_prop_vol_3_cases_gt_direction :
    ∃ (K : PreAbstractSimplicialComplex (Fin 3)) (_ : IsProperComplex K)
      (B : Finset (Fin 3)) (hBne : B.Nonempty)
      (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin 3)) : Set (Fin 3)) ∈ K.faceIdeal),
      B ∉ K ∧ B ≠ Finset.univ ∧ (Bᶜ : Finset (Fin 3)).card < B.card ∧
      ¬ (starBody (stdCircuit (n := 3)) K ⊂
          starBody (stdCircuit (n := 3)) (insertMinimalNonFace K B hBne hBmin)) := by
  let K : PreAbstractSimplicialComplex (Fin 3) :=
    { faces := {({0} : Finset (Fin 3)), ({1} : Finset (Fin 3))}
      isRelLowerSet_faces := by
        rintro σ (rfl | rfl)
        · exact ⟨Finset.singleton_nonempty 0, fun {τ} hsub hne ↦ by
            rw [Finset.subset_singleton_iff, or_iff_right hne.ne_empty] at hsub
            exact .inl hsub⟩
        · exact ⟨Finset.singleton_nonempty 1, fun {τ} hsub hne ↦ by
            rw [Finset.subset_singleton_iff, or_iff_right hne.ne_empty] at hsub
            exact .inr hsub⟩ }
  have hK : IsProperComplex K := isProperComplex_iff.mpr ⟨by decide, by
    rintro (h | h) <;> exact absurd (congrArg Finset.card h) (by decide)⟩
  let B : Finset (Fin 3) := {0, 1}
  have hBne : B.Nonempty := ⟨0, by simp [B]⟩
  have hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin 3)) : Set (Fin 3)) ∈ K.faceIdeal := by
    intro i hi
    have hi01 : i = 0 ∨ i = 1 := by simpa [B] using hi
    rcases hi01 with rfl | rfl
    · rw [show B.erase 0 = {1} by decide, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
      exact .inr (.inr rfl)
    · rw [show B.erase 1 = {0} by decide, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
      exact .inr (.inl rfl)
  have hBK : B ∉ K := by
    rintro (h | h) <;> exact absurd (congrArg Finset.card h) (by decide)
  have hBu : B ≠ Finset.univ := by decide
  refine ⟨K, hK, B, hBne, hBmin, hBK, hBu, by decide, fun hss ↦ ?_⟩
  have hb := isCircuit_stdCircuit (n := 3) (by decide)
  have hrev := (starBody_insertMinimalNonFace_ssubset_iff (by decide) hb hK hBne hBmin hBK hBu).mpr
    (by decide : (Bᶜ : Finset (Fin 3)).card < B.card)
  exact (hss.trans hrev).false

end Erratum3BistellarVolume

/-! ### 4. Proposition 5 minimal-volume uniqueness (`bier_fans-3.tex:375`) -/

section Erratum4MaxVol

/-- **Discrepancy 4** (Proposition 5, `bier_fans-3.tex:375`): minimal-volume uniqueness fails
at `n = 2` (sharply repaired for `3 ≤ n` in `volumeReal_starBody_eq_mul_iff_of_three_le`). -/
theorem refute_prop_max_vol_minimal_uniqueness_eq_two :
    ∃ (K : PreAbstractSimplicialComplex (Fin 2)) (_ : IsProperComplex K),
      volume.real (starBody (stdCircuit (n := 2)) K) =
        (2 : ℝ) * simplexBaseVol (stdCircuit (n := 2)) ∧
      K ≠ ⊥ ∧ K ≠ PreAbstractSimplicialComplex.simplexBoundary Finset.univ :=
  exists_minimal_volumeReal_starBody_ne_two (isCircuit_stdCircuit (by decide))

end Erratum4MaxVol

/-! ### 5. Section 3 Proposition 8 (`bier_fans-3.tex:431-435, 443`) -/

section Erratum5Prop8

/-- **Discrepancy 5** (`bier_fans-3.tex:431-435`): for `n = 4`, `I = {0, 1}`, and `J = ∅`,
`I ∩ J = ∅` and `|I|, |J| ≤ 4 / 2` both hold, yet `Conv{u₀, u₁}` is not a face of `vkfPolytope u`
(because `2 * |I| = 4` forces `J = Iᶜ = {2, 3}`). -/
theorem refute_prop8_properFace_card_half :
    let u := stdCircuit (n := 4)
    let I : Finset (Fin 4) := {0, 1}
    let J : Finset (Fin 4) := ∅
    I ∩ J = ∅ ∧ (I.card : ℝ) ≤ (4 : ℝ) / 2 ∧ (J.card : ℝ) ≤ (4 : ℝ) / 2 ∧
      ¬ Convex.IsFace (vkfPolytope u)
        (convexHull ℝ ((u '' (I : Set (Fin 4))) ∪ ((-u) '' (J : Set (Fin 4))))) := by
  intro u I J
  refine ⟨by decide, by norm_num [show I.card = 2 by decide],
    by norm_num [show J.card = 0 by decide], fun hFace ↦ ?_⟩
  have hne : convexHull ℝ ((u '' (I : Set (Fin 4))) ∪ ((-u) '' (J : Set (Fin 4)))) ≠
      vkfPolytope u := fun hEq ↦ by
    have hmem : -u 0 ∈
        convexHull ℝ ((u '' (I : Set (Fin 4))) ∪ ((-u) '' (J : Set (Fin 4)))) :=
      hEq.symm ▸ vkfPolytope_def u ▸ subset_convexHull ℝ _ (.inr ⟨0, rfl⟩)
    have hz : (-u 0).1 2 = (1 : ℝ) / 4 := by simp [u, stdCircuit_apply]
    have hconv : Convex ℝ {x : ConvexBody.zeroSumSubspace 4 | x.1 2 ≤ 0} := by
      intro x hx y hy a b ha hb _
      change (a • x + b • y).1 2 ≤ 0
      simp only [Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hx' : x.1 2 ≤ 0 := hx
      have hy' : y.1 2 ≤ 0 := hy
      nlinarith
    have hhull : (-u 0).1 2 ≤ 0 := by
      have hsub : convexHull ℝ ((u '' (I : Set (Fin 4))) ∪ ((-u) '' (J : Set (Fin 4)))) ⊆
          {x : ConvexBody.zeroSumSubspace 4 | x.1 2 ≤ 0} := convexHull_min (by
        rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hi01 : i = 0 ∨ i = 1 := by simpa [I] using hi
          have hi2 : (2 : Fin 4) ≠ i := by rcases hi01 with rfl | rfl <;> decide
          simp [u, stdCircuit_apply, hi2]
        · simp [J] at hj) hconv
      exact hsub hmem
    linarith
  have hcond := (isFace_vkfPolytope_iff (by decide) (isCircuit_stdCircuit (by decide)) I J).mp
    ⟨hFace, hne⟩
  rcases hcond.2 with ⟨hlt, _⟩ | ⟨_, hJeq⟩
  · have : I.card = 2 := by decide
    omega
  · exact absurd (congrArg Finset.card hJeq) (by decide)

end Erratum5Prop8

/-! ### 6. Section 3 Corollary 11 (`bier_fans-3.tex:539`) and `IsEquiangularCircuit` witness -/

section Erratum6Cor11

private lemma inner_stdCircuit {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    ⟪stdCircuit i, stdCircuit j⟫ = (if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm ((stdCircuit j).1 _), stdCircuit_apply,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  have h2 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by simp
  have h3 : ∑ k : Fin n, (n : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0) = (n : ℝ)⁻¹ := by simp
  have h4 : ∑ _k : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn0]
  rw [h1, h2, h3, h4]; ring

/-- Non-vacuity witness for `IsEquiangularCircuit`: scaling `stdCircuit` by `√n` yields an
equiangular circuit in `ConvexBody.zeroSumSubspace n` for every `1 ≤ n`. -/
theorem isEquiangularCircuit_sqrt_smul_stdCircuit {n : ℕ} (hn : 1 ≤ n) :
    IsEquiangularCircuit (fun i : Fin n ↦ √(n : ℝ) • stdCircuit i) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  obtain ⟨_, hsurj, hker⟩ := isCircuit_iff.mp (isCircuit_stdCircuit hn)
  have hcomb (lam : Fin n → ℝ) :
      circuitCombination (fun i : Fin n ↦ √(n : ℝ) • stdCircuit i) lam =
        √(n : ℝ) • circuitCombination stdCircuit lam := by
    simp [circuitCombination_apply, Finset.smul_sum, smul_smul, mul_comm]
  refine isEquiangularCircuit_iff.mpr ⟨isCircuit_iff.mpr ⟨hn, fun x ↦ ?_, ?_⟩, fun i j ↦ ?_⟩
  · obtain ⟨lam, hlam⟩ := hsurj ((√(n : ℝ))⁻¹ • x)
    exact ⟨lam, by rw [hcomb, hlam, smul_smul, mul_inv_cancel₀ hs0, one_smul]⟩
  · ext lam
    rw [LinearMap.mem_ker, hcomb, smul_eq_zero, or_iff_right hs0, ← LinearMap.mem_ker, hker]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_stdCircuit hn i j,
      ← mul_assoc, Real.mul_self_sqrt hn0.le]
    split_ifs <;> simp [mul_sub, mul_inv_cancel₀ hn0.ne']

/-- **Discrepancy 6a** (`bier_fans-3.tex:484-541`): for an unnormalized circuit `u = stdCircuit`
on `Fin 3`, the literal Section 3 polar identities (`Δ° = ∇`, `∇° = Δ`, `Ω₃° = Δ ∩ ∇`),
Proposition 10 (`μ_{Ω₃°}(x) = 3 maxᵢ |λᵢ|`), and Corollary 11 (`Ω₃° = Conv(Δ ∩ ∇)`) all fail
(whereas Proposition 9 `μ_K = h_{K°}` holds unconditionally). -/
theorem refute_sec3_general_circuit_polar_identities :
    let u := stdCircuit (n := 3)
    let lam : Fin 3 → ℝ := ![1, -1, 0]
    IsCircuit u ∧
      ((-3 : ℝ) • u 0 ∈
          InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range u)) \
            convexHull ℝ (Set.range (-u)) ∧
        InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range u)) ≠
          convexHull ℝ (Set.range (-u))) ∧
      ((3 : ℝ) • u 0 ∈
          InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range (-u))) \
            convexHull ℝ (Set.range u) ∧
        InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range (-u))) ≠
          convexHull ℝ (Set.range u)) ∧
      ((u 0 - u 1) ∈
          InnerProductSpace.oneSidedPolar (vkfPolytope u) \
            (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u))) ∧
        InnerProductSpace.oneSidedPolar (vkfPolytope u) ≠
          convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u)) ∧
        InnerProductSpace.oneSidedPolar (vkfPolytope u) ≠
          convexHull ℝ (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u)))) ∧
      ((∑ i, lam i = 0) ∧ (u 0 - u 1 = ∑ i, lam i • u i) ∧
        gauge (InnerProductSpace.oneSidedPolar (vkfPolytope u)) (u 0 - u 1) ≠
          (3 : ℝ) * Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i ↦ |lam i|)) := by
  intro u lam
  have hu : IsCircuit u := isCircuit_stdCircuit (by decide)
  have hneg3_pol : (-3 : ℝ) • u 0 ∈
      InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range u)) := by
    rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨i, rfl⟩
    rw [real_inner_smul_right, inner_stdCircuit (by decide) i 0]
    fin_cases i <;> norm_num
  have hneg3_nmem : (-3 : ℝ) • u 0 ∉ convexHull ℝ (Set.range (-u)) := by
    have hconv : Convex ℝ {x : ConvexBody.zeroSumSubspace 3 | (-2 / 3 : ℝ) ≤ x.1 0} := by
      intro x hx y hy a b ha hb hab
      change (-2 / 3 : ℝ) ≤ (a • x + b • y).1 0
      simp only [Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hx' : (-2 / 3 : ℝ) ≤ x.1 0 := hx
      have hy' : (-2 / 3 : ℝ) ≤ y.1 0 := hy
      nlinarith
    have hsub : convexHull ℝ (Set.range (-u)) ⊆
        {x : ConvexBody.zeroSumSubspace 3 | (-2 / 3 : ℝ) ≤ x.1 0} := convexHull_min (by
      rintro _ ⟨j, rfl⟩
      change (-2 / 3 : ℝ) ≤ (-u j).1 0
      simp only [Submodule.coe_neg, PiLp.neg_apply, u, stdCircuit_apply]
      fin_cases j <;> norm_num) hconv
    intro hmem
    have hle : (-2 / 3 : ℝ) ≤ ((-3 : ℝ) • u 0).1 0 := hsub hmem
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, u, stdCircuit_apply, ite_true] at hle
    norm_num at hle
  have hpos3_pol : (3 : ℝ) • u 0 ∈
      InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range (-u))) := by
    rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨i, rfl⟩
    rw [Pi.neg_apply, inner_neg_left, real_inner_smul_right, inner_stdCircuit (by decide) i 0]
    fin_cases i <;> norm_num
  have hpos3_nmem : (3 : ℝ) • u 0 ∉ convexHull ℝ (Set.range u) := by
    have hconv : Convex ℝ {x : ConvexBody.zeroSumSubspace 3 | x.1 0 ≤ (2 / 3 : ℝ)} := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).1 0 ≤ (2 / 3 : ℝ)
      simp only [Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hx' : x.1 0 ≤ (2 / 3 : ℝ) := hx
      have hy' : y.1 0 ≤ (2 / 3 : ℝ) := hy
      nlinarith
    have hsub : convexHull ℝ (Set.range u) ⊆
        {x : ConvexBody.zeroSumSubspace 3 | x.1 0 ≤ (2 / 3 : ℝ)} := convexHull_min (by
      rintro _ ⟨i, rfl⟩
      change (u i).1 0 ≤ (2 / 3 : ℝ)
      simp only [u, stdCircuit_apply]
      fin_cases i <;> norm_num) hconv
    intro hmem
    have hle : ((3 : ℝ) • u 0).1 0 ≤ (2 / 3 : ℝ) := hsub hmem
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, u, stdCircuit_apply, ite_true] at hle
    norm_num at hle
  have hdiff_pol : (u 0 - u 1) ∈ InnerProductSpace.oneSidedPolar (vkfPolytope u) := by
    rw [vkfPolytope_def, InnerProductSpace.oneSidedPolar_convexHull,
      InnerProductSpace.mem_oneSidedPolar]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [inner_sub_right, inner_stdCircuit (by decide) i 0, inner_stdCircuit (by decide) i 1]
      fin_cases i <;> norm_num
    · rw [Pi.neg_apply, inner_neg_left, inner_sub_right, inner_stdCircuit (by decide) i 0,
        inner_stdCircuit (by decide) i 1]
      fin_cases i <;> norm_num
  have hsum : ∑ i, lam i = 0 := by simp [lam, Fin.sum_univ_three]
  have hrep : u 0 - u 1 = ∑ i, lam i • u i := by simp [lam, Fin.sum_univ_three, sub_eq_add_neg]
  have hdiff_nmem :
      (u 0 - u 1) ∉ convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u)) := by
    intro hmem
    obtain ⟨lam', hlam', hbd', hxeq⟩ := (mem_inter_convexHull_circuit_iff hu _).mp hmem
    have hker : lam - lam' ∈ LinearMap.ker (circuitCombination u) := by
      rw [LinearMap.mem_ker, circuitCombination_apply]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hrep, hxeq, sub_self]
    rw [(isCircuit_iff.mp hu).2.2, Submodule.mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hc_eq (i : Fin 3) : lam i - lam' i = c := by simpa using (congrFun hc i).symm
    have hc0 : c = 0 := by
      have h0 : ∑ i : Fin 3, (lam i - lam' i) = 3 * c := by simp [hc_eq]
      rw [Finset.sum_sub_distrib, hsum, hlam', sub_zero] at h0; linarith
    have h0_eq : lam' 0 = 1 := by have := hc_eq 0; simp [lam, hc0] at this; linarith
    have hle := hbd' 0; rw [h0_eq, abs_one] at hle; norm_num at hle
  have hgauge_le : gauge (InnerProductSpace.oneSidedPolar (vkfPolytope u)) (u 0 - u 1) ≤ 1 :=
    gauge_le_of_mem zero_le_one (by simpa using hdiff_pol)
  have hsup_ge : (1 : ℝ) ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i ↦ |lam i|) := by
    have h0 : |lam 0| ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i ↦ |lam i|) :=
      Finset.le_sup' (fun i ↦ |lam i|) (Finset.mem_univ 0)
    simpa [lam] using h0
  refine ⟨hu, ⟨⟨hneg3_pol, hneg3_nmem⟩, fun hEq ↦ hneg3_nmem (hEq ▸ hneg3_pol)⟩,
    ⟨⟨hpos3_pol, hpos3_nmem⟩, fun hEq ↦ hpos3_nmem (hEq ▸ hpos3_pol)⟩,
    ⟨⟨hdiff_pol, hdiff_nmem⟩, fun hEq ↦ hdiff_nmem (hEq ▸ hdiff_pol), fun hEq ↦ hdiff_nmem ?_⟩,
    hsum, hrep, by linarith⟩
  have hconv : Convex ℝ (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u))) :=
    (convex_convexHull ℝ (Set.range u)).inter (convex_convexHull ℝ (Set.range (-u)))
  rw [hconv.convexHull_eq] at hEq; exact hEq ▸ hdiff_pol

/-- **Discrepancy 6b** (Corollary 11, `bier_fans-3.tex:539`): the polar description in Corollary
11 omits the factor `1 / n` from Proposition 10: for `u = √3 • stdCircuit` on `Fin 3` and
`lam = ![1, -1, 0]`, `∑ lam = 0` and `∀ i, |lam i| ≤ 1`, yet `∑ lamᵢ uᵢ ∉ (vkfPolytope u)°`. -/
theorem refute_cor11_oneSidedPolar_bound_one :
    let u : Fin 3 → ConvexBody.zeroSumSubspace 3 := fun i ↦ √(3 : ℝ) • stdCircuit i
    let lam : Fin 3 → ℝ := ![1, -1, 0]
    IsEquiangularCircuit u ∧ (∑ i, lam i = 0) ∧ (∀ i, |lam i| ≤ 1) ∧
      (∑ i, lam i • u i) ∉ InnerProductSpace.oneSidedPolar (vkfPolytope u) := by
  intro u lam
  have hu : IsEquiangularCircuit u := isEquiangularCircuit_sqrt_smul_stdCircuit (by decide)
  have hsum : ∑ i, lam i = 0 := by simp [lam, Fin.sum_univ_three]
  have hbd : ∀ i, |lam i| ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [lam]
  refine ⟨hu, hsum, hbd, fun hmem ↦ ?_⟩
  obtain ⟨lam', hlam', hbd', hxeq⟩ := (mem_oneSidedPolar_vkfPolytope_iff hu _).mp hmem
  have hker : lam - lam' ∈ LinearMap.ker (circuitCombination u) := by
    rw [LinearMap.mem_ker, circuitCombination_apply]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hxeq, sub_self]
  rw [(isCircuit_iff.mp (isEquiangularCircuit_iff.mp hu).1).2.2,
    Submodule.mem_span_singleton] at hker
  obtain ⟨c, hc⟩ := hker
  have hc_eq (i : Fin 3) : lam i - lam' i = c := by simpa using (congrFun hc i).symm
  have hc0 : c = 0 := by
    have h0 : ∑ i : Fin 3, (lam i - lam' i) = 3 * c := by simp [hc_eq]
    rw [Finset.sum_sub_distrib, hsum, hlam', sub_zero] at h0; linarith
  have h0_eq : lam' 0 = 1 := by have := hc_eq 0; simp [lam, hc0] at this; linarith
  have hle := hbd' 0; rw [h0_eq, abs_one] at hle; norm_num at hle

end Erratum6Cor11

/-! ### 7. Section 4 Eq. (23) (`bier_fans-3.tex:614`) and Eq. (26) (`:660-662`) -/

section Erratum7KSubmodularAndThreshold

/-- Literal printed `$K$-submodular` predicate from Eq. (22)–(24)
(`bier_fans-3.tex:613-615`), where Eq. (23) has `j ∉ X` (`Xᶜ`) instead of `j ∉ Y`. -/
def LiteralPaperKSubmodular {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (f : bierVertices K → ℝ) : Prop :=
  (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsLambdaConfig K X c₁ c₂ →
    vertVal f (.inl c₁) + vertVal f (.inl c₂) + ∑ i ∈ X, vertVal f (.inl i) >
      ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j)) ∧
  (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsVConfig K X c₁ c₂ →
    vertVal f (.inr c₁) + vertVal f (.inr c₂) + ∑ j ∈ Xᶜ, vertVal f (.inr j) >
      ∑ i ∈ X, vertVal f (.inl i)) ∧
  (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsXConfig K X c₁ c₂ →
    vertVal f (.inl c₂) + vertVal f (.inr c₂) > 0)

theorem literalPaperKSubmodular_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (f : bierVertices K → ℝ) :
    LiteralPaperKSubmodular K f =
      ((∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsLambdaConfig K X c₁ c₂ →
        vertVal f (.inl c₁) + vertVal f (.inl c₂) + ∑ i ∈ X, vertVal f (.inl i) >
          ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j)) ∧
      (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsVConfig K X c₁ c₂ →
        vertVal f (.inr c₁) + vertVal f (.inr c₂) + ∑ j ∈ Xᶜ, vertVal f (.inr j) >
          ∑ i ∈ X, vertVal f (.inl i)) ∧
      (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsXConfig K X c₁ c₂ →
        vertVal f (.inl c₂) + vertVal f (.inr c₂) > 0)) := by
  rfl

/-- **Discrepancy 7a (necessity)** (`bier_fans-3.tex:614`): on `K = ⊥` (`Fin 3`), the weight vector
`f(0̄) = -1, f(1̄) = -1, f(2̄) = 3` gives a polytopal realization with `NormalFan(P_f) = Fan(K)`,
yet fails literal Eq. (23). -/
theorem refute_def_K_submodular_literal_not_necessary :
    ∃ (hK : IsProperComplex (⊥ : PreAbstractSimplicialComplex (Fin 3)))
      (f : bierVertices (⊥ : PreAbstractSimplicialComplex (Fin 3)) → ℝ)
      (hP : Convex.IsPolytope (Convex.PolyhedralFan.facetPolyhedron bierRayGen f))
      (hInt : (interior (Convex.PolyhedralFan.facetPolyhedron bierRayGen f)).Nonempty),
      hP.normalFan hInt = bierFan hK ∧
        ¬ LiteralPaperKSubmodular (⊥ : PreAbstractSimplicialComplex (Fin 3)) f := by
  let K : PreAbstractSimplicialComplex (Fin 3) := ⊥
  have hK : IsProperComplex K := isProperComplex_bot (by decide)
  let g : Fin 3 → ℝ := ![(-1 : ℝ), -1, 3]
  let f : bierVertices K → ℝ := fun v ↦ Sum.elim (fun _ ↦ (0 : ℝ)) g v.1
  have hinr (k : Fin 3) : vertVal f (.inr k) = g k :=
    (vertVal_of_mem f (mem_bierVertices_inr_singleton_compl (by decide) k
      (fun h ↦ by cases h))).trans rfl
  have hKs : IsKSubmodular K f := by
    rw [isKSubmodular_iff]
    refine ⟨fun X c₁ c₂ hL ↦ ?_, fun X c₁ c₂ hV ↦ ?_, fun X c₁ c₂ hX ↦ ?_⟩
    · rw [isLambdaConfig_iff] at hL; exact False.elim hL.2.2.2.2.1
    · rw [isVConfig_iff] at hV
      obtain rfl : X = ∅ := (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
        hV.2.2.2.1).elim id fun h ↦ False.elim h
      have htot : vertVal f (.inr c₁) + vertVal f (.inr c₂) +
          ∑ j ∈ (∅ ∪ {c₁, c₂} : Finset (Fin 3))ᶜ, vertVal f (.inr j) = ∑ j : Fin 3, g j := by
        rw [Finset.empty_union, hinr c₁, hinr c₂, Finset.sum_congr rfl fun j _ ↦ hinr j,
          ← Finset.sum_pair hV.1]
        exact Finset.sum_add_sum_compl {c₁, c₂} g
      rw [htot]; simp [g, Fin.sum_univ_three]; norm_num
    · rw [isXConfig_iff] at hX; exact False.elim hX.2.2.2.2.1
  obtain ⟨hP, hInt, hNF⟩ := (prop_wall_crossing (isComplete_bierFan hK)
    (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK) f).mpr
    ((satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f).mpr hKs)
  refine ⟨hK, f, hP, hInt, hNF, fun hLit ↦ ?_⟩
  have hV01 : IsVConfig K ∅ 0 1 :=
    isVConfig_iff.mpr ⟨by decide, by decide, by decide, by simp,
      fun h ↦ False.elim h, fun h ↦ False.elim h, fun h ↦ False.elim h⟩
  have hineq := (literalPaperKSubmodular_def K f ▸ hLit).2.1 hV01
  simp only [Finset.sum_empty, Finset.compl_empty] at hineq
  rw [hinr 0, hinr 1, Finset.sum_congr rfl fun j _ ↦ hinr j, Fin.sum_univ_three] at hineq
  norm_num [g] at hineq

/-- **Discrepancy 7a (sufficiency)** (`bier_fans-3.tex:614`): on `K = {{2}}` (`Fin 3`), the weight
`f(2) = 6, f(0̄) = 2, f(1̄) = 2, f(2̄) = -5` satisfies all literal printed inequalities
Eq. (22)–(24), yet fails `IsKSubmodular` and does not realize `bierFan hK` as
the normal fan of `facetPolyhedron bierRayGen f`. -/
theorem refute_def_K_submodular_literal_not_sufficient :
    ∃ (K : PreAbstractSimplicialComplex (Fin 3)) (hK : IsProperComplex K)
      (f : bierVertices K → ℝ), K.faces = {({2} : Finset (Fin 3))} ∧
      LiteralPaperKSubmodular K f ∧
      ¬ ∃ (hP : Convex.IsPolytope (Convex.PolyhedralFan.facetPolyhedron bierRayGen f))
          (hInt : (interior (Convex.PolyhedralFan.facetPolyhedron bierRayGen f)).Nonempty),
          hP.normalFan hInt = bierFan hK := by
  let K := singletonComplex (2 : Fin 3)
  have hK : IsProperComplex K := isProperComplex_singletonComplex (by decide) 2
  let g : Fin 3 → ℝ := ![(2 : ℝ), 2, -5]
  let f : bierVertices K → ℝ := fun v ↦ Sum.elim (fun _ ↦ (6 : ℝ)) g v.1
  have hinl2 : vertVal f (.inl 2) = 6 :=
    (vertVal_of_mem f (mem_bierVertices_inl_of_ideal
      (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
        (.inr (mem_singletonComplex_iff.mpr rfl))) (Finset.mem_singleton_self 2))).trans rfl
  have hinr (k : Fin 3) : vertVal f (.inr k) = g k := by
    refine (vertVal_of_mem f (mem_bierVertices_inr_singleton_compl (by decide) k fun hk ↦ ?_)).trans
      rfl
    exact absurd (congrArg Finset.card (mem_singletonComplex_iff.mp hk))
      (by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; decide)
  have hLit : LiteralPaperKSubmodular K f := by
    rw [literalPaperKSubmodular_def]
    refine ⟨fun X c₁ c₂ hL ↦ ?_, fun X c₁ c₂ hV ↦ ?_, fun X c₁ c₂ hX ↦ ?_⟩
    · rw [isLambdaConfig_iff] at hL
      have h1 := mem_singletonComplex_iff.mp hL.2.2.2.2.1
      have h2 := mem_singletonComplex_iff.mp hL.2.2.2.2.2.1
      rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hL.2.2.2.1 with rfl | hX2
      · change ({c₁} : Finset (Fin 3)) = {2} at h1
        change ({c₂} : Finset (Fin 3)) = {2} at h2
        exact absurd (Finset.singleton_injective (h1.trans h2.symm)) hL.1
      · have hXeq := mem_singletonComplex_iff.mp hX2
        rw [hXeq] at h1
        exact absurd (congrArg Finset.card h1) (by
          rw [Finset.card_insert_of_notMem (by simpa [hXeq] using hL.2.1), Finset.card_singleton]
          decide)
    · rw [isVConfig_iff] at hV
      rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hV.2.2.2.1 with rfl | hX2
      · have hc₁2 : c₁ ≠ 2 := fun e ↦ hV.2.2.2.2.1 (by simp [e, K, mem_singletonComplex_iff])
        have hc₂2 : c₂ ≠ 2 := fun e ↦ hV.2.2.2.2.2.1 (by simp [e, K, mem_singletonComplex_iff])
        simp only [Finset.compl_empty, Finset.sum_empty]
        rw [hinr c₁, hinr c₂, Finset.sum_congr rfl fun j _ ↦ hinr j, Fin.sum_univ_three]
        fin_cases c₁ <;> fin_cases c₂ <;> simp_all [g] <;> norm_num
      · rw [mem_singletonComplex_iff.mp hX2] at hV ⊢
        have hc₁2 : c₁ ≠ 2 := fun e ↦ hV.2.1 (by simp [e])
        have hc₂2 : c₂ ≠ 2 := fun e ↦ hV.2.2.1 (by simp [e])
        rw [Finset.sum_singleton, hinl2, hinr c₁, hinr c₂, Finset.sum_congr rfl fun j _ ↦ hinr j,
          show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide, Finset.sum_pair (by decide)]
        fin_cases c₁ <;> fin_cases c₂ <;> simp_all [g] <;> norm_num
    · rw [isXConfig_iff] at hX
      rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hX.2.2.2.1 with rfl | hX2
      · have hc₂ : c₂ = 2 := by
          have := mem_singletonComplex_iff.mp hX.2.2.2.2.1
          change ({c₂} : Finset (Fin 3)) = {2} at this
          exact Finset.singleton_injective this
        rw [hc₂, hinl2, hinr 2]; norm_num [g]
      · rw [mem_singletonComplex_iff.mp hX2] at hX
        exact absurd (congrArg Finset.card (mem_singletonComplex_iff.mp hX.2.2.2.2.1)) (by
          rw [Finset.card_insert_of_notMem hX.2.2.1, Finset.card_singleton]; decide)
  refine ⟨K, hK, f, rfl, hLit, fun hPoly ↦ ?_⟩
  have hKs := (satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f).mp
    ((prop_wall_crossing (isComplete_bierFan hK) (isSimplicial_bierFan hK)
      (hasRayGenerators_bierFan hK) f).mp hPoly)
  have hV01 : IsVConfig K ∅ 0 1 := isVConfig_iff.mpr ⟨by decide, by decide, by decide, by simp,
    fun h ↦ absurd (mem_singletonComplex_iff.mp h) (by decide),
    fun h ↦ absurd (mem_singletonComplex_iff.mp h) (by decide),
    fun h ↦ absurd (congrArg Finset.card (mem_singletonComplex_iff.mp h)) (by decide)⟩
  have hineq := (isKSubmodular_iff.mp hKs).2.1 hV01
  simp only [Finset.empty_union, Finset.sum_empty] at hineq
  have hcompl : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  rw [hcompl, Finset.sum_singleton, hinr 0, hinr 1, hinr 2] at hineq
  norm_num [g] at hineq

/-- **Discrepancy 7b** (Corollary 19, Eq. (26), `bier_fans-3.tex:660-662`): for
`L = ![1/2, 1/4, 1/4]`, `ν = 1 / 10`, and `Y = {1, 2} ∉ T_{μ_L < ν}`, the literal printed
inequality `ν μ_L(Y) > (1 - ν) μ_L(Yᶜ)` fails (the coefficients `ν` and `1 - ν` are swapped). -/
theorem refute_cor19_literal_both :
    let L : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let nu : ℝ := 1 / 10
    let Y : Finset (Fin 3) := {1, 2}
    (∀ i, 0 < L i) ∧ (∑ i, L i = 1) ∧ 0 < nu ∧ nu < 1 ∧
      (∀ I : Finset (Fin 3), ∑ i ∈ I, L i ≠ nu) ∧
      Y ∉ thresholdComplex L (fun i ↦ by fin_cases i <;> norm_num [L]) nu ∧
      ¬ (nu * ∑ j ∈ Y, L j > (1 - nu) * ∑ j ∈ Yᶜ, L j) := by
  intro L nu Y
  have hL : ∀ i, 0 < L i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hsum : ∑ i, L i = 1 := by simp [L, Fin.sum_univ_three]; norm_num
  have hgen : ∀ I : Finset (Fin 3), ∑ i ∈ I, L i ≠ nu := by
    intro I hEq
    have hmul : 20 * ∑ i ∈ I, L i = 20 * nu := congrArg (20 * ·) hEq
    have hdiv : ∃ k : ℕ, 20 * ∑ i ∈ I, L i = (5 * k : ℝ) := by
      have hexp : ∑ i ∈ I, L i =
          (if (0 : Fin 3) ∈ I then L 0 else 0) + (if (1 : Fin 3) ∈ I then L 1 else 0) +
          (if (2 : Fin 3) ∈ I then L 2 else 0) := by
        rw [show I = Finset.univ.filter (· ∈ I) by ext; simp, Finset.sum_filter,
          Fin.sum_univ_three]
        simp [add_assoc]
      rw [hexp]
      by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
        by_cases h2 : (2 : Fin 3) ∈ I
      · exact ⟨4, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨3, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨3, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨2, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨2, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨1, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨1, by simp [h0, h1, h2, L]; norm_num⟩
      · exact ⟨0, by simp [h0, h1, h2]⟩
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at hmul
    dsimp [nu] at hmul
    norm_num at hmul
    have hk_nat : 5 * k = 2 := by exact_mod_cast hmul
    omega
  refine ⟨hL, hsum, by norm_num [nu], by norm_num [nu], hgen, fun hmem ↦ ?_, fun hlt ↦ ?_⟩
  · have hlt := (mem_thresholdComplex_iff.mp hmem).2
    have hY : ∑ i ∈ Y, L i = 1 / 2 := by
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; norm_num [L]
    dsimp [nu] at hlt; linarith
  · have hY : ∑ j ∈ Y, L j = 1 / 2 := by
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; norm_num [L]
    have hYc : ∑ j ∈ Yᶜ, L j = 1 / 2 := by
      rw [show Yᶜ = ({0} : Finset (Fin 3)) by decide, Finset.sum_singleton]; norm_num [L]
    dsimp [nu] at hlt; linarith

end Erratum7KSubmodularAndThreshold

end Papers.arxiv_2108_00618
