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

public import Papers.arxiv_2112_04989.TwistedLRS

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Subgroup Completions and the General Lifting Construction

Formalization of the finite-field subgroup completion at the end of Section 7.1 (`sec:non-hom`,
lines 1394–1415) and the general lifting construction in Section 7.2 ("Lifting construction",
`sec:non-hom2`, lines 1416–1455) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under
standard Lean axioms. The trace $(m - 1)$-club instantiation concluding Section 7.2 continues in
`ClubConstruction.lean`.

## Main declarations

* `exists_extendedTwistedLRSCode_minFac`, `exists_extendedTwistedLRSCode_gf25` (Section 7.1,
  subgroup completion of twisted linearized Reed–Solomon codes of order $t = (q - 1)/r$ where $r$
  is the smallest prime dividing $q - 1$, yielding one-weight MSRD codes with strict intermediate
  block count $q + 1 < t + z < q^m + 1$, instantiated on $\mathbb{F}_{25}/\mathbb{F}_5$).
* `liftingMaxWeight`, `liftingComplementCount`, `liftingInternalDeficit`, `liftingMinDist`,
  `liftingBlockCount`, `liftingBlockLengths`, `liftingSystem`, `antitone_liftingBlockLengths`,
  `finrank_liftingSystem`, `one_le_liftingBlockLengths`, `multiLinearSetWeight_liftingSystem`,
  `sum_liftingBlockLengths`, `isSumRankSystem_liftingSystem`, `liftingSystem_code_isOneWeight`
  (Section 7.2: the general lifting $\mathcal{M}(\mathcal{U})$ and Corollary `cor:costantMLU`).

## Source correspondence

* `main.tex` (Section 7.1 lines 1394–1415: subgroup completion
  corollary; Section 7.2 / `sec:non-hom2` lines 1416–1455: definition of $\mathcal{M}(\mathcal{U})$
  and Corollary `cor:costantMLU`).
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Function Matrix
open scoped LinearAlgebra.Projectivization Polynomial

/-! ### 1. Finite-field subgroup completions of twisted LRS codes (Section 7.1) -/

section ExtendedTwistedLRSFinite

private theorem frobenius_fixed_mem_range_algebraMap {F E : Type*}
    [Field F] [Fintype F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (x : E) (hx : FiniteField.frobeniusAlgEquivOfAlgebraic F E x = x) :
    x ∈ (algebraMap F E).range := by
  classical
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  let P : E[X] := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hdeg : P.natDegree = Fintype.card F := Polynomial.natDegree_X_pow_sub_X hq1
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  let S : Finset E := Finset.univ.image (algebraMap F E)
  have hS_sub : S ⊆ P.roots.toFinset := fun y hy ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
    rw [FiniteField.pow_card, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ S.card := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = Fintype.card F := hdeg
      _ = S.card := (Finset.card_image_of_injective _ (algebraMap F E).injective).symm.trans
          (by simp [S])
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_le
  have hx_pow : x ^ Fintype.card F = x := hx
  have hx_mem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, hx_pow]
  rw [← hS_eq] at hx_mem
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_mem
  exact ⟨a, ha⟩

/-- Over finite fields $\mathbb{F}_{q^m}/\mathbb{F}_q$ with $q \ge 3$ and $m \ge 2$, let $r$ be the
smallest prime dividing $q - 1$, $t = (q - 1)/r$, and
$z = q^m + 1 - t (q^m - 1)/(q - 1)$. Completing a $t$-block twisted linearized Reed–Solomon system
associated with the unique order-$t$ subgroup of $\mathbb{F}_q^\times$ yields a sum-rank
nondegenerate one-weight MSRD $[\mathbf{n}, 2, m t + z - 1]_{q^m/q}$ code whose block count
satisfies $q + 1 < t + z < q^m + 1$. -/
theorem exists_extendedTwistedLRSCode_minFac {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hq3 : 3 ≤ Fintype.card F) (hm2 : 2 ≤ Module.finrank F E) :
    let q := Fintype.card F
    let m := Module.finrank F E
    let r := (q - 1).minFac
    let t := (q - 1) / r
    let z := q ^ m + 1 - t * ((q ^ m - 1) / (q - 1))
    let n : Fin (t + z) → ℕ := Fin.append (fun _ : Fin t ↦ m) (fun _ : Fin z ↦ 1)
    q + 1 < t + z ∧ t + z < q ^ m + 1 ∧
      ∃ (a : Fin t → E) (η : E) (v : Fin z → (Fin 2 → E))
        (C : Submodule E (VecSumRank E n)),
        (∀ i, a i ≠ 0) ∧
        Function.Injective (fun i : Fin t ↦ Algebra.norm F (a i)) ∧
        η ≠ 0 ∧
        (∀ j, v j ≠ 0) ∧
        IsSumRankSystem F E n 2 (m * t + z - 1)
          (extendedTwistedLRSSystem (FiniteField.frobeniusAlgEquivOfAlgebraic F E) a η v) ∧
        IsVecSumRankNondegenerate F C ∧
        Module.finrank E C = 2 ∧
        vecCodeMinDist F C = m * t + z - 1 ∧
        IsOneWeight F C (m * t + z - 1) ∧
        IsMSRD F C := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  set q := Fintype.card F
  set m := Module.finrank F E
  set r := (q - 1).minFac
  set t := (q - 1) / r
  set Q := (q ^ m - 1) / (q - 1)
  set z := q ^ m + 1 - t * Q
  set n : Fin (t + z) → ℕ := Fin.append (fun _ : Fin t ↦ m) (fun _ : Fin z ↦ 1)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ q - 1 := Nat.minFac_dvd (q - 1)
  have hr_gt1 : 1 < r := hr_prime.one_lt
  have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_prime.pos
  have ht_lt : t < q - 1 := Nat.div_lt_self (by omega) hr_gt1
  let Gsub : Subgroup Fˣ := (powMonoidHom r : Fˣ →* Fˣ).range
  have hcard_units : Nat.card Fˣ = q - 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hcard_G : Nat.card Gsub = t := by
    rw [IsCyclic.card_powMonoidHom_range, hcard_units, Nat.gcd_eq_right hr_dvd]
  have hG_ne_top : Gsub ≠ ⊤ := fun htop ↦ by
    have h1 := hcard_G; rw [htop, Subgroup.card_top, hcard_units] at h1; omega
  have hex_out : ∃ g₀ : Fˣ, g₀ ∉ Gsub := by
    by_contra! hall; exact hG_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨g₀, hg₀_out⟩ := hex_out
  let eG : Fin t ≃ Gsub :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard_G)).symm
  have hsurj_norm : Function.Surjective (Units.map (Algebra.norm F (S := E))) :=
    FiniteField.unitsMap_norm_surjective F E
  let u : Fin t → Eˣ := fun i ↦ Classical.choose (hsurj_norm (eG i).1)
  have hu_norm : ∀ i : Fin t, Units.map (Algebra.norm F (S := E)) (u i) = (eG i).1 :=
    fun i ↦ Classical.choose_spec (hsurj_norm (eG i).1)
  let a : Fin t → E := fun i ↦ (u i : E)
  have ha0 : ∀ i : Fin t, a i ≠ 0 := fun i ↦ (u i).ne_zero
  have ha_val : ∀ i : Fin t, Algebra.norm F (a i) = (((eG i).1 : Fˣ) : F) := fun i ↦
    congrArg Units.val (hu_norm i)
  have ha_inj : Function.Injective (fun i : Fin t ↦ Algebra.norm F (a i)) := fun i j hij ↦ by
    dsimp only at hij; rw [ha_val i, ha_val j] at hij
    exact eG.injective (Subtype.ext (Units.ext hij))
  obtain ⟨ηu, hηu⟩ := hsurj_norm g₀
  let η : E := (ηu : E)
  have hη0 : η ≠ 0 := ηu.ne_zero
  have hnorm_le : normSubgroup F a ha0 ≤ Gsub := by
    rw [normSubgroup_def, Subgroup.closure_le]
    rintro x ⟨i, rfl⟩
    have hx : Units.map (Algebra.norm F) (Units.mk0 (a i) (ha0 i)) = (eG i).1 :=
      Units.ext (ha_val i)
    dsimp only; rw [hx]; exact (eG i).2
  have hη_out : Algebra.norm F η ∉ (((↑) : Fˣ → F) '' (normSubgroup F a ha0 : Set Fˣ)) := by
    rintro ⟨w, hw_mem, hw_eq⟩
    have hwg : w = g₀ := Units.ext (hw_eq.trans (congrArg Units.val hηu))
    exact hg₀_out (hwg ▸ hnorm_le hw_mem)
  let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hσ_fix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range :=
    frobenius_fixed_mem_range_algebraMap
  set U := twistedLRSSystem σ a η
  have hscU : IsScatteredMultiLinearSet E U :=
    isScatteredMultiLinearSet_twistedLRSSystem σ hσ_fix ha0 ha_inj hη_out
  obtain ⟨hpw, hsc_each⟩ :=
    (isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered U).mp hscU
  have hcard_each : ∀ i : Fin t, (Projectivization.linearSet E (U i)).ncard = Q := fun i ↦ by
    have hdim_i : Module.finrank F (U i) = m :=
      LinearMap.finrank_range_of_inj (twistedLRSSubspaceMap_injective σ η (ha0 i))
    have h1 := (linearSet_scattered_iff_card_eq_div (U i)).mp (hsc_each i)
    rwa [hdim_i] at h1
  have hcard_LU : (multiLinearSet E U).ncard = t * Q := by
    rw [(ncard_multiLinearSet_eq_sum_iff_pairwiseDisjoint U).mpr hpw]; simp [hcard_each]
  have hcard_E : Fintype.card E = q ^ m := Module.card_eq_pow_finrank
  have huniv_card : (Set.univ : Set (ℙ E (Fin 2 → E))).ncard = q ^ m + 1 := by
    rw [Projectivization.ncard_univ_eq_qSum (K := E) (V := Fin 2 → E),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.card_eq_fintype_card, hcard_E,
      Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
  have hLU_le : (multiLinearSet E U).ncard ≤ q ^ m + 1 := by
    rw [← huniv_card]; exact Set.ncard_le_ncard (Set.subset_univ _)
  have hcard_compl : ((multiLinearSet E U)ᶜ).ncard = z := by
    have hadd := Set.ncard_add_ncard_compl (multiLinearSet E U)
    rw [← Set.ncard_univ, huniv_card, hcard_LU] at hadd; dsimp only [z]; omega
  let eCompl : Fin z ≃ ↥((multiLinearSet E U)ᶜ) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
      ((Nat.card_coe_set_eq _).trans hcard_compl))).symm
  let v : Fin z → (Fin 2 → E) := fun j ↦ (eCompl j).1.rep
  have hv0 : ∀ j : Fin z, v j ≠ 0 := fun j ↦ (eCompl j).1.rep_ne_zero
  have hv_mk : ∀ j : Fin z, Projectivization.mk E (v j) (hv0 j) = (eCompl j).1 :=
    fun j ↦ (eCompl j).1.mk_rep
  have hv_inj : Function.Injective (fun j : Fin z ↦ Projectivization.mk E (v j) (hv0 j)) := by
    intro i j hij; dsimp only at hij; rw [hv_mk i, hv_mk j] at hij
    exact eCompl.injective (Subtype.ext hij)
  have hv_range : Set.range (fun j : Fin z ↦ Projectivization.mk E (v j) (hv0 j)) =
      (multiLinearSet E U)ᶜ := by
    ext P; simp only [Set.mem_range, hv_mk]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eCompl j).2, fun hP ↦ ⟨eCompl.symm ⟨P, hP⟩, by simp⟩⟩
  have hQ_eq : Q = Projectivization.qSum q m := pow_sub_one_div_eq_qSum (by omega) m
  have hQ_ge : q + 1 ≤ Q := by
    have h2 : Projectivization.qSum q 2 ≤ Projectivization.qSum q m :=
      (Projectivization.qSum_strictMono (by omega)).monotone hm2
    rw [Projectivization.qSum_succ, Projectivization.qSum_one, pow_one] at h2
    rw [hQ_eq]; omega
  have hmul_q1 : (q - 1) * Q = q ^ m - 1 := by
    rw [hQ_eq]; exact Projectivization.mul_sub_one_qSum q m (by omega)
  have hlt_right : t + z < q ^ m + 1 := by
    have htQ : t * 4 ≤ t * Q := Nat.mul_le_mul_left t (by omega)
    have htQ_le : t * Q ≤ q ^ m + 1 := hcard_LU ▸ hLU_le
    omega
  have hlt_left : q + 1 < t + z := by
    have htQ_le : t * Q ≤ q ^ m + 1 := hcard_LU ▸ hLU_le
    have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hdiff : ((q - 1) - t) * 4 ≤ ((q - 1) - t) * Q :=
      Nat.mul_le_mul_left ((q - 1) - t) (by omega)
    have hsub_mul : ((q - 1) - t) * Q = (q - 1) * Q - t * Q := Nat.sub_mul (q - 1) t Q
    omega
  obtain ⟨_, _, _, hsys⟩ := isSumRankSystem_extendedTwistedLRSSystem σ hσ_fix rfl ha0 ha_inj
    hη_out hv0 hv_inj hv_range
  let b := chooseSystemBases ((isSumRankSystem_def _).mp hsys).2.1
  let C := codeOfSystemBasis (extendedTwistedLRSSystem σ a η v) b
  obtain ⟨hnd, hdimC, hminC, h1w, hmsrd⟩ :=
    extendedTwistedLRSSystem_code_isOneWeight_and_isMSRD σ hσ_fix rfl ha0 ha_inj hη_out hv0
      hv_inj hv_range b (AreSumRankEquivalent.refl C)
  exact ⟨hlt_left, hlt_right, a, η, v, C, ha0, ha_inj, hη0, hv0, hsys, hnd, hdimC, hminC, h1w,
    hmsrd⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over $\mathbb{F}_{25}/\mathbb{F}_5$ ($q = 5$, $m = 2$, $r = 2$, $t = 2$, $z = 14$), completing
a $2$-block twisted linearized Reed–Solomon system yields a $16$-block sum-rank nondegenerate
one-weight MSRD $[\mathbf{n}, 2, 17]_{25/5}$ code with $6 < 16 < 26$. -/
theorem exists_extendedTwistedLRSCode_gf25 :
    let n : Fin 16 → ℕ := Fin.append (fun _ : Fin 2 ↦ 2) (fun _ : Fin 14 ↦ 1)
    6 < 16 ∧ 16 < 26 ∧
      ∃ C : Submodule (GaloisField 5 2) (VecSumRank (GaloisField 5 2) n),
        IsVecSumRankNondegenerate (ZMod 5) C ∧
        Module.finrank (GaloisField 5 2) C = 2 ∧
        vecCodeMinDist (ZMod 5) C = 17 ∧
        IsOneWeight (ZMod 5) C 17 ∧
        IsMSRD (ZMod 5) C := by
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hfin : Module.finrank (ZMod 5) (GaloisField 5 2) = 2 := GaloisField.finrank 5 (by decide)
  have h := exists_extendedTwistedLRSCode_minFac (F := ZMod 5) (E := GaloisField 5 2)
    (by rw [hcard]; decide) (by rw [hfin])
  dsimp only at h
  have hminFac : (Fintype.card (ZMod 5) - 1).minFac = 2 := by rw [hcard]; decide
  have ht : (Fintype.card (ZMod 5) - 1) / (Fintype.card (ZMod 5) - 1).minFac = 2 := by
    rw [hminFac, hcard]
  have hz : Fintype.card (ZMod 5) ^ Module.finrank (ZMod 5) (GaloisField 5 2) + 1 -
      (Fintype.card (ZMod 5) - 1) / (Fintype.card (ZMod 5) - 1).minFac *
        ((Fintype.card (ZMod 5) ^ Module.finrank (ZMod 5) (GaloisField 5 2) - 1) /
          (Fintype.card (ZMod 5) - 1)) = 14 := by
    rw [ht, hcard, hfin]; decide
  obtain ⟨_, _, _, _, _, C, _, _, _, _, _, hnd, hdimC, hminC, h1w, hmsrd⟩ := h
  revert C hnd hdimC hminC h1w hmsrd
  rw [hz, ht, hfin]
  intro C hnd hdimC hminC h1w hmsrd
  exact ⟨by decide, by decide, C, hnd, hdimC, hminC, h1w, hmsrd⟩

end ExtendedTwistedLRSFinite

/-! ### 2. The general lifting construction $\mathcal{M}(\mathcal{U})$ (Section 7.2) -/

section LiftingConstruction

/-- Maximum multi-linear set weight $M = \max_{P \in \mathrm{PG}(k - 1, E)} w_{L_{\mathcal{U}}}(P)$
associated with a tuple $\mathcal{U} = (\mathcal{U}_1, \dots, \mathcal{U}_s)$ of $F$-subspaces of
$E^k$. -/
noncomputable def liftingMaxWeight (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {s k : ℕ} (U : (i : Fin s) → Submodule F (Fin k → E)) : ℕ :=
  sSup (Set.range (multiLinearSetWeight E U))

/-- Number $z = q^m + 1 - |L_{\mathcal{U}}|$ of complement points outside $L_{\mathcal{U}}$. -/
noncomputable def liftingComplementCount (E : Type*) [Field E] {F : Type*} [Field F] [Fintype F]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : ℕ :=
  Fintype.card F ^ Module.finrank F E + 1 - (multiLinearSet E U).ncard

/-- Unfolding lemma for `liftingComplementCount`. -/
theorem liftingComplementCount_def {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    liftingComplementCount E U =
      Fintype.card F ^ Module.finrank F E + 1 - (multiLinearSet E U).ncard := rfl

/-- Internal weight deficit $\ell = \sum_{P \in L_{\mathcal{U}}} (M - w_{L_{\mathcal{U}}}(P))$. -/
noncomputable def liftingInternalDeficit (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : ℕ :=
  ∑ᶠ P ∈ multiLinearSet E U, (liftingMaxWeight E U - multiLinearSetWeight E U P)

/-- Unfolding lemma for `liftingInternalDeficit`. -/
theorem liftingInternalDeficit_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    liftingInternalDeficit E U =
      ∑ᶠ P ∈ multiLinearSet E U, (liftingMaxWeight E U - multiLinearSetWeight E U P) := rfl

/-- Target minimum sum-rank distance $d = (\sum_{i=1}^s n_i) + z M + \ell - M$. -/
noncomputable def liftingMinDist (E : Type*) [Field E] {F : Type*} [Field F] [Fintype F]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : ℕ :=
  (∑ i : Fin s, Module.finrank F (U i)) +
    liftingComplementCount E U * liftingMaxWeight E U +
    liftingInternalDeficit E U - liftingMaxWeight E U

/-- Every point of $\mathrm{PG}(1, E)$ has weight at most `liftingMaxWeight E U`. -/
theorem multiLinearSetWeight_le_liftingMaxWeight {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E))
    (P : ℙ E (Fin 2 → E)) : multiLinearSetWeight E U P ≤ liftingMaxWeight E U := by
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  refine le_csSup ⟨s * Module.finrank F (Fin 2 → E), ?_⟩ ⟨P, rfl⟩
  rintro _ ⟨Q, rfl⟩; rw [multiLinearSetWeight_def]
  calc ∑ i : Fin s, Projectivization.linearSetWeight E (U i) Q
      ≤ ∑ i : Fin s, Module.finrank F (Fin 2 → E) :=
        Finset.sum_le_sum fun i _ ↦ (Projectivization.linearSetWeight_le_finrank_submodule
          (U i) Q).trans (Submodule.finrank_le (U i))
    _ = s * Module.finrank F (Fin 2 → E) := by simp

/-- Over a finite extension field $E$, `liftingMaxWeight E U` is attained on $\mathrm{PG}(1, E)$. -/
theorem exists_multiLinearSetWeight_eq_liftingMaxWeight {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    ∃ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U P = liftingMaxWeight E U := by
  let P₀ : ℙ E (Fin 2 → E) := Projectivization.mk E ![1, 0] (by simp)
  have hne : (Set.range (multiLinearSetWeight E U)).Nonempty := ⟨_, ⟨P₀, rfl⟩⟩
  exact Nat.sSup_mem hne (Set.finite_range _).bddAbove

/-- If some $\mathcal{U}_i$ has positive $F$-dimension, then
$1 \le \mathrm{liftingMaxWeight}\,E\,\mathcal{U}$. -/
theorem one_le_liftingMaxWeight_of_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {s : ℕ} {U : (i : Fin s) → Submodule F (Fin 2 → E)} {i₀ : Fin s}
    (hi₀ : 1 ≤ Module.finrank F (U i₀)) : 1 ≤ liftingMaxWeight E U := by
  have hne_bot : U i₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hi₀; omega
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let P := Projectivization.mk E v hv0
  have hmem : P ∈ multiLinearSet E U := mem_multiLinearSet_iff.mpr ⟨i₀, ⟨v, hvU, hv0, rfl⟩⟩
  have hpos : 1 ≤ multiLinearSetWeight E U P :=
    (multiLinearSetWeight_pos_iff_mem_multiLinearSet U P).mpr hmem
  exact hpos.trans (multiLinearSetWeight_le_liftingMaxWeight U P)

/-- Each $1$-dimensional $E$-line `P.submodule` has $F$-dimension $[E : F]$. -/
theorem finrank_restrictScalars_point_submodule {F E : Type*}
    [Field F] [Field E] [Algebra F E] (P : ℙ E (Fin 2 → E)) :
    Module.finrank F (P.submodule.restrictScalars F) = Module.finrank F E := by
  have h := Module.finrank_mul_finrank F E P.submodule
  rw [P.finrank_submodule, mul_one] at h; exact h.symm

/-- Canonical $r$-dimensional $F$-subspace ($r \le [E : F]$) inside the $1$-dimensional $E$-line
`P.submodule`. -/
noncomputable def pointPartialSubspace (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (P : ℙ E (Fin 2 → E)) {r : ℕ} (hr : r ≤ Module.finrank F E) :
    Submodule F (Fin 2 → E) :=
  let b := Module.finBasis F (P.submodule.restrictScalars F)
  let hr' : r ≤ Module.finrank F (P.submodule.restrictScalars F) :=
    hr.trans_eq (finrank_restrictScalars_point_submodule P).symm
  Submodule.span F (Set.range fun j : Fin r ↦ (b (Fin.castLE hr' j) : Fin 2 → E))

private theorem pointPartialSubspace_le {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (P : ℙ E (Fin 2 → E)) {r : ℕ} (hr : r ≤ Module.finrank F E) :
    pointPartialSubspace F P hr ≤ P.submodule.restrictScalars F := by
  rw [pointPartialSubspace, Submodule.span_le]
  rintro _ ⟨j, rfl⟩; exact (Module.finBasis F (P.submodule.restrictScalars F) _).2

private theorem finrank_pointPartialSubspace {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (P : ℙ E (Fin 2 → E)) {r : ℕ} (hr : r ≤ Module.finrank F E) :
    Module.finrank F (pointPartialSubspace F P hr) = r := by
  set b := Module.finBasis F (P.submodule.restrictScalars F)
  set hr' : r ≤ Module.finrank F (P.submodule.restrictScalars F) :=
    hr.trans_eq (finrank_restrictScalars_point_submodule P).symm
  have hli : LinearIndependent F (fun j : Fin r ↦ (b (Fin.castLE hr' j) : Fin 2 → E)) :=
    (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)).comp
      (Fin.castLE hr') (Fin.castLE_injective hr')
  have heq : pointPartialSubspace F P hr =
      Submodule.span F (Set.range fun j : Fin r ↦ (b (Fin.castLE hr' j) : Fin 2 → E)) := rfl
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

private theorem linearSetWeight_pointPartialSubspace_self {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (P : ℙ E (Fin 2 → E)) {r : ℕ} (hr : r ≤ Module.finrank F E) :
    Projectivization.linearSetWeight E (pointPartialSubspace F P hr) P = r := by
  rw [Projectivization.linearSetWeight_def, inf_of_le_right (pointPartialSubspace_le P hr),
    finrank_pointPartialSubspace P hr]

private theorem linearSetWeight_pointPartialSubspace_of_ne {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {P Q : ℙ E (Fin 2 → E)} (hPQ : P ≠ Q) {r : ℕ} (hr : r ≤ Module.finrank F E) :
    Projectivization.linearSetWeight E (pointPartialSubspace F P hr) Q = 0 := by
  rw [Projectivization.linearSetWeight_def]
  have hbot : Q.submodule.restrictScalars F ⊓ pointPartialSubspace F P hr = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hxQ : x ∈ Q.submodule := hx.1
    have hxP : x ∈ P.submodule := pointPartialSubspace_le P hr hx.2
    by_contra hx0
    have hspQ : Submodule.span E {x} = Q.submodule :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxQ))
        ((finrank_span_singleton hx0).trans Q.finrank_submodule.symm)
    have hspP : Submodule.span E {x} = P.submodule :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxP))
        ((finrank_span_singleton hx0).trans P.finrank_submodule.symm)
    exact hPQ (Projectivization.submodule_injective (hspP.symm.trans hspQ))
  rw [hbot, finrank_bot]

/-- Auxiliary index type parameterizing the full-line copies and partial-line subspaces adjoined in
the lifting $\mathcal{M}(\mathcal{U})$. -/
abbrev LiftingAuxIdx (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : Type _ :=
  let M := liftingMaxWeight E U
  let m := Module.finrank F E
  (Σ P : ℙ E (Fin 2 → E), Fin ((M - multiLinearSetWeight E U P) / m)) ⊕
    { P : ℙ E (Fin 2 → E) // 0 < (M - multiLinearSetWeight E U P) % m }

/-- Unordered index type `Fin s ⊕ LiftingAuxIdx E U` of all blocks in $\mathcal{M}(\mathcal{U})$
prior to sorting by decreasing dimension. -/
abbrev LiftingRawIdx (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : Type _ :=
  Fin s ⊕ LiftingAuxIdx E U

/-- Unordered family of subspaces indexed by `LiftingRawIdx E U`. -/
noncomputable def liftingRawSubspace (E : Type*) [Field E] {F : Type*} [Field F]
    [Algebra F E] [FiniteDimensional F E] {s : ℕ}
    (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    LiftingRawIdx E U → Submodule F (Fin 2 → E)
  | Sum.inl i => U i
  | Sum.inr (Sum.inl ⟨P, _⟩) => pointPartialSubspace F P le_rfl
  | Sum.inr (Sum.inr ⟨P, _⟩) =>
      pointPartialSubspace F P
        (Nat.mod_lt (liftingMaxWeight E U - multiLinearSetWeight E U P)
          (Module.finrank_pos (R := F) (M := E))).le

/-- $F$-dimension of each block in `liftingRawSubspace E U`. -/
noncomputable def liftingRawDim (E : Type*) [Field E] {F : Type*} [Field F]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    LiftingRawIdx E U → ℕ
  | Sum.inl i => Module.finrank F (U i)
  | Sum.inr (Sum.inl _) => Module.finrank F E
  | Sum.inr (Sum.inr ⟨P, _⟩) =>
      (liftingMaxWeight E U - multiLinearSetWeight E U P) % Module.finrank F E

@[simp] theorem liftingRawDim_inl {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) (i : Fin s) :
    liftingRawDim E U (Sum.inl i) = Module.finrank F (U i) := rfl

@[simp] theorem liftingRawDim_inr_inr {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E))
    (x : { P : ℙ E (Fin 2 → E) //
      0 < (liftingMaxWeight E U - multiLinearSetWeight E U P) % Module.finrank F E }) :
    liftingRawDim E U (Sum.inr (Sum.inr x)) =
      (liftingMaxWeight E U - multiLinearSetWeight E U x.1) % Module.finrank F E := rfl

private theorem liftingRawSubspace_inl {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) (i : Fin s) :
    liftingRawSubspace E U (Sum.inl i) = U i := rfl

private theorem liftingRawSubspace_inr_inl {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E))
    (x : Σ P : ℙ E (Fin 2 → E),
      Fin ((liftingMaxWeight E U - multiLinearSetWeight E U P) / Module.finrank F E)) :
    liftingRawSubspace E U (Sum.inr (Sum.inl x)) = pointPartialSubspace F x.1 le_rfl := rfl

private theorem liftingRawSubspace_inr_inr {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E))
    (x : { P : ℙ E (Fin 2 → E) //
      0 < (liftingMaxWeight E U - multiLinearSetWeight E U P) % Module.finrank F E }) :
    liftingRawSubspace E U (Sum.inr (Sum.inr x)) =
      pointPartialSubspace F x.1
        (Nat.mod_lt (liftingMaxWeight E U - multiLinearSetWeight E U x.1)
          (Module.finrank_pos (R := F) (M := E))).le := rfl

private theorem finrank_liftingRawSubspace {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) (idx : LiftingRawIdx E U) :
    Module.finrank F (liftingRawSubspace E U idx) = liftingRawDim E U idx := by
  cases idx with
  | inl i => rw [liftingRawSubspace_inl]; rfl
  | inr aux =>
      cases aux with
      | inl x => rw [liftingRawSubspace_inr_inl]; exact finrank_pointPartialSubspace x.1 le_rfl
      | inr x => rw [liftingRawSubspace_inr_inr]; exact finrank_pointPartialSubspace x.1 _

/-- Number of blocks in the lifting $\mathcal{M}(\mathcal{U})$. -/
noncomputable def liftingBlockCount (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : ℕ :=
  Nat.card (LiftingRawIdx E U)

/-- Unfolding lemma for `liftingBlockCount`. -/
theorem liftingBlockCount_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    liftingBlockCount E U = Nat.card (LiftingRawIdx E U) := rfl

/-- Arbitrary base equivalence `Fin (liftingBlockCount E U) ≃ LiftingRawIdx E U` before sorting. -/
noncomputable def liftingBaseEquiv (E : Type*) [Field E] [Finite E]
    {F : Type*} [Field F] [Algebra F E] {s : ℕ}
    (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    Fin (liftingBlockCount E U) ≃ LiftingRawIdx E U :=
  (@Fintype.equivFinOfCardEq (LiftingRawIdx E U) (Fintype.ofFinite _)
    (liftingBlockCount E U) (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _)).symm).symm

/-- Equivalence `Fin (liftingBlockCount E U) ≃ LiftingRawIdx E U` ordering blocks
non-increasingly. -/
noncomputable def liftingIndexEquiv (E : Type*) [Field E] [Finite E] {F : Type*} [Field F]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    Fin (liftingBlockCount E U) ≃ LiftingRawIdx E U :=
  (Tuple.sortDesc (liftingRawDim E U ∘ liftingBaseEquiv E U)).trans (liftingBaseEquiv E U)

/-- Non-increasing tuple of block dimensions of the lifting $\mathcal{M}(\mathcal{U})$. -/
noncomputable def liftingBlockLengths (E : Type*) [Field E] [Finite E] {F : Type*} [Field F]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    Fin (liftingBlockCount E U) → ℕ :=
  liftingRawDim E U ∘ liftingIndexEquiv E U

/-- Unfolding lemma for `liftingBlockLengths`. -/
theorem liftingBlockLengths_def {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    liftingBlockLengths E U = liftingRawDim E U ∘ liftingIndexEquiv E U := rfl

/-- The lifting $\mathcal{M}(\mathcal{U})$, arranged in non-increasing order of $F$-dimension. -/
noncomputable def liftingSystem (E : Type*) [Field E] [Finite E] {F : Type*} [Field F]
    [Algebra F E] {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    (k : Fin (liftingBlockCount E U)) → Submodule F (Fin 2 → E) :=
  @liftingRawSubspace E _ F _ _ Module.Finite.of_finite s U ∘ liftingIndexEquiv E U

/-- The block lengths of `liftingSystem E U` are arranged in non-increasing (`Antitone`) order. -/
theorem antitone_liftingBlockLengths {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) : Antitone (liftingBlockLengths E U) :=
  Tuple.antitone_sortDesc (liftingRawDim E U ∘ liftingBaseEquiv E U)

/-- Each subspace in `liftingSystem E U` has $F$-dimension given by `liftingBlockLengths E U`. -/
theorem finrank_liftingSystem {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) (k : Fin (liftingBlockCount E U)) :
    Module.finrank F (liftingSystem E U k) = liftingBlockLengths E U k := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have h : liftingSystem E U k = liftingRawSubspace E U (liftingIndexEquiv E U k) := rfl
  rw [h]; exact finrank_liftingRawSubspace U (liftingIndexEquiv E U k)

/-- Positive block dimensions of `U` imply positive block dimensions in `liftingSystem E U`. -/
theorem one_le_liftingBlockLengths {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} {U : (i : Fin s) → Submodule F (Fin 2 → E)}
    (hpos : ∀ i : Fin s, 1 ≤ Module.finrank F (U i)) (k : Fin (liftingBlockCount E U)) :
    1 ≤ liftingBlockLengths E U k := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  dsimp only [liftingBlockLengths, Function.comp_apply]
  rcases liftingIndexEquiv E U k with i | (⟨_, _⟩ | ⟨_, hd⟩)
  · exact hpos i
  · exact Module.finrank_pos (R := F) (M := E)
  · exact hd

/-- At every point $P \in \mathrm{PG}(1, E)$, the multi-linear set weight of `liftingSystem E U`
equals `liftingMaxWeight E U`. -/
theorem multiLinearSetWeight_liftingSystem {F E : Type*}
    [Field F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) (Q : ℙ E (Fin 2 → E)) :
    multiLinearSetWeight E (liftingSystem E U) Q = liftingMaxWeight E U := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  set M := liftingMaxWeight E U
  set m := Module.finrank F E
  rw [multiLinearSetWeight_def]
  have hsum_eq : (∑ k : Fin (liftingBlockCount E U),
      Projectivization.linearSetWeight E (liftingSystem E U k) Q) =
      ∑ idx : LiftingRawIdx E U,
        Projectivization.linearSetWeight E (liftingRawSubspace E U idx) Q :=
    Equiv.sum_comp (liftingIndexEquiv E U)
      (fun idx ↦ Projectivization.linearSetWeight E (liftingRawSubspace E U idx) Q)
  rw [hsum_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hU_part : (∑ i : Fin s,
      Projectivization.linearSetWeight E (liftingRawSubspace E U (Sum.inl i)) Q) =
      multiLinearSetWeight E U Q := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (multiLinearSetWeight_def U Q).symm
    rw [liftingRawSubspace_inl]
  have hfull_part : (∑ x : (Σ P : ℙ E (Fin 2 → E), Fin ((M - multiLinearSetWeight E U P) / m)),
      Projectivization.linearSetWeight E (liftingRawSubspace E U (Sum.inr (Sum.inl x))) Q) =
      ((M - multiLinearSetWeight E U Q) / m) * m := by
    have hcongr : (∑ x : (Σ P : ℙ E (Fin 2 → E), Fin ((M - multiLinearSetWeight E U P) / m)),
        Projectivization.linearSetWeight E (liftingRawSubspace E U (Sum.inr (Sum.inl x))) Q) =
        ∑ x : (Σ P : ℙ E (Fin 2 → E), Fin ((M - multiLinearSetWeight E U P) / m)),
          Projectivization.linearSetWeight E (pointPartialSubspace F x.1 le_rfl) Q :=
      Finset.sum_congr rfl fun x _ ↦ by rw [liftingRawSubspace_inr_inl]
    rw [hcongr, Fintype.sum_sigma]
    have hsingle : ∀ P : ℙ E (Fin 2 → E), P ≠ Q →
        (∑ _j : Fin ((M - multiLinearSetWeight E U P) / m),
          Projectivization.linearSetWeight E (pointPartialSubspace F P le_rfl) Q) = 0 :=
      fun P hPQ ↦ Finset.sum_eq_zero fun _ _ ↦ linearSetWeight_pointPartialSubspace_of_ne hPQ le_rfl
    rw [Fintype.sum_eq_single Q hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      linearSetWeight_pointPartialSubspace_self Q le_rfl, smul_eq_mul]
  have hrem_part : (∑ x : { P : ℙ E (Fin 2 → E) // 0 < (M - multiLinearSetWeight E U P) % m },
      Projectivization.linearSetWeight E (liftingRawSubspace E U (Sum.inr (Sum.inr x))) Q) =
      (M - multiLinearSetWeight E U Q) % m := by
    by_cases hdQ : 0 < (M - multiLinearSetWeight E U Q) % m
    · rw [Fintype.sum_eq_single ⟨Q, hdQ⟩]
      · rw [liftingRawSubspace_inr_inr]; exact linearSetWeight_pointPartialSubspace_self Q _
      · rintro ⟨P, hdP⟩ hne
        rw [liftingRawSubspace_inr_inr]
        exact linearSetWeight_pointPartialSubspace_of_ne (fun h ↦ hne (Subtype.ext h)) _
    · have hd0 : (M - multiLinearSetWeight E U Q) % m = 0 := by omega
      rw [hd0]; refine Finset.sum_eq_zero fun ⟨P, hdP⟩ _ ↦ ?_
      have hPQ : P ≠ Q := fun h ↦ by subst h; omega
      rw [liftingRawSubspace_inr_inr]; exact linearSetWeight_pointPartialSubspace_of_ne hPQ _
  have hdiv_mod : ((M - multiLinearSetWeight E U Q) / m) * m +
      (M - multiLinearSetWeight E U Q) % m = M - multiLinearSetWeight E U Q := by
    rw [mul_comm]; exact Nat.div_add_mod (M - multiLinearSetWeight E U Q) m
  have hle_M : multiLinearSetWeight E U Q ≤ M := multiLinearSetWeight_le_liftingMaxWeight U Q
  rw [hU_part, hfull_part, hrem_part, hdiv_mod]; omega

/-- Over finite fields, the total length $\sum_k n'_k$ of `liftingSystem E U` equals
$(\sum_{i=1}^s \dim_F \mathcal{U}_i) + z M + \ell$. -/
theorem sum_liftingBlockLengths {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} (U : (i : Fin s) → Submodule F (Fin 2 → E)) :
    (∑ k : Fin (liftingBlockCount E U), liftingBlockLengths E U k) =
      (∑ i : Fin s, Module.finrank F (U i)) +
        liftingComplementCount E U * liftingMaxWeight E U +
        liftingInternalDeficit E U := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  set M := liftingMaxWeight E U
  set m := Module.finrank F E
  have hsum_eq : (∑ k : Fin (liftingBlockCount E U), liftingBlockLengths E U k) =
      ∑ idx : LiftingRawIdx E U, liftingRawDim E U idx :=
    Equiv.sum_comp (liftingIndexEquiv E U) (liftingRawDim E U)
  rw [hsum_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hU : (∑ i : Fin s, liftingRawDim E U (Sum.inl i)) = ∑ i : Fin s, Module.finrank F (U i) :=
    rfl
  have hfull : (∑ x : (Σ P : ℙ E (Fin 2 → E), Fin ((M - multiLinearSetWeight E U P) / m)),
      liftingRawDim E U (Sum.inr (Sum.inl x))) =
      ∑ P : ℙ E (Fin 2 → E), ((M - multiLinearSetWeight E U P) / m) * m := by
    change (∑ x : (Σ P : ℙ E (Fin 2 → E), Fin ((M - multiLinearSetWeight E U P) / m)), m) = _
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrem : (∑ x : { P : ℙ E (Fin 2 → E) // 0 < (M - multiLinearSetWeight E U P) % m },
      liftingRawDim E U (Sum.inr (Sum.inr x))) =
      ∑ P : ℙ E (Fin 2 → E), (M - multiLinearSetWeight E U P) % m := by
    change (∑ x : { P : ℙ E (Fin 2 → E) // 0 < (M - multiLinearSetWeight E U P) % m },
      (M - multiLinearSetWeight E U x.1) % m) = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : ℙ E (Fin 2 → E) ↦ 0 < (M - multiLinearSetWeight E U P) % m)]
    have hzero : (∑ P ∈ Finset.univ.filter
        (fun P : ℙ E (Fin 2 → E) ↦ ¬ 0 < (M - multiLinearSetWeight E U P) % m),
        (M - multiLinearSetWeight E U P) % m) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP; omega
    rw [hzero, add_zero]
    exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun P hP ↦ ⟨⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have haux : (∑ P : ℙ E (Fin 2 → E), ((M - multiLinearSetWeight E U P) / m) * m) +
      (∑ P : ℙ E (Fin 2 → E), (M - multiLinearSetWeight E U P) % m) =
      ∑ P : ℙ E (Fin 2 → E), (M - multiLinearSetWeight E U P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [mul_comm]; exact Nat.div_add_mod (M - multiLinearSetWeight E U P) m
  let S : Finset (ℙ E (Fin 2 → E)) := (multiLinearSet E U).toFinset
  have hsplit : (∑ P : ℙ E (Fin 2 → E), (M - multiLinearSetWeight E U P)) =
      (∑ P ∈ Sᶜ, (M - multiLinearSetWeight E U P)) +
      (∑ P ∈ S, (M - multiLinearSetWeight E U P)) := by rw [add_comm, Finset.sum_add_sum_compl]
  have hS_sum : (∑ P ∈ S, (M - multiLinearSetWeight E U P)) = liftingInternalDeficit E U :=
    (finsum_mem_eq_toFinset_sum (fun P ↦ M - multiLinearSetWeight E U P) (multiLinearSet E U)).symm
  have hcard_E : Fintype.card E = Fintype.card F ^ m := Module.card_eq_pow_finrank
  have huniv_card : Fintype.card (ℙ E (Fin 2 → E)) = Fintype.card F ^ m + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
      Projectivization.ncard_univ_eq_qSum (K := E) (V := Fin 2 → E),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.card_eq_fintype_card, hcard_E,
      Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
  have hSc_card : Sᶜ.card = liftingComplementCount E U := by
    rw [Finset.card_compl, huniv_card]
    have hnc : S.card = (multiLinearSet E U).ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hnc]; rfl
  have hSc_sum : (∑ P ∈ Sᶜ, (M - multiLinearSetWeight E U P)) =
      liftingComplementCount E U * M := by
    have hconst : ∀ P ∈ Sᶜ, M - multiLinearSetWeight E U P = M := fun P hP ↦ by
      have hnot : P ∉ multiLinearSet E U := by simpa [S] using hP
      rw [(multiLinearSetWeight_eq_zero_iff_notMem U P).mpr hnot, Nat.sub_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSc_card, smul_eq_mul]
  rw [hU, hfull, hrem, haux, hsplit, hSc_sum, hS_sum, ← add_assoc]

/-- When $1 \le \mathrm{liftingMaxWeight}\,E\,\mathcal{U}$, the lifting $\mathcal{M}(\mathcal{U})$
defines a `[liftingBlockLengths E U, 2, liftingMinDist E U]_{E/F}` sum-rank system whose minimum
distance satisfies $d = (\sum_{i=1}^s n_i) + (z - 1) M + \ell$. -/
theorem isSumRankSystem_liftingSystem {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} {U : (i : Fin s) → Submodule F (Fin 2 → E)} (hM : 1 ≤ liftingMaxWeight E U) :
    IsSumRankSystem F E (liftingBlockLengths E U) 2 (liftingMinDist E U) (liftingSystem E U) ∧
      (liftingMinDist E U : ℤ) =
        (∑ i : Fin s, (Module.finrank F (U i) : ℤ)) +
          ((liftingComplementCount E U : ℤ) - 1) * (liftingMaxWeight E U : ℤ) +
          (liftingInternalDeficit E U : ℤ) ∧
      (1 ≤ liftingComplementCount E U →
        liftingMinDist E U =
          (∑ i : Fin s, Module.finrank F (U i)) +
            (liftingComplementCount E U - 1) * liftingMaxWeight E U +
            liftingInternalDeficit E U) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hsum := sum_liftingBlockLengths U
  obtain ⟨h2M, hsys⟩ := isSumRankSystem_of_forall_multiLinearSetWeight_eq
    (finrank_liftingSystem U) hM (multiLinearSetWeight_liftingSystem U)
  rw [hsum] at h2M hsys
  have hM_le : liftingMaxWeight E U ≤ (∑ i : Fin s, Module.finrank F (U i)) +
      liftingComplementCount E U * liftingMaxWeight E U + liftingInternalDeficit E U := by omega
  refine ⟨hsys, ?_, fun hz1 ↦ ?_⟩
  · dsimp only [liftingMinDist]; rw [Nat.cast_sub hM_le]; push_cast; ring
  · dsimp only [liftingMinDist]
    have hmul : liftingComplementCount E U * liftingMaxWeight E U =
        (liftingComplementCount E U - 1) * liftingMaxWeight E U + liftingMaxWeight E U := by
      calc liftingComplementCount E U * liftingMaxWeight E U
          = (liftingComplementCount E U - 1 + 1) * liftingMaxWeight E U := by
              rw [Nat.sub_add_cancel hz1]
        _ = (liftingComplementCount E U - 1) * liftingMaxWeight E U + liftingMaxWeight E U := by
              rw [add_one_mul]
    omega

/-- Every lifted code $C \in \Phi([\mathcal{M}(\mathcal{U})])$ associated with `liftingSystem E U`
(for $1 \le \mathrm{liftingMaxWeight}\,E\,\mathcal{U}$ and $\dim_F \mathcal{U}_i \ge 1$) is a
sum-rank nondegenerate one-weight $[\mathbf{n}, 2, d]_{E/F}$ code of weight
$d = \mathrm{liftingMinDist}\,E\,\mathcal{U}$. -/
theorem liftingSystem_code_isOneWeight {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} {U : (i : Fin s) → Submodule F (Fin 2 → E)}
    (hpos : ∀ i : Fin s, 1 ≤ Module.finrank F (U i))
    (hM : 1 ≤ liftingMaxWeight E U)
    (b : (k : Fin (liftingBlockCount E U)) →
      Module.Basis (Fin (liftingBlockLengths E U k)) F (liftingSystem E U k))
    {C : Submodule E (VecSumRank E (liftingBlockLengths E U))}
    (hC : AreSumRankEquivalent F (codeOfSystemBasis (liftingSystem E U) b) C) :
    IsVecSumRankNondegenerate F C ∧
      Module.finrank E C = 2 ∧
      vecCodeMinDist F C = liftingMinDist E U ∧
      IsOneWeight F C (liftingMinDist E U) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨hsys, _, _⟩ := isSumRankSystem_liftingSystem hM
  obtain ⟨hG₀, hfin₀, hnd₀, hmin₀, hsys₀⟩ := codeOfSystemBasis_spec hsys b
  set C₀ := codeOfSystemBasis (liftingSystem E U) b
  set G₀ := genMatOfSystemBasis (liftingSystem E U) b
  have hn_pos : ∀ k, 1 ≤ liftingBlockLengths E U k := one_le_liftingBlockLengths hpos
  have hndC : IsVecSumRankNondegenerate F C := by
    obtain ⟨π, A, hsup, _⟩ := hC.exists_vecCodeSupport_eq hn_pos
    intro k
    rw [hsup k, hnd₀ (π.1 k), Submodule.map_top, LinearEquiv.range, Submodule.map_top]
    refine LinearMap.range_eq_top.mpr fun y ↦ ⟨y ᵥ* ((A k)⁻¹ : Matrix _ _ F), ?_⟩
    rw [Matrix.mulVecLin_transpose, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]; simp
  have hfinC : Module.finrank E C = 2 := hC.finrank_eq.symm.trans hfin₀
  have hminC : vecCodeMinDist F C = vecCodeMinDist F C₀ := by
    obtain ⟨f, hf_wt, rfl⟩ := (areSumRankEquivalent_def C₀ C).mp hC
    rw [vecCodeMinDist_def, vecCodeMinDist_def]; congr 1; ext w
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, hy0, hfw⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
        exact ⟨c, hc, fun h0 ↦ hy0 (by simp [h0]), (hf_wt c).symm.trans hfw⟩,
      fun ⟨c, hc, hc0, hw⟩ ↦
        ⟨f c, Submodule.mem_map_of_mem hc,
          fun h0 ↦ hc0 (f.injective (h0.trans (map_zero f).symm)),
          (hf_wt c).trans hw⟩⟩
  rw [hmin₀] at hminC
  have heq₀ : AreEquivalentSystems F E (systemOfGeneratorMatrix F G₀) (liftingSystem E U) := by
    rw [hsys₀]; exact AreEquivalentSystems.refl _
  have hsum := sum_liftingBlockLengths U
  obtain ⟨h2M, _⟩ := isSumRankSystem_of_forall_multiLinearSetWeight_eq
    (finrank_liftingSystem U) hM (multiLinearSetWeight_liftingSystem U)
  rw [hsum] at h2M
  have h1w₀ : IsOneWeight F C₀ (liftingMinDist E U) := by
    rw [isOneWeight_iff_forall_multiLinearSetWeight_eq hnd₀ hfin₀ hmin₀ G₀ hG₀ heq₀, hsum]
    intro P; rw [multiLinearSetWeight_liftingSystem U P]; dsimp only [liftingMinDist]; omega
  have h1wC : IsOneWeight F C (liftingMinDist E U) := by
    obtain ⟨f, hf_wt, rfl⟩ := (areSumRankEquivalent_def C₀ C).mp hC
    rw [isOneWeight_def] at h1w₀ ⊢
    intro y hy hy0
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
    exact (hf_wt c).trans (h1w₀ c hc fun h0 ↦ hy0 (by simp [h0]))
  exact ⟨hndC, hfinC, hminC, h1wC⟩

end LiftingConstruction

end Papers.arxiv_2112_04989
