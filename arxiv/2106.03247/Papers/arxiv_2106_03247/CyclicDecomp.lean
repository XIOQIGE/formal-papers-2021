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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Papers.arxiv_2106_03247.CyclicPrelim

/-!
# Irreducible Decomposition of Cyclic Weil Representations (Theorem 2.8)

Orthogonal group character decompositions, admissibility criterion, irreducible subrepresentations
`cyclicIrredSubrep` attached to admissible pairs `(M, ψ)`, and the full 1-to-1 bijection and
orthogonal decomposition of `weilRep hD` for nondegenerate cyclic discriminant forms
(Section 2, Theorem 2.8 `\label{cycdecom}` of Shaul Zemel, *Integral Bases and Invariant Vectors
for Weil Representations*, `arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real TensorProduct MonoidAlgebra InnerProductSpace

universe u

/-! ## Orthogonal group isomorphism, quotient admissibility, and projections -/

section OrthoGroupAndProj

private lemma zmod_unitsMap_mem_eq_pm_one_aux {p k N : ℕ} (hp : p.Prime) (hkpos : 0 < k)
    (hpkN : p ^ k ∣ N) [NeZero (p ^ k)] [NeZero N] (w : (ZMod N)ˣ)
    (hdvd : (if Even N then 2 * (N : ℤ) else (N : ℤ)) ∣ ((w : ZMod N).val : ℤ) ^ 2 - 1) :
    let u := ZMod.unitsMap hpkN w
    u = 1 ∨ u = -1 := by
  intro u
  have hu_cast : ((u : ZMod (p ^ k)).val : ℤ) ≡ ((w : ZMod N).val : ℤ) [ZMOD (p ^ k : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    rw [ZMod.natCast_zmod_val, ← ZMod.cast_natCast hpkN, ZMod.natCast_zmod_val,
      ← ZMod.unitsMap_val]
  have hp_dvd : (if p = 2 then (2 ^ (k + 1) : ℤ) else (p ^ k : ℤ)) ∣
      ((u : ZMod (p ^ k)).val : ℤ) ^ 2 - 1 := by
    by_cases hp2 : p = 2
    · subst hp2; rw [ite_eq_left rfl]
      have hNeven : Even N := even_iff_two_dvd.mpr ((dvd_pow_self 2 hkpos.ne').trans hpkN)
      rw [ite_eq_left hNeven] at hdvd
      have h2k1 : (2 ^ (k + 1) : ℕ) ∣ 2 * N := by
        rw [pow_succ, mul_comm 2 N]; exact Nat.mul_dvd_mul_right hpkN 2
      have hmod2 : (2 ^ (k + 1) : ℤ) ∣ ((w : ZMod N).val : ℤ) ^ 2 - 1 :=
        (by exact_mod_cast h2k1 : (2 ^ (k + 1) : ℤ) ∣ (2 * N : ℤ)).trans hdvd
      have hsub : (2 ^ k : ℤ) ∣ ((u : ZMod (2 ^ k)).val : ℤ) - ((w : ZMod N).val : ℤ) := by
        simpa [Int.ModEq, ← ZMod.intCast_eq_intCast_iff] using hu_cast.symm.dvd
      obtain ⟨r, hr⟩ := hsub
      have hsq : ((u : ZMod (2 ^ k)).val : ℤ) ^ 2 - 1 - (((w : ZMod N).val : ℤ) ^ 2 - 1) =
          (2 ^ k : ℤ) * r * (2 * ((w : ZMod N).val : ℤ) + (2 ^ k : ℤ) * r) := by
        have hu : ((u : ZMod (2 ^ k)).val : ℤ) = ((w : ZMod N).val : ℤ) + (2 ^ k : ℤ) * r := by
          linarith
        rw [hu]; ring
      have h2d : (2 ^ (k + 1) : ℤ) ∣
          ((u : ZMod (2 ^ k)).val : ℤ) ^ 2 - 1 - (((w : ZMod N).val : ℤ) ^ 2 - 1) := by
        obtain ⟨q, hq⟩ := (by exact_mod_cast dvd_pow_self 2 hkpos.ne' : (2 : ℤ) ∣ (2 ^ k : ℤ))
        refine ⟨r * (((w : ZMod N).val : ℤ) + q * r), ?_⟩
        rw [hsq, pow_succ, hq]; ring
      exact (dvd_sub_left hmod2).mp h2d
    · rw [ite_eq_right hp2, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hpk_dvd : ((p ^ k : ℕ) : ℤ) ∣ ((w : ZMod N).val : ℤ) ^ 2 - 1 := by
        have hpkN' : ((p ^ k : ℕ) : ℤ) ∣ (N : ℤ) := by exact_mod_cast hpkN
        split_ifs at hdvd
        · exact (hpkN'.trans (dvd_mul_left _ 2)).trans hdvd
        · exact hpkN'.trans hdvd
      have hu_mod : ((u : ZMod (p ^ k)).val : ZMod (p ^ k)) =
          ((w : ZMod N).val : ZMod (p ^ k)) := by
        simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ (p ^ k)).mpr hu_cast
      have h0 : ((((w : ZMod N).val : ℤ) ^ 2 - 1 : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_dvd
      push_cast at h0 ⊢; rw [hu_mod]; exact h0
  exact (zmod_primePow_sq_eq_one_iff hp hkpos u).mp hp_dvd

lemma zmod_unitsMap_mem_eq_pm_one {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (g : orthogonalGroup D) {p : ℕ}
    (hp : p ∈ (Nat.card D).primeFactors) :
    let u := ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p) (linearAutEquivZModUnits D g.1)
    u = 1 ∨ u = -1 := by
  have hN0 : Nat.card D ≠ 0 := Nat.card_pos.ne'
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hkpos : 0 < (Nat.card D).factorization p :=
    hprime.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hp)
  have : NeZero (p ^ (Nat.card D).factorization p) := ⟨(pow_pos hprime.pos _).ne'⟩
  have : NeZero (Nat.card D) := ⟨hN0⟩
  exact zmod_unitsMap_mem_eq_pm_one_aux hprime hkpos (Nat.ordProj_dvd (Nat.card D) p)
    (linearAutEquivZModUnits D g.1) ((mem_orthogonalGroup_iff_zmodUnits hD g.1).mp g.2)

lemma zmod_primePow_neg_one_ne_one' {N p : ℕ} (hn : N ≠ 0)
    (hp : p ∈ orthoSignPrimes N) : (-1 : (ZMod (p ^ N.factorization p))ˣ) ≠ 1 := by
  rw [mem_orthoSignPrimes_iff] at hp
  have hprime := Nat.prime_of_mem_primeFactors hp.1
  have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp.1)
  have hge3 : 3 ≤ p ^ N.factorization p := by
    by_cases hp2 : p = 2
    · subst hp2
      have h2le : 2 ≤ N.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp (hp.2.resolve_left (by decide))
      exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) h2le)
    · exact le_trans (by have := hprime.two_le; omega) (Nat.le_self_pow hpos.ne' p)
  intro heq; set m := p ^ N.factorization p
  have hval := congrArg (fun u : (ZMod m)ˣ ↦ (u : ZMod m).val) heq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Units.val_neg, Units.val_one, hk, ZMod.val_neg_one k, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega)] at hval; omega

lemma orthogonalGroup_comm {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (g₁ g₂ : orthogonalGroup D) : Commute g₁ g₂ := by
  change g₁ * g₂ = g₂ * g₁
  ext1; apply (linearAutEquivZModUnits D).injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_comm]

lemma orthogonalGroup_pairwise_comm {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    {α : Type*} (f : α → orthogonalGroup D) (s : Finset α) :
    (s : Set α).Pairwise (Function.onFun Commute f) :=
  fun _ _ _ _ _ ↦ orthogonalGroup_comm _ _

lemma unitsMap_neg_one {m n : ℕ} (h : m ∣ n) :
    ZMod.unitsMap h (-1 : (ZMod n)ˣ) = (-1 : (ZMod m)ˣ) := by
  ext1
  simpa only [ZMod.unitsMap_val, Units.val_neg, Units.val_one, ZMod.castHom_apply, map_one] using
    (ZMod.castHom h (ZMod m)).map_neg (1 : ZMod n)

private lemma zmod_unitsMap_trans {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (u : (ZMod c)ˣ) :
    ZMod.unitsMap hab (ZMod.unitsMap hbc u) = ZMod.unitsMap (hab.trans hbc) u := by
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]

/-- Explicit isomorphism `O(D) ≃* (orthoSignPrimes |D| → ℤˣ)` for nondegenerate cyclic `D`. -/
noncomputable def orthogonalGroupEquivPiUnits (D : FiniteQuadraticModule.{u}) [IsAddCyclic D]
    (hD : D.IsNondegenerate) :
    orthogonalGroup D ≃* (orthoSignPrimes (Nat.card D) → ℤˣ) where
  toFun g p := if ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)
      (linearAutEquivZModUnits D g.1) = 1 then 1 else -1
  invFun s := (Finset.univ : Finset (orthoSignPrimes (Nat.card D))).noncommProd
    (fun p ↦ if s p = 1 then 1 else orthoGen D p.1) (orthogonalGroup_pairwise_comm _ _)
  map_mul' g₁ g₂ := by
    ext p; have hp := (mem_orthoSignPrimes_iff.mp p.2).1
    have hne := zmod_primePow_neg_one_ne_one' Nat.card_pos.ne' p.2
    rcases zmod_unitsMap_mem_eq_pm_one hD g₁ hp with h₁ | h₁ <;>
      rcases zmod_unitsMap_mem_eq_pm_one hD g₂ hp with h₂ | h₂ <;>
      simp [map_mul, h₁, h₂, hne]
  left_inv g := by
    ext1; apply (linearAutEquivZModUnits D).injective
    apply ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd; intro q e hq he hqe
    have hqmem : q ∈ (Nat.card D).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q he).trans hqe, Nat.card_pos.ne'⟩
    have hqe_le : q ^ e ∣ q ^ (Nat.card D).factorization q :=
      pow_dvd_pow q ((hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hqe)
    rw [← zmod_unitsMap_trans hqe_le (Nat.ordProj_dvd (Nat.card D) q),
      ← zmod_unitsMap_trans hqe_le (Nat.ordProj_dvd (Nat.card D) q)]
    congr 1
    let ψ : orthogonalGroup D →* (ZMod (q ^ (Nat.card D).factorization q))ˣ :=
      (ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) q)).comp
        ((linearAutEquivZModUnits D).toMonoidHom.comp (orthogonalGroup D).subtype)
    change ψ ((Finset.univ : Finset (orthoSignPrimes (Nat.card D))).noncommProd _
      (orthogonalGroup_pairwise_comm _ _)) = ψ g
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod]
    by_cases hqs : q ∈ orthoSignPrimes (Nat.card D)
    · have hne := zmod_primePow_neg_one_ne_one' Nat.card_pos.ne' hqs
      rw [Finset.prod_eq_single ⟨q, hqs⟩]
      · dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
        rcases zmod_unitsMap_mem_eq_pm_one hD g hqmem with h1 | h1
        · have hcond : (if ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) q)
              (linearAutEquivZModUnits D g.1) = 1 then (1 : ℤˣ) else -1) = 1 := by simp [h1]
          rw [ite_eq_left hcond, Subgroup.coe_one, map_one, map_one]; exact h1.symm
        · have hcond : (if ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) q)
              (linearAutEquivZModUnits D g.1) = 1 then (1 : ℤˣ) else -1) ≠ 1 := by simp [h1, hne]
          rw [ite_eq_right hcond, orthoGen_unitsMap (D := D) _ hqmem, ite_eq_left rfl]
          exact h1.symm
      · intro p _ hpq
        dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
        by_cases hp1 : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)
            (linearAutEquivZModUnits D g.1) = 1
        · rw [ite_eq_left (ite_eq_left hp1), Subgroup.coe_one, map_one, map_one]
        · rw [ite_eq_right (by rw [ite_eq_right hp1]; decide),
            orthoGen_unitsMap (D := D) _ hqmem, ite_eq_right (fun heq ↦ hpq (Subtype.ext heq.symm))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.prod_eq_one]
      · have h2nd : q = 2 ∧ ¬ 4 ∣ Nat.card D := by
          have := hqs; rw [mem_orthoSignPrimes_iff] at this; push Not at this
          exact (this hqmem).imp id id
        rcases h2nd with ⟨rfl, hnot4⟩
        have hf1 : (Nat.card D).factorization 2 = 1 := by
          have h1 := hq.factorization_pos_of_dvd Nat.card_pos.ne'
            (Nat.dvd_of_mem_primeFactors hqmem)
          have h2 : ¬ 2 ≤ (Nat.card D).factorization 2 := fun h2 ↦
            hnot4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
              Nat.card_pos.ne').mpr h2)
          omega
        have hsub : Subsingleton ((ZMod (2 ^ (Nat.card D).factorization 2))ˣ) := by
          rw [hf1, pow_one]; infer_instance
        exact @Subsingleton.elim _ hsub 1 (ψ g)
      · intro p _
        dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
        by_cases hp1 : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)
            (linearAutEquivZModUnits D g.1) = 1
        · rw [ite_eq_left (ite_eq_left hp1), Subgroup.coe_one, map_one, map_one]
        · rw [ite_eq_right (by rw [ite_eq_right hp1]; decide),
            orthoGen_unitsMap (D := D) _ hqmem, ite_eq_right (by rintro rfl; exact hqs p.2)]
  right_inv s := by
    funext p; have hp := (mem_orthoSignPrimes_iff.mp p.2).1
    have hne := zmod_primePow_neg_one_ne_one' Nat.card_pos.ne' p.2
    let ψ : orthogonalGroup D →* (ZMod (p.1 ^ (Nat.card D).factorization p.1))ˣ :=
      (ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)).comp
        ((linearAutEquivZModUnits D).toMonoidHom.comp (orthogonalGroup D).subtype)
    have hprod : ψ ((Finset.univ : Finset (orthoSignPrimes (Nat.card D))).noncommProd
        (fun q ↦ if s q = 1 then 1 else orthoGen D q.1)
        (orthogonalGroup_pairwise_comm _ _)) = if s p = 1 then 1 else -1 := by
      rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod, Finset.prod_eq_single p]
      · dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
        by_cases hsp : s p = 1
        · simp [hsp]
        · rw [ite_eq_right hsp, ite_eq_right hsp, orthoGen_unitsMap (D := D) _ hp, ite_eq_left rfl]
      · intro q _ hqp
        dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
        split_ifs
        · rw [Subgroup.coe_one, map_one, map_one]
        · rw [orthoGen_unitsMap (D := D) _ hp, ite_eq_right (fun heq ↦ hqp (Subtype.ext heq.symm))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    change (if ψ ((Finset.univ : Finset (orthoSignPrimes (Nat.card D))).noncommProd _ _) = 1
      then (1 : ℤˣ) else -1) = s p
    rw [hprod]
    rcases Int.units_eq_one_or (s p) with h | h <;> simp [h, hne]

private lemma orthogonalGroupEquivPiUnits_apply {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (g : orthogonalGroup D) (p : orthoSignPrimes (Nat.card D)) :
    orthogonalGroupEquivPiUnits D hD g p =
      if ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)
        (linearAutEquivZModUnits D g.1) = 1 then 1 else -1 := rfl

@[simp] theorem orthogonalGroupEquivPiUnits_orthoGen {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] (hD : D.IsNondegenerate) (p : ℕ) (q : orthoSignPrimes (Nat.card D)) :
    orthogonalGroupEquivPiUnits D hD (orthoGen D p) q = if q.1 = p then -1 else 1 := by
  rw [orthogonalGroupEquivPiUnits_apply, orthoGen_unitsMap p (mem_orthoSignPrimes_iff.mp q.2).1]
  have hne := zmod_primePow_neg_one_ne_one' Nat.card_pos.ne' q.2
  by_cases h : q.1 = p <;> simp [h, hne]

/-- Every multiplicative character `ψ : O(D) →* ℂˣ` on cyclic `D` takes values in `{±1}`. -/
theorem orthogonalGroup_char_sq_eq_one {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (ψ : orthogonalGroup D →* ℂˣ) (g : orthogonalGroup D) :
    ψ g ^ 2 = 1 := by
  have h2 : g ^ 2 = 1 := by
    apply (orthogonalGroupEquivPiUnits D hD).injective; ext p
    rw [map_pow, map_one, Pi.pow_apply, Pi.one_apply, Int.units_sq]
  rw [← map_pow, h2, map_one]

lemma cyclicSubgroup_map_ortho {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    {M : ℕ} (g : orthogonalGroup D) :
    (cyclicSubgroup D M).map
      (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic g).toAddEquiv =
      cyclicSubgroup D M := by
  let e : D ≃+ D := (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic g).toAddEquiv
  have hcard : Nat.card ((cyclicSubgroup D M).map (e : D →+ D)) = Nat.card (cyclicSubgroup D M) :=
    Nat.card_congr (AddSubgroup.equivMapOfInjective (cyclicSubgroup D M) (e : D →+ D)
      e.injective).symm.toEquiv
  rw [eq_cyclicSubgroup_card D ((cyclicSubgroup D M).map _), hcard]
  exact (eq_cyclicSubgroup_card D (cyclicSubgroup D M)).symm

/-- Natural homomorphism `O(D) →* O(H_M⊥ / H_M)` induced by a characteristic subgroup `H_M`. -/
noncomputable def orthoQuotientHom {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    {M : ℕ} (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) :
    orthogonalGroup D →* orthogonalGroup (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso) where
  toFun g :=
    let e : Isometry D D := QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic g
    let q : Isometry (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso)
        (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso) :=
      FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv e hM_iso
        (cyclicSubgroup_map_ortho g)
    ⟨q.toLinearEquiv, TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ q.map_app x⟩
  map_one' := by
    ext1; ext q; induction q using orthogonalQuotient_induction_on with | mk x =>
    simp only [Subgroup.coe_one]
    change (FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv
      (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic 1) hM_iso
      (cyclicSubgroup_map_ortho 1)).toLinearEquiv
      (D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso x) =
      D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso x
    rw [QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk]
    apply congrArg (D.orthogonalQuotientMk _ _); ext1; simp
  map_mul' g₁ g₂ := by
    ext1; ext q; induction q using orthogonalQuotient_induction_on with | mk x =>
    simp only [Subgroup.coe_mul, mul_apply_eq_comp]
    change (FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv
      (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic (g₁ * g₂)) hM_iso _).toLinearEquiv
      (D.orthogonalQuotientMk _ hM_iso x) =
      (FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv
        (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic g₁) hM_iso _).toLinearEquiv
        ((FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv
          (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic g₂) hM_iso _).toLinearEquiv
          (D.orthogonalQuotientMk _ hM_iso x))
    rw [QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk,
      FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk,
      FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk]
    apply congrArg (D.orthogonalQuotientMk _ _); ext1
    simp [Subgroup.coe_mul]

lemma ortho_map_mem_orthogonalComplement {D : FiniteQuadraticModule.{u}}
    (g : orthogonalGroup D) {M : ℕ}
    (x : D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M)) :
    g.1 x.1 ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) := by
  rw [D.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
  have hinv : g⁻¹.1 γ ∈ cyclicSubgroup D M := by
    rw [mem_cyclicSubgroup_iff, ← map_nsmul, (mem_cyclicSubgroup_iff D M γ).mp hγ, map_zero]
  have hpair : D.toFiniteBilinearModule.pairing (g.1 x.1) γ =
      D.toFiniteBilinearModule.pairing x.1 (g⁻¹.1 γ) := by
    have hinv_eq : g.1 (g⁻¹.1 γ) = γ := by
      have h1 := DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel g)) γ
      have h2 : (g * g⁻¹).1 γ = g.1 (g⁻¹.1 γ) := by rw [Subgroup.coe_mul, mul_apply_eq_comp]
      have h3 : (1 : orthogonalGroup D).1 γ = γ := rfl
      exact h2.symm.trans (h1.trans h3)
    conv_lhs => rw [← hinv_eq]
    exact D.pairing_smul g x.1 (g⁻¹.1 γ)
  rw [hpair]
  exact (D.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mp x.2 _ hinv

@[simp] theorem orthoQuotientHom_mk {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    {M : ℕ} (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (g : orthogonalGroup D)
    (x : D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M)) :
    (orthoQuotientHom hM_iso g).1 (D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso x) =
      D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso
        ⟨g.1 x.1, ortho_map_mem_orthogonalComplement g x⟩ := by
  change (FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv
    (QuadraticMap.orthogonalGroupEquivIsometryEquiv D.quadratic g) hM_iso
    (cyclicSubgroup_map_ortho g)).toLinearEquiv
    (D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso x) = _
  rw [QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
    FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk]
  congr 1; ext1
  exact congrFun (TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv D.quadratic g) x.1

private lemma card_orthogonalQuotient_cyclic {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) :
    Nat.card (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso) = Nat.card D / M ^ 2 := by
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM Nat.card_pos
  have hmul := hD.card_orthogonalQuotient_mul_card_sq D hM_iso
  rw [card_cyclicSubgroup D hM] at hmul
  exact Nat.eq_div_of_mul_eq_left (pow_pos hMpos 2).ne' hmul

private lemma unitsMap_orthoQuotientHom {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (g : orthogonalGroup D) :
    let Q := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
    have : IsAddCyclic Q := isAddCyclic_orthogonalQuotient D hM_iso
    have hQN : Nat.card Q ∣ Nat.card D :=
      ⟨M ^ 2, (hD.card_orthogonalQuotient_mul_card_sq D hM_iso).symm.trans
        (by rw [card_cyclicSubgroup D hM])⟩
    linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 =
      ZMod.unitsMap hQN (linearAutEquivZModUnits D g.1) := by
  intro Q hcyc hQN
  have : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  have : NeZero (Nat.card D) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨γ, hγ⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic D)
  have hQcard := card_orthogonalQuotient_cyclic hD hM hM_iso
  change Nat.card Q = Nat.card D / M ^ 2 at hQcard
  have hMperp : M • γ ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) := by
    rw [orthogonalComplement_cyclicSubgroup D hD hM, mem_cyclicSubgroup_iff, smul_smul,
      Nat.div_mul_cancel hM, card_nsmul_eq_zero']
  let q₀ := D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso ⟨M • γ, hMperp⟩
  have hordQ_pos : 0 < addOrderOf q₀ := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite q₀)
  have hQ_dvd_ord : Nat.card D / M ^ 2 ∣ addOrderOf q₀ := by
    have hkill0 : addOrderOf q₀ • q₀ = 0 := addOrderOf_nsmul_eq_zero (x := q₀)
    have hmem : addOrderOf q₀ • (M • γ) ∈ cyclicSubgroup D M := by
      have hmk0 : D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso
          (addOrderOf q₀ • ⟨M • γ, hMperp⟩) = 0 := by
        rw [map_nsmul]; exact hkill0
      exact (D.orthogonalQuotientMk_eq_zero_iff (cyclicSubgroup D M) hM_iso _).mp hmk0
    rw [mem_cyclicSubgroup_iff, smul_smul, smul_smul] at hmem
    have hordγ : addOrderOf γ = Nat.card D := by
      rw [← Nat.card_zmultiples, hγ, AddSubgroup.card_top]
    have hdvdD : Nat.card D ∣ M ^ 2 * addOrderOf q₀ := by
      rw [← hordγ, addOrderOf_dvd_iff_nsmul_eq_zero]
      rwa [show M ^ 2 * addOrderOf q₀ = M * addOrderOf q₀ * M by ring]
    have hM2_pos : 0 < M ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos hM Nat.card_pos) 2
    have hM2_dvd := (isIsotropic_cyclicSubgroup_iff D hD hM).mp hM_iso |>.1
    exact Nat.dvd_of_mul_dvd_mul_left hM2_pos (by rwa [Nat.mul_div_cancel' hM2_dvd])
  have hq₀gen : AddSubgroup.zmultiples q₀ = ⊤ := by
    apply AddSubgroup.eq_of_le_of_card_ge le_top
    rw [AddSubgroup.card_top, Nat.card_zmultiples, hQcard]
    exact Nat.le_of_dvd hordQ_pos hQ_dvd_ord
  have hordQ : addOrderOf q₀ = Nat.card Q := by
    rw [← Nat.card_zmultiples, hq₀gen, AddSubgroup.card_top]
  have hact : (orthoQuotientHom hM_iso g).1 q₀ =
      (linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val • q₀ := by
    rw [orthoQuotientHom_mk]
    have hgval : g.1 (M • γ) =
        (linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val • (M • γ) := by
      rw [map_nsmul, linearAutEquivZModUnits_smul, smul_comm]
    calc D.orthogonalQuotientMk _ hM_iso
          ⟨g.1 (M • γ), ortho_map_mem_orthogonalComplement g ⟨M • γ, hMperp⟩⟩
        = D.orthogonalQuotientMk _ hM_iso
            ((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val • ⟨M • γ, hMperp⟩) :=
            congrArg (D.orthogonalQuotientMk _ hM_iso) (Subtype.ext hgval)
      _ = (linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val • q₀ := map_nsmul _ _ _
  have hactQ : (orthoQuotientHom hM_iso g).1 q₀ =
      (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 : ZMod (Nat.card Q)).val • q₀ :=
    linearAutEquivZModUnits_smul _ q₀
  have hzsmul :
      (((linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 : ZMod (Nat.card Q)).val : ℤ) -
        ((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val : ℤ)) • q₀ = 0 := by
    rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← hactQ, ← hact, add_neg_cancel]
  have hmod := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzsmul
  rw [hordQ] at hmod
  ext1
  have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hmod
  have hcast' : ((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val : ZMod (Nat.card Q)) =
      (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 : ZMod (Nat.card Q)) := by
    have hL : (((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val : ℤ) : ZMod (Nat.card Q)) =
        ((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val : ZMod (Nat.card Q)) :=
      Int.cast_natCast _
    have hR : (((linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 :
        ZMod (Nat.card Q)).val : ℤ) : ZMod (Nat.card Q)) =
        (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 : ZMod (Nat.card Q)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hL, ← hR]; exact hcast
  rw [ZMod.unitsMap_val]
  calc (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1 : ZMod (Nat.card Q))
      = ((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val : ZMod (Nat.card Q)) :=
          hcast'.symm
    _ = ZMod.cast
          ((linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)).val : ZMod (Nat.card D)) := by
          rw [← ZMod.cast_natCast hQN]
    _ = ZMod.cast (linearAutEquivZModUnits D g.1 : ZMod (Nat.card D)) := by
          rw [ZMod.natCast_zmod_val]

private lemma mem_orthoSignPrimes_of_dvd {M N p : ℕ} (hMN : M ∣ N) (hN : N ≠ 0)
    (hp : p ∈ orthoSignPrimes M) : p ∈ orthoSignPrimes N := by
  rw [mem_orthoSignPrimes_iff] at hp ⊢
  exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp.1,
    (Nat.dvd_of_mem_primeFactors hp.1).trans hMN, hN⟩, hp.2.imp id (fun h4 ↦ h4.trans hMN)⟩

private lemma zmod_unitsMap_factor_apply {nQ nD p : ℕ} (hpQ : p ∈ (nQ).primeFactors)
    (hQN : nQ ∣ nD) (hDpos : 0 < nD) (u : (ZMod nD)ˣ) :
    let hp_prime := Nat.prime_of_mem_primeFactors hpQ
    let hle : nQ.factorization p ≤ nD.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization hDpos.ne').mp ((Nat.ordProj_dvd nQ p).trans hQN)
    ZMod.unitsMap (Nat.ordProj_dvd nQ p) (ZMod.unitsMap hQN u) =
      ZMod.unitsMap (pow_dvd_pow p hle) (ZMod.unitsMap (Nat.ordProj_dvd nD p) u) := by
  intro _ _; rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
    ZMod.unitsMap_comp]

/-- `orthoQuotientHom` is surjective for cyclic nondegenerate `D`. -/
theorem orthoQuotientHom_surjective {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) :
    Function.Surjective (orthoQuotientHom hM_iso) := by
  intro q; let Q := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
  have : IsAddCyclic Q := isAddCyclic_orthogonalQuotient D hM_iso
  have hQnd : Q.IsNondegenerate := hD.isNondegenerate_orthogonalQuotient D hM_iso
  have hQN : Nat.card Q ∣ Nat.card D :=
    ⟨M ^ 2, (hD.card_orthogonalQuotient_mul_card_sq D hM_iso).symm.trans
      (by rw [card_cyclicSubgroup D hM])⟩
  let g : orthogonalGroup D := (Finset.univ : Finset (orthoSignPrimes (Nat.card D))).noncommProd
    (fun p ↦
      if h : p.1 ∈ orthoSignPrimes (Nat.card Q) then
        if orthogonalGroupEquivPiUnits Q hQnd q ⟨p.1, h⟩ = 1 then 1 else orthoGen D p.1
      else 1)
    (orthogonalGroup_pairwise_comm _ _)
  refine ⟨g, (orthogonalGroupEquivPiUnits Q hQnd).injective ?_⟩; funext p
  have hpQ := (mem_orthoSignPrimes_iff.mp p.2).1
  have hpD := mem_orthoSignPrimes_of_dvd hQN Nat.card_pos.ne' p.2
  have hpD_mem : p.1 ∈ (Nat.card D).primeFactors := (mem_orthoSignPrimes_iff.mp hpD).1
  have hneQ := zmod_primePow_neg_one_ne_one' Nat.card_pos.ne' p.2
  have hred : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card Q) p.1)
      (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1) =
      ZMod.unitsMap (pow_dvd_pow p.1
        ((Nat.prime_of_mem_primeFactors hpQ).pow_dvd_iff_le_factorization Nat.card_pos.ne' |>.mp
          ((Nat.ordProj_dvd (Nat.card Q) p.1).trans hQN)))
        (ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1) (linearAutEquivZModUnits D g.1)) := by
    rw [unitsMap_orthoQuotientHom hD hM hM_iso g]
    exact zmod_unitsMap_factor_apply hpQ hQN Nat.card_pos _
  let ψ : orthogonalGroup D →* (ZMod (p.1 ^ (Nat.card D).factorization p.1))ˣ :=
    (ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)).comp
      ((linearAutEquivZModUnits D).toMonoidHom.comp (orthogonalGroup D).subtype)
  have hgp : ψ g = if orthogonalGroupEquivPiUnits Q hQnd q p = 1 then 1 else -1 := by
    dsimp only [g]; rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod,
      Finset.prod_eq_single ⟨p.1, hpD⟩]
    · dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
      rw [dite_eq_left p.2]
      by_cases hq1 : orthogonalGroupEquivPiUnits Q hQnd q p = 1
      · rw [ite_eq_left hq1, ite_eq_left hq1, Subgroup.coe_one, map_one, map_one]
      · rw [ite_eq_right hq1, ite_eq_right hq1, orthoGen_unitsMap (D := D) _ hpD_mem,
          ite_eq_left rfl]
    · intro r _ hrp; dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Subgroup.coe_subtype]
      split_ifs
      · rw [Subgroup.coe_one, map_one, map_one]
      · rw [orthoGen_unitsMap (D := D) _ hpD_mem,
          ite_eq_right (fun heq ↦ hrp (Subtype.ext heq.symm))]
      · rw [Subgroup.coe_one, map_one, map_one]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [orthogonalGroupEquivPiUnits_apply]
  rw [hred, show ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)
    (linearAutEquivZModUnits D g.1) = ψ g from rfl, hgp]
  rcases Int.units_eq_one_or (orthogonalGroupEquivPiUnits Q hQnd q p) with h | h <;>
    simp [h, hneQ, unitsMap_neg_one]

/-- Kernel membership for `orthoQuotientHom`. -/
theorem mem_ker_orthoQuotientHom_iff {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (g : orthogonalGroup D) :
    g ∈ (orthoQuotientHom hM_iso).ker ↔
      ∀ p : orthoSignPrimes (Nat.card D),
        p.1 ∈ orthoSignPrimes (Nat.card (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso)) →
          orthogonalGroupEquivPiUnits D hD g p = 1 := by
  let Q := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
  have : IsAddCyclic Q := isAddCyclic_orthogonalQuotient D hM_iso
  have hQnd : Q.IsNondegenerate := hD.isNondegenerate_orthogonalQuotient D hM_iso
  have hQN : Nat.card Q ∣ Nat.card D :=
    ⟨M ^ 2, (hD.card_orthogonalQuotient_mul_card_sq D hM_iso).symm.trans
      (by rw [card_cyclicSubgroup D hM])⟩
  rw [MonoidHom.mem_ker, ← (orthogonalGroupEquivPiUnits Q hQnd).injective.eq_iff, map_one,
    funext_iff]
  constructor
  · intro h p hpQ
    have hpQ_mem := (mem_orthoSignPrimes_iff.mp hpQ).1
    have hprime := Nat.prime_of_mem_primeFactors hpQ_mem
    have hq_le := (hprime.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
      ((Nat.ordProj_dvd (Nat.card Q) p.1).trans hQN)
    have hred : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card Q) p.1)
        (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1) = 1 := by
      have hp1 := h ⟨p.1, hpQ⟩
      rw [orthogonalGroupEquivPiUnits_apply] at hp1
      split_ifs at hp1 with heq
      · exact heq
      · exact absurd hp1 (by decide : (-1 : ℤˣ) ≠ 1)
    have hred' : ZMod.unitsMap (pow_dvd_pow p.1 hq_le) (ZMod.unitsMap
        (Nat.ordProj_dvd (Nat.card D) p.1) (linearAutEquivZModUnits D g.1)) = 1 := by
      rw [← hred, unitsMap_orthoQuotientHom hD hM hM_iso g]
      exact (zmod_unitsMap_factor_apply hpQ_mem hQN Nat.card_pos _).symm
    have hg1 : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p.1)
        (linearAutEquivZModUnits D g.1) = 1 := by
      rcases zmod_unitsMap_mem_eq_pm_one hD g (Nat.mem_primeFactors.mpr ⟨hprime,
        (Nat.dvd_of_mem_primeFactors hpQ_mem).trans hQN, Nat.card_pos.ne'⟩) with h1 | h1
      · exact h1
      · exfalso; rw [h1, unitsMap_neg_one] at hred'
        exact zmod_primePow_neg_one_ne_one' Nat.card_pos.ne' hpQ hred'
    rw [orthogonalGroupEquivPiUnits_apply]; simp [hg1]
  · intro h ⟨p, hpQ⟩
    have hpD := mem_orthoSignPrimes_of_dvd hQN Nat.card_pos.ne' hpQ
    have hg1 := h ⟨p, hpD⟩ hpQ
    rw [orthogonalGroupEquivPiUnits_apply] at hg1
    have hu1 : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) p) (linearAutEquivZModUnits D g.1) =
        1 := by
      split_ifs at hg1 with heq
      · exact heq
      · exact absurd hg1 (by decide : (-1 : ℤˣ) ≠ 1)
    have hpQ_mem := (mem_orthoSignPrimes_iff.mp hpQ).1
    have hred : ZMod.unitsMap (Nat.ordProj_dvd (Nat.card Q) p)
        (linearAutEquivZModUnits Q (orthoQuotientHom hM_iso g).1) = 1 := by
      rw [unitsMap_orthoQuotientHom hD hM hM_iso g,
        zmod_unitsMap_factor_apply hpQ_mem hQN Nat.card_pos _, hu1, map_one]
    rw [orthogonalGroupEquivPiUnits_apply]; simp [hred]

/-- **Admissibility for cyclic discriminant forms** (Zemel, Section 2): `H_M` is isotropic and
`ψ` vanishes on `ker (O(D) →* O(H_M⊥ / H_M))`. -/
def IsCyclicAdmissible {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (M : ℕ) (ψ : orthogonalGroup D →* ℂˣ) : Prop :=
  ∃ hM : D.IsIsotropic (cyclicSubgroup D M), (orthoQuotientHom hM).ker ≤ ψ.ker

/-- Equivalence between kernel admissibility and Zemel's explicit prime-by-prime definition: `ψ`
attains `1` on `orthoGen D p` for every `p ∣ |D|` with `p ∤ |D| / M^2`, and for `p = 2` when
`4 ∣ |D|` and `4 ∤ |D| / M^2`. -/
theorem isCyclicAdmissible_iff_prime_criterion {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D) (ψ : orthogonalGroup D →* ℂˣ) :
    IsCyclicAdmissible M ψ ↔
      D.IsIsotropic (cyclicSubgroup D M) ∧
        ∀ p : ℕ, p ∣ Nat.card D →
          ((¬ p ∣ Nat.card D / M ^ 2) ∨ (p = 2 ∧ 4 ∣ Nat.card D ∧ ¬ 4 ∣ Nat.card D / M ^ 2)) →
            ψ (orthoGen D p) = 1 := by
  constructor
  · rintro ⟨hiso, hker⟩; refine ⟨hiso, fun p hpD hcond ↦ ?_⟩
    have hQcard := card_orthogonalQuotient_cyclic hD hM hiso
    rw [← MonoidHom.mem_ker]; apply hker; rw [mem_ker_orthoQuotientHom_iff hD hM hiso]
    intro q hqQ; rw [orthogonalGroupEquivPiUnits_orthoGen]
    split_ifs with hqp
    · exfalso; rw [hqp, mem_orthoSignPrimes_iff, hQcard] at hqQ
      rcases hcond with hnd | ⟨hp2, _, h4nd⟩
      · exact hnd (Nat.dvd_of_mem_primeFactors hqQ.1)
      · exact h4nd (hqQ.2.resolve_left (fun h ↦ h hp2))
    · rfl
  · rintro ⟨hiso, hcrit⟩; refine ⟨hiso, fun g hg ↦ ?_⟩
    have hQcard := card_orthogonalQuotient_cyclic hD hM hiso
    have hker_mem := (mem_ker_orthoQuotientHom_iff hD hM hiso g).mp hg
    have hg_eq : g = (Finset.univ : Finset (orthoSignPrimes (Nat.card D))).noncommProd
        (fun p ↦
          if orthogonalGroupEquivPiUnits D hD g p = 1 then 1 else orthoGen D p.1)
        (orthogonalGroup_pairwise_comm _ _) :=
      ((orthogonalGroupEquivPiUnits D hD).left_inv g).symm
    rw [MonoidHom.mem_ker, hg_eq, Finset.map_noncommProd, Finset.noncommProd_eq_prod,
      Finset.prod_eq_one]
    intro p _; split_ifs with hgp
    · exact map_one ψ
    · have hp_not_Q : p.1 ∉ orthoSignPrimes
          (Nat.card (D.orthogonalQuotient (cyclicSubgroup D M) hiso)) :=
        fun hpQ ↦ hgp (hker_mem p hpQ)
      have hpD_mem := (mem_orthoSignPrimes_iff.mp p.2)
      apply hcrit p.1 (Nat.dvd_of_mem_primeFactors hpD_mem.1)
      rw [mem_orthoSignPrimes_iff, hQcard] at hp_not_Q; push Not at hp_not_Q
      by_cases hpdvd : p.1 ∣ Nat.card D / M ^ 2
      · right
        have hprime := Nat.prime_of_mem_primeFactors hpD_mem.1
        have hQ0 : Nat.card D / M ^ 2 ≠ 0 := hQcard ▸ Nat.card_pos.ne'
        have hp_fac := Nat.mem_primeFactors.mpr ⟨hprime, hpdvd, hQ0⟩
        have hnot := hp_not_Q hp_fac
        exact ⟨hnot.1, hpD_mem.2.resolve_left (not_not.mpr hnot.1), hnot.2⟩
      · left; exact hpdvd

/-- Induced character on `O(H_M⊥ / H_M)` when `(M, ψ)` is admissible. -/
noncomputable def orthoQuotientChar {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    {ψ : orthogonalGroup D →* ℂˣ} (hadm : IsCyclicAdmissible M ψ) :
    orthogonalGroup (D.orthogonalQuotient (cyclicSubgroup D M) hadm.1) →* ℂˣ :=
  (QuotientGroup.lift (orthoQuotientHom hadm.1).ker ψ hadm.2).comp
    (QuotientGroup.quotientKerEquivOfSurjective (orthoQuotientHom hadm.1)
      (orthoQuotientHom_surjective hD hM hadm.1)).symm.toMonoidHom

@[simp] theorem orthoQuotientChar_apply {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {M : ℕ} (hM : M ∣ Nat.card D)
    {ψ : orthogonalGroup D →* ℂˣ} (hadm : IsCyclicAdmissible M ψ) (g : orthogonalGroup D) :
    orthoQuotientChar hD hM hadm (orthoQuotientHom hadm.1 g) = ψ g := by
  dsimp [orthoQuotientChar]
  have hq : (QuotientGroup.quotientKerEquivOfSurjective (orthoQuotientHom hadm.1)
      (orthoQuotientHom_surjective hD hM hadm.1)).symm (orthoQuotientHom hadm.1 g) =
      QuotientGroup.mk g :=
    (QuotientGroup.quotientKerEquivOfSurjective _ _).symm_apply_eq.mpr rfl
  rw [hq, QuotientGroup.lift_mk]

lemma fst_zero_of_coprime_ortho {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂))
    (g : orthogonalGroup (D₁.prod D₂)) (x : D₁) : (g.1 (x, (0 : D₂))).2 = 0 := by
  have hcard : Nat.card D₁ • (g.1 (x, (0 : D₂))).2 = 0 := by
    have hg := map_nsmul g.1.toAddMonoidHom (Nat.card D₁) (x, (0 : D₂))
    rw [Prod.smul_mk, card_nsmul_eq_zero', smul_zero] at hg
    have hz : ((0 : D₁), (0 : D₂)) = (0 : D₁.prod D₂) := rfl
    rw [hz, map_zero] at hg
    exact congrArg Prod.snd hg.symm
  exact AddMonoid.addOrderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hcard)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (card_nsmul_eq_zero' (x := (g.1 (x, 0)).2)))

lemma snd_zero_of_coprime_ortho {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂))
    (g : orthogonalGroup (D₁.prod D₂)) (y : D₂) : (g.1 ((0 : D₁), y)).1 = 0 := by
  have hcard : Nat.card D₂ • (g.1 ((0 : D₁), y)).1 = 0 := by
    have hg := map_nsmul g.1.toAddMonoidHom (Nat.card D₂) ((0 : D₁), y)
    rw [Prod.smul_mk, smul_zero, card_nsmul_eq_zero'] at hg
    have hz : ((0 : D₁), (0 : D₂)) = (0 : D₁.prod D₂) := rfl
    rw [hz, map_zero] at hg
    exact congrArg Prod.fst hg.symm
  exact AddMonoid.addOrderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (card_nsmul_eq_zero' (x := (g.1 (0, y)).1)))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hcard)

/-- Left factor projection of an orthogonal automorphism on a coprime product. -/
noncomputable def orthoProdLeft {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂))
    (g : orthogonalGroup (D₁.prod D₂)) : orthogonalGroup D₁ :=
  let e : D₁ ≃ₗ[ℤ] D₁ :=
    { toFun := fun x ↦ (g.1 (x, 0)).1
      map_add' := fun x₁ x₂ ↦ by simpa using congrArg Prod.fst (g.1.map_add (x₁, 0) (x₂, 0))
      map_smul' := fun r x ↦ by simpa using congrArg Prod.fst (g.1.map_smul r (x, 0))
      invFun := fun x ↦ (g⁻¹.1 (x, 0)).1
      left_inv := fun x ↦ by
        have hg := DFunLike.congr_fun (congrArg Subtype.val (inv_mul_cancel g)) (x, (0 : D₂))
        have hp : g.1 (x, (0 : D₂)) = ((g.1 (x, (0 : D₂))).1, 0) :=
          Prod.ext rfl (fst_zero_of_coprime_ortho hcop g x)
        change (g⁻¹.1 ((g.1 (x, (0 : D₂))).1, 0)).1 = x
        rw [← hp]; exact congrArg Prod.fst hg
      right_inv := fun x ↦ by
        have hg := DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel g)) (x, (0 : D₂))
        have hp : g⁻¹.1 (x, (0 : D₂)) = ((g⁻¹.1 (x, (0 : D₂))).1, 0) :=
          Prod.ext rfl (fst_zero_of_coprime_ortho hcop g⁻¹ x)
        change (g.1 ((g⁻¹.1 (x, (0 : D₂))).1, 0)).1 = x
        rw [← hp]; exact congrArg Prod.fst hg }
  ⟨e, TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
    have hq := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup g.2 (x, (0 : D₂))
    change D₁.quadratic (g.1 (x, (0 : D₂))).1 + D₂.quadratic (g.1 (x, (0 : D₂))).2 =
      D₁.quadratic x + D₂.quadratic (0 : D₂) at hq
    simp only [map_zero, add_zero, fst_zero_of_coprime_ortho hcop g x] at hq
    exact hq⟩

lemma orthoProdLeft_apply {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂)) (g : orthogonalGroup (D₁.prod D₂)) (x : D₁) :
    (orthoProdLeft hcop g).1 x = (g.1 (x, 0)).1 := rfl

/-- Right factor projection of an orthogonal automorphism on a coprime product. -/
noncomputable def orthoProdRight {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂))
    (g : orthogonalGroup (D₁.prod D₂)) : orthogonalGroup D₂ :=
  let e : D₂ ≃ₗ[ℤ] D₂ :=
    { toFun := fun y ↦ (g.1 (0, y)).2
      map_add' := fun y₁ y₂ ↦ by simpa using congrArg Prod.snd (g.1.map_add (0, y₁) (0, y₂))
      map_smul' := fun r y ↦ by simpa using congrArg Prod.snd (g.1.map_smul r (0, y))
      invFun := fun y ↦ (g⁻¹.1 (0, y)).2
      left_inv := fun y ↦ by
        have hg := DFunLike.congr_fun (congrArg Subtype.val (inv_mul_cancel g)) ((0 : D₁), y)
        have hp : g.1 ((0 : D₁), y) = (0, (g.1 ((0 : D₁), y)).2) :=
          Prod.ext (snd_zero_of_coprime_ortho hcop g y) rfl
        change (g⁻¹.1 (0, (g.1 ((0 : D₁), y)).2)).2 = y
        rw [← hp]; exact congrArg Prod.snd hg
      right_inv := fun y ↦ by
        have hg := DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel g)) ((0 : D₁), y)
        have hp : g⁻¹.1 ((0 : D₁), y) = (0, (g⁻¹.1 ((0 : D₁), y)).2) :=
          Prod.ext (snd_zero_of_coprime_ortho hcop g⁻¹ y) rfl
        change (g.1 (0, (g⁻¹.1 ((0 : D₁), y)).2)).2 = y
        rw [← hp]; exact congrArg Prod.snd hg }
  ⟨e, TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun y ↦ by
    have hq := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup g.2 ((0 : D₁), y)
    change D₁.quadratic (g.1 ((0 : D₁), y)).1 + D₂.quadratic (g.1 ((0 : D₁), y)).2 =
      D₁.quadratic (0 : D₁) + D₂.quadratic y at hq
    simp only [map_zero, zero_add, snd_zero_of_coprime_ortho hcop g y] at hq
    exact hq⟩

lemma orthoProdRight_apply {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂)) (g : orthogonalGroup (D₁.prod D₂)) (y : D₂) :
    (orthoProdRight hcop g).1 y = (g.1 (0, y)).2 := rfl

/-- Product pairing map `O(D₁) × O(D₂) → O(D₁.prod D₂)`. -/
noncomputable def orthoProdPair {D₁ D₂ : FiniteQuadraticModule.{u}}
    (p : orthogonalGroup D₁ × orthogonalGroup D₂) : orthogonalGroup (D₁.prod D₂) :=
  let e : (D₁.prod D₂) ≃ₗ[ℤ] (D₁.prod D₂) :=
    { toFun := fun xy ↦ (p.1.1 xy.1, p.2.1 xy.2)
      map_add' := fun xy₁ xy₂ ↦ Prod.ext (p.1.1.map_add _ _) (p.2.1.map_add _ _)
      map_smul' := fun r xy ↦ Prod.ext (p.1.1.map_smul _ _) (p.2.1.map_smul _ _)
      invFun := fun xy ↦ (p.1⁻¹.1 xy.1, p.2⁻¹.1 xy.2)
      left_inv := fun xy ↦ Prod.ext (by simp) (by simp)
      right_inv := fun xy ↦ Prod.ext (by simp) (by simp) }
  ⟨e, TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun xy ↦ by
    change D₁.quadratic (p.1.1 xy.1) + D₂.quadratic (p.2.1 xy.2) =
      D₁.quadratic xy.1 + D₂.quadratic xy.2
    rw [TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup p.1.2 xy.1,
      TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup p.2.2 xy.2]⟩

lemma orthoProdPair_apply {D₁ D₂ : FiniteQuadraticModule.{u}}
    (p : orthogonalGroup D₁ × orthogonalGroup D₂) (x : D₁) (y : D₂) :
    (orthoProdPair p).1 (x, y) = (p.1.1 x, p.2.1 y) := rfl

/-- Product splitting of `O(D₁.prod D₂) ≃* O(D₁) × O(D₂)` when `|D₁|, |D₂|` are coprime. -/
noncomputable def orthoGroupProdEquiv {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂)) :
    orthogonalGroup (D₁.prod D₂) ≃* orthogonalGroup D₁ × orthogonalGroup D₂ where
  toFun g := (orthoProdLeft hcop g, orthoProdRight hcop g)
  invFun := orthoProdPair
  map_mul' g₁ g₂ := by
    ext x
    · rw [Prod.fst_mul, Subgroup.coe_mul, mul_apply_eq_comp,
        orthoProdLeft_apply, orthoProdLeft_apply, orthoProdLeft_apply,
        Subgroup.coe_mul, mul_apply_eq_comp,
        show g₂.1 (x, (0 : D₂)) = ((g₂.1 (x, 0)).1, 0) from
          Prod.ext rfl (fst_zero_of_coprime_ortho hcop g₂ x)]
    · rw [Prod.snd_mul, Subgroup.coe_mul, mul_apply_eq_comp,
        orthoProdRight_apply, orthoProdRight_apply, orthoProdRight_apply,
        Subgroup.coe_mul, mul_apply_eq_comp,
        show g₂.1 ((0 : D₁), x) = (0, (g₂.1 (0, x)).2) from
          Prod.ext (snd_zero_of_coprime_ortho hcop g₂ x) rfl]
  left_inv g := by
    ext ⟨x, y⟩
    · change ((orthoProdPair (orthoProdLeft hcop g, orthoProdRight hcop g)).1 (x, y)).1 =
        (g.1 (x, y)).1
      rw [orthoProdPair_apply, orthoProdLeft_apply]; dsimp only
      have h := g.1.map_add (x, (0 : D₂)) ((0 : D₁), y)
      rw [show (x, (0 : D₂)) + ((0 : D₁), y) = (x, y) by ext <;> simp] at h
      have h1 := congrArg Prod.fst h.symm
      rw [Prod.fst_add, snd_zero_of_coprime_ortho hcop g y, add_zero] at h1
      exact h1
    · change ((orthoProdPair (orthoProdLeft hcop g, orthoProdRight hcop g)).1 (x, y)).2 =
        (g.1 (x, y)).2
      rw [orthoProdPair_apply, orthoProdRight_apply]; dsimp only
      have h := g.1.map_add (x, (0 : D₂)) ((0 : D₁), y)
      rw [show (x, (0 : D₂)) + ((0 : D₁), y) = (x, y) by ext <;> simp] at h
      have h2 := congrArg Prod.snd h.symm
      rw [Prod.snd_add, fst_zero_of_coprime_ortho hcop g x, zero_add] at h2
      exact h2
  right_inv p := by
    ext x
    · rw [orthoProdLeft_apply, orthoProdPair_apply]
    · rw [orthoProdRight_apply, orthoProdPair_apply]

@[simp] theorem orthoGroupProdEquiv_symm_apply {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂)) (p : orthogonalGroup D₁ × orthogonalGroup D₂)
    (x : D₁) (y : D₂) :
    ((orthoGroupProdEquiv hcop).symm p).1 (x, y) = (p.1.1 x, p.2.1 y) := by
  have h : (orthoGroupProdEquiv hcop).symm p = orthoProdPair p :=
    (orthoGroupProdEquiv hcop).symm_apply_eq.mpr (by ext x <;> rfl)
  rw [h, orthoProdPair_apply]

end OrthoGroupAndProj

end Papers.arxiv_2106_03247
