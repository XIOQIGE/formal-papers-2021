module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.QMinus7Two

import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Characterization of $4$-Ovoids on $Q^-(7, 3)$ (`Theorem \ref{th:qminus73}`)

This module formalizes Theorem `\ref{th:qminus73}` from Section 4 of
Gavrilyuk–Metsch–Pavese (2021) on top of `Papers.arxiv_2111_07350.QMinus7Two`:

1. `Papers.arxiv_2111_07350.m_mem_four_five_eight_nine_of_nontrivial_isMOvoid_qminus7_three`:
   any nontrivial $m$-ovoid of $Q^-(7, 3)$ satisfies $m \in \{4, 5, 8, 9\}$.
2. `Papers.arxiv_2111_07350.exists_isOneSystem_of_four_ovoid_qminus7_three`: every $4$-ovoid of
   $Q^-(7, 3)$ is the union of the lines of a $1$-system of $Q^-(7, 3)$.
3. `Papers.arxiv_2111_07350.sdiff_isMOvoid_four_of_nine_ovoid_qminus7_three`: the complement of
   any $9$-ovoid of $Q^-(7, 3)$ is a $4$-ovoid.
4. `Papers.arxiv_2111_07350.qminus7_three_characterization`: combined characterization theorem
   on $Q^-(7, 3)$.

## Main declarations

- `Papers.arxiv_2111_07350.m_mem_four_five_eight_nine_of_nontrivial_isMOvoid_qminus7_three`,
  `Papers.arxiv_2111_07350.exists_isOneSystem_of_four_ovoid_qminus7_three`,
  `Papers.arxiv_2111_07350.sdiff_isMOvoid_four_of_nine_ovoid_qminus7_three`,
  `Papers.arxiv_2111_07350.qminus7_three_characterization`.

## Source correspondence

- `text12.tex` (`\label{sect:ineq}`, lines 994–1017):
  Theorem `\ref{th:qminus73}` on $Q^-(7, 3)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2111_07350

open Projectivization

/-! ### 1. Shared projective and finite-field helpers -/

section Helpers

private lemma finite_subspace_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (Projectivization.Subspace F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

private lemma finite_proj_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (ℙ F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  exact Quotient.finite _

private lemma ncard_biUnion_const {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {f : α → Set β} (hdisj : s.PairwiseDisjoint f) {k : ℕ}
    (hk : ∀ a ∈ s, (f a).ncard = k) :
    (⋃ a ∈ s, f a).ncard = s.ncard * k := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hsub : (⋃ a ∈ s, f a).toFinset = s.toFinset.biUnion (fun a ↦ (f a).toFinset) := by
    ext b; simp
  have hdisj' : (s.toFinset : Set α).PairwiseDisjoint (fun a ↦ (f a).toFinset) := by
    intro a ha b hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_coe, Set.mem_toFinset] at ha hb
    exact (Set.disjoint_left.mp (hdisj ha hb hne))
      (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
  rw [Set.ncard_eq_toFinset_card' _, hsub, Finset.card_biUnion hdisj']
  have hsum : ∑ a ∈ s.toFinset, (f a).toFinset.card = ∑ _a ∈ s.toFinset, k := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Set.ncard_eq_toFinset_card' _]
    exact hk a (Set.mem_toFinset.mp ha)
  rw [hsum, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card' s]

private lemma sum_subtype_ite_mem_eq_ncard_mul {α : Type*} [Finite α]
    {S T : Set α} [Fintype S] [DecidablePred (· ∈ T)] (hTS : T ⊆ S) (c : ℕ) :
    (∑ x : S, if x.1 ∈ T then c else 0) = T.ncard * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    ← Fintype.card_subtype]
  let e : {x : S // x.1 ∈ T} ≃ T :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hTS y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  classical
  cases nonempty_fintype T
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma submodule_sup_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S₁ S₂ : Projectivization.Subspace K V) : (S₁ ⊔ S₂).submodule = S₁.submodule ⊔ S₂.submodule :=
  le_antisymm (by
    have hle : S₁ ⊔ S₂ ≤ (S₁.submodule ⊔ S₂.submodule).projectivization :=
      sup_le ((Subspace.submodule.map_rel_iff).mp
        (le_sup_left.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
        ((Subspace.submodule.map_rel_iff).mp
          (le_sup_right.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
    simpa only [Subspace.submodule.apply_symm_apply] using Subspace.submodule.monotone hle)
    (sup_le (Subspace.submodule.monotone le_sup_left) (Subspace.submodule.monotone le_sup_right))

private lemma joinLine_eq_of_mem_of_ne {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P₀ R : ℙ K V} {ℓ : Projectivization.Subspace K V} (hℓ : Module.finrank K ℓ.submodule = 2)
    (hP₀ : P₀ ∈ ℓ) (hR : R ∈ ℓ) (hne : R ≠ P₀) : joinLine P₀ R = ℓ := by
  have : Module.Finite K ℓ.submodule := Module.finite_of_finrank_pos (by rw [hℓ]; omega)
  exact Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
    (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hP₀, hR⟩))
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hne.symm, hℓ])

private lemma inter_lines_eq_singleton_of_ne {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {O : Set (ℙ K V)} {P₀ : ℙ K V} (hP₀O : P₀ ∈ O) {li lj : Projectivization.Subspace K V}
    (hli_dim : Module.finrank K li.submodule = 2)
    (hlj_dim : Module.finrank K lj.submodule = 2) (hP₀i : P₀ ∈ li) (hP₀j : P₀ ∈ lj)
    (hne : li ≠ lj) :
    ((li : Set (ℙ K V)) ∩ O) ∩ ((lj : Set (ℙ K V)) ∩ O) = {P₀} := by
  ext R
  refine ⟨fun ⟨⟨hRi, _⟩, ⟨hRj, _⟩⟩ ↦ ?_, fun hR ↦ by
    subst hR; exact ⟨⟨hP₀i, hP₀O⟩, ⟨hP₀j, hP₀O⟩⟩⟩
  by_contra hRP₀
  exact hne ((joinLine_eq_of_mem_of_ne hli_dim hP₀i hRi hRP₀).symm.trans
    (joinLine_eq_of_mem_of_ne hlj_dim hP₀j hRj hRP₀))

private lemma inf_submodule_eq_of_lines_ne {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P₀ : ℙ K V} {ℓ₁ ℓ₂ : Projectivization.Subspace K V} (h₁ : Module.finrank K ℓ₁.submodule = 2)
    (h₂ : Module.finrank K ℓ₂.submodule = 2) (hP₁ : P₀ ∈ ℓ₁) (hP₂ : P₀ ∈ ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂) :
    (ℓ₁ ⊓ ℓ₂).submodule = P₀.submodule ∧ Module.finrank K (ℓ₁ ⊔ ℓ₂).submodule = 3 := by
  have : Module.Finite K ℓ₁.submodule := Module.finite_of_finrank_pos (by rw [h₁]; omega)
  have : Module.Finite K ℓ₂.submodule := Module.finite_of_finrank_pos (by rw [h₂]; omega)
  have hinf : (ℓ₁ ⊓ ℓ₂).submodule = P₀.submodule := by
    rw [Subspace.submodule_inf]
    refine (Submodule.eq_of_le_of_finrank_le
      (le_inf (submodule_le_of_mem hP₁) (submodule_le_of_mem hP₂)) ?_).symm
    by_contra hlt
    rw [P₀.finrank_submodule] at hlt
    have hle1 : ℓ₁.submodule ⊓ ℓ₂.submodule ≤ ℓ₁.submodule := inf_le_left
    have hle2 : ℓ₁.submodule ⊓ ℓ₂.submodule ≤ ℓ₂.submodule := inf_le_right
    have hfin2 : Module.finrank K ↥(ℓ₁.submodule ⊓ ℓ₂.submodule) ≤ 2 :=
      (Submodule.finrank_mono hle1).trans_eq h₁
    have heq2 : Module.finrank K ↥(ℓ₁.submodule ⊓ ℓ₂.submodule) = 2 := by omega
    have ha := Submodule.eq_of_le_of_finrank_eq hle1 (heq2.trans h₁.symm)
    have hb := Submodule.eq_of_le_of_finrank_eq hle2 (heq2.trans h₂.symm)
    exact hne (Subspace.submodule.injective (ha.symm.trans hb))
  have hgrass := Subspace.finrank_sup_add_finrank_inf_eq ℓ₁ ℓ₂
  rw [hinf, P₀.finrank_submodule, h₁, h₂] at hgrass
  exact ⟨hinf, by omega⟩

private lemma sup_subset_quadric_of_le_polar {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {S₁ S₂ : Projectivization.Subspace K V}
    (h₁ : (S₁ : Set (ℙ K V)) ⊆ projectiveQuadric Q)
    (h₂ : (S₂ : Set (ℙ K V)) ⊆ projectiveQuadric Q) (hpol : S₁ ≤ polarSubspace Q S₂) :
    ((S₁ ⊔ S₂ : Projectivization.Subspace K V) : Set (ℙ K V)) ⊆ projectiveQuadric Q := by
  rw [subset_projectiveQuadric_iff_isTotallyIsotropic, QuadraticMap.isTotallyIsotropic_iff]
  intro v hv
  rw [submodule_sup_subspace] at hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  have haQ : Q a = 0 := (subset_projectiveQuadric_iff_isTotallyIsotropic.mp h₁).apply_eq_zero ha
  have hbQ : Q b = 0 := (subset_projectiveQuadric_iff_isTotallyIsotropic.mp h₂).apply_eq_zero hb
  have hab : QuadraticMap.polar Q a b = 0 := by
    have ha_pol : a ∈ (polarSubspace Q S₂).submodule := (Subspace.submodule.monotone hpol) ha
    rw [submodule_polarSubspace, mem_polarSubmodule_iff] at ha_pol
    rw [QuadraticMap.polar_comm]
    exact ha_pol b hb
  rw [QuadraticMap.map_add Q, haQ, hbQ, hab, add_zero, add_zero]

end Helpers

/-! ### 2. Admissible $m$ values and conic point count -/

section PlaneConicAndAdmissible

/-- On $Q^-(7, 3)$ (any finite field `F` with `Nat.card F = 3`), any nontrivial `m`-ovoid satisfies
`m ∈ {4, 5, 8, 9}`. -/
theorem m_mem_four_five_eight_nine_of_nontrivial_isMOvoid_qminus7_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    (hnontriv : O.Nonempty ∧ O ≠ projectiveQuadric Q) :
    m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9 := by
  have hnt := (hO.nontrivial_iff hQ).mp hnontriv
  have hgen : generatorPointCard (Nat.card F) 3 = 13 := by rw [hF, generatorPointCard_def]; decide
  rw [hgen] at hnt
  have hge4 : 4 ≤ m := by have := add_one_le_of_isMOvoid_rank_three hQ hO hnt.1; omega
  have hmod := ellipticQuadric_mOvoid_modular hQ hO
  rw [hF, ellipticModularPoly_of_odd (by decide : Odd 3)] at hmod
  have hdvd : (4 : ℤ) ∣ (m : ℤ) ^ 2 - (m : ℤ) := by simpa using Int.modEq_zero_iff_dvd.mp hmod
  rcases (by omega : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exfalso
    have hcomp := hO.sdiff hQ; rw [hgen] at hcomp
    have h1 := add_one_le_of_isMOvoid_rank_three hQ hcomp (by omega); omega

private lemma exists_ne_zero_eq_zero_of_finite_of_finrank_eq_three
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    (Q : QuadraticForm F W) (hW : Module.finrank F W = 3) :
    ∃ v : W, v ≠ 0 ∧ Q v = 0 := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  let b := (Module.finBasis F W).reindex (finCongr hW)
  let emb : (Fin 3 → F) ≃ₗ[F] W := b.equivFun.symm
  let e₀ : Fin 3 → F := Pi.single 0 (1 : F)
  let e₁ : Fin 3 → F := Pi.single 1 (1 : F)
  let e₂ : Fin 3 → F := Pi.single 2 (1 : F)
  let Qf : QuadraticForm F (Fin 3 → F) := Q.comp emb.toLinearMap
  let f : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (Qf e₀) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (Qf e₁) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (Qf e₂) * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (QuadraticMap.polar Qf e₀ e₁) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (QuadraticMap.polar Qf e₀ e₂) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (QuadraticMap.polar Qf e₁ e₂) * MvPolynomial.X 1 * MvPolynomial.X 2
  have heval : ∀ x : Fin 3 → F, MvPolynomial.eval x f = Qf x := fun x ↦ by
    have hx : x = x 0 • e₀ + (x 1 • e₁ + x 2 • e₂) := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂]
    conv_rhs => rw [hx]
    rw [QuadraticMap.map_add Qf, QuadraticMap.map_add Qf, Qf.map_smul, Qf.map_smul, Qf.map_smul,
      QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
    simp only [f, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
    ring
  have hterm₁ (c : F) (i : Fin 3) :
      (MvPolynomial.C c * MvPolynomial.X i ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hterm₂ (c : F) (i j : Fin 3) :
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans <|
      Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_X i).le)
        (MvPolynomial.totalDegree_X j).le
  have hdeg : f.totalDegree < Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    have hle : f.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le
              ((MvPolynomial.totalDegree_add _ _).trans
                (max_le (hterm₁ _ _) (hterm₁ _ _))) (hterm₁ _ _))) (hterm₂ _ _ _)))
            (hterm₂ _ _ _))) (hterm₂ _ _ _))
    omega
  cases nonempty_fintype F
  classical
  have hdvd := char_dvd_card_solutions (K := F) (ringChar F) hdeg
  let sol₀ : {x : Fin 3 → F // MvPolynomial.eval x f = 0} := ⟨0, by rw [heval, map_zero]⟩
  have hone_lt : 1 < Fintype.card {x : Fin 3 → F // MvPolynomial.eval x f = 0} :=
    (CharP.char_is_prime F (ringChar F)).one_lt.trans_le
      (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨sol₀⟩) hdvd)
  obtain ⟨⟨u, hu⟩, hu_ne⟩ := Fintype.exists_ne_of_one_lt_card hone_lt sol₀
  have hu0 : u ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
  have hQu : Q (emb u) = 0 := by change Qf u = 0; rw [← heval u]; exact hu
  exact ⟨emb u, (map_ne_zero_iff emb emb.injective).mpr hu0, hQu⟩

private lemma ncard_projectiveQuadric_of_finrank_three_of_ker_eq_bot
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W} (hW : Module.finrank F W = 3)
    (hker : LinearMap.ker Q.polarBilin = ⊥) :
    (projectiveQuadric Q).ncard = Nat.card F + 1 := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite F
  have : Finite (ℙ F W) := Quotient.finite _
  obtain ⟨e, he0, heQ⟩ := exists_ne_zero_eq_zero_of_finite_of_finrank_eq_three Q hW
  obtain ⟨f, hfQ, hpol_ef⟩ := exists_isotropic_polar_eq_one_of_ker_eq_bot hker he0 heQ
  have hcomp := isCompl_span_hyperbolicPair_polarSubmodule Q heQ hfQ hpol_ef
  have hU_dim : Module.finrank F (polarSubmodule Q (Submodule.span F {e, f})) = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [finrank_span_hyperbolicPair heQ hfQ hpol_ef, hW] at hsum
    omega
  obtain ⟨z, hzU, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := polarSubmodule Q (Submodule.span F {e, f}))
    (fun hb ↦ by rw [hb, finrank_bot] at hU_dim; omega)
  have hpol_ez : QuadraticMap.polar Q e z = 0 :=
    (mem_polarSubmodule_iff.mp hzU) e (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
  have hpol_fz : QuadraticMap.polar Q f z = 0 :=
    (mem_polarSubmodule_iff.mp hzU) f (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
  have hspan_top : (F ∙ z) ⊔ (F ∙ e) ⊔ (F ∙ f) = ⊤ := by
    have h1 : (Submodule.span F {e, f}) ⊔
        polarSubmodule Q (Submodule.span F {e, f}) = ⊤ := hcomp.sup_eq_top
    have hU_eq : polarSubmodule Q (Submodule.span F {e, f}) = F ∙ z :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzU))
        (by rw [finrank_span_singleton hz0, hU_dim])).symm
    have hsp_eq : Submodule.span F {e, f} = (F ∙ e) ⊔ (F ∙ f) := by
      rw [← Set.singleton_union, Submodule.span_union]
    rw [hU_eq, hsp_eq] at h1
    rw [sup_comm ((F ∙ e) ⊔ (F ∙ f)) (F ∙ z)] at h1
    simpa [sup_assoc] using h1
  have hzQ : Q z ≠ 0 := fun hz0' ↦ by
    have hker_mem : z ∈ LinearMap.ker Q.polarBilin := by
      rw [LinearMap.mem_ker]
      ext w
      have hw : w ∈ (F ∙ z) ⊔ (F ∙ e) ⊔ (F ∙ f) := hspan_top ▸ Submodule.mem_top
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hu₁
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hz0',
        QuadraticMap.polar_comm Q z e, QuadraticMap.polar_comm Q z f, hpol_ez, hpol_fz]
    rw [hker, Submodule.mem_bot] at hker_mem
    exact hz0 hker_mem
  have hlin : ∀ a b c : F, a • z + b • e + c • f = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c h0 ↦ by
    have hc : c = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        heQ, hpol_ez, hpol_ef] using congrArg (fun x ↦ QuadraticMap.polar Q e x) h0
    have hb : b = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        hfQ, hpol_fz, QuadraticMap.polar_comm Q f e, hpol_ef] using
        congrArg (fun x ↦ QuadraticMap.polar Q f x) h0
    have ha : a = 0 := by
      rw [hb, hc, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at h0
      exact h0.resolve_right hz0
    exact ⟨ha, hb, hc⟩
  have hdecomp : ∀ w : W, ∃ a b c : F, w = a • z + b • e + c • f := fun w ↦ by
    have hw : w ∈ (F ∙ z) ⊔ (F ∙ e) ⊔ (F ∙ f) := hspan_top ▸ Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hu₁
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    exact ⟨a, b, c, rfl⟩
  have hQ_comb : ∀ a b c : F, Q (a • z + b • e + c • f) = a ^ 2 * Q z + b * c := fun a b c ↦ by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, Q.map_smul,
      heQ, hfQ, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm Q z e, hpol_ez, QuadraticMap.polar_comm Q z f, hpol_fz, hpol_ef]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]; ring
  have hf0 : f ≠ 0 := fun h ↦ by
    rw [h, QuadraticMap.polar_zero_right] at hpol_ef; exact one_ne_zero hpol_ef.symm
  let pf : ℙ F W := mk F f hf0
  let cMap : F → ℙ F W := fun a ↦
    mk F (a • z + (1 : F) • e + (-(a ^ 2 * Q z)) • f) (fun h ↦ one_ne_zero (hlin a 1 _ h).2.1)
  have hcMap_inj : Function.Injective cMap := fun a₁ a₂ h ↦ by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hl := hlin ((u : F) * a₂ - a₁) ((u : F) - 1)
      ((u : F) * -(a₂ ^ 2 * Q z) - -(a₁ ^ 2 * Q z)) (by
        have hu' : (u : F) • (a₂ • z + (1 : F) • e + (-(a₂ ^ 2 * Q z)) • f) -
            (a₁ • z + (1 : F) • e + (-(a₁ ^ 2 * Q z)) • f) = 0 := by
          rw [← Units.smul_def, hu, sub_self]
        convert hu' using 1; module)
    rw [sub_eq_zero.mp hl.2.1, one_mul, sub_eq_zero] at hl
    exact hl.1.symm
  have hpf_not : pf ∉ Set.range cMap := fun ⟨a, ha⟩ ↦ by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff F _ _ _ _).mp ha
    exact neg_ne_zero.mpr one_ne_zero (hlin (-a) (-1) ((u : F) - -(a ^ 2 * Q z)) (by
      have hu' : (u : F) • f - (a • z + (1 : F) • e + (-(a ^ 2 * Q z)) • f) = 0 := by
        rw [← Units.smul_def, hu, sub_self]
      convert hu' using 1; module)).2.1
  have heq : projectiveQuadric Q = insert pf (Set.range cMap) := by
    ext x
    constructor
    · intro hxQ
      obtain ⟨a, b, c, hx_eq⟩ := hdecomp x.rep
      have hQx : a ^ 2 * Q z + b * c = 0 := by
        rw [← hQ_comb, ← hx_eq]; exact mem_projectiveQuadric_iff_rep.mp hxQ
      by_cases hb : b = 0
      · subst hb
        have ha : a = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hQx)).resolve_right hzQ)
        subst ha
        have hc : c ≠ 0 := fun hc0 ↦ x.rep_ne_zero (by simp [hx_eq, hc0])
        exact Or.inl <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 c hc, by rw [hx_eq]; simp [Units.smul_def]⟩
      · refine Or.inr ⟨a / b, ?_⟩
        rw [← x.mk_rep, mk_eq_mk_iff]
        refine ⟨Units.mk0 b⁻¹ (inv_ne_zero hb), ?_⟩
        have hc_eq : b⁻¹ * c = -((a / b) ^ 2 * Q z) := by
          field_simp [hb]; linear_combination hQx
        rw [hx_eq]
        simp only [Units.smul_def, Units.val_mk0, smul_add, smul_smul, inv_mul_cancel₀ hb, hc_eq]
        rw [div_eq_mul_inv, mul_comm a b⁻¹]
    · rintro (rfl | ⟨a, rfl⟩)
      · exact (mk_mem_projectiveQuadric_iff hf0).mpr hfQ
      · exact (mk_mem_projectiveQuadric_iff _).mpr (by rw [hQ_comb]; ring)
  rw [heq, Set.ncard_insert_of_notMem hpf_not (Set.toFinite _),
    Set.ncard_range_of_injective hcMap_inj]

end PlaneConicAndAdmissible

/-! ### 3. Line-intersection contradiction for $4$-ovoids on $Q^-(7, 3)$ -/

section QMinus7ThreeProof

private lemma qminus7_three_L₂_and_L₀_card
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    (hnot : ¬ ∃ ℓ : Projectivization.Subspace F V,
      IsQuadricLine Q ℓ ∧ P₀ ∈ ℓ ∧ (ℓ : Set (ℙ F V)) ⊆ O) :
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 2}.ncard = 3 ∧
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0}.ncard = 31 := by
  classical
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by decide : 1 ≤ 3) hP₀Q
  have := finite_proj_of_elliptic hQ'
  cases nonempty_fintype (Projectivization.Subspace F V)
  cases nonempty_fintype (ℙ F (TangentQuotient Q P₀))
  let L := quadricLinesThrough Q P₀
  have hL_card : L.ncard = 112 := by
    have heq : L.ncard = (projectiveQuadric (quotientQuadricForm Q P₀ hP₀Q)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (quadricLinesThroughEquiv hP₀Q)
    rw [heq, ncard_projectiveQuadric hQ', hF]
    decide
  have ht_le2 : ∀ ℓ ∈ L, ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 ≤ 2 := by
    intro ℓ hℓ
    have hle4 : ((ℓ : Set (ℙ F V)) ∩ O).ncard ≤ 4 := by
      simpa [hF] using ncard_line_inter_le_add_one hQ hℓ
    have hne4 : ((ℓ : Set (ℙ F V)) ∩ O).ncard ≠ 4 := fun h4 ↦ by
      have hℓ_info := mem_quadricLinesThrough_iff.mp hℓ
      have hline : IsQuadricLine Q ℓ := isQuadricLine_iff.mpr ⟨hℓ_info.1, hℓ_info.2.2⟩
      exact hnot ⟨ℓ, hline, hℓ_info.2.1,
        quadricLine_subset_of_ncard_inter_eq hQ hline (by rw [hF]; exact h4)⟩
    omega
  let L₀ : Set (Projectivization.Subspace F V) := {ℓ ∈ L | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0}
  let L₁ : Set (Projectivization.Subspace F V) := {ℓ ∈ L | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 1}
  let L₂ : Set (Projectivization.Subspace F V) := {ℓ ∈ L | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 2}
  have hO' : IsMOvoid Q O (Nat.card F + 1) := by simpa [hF] using hO
  have hsum1 := sum_quadricLinesThrough_ncard_inter_sub_one hQ (by decide) hO hP₀O
  have hsum2 := sum_quadricLinesThrough_mul_pred_rank_three_eq hQ hO' hP₀O
  rw [hF, finsum_eq_sum_of_fintype] at hsum1 hsum2
  have hL₂_card : L₂.ncard = 3 := by
    have hterm : ∀ ℓ : L,
        (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) * ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1) =
          if ℓ.1 ∈ L₂ then 2 else 0 := fun ℓ ↦ by
      have hle := ht_le2 ℓ.1 ℓ.2
      by_cases h2 : ℓ.1 ∈ L₂
      · simp [h2, h2.2]
      · have hne2 : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 ≠ 2 := fun heq ↦ h2 ⟨ℓ.2, heq⟩
        rcases (by omega : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∨
            ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 = 1) with h0 | h0 <;> simp [h2, h0]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ,
      sum_subtype_ite_mem_eq_ncard_mul (fun _ (h : _ ∈ L₂) ↦ h.1) 2] at hsum2
    omega
  have hpart_count : L₀.ncard + L₁.ncard + L₂.ncard = L.ncard := by
    have hun : L₀ ∪ L₁ ∪ L₂ = L := by
      ext ℓ
      dsimp only [L₀, L₁, L₂]
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun h ↦ ?_⟩
      have hle := ht_le2 ℓ h
      rcases (by omega : ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∨
          ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 1 ∨
          ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 2) with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨h, h0⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
    have hd01 : Disjoint L₀ L₁ := Set.disjoint_left.mpr fun ℓ h0 h1 ↦ by
      have ha := h0.2; have hb := h1.2; omega
    have hd012 : Disjoint (L₀ ∪ L₁) L₂ := Set.disjoint_left.mpr fun ℓ h01 h2 ↦ by
      have hc := h2.2
      rcases h01 with h0 | h1
      · have ha := h0.2; omega
      · have hb := h1.2; omega
    rw [← hun, Set.ncard_union_eq hd012 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd01 (Set.toFinite _) (Set.toFinite _)]
  have hsum1_eval : L₁.ncard + 2 * L₂.ncard = 84 := by
    have hterm : ∀ ℓ : L, ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 =
        (if ℓ.1 ∈ L₁ then 1 else 0) + (if ℓ.1 ∈ L₂ then 2 else 0) := fun ℓ ↦ by
      have hle := ht_le2 ℓ.1 ℓ.2
      by_cases h1 : ℓ.1 ∈ L₁
      · have hnot2 : ℓ.1 ∉ L₂ := fun h2 ↦ by have ha := h1.2; have hb := h2.2; omega
        simp [h1, hnot2, h1.2]
      · by_cases h2 : ℓ.1 ∈ L₂
        · simp [h1, h2, h2.2]
        · have h0 : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 = 0 := by
            by_contra hnz
            rcases (by omega : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 = 1 ∨
                ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 = 2) with ha | hb
            · exact h1 ⟨ℓ.2, ha⟩
            · exact h2 ⟨ℓ.2, hb⟩
          simp [h1, h2, h0]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib,
      sum_subtype_ite_mem_eq_ncard_mul (fun _ (h : _ ∈ L₁) ↦ h.1) 1,
      sum_subtype_ite_mem_eq_ncard_mul (fun _ (h : _ ∈ L₂) ↦ h.1) 2, mul_one] at hsum1
    omega
  have hL₀_card : L₀.ncard = 31 := by omega
  exact ⟨hL₂_card, hL₀_card⟩

private lemma qminus7_three_ncard_linesThrough_le_generator
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q) {P₀ : ℙ F V}
    (hP₀Q : P₀ ∈ projectiveQuadric Q) {G : Projectivization.Subspace F V}
    (hG : IsQuadricGenerator Q G) (hP₀G : P₀ ∈ G) :
    {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ G}.ncard = Nat.card F + 1 := by
  have := finite_subspace_of_elliptic hQ
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by decide : 1 ≤ 3) hP₀Q
  have := finite_proj_of_elliptic hQ'
  let Q' := quotientQuadricForm Q P₀ hP₀Q
  let G' := quotientGeneratorEquiv (r := 2) hQ hP₀Q ⟨G, hG, hP₀G⟩
  have hG'_info := (isQuadricGenerator_iff_subset_and_finrank hQ').mp G'.2
  have hG'_line : IsQuadricLine Q' G'.1 :=
    isQuadricLine_iff.mpr ⟨by simpa using hG'_info.2, hG'_info.1⟩
  have hM_equiv : {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ G} ≃
      (G'.1 : Set (ℙ F (TangentQuotient Q P₀))) :=
    { toFun := fun ℓ ↦ ⟨(quadricLinesThroughEquiv hP₀Q ⟨ℓ.1, ℓ.2.1⟩).1, by
        rw [← Set.singleton_subset_iff, ← Subspace.span_le_subspace_iff,
          ← Subspace.submodule.map_rel_iff, Subspace.submodule_span_singleton,
          submodule_quadricLinesThroughEquiv_apply, submodule_quotientGeneratorEquiv_apply]
        exact Submodule.map_mono (Submodule.comap_mono (Subspace.submodule.monotone ℓ.2.2))⟩
      invFun := fun x ↦
        have hxQ : x.1 ∈ projectiveQuadric Q' := hG'_info.1 x.2
        have hx_le : ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).1 ≤ G := by
          have hℓQ₀ : ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).1.submodule ≤
              polarSubmodule Q P₀.submodule :=
            (Subspace.submodule.monotone (quadricLinesThrough_le_pointPolarHyperplane hP₀Q
              ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).2)).trans_eq
              (submodule_pointPolarHyperplane Q P₀)
          have hx_sub : x.1.submodule ≤ G'.1.submodule := submodule_le_of_mem x.2
          have hmap_eq := submodule_quadricLinesThroughEquiv_apply hP₀Q
            ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩)
          have hxx : (quadricLinesThroughEquiv hP₀Q
              ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩) :
              ℙ F (TangentQuotient Q P₀)) = x.1 :=
            congrArg Subtype.val ((quadricLinesThroughEquiv hP₀Q).apply_symm_apply ⟨x.1, hxQ⟩)
          rw [hxx] at hmap_eq
          rw [hmap_eq, Submodule.map_le_iff_le_comap] at hx_sub
          have hsub2 : ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).1.submodule ≤
              G.submodule := by
            have hGG' : G = ((quotientGeneratorEquiv (r := 2) hQ hP₀Q).symm ⟨G'.1, G'.2⟩).1 := by
              simp only [G']
              exact congrArg Subtype.val ((quotientGeneratorEquiv (r := 2) hQ hP₀Q).symm_apply_apply
                ⟨G, hG, hP₀G⟩).symm
            rw [hGG', submodule_quotientGeneratorEquiv_symm_apply,
              ← (Submodule.map_comap_subtype (polarSubmodule Q P₀.submodule)
                ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).1.submodule).trans
                (inf_eq_right.mpr hℓQ₀)]
            exact Submodule.map_mono hx_sub
          exact (Subspace.submodule.map_rel_iff).mp hsub2
        ⟨((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).1,
          ((quadricLinesThroughEquiv hP₀Q).symm ⟨x.1, hxQ⟩).2, hx_le⟩
      left_inv := fun ℓ ↦ Subtype.ext <|
        congrArg (fun z : quadricLinesThrough Q P₀ ↦ z.1)
          ((quadricLinesThroughEquiv hP₀Q).symm_apply_apply ⟨ℓ.1, ℓ.2.1⟩)
      right_inv := fun x ↦ Subtype.ext <|
        congrArg (fun z : projectiveQuadric Q' ↦ z.1)
          ((quadricLinesThroughEquiv hP₀Q).apply_symm_apply ⟨x.1, hG'_info.1 x.2⟩) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr hM_equiv, Nat.card_coe_set_eq,
    ncard_isQuadricLine hG'_line]

private lemma qminus7_three_S_card
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {ℓi : Projectivization.Subspace F V} (hℓi : ℓi ∈ quadricLinesThrough Q P₀)
    (hℓi3 : ((ℓi : Set (ℙ F V)) ∩ O).ncard = 3) :
    {ℓ ∈ quadricLinesThrough Q P₀ |
      ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∧ ℓ ≤ polarSubspace Q ℓi}.ncard = 20 := by
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hℓi_info := mem_quadricLinesThrough_iff.mp hℓi
  let L₀ : Set (Projectivization.Subspace F V) :=
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0}
  let B : Set (Projectivization.Subspace F V) :=
    {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ ℓi ≤ G}
  have hB_card : B.ncard = 10 := by
    have h := ncard_isQuadricGenerator_through_line hQ (by decide : 2 ≤ 3) hP₀Q hℓi
    dsimp only [B]; rw [h, hF]; decide
  let fib : Projectivization.Subspace F V → Set (Projectivization.Subspace F V) :=
    fun G ↦ {ℓ ∈ L₀ | ℓ ≤ G}
  have hS_part : {ℓ ∈ quadricLinesThrough Q P₀ |
      ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∧ ℓ ≤ polarSubspace Q ℓi} = ⋃ G ∈ B, fib G := by
    ext ℓ
    simp only [fib, B, L₀, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hℓQ, hℓ0, hℓpol⟩ ↦ ?_, fun ⟨G, ⟨hG, hℓiG⟩, ⟨hℓQ, hℓ0⟩, hℓG⟩ ↦ ⟨hℓQ, hℓ0, ?_⟩⟩
    · have hℓne : ℓ ≠ ℓi := fun h ↦ by rw [h, hℓi3] at hℓ0; omega
      have hℓ_info := mem_quadricLinesThrough_iff.mp hℓQ
      have hdim := (inf_submodule_eq_of_lines_ne hℓ_info.1 hℓi_info.1
        hℓ_info.2.1 hℓi_info.2.1 hℓne).2
      have hsupQ := sup_subset_quadric_of_le_polar hℓ_info.2.2 hℓi_info.2.2 hℓpol
      refine ⟨ℓ ⊔ ℓi, ⟨(isQuadricGenerator_iff_subset_and_finrank hQ).mpr ⟨hsupQ, hdim⟩,
        le_sup_right⟩, ⟨hℓQ, hℓ0⟩, le_sup_left⟩
    · have hGti : Q.IsTotallyIsotropic G.submodule := hG.prop
      intro P hP
      rw [mem_polarSubspace_iff]
      intro R hR u hu v hv
      exact hGti.polar_eq_zero (submodule_le_of_mem (hℓiG hR) hu) (submodule_le_of_mem (hℓG hP) hv)
  have hB_disj : B.PairwiseDisjoint fib := by
    intro G₁ hG₁ G₂ hG₂ hGne
    rw [Function.onFun, Set.disjoint_left]
    rintro ℓ ⟨hℓL₀, hℓG₁⟩ ⟨_, hℓG₂⟩
    have hℓne : ℓ ≠ ℓi := fun h ↦ by have := hℓL₀.2; rw [h, hℓi3] at this; omega
    have hℓ_info := mem_quadricLinesThrough_iff.mp hℓL₀.1
    have hsup_dim := (inf_submodule_eq_of_lines_ne hℓ_info.1 hℓi_info.1
      hℓ_info.2.1 hℓi_info.2.1 hℓne).2
    have hG₁_dim := ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG₁.1).2
    have hG₂_dim := ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG₂.1).2
    have : Module.Finite F G₁.submodule := Module.finite_of_finrank_pos (by rw [hG₁_dim]; omega)
    have : Module.Finite F G₂.submodule := Module.finite_of_finrank_pos (by rw [hG₂_dim]; omega)
    have heq₁ : ℓ ⊔ ℓi = G₁ := Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq
        (Subspace.submodule.monotone (sup_le hℓG₁ hG₁.2)) (hsup_dim.trans hG₁_dim.symm)
    have heq₂ : ℓ ⊔ ℓi = G₂ := Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq
        (Subspace.submodule.monotone (sup_le hℓG₂ hG₂.2)) (hsup_dim.trans hG₂_dim.symm)
    exact hGne (heq₁.symm.trans heq₂)
  have hfib_card : ∀ G ∈ B, (fib G).ncard = 2 := fun G hG ↦ by
    have hG_info := (isQuadricGenerator_iff_subset_and_finrank hQ).mp hG.1
    have hGO : ((G : Set (ℙ F V)) ∩ O).ncard = 4 := hO.2 G hG.1
    have hsub_O : (ℓi : Set (ℙ F V)) ∩ O ⊆ (G : Set (ℙ F V)) ∩ O :=
      Set.inter_subset_inter_left O hG.2
    have hdiff_O : (((G : Set (ℙ F V)) ∩ O) \ (ℓi : Set (ℙ F V))).ncard = 1 := by
      have hdiff_eq : ((G : Set (ℙ F V)) ∩ O) \ (ℓi : Set (ℙ F V)) =
          ((G : Set (ℙ F V)) ∩ O) \ ((ℓi : Set (ℙ F V)) ∩ O) := by
        ext R; simp only [Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe]; tauto
      rw [hdiff_eq, Set.ncard_sdiff hsub_O (Set.toFinite _), hGO, hℓi3]
    obtain ⟨RG, hRG⟩ := Set.ncard_eq_one.mp hdiff_O
    have hRG_in : RG ∈ ((G : Set (ℙ F V)) ∩ O) \ (ℓi : Set (ℙ F V)) := by rw [hRG]; rfl
    have hRG_ne : RG ≠ P₀ := fun h ↦ hRG_in.2 (h ▸ hℓi_info.2.1)
    let ℓRG := joinLine P₀ RG
    have hℓRG_in : ℓRG ∈ quadricLinesThrough Q P₀ :=
      mem_quadricLinesThrough_iff.mpr
        ⟨finrank_submodule_joinLine_eq_two_iff.mpr hRG_ne.symm, mem_joinLine_left P₀ RG,
          (SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨hG.2 hℓi_info.2.1, hRG_in.1.1⟩)).trans
            hG_info.1⟩
    have hℓRG_le : ℓRG ≤ G := joinLine_le_iff.mpr ⟨hG.2 hℓi_info.2.1, hRG_in.1.1⟩
    have hℓRG_ne : ℓRG ≠ ℓi := fun h ↦ hRG_in.2 (h ▸ mem_joinLine_right P₀ RG)
    let M : Set (Projectivization.Subspace F V) := {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ G}
    have hM_card : M.ncard = 4 := by
      rw [show M = {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ G} from rfl,
        qminus7_three_ncard_linesThrough_le_generator hQ hP₀Q hG.1 (hG.2 hℓi_info.2.1), hF]
    have hfib_eq : fib G = M \ {ℓi, ℓRG} := by
      ext ℓ
      simp only [fib, M, L₀, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      refine ⟨fun ⟨⟨hℓQ, _⟩, hℓG⟩ ↦ ⟨⟨hℓQ, hℓG⟩, ?_, ?_⟩,
        fun ⟨⟨hℓQ, hℓG⟩, hne1, hne2⟩ ↦ ⟨⟨hℓQ, ?_⟩, hℓG⟩⟩
      · rintro rfl; omega
      · rintro rfl
        have h2le : 2 ≤ ((ℓRG : Set (ℙ F V)) ∩ O).ncard := by
          have : ({P₀, RG} : Set (ℙ F V)) ⊆ (ℓRG : Set (ℙ F V)) ∩ O :=
            Set.pair_subset ⟨mem_joinLine_left P₀ RG, hP₀O⟩ ⟨mem_joinLine_right P₀ RG, hRG_in.1.2⟩
          have hs := Set.ncard_le_ncard this (Set.toFinite _)
          rwa [Set.ncard_pair hRG_ne.symm] at hs
        omega
      · have hsub_O : (ℓ : Set (ℙ F V)) ∩ O ⊆ {P₀} := by
          rintro R ⟨hRℓ, hRO⟩
          by_contra hRP₀
          have hℓ_info := mem_quadricLinesThrough_iff.mp hℓQ
          have hjoin_ℓ := joinLine_eq_of_mem_of_ne hℓ_info.1 hℓ_info.2.1 hRℓ hRP₀
          by_cases hRℓi : R ∈ ℓi
          · exact hne1 (hjoin_ℓ.symm.trans
              (joinLine_eq_of_mem_of_ne hℓi_info.1 hℓi_info.2.1 hRℓi hRP₀))
          · have hR_diff : R ∈ ((G : Set (ℙ F V)) ∩ O) \ (ℓi : Set (ℙ F V)) :=
              ⟨⟨hℓG hRℓ, hRO⟩, hRℓi⟩
            rw [hRG, Set.mem_singleton_iff] at hR_diff
            rw [hR_diff] at hjoin_ℓ
            exact hne2 hjoin_ℓ.symm
        have heq1 : (ℓ : Set (ℙ F V)) ∩ O = {P₀} :=
          Set.Subset.antisymm hsub_O
            (Set.singleton_subset_iff.mpr ⟨(mem_quadricLinesThrough_iff.mp hℓQ).2.1, hP₀O⟩)
        rw [heq1, Set.ncard_singleton]
    have hpair_sub : {ℓi, ℓRG} ⊆ M := Set.pair_subset ⟨hℓi, hG.2⟩ ⟨hℓRG_in, hℓRG_le⟩
    rw [hfib_eq, Set.ncard_sdiff hpair_sub (Set.toFinite _), hM_card,
      Set.ncard_pair hℓRG_ne.symm]
  rw [hS_part, ncard_biUnion_const hB_disj hfib_card, hB_card]

private lemma qminus7_three_plane_inter_quadric
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {li lj : Projectivization.Subspace F V} (hli : li ∈ quadricLinesThrough Q P₀)
    (hlj : lj ∈ quadricLinesThrough Q P₀) (hli_ne : li ≠ lj)
    (hli3 : ((li : Set (ℙ F V)) ∩ O).ncard = 3)
    (hlj3 : ((lj : Set (ℙ F V)) ∩ O).ncard = 3) :
    (((li ⊔ lj : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ projectiveQuadric Q) =
        (li : Set (ℙ F V)) ∪ (lj : Set (ℙ F V)) ∧
      Module.finrank F (li ⊔ lj).submodule = 3 ∧
      ¬ (li ≤ polarSubspace Q lj) := by
  have := finite_proj_of_elliptic hQ
  have hli_info := mem_quadricLinesThrough_iff.mp hli
  have hlj_info := mem_quadricLinesThrough_iff.mp hlj
  have hσ_dim := (inf_submodule_eq_of_lines_ne hli_info.1 hlj_info.1
    hli_info.2.1 hlj_info.2.1 hli_ne).2
  have hnle : ¬ li ≤ polarSubspace Q lj := by
    intro hle
    have hσQ := sup_subset_quadric_of_le_polar hli_info.2.2 hlj_info.2.2 hle
    have hσ_gen : IsQuadricGenerator Q (li ⊔ lj) :=
      (isQuadricGenerator_iff_subset_and_finrank hQ).mpr ⟨hσQ, hσ_dim⟩
    have hσO : (((li ⊔ lj : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ O).ncard = 4 :=
      hO.2 _ hσ_gen
    have hsub : ((li : Set (ℙ F V)) ∩ O) ∪ ((lj : Set (ℙ F V)) ∩ O) ⊆
        ((li ⊔ lj : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ O :=
      Set.union_subset (Set.inter_subset_inter_left O (SetLike.coe_subset_coe.mpr le_sup_left))
        (Set.inter_subset_inter_left O (SetLike.coe_subset_coe.mpr le_sup_right))
    have hinter_eq := inter_lines_eq_singleton_of_ne hP₀O hli_info.1 hlj_info.1
      hli_info.2.1 hlj_info.2.1 hli_ne
    have hu := Set.ncard_union_add_ncard_inter ((li : Set (ℙ F V)) ∩ O) ((lj : Set (ℙ F V)) ∩ O)
      (Set.toFinite _) (Set.toFinite _)
    rw [hinter_eq, Set.ncard_singleton, hli3, hlj3] at hu
    have hle_c := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hσO
    omega
  have hnot_sub : ¬ li.submodule ≤ polarSubmodule Q lj.submodule := fun hsub ↦
    hnle ((Subspace.submodule.map_rel_iff).mp (by rwa [submodule_polarSubspace]))
  rw [← SetLike.coe_subset_coe, Set.not_subset] at hnot_sub
  obtain ⟨vi, hvi_li, hvi_pol⟩ := hnot_sub
  rw [SetLike.mem_coe, mem_polarSubmodule_iff] at hvi_pol
  push Not at hvi_pol
  obtain ⟨vj, hvj_lj, hvij⟩ := hvi_pol
  have hli_ti : Q.IsTotallyIsotropic li.submodule :=
    subset_projectiveQuadric_iff_isTotallyIsotropic.mp hli_info.2.2
  have hlj_ti : Q.IsTotallyIsotropic lj.submodule :=
    subset_projectiveQuadric_iff_isTotallyIsotropic.mp hlj_info.2.2
  have hvi_not_P₀ : vi ∉ P₀.submodule := fun hmem ↦
    hvij (hlj_ti.polar_eq_zero hvj_lj (submodule_le_of_mem hlj_info.2.1 hmem))
  have hvj_not_P₀ : vj ∉ P₀.submodule := fun hmem ↦
    hvij (hli_ti.polar_eq_zero (submodule_le_of_mem hli_info.2.1 hmem) hvi_li)
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : FiniteDimensional F li.submodule :=
    Module.finite_of_finrank_pos (by rw [hli_info.1]; omega)
  have : FiniteDimensional F lj.submodule :=
    Module.finite_of_finrank_pos (by rw [hlj_info.1]; omega)
  have hli_eq : li.submodule = P₀.submodule ⊔ (F ∙ vi) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (sup_le (submodule_le_of_mem hli_info.2.1)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvi_li))) ?_).symm
    rw [P₀.submodule_eq] at hvi_not_P₀ ⊢
    rw [Submodule.finrank_sup_span_singleton hvi_not_P₀, ← P₀.submodule_eq,
      P₀.finrank_submodule, hli_info.1]
  have hlj_eq : lj.submodule = P₀.submodule ⊔ (F ∙ vj) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (sup_le (submodule_le_of_mem hlj_info.2.1)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvj_lj))) ?_).symm
    rw [P₀.submodule_eq] at hvj_not_P₀ ⊢
    rw [Submodule.finrank_sup_span_singleton hvj_not_P₀, ← P₀.submodule_eq,
      P₀.finrank_submodule, hlj_info.1]
  refine ⟨?_, hσ_dim, hnle⟩
  ext R
  refine ⟨fun ⟨hRσ, hRQ⟩ ↦ ?_, fun hR ↦ ?_⟩
  · have hR_mk : mk F R.rep R.rep_ne_zero ∈ (li ⊔ lj) := by
      simpa only [R.mk_rep, SetLike.mem_coe] using hRσ
    have hRw : R.rep ∈ (li ⊔ lj).submodule :=
      (Subspace.mem_submodule_iff (li ⊔ lj) R.rep_ne_zero).mpr hR_mk
    rw [submodule_sup_subspace, hli_eq, hlj_eq] at hRw
    obtain ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩ := Submodule.mem_sup.mp hRw
    obtain ⟨u₁, hu₁, t₁, ht₁, rfl⟩ := Submodule.mem_sup.mp hx₁
    obtain ⟨u₂, hu₂, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp hx₂
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp ht₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht₂
    have hu12 : u₁ + u₂ ∈ P₀.submodule := P₀.submodule.add_mem hu₁ hu₂
    have hpol_u_vi : QuadraticMap.polar Q (u₁ + u₂) vi = 0 :=
      hli_ti.polar_eq_zero (submodule_le_of_mem hli_info.2.1 hu12) hvi_li
    have hpol_u_vj : QuadraticMap.polar Q (u₁ + u₂) vj = 0 :=
      hlj_ti.polar_eq_zero (submodule_le_of_mem hlj_info.2.1 hu12) hvj_lj
    have hQR : Q R.rep = 0 := mem_projectiveQuadric_iff_rep.mp hRQ
    have hRrep : R.rep = (u₁ + u₂) + b • vi + c • vj := by rw [← hx_eq]; module
    have hQexp : Q R.rep = b * c * QuadraticMap.polar Q vj vi := by
      rw [hRrep, QuadraticMap.map_add Q, QuadraticMap.map_add Q, Q.map_smul, Q.map_smul,
        hli_ti.apply_eq_zero (submodule_le_of_mem hli_info.2.1 hu12),
        hli_ti.apply_eq_zero hvi_li, hlj_ti.apply_eq_zero hvj_lj]
      simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, hpol_u_vi, hpol_u_vj, QuadraticMap.polar_comm Q vi vj,
        smul_eq_mul, mul_zero, add_zero, zero_add]
      ring
    rw [hQR] at hQexp
    have hbc : b = 0 ∨ c = 0 :=
      mul_eq_zero.mp ((mul_eq_zero.mp hQexp.symm).resolve_right hvij)
    rcases hbc with rfl | rfl
    · right
      rw [← R.mk_rep, SetLike.mem_coe, ← Subspace.mem_submodule_iff lj R.rep_ne_zero, hlj_eq,
        hRrep, zero_smul, add_zero]
      exact Submodule.add_mem_sup hu12
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self vj))
    · left
      rw [← R.mk_rep, SetLike.mem_coe, ← Subspace.mem_submodule_iff li R.rep_ne_zero, hli_eq,
        hRrep, zero_smul, add_zero]
      exact Submodule.add_mem_sup hu12
        (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self vi))
  · rcases hR with hR | hR
    · exact ⟨(le_sup_left : li ≤ li ⊔ lj) hR, hli_info.2.2 hR⟩
    · exact ⟨(le_sup_right : lj ≤ li ⊔ lj) hR, hlj_info.2.2 hR⟩

private lemma qminus7_three_ncard_linesThrough_le_polar_eq
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V}
    {P₀ : ℙ F V} (hP₀Q : P₀ ∈ projectiveQuadric Q)
    (W : Projectivization.Subspace F V) (W' : Projectivization.Subspace F (TangentQuotient Q P₀))
    (hW_le : W.submodule ≤ polarSubmodule Q P₀.submodule)
    (hW'_sub : W'.submodule =
      (W.submodule.comap (polarSubmodule Q P₀.submodule).subtype).map
        (P₀.submodule.comap (polarSubmodule Q P₀.submodule).subtype).mkQ) :
    {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ polarSubspace Q W}.ncard =
      ((polarSubspace (quotientQuadricForm Q P₀ hP₀Q) W' :
        Set (ℙ F (TangentQuotient Q P₀))) ∩
        projectiveQuadric (quotientQuadricForm Q P₀ hP₀Q)).ncard := by
  let Q₀ := polarSubmodule Q P₀.submodule
  let N₀ := P₀.submodule.comap Q₀.subtype
  let Q' := quotientQuadricForm Q P₀ hP₀Q
  let K' : Set (ℙ F (TangentQuotient Q P₀)) := (polarSubspace Q' W' : Set _) ∩ projectiveQuadric Q'
  let φ : {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ polarSubspace Q W} ≃ K' :=
    { toFun := fun ℓ ↦ ⟨(quadricLinesThroughEquiv hP₀Q ⟨ℓ.1, ℓ.2.1⟩).1, ⟨by
        rw [SetLike.mem_coe, mem_polarSubspace_iff]
        intro A hA
        have hA_sub : A.submodule ≤ W'.submodule := submodule_le_of_mem hA
        rw [hW'_sub] at hA_sub
        have hℓ_sub_eq : (quadricLinesThroughEquiv hP₀Q ⟨ℓ.1, ℓ.2.1⟩).1.submodule =
            (ℓ.1.submodule.comap Q₀.subtype).map N₀.mkQ :=
          submodule_quadricLinesThroughEquiv_apply hP₀Q ⟨ℓ.1, ℓ.2.1⟩
        rw [arePolarOrthogonal_iff]
        intro u hu v hv
        rw [hℓ_sub_eq, Submodule.mem_map] at hv
        obtain ⟨y, hy, rfl⟩ := hv
        have hu' : u ∈ (W.submodule.comap Q₀.subtype).map N₀.mkQ := hA_sub hu
        rw [Submodule.mem_map] at hu'
        obtain ⟨x, hx, rfl⟩ := hu'
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, polar_quotientQuadricForm_mk]
        have hy_pol : y.1 ∈ (polarSubspace Q W).submodule :=
          (Subspace.submodule.monotone ℓ.2.2) hy
        rw [submodule_polarSubspace, mem_polarSubmodule_iff] at hy_pol
        exact hy_pol x.1 hx,
        (quadricLinesThroughEquiv hP₀Q ⟨ℓ.1, ℓ.2.1⟩).2⟩⟩
      invFun := fun y ↦
        let ℓp := (quadricLinesThroughEquiv hP₀Q).symm ⟨y.1, y.2.2⟩
        ⟨ℓp.1, ℓp.2, by
          rw [← Subspace.submodule.map_rel_iff, submodule_polarSubspace]
          intro v hv
          rw [mem_polarSubmodule_iff]
          intro w hw
          have hvQ₀ : v ∈ Q₀ :=
            ((Subspace.submodule.monotone
              (quadricLinesThrough_le_pointPolarHyperplane hP₀Q ℓp.2)).trans_eq
              (submodule_pointPolarHyperplane Q P₀)) hv
          have hwQ₀ : w ∈ Q₀ := hW_le hw
          have hy_pol := y.2.1
          rw [SetLike.mem_coe, mem_polarSubspace_iff] at hy_pol
          have hx_mem : Submodule.Quotient.mk ⟨w, hwQ₀⟩ ∈ W'.submodule := by
            rw [hW'_sub, Submodule.mem_map]
            exact ⟨⟨w, hwQ₀⟩, hw, rfl⟩
          by_cases hw_mk : (Submodule.Quotient.mk ⟨w, hwQ₀⟩ : TangentQuotient Q P₀) = 0
          · rw [Submodule.Quotient.mk_eq_zero] at hw_mk
            have hwP₀ : w ∈ P₀.submodule := hw_mk
            rw [P₀.submodule_eq] at hwP₀
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwP₀
            rw [QuadraticMap.polar_smul_left,
              (mem_polarSubmodule_iff.mp hvQ₀) P₀.rep
                (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self _), smul_zero]
          · have hy_eq : (quadricLinesThroughEquiv hP₀Q ℓp : ℙ F (TangentQuotient Q P₀)) = y.1 :=
              congrArg Subtype.val ((quadricLinesThroughEquiv hP₀Q).apply_symm_apply ⟨y.1, y.2.2⟩)
            have hpol := arePolarOrthogonal_iff.mp
              (hy_pol _ ((Subspace.mem_submodule_iff W' hw_mk).mp hx_mem))
              (Submodule.Quotient.mk ⟨w, hwQ₀⟩)
              (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _)
              (Submodule.Quotient.mk ⟨v, hvQ₀⟩)
              (by
                rw [← hy_eq, submodule_quadricLinesThroughEquiv_apply, Submodule.mem_map]
                exact ⟨⟨v, hvQ₀⟩, hv, rfl⟩)
            rwa [polar_quotientQuadricForm_mk] at hpol⟩
      left_inv := fun ℓ ↦ Subtype.ext <|
        congrArg (fun z : quadricLinesThrough Q P₀ ↦ z.1)
          ((quadricLinesThroughEquiv hP₀Q).symm_apply_apply ⟨ℓ.1, ℓ.2.1⟩)
      right_inv := fun y ↦ Subtype.ext <|
        congrArg (fun z : projectiveQuadric Q' ↦ z.1)
          ((quadricLinesThroughEquiv hP₀Q).apply_symm_apply ⟨y.1, y.2.2⟩) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ, Nat.card_coe_set_eq]

private lemma qminus7_three_Sij_card
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {li lj : Projectivization.Subspace F V} (hli : li ∈ quadricLinesThrough Q P₀)
    (hlj : lj ∈ quadricLinesThrough Q P₀) (hli_ne : li ≠ lj)
    (hli3 : ((li : Set (ℙ F V)) ∩ O).ncard = 3)
    (hlj3 : ((lj : Set (ℙ F V)) ∩ O).ncard = 3) :
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∧
      ℓ ≤ polarSubspace Q li ∧ ℓ ≤ polarSubspace Q lj}.ncard = 10 := by
  have := finite_proj_of_elliptic hQ
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by decide : 1 ≤ 3) hP₀Q
  let Q' := quotientQuadricForm Q P₀ hP₀Q
  have hli_info := mem_quadricLinesThrough_iff.mp hli
  have hlj_info := mem_quadricLinesThrough_iff.mp hlj
  obtain ⟨hσQ, hσ_dim, hnle⟩ :=
    qminus7_three_plane_inter_quadric hQ hO hP₀O hli hlj hli_ne hli3 hlj3
  have hσO_card : (((li ⊔ lj : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ O).ncard = 5 := by
    have hset : (((li ⊔ lj : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ O) =
        ((li : Set (ℙ F V)) ∩ O) ∪ ((lj : Set (ℙ F V)) ∩ O) := by
      ext R
      refine ⟨fun ⟨hRσ, hRO⟩ ↦ ?_, fun hR ↦ ?_⟩
      · have hRQ : R ∈ ((li ⊔ lj : Projectivization.Subspace F V) : Set (ℙ F V)) ∩
            projectiveQuadric Q := ⟨hRσ, hO.1 hRO⟩
        rw [hσQ] at hRQ
        rcases hRQ with h | h
        · exact Or.inl ⟨h, hRO⟩
        · exact Or.inr ⟨h, hRO⟩
      · rcases hR with ⟨hR, hRO⟩ | ⟨hR, hRO⟩
        · exact ⟨(le_sup_left : li ≤ li ⊔ lj) hR, hRO⟩
        · exact ⟨(le_sup_right : lj ≤ li ⊔ lj) hR, hRO⟩
    have hinter_eq := inter_lines_eq_singleton_of_ne hP₀O hli_info.1 hlj_info.1
      hli_info.2.1 hlj_info.2.1 hli_ne
    rw [hset]
    have hu := Set.ncard_union_add_ncard_inter ((li : Set (ℙ F V)) ∩ O) ((lj : Set (ℙ F V)) ∩ O)
      (Set.toFinite _) (Set.toFinite _)
    rw [hinter_eq, Set.ncard_singleton, hli3, hlj3] at hu
    omega
  have hpol_id := ncard_polarSubspace_inter_of_isMOvoid hQ (by decide) hO (j := 2) (by decide)
    hσ_dim (L := li ⊔ lj)
  rw [hσO_card, hF] at hpol_id
  have hP₀_in : P₀ ∈ (polarSubspace Q (li ⊔ lj) : Set (ℙ F V)) ∩ O := by
    refine ⟨?_, hP₀O⟩
    rw [polarSubspace_sup, Subspace.coe_inf]
    exact ⟨mem_polarSubspace_iff.mpr fun R hR ↦ arePolarOrthogonal_symm
          (mem_pointPolarHyperplane_iff.mp
            (quadricLinesThrough_le_pointPolarHyperplane hP₀Q hli hR)),
      mem_polarSubspace_iff.mpr fun R hR ↦ arePolarOrthogonal_symm
        (mem_pointPolarHyperplane_iff.mp (quadricLinesThrough_le_pointPolarHyperplane hP₀Q hlj hR))⟩
  have hpol_eq : (polarSubspace Q (li ⊔ lj) : Set (ℙ F V)) ∩ O = {P₀} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hP₀_in)
      (by rw [Set.ncard_singleton]; omega) (Set.toFinite _)).symm
  have hset_bij : {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∧
        ℓ ≤ polarSubspace Q li ∧ ℓ ≤ polarSubspace Q lj} =
      {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ polarSubspace Q (li ⊔ lj)} := by
    ext ℓ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hℓQ, _, hℓi, hℓj⟩ ↦
        ⟨hℓQ, show ℓ ≤ polarSubspace Q (li ⊔ lj) from fun R hR ↦ by
          rw [← SetLike.mem_coe, polarSubspace_sup, Subspace.coe_inf]
          exact ⟨hℓi hR, hℓj hR⟩⟩,
      fun ⟨hℓQ, hℓpol⟩ ↦ ?_⟩
    have hℓi : ℓ ≤ polarSubspace Q li := hℓpol.trans (polarSubspace_antitone Q le_sup_left)
    have hℓj : ℓ ≤ polarSubspace Q lj := hℓpol.trans (polarSubspace_antitone Q le_sup_right)
    have hsub : (ℓ : Set (ℙ F V)) ∩ O ⊆ {P₀} := fun R ⟨hRℓ, hRO⟩ ↦ by
      have hmem : R ∈ (polarSubspace Q (li ⊔ lj) : Set (ℙ F V)) ∩ O :=
        ⟨by rw [polarSubspace_sup, Subspace.coe_inf]; exact ⟨hℓi hRℓ, hℓj hRℓ⟩, hRO⟩
      rwa [hpol_eq, Set.mem_singleton_iff] at hmem
    have heq1 : (ℓ : Set (ℙ F V)) ∩ O = {P₀} :=
      Set.Subset.antisymm hsub
        (Set.singleton_subset_iff.mpr ⟨(mem_quadricLinesThrough_iff.mp hℓQ).2.1, hP₀O⟩)
    exact ⟨hℓQ, by rw [heq1, Set.ncard_singleton], hℓi, hℓj⟩
  let xi := quadricLinesThroughEquiv hP₀Q ⟨li, hli⟩
  let xj := quadricLinesThroughEquiv hP₀Q ⟨lj, hlj⟩
  let Q₀ := polarSubmodule Q P₀.submodule
  let N₀ := P₀.submodule.comap Q₀.subtype
  have hli_Q₀ : li.submodule ≤ Q₀ :=
    (Subspace.submodule.monotone (quadricLinesThrough_le_pointPolarHyperplane hP₀Q hli)).trans_eq
      (submodule_pointPolarHyperplane Q P₀)
  have hlj_Q₀ : lj.submodule ≤ Q₀ :=
    (Subspace.submodule.monotone (quadricLinesThrough_le_pointPolarHyperplane hP₀Q hlj)).trans_eq
      (submodule_pointPolarHyperplane Q P₀)
  have hW_le : (li ⊔ lj).submodule ≤ Q₀ := by
    rw [submodule_sup_subspace]; exact sup_le hli_Q₀ hlj_Q₀
  have hW'_sub : (joinLine xi.1 xj.1).submodule =
      ((li ⊔ lj).submodule.comap Q₀.subtype).map N₀.mkQ := by
    rw [submodule_joinLine, submodule_quadricLinesThroughEquiv_apply,
      submodule_quadricLinesThroughEquiv_apply, ← Submodule.map_sup]
    congr 1
    ext ⟨z, hz⟩
    simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.coe_subtype,
      submodule_sup_subspace]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hsum⟩
      exact ⟨a.1, ha, b.1, hb, congrArg Subtype.val hsum⟩
    · rintro ⟨v₁, hv₁, v₂, hv₂, huv⟩
      exact ⟨⟨v₁, hli_Q₀ hv₁⟩, hv₁, ⟨v₂, hlj_Q₀ hv₂⟩, hv₂, Subtype.ext huv⟩
  rw [hset_bij, qminus7_three_ncard_linesThrough_le_polar_eq hP₀Q (li ⊔ lj)
    (joinLine xi.1 xj.1) hW_le hW'_sub]
  let v := xi.1.rep
  let w₀ := xj.1.rep
  have hvQ : Q' v = 0 := mem_projectiveQuadric_iff_rep.mp xi.2
  have hw₀Q : Q' w₀ = 0 := mem_projectiveQuadric_iff_rep.mp xj.2
  have hpol0 : QuadraticMap.polar Q' v w₀ ≠ 0 := by
    intro h
    dsimp only [v, w₀] at h
    rw [← arePolarOrthogonal_iff_rep, coe_quadricLinesThroughEquiv_apply,
      coe_quadricLinesThroughEquiv_apply, tangentQuotientLineEquiv_arePolarOrthogonal_iff] at h
    exact hnle h
  let w := (QuadraticMap.polar Q' v w₀)⁻¹ • w₀
  have hwQ : Q' w = 0 := by simp [w, Q'.map_smul, hw₀Q]
  have hvw : QuadraticMap.polar Q' v w = 1 := by simp [w, QuadraticMap.polar_smul_right, hpol0]
  have hspan_eq : (joinLine xi.1 xj.1).submodule = Submodule.span F {v, w} := by
    rw [submodule_joinLine, xi.1.submodule_eq, xj.1.submodule_eq, ← Submodule.span_union,
      Set.singleton_union]
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    · refine ⟨Submodule.mem_span_pair.mpr ⟨1, 0, by simp [v]⟩, ?_⟩
      have hw₀_eq : QuadraticMap.polar Q' v w₀ • w = w₀ := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hpol0, one_smul]
      change w₀ ∈ Submodule.span F {v, w}
      rw [← hw₀_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
    · exact ⟨Submodule.mem_span_pair.mpr ⟨1, 0, by simp [v]⟩,
        Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp [w₀]⟩)⟩
  rw [polarSubspace_def, hspan_eq]
  let U := polarSubmodule Q' (Submodule.span F {v, w})
  have heU : QuadraticMap.IsSimilitudeWith (Q'.restrict U) (Q'.restrict U) ((1 : Fˣ) : F)
      (LinearEquiv.refl F U).toLinearMap := fun _ ↦ by simp
  rw [ncard_projectivization_inter_of_isSimilitudeWith (LinearEquiv.refl F U) heU]
  have hQ'' := isEllipticQuadricForm_restrict_polarSubmodule_span_pair hQ' hvQ hwQ hvw
  rw [ncard_projectiveQuadric hQ'', hF]
  decide

private lemma qminus7_three_conic_polar_card
    {F W' : Type*} [Field F] [Finite F] [AddCommGroup W'] [Module F W']
    (hF : Nat.card F = 3) (h2ne0 : (2 : F) ≠ 0) {Q' : QuadraticForm F W'}
    (hQ' : IsEllipticQuadricForm 2 Q') {x₁ x₂ x₃ : projectiveQuadric Q'}
    (h12 : ¬ ArePolarOrthogonal Q' x₁.1 x₂.1)
    (h13 : ¬ ArePolarOrthogonal Q' x₁.1 x₃.1)
    (h23 : ¬ ArePolarOrthogonal Q' x₂.1 x₃.1)
    (hP_dim : Module.finrank F (Subspace.span {x₁.1, x₂.1, x₃.1}).submodule = 3) :
    ((polarSubspace Q' (Subspace.span {x₁.1, x₂.1, x₃.1}) : Set (ℙ F W')) ∩
      projectiveQuadric Q').ncard = 4 := by
  have : FiniteDimensional F W' := hQ'.finiteDimensional
  let Psp : Projectivization.Subspace F W' := Subspace.span {x₁.1, x₂.1, x₃.1}
  have hP_ker : LinearMap.ker (Q'.restrict Psp.submodule).polarBilin = ⊥ := by
    have hx_span : Psp.submodule = Submodule.span F {x₁.1.rep, x₂.1.rep, x₃.1.rep} := by
      dsimp only [Psp]
      rw [Subspace.submodule_span_eq_span_rep]
      simp only [Set.image_insert_eq, Set.image_singleton]
    have hQ1 : Q' x₁.1.rep = 0 := mem_projectiveQuadric_iff_rep.mp x₁.2
    have hQ2 : Q' x₂.1.rep = 0 := mem_projectiveQuadric_iff_rep.mp x₂.2
    have hQ3 : Q' x₃.1.rep = 0 := mem_projectiveQuadric_iff_rep.mp x₃.2
    let a := QuadraticMap.polar Q' x₂.1.rep x₃.1.rep
    let b := QuadraticMap.polar Q' x₁.1.rep x₃.1.rep
    let c := QuadraticMap.polar Q' x₁.1.rep x₂.1.rep
    have ha0 : a ≠ 0 := by simpa [a, arePolarOrthogonal_iff_rep] using h23
    have hb0 : b ≠ 0 := by simpa [b, arePolarOrthogonal_iff_rep] using h13
    have hc0 : c ≠ 0 := by simpa [c, arePolarOrthogonal_iff_rep] using h12
    have hx_mem : ∀ k : Fin 3, ![x₁.1.rep, x₂.1.rep, x₃.1.rep] k ∈ Psp.submodule := fun k ↦ by
      rw [hx_span]
      exact Submodule.subset_span (by fin_cases k <;> simp)
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hzv : (z : W') ∈ Submodule.span F {x₁.1.rep, x₂.1.rep, x₃.1.rep} := hx_span ▸ z.2
    have hle_sup : Submodule.span F {x₁.1.rep, x₂.1.rep, x₃.1.rep} ≤
        (F ∙ x₁.1.rep) ⊔ ((F ∙ x₂.1.rep) ⊔ (F ∙ x₃.1.rep)) :=
      Submodule.span_le.mpr (Set.insert_subset
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Set.pair_subset
          (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right (Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self _)))))
    obtain ⟨v₁, hv₁, v₂₃, hv₂₃, hv_eq⟩ := Submodule.mem_sup.mp (hle_sup hzv)
    obtain ⟨v₂, hv₂, v₃, hv₃, rfl⟩ := Submodule.mem_sup.mp hv₂₃
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    obtain ⟨c₃, rfl⟩ := Submodule.mem_span_singleton.mp hv₃
    have hpol_all : ∀ y ∈ Psp.submodule, QuadraticMap.polar Q' z.1 y = 0 := fun y hy ↦ by
      simpa [QuadraticMap.polarBilin_apply_apply, LinearMap.domRestrict₁₂_apply] using
        LinearMap.congr_fun (LinearMap.mem_ker.mp hz) ⟨y, hy⟩
    have hp1 : QuadraticMap.polar Q' z.1 x₁.1.rep = 0 := hpol_all _ (hx_mem 0)
    have hp2 : QuadraticMap.polar Q' z.1 x₂.1.rep = 0 := hpol_all _ (hx_mem 1)
    have hp3 : QuadraticMap.polar Q' z.1 x₃.1.rep = 0 := hpol_all _ (hx_mem 2)
    rw [← hv_eq, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_self, hQ1] at hp1
    rw [← hv_eq, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_self, hQ2] at hp2
    rw [← hv_eq, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_self, hQ3] at hp3
    have he1 : c₂ * c + c₃ * b = 0 := by
      simpa [QuadraticMap.polar_comm Q' x₂.1.rep x₁.1.rep,
        QuadraticMap.polar_comm Q' x₃.1.rep x₁.1.rep, c, b] using hp1
    have he2 : c₁ * c + c₃ * a = 0 := by
      simpa [QuadraticMap.polar_comm Q' x₃.1.rep x₂.1.rep, c, a] using hp2
    have he3 : c₁ * b + c₂ * a = 0 := by simpa [b, a] using hp3
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp (show (2 * b * c) * c₁ = 0 by
      linear_combination b * he2 + c * he3 - a * he1)).resolve_left
      (mul_ne_zero (mul_ne_zero h2ne0 hb0) hc0)
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp (show (2 * a * c) * c₂ = 0 by
      linear_combination a * he1 + c * he3 - b * he2)).resolve_left
      (mul_ne_zero (mul_ne_zero h2ne0 ha0) hc0)
    have hc₃ : c₃ = 0 := (mul_eq_zero.mp (show (2 * a * b) * c₃ = 0 by
      linear_combination a * he1 + b * he2 - c * he3)).resolve_left
      (mul_ne_zero (mul_ne_zero h2ne0 ha0) hb0)
    exact Subtype.ext (by rw [← hv_eq, hc₁, hc₂, hc₃]; simp)
  let L' := polarSubmodule Q' Psp.submodule
  have hL'_disj : Psp.submodule ⊓ L' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy_ker : (⟨y, hy.1⟩ : Psp.submodule) ∈
        LinearMap.ker (Q'.restrict Psp.submodule).polarBilin := by
      rw [LinearMap.mem_ker]; ext w
      have hyL : y ∈ L' := hy.2
      rw [mem_polarSubmodule_iff] at hyL
      change QuadraticMap.polar Q' y w.1 = 0
      rw [QuadraticMap.polar_comm]
      exact hyL w.1 w.2
    rw [hP_ker, Submodule.mem_bot] at hy_ker
    exact congrArg Subtype.val hy_ker
  have hL'_dim : Module.finrank F L' = 3 := by
    have h : Module.finrank F Psp.submodule + Module.finrank F L' = Module.finrank F W' :=
      finrank_add_finrank_polarSubmodule hQ'.ker_polarBilin_eq_bot Psp.submodule
    rw [hP_dim, hQ'.finrank_eq] at h
    omega
  have hL'_top : Psp.submodule ⊔ L' = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq Psp.submodule L'
      rw [hL'_disj, finrank_bot, add_zero, hP_dim, hL'_dim] at hg
      rw [hQ'.finrank_eq]
      exact hg
  have hL'_ker : LinearMap.ker (Q'.restrict L').polarBilin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hyV : (y : W') ∈ LinearMap.ker Q'.polarBilin := by
      rw [LinearMap.mem_ker]; ext w
      have hw : w ∈ Psp.submodule ⊔ L' := hL'_top ▸ Submodule.mem_top
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
      have h1 : QuadraticMap.polar Q' y.1 u₁ = 0 := by
        rw [QuadraticMap.polar_comm]; exact (mem_polarSubmodule_iff.mp y.2) u₁ hu₁
      have h2 : QuadraticMap.polar Q' y.1 u₂ = 0 := by
        simpa [QuadraticMap.polarBilin_apply_apply, LinearMap.domRestrict₁₂_apply] using
          LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨u₂, hu₂⟩
      simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right, h1, h2]
    rw [hQ'.ker_polarBilin_eq_bot, Submodule.mem_bot] at hyV
    exact Subtype.ext hyV
  have heL : QuadraticMap.IsSimilitudeWith (Q'.restrict L') (Q'.restrict L') ((1 : Fˣ) : F)
      (LinearEquiv.refl F L').toLinearMap := fun _ ↦ by simp
  rw [show (polarSubspace Q' Psp : Set (ℙ F W')) = (L'.projectivization : Set (ℙ F W')) by
    rw [polarSubspace_def],
    ncard_projectivization_inter_of_isSimilitudeWith (LinearEquiv.refl F L') heL,
    ncard_projectiveQuadric_of_finrank_three_of_ker_eq_bot hL'_dim hL'_ker, hF]

private lemma qminus7_three_solid_polar_eq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {ℓ₁ ℓ₂ ℓ₃ : Projectivization.Subspace F V} (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hℓ₁ : ℓ₁ ∈ quadricLinesThrough Q P₀) (hℓ₂ : ℓ₂ ∈ quadricLinesThrough Q P₀)
    (hℓ₃ : ℓ₃ ∈ quadricLinesThrough Q P₀)
    (hn1 : ((ℓ₁ : Set (ℙ F V)) ∩ O).ncard = 3)
    (hn2 : ((ℓ₂ : Set (ℙ F V)) ∩ O).ncard = 3)
    (hn3 : ((ℓ₃ : Set (ℙ F V)) ∩ O).ncard = 3)
    (hσQ : (((ℓ₁ ⊔ ℓ₂ : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ projectiveQuadric Q) =
      (ℓ₁ : Set (ℙ F V)) ∪ (ℓ₂ : Set (ℙ F V)))
    (hσ_dim : Module.finrank F (ℓ₁ ⊔ ℓ₂).submodule = 3) :
    Module.finrank F ((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃).submodule = 4 ∧
    (polarSubspace Q ((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃) : Set (ℙ F V)) ∩ O = {P₀} := by
  have := finite_proj_of_elliptic hQ
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hℓ₁_info := mem_quadricLinesThrough_iff.mp hℓ₁
  have hℓ₂_info := mem_quadricLinesThrough_iff.mp hℓ₂
  have hℓ₃_info := mem_quadricLinesThrough_iff.mp hℓ₃
  have hnle3 : ¬ ℓ₃ ≤ ℓ₁ ⊔ ℓ₂ := by
    intro hle
    have hℓ₃_card : (ℓ₃ : Set (ℙ F V)).ncard = 4 := by
      rw [ncard_isQuadricLine (isQuadricLine_iff.mpr ⟨hℓ₃_info.1, hℓ₃_info.2.2⟩), hF]
    have hdiff_ne : ((ℓ₃ : Set (ℙ F V)) \ {P₀}).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hℓ₃_info.2.1) (Set.toFinite _),
          hℓ₃_card, Set.ncard_singleton]; decide)
    obtain ⟨R, hRℓ₃, hRP₀⟩ := hdiff_ne
    have hR_in : R ∈ ((ℓ₁ ⊔ ℓ₂ : Projectivization.Subspace F V) : Set (ℙ F V)) ∩
        projectiveQuadric Q := ⟨hle hRℓ₃, hℓ₃_info.2.2 hRℓ₃⟩
    rw [hσQ] at hR_in
    rcases hR_in with h1 | h2
    · exact h13 ((joinLine_eq_of_mem_of_ne hℓ₁_info.1 hℓ₁_info.2.1 h1 hRP₀).symm.trans
        (joinLine_eq_of_mem_of_ne hℓ₃_info.1 hℓ₃_info.2.1 hRℓ₃ hRP₀))
    · exact h23 ((joinLine_eq_of_mem_of_ne hℓ₂_info.1 hℓ₂_info.2.1 h2 hRP₀).symm.trans
        (joinLine_eq_of_mem_of_ne hℓ₃_info.1 hℓ₃_info.2.1 hRℓ₃ hRP₀))
  have : Module.Finite F (ℓ₁ ⊔ ℓ₂).submodule :=
    Module.finite_of_finrank_pos (by rw [hσ_dim]; omega)
  have : Module.Finite F ℓ₃.submodule := Module.finite_of_finrank_pos (by rw [hℓ₃_info.1]; omega)
  have hinf_P : ((ℓ₁ ⊔ ℓ₂) ⊓ ℓ₃).submodule = P₀.submodule := by
    rw [Subspace.submodule_inf]
    refine (Submodule.eq_of_le_of_finrank_le
      (le_inf (le_trans (submodule_le_of_mem hℓ₁_info.2.1)
        (Subspace.submodule.monotone le_sup_left)) (submodule_le_of_mem hℓ₃_info.2.1)) ?_).symm
    by_contra hlt
    rw [P₀.finrank_submodule] at hlt
    have hle_r : (ℓ₁ ⊔ ℓ₂).submodule ⊓ ℓ₃.submodule ≤ ℓ₃.submodule := inf_le_right
    have hle_l : (ℓ₁ ⊔ ℓ₂).submodule ⊓ ℓ₃.submodule ≤ (ℓ₁ ⊔ ℓ₂).submodule := inf_le_left
    have hfin2 : Module.finrank F ↥((ℓ₁ ⊔ ℓ₂).submodule ⊓ ℓ₃.submodule) ≤ 2 :=
      (Submodule.finrank_mono hle_r).trans_eq hℓ₃_info.1
    have heq2 : Module.finrank F ↥((ℓ₁ ⊔ ℓ₂).submodule ⊓ ℓ₃.submodule) = 2 := by omega
    have hsub := Submodule.eq_of_le_of_finrank_eq hle_r (heq2.trans hℓ₃_info.1.symm)
    exact hnle3 ((Subspace.submodule.map_rel_iff).mp (hsub ▸ hle_l))
  have hgrass := Subspace.finrank_sup_add_finrank_inf_eq (ℓ₁ ⊔ ℓ₂) ℓ₃
  rw [hinf_P, P₀.finrank_submodule, hσ_dim, hℓ₃_info.1] at hgrass
  have hW_dim : Module.finrank F ((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃).submodule = 4 := by omega
  have hWO_ge7 :
      7 ≤ ((((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃ : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ O).ncard := by
    have hU_sub : ((ℓ₁ : Set (ℙ F V)) ∩ O) ∪ ((ℓ₂ : Set (ℙ F V)) ∩ O) ∪
        ((ℓ₃ : Set (ℙ F V)) ∩ O) ⊆
          (((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃ : Projectivization.Subspace F V) : Set (ℙ F V)) ∩ O :=
      Set.union_subset (Set.union_subset
        (Set.inter_subset_inter_left O (SetLike.coe_subset_coe.mpr (le_sup_left.trans le_sup_left)))
        (Set.inter_subset_inter_left O
          (SetLike.coe_subset_coe.mpr (le_sup_right.trans le_sup_left))))
        (Set.inter_subset_inter_left O (SetLike.coe_subset_coe.mpr le_sup_right))
    have hi12 := inter_lines_eq_singleton_of_ne hP₀O hℓ₁_info.1 hℓ₂_info.1
      hℓ₁_info.2.1 hℓ₂_info.2.1 h12
    have hi13 := inter_lines_eq_singleton_of_ne hP₀O hℓ₁_info.1 hℓ₃_info.1
      hℓ₁_info.2.1 hℓ₃_info.2.1 h13
    have hi23 := inter_lines_eq_singleton_of_ne hP₀O hℓ₂_info.1 hℓ₃_info.1
      hℓ₂_info.2.1 hℓ₃_info.2.1 h23
    have hu12 := Set.ncard_union_add_ncard_inter ((ℓ₁ : Set (ℙ F V)) ∩ O)
      ((ℓ₂ : Set (ℙ F V)) ∩ O) (Set.toFinite _) (Set.toFinite _)
    rw [hi12, Set.ncard_singleton, hn1, hn2] at hu12
    have hu123 := Set.ncard_union_add_ncard_inter
      (((ℓ₁ : Set (ℙ F V)) ∩ O) ∪ ((ℓ₂ : Set (ℙ F V)) ∩ O)) ((ℓ₃ : Set (ℙ F V)) ∩ O)
      (Set.toFinite _) (Set.toFinite _)
    have hdist : (((ℓ₁ : Set (ℙ F V)) ∩ O) ∪ ((ℓ₂ : Set (ℙ F V)) ∩ O)) ∩
        ((ℓ₃ : Set (ℙ F V)) ∩ O) = {P₀} := by
      rw [Set.union_inter_distrib_right, hi13, hi23, Set.union_self]
    rw [hdist, Set.ncard_singleton, hn3] at hu123
    have hle_c := Set.ncard_le_ncard hU_sub (Set.toFinite _)
    omega
  have hpol_id := ncard_polarSubspace_inter_of_isMOvoid hQ (by decide) hO (j := 3) (le_refl 3)
    hW_dim (L := (ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃)
  rw [hF] at hpol_id
  have hP₀_pol {ℓ : Projectivization.Subspace F V} (hℓ : ℓ ∈ quadricLinesThrough Q P₀) :
      P₀ ∈ polarSubspace Q ℓ :=
    mem_polarSubspace_iff.mpr fun R hR ↦ arePolarOrthogonal_symm
      (mem_pointPolarHyperplane_iff.mp (quadricLinesThrough_le_pointPolarHyperplane hP₀Q hℓ hR))
  have hP₀_in : P₀ ∈ (polarSubspace Q ((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃) : Set (ℙ F V)) ∩ O := by
    rw [polarSubspace_sup, polarSubspace_sup, Subspace.coe_inf, Subspace.coe_inf]
    exact ⟨⟨⟨hP₀_pol hℓ₁, hP₀_pol hℓ₂⟩, hP₀_pol hℓ₃⟩, hP₀O⟩
  exact ⟨hW_dim, (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hP₀_in)
    (by rw [Set.ncard_singleton]; omega) (Set.toFinite _)).symm⟩

private lemma qminus7_three_S123_card
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {ℓ₁ ℓ₂ ℓ₃ : Projectivization.Subspace F V} (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hℓ₁ : ℓ₁ ∈ quadricLinesThrough Q P₀) (hℓ₂ : ℓ₂ ∈ quadricLinesThrough Q P₀)
    (hℓ₃ : ℓ₃ ∈ quadricLinesThrough Q P₀)
    (hn1 : ((ℓ₁ : Set (ℙ F V)) ∩ O).ncard = 3)
    (hn2 : ((ℓ₂ : Set (ℙ F V)) ∩ O).ncard = 3)
    (hn3 : ((ℓ₃ : Set (ℙ F V)) ∩ O).ncard = 3) :
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∧
      ℓ ≤ polarSubspace Q ℓ₁ ∧ ℓ ≤ polarSubspace Q ℓ₂ ∧ ℓ ≤ polarSubspace Q ℓ₃}.ncard = 4 := by
  have := finite_proj_of_elliptic hQ
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by decide : 1 ≤ 3) hP₀Q
  let Q' := quotientQuadricForm Q P₀ hP₀Q
  obtain ⟨hσQ, hσ_dim, hnle12⟩ :=
    qminus7_three_plane_inter_quadric hQ hO hP₀O hℓ₁ hℓ₂ h12 hn1 hn2
  have hnle13 := (qminus7_three_plane_inter_quadric hQ hO hP₀O hℓ₁ hℓ₃ h13 hn1 hn3).2.2
  have hnle23 := (qminus7_three_plane_inter_quadric hQ hO hP₀O hℓ₂ hℓ₃ h23 hn2 hn3).2.2
  have hℓ₃_info := mem_quadricLinesThrough_iff.mp hℓ₃
  let W : Projectivization.Subspace F V := (ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃
  obtain ⟨hW_dim, hpol_eq⟩ := qminus7_three_solid_polar_eq hF hQ hO hP₀O h12 h13 h23
    hℓ₁ hℓ₂ hℓ₃ hn1 hn2 hn3 hσQ hσ_dim
  let x₁ := quadricLinesThroughEquiv hP₀Q ⟨ℓ₁, hℓ₁⟩
  let x₂ := quadricLinesThroughEquiv hP₀Q ⟨ℓ₂, hℓ₂⟩
  let x₃ := quadricLinesThroughEquiv hP₀Q ⟨ℓ₃, hℓ₃⟩
  let Psp : Projectivization.Subspace F (TangentQuotient Q P₀) := Subspace.span {x₁.1, x₂.1, x₃.1}
  let Q₀ := polarSubmodule Q P₀.submodule
  let N₀ := P₀.submodule.comap Q₀.subtype
  have hleQ₀ {ℓ : Projectivization.Subspace F V} (hℓ : ℓ ∈ quadricLinesThrough Q P₀) :
      ℓ.submodule ≤ Q₀ :=
    (Subspace.submodule.monotone (quadricLinesThrough_le_pointPolarHyperplane hP₀Q hℓ)).trans_eq
      (submodule_pointPolarHyperplane Q P₀)
  have hℓ₁_Q₀ := hleQ₀ hℓ₁; have hℓ₂_Q₀ := hleQ₀ hℓ₂; have hℓ₃_Q₀ := hleQ₀ hℓ₃
  have hW_le_Q₀ : W.submodule ≤ Q₀ := by
    dsimp only [W]; rw [submodule_sup_subspace, submodule_sup_subspace]
    exact sup_le (sup_le hℓ₁_Q₀ hℓ₂_Q₀) hℓ₃_Q₀
  have hP_sub : Psp.submodule = (W.submodule.comap Q₀.subtype).map N₀.mkQ := by
    have hP_sup : Psp = (Subspace.span {x₁.1} ⊔ Subspace.span {x₂.1}) ⊔ Subspace.span {x₃.1} := by
      dsimp only [Psp]
      rw [Set.insert_eq, Subspace.span_union, Set.insert_eq, Subspace.span_union, ← sup_assoc]
    rw [hP_sup, submodule_sup_subspace, submodule_sup_subspace,
      Subspace.submodule_span_singleton, Subspace.submodule_span_singleton,
      Subspace.submodule_span_singleton, submodule_quadricLinesThroughEquiv_apply,
      submodule_quadricLinesThroughEquiv_apply, submodule_quadricLinesThroughEquiv_apply,
      ← Submodule.map_sup, ← Submodule.map_sup]
    congr 1; ext ⟨z, hz⟩; dsimp only [W]
    simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.coe_subtype,
      submodule_sup_subspace]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨b, hb, c, hc, rfl⟩, d, hd, hsum⟩
      exact ⟨b.1 + c.1, ⟨b.1, hb, c.1, hc, rfl⟩, d.1, hd, congrArg Subtype.val hsum⟩
    · rintro ⟨u, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, v₃, hv₃, huv⟩
      exact ⟨⟨v₁ + v₂, Q₀.add_mem (hℓ₁_Q₀ hv₁) (hℓ₂_Q₀ hv₂)⟩,
        ⟨⟨v₁, hℓ₁_Q₀ hv₁⟩, hv₁, ⟨v₂, hℓ₂_Q₀ hv₂⟩, hv₂, rfl⟩,
        ⟨v₃, hℓ₃_Q₀ hv₃⟩, hv₃, Subtype.ext huv⟩
  have hP_dim : Module.finrank F Psp.submodule = 3 := by
    have hP₀_le_W : P₀.submodule ≤ W.submodule :=
      (submodule_le_of_mem hℓ₃_info.2.1).trans (Subspace.submodule.monotone le_sup_right)
    have hN₀_dim : Module.finrank F N₀ = 1 := by
      rw [← Submodule.finrank_map_subtype_eq Q₀ N₀, Submodule.map_comap_subtype,
        inf_eq_right.mpr (submodule_le_polarSubmodule_of_mem_quadric hP₀Q), P₀.finrank_submodule]
    have hMc_eq : W.submodule.comap Q₀.subtype ≃ₗ[F] W.submodule :=
      Submodule.comapSubtypeEquivOfLe hW_le_Q₀
    have hMc_dim : Module.finrank F (W.submodule.comap Q₀.subtype) = 4 := by
      rw [LinearEquiv.finrank_eq hMc_eq, hW_dim]
    have : Module.Finite F (W.submodule.comap Q₀.subtype) :=
      Module.finite_of_finrank_pos (by rw [hMc_dim]; omega)
    let f : W.submodule.comap Q₀.subtype →ₗ[F] TangentQuotient Q P₀ :=
      N₀.mkQ.comp (W.submodule.comap Q₀.subtype).subtype
    have hker : (LinearMap.ker f).map (W.submodule.comap Q₀.subtype).subtype = N₀ := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, f]
      refine ⟨?_, fun hx ↦ ⟨⟨x, hP₀_le_W hx⟩, hx, rfl⟩⟩
      rintro ⟨_, hx, rfl⟩; exact hx
    have hker_dim : Module.finrank F (LinearMap.ker f) = 1 := by
      rw [← Submodule.finrank_map_subtype_eq _ (LinearMap.ker f), hker, hN₀_dim]
    have hrg_dim : Module.finrank F (LinearMap.range f) = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker f; omega
    have hrg_eq : LinearMap.range f = Psp.submodule := by
      rw [hP_sub]; ext z
      simp only [LinearMap.mem_range, Submodule.mem_map]
      exact ⟨fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩⟩
    rw [← hrg_eq, hrg_dim]
  have h2ne0 : (2 : F) ≠ 0 := fun h2 ↦ by
    cases nonempty_fintype F
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hchar : ringChar F = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd (by simpa using h2)) |>.resolve_left hp.ne_one
    obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
    have hcard : 3 = 2 ^ n.1 := by rw [← hF, Nat.card_eq_fintype_card, hn, hchar]; rfl
    have : 2 ∣ 3 := by rw [hcard, ← Nat.succ_pred_eq_of_pos n.2, pow_succ]; exact dvd_mul_left 2 _
    omega
  have hset_bij : {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0 ∧
        ℓ ≤ polarSubspace Q ℓ₁ ∧ ℓ ≤ polarSubspace Q ℓ₂ ∧ ℓ ≤ polarSubspace Q ℓ₃} =
      {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≤ polarSubspace Q W} := by
    ext ℓ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hℓQ, _, hℓ1, hℓ2, hℓ3⟩ ↦
        ⟨hℓQ, show ℓ ≤ polarSubspace Q ((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃) from fun R hR ↦ by
          rw [← SetLike.mem_coe, polarSubspace_sup, polarSubspace_sup, Subspace.coe_inf,
            Subspace.coe_inf]
          exact ⟨⟨hℓ1 hR, hℓ2 hR⟩, hℓ3 hR⟩⟩,
      fun ⟨hℓQ, hℓpol⟩ ↦ ?_⟩
    have hℓ1 : ℓ ≤ polarSubspace Q ℓ₁ :=
      hℓpol.trans (polarSubspace_antitone Q (le_sup_left.trans le_sup_left))
    have hℓ2 : ℓ ≤ polarSubspace Q ℓ₂ :=
      hℓpol.trans (polarSubspace_antitone Q (le_sup_right.trans le_sup_left))
    have hℓ3 : ℓ ≤ polarSubspace Q ℓ₃ :=
      hℓpol.trans (polarSubspace_antitone Q le_sup_right)
    have hsub : (ℓ : Set (ℙ F V)) ∩ O ⊆ {P₀} := fun R ⟨hRℓ, hRO⟩ ↦ by
      have hmem : R ∈ (polarSubspace Q W : Set (ℙ F V)) ∩ O := ⟨hℓpol hRℓ, hRO⟩
      rwa [hpol_eq, Set.mem_singleton_iff] at hmem
    have heq1 : (ℓ : Set (ℙ F V)) ∩ O = {P₀} :=
      Set.Subset.antisymm hsub
        (Set.singleton_subset_iff.mpr ⟨(mem_quadricLinesThrough_iff.mp hℓQ).2.1, hP₀O⟩)
    exact ⟨hℓQ, by rw [heq1, Set.ncard_singleton], hℓ1, hℓ2, hℓ3⟩
  have ho12 : ¬ ArePolarOrthogonal Q' x₁.1 x₂.1 := fun h ↦
    hnle12 ((tangentQuotientLineEquiv_arePolarOrthogonal_iff hP₀Q _ _).mp h)
  have ho13 : ¬ ArePolarOrthogonal Q' x₁.1 x₃.1 := fun h ↦
    hnle13 ((tangentQuotientLineEquiv_arePolarOrthogonal_iff hP₀Q _ _).mp h)
  have ho23 : ¬ ArePolarOrthogonal Q' x₂.1 x₃.1 := fun h ↦
    hnle23 ((tangentQuotientLineEquiv_arePolarOrthogonal_iff hP₀Q _ _).mp h)
  rw [hset_bij, qminus7_three_ncard_linesThrough_le_polar_eq hP₀Q W Psp hW_le_Q₀ hP_sub]
  exact qminus7_three_conic_polar_card hF h2ne0 hQ' ho12 ho13 ho23 hP_dim

private lemma card_line_count_contradiction_qminus7_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4)
    {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    (hnot : ¬ ∃ ℓ : Projectivization.Subspace F V,
      IsQuadricLine Q ℓ ∧ P₀ ∈ ℓ ∧ (ℓ : Set (ℙ F V)) ⊆ O) :
    False := by
  classical
  have := finite_subspace_of_elliptic hQ
  cases nonempty_fintype (Projectivization.Subspace F V)
  let L₀ : Set (Projectivization.Subspace F V) :=
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 0}
  let L₂ : Set (Projectivization.Subspace F V) :=
    {ℓ ∈ quadricLinesThrough Q P₀ | ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = 2}
  obtain ⟨hL₂_card, hL₀_card⟩ := qminus7_three_L₂_and_L₀_card hF hQ hO hP₀O hnot
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, h12, h13, h23, hL₂_eq⟩ :
      ∃ ℓ₁ ℓ₂ ℓ₃ : Projectivization.Subspace F V,
        ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃ ∧ L₂ = {ℓ₁, ℓ₂, ℓ₃} := by
    have hL₂_fin : L₂.toFinset.card = 3 := by rwa [← Set.ncard_eq_toFinset_card']
    obtain ⟨ℓ₁, ℓ₂, ℓ₃, h12, h13, h23, hfin⟩ := Finset.card_eq_three.mp hL₂_fin
    refine ⟨ℓ₁, ℓ₂, ℓ₃, h12, h13, h23, ?_⟩
    rw [← Set.coe_toFinset L₂, hfin]; simp
  have hℓ₁_mem : ℓ₁ ∈ L₂ := by rw [hL₂_eq]; simp
  have hℓ₂_mem : ℓ₂ ∈ L₂ := by rw [hL₂_eq]; simp
  have hℓ₃_mem : ℓ₃ ∈ L₂ := by rw [hL₂_eq]; simp
  have hn_of_mem {ℓ : Projectivization.Subspace F V} (hm : ℓ ∈ L₂) :
      ((ℓ : Set (ℙ F V)) ∩ O).ncard = 3 := by
    have := one_le_ncard_line_inter hQ hP₀O hm.1; have := hm.2; omega
  have hn1 := hn_of_mem hℓ₁_mem; have hn2 := hn_of_mem hℓ₂_mem; have hn3 := hn_of_mem hℓ₃_mem
  let S : Fin 3 → Set (Projectivization.Subspace F V) :=
    fun i ↦ {ℓ ∈ L₀ | ℓ ≤ polarSubspace Q (![ℓ₁, ℓ₂, ℓ₃] i)}
  have hS0 : (S 0).ncard = 20 := by
    simpa [S, L₀, and_assoc] using qminus7_three_S_card hF hQ hO hP₀O hℓ₁_mem.1 hn1
  have hS1 : (S 1).ncard = 20 := by
    simpa [S, L₀, and_assoc] using qminus7_three_S_card hF hQ hO hP₀O hℓ₂_mem.1 hn2
  have hS2 : (S 2).ncard = 20 := by
    simpa [S, L₀, and_assoc] using qminus7_three_S_card hF hQ hO hP₀O hℓ₃_mem.1 hn3
  have hS01_c : (S 0 ∩ S 1).ncard = 10 := by
    convert qminus7_three_Sij_card hF hQ hO hP₀O hℓ₁_mem.1 hℓ₂_mem.1 h12 hn1 hn2 using 2
    ext ℓ; simp only [S, L₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hS02_c : (S 0 ∩ S 2).ncard = 10 := by
    convert qminus7_three_Sij_card hF hQ hO hP₀O hℓ₁_mem.1 hℓ₃_mem.1 h13 hn1 hn3 using 2
    ext ℓ; simp only [S, L₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hS12_c : (S 1 ∩ S 2).ncard = 10 := by
    convert qminus7_three_Sij_card hF hQ hO hP₀O hℓ₂_mem.1 hℓ₃_mem.1 h23 hn2 hn3 using 2
    ext ℓ; simp only [S, L₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hS123_c : (S 0 ∩ S 1 ∩ S 2).ncard = 4 := by
    convert qminus7_three_S123_card hF hQ hO hP₀O h12 h13 h23
      hℓ₁_mem.1 hℓ₂_mem.1 hℓ₃_mem.1 hn1 hn2 hn3 using 2
    ext ℓ; simp only [S, L₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hS_sub : S 0 ∪ S 1 ∪ S 2 ⊆ L₀ :=
    Set.union_subset (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) (fun _ h ↦ h.1)
  have hS01 := Set.ncard_union_add_ncard_inter (S 0) (S 1) (Set.toFinite _) (Set.toFinite _)
  have hS012 := Set.ncard_union_add_ncard_inter (S 0 ∪ S 1) (S 2) (Set.toFinite _) (Set.toFinite _)
  have hS0212 := Set.ncard_union_add_ncard_inter (S 0 ∩ S 2) (S 1 ∩ S 2)
    (Set.toFinite _) (Set.toFinite _)
  have hinter_eq3 : (S 0 ∩ S 2) ∩ (S 1 ∩ S 2) = S 0 ∩ S 1 ∩ S 2 := by
    ext ℓ; simp only [Set.mem_inter_iff]; tauto
  rw [hinter_eq3, hS123_c, hS02_c, hS12_c] at hS0212
  rw [hS0, hS1, hS01_c] at hS01
  rw [Set.union_inter_distrib_right, hS2] at hS012
  have hle31 := (Set.ncard_le_ncard hS_sub (Set.toFinite _)).trans_eq hL₀_card
  omega

/-- **Characterization of $4$-ovoids on $Q^-(7, 3)$**: every `4`-ovoid of $Q^-(7, 3)$ (any
finite field `F` with `Nat.card F = 3`) is the union of the lines of a `1`-system. -/
theorem exists_isOneSystem_of_four_ovoid_qminus7_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) :
    ∃ L : Set (Projectivization.Subspace F V),
      IsOneSystem Q L ∧ O = ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V)) := by
  have hO' : IsMOvoid Q O (Nat.card F + 1) := by simpa [hF] using hO
  refine exists_isOneSystem_of_isMOvoid_rank_three hQ hO' fun P₀ hP₀O ↦ ?_
  by_contra hnot; exact card_line_count_contradiction_qminus7_three hF hQ hO hP₀O hnot

/-- Complementing a `9`-ovoid of $Q^-(7, 3)$ produces a `4`-ovoid (hence a `1`-system union). -/
theorem sdiff_isMOvoid_four_of_nine_ovoid_qminus7_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 9) :
    IsMOvoid Q (projectiveQuadric Q \ O) 4 := by
  have hgen : generatorPointCard (Nat.card F) 3 = 13 := by rw [hF, generatorPointCard_def]; decide
  simpa [hgen] using hO.sdiff hQ

/-- **Theorem `\ref{th:qminus73}`**: a nontrivial `m`-ovoid of $Q^-(7, 3)$ can exist only for
`m ∈ {4, 5, 8, 9}`, and every `4`-ovoid of $Q^-(7, 3)$ is the union of the lines of a `1`-system.
-/
theorem qminus7_three_characterization
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 3) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q) :
    (∀ {O : Set (ℙ F V)} {m : ℕ}, IsMOvoid Q O m →
      (O.Nonempty ∧ O ≠ projectiveQuadric Q) → m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9) ∧
    (∀ {O : Set (ℙ F V)}, IsMOvoid Q O 4 →
      ∃ L : Set (Projectivization.Subspace F V),
        IsOneSystem Q L ∧ O = ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V))) :=
  ⟨fun hO hn ↦ m_mem_four_five_eight_nine_of_nontrivial_isMOvoid_qminus7_three hF hQ hO hn,
    fun hO ↦ exists_isOneSystem_of_four_ovoid_qminus7_three hF hQ hO⟩

end QMinus7ThreeProof

end Papers.arxiv_2111_07350
