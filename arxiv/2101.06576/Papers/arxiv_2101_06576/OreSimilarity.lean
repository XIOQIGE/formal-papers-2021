module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.OreOperators

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Similarity, Complete Reducibility, and m.c.r. Decomposition in `F⟨∂⟩`

This module formalizes the general Ore-module theory used in Section 4 (`main.tex:575-649`) of
`main.tex` (`arXiv:2101.06576`):
- Transformations (`IsTransformation`, `transformation`), similarity (`IsSimilarBy`, `IsSimilar`),
  and the Ore left-module isomorphism equivalence (`isSimilar_iff_nonempty_linearEquiv`), yielding
  reflexivity, symmetry, and transitivity.
- Order reduction of similarity witnesses (`exists_isSimilarBy_lt_opDeg`).
- Irreducibility (`IsIrreducibleOp`), complete reducibility (`IsCompletelyReducible`), maximal
  completely reducible right-hand factors (`IsMaxCompletelyReducibleRightFactor`), and Ore
  Theorems 7 and 8 (`exists_mcr_right_factor`, `rightDivides_mcr_of_isCompletelyReducible`,
  `exists_mcr_decomposition`, `mcr_decomposition_unique`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section TransformationsAndMCR

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
variable {δ : Derivation k F F}

/-- **Definition (1)** (`main.tex:578`): `Ptilde` is the transformation of `P` by `Q` if `Ptilde`
is monic and `Ptilde * Q = C c * lclm(P, Q)` for some nonzero `c ∈ F`. -/
def IsTransformation (P Q Ptilde : UniDiffOp k F δ) : Prop :=
  IsMonicOp k F Ptilde ∧ ∃ c : F, c ≠ 0 ∧ Ptilde * Q = OreExtension.C c * lclm k F P Q

theorem isTransformation_iff {P Q Ptilde : UniDiffOp k F δ} :
    IsTransformation k F P Q Ptilde ↔
      IsMonicOp k F Ptilde ∧ ∃ c : F, c ≠ 0 ∧ Ptilde * Q = OreExtension.C c * lclm k F P Q := by
  rfl

/-- Existence and uniqueness of the transformation of `P` by `Q` for nonzero `P, Q ∈ F⟨∂⟩`. -/
theorem exists_transformation {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ Ptilde : UniDiffOp k F δ, IsTransformation k F P Q Ptilde := by
  have hM := (isLclm_iff k F).mp (lclm_spec k F hP hQ)
  have hMne : lclm k F P Q ≠ 0 := isMonicOp_ne_zero k F hM.1
  rcases (rightDivides_iff k F).mp hM.2.2.1 with ⟨R, hR⟩
  have hRne : R ≠ 0 := fun h0 ↦ hMne (by rw [hR, h0, zero_mul])
  let Ptilde := monicNormalize k F R
  have hmon : IsMonicOp k F Ptilde := monicNormalize_isMonicOp k F hRne
  have hlc_ne : (opLC k F R)⁻¹ ≠ 0 :=
    inv_ne_zero ((opLC_eq_zero_iff k F).not.mpr hRne)
  refine ⟨Ptilde, hmon, (opLC k F R)⁻¹, hlc_ne, ?_⟩
  dsimp only [Ptilde]
  rw [monicNormalize_eq, mul_assoc, ← hR]

theorem isTransformation_unique {P Q P₁ P₂ : UniDiffOp k F δ} (hQ : Q ≠ 0)
    (h1 : IsTransformation k F P Q P₁) (h2 : IsTransformation k F P Q P₂) : P₁ = P₂ := by
  have hlc_of : ∀ {P' : UniDiffOp k F δ} {c : F},
      IsMonicOp k F P' → P' * Q = OreExtension.C c * lclm k F P Q → c = opLC k F Q := by
    intro P' c hmon heq
    have h := congrArg (opLC k F) heq
    rw [opLC_mul, opLC_mul, (isMonicOp_iff k F).mp hmon, one_mul, opLC_C] at h
    have hMne : lclm k F P Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      exact uniDiffOp_mul_ne_zero k F (isMonicOp_ne_zero k F hmon) hQ heq
    have hPne : P ≠ 0 := by
      intro h0
      subst h0
      exact hMne (lclm_zero_left k F Q)
    have hMmon : opLC k F (lclm k F P Q) = 1 :=
      (isMonicOp_iff k F).mp ((isLclm_iff k F).mp (lclm_spec k F hPne hQ)).1
    rw [hMmon, mul_one] at h
    exact h.symm
  rcases h1 with ⟨hmon1, c₁, _, heq1⟩
  rcases h2 with ⟨hmon2, c₂, _, heq2⟩
  have hlc1 := hlc_of hmon1 heq1
  have hlc2 := hlc_of hmon2 heq2
  have heq : P₁ * Q = P₂ * Q := by rw [heq1, heq2, hlc1, hlc2]
  exact uniDiffOp_mul_right_cancel k F hQ heq

/-- The canonical monic transformation of `P` by `Q` (`main.tex:578`). -/
def transformation (P Q : UniDiffOp k F δ) : UniDiffOp k F δ :=
  @dite _ (P ≠ 0 ∧ Q ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (exists_transformation k F h.1 h.2).choose) (fun _ ↦ 0)

theorem transformation_spec {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    IsTransformation k F P Q (transformation k F P Q) := by
  unfold transformation
  split_ifs with h
  · exact (exists_transformation k F hP hQ).choose_spec
  · exact (h ⟨hP, hQ⟩).elim

theorem transformation_eq_of_isTransformation {P Q Ptilde : UniDiffOp k F δ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : IsTransformation k F P Q Ptilde) :
    transformation k F P Q = Ptilde :=
  isTransformation_unique k F hQ (transformation_spec k F hP hQ) h

theorem opDeg_transformation {P Q : UniDiffOp k F δ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    opDeg k F (transformation k F P Q) + opDeg k F (gcrd k F P Q) = opDeg k F P := by
  obtain ⟨hmon, c, hc, heq⟩ := transformation_spec k F hP hQ
  have hTne : transformation k F P Q ≠ 0 := isMonicOp_ne_zero k F hmon
  have hMne : lclm k F P Q ≠ 0 := lclm_ne_zero k F hP hQ
  have hCne : OreExtension.C (σ := AlgHom.id k F) (δ := derivToSigma k F δ) c ≠ 0 := by
    intro h0
    have := congrArg (fun p ↦ p.coeff 0) h0
    simp [hc] at this
  have hdeg := congrArg (opDeg k F) heq
  rw [opDeg_mul k F hTne hQ, opDeg_mul k F hCne hMne, opDeg_C, zero_add] at hdeg
  have hsum := lclm_opDeg_add_gcrd_opDeg k F hP hQ
  omega

/-- **Definition (2)** (`main.tex:579`): `Ptilde` is similar to `P` by `Q` if `Q ≠ 0`,
`gcrd(P, Q) = 1`, and `Ptilde` is the transformation of `P` by `Q`. -/
def IsSimilarBy (Ptilde P Q : UniDiffOp k F δ) : Prop :=
  Q ≠ 0 ∧ gcrd k F P Q = 1 ∧ IsTransformation k F P Q Ptilde

theorem isSimilarBy_iff {Ptilde P Q : UniDiffOp k F δ} :
    IsSimilarBy k F Ptilde P Q ↔
      Q ≠ 0 ∧ gcrd k F P Q = 1 ∧ IsTransformation k F P Q Ptilde := by rfl

/-- **Definition (2)** (`main.tex:579`): `Ptilde` is similar to `P` if there exists `Q` such that
`Ptilde` is similar to `P` by `Q`. -/
def IsSimilar (Ptilde P : UniDiffOp k F δ) : Prop :=
  ∃ Q : UniDiffOp k F δ, IsSimilarBy k F Ptilde P Q

theorem isSimilar_iff {Ptilde P : UniDiffOp k F δ} :
    IsSimilar k F Ptilde P ↔ ∃ Q : UniDiffOp k F δ, IsSimilarBy k F Ptilde P Q := by rfl

theorem rightDivides_of_isSimilarBy {Ptilde P Q : UniDiffOp k F δ} (hP : P ≠ 0)
    (h : IsSimilarBy k F Ptilde P Q) : RightDivides k F P (Ptilde * Q) := by
  rcases h with ⟨hQ, _, _, c, _, heq⟩
  rw [heq]
  exact rightDivides_trans k F ((isLclm_iff k F).mp (lclm_spec k F hP hQ)).2.1
    (rightDivides_mul_left k F _ _)

theorem opDeg_eq_of_isSimilar {Ptilde P : UniDiffOp k F δ} (hP : P ≠ 0)
    (h : IsSimilar k F Ptilde P) : opDeg k F Ptilde = opDeg k F P := by
  rcases h with ⟨Q, hQ, hg1, htr⟩
  have heq := transformation_eq_of_isTransformation k F hP hQ htr
  have hdeg := opDeg_transformation k F hP hQ
  rw [heq, hg1, opDeg_one, add_zero] at hdeg
  exact hdeg

/-- Equivalence with left `F⟨∂⟩`-module isomorphism `F⟨∂⟩ / F⟨∂⟩*Ptilde ≃ₗ F⟨∂⟩ / F⟨∂⟩*P`. -/
theorem isSimilar_iff_nonempty_linearEquiv {Ptilde P : UniDiffOp k F δ}
    (hPtilde : IsMonicOp k F Ptilde) (hP : IsMonicOp k F P) :
    IsSimilar k F Ptilde P ↔
      Nonempty ((UniDiffOp k F δ ⧸ Submodule.span (UniDiffOp k F δ) {Ptilde}) ≃ₗ[UniDiffOp k F δ]
        (UniDiffOp k F δ ⧸ Submodule.span (UniDiffOp k F δ) {P})) := by
  let D := UniDiffOp k F δ
  let IP : Submodule D D := Submodule.span D {P}
  let IPtilde : Submodule D D := Submodule.span D {Ptilde}
  have hmem_IP : ∀ X : D, X ∈ IP ↔ RightDivides k F P X := by
    intro X
    rw [Submodule.mem_span_singleton, rightDivides_iff]
    constructor
    · rintro ⟨A, hA⟩; exact ⟨A, hA.symm⟩
    · rintro ⟨A, hA⟩; exact ⟨A, hA.symm⟩
  have hmem_IPtilde : ∀ X : D, X ∈ IPtilde ↔ RightDivides k F Ptilde X := by
    intro X
    rw [Submodule.mem_span_singleton, rightDivides_iff]
    constructor
    · rintro ⟨A, hA⟩; exact ⟨A, hA.symm⟩
    · rintro ⟨A, hA⟩; exact ⟨A, hA.symm⟩
  have hPne : P ≠ 0 := isMonicOp_ne_zero k F hP
  have hPtne : Ptilde ≠ 0 := isMonicOp_ne_zero k F hPtilde
  constructor
  · rintro ⟨Q, hQ, hg1, _, c, hc, heq⟩
    let mulQ : D →ₗ[D] (D ⧸ IP) :=
      { toFun := fun X ↦ Submodule.Quotient.mk (X * Q)
        map_add' := fun X Y ↦ by rw [add_mul]; rfl
        map_smul' := fun A X ↦ by
          change Submodule.Quotient.mk ((A * X) * Q) = A • Submodule.Quotient.mk (X * Q)
          rw [mul_assoc]; rfl }
    have hker : IPtilde ≤ LinearMap.ker mulQ := by
      intro X hX
      rw [LinearMap.mem_ker]
      rcases (rightDivides_iff k F).mp ((hmem_IPtilde X).mp hX) with ⟨A, rfl⟩
      change Submodule.Quotient.mk ((A * Ptilde) * Q) = 0
      rw [Submodule.Quotient.mk_eq_zero, hmem_IP, mul_assoc, heq, ← mul_assoc]
      exact rightDivides_trans k F ((isLclm_iff k F).mp (lclm_spec k F hPne hQ)).2.1
        (rightDivides_mul_left k F _ (A * OreExtension.C c))
    let φ : (D ⧸ IPtilde) →ₗ[D] (D ⧸ IP) := Submodule.liftQ IPtilde mulQ hker
    have hbij : Function.Bijective φ := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective IPtilde x
        change Submodule.Quotient.mk (X * Q) = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero, hmem_IP] at hx
        have hM_dvd : RightDivides k F (lclm k F P Q) (X * Q) :=
          ((isLclm_iff k F).mp (lclm_spec k F hPne hQ)).2.2.2 (X * Q) hx
            (rightDivides_mul_left k F Q X)
        have hPQ_dvd : RightDivides k F (Ptilde * Q) (X * Q) := by
          rw [heq]
          exact (rightDivides_C_mul_iff k F hc _ _).mpr hM_dvd
        rcases (rightDivides_iff k F).mp hPQ_dvd with ⟨A, hA⟩
        have hX : X = A * Ptilde := uniDiffOp_mul_right_cancel k F hQ (by rw [hA, mul_assoc])
        rw [Submodule.Quotient.mk_eq_zero, hmem_IPtilde, rightDivides_iff]
        exact ⟨A, hX⟩
      · intro y
        obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective IP y
        obtain ⟨A, B, hAB⟩ := (gcrd_eq_one_iff k F (Or.inl hPne)).mp hg1
        refine ⟨Submodule.Quotient.mk (Y * B), ?_⟩
        change Submodule.Quotient.mk ((Y * B) * Q) = Submodule.Quotient.mk Y
        rw [Submodule.Quotient.eq, hmem_IP]
        have hdiff : Y * B * Q - Y = -(Y * A) * P := by
          have h1 : B * Q = 1 - A * P := eq_sub_of_add_eq' hAB
          rw [mul_assoc, h1, mul_sub, mul_one, neg_mul, mul_assoc]
          abel
        rw [hdiff]
        exact rightDivides_mul_left k F P _
    exact ⟨LinearEquiv.ofBijective φ hbij⟩
  · rintro ⟨ψ⟩
    by_cases hP1 : P = 1
    · have hPt1 : Ptilde = 1 := by
        have h1 : ψ (Submodule.Quotient.mk (p := IPtilde) (1 : D)) = 0 := by
          obtain ⟨Y, hY⟩ := Submodule.Quotient.mk_surjective IP (ψ (Submodule.Quotient.mk 1))
          rw [← hY, Submodule.Quotient.mk_eq_zero, hmem_IP, hP1]
          exact rightDivides_one k F Y
        have h1' : Submodule.Quotient.mk (p := IPtilde) (1 : D) = 0 :=
          ψ.injective (h1.trans (map_zero ψ).symm)
        rw [Submodule.Quotient.mk_eq_zero, hmem_IPtilde] at h1'
        have hle := opDeg_le_of_rightDivides k F one_ne_zero h1'
        rw [opDeg_one] at hle
        exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F hPtilde (isMonicOp_one k F)
          h1' (by rw [opDeg_one]; omega)
      subst hP1 hPt1
      exact ⟨1, one_ne_zero, gcrd_one_left k F 1, isMonicOp_one k F, 1, one_ne_zero,
        by rw [lclm_one_left k F one_ne_zero, monicNormalize_one, OreExtension.C_one, mul_one]⟩
    · obtain ⟨Q, hQeq⟩ := Submodule.Quotient.mk_surjective IP
        (ψ (Submodule.Quotient.mk (p := IPtilde) (1 : D)))
      have hψ_mk : ∀ X : D, ψ (Submodule.Quotient.mk (p := IPtilde) X) =
          Submodule.Quotient.mk (p := IP) (X * Q) := by
        intro X
        have hX : Submodule.Quotient.mk (p := IPtilde) X =
            X • Submodule.Quotient.mk (p := IPtilde) (1 : D) := by
          change Submodule.Quotient.mk X = Submodule.Quotient.mk (X * 1)
          rw [mul_one]
        rw [hX, map_smul, ← hQeq]
        rfl
      obtain ⟨B', hB'⟩ := ψ.surjective (Submodule.Quotient.mk (p := IP) (1 : D))
      obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective IPtilde B'
      rw [hψ_mk B, Submodule.Quotient.eq, hmem_IP, rightDivides_iff] at hB'
      rcases hB' with ⟨A, hA⟩
      have hbez : (-A) * P + B * Q = 1 := by
        rw [neg_mul, ← hA]
        abel
      have hQne : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hbez
        have hdvd1 : RightDivides k F P 1 := (rightDivides_iff k F).mpr ⟨-A, hbez.symm⟩
        have hle := opDeg_le_of_rightDivides k F one_ne_zero hdvd1
        rw [opDeg_one] at hle
        exact hP1 (eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F hP (isMonicOp_one k F)
          hdvd1 (by rw [opDeg_one]; omega))
      have hg1 : gcrd k F P Q = 1 := (gcrd_eq_one_iff k F (Or.inl hPne)).mpr ⟨-A, B, hbez⟩
      have hPtQ_P : RightDivides k F P (Ptilde * Q) := by
        have h0 : Submodule.Quotient.mk (p := IPtilde) Ptilde = 0 := by
          rw [Submodule.Quotient.mk_eq_zero, hmem_IPtilde]
          exact rightDivides_refl k F Ptilde
        have h1 := hψ_mk Ptilde
        rw [h0, map_zero] at h1
        exact (hmem_IP (Ptilde * Q)).mp ((Submodule.Quotient.mk_eq_zero IP).mp h1.symm)
      have hmin : ∀ L : D, RightDivides k F P L → RightDivides k F Q L →
          RightDivides k F (Ptilde * Q) L := by
        intro L hPL hQL
        rcases (rightDivides_iff k F).mp hQL with ⟨V, rfl⟩
        have hV0 : ψ (Submodule.Quotient.mk (p := IPtilde) V) = 0 := by
          rw [hψ_mk V, Submodule.Quotient.mk_eq_zero, hmem_IP]
          exact hPL
        have hVmk : Submodule.Quotient.mk (p := IPtilde) V = 0 :=
          ψ.injective (hV0.trans (map_zero ψ).symm)
        rcases (rightDivides_iff k F).mp
            ((hmem_IPtilde V).mp ((Submodule.Quotient.mk_eq_zero IPtilde).mp hVmk))
          with ⟨U, rfl⟩
        exact (rightDivides_iff k F).mpr ⟨U, mul_assoc U Ptilde Q⟩
      have hM := (isLclm_iff k F).mp (lclm_spec k F hPne hQne)
      have hdvd_M : RightDivides k F (Ptilde * Q) (lclm k F P Q) :=
        hmin (lclm k F P Q) hM.2.1 hM.2.2.1
      have hM_dvd : RightDivides k F (lclm k F P Q) (Ptilde * Q) :=
        hM.2.2.2 (Ptilde * Q) hPtQ_P (rightDivides_mul_left k F Q Ptilde)
      have hPtQ_ne : Ptilde * Q ≠ 0 := uniDiffOp_mul_ne_zero k F hPtne hQne
      have hmon_eq : monicNormalize k F (Ptilde * Q) = lclm k F P Q := by
        refine eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F
          (monicNormalize_isMonicOp k F hPtQ_ne) hM.1
          ((rightDivides_monicNormalize_iff k F hPtQ_ne _).mpr hdvd_M) ?_
        rw [monicNormalize_opDeg k F hPtQ_ne]
        exact opDeg_le_of_rightDivides k F hPtQ_ne hM_dvd
      refine ⟨Q, hQne, hg1, hPtilde, opLC k F (Ptilde * Q),
        (opLC_eq_zero_iff k F).not.mpr hPtQ_ne, ?_⟩
      rw [← hmon_eq, C_opLC_mul_monicNormalize k F hPtQ_ne]

theorem isSimilar_refl {P : UniDiffOp k F δ} (hP : IsMonicOp k F P) : IsSimilar k F P P :=
  (isSimilar_iff_nonempty_linearEquiv k F hP hP).mpr ⟨LinearEquiv.refl _ _⟩

theorem isSimilar_symm {P Q : UniDiffOp k F δ} (hP : IsMonicOp k F P) (hQ : IsMonicOp k F Q)
    (h : IsSimilar k F P Q) : IsSimilar k F Q P := by
  obtain ⟨e⟩ := (isSimilar_iff_nonempty_linearEquiv k F hP hQ).mp h
  exact (isSimilar_iff_nonempty_linearEquiv k F hQ hP).mpr ⟨e.symm⟩

theorem isSimilar_trans {P Q R : UniDiffOp k F δ} (hP : IsMonicOp k F P) (hQ : IsMonicOp k F Q)
    (hR : IsMonicOp k F R) (h1 : IsSimilar k F P Q) (h2 : IsSimilar k F Q R) :
    IsSimilar k F P R := by
  obtain ⟨e1⟩ := (isSimilar_iff_nonempty_linearEquiv k F hP hQ).mp h1
  obtain ⟨e2⟩ := (isSimilar_iff_nonempty_linearEquiv k F hQ hR).mp h2
  exact (isSimilar_iff_nonempty_linearEquiv k F hP hR).mpr ⟨e1.trans e2⟩

/-- Reducing a similarity operator `Q` modulo `P` preserves similarity and ensures
`opDeg Q' < opDeg P` whenever `1 ≤ opDeg P` (`main.tex:665`). -/
theorem exists_isSimilarBy_lt_opDeg {Ptilde P Q : UniDiffOp k F δ}
    (hP : IsMonicOp k F P) (hPpos : 1 ≤ opDeg k F P) (h : IsSimilarBy k F Ptilde P Q) :
    ∃ Q' : UniDiffOp k F δ, IsSimilarBy k F Ptilde P Q' ∧ opDeg k F Q' < opDeg k F P := by
  have hPne : P ≠ 0 := isMonicOp_ne_zero k F hP
  rcases h with ⟨hQne, hg1, hPt_mon, c, hc, heq⟩
  let Q' := rightMod k F Q P
  let A := rightDiv k F Q P
  have hQ'_eq : Q' = Q - A * P := eq_sub_of_add_eq' (rightDiv_add_rightMod k F Q hPne)
  obtain ⟨U, V, hUV⟩ := (gcrd_eq_one_iff k F (Or.inl hPne)).mp hg1
  have hbez' : (U + V * A) * P + V * Q' = 1 := by
    rw [hQ'_eq, add_mul, mul_sub, mul_assoc]
    calc U * P + V * (A * P) + (V * Q - V * (A * P))
        = U * P + V * Q := by abel
      _ = 1 := hUV
  have hQ'ne : Q' ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hbez'
    have hle := opDeg_le_of_rightDivides k F one_ne_zero
      ((rightDivides_iff k F).mpr ⟨U + V * A, hbez'.symm⟩)
    rw [opDeg_one] at hle
    omega
  have hQ'lt : opDeg k F Q' < opDeg k F P := by
    rcases rightMod_spec k F Q hPne with h0 | hlt
    · exact (hQ'ne h0).elim
    · exact hlt
  have hg1' : gcrd k F P Q' = 1 := (gcrd_eq_one_iff k F (Or.inl hPne)).mpr ⟨U + V * A, V, hbez'⟩
  have hPtQ'_P : RightDivides k F P (Ptilde * Q') := by
    rw [hQ'_eq, mul_sub, ← mul_assoc]
    refine rightDivides_sub k F ?_ (rightDivides_mul_left k F P (Ptilde * A))
    rw [heq]
    exact rightDivides_trans k F ((isLclm_iff k F).mp (lclm_spec k F hPne hQne)).2.1
      (rightDivides_mul_left k F _ _)
  have hM' := (isLclm_iff k F).mp (lclm_spec k F hPne hQ'ne)
  have hM'_dvd : RightDivides k F (lclm k F P Q') (Ptilde * Q') :=
    hM'.2.2.2 (Ptilde * Q') hPtQ'_P (rightDivides_mul_left k F Q' Ptilde)
  have hPt_deg : opDeg k F Ptilde = opDeg k F P :=
    opDeg_eq_of_isSimilar k F hPne ⟨Q, hQne, hg1, hPt_mon, c, hc, heq⟩
  have hM'_deg : opDeg k F (lclm k F P Q') = opDeg k F P + opDeg k F Q' := by
    have := lclm_opDeg_add_gcrd_opDeg k F hPne hQ'ne
    rw [hg1', opDeg_one, add_zero] at this
    exact this
  have hPtQ'_ne : Ptilde * Q' ≠ 0 :=
    uniDiffOp_mul_ne_zero k F (isMonicOp_ne_zero k F hPt_mon) hQ'ne
  have hmon_eq : lclm k F P Q' = monicNormalize k F (Ptilde * Q') := by
    refine eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F hM'.1
      (monicNormalize_isMonicOp k F hPtQ'_ne)
      (rightDivides_trans k F hM'_dvd (rightDivides_monicNormalize k F (Ptilde * Q'))) ?_
    rw [monicNormalize_opDeg k F hPtQ'_ne,
      opDeg_mul k F (isMonicOp_ne_zero k F hPt_mon) hQ'ne, hPt_deg, hM'_deg]
  refine ⟨Q', ⟨hQ'ne, hg1', hPt_mon, opLC k F (Ptilde * Q'),
    (opLC_eq_zero_iff k F).not.mpr hPtQ'_ne, ?_⟩, hQ'lt⟩
  rw [hmon_eq, C_opLC_mul_monicNormalize k F hPtQ'_ne]

/-- **Irreducible operator** (`main.tex:585`): order `≥ 1` with no proper right-hand factors. -/
def IsIrreducibleOp (P : UniDiffOp k F δ) : Prop :=
  1 ≤ opDeg k F P ∧
    ∀ Q : UniDiffOp k F δ, RightDivides k F Q P → opDeg k F Q = 0 ∨ opDeg k F Q = opDeg k F P

theorem isIrreducibleOp_iff {P : UniDiffOp k F δ} :
    IsIrreducibleOp k F P ↔
      1 ≤ opDeg k F P ∧
        ∀ Q : UniDiffOp k F δ, RightDivides k F Q P →
          opDeg k F Q = 0 ∨ opDeg k F Q = opDeg k F P := by rfl

theorem isIrreducibleOp_ne_zero {P : UniDiffOp k F δ} (hP : IsIrreducibleOp k F P) : P ≠ 0 := by
  intro h0
  have := hP.1
  rw [h0, opDeg_zero] at this
  omega

theorem isIrreducibleOp_monicNormalize {P : UniDiffOp k F δ} (hP : IsIrreducibleOp k F P) :
    IsIrreducibleOp k F (monicNormalize k F P) := by
  have hPne := isIrreducibleOp_ne_zero k F hP
  refine ⟨by rw [monicNormalize_opDeg k F hPne]; exact hP.1, fun Q hQ ↦ ?_⟩
  rw [monicNormalize_opDeg k F hPne]
  have hQP : RightDivides k F Q P := by
    rw [← C_opLC_mul_monicNormalize k F hPne]
    exact rightDivides_trans k F hQ (rightDivides_mul_left k F _ _)
  exact hP.2 Q hQP

/-- Every operator of order `≥ 1` in `F⟨∂⟩` has a monic irreducible right-hand factor. -/
theorem exists_irreducible_right_factor {P : UniDiffOp k F δ} (hP : 1 ≤ opDeg k F P) :
    ∃ R : UniDiffOp k F δ, IsMonicOp k F R ∧ IsIrreducibleOp k F R ∧ RightDivides k F R P := by
  classical
  let S : Set ℕ :=
    { d | 1 ≤ d ∧ ∃ R : UniDiffOp k F δ, opDeg k F R = d ∧ RightDivides k F R P }
  have hSne : S.Nonempty := ⟨opDeg k F P, hP, P, rfl, rightDivides_refl k F P⟩
  let dMin := Nat.find hSne
  obtain ⟨hd1, R₀, hR₀deg, hR₀P⟩ := Nat.find_spec hSne
  have hR₀ne : R₀ ≠ 0 := by
    intro h0; rw [h0, opDeg_zero] at hR₀deg; omega
  let R := monicNormalize k F R₀
  refine ⟨R, monicNormalize_isMonicOp k F hR₀ne, ⟨?_, ?_⟩,
    (rightDivides_monicNormalize_iff k F hR₀ne P).mpr hR₀P⟩
  · rw [monicNormalize_opDeg k F hR₀ne, hR₀deg]; exact hd1
  · intro Q hQR
    by_cases hQ0 : opDeg k F Q = 0
    · exact Or.inl hQ0
    · right
      have hQ1 : 1 ≤ opDeg k F Q := by omega
      have hQP : RightDivides k F Q P :=
        rightDivides_trans k F hQR ((rightDivides_monicNormalize_iff k F hR₀ne P).mpr hR₀P)
      have hle1 : opDeg k F Q ≤ opDeg k F R :=
        opDeg_le_of_rightDivides k F (monicNormalize_ne_zero k F hR₀ne) hQR
      have hge1 : dMin ≤ opDeg k F Q := Nat.find_min' hSne ⟨hQ1, Q, rfl, hQP⟩
      rw [monicNormalize_opDeg k F hR₀ne, hR₀deg] at hle1 ⊢
      omega

/-- **Definition (1)** (`main.tex:585`): `P ∈ F⟨∂⟩` is completely reducible if it is a nonzero
scalar multiple of the `lclm` of a finite family of irreducible operators. -/
def IsCompletelyReducible (P : UniDiffOp k F δ) : Prop :=
  P ≠ 0 ∧ ∃ S : Finset (UniDiffOp k F δ),
    (∀ R ∈ S, IsIrreducibleOp k F R) ∧ P = OreExtension.C (opLC k F P) * lclmFinset k F S

theorem isCompletelyReducible_iff {P : UniDiffOp k F δ} :
    IsCompletelyReducible k F P ↔
      P ≠ 0 ∧ ∃ S : Finset (UniDiffOp k F δ),
        (∀ R ∈ S, IsIrreducibleOp k F R) ∧ P = OreExtension.C (opLC k F P) * lclmFinset k F S := by
  rfl

theorem isCompletelyReducible_of_monic_lclmFinset {S : Finset (UniDiffOp k F δ)}
    (hS : ∀ R ∈ S, IsIrreducibleOp k F R) :
    IsCompletelyReducible k F (lclmFinset k F S) := by
  have hSne : ∀ R ∈ S, R ≠ 0 := fun R hR ↦ isIrreducibleOp_ne_zero k F (hS R hR)
  refine ⟨lclmFinset_ne_zero k F hSne, S, hS, ?_⟩
  rw [(isMonicOp_iff k F).mp (lclmFinset_isMonicOp k F hSne), OreExtension.C_one, one_mul]

/-- **Definition (2)** (`main.tex:587`): `Q` is the maximal completely reducible right-hand factor
of `P` if `Q` is monic, completely reducible, right-divides `P`, and is divisible on the right by
every irreducible right-hand factor of `P`. -/
def IsMaxCompletelyReducibleRightFactor (P Q : UniDiffOp k F δ) : Prop :=
  IsMonicOp k F Q ∧ IsCompletelyReducible k F Q ∧ RightDivides k F Q P ∧
    ∀ R : UniDiffOp k F δ, IsIrreducibleOp k F R → RightDivides k F R P → RightDivides k F R Q

theorem isMaxCompletelyReducibleRightFactor_iff {P Q : UniDiffOp k F δ} :
    IsMaxCompletelyReducibleRightFactor k F P Q ↔
      IsMonicOp k F Q ∧ IsCompletelyReducible k F Q ∧ RightDivides k F Q P ∧
        ∀ R : UniDiffOp k F δ,
          IsIrreducibleOp k F R → RightDivides k F R P → RightDivides k F R Q := by rfl

/-- **Ore Theorem 8** (`main.tex:628`): Every completely reducible right-hand factor of `P`
right-divides the maximal completely reducible right-hand factor of `P`. -/
theorem rightDivides_mcr_of_isCompletelyReducible {P Q H : UniDiffOp k F δ}
    (hH : IsMaxCompletelyReducibleRightFactor k F P H)
    (hQ : IsCompletelyReducible k F Q) (hQP : RightDivides k F Q P) :
    RightDivides k F Q H := by
  rcases hQ with ⟨hQne, S, hSirr, hQeq⟩
  have hSne : ∀ R ∈ S, R ≠ 0 := fun R hR ↦ isIrreducibleOp_ne_zero k F (hSirr R hR)
  have hS_H : ∀ R ∈ S, RightDivides k F R H := by
    intro R hR
    have hRQ : RightDivides k F R Q := by
      rw [hQeq]
      exact rightDivides_trans k F (rightDivides_lclmFinset k F hSne hR)
        (rightDivides_mul_left k F _ _)
    exact hH.2.2.2 R (hSirr R hR) (rightDivides_trans k F hRQ hQP)
  have hlclm_H : RightDivides k F (lclmFinset k F S) H := lclmFinset_rightDivides k F hSne hS_H
  rw [hQeq]
  exact (rightDivides_C_mul_iff k F ((opLC_eq_zero_iff k F).not.mpr hQne) _ _).mpr hlclm_H

theorem isMaxCompletelyReducibleRightFactor_unique {P H₁ H₂ : UniDiffOp k F δ}
    (h1 : IsMaxCompletelyReducibleRightFactor k F P H₁)
    (h2 : IsMaxCompletelyReducibleRightFactor k F P H₂) : H₁ = H₂ := by
  have hdvd12 := rightDivides_mcr_of_isCompletelyReducible k F h2 h1.2.1 h1.2.2.1
  have hdvd21 := rightDivides_mcr_of_isCompletelyReducible k F h1 h2.2.1 h2.2.2.1
  have hle := opDeg_le_of_rightDivides k F (isMonicOp_ne_zero k F h1.1) hdvd21
  exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F h1.1 h2.1 hdvd12 hle

/-- Existence of the maximal completely reducible right-hand factor (**Ore Theorem 7**). -/
theorem exists_mcr_right_factor {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    ∃ H : UniDiffOp k F δ, IsMaxCompletelyReducibleRightFactor k F P H := by
  classical
  let Good (S : Finset (UniDiffOp k F δ)) : Prop :=
    (∀ R ∈ S, IsIrreducibleOp k F R ∧ RightDivides k F R P)
  have hdeg_le : ∀ S : Finset (UniDiffOp k F δ), Good S →
      opDeg k F (lclmFinset k F S) ≤ opDeg k F P := by
    intro S hS
    have hSne : ∀ R ∈ S, R ≠ 0 := fun R hR ↦ isIrreducibleOp_ne_zero k F (hS R hR).1
    exact opDeg_le_of_rightDivides k F hP
      (lclmFinset_rightDivides k F hSne fun R hR ↦ (hS R hR).2)
  let Dset : Finset ℕ := (Finset.range (opDeg k F P + 1)).filter
    fun d ↦ ∃ S : Finset (UniDiffOp k F δ), Good S ∧ opDeg k F (lclmFinset k F S) = d
  have h0_mem : 0 ∈ Dset := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ _, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
    rw [lclmFinset_empty, opDeg_one]
  let dMax := Dset.sup id
  have hdMax_mem : dMax ∈ Dset := by
    simpa [dMax] using Finset.sup_mem_of_nonempty (f := id) ⟨0, h0_mem⟩
  obtain ⟨S, hS, hSdeg⟩ := (Finset.mem_filter.mp hdMax_mem).2
  have hSne : ∀ R ∈ S, R ≠ 0 := fun R hR ↦ isIrreducibleOp_ne_zero k F (hS R hR).1
  let H := lclmFinset k F S
  have hHmon : IsMonicOp k F H := lclmFinset_isMonicOp k F hSne
  have hHne : H ≠ 0 := isMonicOp_ne_zero k F hHmon
  have hHcr : IsCompletelyReducible k F H :=
    isCompletelyReducible_of_monic_lclmFinset k F fun R hR ↦ (hS R hR).1
  have hHP : RightDivides k F H P := lclmFinset_rightDivides k F hSne fun R hR ↦ (hS R hR).2
  refine ⟨H, hHmon, hHcr, hHP, fun R hRirr hRP ↦ ?_⟩
  by_contra hnot
  have hRne : R ≠ 0 := isIrreducibleOp_ne_zero k F hRirr
  let G := gcrd k F R H
  have hG := (isGcrd_iff k F).mp (gcrd_spec k F (P := R) (Q := H) (Or.inl hRne))
  have hGdeg0 : opDeg k F G = 0 := by
    rcases hRirr.2 G hG.2.1 with h0 | hfull
    · exact h0
    · have hRmon_eq : monicNormalize k F R = G :=
        (eq_of_isMonicOp_of_rightDivides_of_opDeg_le k F hG.1 (monicNormalize_isMonicOp k F hRne)
          (rightDivides_trans k F hG.2.1 (rightDivides_monicNormalize k F R))
          (by rw [monicNormalize_opDeg k F hRne, hfull])).symm
      have hRH : RightDivides k F R H := by
        rw [← rightDivides_monicNormalize_iff k F hRne H, hRmon_eq]
        exact hG.2.2.1
      exact (hnot hRH).elim
  let S' := insert R S
  have hS' : Good S' := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQS
    · exact ⟨hRirr, hRP⟩
    · exact hS Q hQS
  have hS'ne : ∀ Q ∈ S', Q ≠ 0 := fun Q hQ ↦ isIrreducibleOp_ne_zero k F (hS' Q hQ).1
  let H' := lclmFinset k F S'
  have hH'eq : H' = lclm k F R H := by
    refine (lclm_eq_of_isLclm k F hRne hHne ((isLclm_iff k F).mpr ⟨lclmFinset_isMonicOp k F hS'ne,
      rightDivides_lclmFinset k F hS'ne (Finset.mem_insert_self R S),
      lclmFinset_rightDivides k F hSne fun Q hQ ↦
        rightDivides_lclmFinset k F hS'ne (Finset.mem_insert_of_mem hQ),
      fun L hRL hHL ↦ lclmFinset_rightDivides k F hS'ne fun Q hQ ↦ ?_⟩)).symm
    rcases Finset.mem_insert.mp hQ with rfl | hQS
    · exact hRL
    · exact rightDivides_trans k F (rightDivides_lclmFinset k F hSne hQS) hHL
  have hdeg_gt : dMax < opDeg k F H' := by
    have hsum := lclm_opDeg_add_gcrd_opDeg k F hRne hHne
    rw [← hH'eq] at hsum
    change opDeg k F H' + opDeg k F G = opDeg k F R + opDeg k F H at hsum
    change opDeg k F H = dMax at hSdeg
    have hR1 := hRirr.1
    omega
  have hH'in : opDeg k F H' ∈ Dset := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hdeg_le S' hS'), S', hS', rfl⟩
  have hle_max : opDeg k F H' ≤ dMax := Finset.le_sup (f := id) hH'in
  omega

/-- The canonical maximal completely reducible right-hand factor `mcrRightFactor P` of `P ≠ 0`. -/
def mcrRightFactor (P : UniDiffOp k F δ) : UniDiffOp k F δ :=
  @dite _ (P ≠ 0) (Classical.propDecidable _)
    (fun hP ↦ (exists_mcr_right_factor k F hP).choose) (fun _ ↦ 0)

theorem mcrRightFactor_spec {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    IsMaxCompletelyReducibleRightFactor k F P (mcrRightFactor k F P) := by
  unfold mcrRightFactor
  split_ifs
  exact (exists_mcr_right_factor k F hP).choose_spec

theorem mcrRightFactor_eq_of_spec {P H : UniDiffOp k F δ} (hP : P ≠ 0)
    (hH : IsMaxCompletelyReducibleRightFactor k F P H) : mcrRightFactor k F P = H :=
  isMaxCompletelyReducibleRightFactor_unique k F (mcrRightFactor_spec k F hP) hH

/-- **Maximal completely reducible (m.c.r.) decomposition** (**Ore Theorem 7**, `main.tex:590-593`):
`hs = [H_r, …, H_1]` is the m.c.r. decomposition of `P ≠ 0` if `P = C (opLC P) * hs.prod`,
each `H_i` has order `≥ 1`, and at every right-hand stage `H_i` is the maximal completely
reducible right-hand factor of `H_r * ⋯ * H_i`. -/
inductive IsMcrList : List (UniDiffOp k F δ) → UniDiffOp k F δ → Prop
  | nil : IsMcrList [] 1
  | snoc {hs : List (UniDiffOp k F δ)} {Q H : UniDiffOp k F δ} :
      IsMcrList hs Q →
      1 ≤ opDeg k F H →
      IsMaxCompletelyReducibleRightFactor k F (Q * H) H →
      IsMcrList (hs ++ [H]) (Q * H)

/-- Maximal completely reducible (m.c.r.) decomposition of a nonzero operator `P ∈ F⟨∂⟩` into a
list of monic maximal completely reducible factors (`main.tex:590-594`). -/
def IsMcrDecomposition (P : UniDiffOp k F δ) (hs : List (UniDiffOp k F δ)) : Prop :=
  P ≠ 0 ∧ IsMcrList k F hs (monicNormalize k F P)

theorem isMcrDecomposition_iff {P : UniDiffOp k F δ} {hs : List (UniDiffOp k F δ)} :
    IsMcrDecomposition k F P hs ↔ P ≠ 0 ∧ IsMcrList k F hs (monicNormalize k F P) := by rfl

theorem isMcrList_monic {hs : List (UniDiffOp k F δ)} {P : UniDiffOp k F δ}
    (h : IsMcrList k F hs P) : IsMonicOp k F P := by
  induction h with
  | nil => exact isMonicOp_one k F
  | snoc _ _ hH ih => exact isMonicOp_mul k F ih hH.1

theorem isMcrList_prod {hs : List (UniDiffOp k F δ)} {P : UniDiffOp k F δ}
    (h : IsMcrList k F hs P) : hs.prod = P := by
  induction h with
  | nil => rfl
  | snoc _ _ _ ih => simp [List.prod_append, ih]

/-- Existence of the m.c.r. decomposition (**Ore Theorem 7**, `main.tex:590-593`). -/
theorem exists_mcr_decomposition {P : UniDiffOp k F δ} (hP : P ≠ 0) :
    ∃ hs : List (UniDiffOp k F δ), IsMcrDecomposition k F P hs := by
  suffices h : ∀ d : ℕ, ∀ M : UniDiffOp k F δ, IsMonicOp k F M → opDeg k F M ≤ d →
      ∃ hs : List (UniDiffOp k F δ), IsMcrList k F hs M by
    obtain ⟨hs, hhs⟩ := h (opDeg k F P) (monicNormalize k F P) (monicNormalize_isMonicOp k F hP)
      (by rw [monicNormalize_opDeg k F hP])
    exact ⟨hs, hP, hhs⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M hMmon hMd
    by_cases hM0 : opDeg k F M = 0
    · have hM1 : M = 1 := by
        rw [uniDiffOp_eq_C_of_opDeg_eq_zero k F hM0]
        have hlc : M.coeff 0 = 1 := by
          have h1 := (isMonicOp_iff k F).mp hMmon
          rw [opLC_eq, hM0] at h1; exact h1
        rw [hlc, OreExtension.C_one]
      subst hM1
      exact ⟨[], IsMcrList.nil⟩
    · have hM1 : 1 ≤ opDeg k F M := by omega
      have hMne : M ≠ 0 := isMonicOp_ne_zero k F hMmon
      let H := mcrRightFactor k F M
      have hH := mcrRightFactor_spec k F hMne
      have hHne : H ≠ 0 := isMonicOp_ne_zero k F hH.1
      obtain ⟨R, _, hRirr, hRM⟩ := exists_irreducible_right_factor k F hM1
      have hH1 : 1 ≤ opDeg k F H :=
        hRirr.1.trans (opDeg_le_of_rightDivides k F hHne (hH.2.2.2 R hRirr hRM))
      rcases (rightDivides_iff k F).mp hH.2.2.1 with ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := fun h0 ↦ hMne (by rw [hQ, h0, zero_mul])
      have hQmon : IsMonicOp k F Q := by
        rw [isMonicOp_iff]
        have hlc := congrArg (opLC k F) hQ
        rw [(isMonicOp_iff k F).mp hMmon, opLC_mul, (isMonicOp_iff k F).mp hH.1, mul_one] at hlc
        exact hlc.symm
      have hQlt : opDeg k F Q < d := by
        have hdeg := congrArg (opDeg k F) hQ
        rw [opDeg_mul k F hQne hHne] at hdeg
        omega
      obtain ⟨hs', hhs'⟩ := ih (opDeg k F Q) hQlt Q hQmon le_rfl
      refine ⟨hs' ++ [H], ?_⟩
      rw [hQ]
      exact IsMcrList.snoc hhs' hH1 (hQ ▸ hH)

private lemma isMcrList_nil_of_eq_one {l : List (UniDiffOp k F δ)} {M : UniDiffOp k F δ}
    (h : IsMcrList k F l M) (hM : M = 1) : l = [] := by
  cases h with
  | nil => rfl
  | @snoc hs' Q H hQ hH1 hH =>
    have hQne : Q ≠ 0 := isMonicOp_ne_zero k F (isMcrList_monic k F hQ)
    have hHne : H ≠ 0 := isMonicOp_ne_zero k F hH.1
    have hdeg := congrArg (opDeg k F) hM
    rw [opDeg_mul k F hQne hHne, opDeg_one] at hdeg
    omega

private lemma isMcrList_snoc_inv {l : List (UniDiffOp k F δ)} {M : UniDiffOp k F δ}
    (h : IsMcrList k F l M) (hl : l ≠ []) :
    ∃ hs' Q H, l = hs' ++ [H] ∧ M = Q * H ∧ IsMcrList k F hs' Q ∧
      1 ≤ opDeg k F H ∧ IsMaxCompletelyReducibleRightFactor k F M H := by
  cases h with
  | nil => exact (hl rfl).elim
  | @snoc hs' Q H hQ hH1 hH => exact ⟨hs', Q, H, rfl, rfl, hQ, hH1, hH⟩

/-- Uniqueness of the m.c.r. decomposition (**Ore Theorem 7**, `main.tex:590`). -/
theorem mcr_decomposition_unique {P : UniDiffOp k F δ} {hs₁ hs₂ : List (UniDiffOp k F δ)}
    (h1 : IsMcrDecomposition k F P hs₁) (h2 : IsMcrDecomposition k F P hs₂) : hs₁ = hs₂ := by
  suffices h : ∀ (l₁ l₂ : List (UniDiffOp k F δ)) (M : UniDiffOp k F δ),
      IsMcrList k F l₁ M → IsMcrList k F l₂ M → l₁ = l₂ from
    h hs₁ hs₂ (monicNormalize k F P) h1.2 h2.2
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ M hM1 hM2
    have hM : M = 1 := by
      have := isMcrList_prod k F hM1
      simpa using this.symm
    exact (isMcrList_nil_of_eq_one k F hM2 hM).symm
  | append_singleton l₁' H₁ ih =>
    intro l₂ M hM1 hM2
    obtain ⟨hs₁', Q₁, H₁', hlist1, hMeq1, hQ₁, hH₁1, hH₁⟩ :=
      isMcrList_snoc_inv k F hM1 (by simp)
    have hsplit1 := List.append_inj' hlist1 (by simp)
    rcases hsplit1 with ⟨hl1eq, hH1eq⟩
    have hH1eq' : H₁ = H₁' := (List.cons.inj hH1eq).1
    subst hl1eq hH1eq'
    have hl₂_ne : l₂ ≠ [] := by
      intro hl2
      subst hl2
      have hM : M = 1 := by
        have := isMcrList_prod k F hM2
        simpa using this.symm
      have hnil := isMcrList_nil_of_eq_one k F hM1 hM
      simp at hnil
    obtain ⟨hs₂', Q₂, H₂, hlist2, hMeq2, hQ₂, _, hH₂⟩ := isMcrList_snoc_inv k F hM2 hl₂_ne
    have hHeq : H₁ = H₂ := isMaxCompletelyReducibleRightFactor_unique k F hH₁ hH₂
    subst hHeq
    have hQeq : Q₁ = Q₂ :=
      uniDiffOp_mul_right_cancel k F (isMonicOp_ne_zero k F hH₁.1) (hMeq1.symm.trans hMeq2)
    subst hQeq
    rw [hlist2, ih hs₂' Q₁ hQ₁ hQ₂]

end TransformationsAndMCR

end Papers.arxiv_2101_06576
