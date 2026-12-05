module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.Defs

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Error, Detection, and Average-Error Parameters, MDS Bridges, and Chromatic Reduction

This module formalizes the error-correcting, error-detecting, and average-error parameters
($p_k$, $p_{k,\mathrm{lin}}$, $r_k$, $q_{\varepsilon,k}$, $p_{\varepsilon,k}$,
$r_{\varepsilon,k}$), the exact equivalences between MDS conjectures and $\kappa_{n,k}$ erasure
codes, and the chromatic-to-MDS reduction theorem from Gonen, Langberg, and Sprintson,
*Minimizing the alphabet size in codes with restricted error sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».IsErrorCodeScheme`, `Papers.«arxiv-2102.02608».errorMinAlphabet`,
  `Papers.«arxiv-2102.02608».linearErrorMinAlphabet`: error-correcting alphabet parameters
  $p_k(G)$ and $p_{k,\mathrm{lin}}(G)$.
* `Papers.«arxiv-2102.02608».IsErrorDetectionScheme`,
  `Papers.«arxiv-2102.02608».detectMinAlphabet`: error-detecting alphabet parameter $r_k(G)$.
* `Papers.«arxiv-2102.02608».IsApproxKColoring`,
  `Papers.«arxiv-2102.02608».approxKChromaticNumber`,
  `Papers.«arxiv-2102.02608».avgErasureMinAlphabet`,
  `Papers.«arxiv-2102.02608».avgErrorMinAlphabet`,
  `Papers.«arxiv-2102.02608».avgDetectMinAlphabet`: $(1 - \varepsilon)$-$k$-coloring and
  average-error parameters $q_{\varepsilon,k}(G)$, $p_{\varepsilon,k}(G)$, and
  $r_{\varepsilon,k}(G)$.
* `Papers.«arxiv-2102.02608».nonlinearMDSConjecture_iff_completeUniformFin`,
  `Papers.«arxiv-2102.02608».linearMDSConjecture_iff_completeUniformFin`: MDS conjecture
  equivalences on $\kappa_{n,k}$.
* `Papers.«arxiv-2102.02608».erasureMinAlphabet_le_completeUniformFin`,
  `Papers.«arxiv-2102.02608».linearErasureMinAlphabet_le_completeUniformFin`,
  `Papers.«arxiv-2102.02608».erasureMinAlphabet_le_enextPrimePowSubOne`: chromatic-to-MDS and
  prime-power upper bounds for $q_k(G)$ and $q_{k,\mathrm{lin}}(G)$.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{con:MDS_new}` (`nonlinearMDSConjecture_iff_completeUniformFin`),
  `\label{con:MDS_linear_new}` (`linearMDSConjecture_iff_completeUniformFin`),
  `\label{the:reduction_new}` (`erasureMinAlphabet_le_completeUniformFin`,
  `linearErasureMinAlphabet_le_completeUniformFin`,
  `erasureMinAlphabet_le_enextPrimePowSubOne`),
  `\label{def:p_parameter}` (`IsErrorCodeScheme`, `errorMinAlphabet`, `linearErrorMinAlphabet`),
  `\label{def:r_parameter}` (`IsErrorDetectionScheme`, `detectMinAlphabet`),
  `\label{def:q_avr_eps_parameter}` (`IsAvgErasureCodeScheme`, `avgErasureMinAlphabet`,
  `IsAvgErrorCodeScheme`, `avgErrorMinAlphabet`, `IsAvgDetectionScheme`, `avgDetectMinAlphabet`),
  `\label{def:app_k_col}` (`IsApproxKColoring`, `approxKChromaticNumber`).

## Formalization Notes

* In `\label{con:MDS_new}`, `erasureMinAlphabet (completeUniform k V) k ≤ q` is equivalent to
  `∃ q' ≤ q, 2 ≤ q' ∧ ∃ C : Set (V → Fin q'), CodingTheory.IsNonlinearMDS k C` rather than
  existence at `Fin q` alone because nonlinear MDS existence is non-monotone in `q` (at
  `(|V|, k, q) = (4, 2, 6)` an extended Reed–Solomon code over `𝔽₃` yields `q₂(κ_{4,2}) = 3 ≤ 6`,
  whereas Tarry's theorem precludes a `(4, 2)` MDS code over `Fin 6`).
* In `\label{def:p_parameter}` (`linearErrorMinAlphabet`), linearity is the coding-theoretic
  linearity of the encoder `C : (Fin k → F) →ₗ[F] (V(G) → F)`.
* In `\label{def:r_parameter}` (`IsErrorDetectionScheme`), injectivity of `C` is included explicitly
  so distinct messages map to distinct codewords when recovering messages from error detection.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02608

open Hypergraph CodingTheory

section MDSBridges

private lemma le_ncard_of_erasureMinAlphabet_lt_top {V : Type*} {G : Hypergraph V} [Finite V(G)]
    {k : ℕ} (hera : erasureMinAlphabet G k < ⊤) {e : Set V} (he : e ∈ E(G)) : k ≤ e.ncard := by
  rw [erasureMinAlphabet_def, sInf_image_natCast_lt_top_iff] at hera
  obtain ⟨q, hq2, C, hC⟩ := hera
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hpow :=
    Nat.card_le_card_of_injective _ ((isGoodErasureEncoder_iff_injective G k C).mp hC e he)
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin] at hpow
  have hcard : k ≤ Nat.card {x : V(G) // (x : V) ∈ e} :=
    (Nat.pow_le_pow_iff_right (by omega)).mp hpow
  have hnc : {x : V(G) | (x : V) ∈ e}.ncard = Nat.card {x : V(G) // (x : V) ∈ e} := Set.ncard_def _
  have himg : Subtype.val '' {x : V(G) | (x : V) ∈ e} = e := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, _, hxe, hax⟩ ↦ hax ▸ hxe,
      fun hx ↦ ⟨x, G.mem_vertexSet_of_mem_edgeSet he hx, hx, rfl⟩⟩
  have himg' : (Subtype.val '' {x : V(G) | (x : V) ∈ e}).ncard = e.ncard := congrArg Set.ncard himg
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at himg'
  rw [← hnc, himg'] at hcard
  exact hcard

private lemma isNonlinearMDS_range_of_isGoodErasureEncoder {V F : Type*} [Fintype V] [Finite F]
    [Nonempty F] {k : ℕ} (hkV : k ≤ Fintype.card V)
    {C : (Fin k → F) → (V(completeUniform k V) → F)}
    (hC : IsGoodErasureEncoder (completeUniform k V) k C) :
    IsNonlinearMDS k
      (Set.range fun m v ↦ C m ((completeUniformVertexEquiv k V).symm v)) := by
  rw [isGoodErasureEncoder_iff_injective] at hC
  let uEq := completeUniformVertexEquiv k V
  let C' : (Fin k → F) → (V → F) := fun m v ↦ C m (uEq.symm v)
  obtain ⟨s₀, -, hs₀⟩ := Set.exists_subset_card_eq
    (show k ≤ (Set.univ : Set V).ncard by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact hkV)
  have hC'_inj : Function.Injective C' := fun m₁ m₂ hm ↦
    hC s₀ (mem_completeUniform_edgeSet.mpr hs₀) (funext fun v ↦ congrFun hm v.1.1)
  refine (isNonlinearMDS_def k (Set.range C')).mpr ⟨hkV, fun s hs ↦ ?_⟩
  let eRange : (Fin k → F) ≃ Set.range C' := Equiv.ofInjective C' hC'_inj
  have hinj_s : Function.Injective (fun (x : Set.range C') (i : s) ↦ x.1 i.1) := by
    intro x₁ x₂ hx; apply eRange.symm.injective
    apply hC s (mem_completeUniform_edgeSet.mpr hs); ext v
    have h1 : C' (eRange.symm x₁) = x₁.1 := congrArg Subtype.val (eRange.apply_symm_apply x₁)
    have h2 : C' (eRange.symm x₂) = x₂.1 := congrArg Subtype.val (eRange.apply_symm_apply x₂)
    have hv_eq : (completeUniformVertexEquiv k V).symm v.1.1 = v.1 :=
      Subtype.ext (completeUniformVertexEquiv_symm_apply k V v.1.1)
    simpa [C', uEq, ← h1, ← h2, hv_eq] using congrFun hx ⟨v.1.1, v.2⟩
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj_s, ?_⟩
  rw [Nat.card_congr eRange.symm, Nat.card_fun, Nat.card_fun, Nat.card_fin,
    Nat.card_coe_set_eq s, hs]

/-- **Fixed-alphabet equivalence between erasure codes on $\kappa_{V,k}$ and nonlinear MDS
codes**. -/
theorem exists_isGoodErasureEncoder_completeUniform_iff_isNonlinearMDS
    {V F : Type*} [Fintype V] [Finite F] [Nonempty F] {k : ℕ} (hkV : k ≤ Fintype.card V) :
    (∃ C : (Fin k → F) → (V(completeUniform k V) → F),
      IsGoodErasureEncoder (completeUniform k V) k C) ↔
      ∃ C : Set (V → F), IsNonlinearMDS k C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨_, isNonlinearMDS_range_of_isGoodErasureEncoder hkV hC⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite S
  have hcard : Fintype.card (Fin k → F) = Fintype.card S := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hS.natCard_eq.symm.trans (Nat.card_eq_fintype_card (α := S))
  let φ : (Fin k → F) ≃ S := Fintype.equivOfCardEq hcard
  refine ⟨fun m v ↦ (φ m).1 v.1, (isGoodErasureEncoder_iff_injective _ k _).mpr fun e he ↦ ?_⟩
  rw [mem_completeUniform_edgeSet] at he
  exact fun m₁ m₂ hm ↦ φ.injective ((hS.bijective_restrict he).1
    (funext fun i ↦ congrFun hm ⟨(completeUniformVertexEquiv k V).symm i.1, i.2⟩))

/-- **Fixed-field equivalence between linear erasure codes on $\kappa_{V,k}$ and linear MDS
codes**. -/
theorem exists_linear_isGoodErasureEncoder_completeUniform_iff_isMDS
    {V F : Type*} [Fintype V] [Field F] [Finite F] [DecidableEq F] {k : ℕ}
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    (∃ C : (Fin k → F) →ₗ[F] (V(completeUniform k V) → F),
      IsGoodErasureEncoder (completeUniform k V) k C) ↔
      ∃ C : TauCeti.LinearCode F V, TauCeti.IsMDS C ∧ Module.finrank F C = k := by
  let uEquiv : (V(completeUniform k V) → F) ≃ₗ[F] (V → F) :=
    LinearEquiv.funCongrLeft F F (completeUniformVertexEquiv k V).symm
  constructor
  · rintro ⟨C, hC⟩
    let L : TauCeti.LinearCode F V := LinearMap.range (uEquiv.toLinearMap.comp C)
    exact ⟨L, (isNonlinearMDS_coe_iff hk1).mp
      (isNonlinearMDS_range_of_isGoodErasureEncoder hkV hC)⟩
  · rintro ⟨L, hmds, hdim⟩
    let φ : (Fin k → F) ≃ₗ[F] L := LinearEquiv.ofFinrankEq (Fin k → F) L
      (by rw [Module.finrank_fin_fun, hdim])
    let C : (Fin k → F) →ₗ[F] (V(completeUniform k V) → F) :=
      uEquiv.symm.toLinearMap.comp (L.subtype.comp φ.toLinearMap)
    refine ⟨C, (isGoodErasureEncoder_iff_injective _ k C).mpr fun e he ↦ ?_⟩
    rw [mem_completeUniform_edgeSet] at he
    have hnonlin : IsNonlinearMDS k (L : Set (V → F)) := by
      have h1 := hmds.isNonlinearMDS; rwa [hdim] at h1
    exact fun m₁ m₂ hm ↦ φ.injective ((hnonlin.bijective_restrict he).1
      (funext fun i ↦ congrFun hm ⟨(completeUniformVertexEquiv k V).symm i.1, i.2⟩))

/-- Characterization of `erasureMinAlphabet (completeUniform k V) k ≤ q` via nonlinear MDS codes. -/
theorem erasureMinAlphabet_completeUniform_le_iff {V : Type*} [Fintype V] {k q : ℕ}
    (hkV : k ≤ Fintype.card V) :
    erasureMinAlphabet (completeUniform k V) k ≤ q ↔
      ∃ q' ≤ q, 2 ≤ q' ∧ ∃ C : Set (V → Fin q'), IsNonlinearMDS k C := by
  rw [erasureMinAlphabet_le_natCast_iff]
  refine exists_congr fun q' ↦ and_congr_right fun _ ↦ and_congr_right fun hq2 ↦ ?_
  have : Nonempty (Fin q') := ⟨⟨0, by omega⟩⟩
  exact exists_isGoodErasureEncoder_completeUniform_iff_isNonlinearMDS hkV

/-- Characterization of `linearErasureMinAlphabet (completeUniform k V) k ≤ q` via linear MDS
codes. -/
theorem linearErasureMinAlphabet_completeUniform_le_iff {V : Type*} [Fintype V] {k q : ℕ}
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    linearErasureMinAlphabet (completeUniform k V) k ≤ q ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
        Fintype.card F ≤ q ∧ ∃ C : TauCeti.LinearCode F V,
          TauCeti.IsMDS C ∧ Module.finrank F C = k := by
  rw [linearErasureMinAlphabet_le_natCast_iff]
  refine exists_congr fun F ↦ exists_congr fun hF ↦ exists_congr fun hFin ↦ ?_
  constructor
  · rintro ⟨hq, C, hC⟩
    refine ⟨Classical.decEq F, hq, ?_⟩
    exact (@exists_linear_isGoodErasureEncoder_completeUniform_iff_isMDS V F _ hF hFin.finite
      (Classical.decEq F) k hk1 hkV).mp ⟨C, hC⟩
  · rintro ⟨hDec, hq, C, hmds, hdim⟩
    exact ⟨hq, (@exists_linear_isGoodErasureEncoder_completeUniform_iff_isMDS V F _ hF hFin.finite
      hDec k hk1 hkV).mpr ⟨C, hmds, hdim⟩⟩

@[simp] theorem linearErasureMinAlphabet_completeUniformFin_one (n : ℕ) :
    linearErasureMinAlphabet (completeUniformFin n 1) 1 = 2 := by
  refine le_antisymm ?_
    ((two_le_erasureMinAlphabet _ 1).trans (erasureMinAlphabet_le_linearErasureMinAlphabet _ 1))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (V(completeUniformFin n 1) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (fun _ ↦ (0 : Fin 1))
  have hgood : IsGoodErasureEncoder (completeUniformFin n 1) 1 C := by
    rw [isGoodErasureEncoder_iff_injective]; intro e he m₁ m₂ hm
    rw [mem_completeUniformFin_edgeSet, Set.ncard_eq_one] at he
    obtain ⟨i₀, rfl⟩ := he; ext j; fin_cases j
    exact congrFun hm ⟨(completeUniformVertexEquiv 1 (Fin n)).symm i₀, rfl⟩
  exact (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder hgood).trans_eq
    (by rw [ZMod.card 2]; rfl)

/-- For all `n, k : ℕ`, `linearErasureMinAlphabet (completeUniformFin n k) k ≤ [n - 1]_{pp}`. -/
theorem linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow (n k : ℕ) :
    linearErasureMinAlphabet (completeUniformFin n k) k ≤ nextPrimePow ((n : ℤ) - 1) := by
  set q := nextPrimePow ((n : ℤ) - 1)
  have hn_le : n ≤ q + 1 := by
    have hle := le_nextPrimePow ((n : ℤ) - 1); change (n : ℤ) - 1 ≤ (q : ℤ) at hle; omega
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff q).mp (isPrimePow_nextPrimePow _)
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcardK : Fintype.card (GaloisField p m) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne', hpm]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hgood : IsGoodErasureEncoder (completeUniformFin n 0) 0
        (0 : (Fin 0 → GaloisField p m) →ₗ[GaloisField p m]
          (V(completeUniformFin n 0) → GaloisField p m)) :=
      ⟨fun _ ↦ Fin.elim0, fun _ _ msg ↦ Subsingleton.elim _ msg⟩
    exact (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder hgood).trans_eq
      (congrArg Nat.cast hcardK)
  · by_cases hkn : k ≤ n
    · classical
      obtain ⟨L, hmds, hdim, -⟩ := exists_isMDS_of_le_card_add_one
        (F := GaloisField p m) (J := Fin n) hk_pos (by rwa [Fintype.card_fin])
        (by rw [Fintype.card_fin, hcardK]; exact hn_le)
      obtain ⟨C₀, hC₀⟩ := (exists_linear_isGoodErasureEncoder_completeUniform_iff_isMDS
        (V := Fin n) (F := GaloisField p m) hk_pos (by rwa [Fintype.card_fin])).mpr ⟨L, hmds, hdim⟩
      exact (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder hC₀).trans_eq
        (congrArg Nat.cast hcardK)
    · have hgood : IsGoodErasureEncoder (completeUniformFin n k) k
          (0 : (Fin k → GaloisField p m) →ₗ[GaloisField p m]
            (V(completeUniformFin n k) → GaloisField p m)) := by
        refine ⟨fun _ _ ↦ 0, fun e he ↦ False.elim ?_⟩
        rw [mem_completeUniformFin_edgeSet] at he
        have hle_u := Set.ncard_le_ncard (Set.subset_univ e) (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_fin, he] at hle_u; omega
      exact (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder hgood).trans_eq
        (congrArg Nat.cast hcardK)

private lemma card_le_dim_add_one_of_isMDS_of_card_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {C : TauCeti.LinearCode F (Fin n)} (hmds : TauCeti.IsMDS C)
    (hqk : Fintype.card F ≤ Module.finrank F C) : n ≤ Module.finrank F C + 1 := by
  by_contra hgt
  obtain ⟨J, -, hJ_card⟩ := Set.exists_subset_card_eq
    (show Module.finrank F C + 2 ≤ (Set.univ : Set (Fin n)).ncard by
      rw [Set.ncard_univ, Nat.card_fin]; omega)
  classical
  let _ := Fintype.ofFinite J
  have hJ_fin : Fintype.card J = Module.finrank F C + 2 := by
    rw [Set.fintypeCard_eq_ncard, hJ_card]
  obtain ⟨hD_mds, hD_dim⟩ := hmds.puncture (J := J) (by omega)
  have hD_ne_top : TauCeti.puncture C J ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hJ_fin] at hD_dim; omega
  have hdual_mds : TauCeti.IsMDS (TauCeti.puncture C J).euclideanDual :=
    hD_mds.euclideanDual hD_ne_top
  have hdual_dim : Module.finrank F (TauCeti.puncture C J).euclideanDual = 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C J)
    rw [hD_dim, hJ_fin] at hsum; omega
  have hcontra := hdual_mds.card_le_card_add_one_of_finrank_eq_two hdual_dim
  omega

/-- **Equivalence between `CodingTheory.NonlinearMDSConjecture` and good erasure encoders on
$\kappa_{n,k}$** across all `2 ≤ k < q`, `q ≠ 6`. -/
theorem nonlinearMDSConjecture_iff_completeUniformFin :
    NonlinearMDSConjecture ↔
      ∀ q k : ℕ, 2 ≤ k → k < q → q ≠ 6 → ∀ n : ℕ,
        (∃ C : (Fin k → Fin q) → (V(completeUniformFin n k) → Fin q),
          IsGoodErasureEncoder (completeUniformFin n k) k C) →
          n ≤ mdsConjectureMaxLength q k := by
  rw [nonlinearMDSConjecture_def]
  refine forall_congr' fun q ↦ forall_congr' fun k ↦ imp_congr_right fun hk2 ↦
    imp_congr_right fun hkq ↦ imp_congr_right fun _ ↦ ?_
  rw [nonlinearMDSConjectureAt_def]; refine forall_congr' fun n ↦ ?_
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  by_cases hkn : k ≤ n
  · rw [completeUniformFin_def,
      exists_isGoodErasureEncoder_completeUniform_iff_isNonlinearMDS (by rwa [Fintype.card_fin])]
  · refine ⟨fun _ _ ↦ by rw [mdsConjectureMaxLength_def]; split_ifs <;> omega,
      fun _ ⟨_, hC⟩ ↦ by have hle := hC.le_card; rw [Fintype.card_fin] at hle; omega⟩

/-- **Exact equivalence between `CodingTheory.LinearMDSConjecture` and
`linearErasureMinAlphabet (completeUniformFin n k) k ≤ q`** across all prime powers `q` and
`2 ≤ k < q`. -/
theorem linearMDSConjecture_iff_completeUniformFin :
    LinearMDSConjecture ↔
      ∀ q k : ℕ, IsPrimePow q → 2 ≤ k → k < q → ∀ n : ℕ,
        linearErasureMinAlphabet (completeUniformFin n k) k ≤ q →
          n ≤ linearMDSConjectureMaxLength q k := by
  constructor
  · intro hconj q k _ hk2 hkq n hle
    by_cases hkn : k ≤ n
    · rw [completeUniformFin_def,
        linearErasureMinAlphabet_completeUniform_le_iff (by omega)
          (by rwa [Fintype.card_fin])] at hle
      obtain ⟨F, hF, hFin, hDec, hcard_le, C, hmds, hdim⟩ := hle
      let q' := @Fintype.card F hFin
      by_cases hq'k : q' ≤ k
      · have hn_le := @card_le_dim_add_one_of_isMDS_of_card_le F hF hFin hDec n C
          hmds (by omega)
        rw [linearMDSConjectureMaxLength_def]; split_ifs <;> omega
      · have hub := @LinearMDSConjecture.card_le_of_isMDS F (Fin n) hF hFin
          hDec _ C hconj hmds (by omega) (by omega)
        rw [Fintype.card_fin, hdim] at hub
        change n ≤ linearMDSConjectureMaxLength q' k at hub
        change q' ≤ q at hcard_le
        rcases eq_or_lt_of_le hcard_le with rfl | hlt
        · exact hub
        · rw [linearMDSConjectureMaxLength_def] at hub ⊢; split_ifs at hub ⊢ <;> omega
    · rw [linearMDSConjectureMaxLength_def]; split_ifs <;> omega
  · intro h; rw [linearMDSConjecture_def]; intro F _ _ _ n C hmds hk2 hkq
    obtain ⟨p, _, m, hp, hcardF⟩ := FiniteField.card' F
    have hpp : IsPrimePow (Fintype.card F) := ⟨p, (m : ℕ), hp.prime, m.2, hcardF.symm⟩
    have hkn : Module.finrank F C ≤ n := by simpa using hmds.isNonlinearMDS.le_card
    refine h (Fintype.card F) (Module.finrank F C) hpp hk2 hkq n ?_
    obtain ⟨C₀, hC₀⟩ := (exists_linear_isGoodErasureEncoder_completeUniform_iff_isMDS
      (V := Fin n) (F := F) (k := Module.finrank F C) (by omega)
      (by rwa [Fintype.card_fin])).mpr ⟨C, hmds, rfl⟩
    exact linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder hC₀

end MDSBridges

section ChromaticReduction

variable {V : Type*}

private lemma isGoodErasureEncoder_pullback_of_isKColoring {G : Hypergraph V} {χ k : ℕ}
    {g : V(G) → Fin χ} (hg : IsKColoring G k g) {F : Type*} [Nonempty F]
    {C₀ : (Fin k → F) → (V(completeUniformFin χ k) → F)}
    (hC₀ : IsGoodErasureEncoder (completeUniformFin χ k) k C₀) :
    IsGoodErasureEncoder G k
      (fun m v ↦ C₀ m ((completeUniformVertexEquiv k (Fin χ)).symm (g v))) := by
  rw [isGoodErasureEncoder_iff_injective] at hC₀ ⊢; intro e he m₁ m₂ hm
  obtain ⟨f, hf_sub, hf_card⟩ := Set.exists_subset_card_eq (hg e he).2
  apply hC₀ f (mem_completeUniformFin_edgeSet.mpr hf_card); ext u
  obtain ⟨v, hv_e, hgv⟩ := hf_sub u.2
  have hu_eq : (completeUniformVertexEquiv k (Fin χ)).symm (g v) = u.1 := Subtype.ext hgv
  simpa [hu_eq] using congrFun hm ⟨v, hv_e⟩

private lemma linearErasureMinAlphabet_le_completeUniformFin_of_lt_top {G : Hypergraph V} {k : ℕ}
    (hχ_lt : kChromaticNumber G k < ⊤) :
    linearErasureMinAlphabet G k ≤
      linearErasureMinAlphabet (completeUniformFin (kChromaticNumber G k).toNat k) k := by
  set χ := (kChromaticNumber G k).toNat
  obtain ⟨g, hg⟩ := kChromaticNumber_le_natCast_iff.mp
    (ENat.natCast_toNat_eq_self.mpr hχ_lt.ne).symm.le
  rw [linearErasureMinAlphabet_def (completeUniformFin χ k), le_sInf_iff]
  rintro _ ⟨_, ⟨F, hF, hFin, rfl, C₀, hC₀⟩, rfl⟩
  let C : (Fin k → F) →ₗ[F] (V(G) → F) :=
    (LinearMap.funLeft F F
      (fun v : V(G) ↦ (completeUniformVertexEquiv k (Fin χ)).symm (g v))).comp C₀
  have hgood : IsGoodErasureEncoder G k C :=
    @isGoodErasureEncoder_pullback_of_isKColoring V G χ k g hg F hF.toNontrivial.to_nonempty C₀ hC₀
  exact @linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder V G F hF hFin k C hgood

/-- When `V(G)` is finite, `linearErasureMinAlphabet G k < ⊤` iff every `e ∈ E(G)` has size
`≥ k`. -/
theorem linearErasureMinAlphabet_lt_top_iff {G : Hypergraph V} [Finite V(G)] {k : ℕ} :
    linearErasureMinAlphabet G k < ⊤ ↔ ∀ e ∈ E(G), k ≤ e.ncard :=
  ⟨fun hlt _ he ↦ le_ncard_of_erasureMinAlphabet_lt_top
    ((erasureMinAlphabet_le_linearErasureMinAlphabet G k).trans_lt hlt) he, fun h ↦
    (linearErasureMinAlphabet_le_completeUniformFin_of_lt_top
      (kChromaticNumber_lt_top_iff.mpr h)).trans_lt
      ((linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow _ k).trans_lt
        (ENat.natCast_lt_top _))⟩

/-- When `V(G)` is finite, `erasureMinAlphabet G k < ⊤` iff every `e ∈ E(G)` has size `≥ k`. -/
theorem erasureMinAlphabet_lt_top_iff {G : Hypergraph V} [Finite V(G)] {k : ℕ} :
    erasureMinAlphabet G k < ⊤ ↔ ∀ e ∈ E(G), k ≤ e.ncard :=
  ⟨fun hlt _ he ↦ le_ncard_of_erasureMinAlphabet_lt_top hlt he,
    fun h ↦ (erasureMinAlphabet_le_linearErasureMinAlphabet G k).trans_lt
      (linearErasureMinAlphabet_lt_top_iff.mpr h)⟩

/-- Whenever `V(G)` is finite and `erasureMinAlphabet G k < ⊤`, `kChromaticNumber G k < ⊤`. -/
theorem kChromaticNumber_lt_top_of_erasureMinAlphabet_lt_top {G : Hypergraph V} [Finite V(G)]
    {k : ℕ} (hq : erasureMinAlphabet G k < ⊤) : kChromaticNumber G k < ⊤ :=
  kChromaticNumber_lt_top_iff.mpr (erasureMinAlphabet_lt_top_iff.mp hq)

/-- **Reduction from $q_k(G)$ to $q_k(\kappa_{\chi_k(G),k})$**. -/
theorem erasureMinAlphabet_le_completeUniformFin {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hq : erasureMinAlphabet G k < ⊤) :
    erasureMinAlphabet G k ≤
      erasureMinAlphabet (completeUniformFin (kChromaticNumber G k).toNat k) k := by
  have hχ_lt := kChromaticNumber_lt_top_of_erasureMinAlphabet_lt_top hq
  set χ := (kChromaticNumber G k).toNat
  obtain ⟨g, hg⟩ := kChromaticNumber_le_natCast_iff.mp
    (ENat.natCast_toNat_eq_self.mpr hχ_lt.ne).symm.le
  rw [erasureMinAlphabet_def (completeUniformFin χ k), le_sInf_iff]
  rintro _ ⟨q, ⟨hq2, C₀, hC₀⟩, rfl⟩
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  exact erasureMinAlphabet_le_natCast_iff.mpr
    ⟨q, le_rfl, hq2, _, isGoodErasureEncoder_pullback_of_isKColoring hg hC₀⟩

/-- **Reduction from $q_{k,\mathrm{lin}}(G)$ to $q_{k,\mathrm{lin}}(\kappa_{\chi_k(G),k})$**. -/
theorem linearErasureMinAlphabet_le_completeUniformFin {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hq : erasureMinAlphabet G k < ⊤) :
    linearErasureMinAlphabet G k ≤
      linearErasureMinAlphabet (completeUniformFin (kChromaticNumber G k).toNat k) k :=
  linearErasureMinAlphabet_le_completeUniformFin_of_lt_top
    (kChromaticNumber_lt_top_of_erasureMinAlphabet_lt_top hq)

/-- **Prime-power upper bound on $q_k(G)$ and $q_{k,\mathrm{lin}}(G)$**. -/
theorem erasureMinAlphabet_le_enextPrimePowSubOne {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (hq : erasureMinAlphabet G k < ⊤) :
    erasureMinAlphabet G k ≤ linearErasureMinAlphabet G k ∧
      linearErasureMinAlphabet G k ≤ enextPrimePowSubOne (kChromaticNumber G k) := by
  refine ⟨erasureMinAlphabet_le_linearErasureMinAlphabet G k, ?_⟩
  have hχ_lt := kChromaticNumber_lt_top_of_erasureMinAlphabet_lt_top hq
  have hχ_eq : ((kChromaticNumber G k).toNat : ℕ∞) = kChromaticNumber G k :=
    ENat.natCast_toNat_eq_self.mpr hχ_lt.ne
  rw [← hχ_eq, enextPrimePowSubOne_natCast]
  exact (linearErasureMinAlphabet_le_completeUniformFin hq).trans
    (linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow _ k)

end ChromaticReduction

section ErrorAndDetectionCoding

variable {V : Type*}

/-- An **error-correcting coding scheme** `(C, D)` for `G` decodes every `m : Fin k → F` from
`overwriteWord G e (C m) v` for every `e ∈ E(G)` and `v : V(G) → F`. -/
def IsErrorCodeScheme (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → (Fin k → F)) : Prop :=
  ∀ e ∈ E(G), ∀ (m : Fin k → F) (v : V(G) → F), D (overwriteWord G e (C m) v) = m
theorem isErrorCodeScheme_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → (Fin k → F)) :
    IsErrorCodeScheme G k C D ↔
      ∀ e ∈ E(G), ∀ (m : Fin k → F) (v : V(G) → F), D (overwriteWord G e (C m) v) = m := Iff.rfl

/-- An encoder `C` is a **good error encoder** for `G` if `∃ D, IsErrorCodeScheme G k C D`. -/
def IsGoodErrorEncoder (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) : Prop := ∃ D, IsErrorCodeScheme G k C D
theorem isGoodErrorEncoder_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) :
    IsGoodErrorEncoder G k C ↔ ∃ D, IsErrorCodeScheme G k C D := Iff.rfl

/-- Over `[Nonempty F]`, `C` is a good error encoder for `G` iff overwritten words around distinct
messages are disjoint across all `e₁, e₂ ∈ E(G)`. -/
theorem isGoodErrorEncoder_iff_disjoint_overwrite (G : Hypergraph V) {F : Type*} [Nonempty F]
    (k : ℕ) (C : (Fin k → F) → (V(G) → F)) :
    IsGoodErrorEncoder G k C ↔
      ∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G), ∀ (m₁ m₂ : Fin k → F) (v₁ v₂ : V(G) → F),
        overwriteWord G e₁ (C m₁) v₁ = overwriteWord G e₂ (C m₂) v₂ → m₁ = m₂ := by
  refine ⟨fun ⟨D, hD⟩ e₁ he₁ e₂ he₂ m₁ m₂ v₁ v₂ heq ↦ by
    rw [← hD e₁ he₁ m₁ v₁, heq, hD e₂ he₂ m₂ v₂], fun hdisj ↦ ?_⟩
  refine ⟨fun y ↦ Classical.epsilon
    (fun m : Fin k → F ↦ ∃ e ∈ E(G), ∃ v : V(G) → F, y = overwriteWord G e (C m) v),
    fun e₁ he₁ m₁ v₁ ↦ ?_⟩
  obtain ⟨e₂, he₂, v₂, heq⟩ := Classical.epsilon_spec
    (p := fun m : Fin k → F ↦
      ∃ e ∈ E(G), ∃ v : V(G) → F, overwriteWord G e₁ (C m₁) v₁ = overwriteWord G e (C m) v)
    ⟨m₁, e₁, he₁, v₁, rfl⟩
  exact (hdisj e₁ he₁ e₂ he₂ m₁ _ v₁ v₂ heq).symm

/-- Transport of `IsGoodErrorEncoder` along an alphabet bijection `σ : F ≃ F'`. -/
theorem IsGoodErrorEncoder.map_equiv {G : Hypergraph V} {F F' : Type*} {k : ℕ}
    {C : (Fin k → F) → (V(G) → F)} (hC : IsGoodErrorEncoder G k C) (σ : F ≃ F') :
    IsGoodErrorEncoder G k (fun m v ↦ σ (C (σ.symm ∘ m) v)) := by
  obtain ⟨D, hD⟩ := hC
  refine ⟨fun y ↦ σ ∘ D (σ.symm ∘ y), fun e he m v ↦ ?_⟩
  dsimp only
  have hmap : (σ.symm ∘ overwriteWord G e (fun u ↦ σ (C (σ.symm ∘ m) u)) v) =
      overwriteWord G e (C (σ.symm ∘ m)) (σ.symm ∘ v) := by
    ext i; by_cases hi : (i : V) ∈ e <;> simp [hi]
  rw [hmap, hD e he (σ.symm ∘ m) (σ.symm ∘ v)]; ext j; simp

/-- The **minimum error-correcting alphabet size** $p_k(G) \in \mathbb{N}_\infty$. -/
def errorMinAlphabet (G : Hypergraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {q : ℕ | 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErrorEncoder G k C})
theorem errorMinAlphabet_def (G : Hypergraph V) (k : ℕ) :
    errorMinAlphabet G k = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {q : ℕ | 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErrorEncoder G k C}) := rfl

/-- The **minimum linear error-correcting alphabet size**
$p_{k,\mathrm{lin}}(G) \in \mathbb{N}_\infty$. -/
def linearErrorMinAlphabet (G : Hypergraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F),
    Fintype.card F = q ∧ ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErrorEncoder G k C})
theorem linearErrorMinAlphabet_def (G : Hypergraph V) (k : ℕ) :
    linearErrorMinAlphabet G k = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {q : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Fintype.card F = q ∧ ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErrorEncoder G k C}) := rfl

theorem errorMinAlphabet_le_natCast_iff {G : Hypergraph V} {k m : ℕ} :
    errorMinAlphabet G k ≤ m ↔
      ∃ q ≤ m, 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErrorEncoder G k C :=
  sInf_image_natCast_le_natCast_iff

/-- Universe-polymorphic upper bound on `errorMinAlphabet G k`. -/
theorem errorMinAlphabet_le_card_of_isGoodErrorEncoder {G : Hypergraph V} {F : Type*}
    [Fintype F] [Nontrivial F] {k : ℕ} {C : (Fin k → F) → (V(G) → F)}
    (hC : IsGoodErrorEncoder G k C) : errorMinAlphabet G k ≤ Fintype.card F :=
  errorMinAlphabet_le_natCast_iff.mpr
    ⟨Fintype.card F, le_rfl, Fintype.one_lt_card, _, hC.map_equiv (Fintype.equivFin F)⟩

theorem linearErrorMinAlphabet_le_natCast_iff {G : Hypergraph V} {k m : ℕ} :
    linearErrorMinAlphabet G k ≤ m ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Fintype.card F ≤ m ∧ ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErrorEncoder G k C := by
  rw [linearErrorMinAlphabet_def, sInf_image_natCast_le_natCast_iff]
  exact ⟨fun ⟨_, hqm, F, hF, hFin, hq, C, hC⟩ ↦ ⟨F, hF, hFin, hq.trans_le hqm, C, hC⟩,
    fun ⟨F, hF, hFin, hcard, C, hC⟩ ↦ ⟨@Fintype.card F hFin, hcard, F, hF, hFin, rfl, C, hC⟩⟩

/-- Universe-polymorphic upper bound on `linearErrorMinAlphabet G k`. -/
theorem linearErrorMinAlphabet_le_card_of_isGoodErrorEncoder {G : Hypergraph V} {F : Type*}
    [Field F] [Fintype F] {k : ℕ} {C : (Fin k → F) →ₗ[F] (V(G) → F)}
    (hC : IsGoodErrorEncoder G k C) : linearErrorMinAlphabet G k ≤ Fintype.card F := by
  obtain ⟨K, hFK, hFinK, σ, hcard⟩ := exists_small_field_ringEquiv F
  exact linearErrorMinAlphabet_le_natCast_iff.mpr
    ⟨K, hFK, hFinK, hcard.le, transportLinearEncoder σ C, hC.map_equiv σ.toEquiv⟩

/-- The minimum error-correcting alphabet size `errorMinAlphabet G k` is at least `2`. -/
theorem two_le_errorMinAlphabet (G : Hypergraph V) (k : ℕ) : 2 ≤ errorMinAlphabet G k :=
  (le_sInf_image_natCast_iff (a := 2)).mpr fun _ hq ↦ hq.1

/-- `errorMinAlphabet G k` never exceeds `linearErrorMinAlphabet G k`. -/
theorem errorMinAlphabet_le_linearErrorMinAlphabet (G : Hypergraph V) (k : ℕ) :
    errorMinAlphabet G k ≤ linearErrorMinAlphabet G k := by
  rw [linearErrorMinAlphabet_def, le_sInf_iff]
  rintro _ ⟨_, ⟨F, hF, hFin, rfl, C, hC⟩, rfl⟩
  exact @errorMinAlphabet_le_card_of_isGoodErrorEncoder _ G F hFin hF.toNontrivial k C hC

/-- Unrestricted boolean detection condition on `overwriteWord G e (C m) v`. -/
def IsUnrestrictedDetectionScheme (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → Bool) : Prop :=
  ∀ e ∈ E(G), ∀ (m : Fin k → F) (v : V(G) → F),
    D (overwriteWord G e (C m) v) = true ↔ C m ≠ overwriteWord G e (C m) v
theorem isUnrestrictedDetectionScheme_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → Bool) :
    IsUnrestrictedDetectionScheme G k C D ↔
      ∀ e ∈ E(G), ∀ (m : Fin k → F) (v : V(G) → F),
        D (overwriteWord G e (C m) v) = true ↔ C m ≠ overwriteWord G e (C m) v := Iff.rfl

/-- An **error-detection scheme** `(C, D)` for `G`: injective `C` and
`IsUnrestrictedDetectionScheme`. -/
def IsErrorDetectionScheme (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → Bool) : Prop :=
  Function.Injective C ∧ IsUnrestrictedDetectionScheme G k C D
theorem isErrorDetectionScheme_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → Bool) :
    IsErrorDetectionScheme G k C D ↔
      Function.Injective C ∧ IsUnrestrictedDetectionScheme G k C D := Iff.rfl

/-- An encoder `C` is a **good detection encoder** for `G` if `∃ D, IsErrorDetectionScheme G k C
D`. -/
def IsGoodDetectionEncoder (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) : Prop := ∃ D, IsErrorDetectionScheme G k C D
theorem isGoodDetectionEncoder_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) :
    IsGoodDetectionEncoder G k C ↔ ∃ D, IsErrorDetectionScheme G k C D := Iff.rfl

/-- Transport of `IsGoodDetectionEncoder` along an alphabet bijection `σ : F ≃ F'`. -/
theorem IsGoodDetectionEncoder.map_equiv {G : Hypergraph V} {F F' : Type*} {k : ℕ}
    {C : (Fin k → F) → (V(G) → F)} (hC : IsGoodDetectionEncoder G k C) (σ : F ≃ F') :
    IsGoodDetectionEncoder G k (fun m v ↦ σ (C (σ.symm ∘ m) v)) := by
  obtain ⟨D, hinj, hD⟩ := hC
  refine ⟨fun y ↦ D (σ.symm ∘ y), fun m₁ m₂ hm ↦ funext fun i ↦ σ.symm.injective
    (congrFun (hinj (funext fun x ↦ σ.injective (congrFun hm x))) i), fun e he m v ↦ ?_⟩
  dsimp only
  have hmap : (σ.symm ∘ overwriteWord G e (fun u ↦ σ (C (σ.symm ∘ m) u)) v) =
      overwriteWord G e (C (σ.symm ∘ m)) (σ.symm ∘ v) := by
    ext i; by_cases hi : (i : V) ∈ e <;> simp [hi]
  rw [hmap, hD e he (σ.symm ∘ m) (σ.symm ∘ v)]
  refine not_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · by_cases hi : (i : V) ∈ e
    · have hi' := congrFun h i; rw [overwriteWord_of_mem _ _ hi] at hi' ⊢
      exact (congrArg σ hi').trans (σ.apply_symm_apply (v i))
    · simp [hi]
  · by_cases hi : (i : V) ∈ e
    · have hi' := congrFun h i; rw [overwriteWord_of_mem _ _ hi] at hi' ⊢
      exact σ.injective (by simpa using hi')
    · simp [hi]

/-- The **minimum error-detecting alphabet size** $r_k(G) \in \mathbb{N}_\infty$. -/
def detectMinAlphabet (G : Hypergraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {q : ℕ | 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodDetectionEncoder G k C})
theorem detectMinAlphabet_def (G : Hypergraph V) (k : ℕ) :
    detectMinAlphabet G k = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {q : ℕ | 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodDetectionEncoder G k C}) := rfl
/-- The minimum error-detecting alphabet size `detectMinAlphabet G k` is at least `2`. -/
theorem two_le_detectMinAlphabet (G : Hypergraph V) (k : ℕ) : 2 ≤ detectMinAlphabet G k :=
  (le_sInf_image_natCast_iff (a := 2)).mpr fun _ hq ↦ hq.1
theorem detectMinAlphabet_le_natCast_iff {G : Hypergraph V} {k m : ℕ} :
    detectMinAlphabet G k ≤ m ↔
      ∃ q ≤ m, 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodDetectionEncoder G k C :=
  sInf_image_natCast_le_natCast_iff
/-- Universe-polymorphic upper bound on `detectMinAlphabet G k`. -/
theorem detectMinAlphabet_le_card_of_isGoodDetectionEncoder {G : Hypergraph V} {F : Type*}
    [Fintype F] [Nontrivial F] {k : ℕ} {C : (Fin k → F) → (V(G) → F)}
    (hC : IsGoodDetectionEncoder G k C) : detectMinAlphabet G k ≤ Fintype.card F :=
  detectMinAlphabet_le_natCast_iff.mpr
    ⟨Fintype.card F, le_rfl, Fintype.one_lt_card, _, hC.map_equiv (Fintype.equivFin F)⟩

end ErrorAndDetectionCoding

section ApproxAndAverageCoding

variable {V : Type*}

/-- A **`(1 - ε)`-`k`-coloring** of `G` assigns at least `k` colors on at least `(1 - ε) * |E(G)|`
edges. -/
def IsApproxKColoring (G : Hypergraph V) {C : Type*} (ε : ℝ) (k : ℕ) (g : V(G) → C) : Prop :=
  (1 - ε) * (E(G).ncard : ℝ) ≤
    ({e ∈ E(G) | (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
      k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard}.ncard : ℝ)
theorem isApproxKColoring_def (G : Hypergraph V) {C : Type*} (ε : ℝ) (k : ℕ) (g : V(G) → C) :
    IsApproxKColoring G ε k g ↔ (1 - ε) * (E(G).ncard : ℝ) ≤
      ({e ∈ E(G) | (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
        k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard}.ncard : ℝ) := Iff.rfl
@[simp, grind =] theorem isApproxKColoring_iff {G : Hypergraph V} {C : Type*} {ε : ℝ} {k : ℕ}
    {g : V(G) → C} : IsApproxKColoring G ε k g ↔ (1 - ε) * (E(G).ncard : ℝ) ≤
      ({e ∈ E(G) | (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
        k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard}.ncard : ℝ) := Iff.rfl

/-- Post-composing a `(1 - ε)`-`k`-coloring with an injective map preserves `IsApproxKColoring`. -/
theorem IsApproxKColoring.comp_injective {G : Hypergraph V} {C C' : Type*} {ε : ℝ} {k : ℕ}
    {g : V(G) → C} {f : C → C'} (hg : IsApproxKColoring G ε k g) (hf : Function.Injective f) :
    IsApproxKColoring G ε k (f ∘ g) := by
  rw [isApproxKColoring_def] at hg ⊢
  have hset : {e ∈ E(G) | ((f ∘ g) '' {v : V(G) | (v : V) ∈ e}).Finite ∧
      k ≤ ((f ∘ g) '' {v : V(G) | (v : V) ∈ e}).ncard} =
      {e ∈ E(G) | (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
        k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard} := by
    ext e; simp only [Set.mem_sep_iff]
    rw [Set.image_comp, Set.finite_image_iff hf.injOn, Set.ncard_image_of_injective _ hf]
  rwa [hset]

/-- The **`(1 - ε)`-`k`-chromatic number** $\chi_{\varepsilon,k}(G) \in \mathbb{N}_\infty$. -/
def approxKChromaticNumber (G : Hypergraph V) (ε : ℝ) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ g : V(G) → Fin m, IsApproxKColoring G ε k g})
theorem approxKChromaticNumber_def (G : Hypergraph V) (ε : ℝ) (k : ℕ) :
    approxKChromaticNumber G ε k =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ g : V(G) → Fin m, IsApproxKColoring G ε k g}) := rfl
theorem approxKChromaticNumber_le_natCast_iff {G : Hypergraph V} {ε : ℝ} {k m : ℕ} :
    approxKChromaticNumber G ε k ≤ m ↔ ∃ g : V(G) → Fin m, IsApproxKColoring G ε k g :=
  sInf_image_natCast_le_iff_of_upward {n : ℕ | ∃ g : V(G) → Fin n, IsApproxKColoring G ε k g}
    fun _ _ hab ⟨g, hg⟩ ↦ ⟨Fin.castLE hab ∘ g, hg.comp_injective (Fin.castLE_injective hab)⟩

private lemma cast_edge_mul_pow_pos {G : Hypergraph V} [Finite V(G)] (hne : E(G).Nonempty)
    (F : Type*) [Fintype F] [Nontrivial F] (k : ℕ) :
    (0 : ℝ) < ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos
    ((Set.ncard_pos (G.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(G)))).mpr hne)
    (pow_pos Fintype.card_pos k))

/-- An **average-error erasure coding scheme** `(C, D)` at error tolerance `ε : ℝ`. -/
def IsAvgErasureCodeScheme (G : Hypergraph V) {F : Type*} [Fintype F] (ε : ℝ) (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → Option F) → (Fin k → F)) : Prop :=
  (1 - ε) * ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) ≤
    ({p : E(G) × (Fin k → F) | D (erasureWord G p.1.1 (C p.2)) = p.2}.ncard : ℝ)
theorem isAvgErasureCodeScheme_def (G : Hypergraph V) {F : Type*} [Fintype F] (ε : ℝ) (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → Option F) → (Fin k → F)) :
    IsAvgErasureCodeScheme G ε k C D ↔
      (1 - ε) * ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) ≤
        ({p : E(G) × (Fin k → F) | D (erasureWord G p.1.1 (C p.2)) = p.2}.ncard : ℝ) := Iff.rfl

/-- Probability-ratio characterization of `IsAvgErasureCodeScheme`. -/
theorem isAvgErasureCodeScheme_iff_div {G : Hypergraph V} [Finite V(G)] (hne : E(G).Nonempty)
    {F : Type*} [Fintype F] [Nontrivial F] {ε : ℝ} {k : ℕ}
    {C : (Fin k → F) → (V(G) → F)} {D : (V(G) → Option F) → (Fin k → F)} :
    IsAvgErasureCodeScheme G ε k C D ↔
      1 - ε ≤ ({p : E(G) × (Fin k → F) | D (erasureWord G p.1.1 (C p.2)) = p.2}.ncard : ℝ) /
        ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) := by
  rw [isAvgErasureCodeScheme_def, le_div_iff₀ (cast_edge_mul_pow_pos hne F k)]

/-- The **minimum `ε`-average erasure alphabet size**
$q_{\varepsilon,k}(G) \in \mathbb{N}_\infty$. -/
def avgErasureMinAlphabet (G : Hypergraph V) (ε : ℝ) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 2 ≤ q ∧
    ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Option (Fin q)) → (Fin k → Fin q)),
      IsAvgErasureCodeScheme G ε k C D})
theorem avgErasureMinAlphabet_def (G : Hypergraph V) (ε : ℝ) (k : ℕ) :
    avgErasureMinAlphabet G ε k = sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 2 ≤ q ∧
      ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Option (Fin q)) → (Fin k → Fin q)),
        IsAvgErasureCodeScheme G ε k C D}) := rfl
theorem avgErasureMinAlphabet_le_natCast_iff {G : Hypergraph V} {ε : ℝ} {k m : ℕ} :
    avgErasureMinAlphabet G ε k ≤ m ↔ ∃ q ≤ m, 2 ≤ q ∧
      ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Option (Fin q)) → (Fin k → Fin q)),
        IsAvgErasureCodeScheme G ε k C D := sInf_image_natCast_le_natCast_iff

/-- An **average-error error-correcting coding scheme** `(C, D)` at error tolerance `ε : ℝ`. -/
def IsAvgErrorCodeScheme (G : Hypergraph V) {F : Type*} [Fintype F] (ε : ℝ) (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → (Fin k → F)) : Prop :=
  (1 - ε) * ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) ≤
    ({p : E(G) × (Fin k → F) | ∀ v : V(G) → F, D (overwriteWord G p.1.1 (C p.2) v) = p.2}.ncard :
      ℝ)
theorem isAvgErrorCodeScheme_def (G : Hypergraph V) {F : Type*} [Fintype F] (ε : ℝ) (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → (Fin k → F)) :
    IsAvgErrorCodeScheme G ε k C D ↔ (1 - ε) * ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) ≤
      ({p : E(G) × (Fin k → F) | ∀ v : V(G) → F, D (overwriteWord G p.1.1 (C p.2) v) = p.2}.ncard :
        ℝ) := Iff.rfl

/-- Probability-ratio characterization of `IsAvgErrorCodeScheme`. -/
theorem isAvgErrorCodeScheme_iff_div {G : Hypergraph V} [Finite V(G)] (hne : E(G).Nonempty)
    {F : Type*} [Fintype F] [Nontrivial F] {ε : ℝ} {k : ℕ}
    {C : (Fin k → F) → (V(G) → F)} {D : (V(G) → F) → (Fin k → F)} :
    IsAvgErrorCodeScheme G ε k C D ↔
      1 - ε ≤ ({p : E(G) × (Fin k → F) |
          ∀ v : V(G) → F, D (overwriteWord G p.1.1 (C p.2) v) = p.2}.ncard : ℝ) /
        ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) := by
  rw [isAvgErrorCodeScheme_def, le_div_iff₀ (cast_edge_mul_pow_pos hne F k)]

/-- The **minimum `ε`-average error-correcting alphabet size**
$p_{\varepsilon,k}(G) \in \mathbb{N}_\infty$. -/
def avgErrorMinAlphabet (G : Hypergraph V) (ε : ℝ) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 2 ≤ q ∧
    ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Fin q) → (Fin k → Fin q)),
      IsAvgErrorCodeScheme G ε k C D})
theorem avgErrorMinAlphabet_def (G : Hypergraph V) (ε : ℝ) (k : ℕ) :
    avgErrorMinAlphabet G ε k = sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 2 ≤ q ∧
      ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Fin q) → (Fin k → Fin q)),
        IsAvgErrorCodeScheme G ε k C D}) := rfl
theorem avgErrorMinAlphabet_le_natCast_iff {G : Hypergraph V} {ε : ℝ} {k m : ℕ} :
    avgErrorMinAlphabet G ε k ≤ m ↔ ∃ q ≤ m, 2 ≤ q ∧
      ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Fin q) → (Fin k → Fin q)),
        IsAvgErrorCodeScheme G ε k C D := sInf_image_natCast_le_natCast_iff

/-- An **average-error error-detection coding scheme** `(C, D)` at error tolerance `ε : ℝ`. -/
def IsAvgDetectionScheme (G : Hypergraph V) {F : Type*} [Fintype F] (ε : ℝ) (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → Bool) : Prop :=
  Function.Injective C ∧ (1 - ε) * ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) ≤
    ({p : E(G) × (Fin k → F) | ∀ v : V(G) → F,
      D (overwriteWord G p.1.1 (C p.2) v) = true ↔
        C p.2 ≠ overwriteWord G p.1.1 (C p.2) v}.ncard : ℝ)
theorem isAvgDetectionScheme_def (G : Hypergraph V) {F : Type*} [Fintype F] (ε : ℝ) (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → F) → Bool) :
    IsAvgDetectionScheme G ε k C D ↔ Function.Injective C ∧
      (1 - ε) * ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) ≤
        ({p : E(G) × (Fin k → F) | ∀ v : V(G) → F,
          D (overwriteWord G p.1.1 (C p.2) v) = true ↔
            C p.2 ≠ overwriteWord G p.1.1 (C p.2) v}.ncard : ℝ) := Iff.rfl

/-- Probability-ratio characterization of `IsAvgDetectionScheme`. -/
theorem isAvgDetectionScheme_iff_div {G : Hypergraph V} [Finite V(G)] (hne : E(G).Nonempty)
    {F : Type*} [Fintype F] [Nontrivial F] {ε : ℝ} {k : ℕ}
    {C : (Fin k → F) → (V(G) → F)} {D : (V(G) → F) → Bool} :
    IsAvgDetectionScheme G ε k C D ↔ Function.Injective C ∧
      1 - ε ≤ ({p : E(G) × (Fin k → F) | ∀ v : V(G) → F,
          D (overwriteWord G p.1.1 (C p.2) v) = true ↔
            C p.2 ≠ overwriteWord G p.1.1 (C p.2) v}.ncard : ℝ) /
        ((E(G).ncard * Fintype.card F ^ k : ℕ) : ℝ) := by
  rw [isAvgDetectionScheme_def, le_div_iff₀ (cast_edge_mul_pow_pos hne F k)]

/-- The **minimum `ε`-average error-detecting alphabet size**
$r_{\varepsilon,k}(G) \in \mathbb{N}_\infty$. -/
def avgDetectMinAlphabet (G : Hypergraph V) (ε : ℝ) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 2 ≤ q ∧
    ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Fin q) → Bool),
      IsAvgDetectionScheme G ε k C D})
theorem avgDetectMinAlphabet_def (G : Hypergraph V) (ε : ℝ) (k : ℕ) :
    avgDetectMinAlphabet G ε k = sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 2 ≤ q ∧
      ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Fin q) → Bool),
        IsAvgDetectionScheme G ε k C D}) := rfl
theorem avgDetectMinAlphabet_le_natCast_iff {G : Hypergraph V} {ε : ℝ} {k m : ℕ} :
    avgDetectMinAlphabet G ε k ≤ m ↔ ∃ q ≤ m, 2 ≤ q ∧
      ∃ (C : (Fin k → Fin q) → (V(G) → Fin q)) (D : (V(G) → Fin q) → Bool),
        IsAvgDetectionScheme G ε k C D := sInf_image_natCast_le_natCast_iff

end ApproxAndAverageCoding

end Papers.arxiv_2102_02608
