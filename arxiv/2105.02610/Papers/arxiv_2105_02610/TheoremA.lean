module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_02610.Preliminaries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proof of Theorem A and Schur–Hegarty Corollaries

Section 2 of Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
algebras* (`main.tex`, lines 73 and 87–178). This module constructs
the induced derivation action on the abelianization `L ⧸ derivedIdeal R L`, proves the quantitative
`D`-Schur bound (`Papers.arxiv_2105_02610.theoremA`), deduces the Schur corollaries for left
Leibniz and Lie algebras, proves the Stitzinger–Turner global finite-dimensionality proposition for
`L ⧸ dCenter L ⊤ le_top` without assuming `FiniteDimensional F L`, and deduces Hegarty's theorem
for left Leibniz and Lie algebras.

## Main declarations

- `Papers.arxiv_2105_02610.abelianizationDeriv`,
  `Papers.arxiv_2105_02610.abelianizationDerivHom`,
  `Papers.arxiv_2105_02610.abelianizationDerivHom_apply_mkQ`,
  `Papers.arxiv_2105_02610.adIdeal_le_ker_abelianizationDerivHom`,
  `Papers.arxiv_2105_02610.abelianizationDerivHom_eq_of_sub_mem_adIdeal`,
  `Papers.arxiv_2105_02610.finiteDimensional_range_abelianizationDeriv`: descent of derivations
  to the abelianization `L ⧸ derivedIdeal R L`, vanishing on inner left-adjoint derivations, and
  codimension bound on each induced image.
- `Papers.arxiv_2105_02610.theoremA`: if `D ⧸ adIdealOfLe D hAd` has dimension `k` and
  `L ⧸ dCenter L D hAd` has dimension `t`, then `dDerived L D` is finite-dimensional of dimension
  at most `t * (k + t)`.
- `Papers.arxiv_2105_02610.corollary_2_1`, `Papers.arxiv_2105_02610.corollary_2_2`: Schur's
  theorem for left Leibniz algebras (`dim [L, L] ≤ t ^ 2`) and Lie algebras (`dim [L, L] ≤
  t * (t + 1) / 2`).
- `Papers.arxiv_2105_02610.finiteDimensional_of_quotient_dCenter_top`,
  `Papers.arxiv_2105_02610.finiteDimensional_derivation_of_quotient_dCenter_top`: if
  `L ⧸ dCenter L ⊤ le_top` is finite-dimensional, then `L` and `LeftLeibnizDerivation F L` are
  finite-dimensional with `finrank F L ≤ finrank F (L ⧸ dCenter L ⊤ le_top) + finrank F [L, L]`.
- `Papers.arxiv_2105_02610.corollary_2_3`,
  `Papers.arxiv_2105_02610.finiteDimensional_lieDerivation_of_quotient_iInf_ker`,
  `Papers.arxiv_2105_02610.corollary_2_4_dDerived`,
  `Papers.arxiv_2105_02610.corollary_2_4`: Hegarty's theorem for left Leibniz algebras
  (`dim [L, Der(L)] ≤ t * (t + 1)`) and Lie algebras (`dim [L, Der(L)] ≤ t * (t + 1) / 2`),
  together with global finite-dimensionality of `L` and `LieDerivation F L L`, stated both via
  `dDerived` and directly on Mathlib's `LieDerivation F L L`.

## Source correspondence

- `main.tex`, Section 2 (lines 92–146):
  `Papers.arxiv_2105_02610.abelianizationDeriv`,
  `Papers.arxiv_2105_02610.abelianizationDerivHom`,
  `Papers.arxiv_2105_02610.abelianizationDerivHom_apply_mkQ`,
  `Papers.arxiv_2105_02610.adIdeal_le_ker_abelianizationDerivHom`,
  `Papers.arxiv_2105_02610.abelianizationDerivHom_eq_of_sub_mem_adIdeal`,
  `Papers.arxiv_2105_02610.finiteDimensional_range_abelianizationDeriv`.
- `main.tex`, Section 1 (line 73) and Section 2 (lines 88–155):
  `Papers.arxiv_2105_02610.theoremA`.
- `main.tex`, Section 2, Corollary 2.1 (lines 158–160):
  `Papers.arxiv_2105_02610.corollary_2_1`.
- `main.tex`, Section 2, Corollary 2.2 (lines 164–166):
  `Papers.arxiv_2105_02610.corollary_2_2`.
- `main.tex`, Section 2 (line 168):
  `Papers.arxiv_2105_02610.finiteDimensional_of_quotient_dCenter_top`,
  `Papers.arxiv_2105_02610.finiteDimensional_derivation_of_quotient_dCenter_top`.
- `main.tex`, Section 2, Corollary 2.3 (lines 170–172):
  `Papers.arxiv_2105_02610.corollary_2_3`.
- `main.tex`, Section 2, Corollary 2.4 (lines 176–178):
  `Papers.arxiv_2105_02610.finiteDimensional_lieDerivation_of_quotient_iInf_ker`,
  `Papers.arxiv_2105_02610.corollary_2_4_dDerived`,
  `Papers.arxiv_2105_02610.corollary_2_4`.
-/

public section

universe u v

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

/-! ### Abelianization derivations -/

section AbelianizationDeriv

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Every derivation `α` of `L` preserves the derived ideal `derivedIdeal R L`. -/
theorem apply_mem_derivedIdeal (α : LeftLeibnizDerivation R L) :
    ∀ x ∈ derivedIdeal R L, α x ∈ derivedIdeal R L := fun x hx ↦
  (LeftLeibnizDerivation.isDInvariant_iff (derivedIdeal R L).toSubmodule ⊤).mp
    (LeftLeibnizDerivation.derivedIdeal_isDInvariant ⊤) α (LieSubalgebra.mem_top α) x hx

/-- Induced derivation `α_{ab}` on the abelianization `L ⧸ derivedIdeal R L` obtained by descending
`α : LeftLeibnizDerivation R L` modulo `derivedIdeal R L`. -/
def abelianizationDeriv (α : LeftLeibnizDerivation R L) :
    LeftLeibnizDerivation R (L ⧸ derivedIdeal R L) :=
  α.quotientMap (derivedIdeal R L) (apply_mem_derivedIdeal α)

@[simp, grind =] theorem abelianizationDeriv_mkQ (α : LeftLeibnizDerivation R L) (x : L) :
    abelianizationDeriv α ((derivedIdeal R L).mkQ x) = (derivedIdeal R L).mkQ (α x) :=
  α.quotientMap_mkQ (derivedIdeal R L) (apply_mem_derivedIdeal α) x

variable (R L) in
/-- Lie algebra homomorphism sending each derivation `α` of `L` to its induced derivation `α_{ab}`
on the abelianization `L ⧸ derivedIdeal R L`. -/
def abelianizationDerivHom :
    LeftLeibnizDerivation R L →ₗ⁅R⁆ LeftLeibnizDerivation R (L ⧸ derivedIdeal R L) where
  toFun := abelianizationDeriv
  map_add' α β := LeftLeibnizDerivation.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := (derivedIdeal R L).mkQ_surjective q
    simp only [abelianizationDeriv_mkQ, LeftLeibnizDerivation.add_apply, map_add]
  map_smul' r α := LeftLeibnizDerivation.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := (derivedIdeal R L).mkQ_surjective q
    simp only [abelianizationDeriv_mkQ, LeftLeibnizDerivation.smul_apply, map_smul,
      RingHom.id_apply]
  map_lie' {α β} := LeftLeibnizDerivation.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := (derivedIdeal R L).mkQ_surjective q
    simp only [abelianizationDeriv_mkQ, LeftLeibnizDerivation.lie_apply, map_sub]

@[simp] theorem abelianizationDerivHom_apply (α : LeftLeibnizDerivation R L) :
    abelianizationDerivHom R L α = abelianizationDeriv α := by rfl

/-- Evaluating `abelianizationDerivHom R L α` on a quotient coset `(derivedIdeal R L).mkQ x` yields
`(derivedIdeal R L).mkQ (α x)`. -/
theorem abelianizationDerivHom_apply_mkQ (α : LeftLeibnizDerivation R L) (x : L) :
    abelianizationDerivHom R L α ((derivedIdeal R L).mkQ x) = (derivedIdeal R L).mkQ (α x) :=
  abelianizationDeriv_mkQ α x

/-- Every inner left-adjoint derivation `leftMulDeriv R L z` induces the zero derivation on the
abelianization `L ⧸ derivedIdeal R L`. -/
@[simp] theorem abelianizationDeriv_leftMulDeriv (z : L) :
    abelianizationDeriv (leftMulDeriv R L z) = 0 := by
  ext q
  obtain ⟨x, rfl⟩ := (derivedIdeal R L).mkQ_surjective q
  rw [abelianizationDeriv_mkQ, leftMulDeriv_apply, LeftLeibnizDerivation.zero_apply,
    (derivedIdeal R L).mkQ_eq_zero_iff]
  exact lie_mem_derivedIdeal z x

/-- Evaluating `abelianizationDerivHom R L` on `leftMulDeriv R L z` yields `0`. -/
theorem abelianizationDerivHom_leftMulDeriv (z : L) :
    abelianizationDerivHom R L (leftMulDeriv R L z) = 0 :=
  abelianizationDeriv_leftMulDeriv z

variable (R L) in
/-- The inner derivation ideal `adIdeal R L` is contained in the kernel of
`abelianizationDerivHom R L`. -/
theorem adIdeal_le_ker_abelianizationDerivHom :
    adIdeal R L ≤ (abelianizationDerivHom R L).ker := by
  intro α hα
  rw [LieHom.mem_ker, abelianizationDerivHom_apply]
  obtain ⟨z, rfl⟩ := (mem_adIdeal_iff R L).mp hα
  exact abelianizationDeriv_leftMulDeriv z

/-- Two derivations differing by an element of `adIdeal R L` induce the same derivation under
`abelianizationDerivHom R L`. -/
theorem abelianizationDerivHom_eq_of_sub_mem_adIdeal
    {α β : LeftLeibnizDerivation R L} (h : β - α ∈ adIdeal R L) :
    abelianizationDerivHom R L β = abelianizationDerivHom R L α := by
  have hker : abelianizationDerivHom R L (β - α) = 0 :=
    LieHom.mem_ker.mp (adIdeal_le_ker_abelianizationDerivHom R L h)
  exact sub_eq_zero.mp (by rwa [map_sub] at hker)

/-- Two derivations differing by an element of `adIdeal R L` induce equal derivations on
`L ⧸ derivedIdeal R L`. -/
theorem abelianizationDeriv_eq_of_sub_mem_adIdeal
    {α β : LeftLeibnizDerivation R L} (h : β - α ∈ adIdeal R L) :
    abelianizationDeriv β = abelianizationDeriv α :=
  abelianizationDerivHom_eq_of_sub_mem_adIdeal h

/-- The range of `abelianizationDeriv α` on `L ⧸ derivedIdeal R L` equals the image of
`LinearMap.range α.toLinearMap` under `(derivedIdeal R L).mkQ`. -/
theorem range_abelianizationDeriv (α : LeftLeibnizDerivation R L) :
    LinearMap.range (abelianizationDeriv α).toLinearMap =
      (LinearMap.range α.toLinearMap).map (derivedIdeal R L).mkQ.toLinearMap := by
  ext q
  simp only [LinearMap.mem_range, Submodule.mem_map, LeibnizHom.coe_toLinearMap,
    LeftLeibnizDerivation.coe_toLinearMap]
  constructor
  · rintro ⟨q', rfl⟩
    obtain ⟨x, rfl⟩ := (derivedIdeal R L).mkQ_surjective q'
    exact ⟨α x, ⟨x, rfl⟩, (abelianizationDeriv_mkQ α x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(derivedIdeal R L).mkQ x, abelianizationDeriv_mkQ α x⟩

end AbelianizationDeriv

/-! ### Proof of Theorem A -/

section TheoremA

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- For every `α ∈ D`, the image of `dCenter L D hAd` in `L ⧸ derivedIdeal F L` lies in the kernel
of `abelianizationDeriv α`. -/
theorem dCenter_map_mkQ_le_ker_abelianizationDeriv
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    {α : LeftLeibnizDerivation F L} (hα : α ∈ D) :
    (dCenter L D hAd).toSubmodule.map (derivedIdeal F L).mkQ.toLinearMap ≤
      LinearMap.ker (abelianizationDeriv α).toLinearMap := by
  rintro _ ⟨x, hx, rfl⟩
  rw [LinearMap.mem_ker, LeftLeibnizDerivation.coe_toLinearMap, LeibnizHom.coe_toLinearMap,
    abelianizationDeriv_mkQ, ((mem_dCenter_iff L D hAd).mp hx).2 α hα, map_zero]

/-- For every `α ∈ D`, if `L ⧸ dCenter L D hAd` is finite-dimensional, then the range of
`abelianizationDeriv α` on `L ⧸ derivedIdeal F L` is finite-dimensional of dimension at most
`finrank F (L ⧸ dCenter L D hAd)`. -/
theorem finiteDimensional_range_abelianizationDeriv
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    [FiniteDimensional F (L ⧸ dCenter L D hAd)]
    {α : LeftLeibnizDerivation F L} (hα : α ∈ D) :
    FiniteDimensional F (LinearMap.range (abelianizationDeriv α).toLinearMap) ∧
      Module.finrank F (LinearMap.range (abelianizationDeriv α).toLinearMap) ≤
        Module.finrank F (L ⧸ dCenter L D hAd) := by
  let g : L →ₗ[F] (L ⧸ derivedIdeal F L) :=
    (derivedIdeal F L).mkQ.toLinearMap.comp α.toLinearMap
  have hRange : LinearMap.range (abelianizationDeriv α).toLinearMap = LinearMap.range g := by
    rw [range_abelianizationDeriv, LinearMap.range_comp]
  have hKer : (dCenter L D hAd).toSubmodule ≤ LinearMap.ker g := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LeftLeibnizDerivation.coe_toLinearMap,
      LeibnizHom.coe_toLinearMap, ((mem_dCenter_iff L D hAd).mp hx).2 α hα, map_zero]
  have hFinG : FiniteDimensional F (LinearMap.range g) :=
    finiteDimensional_range_of_le_ker g (dCenter L D hAd).toSubmodule hKer
  have hRankG : Module.finrank F (LinearMap.range g) ≤ Module.finrank F (L ⧸ dCenter L D hAd) :=
    finrank_range_le_quotient g (dCenter L D hAd).toSubmodule hKer
  let e := LinearEquiv.ofEq _ _ hRange.symm
  exact ⟨e.finiteDimensional, e.symm.finrank_eq.trans_le hRankG⟩

private lemma finiteDimensional_iSup_fin_le {W : Type*} [AddCommGroup W] [Module F W]
    (k t : ℕ) (P : Fin k → Submodule F W)
    (hFin : ∀ j, FiniteDimensional F (P j))
    (hRank : ∀ j, Module.finrank F (P j) ≤ t) :
    FiniteDimensional F ↥(⨆ j : Fin k, P j) ∧
      Module.finrank F ↥(⨆ j : Fin k, P j) ≤ t * k := by
  induction k with
  | zero =>
    have hBot : (⨆ j : Fin 0, P j) = ⊥ := iSup_of_empty P
    let e := LinearEquiv.ofEq _ _ hBot.symm
    refine ⟨e.finiteDimensional, ?_⟩
    rw [e.symm.finrank_eq, finrank_bot, Nat.mul_zero]
  | succ k ih =>
    have hSplit : (⨆ j : Fin (k + 1), P j) = P 0 ⊔ ⨆ j : Fin k, P j.succ :=
      le_antisymm
        (iSup_le <| Fin.cases le_sup_left fun j ↦ le_sup_of_le_right (le_iSup (fun i ↦ P i.succ) j))
        (sup_le (le_iSup P 0) (iSup_le fun j ↦ le_iSup P j.succ))
    have hFin₀ : FiniteDimensional F (P 0) := hFin 0
    obtain ⟨hFinRest, hRankRest⟩ := ih (fun j ↦ P j.succ) (fun j ↦ hFin j.succ)
      (fun j ↦ hRank j.succ)
    have hFinSup : FiniteDimensional F ↥(P 0 ⊔ ⨆ j : Fin k, P j.succ) := inferInstance
    let e := LinearEquiv.ofEq _ _ hSplit.symm
    refine ⟨e.finiteDimensional, e.symm.finrank_eq.trans_le ?_⟩
    calc
      Module.finrank F ↥(P 0 ⊔ ⨆ j : Fin k, P j.succ) ≤
          Module.finrank F (P 0) + Module.finrank F ↥(⨆ j : Fin k, P j.succ) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ t + t * k := Nat.add_le_add (hRank 0) hRankRest
      _ = t * (k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Quantitative `D`-Schur theorem for left Leibniz algebras: if `D ≤ LeftLeibnizDerivation F L`
contains `adSubalgebra F L`, `D ⧸ adIdealOfLe D hAd` is finite-dimensional of dimension `k`, and
`L ⧸ dCenter L D hAd` is finite-dimensional of dimension `t`, then `dDerived L D` is
finite-dimensional and `finrank F (dDerived L D) ≤ t * (k + t)`. -/
theorem theoremA
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    [FiniteDimensional F (D ⧸ adIdealOfLe D hAd)]
    [FiniteDimensional F (L ⧸ dCenter L D hAd)] :
    FiniteDimensional F (dDerived L D) ∧
      Module.finrank F (dDerived L D) ≤
        Module.finrank F (L ⧸ dCenter L D hAd) *
          (Module.finrank F (D ⧸ adIdealOfLe D hAd) +
            Module.finrank F (L ⧸ dCenter L D hAd)) := by
  classical
  let K := derivedIdeal F L
  let J := adIdealOfLe D hAd
  let k := Module.finrank F (D ⧸ J)
  let t := Module.finrank F (L ⧸ dCenter L D hAd)
  have hFinQuotCenter : FiniteDimensional F (L ⧸ center F L) :=
    finiteDimensional_quotient_center_of_dCenter D hAd
  have hRankQuotCenter : Module.finrank F (L ⧸ center F L) ≤ t :=
    finrank_quotient_center_le_dCenter D hAd
  obtain ⟨hFinK, hRankK₀⟩ :=
    finiteDimensional_derivedIdeal_of_finiteDimensional_quotient_center (F := F) (L := L)
  have hRankK : Module.finrank F K ≤ t ^ 2 :=
    hRankK₀.trans (Nat.pow_le_pow_left hRankQuotCenter 2)
  let b := Module.finBasis F (D ⧸ J)
  let α : Fin k → D := fun j ↦ (Submodule.Quotient.mk_surjective J.toSubmodule (b j)).choose
  have hα_mk : ∀ j : Fin k, (Submodule.Quotient.mk (α j) : D ⧸ J) = b j := fun j ↦
    (Submodule.Quotient.mk_surjective J.toSubmodule (b j)).choose_spec
  let P : Fin k → Submodule F (L ⧸ K) :=
    fun j ↦ LinearMap.range (abelianizationDeriv (α j).1).toLinearMap
  let S : Submodule F (L ⧸ K) := ⨆ j : Fin k, P j
  have hMapLe : (dDerived L D).map K.mkQ.toLinearMap ≤ S := by
    rw [Submodule.map_le_iff_le_comap, dDerived_le_iff]
    intro β hβ y
    let q : D ⧸ J := Submodule.Quotient.mk ⟨β, hβ⟩
    let γ : D := ∑ j : Fin k, b.repr q j • α j
    have hqEq : J.toSubmodule.mkQ γ = q := by
      change J.toSubmodule.mkQ (∑ j : Fin k, b.repr q j • α j) = q
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hα_mk]
      exact b.sum_repr q
    have hDiffJ : (⟨β, hβ⟩ : D) - γ ∈ J := by
      rw [← LieSubmodule.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero,
        ← Submodule.mkQ_apply, map_sub]
      exact sub_eq_zero.mpr hqEq.symm
    have hDiffAd : β - γ.1 ∈ adIdeal F L := (mem_adIdealOfLe_iff hAd).mp hDiffJ
    have hDerivEq : abelianizationDeriv β = abelianizationDerivHom F L γ.1 :=
      abelianizationDeriv_eq_of_sub_mem_adIdeal hDiffAd
    have hγVal : γ.1 = ∑ j : Fin k, b.repr q j • (α j).1 := by
      change ((∑ j : Fin k, b.repr q j • α j : D) : LeftLeibnizDerivation F L) = _
      exact map_sum D.toSubmodule.subtype (fun j ↦ b.repr q j • α j) Finset.univ
    change K.mkQ (β y) ∈ S
    rw [← abelianizationDeriv_mkQ β y, hDerivEq, hγVal, map_sum]
    simp only [map_smul, abelianizationDerivHom_apply]
    have hEval :
        (∑ j : Fin k, b.repr q j • abelianizationDeriv (α j).1) (K.mkQ y) =
          ∑ j : Fin k, b.repr q j • abelianizationDeriv (α j).1 (K.mkQ y) := by
      let evMap : LeftLeibnizDerivation F (L ⧸ K) →ₗ[F] (L ⧸ K) :=
        { toFun := fun d ↦ d (K.mkQ y)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact map_sum evMap (fun j ↦ b.repr q j • abelianizationDeriv (α j).1) Finset.univ
    rw [hEval]
    refine Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S (b.repr q j) ?_
    exact le_iSup P j ⟨K.mkQ y, rfl⟩
  have hP : ∀ j : Fin k, FiniteDimensional F (P j) ∧ Module.finrank F (P j) ≤ t :=
    fun j ↦ finiteDimensional_range_abelianizationDeriv D hAd (α j).2
  obtain ⟨hFinS, hRankS⟩ :=
    finiteDimensional_iSup_fin_le k t P (fun j ↦ (hP j).1) (fun j ↦ (hP j).2)
  let M := dDerived L D
  let f : M →ₗ[F] (L ⧸ K) := K.mkQ.toLinearMap.comp M.subtype
  have hRangeF : LinearMap.range f ≤ S := by
    rwa [LinearMap.range_comp, Submodule.range_subtype]
  have hFinRange : FiniteDimensional F (LinearMap.range f) :=
    Submodule.finiteDimensional_of_le hRangeF
  have hRankRange : Module.finrank F (LinearMap.range f) ≤ t * k :=
    (Submodule.finrank_mono hRangeF).trans hRankS
  let kerEquiv : LinearMap.ker f ≃ₗ[F] K :=
    { toFun := fun x ↦ ⟨(x.1 : L), by
        have hx : K.mkQ (x.1 : L) = 0 := LinearMap.mem_ker.mp x.2
        exact (K.mkQ_eq_zero_iff).mp hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨⟨(u : L), derivedIdeal_le_dDerived L hAd u.2⟩, by
        rw [LinearMap.mem_ker]
        exact (K.mkQ_eq_zero_iff).mpr u.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hFinKer : FiniteDimensional F (LinearMap.ker f) := kerEquiv.symm.finiteDimensional
  have hRankKer : Module.finrank F (LinearMap.ker f) = Module.finrank F K := kerEquiv.finrank_eq
  have hFinQuotKer : FiniteDimensional F (M ⧸ LinearMap.ker f) :=
    f.quotKerEquivRange.symm.finiteDimensional
  have hFinM : FiniteDimensional F M := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨hFinM, ?_⟩
  calc
    Module.finrank F M =
        Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) :=
      (LinearMap.finrank_range_add_finrank_ker f).symm
    _ ≤ t * k + t ^ 2 := by rw [hRankKer]; exact Nat.add_le_add hRankRange hRankK
    _ = t * (k + t) := by rw [sq, Nat.mul_add]

/-! ### Schur corollaries (`D = Ad^l(L)`) -/

/-- Schur's theorem for left Leibniz algebras deduced from `theoremA` for `D = adSubalgebra F L`:
if `L ⧸ center F L` is finite-dimensional of dimension `t`, then `derivedIdeal F L` is
finite-dimensional of dimension at most `t ^ 2`. -/
theorem corollary_2_1 [FiniteDimensional F (L ⧸ center F L)] :
    FiniteDimensional F (derivedIdeal F L) ∧
      Module.finrank F (derivedIdeal F L) ≤ (Module.finrank F (L ⧸ center F L)) ^ 2 := by
  let D := adSubalgebra F L
  let eQuot : (L ⧸ dCenter L D le_rfl) ≃ₗ[F] (L ⧸ center F L) :=
    Submodule.quotEquivOfEq _ _ (congrArg LeftLeibnizIdeal.toSubmodule
      (dCenter_adSubalgebra_eq_center L))
  have hFinQuot : FiniteDimensional F (L ⧸ dCenter L D le_rfl) := eQuot.symm.finiteDimensional
  have hFinOuter : FiniteDimensional F (D ⧸ adIdealOfLe D le_rfl) := inferInstance
  obtain ⟨hFinD, hRankD⟩ := theoremA D le_rfl
  let eDerived : dDerived L D ≃ₗ[F] derivedIdeal F L :=
    LinearEquiv.ofEq _ _ (dDerived_adSubalgebra_eq_derivedIdeal L)
  refine ⟨eDerived.finiteDimensional, ?_⟩
  rw [← eDerived.finrank_eq]
  refine hRankD.trans ?_
  rw [finrank_adSubalgebra_quot_adIdealOfLe, zero_add, eQuot.finrank_eq, sq]

end TheoremA

/-- Schur's theorem for Lie algebras: if `L ⧸ LieAlgebra.center F L` is finite-dimensional of
dimension `t`, then `LieAlgebra.derivedSeries F L 1` is finite-dimensional of dimension at most
`t * (t + 1) / 2`. -/
theorem corollary_2_2 {F : Type u} {L : Type v} [Field F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F (L ⧸ LieAlgebra.center F L)] :
    FiniteDimensional F (LieAlgebra.derivedSeries F L 1) ∧
      Module.finrank F (LieAlgebra.derivedSeries F L 1) ≤
        Module.finrank F (L ⧸ LieAlgebra.center F L) *
          (Module.finrank F (L ⧸ LieAlgebra.center F L) + 1) / 2 :=
  ⟨(LieAlgebra.finiteDimensional_derivedSeries_one_of_finiteDimensional_quotient_center
      (F := F) (L := L)).1,
   LieAlgebra.finrank_derivedSeries_one_le_mul_succ_div_two (F := F) (L := L)⟩

/-! ### Stitzinger–Turner global finite-dimensionality and Hegarty corollaries -/

section Hegarty

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Stitzinger–Turner theorem for left Leibniz algebras: if the `⊤`-center
`dCenter L ⊤ le_top` has finite codimension in `L` (without assuming `FiniteDimensional F L`),
then `L` itself is finite-dimensional with
`finrank F L ≤ finrank F (L ⧸ dCenter L ⊤ le_top) + finrank F (derivedIdeal F L)`. -/
theorem finiteDimensional_of_quotient_dCenter_top
    [FiniteDimensional F
      (L ⧸ dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top)] :
    FiniteDimensional F L ∧
      Module.finrank F L ≤
        Module.finrank F
            (L ⧸ dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) +
          Module.finrank F (derivedIdeal F L) := by
  let Z := dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top
  let M : Submodule F L := Z.toSubmodule
  obtain ⟨W, hMW⟩ := Submodule.exists_isCompl M
  let eW : (L ⧸ M) ≃ₗ[F] W := M.quotientEquivOfIsCompl W hMW
  have hFinW : FiniteDimensional F W := eW.finiteDimensional
  have hRankW : Module.finrank F W = Module.finrank F (L ⧸ Z) := eW.symm.finrank_eq
  have hFinQuotCenter : FiniteDimensional F (L ⧸ center F L) :=
    finiteDimensional_quotient_center_of_dCenter ⊤ le_top
  have hFinK : FiniteDimensional F (derivedIdeal F L) := (corollary_2_1 (F := F) (L := L)).1
  let N : Submodule F L := W ⊔ (derivedIdeal F L).toSubmodule
  have hFinN : FiniteDimensional F N := inferInstance
  have hRankN : Module.finrank F N ≤
      Module.finrank F (L ⧸ Z) + Module.finrank F (derivedIdeal F L) := by
    calc
      Module.finrank F N ≤
          Module.finrank F W + Module.finrank F (derivedIdeal F L) :=
        Submodule.finrank_add_le_finrank_add_finrank W (derivedIdeal F L).toSubmodule
      _ = Module.finrank F (L ⧸ Z) + Module.finrank F (derivedIdeal F L) := by rw [hRankW]
  let MN : Submodule F M := (M ⊓ N).comap M.subtype
  obtain ⟨Q₀, hMNQ₀⟩ := Submodule.exists_isCompl MN
  have hQ₀ : IsCompl Q₀ MN := hMNQ₀.symm
  let Q : Submodule F L := Q₀.map M.subtype
  have hQM : Q ≤ M := fun _ ⟨m, _, hm⟩ ↦ hm ▸ m.2
  have hDisj : Disjoint Q N := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨⟨m, hmQ₀, rfl⟩, hxN⟩
    have hmMN : m ∈ MN := ⟨m.2, hxN⟩
    have hm0 : m = 0 := (Submodule.mem_bot F).mp (hQ₀.disjoint.le_bot ⟨hmQ₀, hmMN⟩)
    rw [hm0, map_zero]
    exact Submodule.zero_mem ⊥
  have hCodisj : Codisjoint Q N := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hxMW : x ∈ M ⊔ W := hMW.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hxMW
    have hmQ₀ : (⟨m, hm⟩ : M) ∈ Q₀ ⊔ MN := hQ₀.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨q₀, hq₀, u₀, hu₀, hmu⟩ := Submodule.mem_sup.mp hmQ₀
    have hmEq : m = (q₀ : L) + (u₀ : L) := (congrArg Subtype.val hmu).symm
    rw [hmEq, add_assoc]
    exact Submodule.add_mem_sup ⟨q₀, hq₀, rfl⟩
      (Submodule.add_mem _ hu₀.2 (Submodule.mem_sup_left hw))
  have hQN : IsCompl Q N := ⟨hDisj, hCodisj⟩
  let π : L →ₗ[F] L := Q.subtype.comp (Q.projectionOnto N hQN)
  have hπCenter : ∀ x : L, π x ∈ center F L := fun x ↦
    dCenter_le_center L le_top (hQM (Q.projectionOnto N hQN x).2)
  let δ : LeftLeibnizDerivation F L :=
    { toLinearMap := π
      leibniz' := fun a b ↦ by
        have habN : ⁅a, b⁆ ∈ N := Submodule.mem_sup_right (lie_mem_derivedIdeal a b)
        have hLHS : π ⁅a, b⁆ = 0 := by
          change (Q.projectionOnto N hQN ⁅a, b⁆ : L) = 0
          rw [Submodule.projectionOnto_apply_of_mem_right hQN habN, ZeroMemClass.coe_zero]
        have h1 : ⁅π a, b⁆ = 0 := (mem_center_iff.mp (hπCenter a)).1 b
        have h2 : ⁅a, π b⁆ = 0 := (mem_center_iff.mp (hπCenter b)).2 a
        rw [hLHS, h1, h2, add_zero] }
  have hQbot : Q = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    have hδ0 : δ q = 0 :=
      ((mem_dCenter_iff L ⊤ le_top).mp (hQM hq)).2 δ (LieSubalgebra.mem_top δ)
    have hδq : δ q = q := by
      change (Q.projectionOnto N hQN q : L) = q
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hQN hq)
    rw [Submodule.mem_bot, ← hδq, hδ0]
  have hNtop : N = ⊤ := by
    have hsup := hQN.sup_eq_top
    rwa [hQbot, bot_sup_eq] at hsup
  let eTop : N ≃ₗ[F] L := LinearEquiv.ofTop N hNtop
  exact ⟨eTop.finiteDimensional, eTop.symm.finrank_eq.trans_le hRankN⟩

/-- If `L ⧸ dCenter L ⊤ le_top` is finite-dimensional over `F`, then the full derivation Lie
algebra `LeftLeibnizDerivation F L` is finite-dimensional. -/
theorem finiteDimensional_derivation_of_quotient_dCenter_top
    [FiniteDimensional F
      (L ⧸ dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top)] :
    FiniteDimensional F (LeftLeibnizDerivation F L) := by
  have hFinL : FiniteDimensional F L :=
    (finiteDimensional_of_quotient_dCenter_top (F := F) (L := L)).1
  infer_instance

/-- Hegarty's theorem for left Leibniz algebras: if `L ⧸ dCenter L ⊤ le_top` is finite-dimensional
of dimension `t`, then `dDerived L ⊤` is finite-dimensional of dimension at most `t * (t + 1)`. -/
theorem corollary_2_3
    [FiniteDimensional F
      (L ⧸ dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top)] :
    FiniteDimensional F
        (dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) ∧
      Module.finrank F
          (dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) ≤
        Module.finrank F
            (L ⧸ dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) *
          (Module.finrank F
              (L ⧸ dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) + 1) := by
  let Z := dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top
  let t := Module.finrank F (L ⧸ Z)
  obtain ⟨hFinL, hRankL⟩ := finiteDimensional_of_quotient_dCenter_top (F := F) (L := L)
  have hFinQuotCenter : FiniteDimensional F (L ⧸ center F L) :=
    finiteDimensional_quotient_center_of_dCenter ⊤ le_top
  have hRankQuotCenter : Module.finrank F (L ⧸ center F L) ≤ t :=
    finrank_quotient_center_le_dCenter ⊤ le_top
  have hRankK : Module.finrank F (derivedIdeal F L) ≤ t ^ 2 :=
    (corollary_2_1 (F := F) (L := L)).2.trans (Nat.pow_le_pow_left hRankQuotCenter 2)
  have hFinD : FiniteDimensional F
      (dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) :=
    Submodule.finiteDimensional_of_le le_top
  refine ⟨hFinD, ?_⟩
  calc
    Module.finrank F (dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) ≤
        Module.finrank F L := Submodule.finrank_le _
    _ ≤ t + Module.finrank F (derivedIdeal F L) := hRankL
    _ ≤ t + t ^ 2 := Nat.add_le_add_left hRankK t
    _ = t * (t + 1) := by rw [sq, Nat.mul_add, Nat.mul_one, Nat.add_comm]

end Hegarty

section LieHegarty

variable {F : Type u} {L : Type v} [Field F] [LieRing L] [LieAlgebra F L]

private lemma add_mul_sub_one_div_two (t : ℕ) :
    t + t * (t - 1) / 2 = t * (t + 1) / 2 := by
  cases t with
  | zero => rfl
  | succ n =>
    have hEq : (n + 1) * (n + 1 + 1) = (n + 1) * n + (n + 1) * 2 := by ring
    rw [Nat.add_sub_cancel, hEq, Nat.add_mul_div_right _ _ (by positivity : 0 < 2), Nat.add_comm]

/-- Hegarty's theorem for Lie algebras in `dCenter`/`dDerived` form: if `L ⧸ dCenter L ⊤ le_top` is
finite-dimensional of dimension `t`, then `dDerived L ⊤` is finite-dimensional of dimension at most
`t * (t + 1) / 2`. -/
theorem corollary_2_4_dDerived
    [FiniteDimensional F
      (L ⧸ LeftLeibnizAlgebra.dCenter L
        (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top)] :
    FiniteDimensional F
        (LeftLeibnizAlgebra.dDerived L
          (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) ∧
      Module.finrank F
          (LeftLeibnizAlgebra.dDerived L
            (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) ≤
        Module.finrank F
            (L ⧸ LeftLeibnizAlgebra.dCenter L
              (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) *
          (Module.finrank F
              (L ⧸ LeftLeibnizAlgebra.dCenter L
                (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) + 1) / 2 := by
  let Z := LeftLeibnizAlgebra.dCenter L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top
  let t := Module.finrank F (L ⧸ Z)
  obtain ⟨hFinL, hRankL⟩ := finiteDimensional_of_quotient_dCenter_top (F := F) (L := L)
  have hFinQuotLeibCenter : FiniteDimensional F (L ⧸ LeftLeibnizAlgebra.center F L) :=
    finiteDimensional_quotient_center_of_dCenter ⊤ le_top
  have hRankQuotLeibCenter : Module.finrank F (L ⧸ LeftLeibnizAlgebra.center F L) ≤ t :=
    finrank_quotient_center_le_dCenter ⊤ le_top
  let eCenterQuot : (L ⧸ LeftLeibnizAlgebra.center F L) ≃ₗ[F] (L ⧸ LieAlgebra.center F L) :=
    Submodule.quotEquivOfEq _ _ LeftLeibnizAlgebra.center_toSubmodule_eq_lieCenter
  have hFinQuotLieCenter : FiniteDimensional F (L ⧸ LieAlgebra.center F L) :=
    eCenterQuot.finiteDimensional
  have hRankQuotLieCenter : Module.finrank F (L ⧸ LieAlgebra.center F L) ≤ t :=
    eCenterQuot.symm.finrank_eq.trans_le hRankQuotLeibCenter
  obtain ⟨_, hRankDerivedLie⟩ :=
    LieAlgebra.finiteDimensional_derivedSeries_one_of_finiteDimensional_quotient_center
      (F := F) (L := L)
  let eDerived : LeftLeibnizAlgebra.derivedIdeal F L ≃ₗ[F] LieAlgebra.derivedSeries F L 1 :=
    LinearEquiv.ofEq _ _ LeftLeibnizAlgebra.derivedIdeal_toSubmodule_eq_derivedSeries_one
  have hRankK : Module.finrank F (LeftLeibnizAlgebra.derivedIdeal F L) ≤ t * (t - 1) / 2 := by
    rw [eDerived.finrank_eq]
    exact hRankDerivedLie.trans (Nat.div_le_div_right
      (Nat.mul_le_mul hRankQuotLieCenter (Nat.sub_le_sub_right hRankQuotLieCenter 1)))
  have hFinD : FiniteDimensional F
      (LeftLeibnizAlgebra.dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) :=
    Submodule.finiteDimensional_of_le le_top
  refine ⟨hFinD, ?_⟩
  calc
    Module.finrank F
        (LeftLeibnizAlgebra.dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L))) ≤
        Module.finrank F L := Submodule.finrank_le _
    _ ≤ t + Module.finrank F (LeftLeibnizAlgebra.derivedIdeal F L) := hRankL
    _ ≤ t + t * (t - 1) / 2 := Nat.add_le_add_left hRankK t
    _ = t * (t + 1) / 2 := add_mul_sub_one_div_two t

/-- Stitzinger–Turner global finite-dimensionality for Lie algebras directly in terms of Mathlib's
`LieDerivation F L L`: if `L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker α` is finite-dimensional,
then both `L` and `LieDerivation F L L` are finite-dimensional. -/
theorem finiteDimensional_lieDerivation_of_quotient_iInf_ker
    [FiniteDimensional F (L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker (α : L →ₗ[F] L))] :
    FiniteDimensional F L ∧ FiniteDimensional F (LieDerivation F L L) := by
  let eQuot :
      (L ⧸ LeftLeibnizAlgebra.dCenter L
        (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) ≃ₗ[F]
      (L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker (α : L →ₗ[F] L)) :=
    Submodule.quotEquivOfEq _ _ (LeftLeibnizAlgebra.dCenter_top_toSubmodule_eq_iInf_ker F L)
  have hFinQuot :
      FiniteDimensional F
        (L ⧸ LeftLeibnizAlgebra.dCenter L
          (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) :=
    eQuot.symm.finiteDimensional
  have hFinL : FiniteDimensional F L :=
    (finiteDimensional_of_quotient_dCenter_top (F := F) (L := L)).1
  have hFinDer : FiniteDimensional F (LeftLeibnizDerivation F L) :=
    finiteDimensional_derivation_of_quotient_dCenter_top (F := F) (L := L)
  exact ⟨hFinL, (LeftLeibnizDerivation.lieEquivLieDerivation F L).toLinearEquiv.finiteDimensional⟩

/-- Hegarty's theorem for Lie algebras directly in terms of Mathlib's `LieDerivation F L L`: if
`L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker α` is finite-dimensional of dimension `t`, then
`⨆ α : LieDerivation F L L, LinearMap.range α` is finite-dimensional of dimension at most
`t * (t + 1) / 2`. -/
theorem corollary_2_4
    [FiniteDimensional F (L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker (α : L →ₗ[F] L))] :
    FiniteDimensional F ↥(⨆ α : LieDerivation F L L, LinearMap.range (α : L →ₗ[F] L)) ∧
      Module.finrank F ↥(⨆ α : LieDerivation F L L, LinearMap.range (α : L →ₗ[F] L)) ≤
        Module.finrank F (L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker (α : L →ₗ[F] L)) *
          (Module.finrank F (L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker (α : L →ₗ[F] L)) + 1) /
          2 := by
  let eQuot :
      (L ⧸ LeftLeibnizAlgebra.dCenter L
        (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) ≃ₗ[F]
      (L ⧸ ⨅ α : LieDerivation F L L, LinearMap.ker (α : L →ₗ[F] L)) :=
    Submodule.quotEquivOfEq _ _ (LeftLeibnizAlgebra.dCenter_top_toSubmodule_eq_iInf_ker F L)
  have hFinQuot :
      FiniteDimensional F
        (L ⧸ LeftLeibnizAlgebra.dCenter L
          (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) le_top) :=
    eQuot.symm.finiteDimensional
  obtain ⟨hFinD, hRankD⟩ := corollary_2_4_dDerived (F := F) (L := L)
  let eDerived :
      LeftLeibnizAlgebra.dDerived L (⊤ : LieSubalgebra F (LeftLeibnizDerivation F L)) ≃ₗ[F]
      ↥(⨆ α : LieDerivation F L L, LinearMap.range (α : L →ₗ[F] L)) :=
    LinearEquiv.ofEq _ _ (LeftLeibnizAlgebra.dDerived_top_eq_iSup_range F L)
  refine ⟨eDerived.finiteDimensional, ?_⟩
  rw [← eDerived.finrank_eq, ← eQuot.finrank_eq]
  exact hRankD

end LieHegarty

end Papers.arxiv_2105_02610
