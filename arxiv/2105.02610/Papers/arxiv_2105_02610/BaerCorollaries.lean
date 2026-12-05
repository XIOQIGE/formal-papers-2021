module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_02610.TheoremB

/-!
# Baer Corollaries for Left Leibniz and Lie Algebras

Section 3 of Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
algebras* (`main.tex`, Corollaries 3.1 and 3.2, lines 212–220;
`arXiv:2105.02610` dated `2021-05-06`). This module deduces the Baer bounds for left Leibniz
algebras (`Papers.arxiv_2105_02610.corollary_3_1`) and Lie algebras
(`Papers.arxiv_2105_02610.corollary_3_2_centralSeries`,
`Papers.arxiv_2105_02610.corollary_3_2`) without assuming global finite-dimensionality of `L`.

## Main declarations

- `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_succ_of_quotient`,
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_le_pow`,
  `Papers.arxiv_2105_02610.corollary_3_1`: Baer's theorem for left Leibniz algebras
  (`dim γ_{k+1}(L) ≤ t ^ (k + 1) ≤ 2 ^ (k - 1) * t ^ (k + 1)` for `1 ≤ k`).
- `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_centralSeries`,
  `Papers.arxiv_2105_02610.corollary_3_2_centralSeries`,
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_of_quotient_ucs`,
  `Papers.arxiv_2105_02610.corollary_3_2`: Baer's theorem for Lie algebras (`dim γ_{k+1}(L) ≤
  t ^ k * (t - 1) / 2 ≤ t ^ k * (t + 1) / 2` for `1 ≤ k`), both on
  `LeftLeibnizAlgebra.upperCentralSeries` / `LeftLeibnizAlgebra.lowerCentralSeries` and directly on
  Mathlib's `(⊥ : LieIdeal F L).ucs k` and `LieModule.lowerCentralSeries F L L k`.

## Source correspondence

- `main.tex`, Section 3, Corollary 3.1 (lines 212–214):
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_succ_of_quotient`,
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_le_pow`,
  `Papers.arxiv_2105_02610.corollary_3_1`.
- `main.tex`, Section 3, Corollary 3.2 (lines 218–220):
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_centralSeries`,
  `Papers.arxiv_2105_02610.corollary_3_2_centralSeries`,
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_of_quotient_ucs`,
  `Papers.arxiv_2105_02610.corollary_3_2`.

## Formalization notes

- **Index convention `k ≥ 1` in Corollaries 3.1 and 3.2 (`main.tex`, lines 213 and 219)**: The
  corollaries `dim_F(γ_{k+1}(L)) ≤ 2^{k-1} t^{k+1}` and `dim_F(γ_{k+1}(L)) ≤ t^k(t + 1) / 2`
  treat `k ≥ 1` as a positive integer (in particular, `2^{k-1}` requires `k ≥ 1`), matching the
  explicit `1 ≤ k` hypothesis in `Papers.arxiv_2105_02610.corollary_3_1` and
  `Papers.arxiv_2105_02610.corollary_3_2`. The intermediate restriction step on
  `main.tex` line 203 in the proof of Theorem B (`Papers/arxiv_2105_02610/README.md`,
  `## Formalization Notes`) does not affect Corollaries 3.1 and 3.2, whose proofs induct directly
  via the one-step codimension bound
  `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_succ_of_quotient`.
-/

public section

universe u v

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

/-! ### Baer corollary for left Leibniz algebras (`D = Ad^l(L)`) -/

section OrdinaryBaer

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

private lemma upperCentralSeries_nat_succ_eq_comap_center (n : ℕ) :
    upperCentralSeries F L ((n + 1 : ℕ) : Ordinal.{v}) =
      (upperCentralSeries F (L ⧸ center F L) (n : ℕ)).comap (center F L).mkQ := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, Nat.cast_zero, upperCentralSeries_one, upperCentralSeries_zero]
    ext x
    rw [LeftLeibnizIdeal.mem_comap, LeftLeibnizIdeal.mem_bot, (center F L).mkQ_eq_zero_iff]
  | succ n ih =>
    ext x
    rw [LeftLeibnizIdeal.mem_comap, Nat.cast_add_one (n + 1), Nat.cast_add_one n,
      mem_upperCentralSeries_add_one_iff, mem_upperCentralSeries_add_one_iff]
    constructor
    · rintro ⟨hR, hL⟩
      refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := (center F L).mkQ_surjective q
        rw [← (center F L).mkQ.map_lie, ← LeftLeibnizIdeal.mem_comap, ← ih]
        exact hR y
      · obtain ⟨y, rfl⟩ := (center F L).mkQ_surjective q
        rw [← (center F L).mkQ.map_lie, ← LeftLeibnizIdeal.mem_comap, ← ih]
        exact hL y
    · rintro ⟨hR', hL'⟩
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · rw [← Nat.cast_add_one n, ih, LeftLeibnizIdeal.mem_comap, (center F L).mkQ.map_lie]
        exact hR' ((center F L).mkQ y)
      · rw [← Nat.cast_add_one n, ih, LeftLeibnizIdeal.mem_comap, (center F L).mkQ.map_lie]
        exact hL' ((center F L).mkQ y)

private noncomputable def quotientUpperCentralSeriesCenterEquiv (n : ℕ) :
    ((L ⧸ center F L) ⧸ upperCentralSeries F (L ⧸ center F L) (n : ℕ)) ≃ₗ[F]
      (L ⧸ upperCentralSeries F L ((n + 1 : ℕ) : Ordinal.{v})) := by
  let Z₁ := center F L
  let J := upperCentralSeries F (L ⧸ Z₁) (n : ℕ)
  let I := upperCentralSeries F L ((n + 1 : ℕ) : Ordinal.{v})
  have hIJ : I = J.comap Z₁.mkQ := upperCentralSeries_nat_succ_eq_comap_center n
  have hZ₁_le : Z₁ ≤ I := fun x hx ↦ by
    rw [hIJ, LeftLeibnizIdeal.mem_comap, (Z₁.mkQ_eq_zero_iff).mpr hx]
    exact zero_mem J
  have hMap : I.map Z₁.mkQ = J := by
    ext q
    obtain ⟨x, rfl⟩ := Z₁.mkQ_surjective q
    rw [LeftLeibnizIdeal.mem_map_of_surjective Z₁.mkQ_surjective]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hq ↦ ⟨x, by rwa [hIJ, LeftLeibnizIdeal.mem_comap], rfl⟩⟩
    rw [hIJ, LeftLeibnizIdeal.mem_comap] at hy
    rwa [hyx] at hy
  exact (Submodule.quotEquivOfEq J.toSubmodule (I.map Z₁.mkQ).toSubmodule
    (congrArg LeftLeibnizIdeal.toSubmodule hMap.symm)).trans
    (LeftLeibnizIdeal.quotientQuotientEquivQuotient hZ₁_le).toLinearEquiv

private lemma lowerCentralSeries_center_quotient_nat (n : ℕ) :
    (lowerCentralSeries F L ((n + 1 : ℕ) : Ordinal.{v})).map
        ((center F L).mkQ : L →ₗ[F] L ⧸ center F L) =
      lowerCentralSeries F (L ⧸ center F L) ((n + 1 : ℕ) : Ordinal.{v}) := by
  let Z₁ := center F L
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, lowerCentralSeries_one, lowerCentralSeries_one,
      Submodule.map_top, LinearMap.range_eq_top.mpr Z₁.mkQ_surjective]
  | succ n ih =>
    have h1 : (1 : Ordinal.{v}) ≤ ((n + 1 : ℕ) : Ordinal.{v}) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [Nat.cast_add_one (n + 1), lowerCentralSeries_add_one h1, lowerCentralSeries_add_one h1,
      ← ih]
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
      intro a _ u hu
      rw [Submodule.mem_comap, LeibnizHom.coe_toLinearMap, Z₁.mkQ.map_lie]
      exact lie_mem_bracketSubmodule Submodule.mem_top ⟨u, hu, rfl⟩
    · rw [bracketSubmodule_le_iff]
      intro q _ u' hu'
      obtain ⟨a, rfl⟩ := Z₁.mkQ_surjective q
      obtain ⟨u, hu, rfl⟩ := hu'
      exact ⟨⁅a, u⁆, lie_mem_bracketSubmodule Submodule.mem_top hu, Z₁.mkQ.map_lie a u⟩

/-- One-step dimension bound for `lowerCentralSeries`: if `L ⧸ upperCentralSeries F L m` (`1 ≤ m`)
and `γ_m(L) ⧸ (γ_m(L) ⊓ center F L)` are finite-dimensional, then `γ_{m + 1}(L)` is
finite-dimensional of dimension at most the product of their dimensions. -/
theorem finiteDimensional_lowerCentralSeries_succ_of_quotient
    (m : ℕ) (hm : 1 ≤ m)
    [FiniteDimensional F (L ⧸ upperCentralSeries F L (m : ℕ))]
    [FiniteDimensional F
      (lowerCentralSeries F L (m : ℕ) ⧸
        (center F L).toSubmodule.comap (lowerCentralSeries F L (m : ℕ)).subtype)] :
    let M := lowerCentralSeries F L (m : ℕ)
    let M₀ := (center F L).toSubmodule.comap M.subtype
    FiniteDimensional F (lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v})) ∧
      Module.finrank F (lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v})) ≤
        Module.finrank F (L ⧸ upperCentralSeries F L (m : ℕ)) *
          Module.finrank F (M ⧸ M₀) := by
  intro M M₀
  let D := adSubalgebra F L
  have hFinOuter : FiniteDimensional F (D ⧸ adIdealOfLe D le_rfl) := inferInstance
  let eUpper : (L ⧸ upperDCentralSeries L D le_rfl (m : ℕ)) ≃ₗ[F]
      (L ⧸ upperCentralSeries F L (m : ℕ)) :=
    Submodule.quotEquivOfEq _ _ (congrArg LeftLeibnizIdeal.toSubmodule
      (congrFun (upperCentralSeries_def F L) (m : ℕ)).symm)
  have hFinUpper : FiniteDimensional F (L ⧸ upperDCentralSeries L D le_rfl (m : ℕ)) :=
    eUpper.symm.finiteDimensional
  have hM_eq : lowerDCentralSeries L D (m : ℕ) = M :=
    (congrFun (lowerCentralSeries_def F L) (m : ℕ)).symm
  have hZ₁_eq : (dCenter L D le_rfl).toSubmodule = (center F L).toSubmodule :=
    congrArg LeftLeibnizIdeal.toSubmodule (dCenter_adSubalgebra_eq_center L)
  let eM : (lowerDCentralSeries L D (m : ℕ) ⧸
      (dCenter L D le_rfl).toSubmodule.comap (lowerDCentralSeries L D (m : ℕ)).subtype) ≃ₗ[F]
      (M ⧸ M₀) := by
    let eSub : lowerDCentralSeries L D (m : ℕ) ≃ₗ[F] M := LinearEquiv.ofEq _ _ hM_eq
    refine Submodule.Quotient.equiv _ _ eSub ?_
    ext u
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (eSub w : L) ∈ (center F L).toSubmodule
      have hw' : (w : L) ∈ (dCenter L D le_rfl).toSubmodule := hw
      rwa [hZ₁_eq] at hw'
    · intro hu
      refine ⟨eSub.symm u, ?_, eSub.apply_symm_apply u⟩
      change (u : L) ∈ (dCenter L D le_rfl).toSubmodule
      rw [hZ₁_eq]
      exact hu
  have hFinM : FiniteDimensional F (lowerDCentralSeries L D (m : ℕ) ⧸
      (dCenter L D le_rfl).toSubmodule.comap (lowerDCentralSeries L D (m : ℕ)).subtype) :=
    eM.symm.finiteDimensional
  obtain ⟨hFinBr, hRankBr⟩ :=
    finiteDimensional_dBracket_lowerDCentralSeries_of_quotient D le_rfl m hm
  have hm_ord : (1 : Ordinal.{v}) ≤ (m : Ordinal.{v}) := by exact_mod_cast hm
  have hSucc : lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) =
      dBracket L D (lowerDCentralSeries L D (m : ℕ)) := by
    rw [lowerCentralSeries_def, Nat.cast_add_one, lowerDCentralSeries_add_one L D hm_ord]
  let eBr : dBracket L D (lowerDCentralSeries L D (m : ℕ)) ≃ₗ[F]
      lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) :=
    LinearEquiv.ofEq _ _ hSucc.symm
  refine ⟨eBr.finiteDimensional, ?_⟩
  rw [← eBr.finrank_eq]
  refine hRankBr.trans ?_
  rw [finrank_adSubalgebra_quot_adIdealOfLe, zero_add, eM.finrank_eq, eUpper.finrank_eq,
    Nat.mul_comm]

/-- Sharpened Baer bound for left Leibniz algebras: for `1 ≤ k`, if
`L ⧸ upperCentralSeries F L k` has finite dimension `t`, then `lowerCentralSeries F L (k + 1)` is
finite-dimensional of dimension at most `t ^ (k + 1)`. -/
theorem finiteDimensional_lowerCentralSeries_le_pow
    (k : ℕ) (hk : 1 ≤ k)
    [FiniteDimensional F (L ⧸ upperCentralSeries F L (k : ℕ))] :
    FiniteDimensional F (lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ∧
      Module.finrank F (lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ≤
        (Module.finrank F (L ⧸ upperCentralSeries F L (k : ℕ))) ^ (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n generalizing L with
  | zero =>
    rw [zero_add]
    let eQuot : (L ⧸ center F L) ≃ₗ[F] (L ⧸ upperCentralSeries F L (1 : ℕ)) :=
      Submodule.quotEquivOfEq _ _
        (congrArg LeftLeibnizIdeal.toSubmodule (by rw [Nat.cast_one, upperCentralSeries_one]))
    have hFinCenter : FiniteDimensional F (L ⧸ center F L) := eQuot.symm.finiteDimensional
    obtain ⟨hFinK, hRankK⟩ := corollary_2_1 (F := F) (L := L)
    have hL2 : lowerCentralSeries F L ((1 + 1 : ℕ) : Ordinal.{v}) =
        (derivedIdeal F L).toSubmodule := by
      rw [show ((1 + 1 : ℕ) : Ordinal.{v}) = 2 by norm_num, lowerCentralSeries_two]
    let eDerived : (derivedIdeal F L).toSubmodule ≃ₗ[F]
        lowerCentralSeries F L ((1 + 1 : ℕ) : Ordinal.{v}) :=
      LinearEquiv.ofEq _ _ hL2.symm
    refine ⟨eDerived.finiteDimensional, ?_⟩
    rw [← eDerived.finrank_eq, ← eQuot.finrank_eq]
    exact hRankK
  | succ m ih =>
    let Z₁ := center F L
    let U := L ⧸ Z₁
    let eQuotU : (U ⧸ upperCentralSeries F U ((m + 1 : ℕ) : ℕ)) ≃ₗ[F]
        (L ⧸ upperCentralSeries F L ((m + 1 + 1 : ℕ) : ℕ)) :=
      quotientUpperCentralSeriesCenterEquiv (m + 1)
    have hFinU : FiniteDimensional F (U ⧸ upperCentralSeries F U ((m + 1 : ℕ) : ℕ)) :=
      eQuotU.symm.finiteDimensional
    obtain ⟨hFinγU, hRankγU⟩ := ih (L := U)
    let M := lowerCentralSeries F L ((m + 2 : ℕ) : Ordinal.{v})
    let M₀ : Submodule F M := Z₁.toSubmodule.comap M.subtype
    let eM : (M ⧸ M₀) ≃ₗ[F] lowerCentralSeries F U ((m + 2 : ℕ) : Ordinal.{v}) :=
      quotComapIdealEquivMap Z₁ M _ (lowerCentralSeries_center_quotient_nat (m + 1))
    have hFinMQuot : FiniteDimensional F (M ⧸ M₀) := eM.symm.finiteDimensional
    obtain ⟨hFinSucc, hRankSucc⟩ :=
      finiteDimensional_lowerCentralSeries_succ_of_quotient (F := F) (L := L) (m + 2) (by omega)
    refine ⟨hFinSucc, ?_⟩
    let t := Module.finrank F (L ⧸ upperCentralSeries F L ((m + 2 : ℕ) : ℕ))
    have htU : Module.finrank F (U ⧸ upperCentralSeries F U ((m + 1 : ℕ) : ℕ)) = t :=
      eQuotU.finrank_eq
    calc
      Module.finrank F (lowerCentralSeries F L ((m + 2 + 1 : ℕ) : Ordinal.{v})) ≤
          t * Module.finrank F (M ⧸ M₀) := hRankSucc
      _ = t * Module.finrank F (lowerCentralSeries F U ((m + 2 : ℕ) : Ordinal.{v})) := by
        rw [eM.finrank_eq]
      _ ≤ t * t ^ (m + 2) := Nat.mul_le_mul_left t (htU ▸ hRankγU)
      _ = t ^ (m + 2 + 1) := by rw [← pow_succ']

/-- Baer's theorem for left Leibniz algebras: for `1 ≤ k`, if `L ⧸ upperCentralSeries F L k` has
finite dimension `t`, then `lowerCentralSeries F L (k + 1)` is finite-dimensional of dimension at
most `2 ^ (k - 1) * t ^ (k + 1)`. -/
theorem corollary_3_1
    (k : ℕ) (hk : 1 ≤ k)
    [FiniteDimensional F (L ⧸ upperCentralSeries F L (k : ℕ))] :
    FiniteDimensional F (lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ∧
      Module.finrank F (lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ≤
        2 ^ (k - 1) *
          (Module.finrank F (L ⧸ upperCentralSeries F L (k : ℕ))) ^ (k + 1) := by
  obtain ⟨hFin, hRank⟩ := finiteDimensional_lowerCentralSeries_le_pow (F := F) (L := L) k hk
  refine ⟨hFin, hRank.trans ?_⟩
  simpa only [one_mul] using
    Nat.mul_le_mul_right ((Module.finrank F (L ⧸ upperCentralSeries F L (k : ℕ))) ^ (k + 1))
      Nat.one_le_two_pow

end OrdinaryBaer

/-! ### Baer corollary for Lie algebras -/

section LieBaer

variable {F : Type u} {L : Type v} [Field F] [LieRing L] [LieAlgebra F L]

/-- Sharpened Baer bound for Lie algebras on `LeftLeibnizAlgebra.upperCentralSeries` and
`LeftLeibnizAlgebra.lowerCentralSeries`: for `1 ≤ k`, if
`L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L k` has finite dimension `t`, then
`LeftLeibnizAlgebra.lowerCentralSeries F L (k + 1)` is finite-dimensional of dimension at most
`t ^ k * (t - 1) / 2`. -/
theorem finiteDimensional_lowerCentralSeries_centralSeries
    (k : ℕ) (hk : 1 ≤ k)
    [FiniteDimensional F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ))] :
    FiniteDimensional F (LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ∧
      Module.finrank F (LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ≤
        (Module.finrank F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ))) ^ k *
          (Module.finrank F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ)) - 1) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n generalizing L with
  | zero =>
    rw [zero_add, pow_one]
    have hCenterEq :
        (LeftLeibnizAlgebra.upperCentralSeries F L (1 : ℕ)).toSubmodule =
          (LieAlgebra.center F L).toSubmodule := by
      rw [Nat.cast_one, LeftLeibnizAlgebra.upperCentralSeries_one,
        LeftLeibnizAlgebra.center_toSubmodule_eq_lieCenter]
    let eQuot :
        (L ⧸ LieAlgebra.center F L) ≃ₗ[F]
          (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (1 : ℕ)) :=
      Submodule.quotEquivOfEq _ _ hCenterEq.symm
    have hFinLieCenter : FiniteDimensional F (L ⧸ LieAlgebra.center F L) :=
      eQuot.symm.finiteDimensional
    obtain ⟨hFinD, hRankD⟩ :=
      LieAlgebra.finiteDimensional_derivedSeries_one_of_finiteDimensional_quotient_center
        (F := F) (L := L)
    have hL2 :
        LeftLeibnizAlgebra.lowerCentralSeries F L ((1 + 1 : ℕ) : Ordinal.{v}) =
          (LieAlgebra.derivedSeries F L 1).toSubmodule := by
      rw [show ((1 + 1 : ℕ) : Ordinal.{v}) = 2 by norm_num,
        LeftLeibnizAlgebra.lowerCentralSeries_two,
        LeftLeibnizAlgebra.derivedIdeal_toSubmodule_eq_derivedSeries_one]
    let eL2 :
        LieAlgebra.derivedSeries F L 1 ≃ₗ[F]
          LeftLeibnizAlgebra.lowerCentralSeries F L ((1 + 1 : ℕ) : Ordinal.{v}) :=
      LinearEquiv.ofEq _ _ hL2.symm
    refine ⟨eL2.finiteDimensional, ?_⟩
    rw [← eL2.finrank_eq, ← eQuot.finrank_eq]
    exact hRankD
  | succ m ih =>
    let Z₁ := LeftLeibnizAlgebra.center F L
    let U := L ⧸ Z₁
    have hKerSub : LeftLeibnizAlgebra.leibnizKernel F L ≤ Z₁.toSubmodule := by
      rw [LeftLeibnizAlgebra.leibnizKernel_eq_bot_of_lieAlgebra]
      exact bot_le
    let instLieRingU : LieRing U := LeftLeibnizIdeal.Quotient.toLieRingOfQuotient hKerSub
    let instLieAlgU : @LieAlgebra F U _ instLieRingU :=
      LeftLeibnizIdeal.Quotient.toLieAlgebraOfQuotient hKerSub
    let eQuotU :
        (U ⧸ LeftLeibnizAlgebra.upperCentralSeries F U ((m + 1 : ℕ) : ℕ)) ≃ₗ[F]
          (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L ((m + 1 + 1 : ℕ) : ℕ)) :=
      quotientUpperCentralSeriesCenterEquiv (m + 1)
    have hFinU : FiniteDimensional F
        (U ⧸ LeftLeibnizAlgebra.upperCentralSeries F U ((m + 1 : ℕ) : ℕ)) :=
      eQuotU.symm.finiteDimensional
    obtain ⟨hFinγU, hRankγU⟩ := @ih U instLieRingU instLieAlgU hFinU
    let M := LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 2 : ℕ) : Ordinal.{v})
    let M₀ : Submodule F M := Z₁.toSubmodule.comap M.subtype
    let eM : (M ⧸ M₀) ≃ₗ[F]
        LeftLeibnizAlgebra.lowerCentralSeries F U ((m + 2 : ℕ) : Ordinal.{v}) :=
      quotComapIdealEquivMap Z₁ M _ (lowerCentralSeries_center_quotient_nat (m + 1))
    have hFinMQuot : FiniteDimensional F (M ⧸ M₀) := eM.symm.finiteDimensional
    obtain ⟨hFinSucc, hRankSucc⟩ :=
      finiteDimensional_lowerCentralSeries_succ_of_quotient (F := F) (L := L) (m + 2) (by omega)
    refine ⟨hFinSucc, ?_⟩
    let t := Module.finrank F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L ((m + 2 : ℕ) : ℕ))
    have htU : Module.finrank F
        (U ⧸ LeftLeibnizAlgebra.upperCentralSeries F U ((m + 1 : ℕ) : ℕ)) = t :=
      eQuotU.finrank_eq
    calc
      Module.finrank F
          (LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 2 + 1 : ℕ) : Ordinal.{v})) ≤
          t * Module.finrank F (M ⧸ M₀) := hRankSucc
      _ = t * Module.finrank F
            (LeftLeibnizAlgebra.lowerCentralSeries F U ((m + 2 : ℕ) : Ordinal.{v})) := by
        rw [eM.finrank_eq]
      _ ≤ t * (t ^ (m + 1) * (t - 1) / 2) := Nat.mul_le_mul_left t (htU ▸ hRankγU)
      _ ≤ t * (t ^ (m + 1) * (t - 1)) / 2 := Nat.mul_div_le_mul_div_assoc t _ 2
      _ = t ^ (m + 1 + 1) * (t - 1) / 2 := by rw [← Nat.mul_assoc, ← pow_succ']

/-- Baer's theorem for Lie algebras in `LeftLeibnizAlgebra.upperCentralSeries` /
`LeftLeibnizAlgebra.lowerCentralSeries` form: for `1 ≤ k`, if
`L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L k` has finite dimension `t`, then
`LeftLeibnizAlgebra.lowerCentralSeries F L (k + 1)` is finite-dimensional of dimension at most
`t ^ k * (t + 1) / 2`. -/
theorem corollary_3_2_centralSeries
    (k : ℕ) (hk : 1 ≤ k)
    [FiniteDimensional F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ))] :
    FiniteDimensional F (LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ∧
      Module.finrank F (LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v})) ≤
        (Module.finrank F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ))) ^ k *
          (Module.finrank F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ)) + 1) / 2 := by
  obtain ⟨hFin, hRank⟩ :=
    finiteDimensional_lowerCentralSeries_centralSeries (F := F) (L := L) k hk
  refine ⟨hFin, hRank.trans ?_⟩
  exact Nat.div_le_div_right
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans (Nat.le_succ _)))

/-- Sharpened Baer bound for Lie algebras directly on Mathlib's `(⊥ : LieIdeal F L).ucs k` and
`LieModule.lowerCentralSeries F L L k`: for `1 ≤ k`, if `L ⧸ (⊥ : LieIdeal F L).ucs k` has finite
dimension `t`, then `LieModule.lowerCentralSeries F L L k` is finite-dimensional of dimension at
most `t ^ k * (t - 1) / 2`. -/
theorem finiteDimensional_lowerCentralSeries_of_quotient_ucs
    (k : ℕ) (hk : 1 ≤ k)
    [FiniteDimensional F (L ⧸ (⊥ : LieIdeal F L).ucs k)] :
    FiniteDimensional F (LieModule.lowerCentralSeries F L L k) ∧
      Module.finrank F (LieModule.lowerCentralSeries F L L k) ≤
        (Module.finrank F (L ⧸ (⊥ : LieIdeal F L).ucs k)) ^ k *
          (Module.finrank F (L ⧸ (⊥ : LieIdeal F L).ucs k) - 1) / 2 := by
  let eUpper :
      (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ)) ≃ₗ[F]
        (L ⧸ (⊥ : LieIdeal F L).ucs k) :=
    Submodule.quotEquivOfEq _ _ (LeftLeibnizAlgebra.upperCentralSeries_nat_eq_ucs F L k)
  have hFinUpper : FiniteDimensional F (L ⧸ LeftLeibnizAlgebra.upperCentralSeries F L (k : ℕ)) :=
    eUpper.symm.finiteDimensional
  obtain ⟨hFinLower, hRankLower⟩ :=
    finiteDimensional_lowerCentralSeries_centralSeries (F := F) (L := L) k hk
  let eLower :
      LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v}) ≃ₗ[F]
        LieModule.lowerCentralSeries F L L k :=
    LinearEquiv.ofEq _ _
      (LeftLeibnizAlgebra.lowerCentralSeries_nat_succ_eq_lieLowerCentralSeries F L k)
  refine ⟨eLower.finiteDimensional, ?_⟩
  rw [← eLower.finrank_eq, ← eUpper.finrank_eq]
  exact hRankLower

/-- Baer's theorem for Lie algebras directly on Mathlib's `(⊥ : LieIdeal F L).ucs k` and
`LieModule.lowerCentralSeries F L L k`: for `1 ≤ k`, if `L ⧸ (⊥ : LieIdeal F L).ucs k` has finite
dimension `t`, then `LieModule.lowerCentralSeries F L L k` is finite-dimensional of dimension at
most `t ^ k * (t + 1) / 2`. -/
theorem corollary_3_2
    (k : ℕ) (hk : 1 ≤ k)
    [FiniteDimensional F (L ⧸ (⊥ : LieIdeal F L).ucs k)] :
    FiniteDimensional F (LieModule.lowerCentralSeries F L L k) ∧
      Module.finrank F (LieModule.lowerCentralSeries F L L k) ≤
        (Module.finrank F (L ⧸ (⊥ : LieIdeal F L).ucs k)) ^ k *
          (Module.finrank F (L ⧸ (⊥ : LieIdeal F L).ucs k) + 1) / 2 := by
  obtain ⟨hFin, hRank⟩ :=
    finiteDimensional_lowerCentralSeries_of_quotient_ucs (F := F) (L := L) k hk
  refine ⟨hFin, hRank.trans ?_⟩
  exact Nat.div_le_div_right
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans (Nat.le_succ _)))

end LieBaer

end Papers.arxiv_2105_02610
