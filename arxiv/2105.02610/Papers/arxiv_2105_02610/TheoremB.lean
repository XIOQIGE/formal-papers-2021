module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.Leibniz.CentralSeries
public import Papers.arxiv_2105_02610.TheoremA

/-!
# Proof of Theorem B

Section 3 of Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
algebras* (`main.tex`, lines 85 and 180–208;
`arXiv:2105.02610` dated `2021-05-06`).
This module defines the recursive dimension bound `Papers.arxiv_2105_02610.baerBound`, proves the
explicit and existentially quantified `D`-Baer theorems
(`Papers.arxiv_2105_02610.theoremB_explicit` and `Papers.arxiv_2105_02610.theoremB`) without
assuming global finite-dimensionality of `L` or `D`, and provides shared quotient and
upper-central-length helpers used by downstream corollary and example modules.

## Main declarations

- `Papers.arxiv_2105_02610.baerBound`, `Papers.arxiv_2105_02610.baerBound_zero`,
  `Papers.arxiv_2105_02610.baerBound_one`, `Papers.arxiv_2105_02610.baerBound_two`,
  `Papers.arxiv_2105_02610.baerBound_succ`, `Papers.arxiv_2105_02610.baerBound_zero_right`,
  `Papers.arxiv_2105_02610.le_baerBound`, `Papers.arxiv_2105_02610.self_le_baerBound`,
  `Papers.arxiv_2105_02610.baerBound_mono`: recursive dimension bound `baerBound k 0 t = t`,
  `baerBound k (m + 1) t = baerBound k m t * (k + baerBound k m t)` and its monotonicity properties.
- `Papers.arxiv_2105_02610.theoremB_explicit`, `Papers.arxiv_2105_02610.theoremB`: if
  `D ⧸ adIdealOfLe D hAd` has finite dimension `k`, `upperDCentralLength L D hAd = m` is finite,
  and `L ⧸ upperDHypercenter L D hAd` has finite dimension `t`, then
  `lowerDCentralSeries L D (m + 1)` is finite-dimensional of dimension at most `baerBound k m t`.
- `Papers.arxiv_2105_02610.finiteDimensional_dBracket_lowerDCentralSeries_of_quotient`,
  `Papers.arxiv_2105_02610.quotComapIdealEquivMap`,
  `Papers.arxiv_2105_02610.quotEquivOfRetract`,
  `Papers.arxiv_2105_02610.upperDCentralLength_eq_two_of_stabilize`: shared quotient
  isomorphisms, one-step `dBracket` dimension bound, and stabilization length lemma.

## Source correspondence

- `main.tex`, Section 3 (lines 207–208):
  `Papers.arxiv_2105_02610.baerBound`, `Papers.arxiv_2105_02610.baerBound_zero`,
  `Papers.arxiv_2105_02610.baerBound_one`, `Papers.arxiv_2105_02610.baerBound_two`,
  `Papers.arxiv_2105_02610.baerBound_succ`, `Papers.arxiv_2105_02610.baerBound_zero_right`,
  `Papers.arxiv_2105_02610.le_baerBound`, `Papers.arxiv_2105_02610.self_le_baerBound`,
  `Papers.arxiv_2105_02610.baerBound_mono`.
- `main.tex`, Section 1 (line 85) and Section 3 (lines 180–206):
  `Papers.arxiv_2105_02610.theoremB_explicit`, `Papers.arxiv_2105_02610.theoremB`.

## Formalization notes

- **Section 3, line 203 intermediate proof step (statement of Theorem B unaffected)**: In the
  inductive step of Theorem B (`main.tex`, lines 201–205; `arXiv:2105.02610v1`), the preprint sets
  `K / Z_1 = γ_m(L / Z_1, η(D))` (`r = dim_F(K / Z_1) ≤ β(k, m - 1, t)`) and applies Theorem A to
  `K` to assert `dim_F([K, D]) ≤ r(k + r)`. Applying Theorem A to `(K, D|_K)` would require
  `dim_F(D|_K / Ad^l(K)) ≤ k`, whereas inner derivations `l_a` with `a ∈ L \ K` can restrict to
  outer derivations of `K`; both `dim_F(D|_K / Ad^l(K)) ≤ k` and `dim_F([K, D]) ≤ r(k + r)` fail on
  the 4-dimensional counterexample `Papers.arxiv_2105_02610.Section3Line203Counterexample` in
  `Papers/arxiv_2105_02610/RestrictionCounterexample.lean` (`k = 0`, `m = 2`, `t = 2`, `r = 1`,
  `dim_F([K, D]) = 2`). Theorem B itself and the recursive bound `β(k, m, t)` hold unchanged:
  `Papers.arxiv_2105_02610.theoremB_explicit` bounds `γ_{m+1}(L, D) = [γ_m(L, D), D]` directly by
  `r(k + t) ≤ β(k, m - 1, t)(k + β(k, m - 1, t))` using the mutual annihilation
  `[ζ_m(L, D), γ_m(L, D)] = 0` together with `D(Z_1) = 0`. In addition, extending
  `Papers.arxiv_2105_02610.baerBound k 0 t = t` covers the `m = 0` case
  (`Z = 0`, `γ_1(L, D) = L`).
-/

public section

universe u v

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

/-! ### Recursive Baer bound -/

section BaerBound

/-- Recursive dimension bound `β(k, m, t)` for the `D`-Baer theorem, with base value
`baerBound k 0 t = t` and step `baerBound k (m + 1) t = baerBound k m t * (k + baerBound k m t)`. -/
@[expose] def baerBound (k : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | m + 1, t => baerBound k m t * (k + baerBound k m t)

@[simp, grind =] theorem baerBound_zero (k t : ℕ) : baerBound k 0 t = t := rfl

@[simp, grind =] theorem baerBound_succ (k m t : ℕ) :
    baerBound k (m + 1) t = baerBound k m t * (k + baerBound k m t) := rfl

@[simp, grind =] theorem baerBound_one (k t : ℕ) : baerBound k 1 t = t * (k + t) := rfl

@[simp, grind =] theorem baerBound_two (k t : ℕ) :
    baerBound k 2 t = t * (k + t) * (k + t * (k + t)) := rfl

@[simp, grind =] theorem baerBound_zero_right (k m : ℕ) : baerBound k m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [baerBound_succ, ih, zero_mul]

/-- Whenever `1 ≤ t`, `t` is bounded above by `baerBound k m t` for every `k` and `m`. -/
theorem le_baerBound {k m t : ℕ} (ht : 1 ≤ t) : t ≤ baerBound k m t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [baerBound_succ]
    have hpos : 1 ≤ k + baerBound k m t := le_trans ht (le_trans ih (Nat.le_add_left _ k))
    calc
      t ≤ baerBound k m t := ih
      _ = baerBound k m t * 1 := (Nat.mul_one _).symm
      _ ≤ baerBound k m t * (k + baerBound k m t) := Nat.mul_le_mul_left _ hpos

/-- Every natural number `t` is bounded above by `baerBound k m t`. -/
theorem self_le_baerBound (k m t : ℕ) : t ≤ baerBound k m t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  · exact le_baerBound ht

/-- `baerBound k m t` is monotone in both `k` and `t`. -/
theorem baerBound_mono {k₁ k₂ m t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    baerBound k₁ m t₁ ≤ baerBound k₂ m t₂ := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    rw [baerBound_succ, baerBound_succ]
    exact Nat.mul_le_mul ih (Nat.add_le_add hk ih)

end BaerBound

/-! ### Proof of Theorem B -/

section TheoremB

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Helper bounding the dimension of `dBracket L D M` when `M = lowerDCentralSeries L D m` (`1 ≤ m`)
has finite-dimensional quotient modulo `dCenter L D hAd` and `upperDCentralSeries L D hAd m` has
finite codimension in `L`. -/
theorem finiteDimensional_dBracket_lowerDCentralSeries_of_quotient
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    [FiniteDimensional F (D ⧸ adIdealOfLe D hAd)]
    (m : ℕ) (hm : 1 ≤ m)
    [FiniteDimensional F (L ⧸ upperDCentralSeries L D hAd (m : ℕ))]
    [FiniteDimensional F
      (lowerDCentralSeries L D (m : ℕ) ⧸
        (dCenter L D hAd).toSubmodule.comap (lowerDCentralSeries L D (m : ℕ)).subtype)] :
    let M := lowerDCentralSeries L D (m : ℕ)
    let M₀ := (dCenter L D hAd).toSubmodule.comap M.subtype
    FiniteDimensional F (dBracket L D M) ∧
      Module.finrank F (dBracket L D M) ≤
        Module.finrank F (M ⧸ M₀) *
          (Module.finrank F (D ⧸ adIdealOfLe D hAd) +
            Module.finrank F (L ⧸ upperDCentralSeries L D hAd (m : ℕ))) := by
  classical
  intro M M₀
  let J := adIdealOfLe D hAd
  let Zₘ := upperDCentralSeries L D hAd (m : ℕ)
  let Z₁ := dCenter L D hAd
  let k := Module.finrank F (D ⧸ J)
  let t := Module.finrank F (L ⧸ Zₘ)
  let r := Module.finrank F (M ⧸ M₀)
  let bD := Module.finBasis F (D ⧸ J)
  let α : Fin k → D := fun j ↦ (Submodule.Quotient.mk_surjective J.toSubmodule (bD j)).choose
  have hα_mk : ∀ j : Fin k, (Submodule.Quotient.mk (α j) : D ⧸ J) = bD j := fun j ↦
    (Submodule.Quotient.mk_surjective J.toSubmodule (bD j)).choose_spec
  let bZ := Module.finBasis F (L ⧸ Zₘ)
  let x : Fin t → L := fun i ↦ (Submodule.Quotient.mk_surjective Zₘ.toSubmodule (bZ i)).choose
  have hx_mk : ∀ i : Fin t, (Submodule.Quotient.mk (x i) : L ⧸ Zₘ) = bZ i := fun i ↦
    (Submodule.Quotient.mk_surjective Zₘ.toSubmodule (bZ i)).choose_spec
  let bM := Module.finBasis F (M ⧸ M₀)
  let y : Fin r → M := fun s ↦ (Submodule.Quotient.mk_surjective M₀ (bM s)).choose
  have hy_mk : ∀ s : Fin r, (Submodule.Quotient.mk (y s) : M ⧸ M₀) = bM s := fun s ↦
    (Submodule.Quotient.mk_surjective M₀ (bM s)).choose_spec
  let g : (Fin k ⊕ Fin t) × Fin r → L := fun p ↦
    match p.1 with
    | Sum.inl j => (α j).1 (y p.2).1
    | Sum.inr i => ⁅x i, (y p.2).1⁆
  let S : Submodule F L := Submodule.span F (Set.range g)
  have hle : dBracket L D M ≤ S := by
    rw [dBracket_le_iff]
    intro β hβ u hu
    let u' : M := ⟨u, hu⟩
    let qM : M ⧸ M₀ := Submodule.Quotient.mk u'
    let v : M := ∑ s : Fin r, bM.repr qM s • y s
    have hqM_eq : M₀.mkQ v = qM := by
      change M₀.mkQ (∑ s : Fin r, bM.repr qM s • y s) = qM
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hy_mk]
      exact bM.sum_repr qM
    have huv_M₀ : u' - v ∈ M₀ := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      exact sub_eq_zero.mpr hqM_eq.symm
    have huv_Z₁ : u - (v : L) ∈ Z₁ := huv_M₀
    have hβ_sub : β (u - (v : L)) = 0 := ((mem_dCenter_iff L D hAd).mp huv_Z₁).2 β hβ
    have hβ_eq : β u = ∑ s : Fin r, bM.repr qM s • β (y s).1 := by
      have h1 : β u = β (v : L) := sub_eq_zero.mp (by rwa [← map_sub])
      have hv_coe : (v : L) = ∑ s : Fin r, bM.repr qM s • (y s).1 :=
        map_sum M.subtype (fun s ↦ bM.repr qM s • y s) Finset.univ
      rw [h1, hv_coe, map_sum]
      simp only [map_smul]
    rw [hβ_eq]
    refine Submodule.sum_mem S fun s _ ↦ Submodule.smul_mem S (bM.repr qM s) ?_
    let qD : D ⧸ J := Submodule.Quotient.mk ⟨β, hβ⟩
    let γ : D := ∑ j : Fin k, bD.repr qD j • α j
    have hqD_eq : J.toSubmodule.mkQ γ = qD := by
      change J.toSubmodule.mkQ (∑ j : Fin k, bD.repr qD j • α j) = qD
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hα_mk]
      exact bD.sum_repr qD
    have hDiffJ : (⟨β, hβ⟩ : D) - γ ∈ J := by
      rw [← LieSubmodule.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero,
        ← Submodule.mkQ_apply, map_sub]
      exact sub_eq_zero.mpr hqD_eq.symm
    obtain ⟨a, ha⟩ := (mem_adIdeal_iff F L).mp ((mem_adIdealOfLe_iff hAd).mp hDiffJ)
    have ha' : leftMulDeriv F L a = β - γ.1 := ha
    have hβ_decomp : β = γ.1 + leftMulDeriv F L a := by
      rw [ha', add_sub_cancel]
    have hγ_apply : γ.1 (y s).1 = ∑ j : Fin k, bD.repr qD j • (α j).1 (y s).1 := by
      have hγ_val : γ.1 = ∑ j : Fin k, bD.repr qD j • (α j).1 :=
        map_sum D.toSubmodule.subtype (fun j ↦ bD.repr qD j • α j) Finset.univ
      let evMap : LeftLeibnizDerivation F L →ₗ[F] L :=
        { toFun := fun d ↦ d (y s).1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [hγ_val]
      exact map_sum evMap (fun j ↦ bD.repr qD j • (α j).1) Finset.univ
    have hγ_mem : γ.1 (y s).1 ∈ S := by
      rw [hγ_apply]
      refine Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S (bD.repr qD j) ?_
      exact Submodule.subset_span ⟨(Sum.inl j, s), rfl⟩
    let qZ : L ⧸ Zₘ := Submodule.Quotient.mk a
    let w : L := ∑ i : Fin t, bZ.repr qZ i • x i
    have hqZ_eq : Zₘ.toSubmodule.mkQ w = qZ := by
      change Zₘ.toSubmodule.mkQ (∑ i : Fin t, bZ.repr qZ i • x i) = qZ
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hx_mk]
      exact bZ.sum_repr qZ
    have haw_Zₘ : a - w ∈ Zₘ := by
      rw [← LeftLeibnizIdeal.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero,
        ← Submodule.mkQ_apply, map_sub]
      exact sub_eq_zero.mpr hqZ_eq.symm
    have haw_lie : ⁅a - w, (y s).1⁆ = 0 :=
      lie_eq_zero_of_mem_upperDCentralSeries_of_mem_lowerDCentralSeries L hAd hm haw_Zₘ (y s).2
    have ha_lie : ⁅a, (y s).1⁆ = ∑ i : Fin t, bZ.repr qZ i • ⁅x i, (y s).1⁆ := by
      have h1 : ⁅a, (y s).1⁆ = ⁅w, (y s).1⁆ :=
        sub_eq_zero.mp (by rwa [← LeftLeibnizRing.sub_lie])
      rw [h1]
      exact (map_sum ((bracketBil F L).flip (y s).1)
          (fun i ↦ bZ.repr qZ i • x i) Finset.univ).trans
        (Finset.sum_congr rfl fun i _ ↦ LeftLeibnizAlgebra.smul_lie (bZ.repr qZ i) (x i) (y s).1)
    have ha_mem : ⁅a, (y s).1⁆ ∈ S := by
      rw [ha_lie]
      refine Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S (bZ.repr qZ i) ?_
      exact Submodule.subset_span ⟨(Sum.inr i, s), rfl⟩
    rw [hβ_decomp, LeftLeibnizDerivation.add_apply, leftMulDeriv_apply]
    exact Submodule.add_mem S hγ_mem ha_mem
  have hFinS : FiniteDimensional F S := Module.Finite.span_of_finite F (Set.finite_range g)
  have hFinBr : FiniteDimensional F (dBracket L D M) := Submodule.finiteDimensional_of_le hle
  refine ⟨hFinBr, ?_⟩
  calc
    Module.finrank F (dBracket L D M) ≤ Module.finrank F S := Submodule.finrank_mono hle
    _ ≤ Fintype.card ((Fin k ⊕ Fin t) × Fin r) := finrank_range_le_card g
    _ = r * (k + t) := by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact Nat.mul_comm (k + t) r

/-- Canonical linear equivalence `(M ⧸ (M ⊓ I)) ≃ₗ[F] T` when `M.map I.mkQ = T`. -/
noncomputable def quotComapIdealEquivMap
    (I : LeftLeibnizIdeal F L) (M : Submodule F L) (T : Submodule F (L ⧸ I))
    (hMap : M.map (I.mkQ : L →ₗ[F] L ⧸ I) = T) :
    (M ⧸ I.toSubmodule.comap M.subtype) ≃ₗ[F] T := by
  let M₀ : Submodule F M := I.toSubmodule.comap M.subtype
  let π : M →ₗ[F] (L ⧸ I) := (I.mkQ : L →ₗ[F] L ⧸ I).comp M.subtype
  have hKer : LinearMap.ker π = M₀ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      LeibnizHom.coe_toLinearMap, I.mkQ_eq_zero_iff]
    rfl
  have hRange : LinearMap.range π = T := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hMap]
  exact ((Submodule.quotEquivOfEq M₀ (LinearMap.ker π) hKer.symm).trans
    π.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hRange)

/-- Explicit quantitative `D`-Baer theorem for left Leibniz algebras: if
`D ≤ LeftLeibnizDerivation F L` contains `adSubalgebra F L`, `D ⧸ adIdealOfLe D hAd` has finite
dimension `k`, `upperDCentralLength L D hAd = m` is finite, and `L ⧸ upperDHypercenter L D hAd` has
finite dimension `t`, then `lowerDCentralSeries L D (m + 1)` is finite-dimensional of dimension at
most `baerBound k m t`. -/
theorem theoremB_explicit
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    [FiniteDimensional F (D ⧸ adIdealOfLe D hAd)]
    (m : ℕ)
    (hLen : upperDCentralLength L D hAd = (m : Ordinal.{v}))
    [FiniteDimensional F (L ⧸ upperDHypercenter L D hAd)] :
    FiniteDimensional F (lowerDCentralSeries L D ((m + 1 : ℕ) : Ordinal.{v})) ∧
      Module.finrank F (lowerDCentralSeries L D ((m + 1 : ℕ) : Ordinal.{v})) ≤
        baerBound (Module.finrank F (D ⧸ adIdealOfLe D hAd)) m
          (Module.finrank F (L ⧸ upperDHypercenter L D hAd)) := by
  induction m generalizing L with
  | zero =>
    have hZ : upperDHypercenter L D hAd = ⊥ := by
      rw [upperDHypercenter_def, hLen, Nat.cast_zero, upperDCentralSeries_zero]
    have hL : lowerDCentralSeries L D ((0 + 1 : ℕ) : Ordinal.{v}) = ⊤ := by
      rw [zero_add, Nat.cast_one, lowerDCentralSeries_one]
    let eQuot : (L ⧸ upperDHypercenter L D hAd) ≃ₗ[F] (L ⧸ (⊥ : Submodule F L)) :=
      Submodule.quotEquivOfEq _ _ (by rw [hZ, LeftLeibnizIdeal.bot_toSubmodule])
    let eL : (L ⧸ upperDHypercenter L D hAd) ≃ₗ[F]
        lowerDCentralSeries L D ((0 + 1 : ℕ) : Ordinal.{v}) :=
      (eQuot.trans (Submodule.quotEquivOfEqBot ⊥ rfl)).trans
        ((LinearEquiv.ofTop ⊤ rfl).symm.trans (LinearEquiv.ofEq _ _ hL.symm))
    refine ⟨eL.finiteDimensional, ?_⟩
    rw [baerBound_zero, eL.symm.finrank_eq]
  | succ m ih =>
    cases m with
    | zero =>
      have hZ : upperDHypercenter L D hAd = dCenter L D hAd := by
        rw [upperDHypercenter_def, hLen, zero_add, Nat.cast_one, upperDCentralSeries_one]
      have hL : lowerDCentralSeries L D ((0 + 1 + 1 : ℕ) : Ordinal.{v}) = dDerived L D := by
        rw [show ((0 + 1 + 1 : ℕ) : Ordinal.{v}) = 2 by norm_num, lowerDCentralSeries_two]
      let eQuot : (L ⧸ dCenter L D hAd) ≃ₗ[F] (L ⧸ upperDHypercenter L D hAd) :=
        Submodule.quotEquivOfEq _ _ (congrArg LeftLeibnizIdeal.toSubmodule hZ.symm)
      have hFinZ₁ : FiniteDimensional F (L ⧸ dCenter L D hAd) := eQuot.symm.finiteDimensional
      obtain ⟨hFinD, hRankD⟩ := theoremA D hAd
      let eL : dDerived L D ≃ₗ[F] lowerDCentralSeries L D ((0 + 1 + 1 : ℕ) : Ordinal.{v}) :=
        LinearEquiv.ofEq _ _ hL.symm
      refine ⟨eL.finiteDimensional, ?_⟩
      rw [zero_add, baerBound_one, ← eL.finrank_eq, ← eQuot.finrank_eq]
      exact hRankD
    | succ n =>
      let Z₁ := dCenter L D hAd
      have hZ₁ : LeftLeibnizDerivation.IsDInvariant Z₁.toSubmodule D :=
        LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd
      let U := L ⧸ Z₁
      let D₁ := Z₁.quotientDerivSubalgebra D hZ₁
      have hAd₁ : adSubalgebra F U ≤ D₁ := Z₁.adSubalgebra_le_quotientDerivSubalgebra D hZ₁ hAd
      obtain ⟨hFinOuter₁, hRankOuter₁⟩ :=
        Z₁.finiteDimensional_quotientDerivSubalgebra_quot_adIdeal D hZ₁ hAd
      have hLen₁ : upperDCentralLength U D₁ hAd₁ = ((n + 1 : ℕ) : Ordinal.{v}) :=
        upperDCentralLength_quotient_of_eq_succ L D hAd (n + 1) hLen
      have hHyperU : upperDHypercenter U D₁ hAd₁ =
          upperDCentralSeries U D₁ hAd₁ ((n + 1 : ℕ) : Ordinal.{v}) := by
        rw [upperDHypercenter_def, hLen₁]
      have hHyperL : upperDHypercenter L D hAd =
          upperDCentralSeries L D hAd ((n + 2 : ℕ) : Ordinal.{v}) := by
        rw [upperDHypercenter_def, hLen]
      let eHyperU : (U ⧸ upperDHypercenter U D₁ hAd₁) ≃ₗ[F]
          (U ⧸ upperDCentralSeries U D₁ hAd₁ ((n + 1 : ℕ) : Ordinal.{v})) :=
        Submodule.quotEquivOfEq _ _ (congrArg LeftLeibnizIdeal.toSubmodule hHyperU)
      let eHyperL : (L ⧸ upperDCentralSeries L D hAd ((n + 2 : ℕ) : Ordinal.{v})) ≃ₗ[F]
          (L ⧸ upperDHypercenter L D hAd) :=
        Submodule.quotEquivOfEq _ _ (congrArg LeftLeibnizIdeal.toSubmodule hHyperL.symm)
      let eHyper : (U ⧸ upperDHypercenter U D₁ hAd₁) ≃ₗ[F] (L ⧸ upperDHypercenter L D hAd) :=
        (eHyperU.trans (quotientUpperDCentralSeriesEquiv L D hAd (n + 1)).toLinearEquiv).trans
          eHyperL
      have hFinHyperU : FiniteDimensional F (U ⧸ upperDHypercenter U D₁ hAd₁) :=
        eHyper.symm.finiteDimensional
      obtain ⟨hFinγU, hRankγU⟩ := ih D₁ hAd₁ hLen₁
      let M := lowerDCentralSeries L D ((n + 2 : ℕ) : Ordinal.{v})
      let M₀ : Submodule F M := Z₁.toSubmodule.comap M.subtype
      let eM : (M ⧸ M₀) ≃ₗ[F] lowerDCentralSeries U D₁ ((n + 2 : ℕ) : Ordinal.{v}) :=
        quotComapIdealEquivMap Z₁ M _ (lowerDCentralSeries_quotient_nat L D Z₁ hZ₁ (n + 1))
      have hFinMQuot : FiniteDimensional F (M ⧸ M₀) := eM.symm.finiteDimensional
      have hFinZₘ : FiniteDimensional F (L ⧸ upperDCentralSeries L D hAd ((n + 2 : ℕ) : ℕ)) :=
        eHyperL.symm.finiteDimensional
      obtain ⟨hFinBr, hRankBr⟩ :=
        finiteDimensional_dBracket_lowerDCentralSeries_of_quotient D hAd (n + 2) (by omega)
      have hEqSucc : lowerDCentralSeries L D ((n + 2 + 1 : ℕ) : Ordinal.{v}) = dBracket L D M :=
        lowerDCentralSeries_nat_succ_succ L D (n + 1)
      let eBr : dBracket L D M ≃ₗ[F] lowerDCentralSeries L D ((n + 2 + 1 : ℕ) : Ordinal.{v}) :=
        LinearEquiv.ofEq _ _ hEqSucc.symm
      refine ⟨eBr.finiteDimensional, ?_⟩
      let k := Module.finrank F (D ⧸ adIdealOfLe D hAd)
      let t := Module.finrank F (L ⧸ upperDHypercenter L D hAd)
      have hr : Module.finrank F (M ⧸ M₀) ≤ baerBound k (n + 1) t := by
        rw [eM.finrank_eq]
        exact hRankγU.trans (baerBound_mono hRankOuter₁ eHyper.finrank_eq.le)
      have ht_eq : Module.finrank F (L ⧸ upperDCentralSeries L D hAd ((n + 2 : ℕ) : ℕ)) = t :=
        eHyperL.finrank_eq
      have ht_le : t ≤ baerBound k (n + 1) t := self_le_baerBound k (n + 1) t
      rw [← eBr.finrank_eq, baerBound_succ]
      calc
        Module.finrank F (dBracket L D M) ≤
            Module.finrank F (M ⧸ M₀) *
              (k + Module.finrank F (L ⧸ upperDCentralSeries L D hAd ((n + 2 : ℕ) : ℕ))) := hRankBr
        _ = Module.finrank F (M ⧸ M₀) * (k + t) := by rw [ht_eq]
        _ ≤ baerBound k (n + 1) t * (k + baerBound k (n + 1) t) :=
          Nat.mul_le_mul hr (Nat.add_le_add_left ht_le k)

end TheoremB

/-- Existentially quantified `D`-Baer theorem for left Leibniz algebras, with universal bound
function `f : ℕ → ℕ → ℕ → ℕ` independent of the field `F`, algebra `L`, and derivation subalgebra
`D`. -/
theorem theoremB :
    ∃ f : ℕ → ℕ → ℕ → ℕ,
      ∀ {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
        (D : LieSubalgebra F (LeftLeibnizDerivation F L))
        (hAd : adSubalgebra F L ≤ D)
        [FiniteDimensional F (D ⧸ adIdealOfLe D hAd)]
        (m : ℕ)
        (_ : upperDCentralLength L D hAd = (m : Ordinal.{v}))
        [FiniteDimensional F (L ⧸ upperDHypercenter L D hAd)],
        FiniteDimensional F (lowerDCentralSeries L D ((m + 1 : ℕ) : Ordinal.{v})) ∧
          Module.finrank F (lowerDCentralSeries L D ((m + 1 : ℕ) : Ordinal.{v})) ≤
            f (Module.finrank F (D ⧸ adIdealOfLe D hAd)) m
              (Module.finrank F (L ⧸ upperDHypercenter L D hAd)) := by
  refine ⟨baerBound, ?_⟩
  intro F L _ _ _ D hAd _ m hLen _
  exact theoremB_explicit D hAd m hLen

/-! ### Shared quotient and length helpers -/

/-- Linear equivalence `(M ⧸ S) ≃ₗ[R] Q` induced by a linear retraction `(proj, sect)` with kernel
`S`. -/
def quotEquivOfRetract {R M Q : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (S : Submodule R M) (proj : M →ₗ[R] Q) (sect : Q →ₗ[R] M)
    (hker : ∀ x ∈ S, proj x = 0) (hleft : ∀ q, proj (sect q) = q)
    (hright : ∀ x, sect (proj x) - x ∈ S) : (M ⧸ S) ≃ₗ[R] Q :=
  LinearEquiv.ofLinearMap (S.liftQ proj hker) (S.mkQ.comp sect)
    (LinearMap.ext hleft)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      (Submodule.Quotient.eq S).mpr (hright x))

/-- If `upperDCentralSeries L D hAd` stabilizes at step `2` and differs at steps `0`, `1`, and `2`,
then `upperDCentralLength L D hAd = 2`. -/
theorem upperDCentralLength_eq_two_of_stabilize {R : Type*} {L : Type*} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D)
    (h23 : upperDCentralSeries L D hAd 2 = upperDCentralSeries L D hAd (2 + 1))
    (h10 : dCenter L D hAd ≠ ⊥)
    (h21 : upperDCentralSeries L D hAd 2 ≠ dCenter L D hAd) :
    upperDCentralLength L D hAd = 2 := by
  have hle : upperDCentralLength L D hAd ≤ 2 := csInf_le (OrderBot.bddBelow _) h23
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have hlt' : upperDCentralLength L D hAd < ((2 : ℕ) : Ordinal) := by simpa using hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hlt'.trans (Ordinal.natCast_lt_omega0 2))
  have hk2 : k < 2 := by rw [hk] at hlt'; exact_mod_cast hlt'
  have hfix : upperDCentralSeries L D hAd (k : Ordinal) =
      upperDCentralSeries L D hAd ((k : Ordinal) + 1) := by
    rw [← hk]
    exact (upperDCentralSeries_upperDCentralLength_add_one L D hAd).symm
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [Nat.cast_zero, zero_add, upperDCentralSeries_zero, upperDCentralSeries_one] at hfix
    exact h10 hfix.symm
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [Nat.cast_one, (one_add_one_eq_two : (1 : Ordinal) + 1 = 2),
      upperDCentralSeries_one] at hfix
    exact h21 hfix.symm

end Papers.arxiv_2105_02610
