module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, Francisco J.
   Carmona Fuertes, "On the concept of non-ultrametric non-Archimedean analysis",
   arXiv:2108.12400 (v1), https://arxiv.org/abs/2108.12400. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2108_12400.Defs

/-!
# Characterization of Isometries of Finite-Dimensional `ℓ^1` Spaces over Ultrametric Fields

This module formalizes Section 2 (*The main result*) of Javier Cabello Sánchez and Francisco J.
Carmona Fuertes, *On the concept of non-ultrametric non-Archimedean analysis*
(`arXiv:2108.12400v1`), under standard Lean axioms.

Over an ultrametric normed field `K`, metric betweenness `‖x - y‖_1 = ‖x - z‖_1 + ‖y - z‖_1` in
`(K^n, ‖·‖_1)` forces `z_i ∈ {x_i, y_i}` at every coordinate `i`. In particular, the metric
interval `{z ∈ K^n : ‖x‖_1 = ‖x - z‖_1 + ‖z‖_1}` between `0` and `x` has finite cardinality
`2^k`, where `k` is the number of nonzero coordinates of `x`. Consequently, every centred bijective
isometry `ϕ` of `(K^n, ‖·‖_1)` preserves coordinate support sizes, permutes the standard coordinate
axes via a unique permutation `σ ∈ S_n`, and acts coordinatewise as
`ϕ(a_1, …, a_n) = (τ_1(a_{σ(1)}), …, τ_n(a_{σ(n)}))` for unique centred one-dimensional bijective
isometries `τ_1, …, τ_n : K ≃ᵢ K`. Translating by `ϕ(0)` yields the analogous monomial description
for all (not necessarily centred) bijective isometries of `(K^2, ‖·‖_1)` and `(K^n, ‖·‖_1)`.

## Main declarations

* `Papers.arxiv_2108_12400.norm_add_eq_add_norm_iff`,
  `Papers.arxiv_2108_12400.norm_sub_eq_add_norm_iff`,
  `Papers.arxiv_2108_12400.norm_sub_eq_norm_sub_add_norm_sub_iff`: scalar ultrametric equality
  characterizations `‖u ± v‖ = ‖u‖ + ‖v‖ ↔ u = 0 ∨ v = 0` and
  `‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔ z = x ∨ z = y`.
* `Papers.arxiv_2108_12400.planeL1_norm_sub_eq_add_iff_coord_eq`,
  `Papers.arxiv_2108_12400.planeL1_norm_sub_eq_add_iff_of_ne`,
  `Papers.arxiv_2108_12400.planeL1_norm_sub_eq_add_iff_of_nodup`: planar `ℓ^1` metric betweenness
  characterizations on `WithLp 1 (K × K)`.
* `Papers.arxiv_2108_12400.planeL1CoordSwap`,
  `Papers.arxiv_2108_12400.planeL1DirectIsometry`,
  `Papers.arxiv_2108_12400.planeL1SwapIsometry`,
  `Papers.arxiv_2108_12400.planeL1_isometryEquiv_eq_direct_or_swap`,
  `Papers.arxiv_2108_12400.planeL1_bijective_isometry_iff`: planar `ℓ^1` direct and coordinate-
  swapping bijective isometries and their complete classification over ultrametric valued fields.
* `Papers.arxiv_2108_12400.piLp_one_norm_sub_eq_add_iff`,
  `Papers.arxiv_2108_12400.spaceL1_norm_sub_eq_add_iff`,
  `Papers.arxiv_2108_12400.spaceL1_norm_eq_norm_sub_add_norm_iff`,
  `Papers.arxiv_2108_12400.ncard_spaceL1_metricInterval_zero`,
  `Papers.arxiv_2108_12400.ncard_support_map_of_isCentredIsometry`: `n`-dimensional `ℓ^1` metric
  betweenness, `2^k` cardinality of `{z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖}`, and preservation of
  coordinate support cardinality under centred isometries.
* `Papers.arxiv_2108_12400.spaceL1MonomialIsometry`,
  `Papers.arxiv_2108_12400.isCentredIsometry_spaceL1MonomialIsometry_iff`,
  `Papers.arxiv_2108_12400.isCentredIsometry_spaceL1_iff`,
  `Papers.arxiv_2108_12400.spaceL1_isometryEquiv_eq_monomial`,
  `Papers.arxiv_2108_12400.spaceL1_bijective_isometry_iff`,
  `Papers.arxiv_2108_12400.existsUnique_spaceL1MonomialIsometry`,
  `Papers.arxiv_2108_12400.padic_spaceL1_centred_isometry_iff`: `n`-dimensional monomial `ℓ^1`
  isometries, centred and uncentred classification theorems, uniqueness of `(σ, τ)`, and concrete
  `ℚ_[p]^n` instantiation.

## Source correspondence

* `NonUltraNonArchi.tex` (`arXiv:2108.12400v1`):
  * Lemma 2.2 (``, lines 274–297): `planeL1_norm_sub_eq_add_iff_coord_eq`,
    `planeL1_norm_sub_eq_add_iff_of_ne`, `planeL1_norm_sub_eq_add_iff_of_nodup`,
    `planeL1_norm_sub_eq_add_iff_share_coord_of_ne`.
  * Proposition 2.3 (``, lines 299–356): `planeL1CoordSwap`, `planeL1DirectIsometry`,
    `planeL1SwapIsometry`, `planeL1_direct_and_swapped_pair_are_isometries`,
    `planeL1_axes_preserved_of_isCentredIsometry`, `planeL1_eq_direct_or_swap_of_isCentredIsometry`,
    `planeL1_isometryEquiv_eq_direct_or_swap`, `planeL1_bijective_isometry_iff`.
  * Lemma 2.4 (``, lines 360–385) and metric-interval counting (lines 448–455):
    `piLp_one_norm_sub_eq_add_iff`, `spaceL1_norm_sub_eq_add_iff`,
    `spaceL1_norm_sub_eq_add_iff_or`, `spaceL1_norm_eq_norm_sub_add_norm_iff`,
    `finite_spaceL1_metricInterval_zero`, `ncard_spaceL1_metricInterval_zero`,
    `ncard_support_map_of_isCentredIsometry`.
  * Theorem 2.5 (``, lines 387–476): `spaceL1MonomialIsometry`,
    `isCentredIsometry_spaceL1MonomialIsometry_iff`, `spaceL1_axis_image_of_isCentredIsometry`,
    `isCentredIsometry_spaceL1_iff`, `spaceL1_centred_bijective_isometry_iff`,
    `spaceL1_isometryEquiv_eq_monomial`, `spaceL1_bijective_isometry_iff`,
    `spaceL1MonomialIsometry_inj`, `existsUnique_spaceL1MonomialIsometry`,
    `padic_spaceL1_centred_isometry_iff`.

## Formalization Notes

1. **Ultrametric hypothesis `[IsUltrametricDist K]` in Section 2 (`NonUltraNonArchi.tex`, line 269
   vs. lines 291 and 378)**: Section 2's opening notation states only that `K` is a valued field,
   whereas Definition 1.1 permits Archimedean valued fields such as `(ℝ, |·|)`. The proofs of
   Lemma 2.2 (line 291) and Lemma 2.4 (line 378) explicitly invoke the ultrametric inequality on
   `K`, and over `(ℝ, |·|)` both betweenness lemmas fail (`x = (0, 0)`, `y = (2, 2)`, `z = (1, 1)`;
   see `not_planeL1_norm_sub_eq_add_iff_real` and `not_spaceL1_norm_sub_eq_add_iff_real`). All
   converse/betweenness theorems in Section 2 therefore carry `[IsUltrametricDist K]` explicitly,
   while the forward constructions hold over every `[NormedField K]`.
2. **Coordinate-swap formula in Proposition 2.3 (``, line 305 vs. line 343)**: Line 305
   displays `ψ(a, b) = (α, β) + (τ₂(a), τ₁(b))` with `(a, b)` unswapped, whereas line 343 of the
   proof composes with `(a, b) ↦ (b, a)` to obtain `(a, b) ↦ (α, β) + (τ₂(b), τ₁(a))` (matching the
   `n = 2`, `σ = (1 2)` case of Theorem 2.5). Over any normed field `K` (and specifically `ℚ_[p]`),
   the coordinate swap `(a, b) ↦ (b, a)` is a centred bijective isometry not expressible in the
   unswapped form `c + (τ₁(a), τ₂(b))` (`planeL1CoordSwap_not_eq_unswapped`,
   `planeL1CoordSwap_not_eq_unswapped_padic`). We prove both that the two literal formulas of
   line 305 define bijective isometries (`planeL1_direct_and_swapped_pair_are_isometries`) and that
   every bijective isometry of `(K^2, ‖·‖_1)` over an ultrametric field `K` arises from
   `planeL1DirectIsometry` or `planeL1SwapIsometry` (`planeL1_isometryEquiv_eq_direct_or_swap`,
   `planeL1_bijective_isometry_iff`).
3. **Centredness of component isometries in Theorem 2.5 (``, lines 388–395 vs.
   line 434)**: For arbitrary `σ ∈ S_n` and `τ_1, …, τ_n : K ≃ᵢ K`, the map
   `ϕ(a_1, …, a_n) = (τ_1(a_{σ(1)}), …, τ_n(a_{σ(n)}))` is always a bijective isometry of
   `(K^n, ‖·‖_1)`, and every (not necessarily centred) bijective isometry of `(K^n, ‖·‖_1)` over an
   ultrametric field arises this way (`spaceL1_isometryEquiv_eq_monomial`,
   `spaceL1_bijective_isometry_iff`). However, `ϕ` is a *centred* isometry (`ϕ(0) = 0`) if and only
   if every `τ_i` is centred (`τ_i(0) = 0`, `isCentredIsometry_spaceL1MonomialIsometry_iff`,
   matching `ϕ(a e_i) = τ_i(a) e_i` at `a = 0` on line 434); for `n ≥ 1` and `τ_i(t) = t + 1` on
   `ℚ_[p]`, `ϕ(0) ≠ 0` (`not_isCentredIsometry_spaceL1MonomialIsometry_addRight_padic`).
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2108_12400

/-! ### Scalar ultrametric triangle-equality characterizations -/

/-- In an ultrametric normed field `K`, equality `‖u + v‖ = ‖u‖ + ‖v‖` in the subadditive triangle
inequality holds if and only if `u = 0` or `v = 0`. -/
theorem norm_add_eq_add_norm_iff {K : Type*} [NormedField K] [IsUltrametricDist K] (u v : K) :
    ‖u + v‖ = ‖u‖ + ‖v‖ ↔ u = 0 ∨ v = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! huv
    rcases huv with ⟨hu, hv⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmax : ‖u + v‖ ≤ max ‖u‖ ‖v‖ := IsUltrametricDist.norm_add_le_max u v
    have hlt : max ‖u‖ ‖v‖ < ‖u‖ + ‖v‖ := max_lt (by linarith) (by linarith)
    linarith
  · rintro (rfl | rfl) <;> simp

/-- In an ultrametric normed field `K`, `‖u - v‖ = ‖u‖ + ‖v‖` holds if and only if `u = 0` or
`v = 0`. -/
theorem norm_sub_eq_add_norm_iff {K : Type*} [NormedField K] [IsUltrametricDist K] (u v : K) :
    ‖u - v‖ = ‖u‖ + ‖v‖ ↔ u = 0 ∨ v = 0 := by
  rw [sub_eq_add_neg, ← norm_neg v, norm_add_eq_add_norm_iff, neg_eq_zero]

/-- In an ultrametric normed field `K`, metric betweenness `‖x - y‖ = ‖x - z‖ + ‖y - z‖` holds if
and only if `z = x` or `z = y`. -/
theorem norm_sub_eq_norm_sub_add_norm_sub_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x y z : K) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔ z = x ∨ z = y := by
  have hsub : x - y = (x - z) - (y - z) := by ring
  rw [hsub, norm_sub_eq_add_norm_iff, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.imp eq_comm.mp eq_comm.mp, fun h ↦ h.imp eq_comm.mpr eq_comm.mpr⟩

/-- Origin-anchored form of `norm_sub_eq_norm_sub_add_norm_sub_iff`: `‖x‖ = ‖x - z‖ + ‖z‖` holds in
an ultrametric normed field `K` if and only if `z = 0` or `z = x`. -/
theorem norm_eq_norm_sub_add_norm_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x z : K) :
    ‖x‖ = ‖x - z‖ + ‖z‖ ↔ z = 0 ∨ z = x := by
  simpa [sub_zero, zero_sub, norm_neg, or_comm] using
    norm_sub_eq_norm_sub_add_norm_sub_iff x 0 z

/-! ### Metric betweenness in the `ℓ^1` plane `(K^2, ‖·‖_1)` -/

private theorem planeL1_ext {K : Type*} {x y : WithLp 1 (K × K)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 1 (Prod.ext h₁ h₂)

/-- Over an ultrametric normed field `K`, three arbitrary points `x, y, z : WithLp 1 (K × K)`
satisfy `‖x - y‖ = ‖x - z‖ + ‖y - z‖` if and only if `z.fst ∈ {x.fst, y.fst}` and
`z.snd ∈ {x.snd, y.snd}`. -/
theorem planeL1_norm_sub_eq_add_iff_coord_eq {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x y z : WithLp 1 (K × K)) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔
      (z.fst = x.fst ∨ z.fst = y.fst) ∧ (z.snd = x.snd ∨ z.snd = y.snd) := by
  simp only [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
  have hle₁ : ‖x.fst - y.fst‖ ≤ ‖x.fst - z.fst‖ + ‖y.fst - z.fst‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (x.fst - z.fst) (y.fst - z.fst)
  have hle₂ : ‖x.snd - y.snd‖ ≤ ‖x.snd - z.snd‖ + ‖y.snd - z.snd‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (x.snd - z.snd) (y.snd - z.snd)
  rw [← norm_sub_eq_norm_sub_add_norm_sub_iff x.fst y.fst z.fst,
    ← norm_sub_eq_norm_sub_add_norm_sub_iff x.snd y.snd z.snd]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    linarith

/-- Over an ultrametric normed field `K`, if `z : WithLp 1 (K × K)` is distinct from both `x` and
`y`, then `‖x - y‖ = ‖x - z‖ + ‖y - z‖` holds if and only if `z` shares one coordinate with `x` and
the other coordinate with `y`, expressed as vanishing coordinate differences. -/
theorem planeL1_norm_sub_eq_add_iff_of_ne {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y z : WithLp 1 (K × K)} (hxz : x ≠ z) (hyz : y ≠ z) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔
      (x.fst - z.fst = 0 ∧ y.snd - z.snd = 0) ∨ (y.fst - z.fst = 0 ∧ x.snd - z.snd = 0) := by
  rw [planeL1_norm_sub_eq_add_iff_coord_eq]
  simp only [sub_eq_zero]
  constructor
  · rintro ⟨h₁ | h₁, h₂ | h₂⟩
    · exact False.elim (hxz (planeL1_ext h₁.symm h₂.symm))
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₁.symm, h₂.symm⟩
    · exact False.elim (hyz (planeL1_ext h₁.symm h₂.symm))
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨Or.inl h₁.symm, Or.inr h₂.symm⟩
    · exact ⟨Or.inr h₁.symm, Or.inl h₂.symm⟩

/-- Pairwise-distinct triple formulation of planar `ℓ^1` metric betweenness: for three pairwise
distinct points `x, y, z : WithLp 1 (K × K)` over an ultrametric normed field `K`,
`‖x - y‖ = ‖x - z‖ + ‖y - z‖` holds if and only if `x.fst - z.fst = 0 ∧ y.snd - z.snd = 0` or
`y.fst - z.fst = 0 ∧ x.snd - z.snd = 0`. -/
theorem planeL1_norm_sub_eq_add_iff_of_nodup {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y z : WithLp 1 (K × K)} (hd : [x, y, z].Nodup) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔
      (x.fst - z.fst = 0 ∧ y.snd - z.snd = 0) ∨ (y.fst - z.fst = 0 ∧ x.snd - z.snd = 0) := by
  rw [List.nodup_cons, List.nodup_cons] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  exact planeL1_norm_sub_eq_add_iff_of_ne hd.1.2 hd.2.1

/-- Coordinate-equality phrasing of `planeL1_norm_sub_eq_add_iff_of_ne`. -/
theorem planeL1_norm_sub_eq_add_iff_share_coord_of_ne {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y z : WithLp 1 (K × K)} (hxz : x ≠ z) (hyz : y ≠ z) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔
      (z.fst = x.fst ∧ z.snd = y.snd) ∨ (z.fst = y.fst ∧ z.snd = x.snd) := by
  rw [planeL1_norm_sub_eq_add_iff_of_ne hxz hyz]
  constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact Or.inl ⟨(sub_eq_zero.mp h₁).symm, (sub_eq_zero.mp h₂).symm⟩
  · exact Or.inr ⟨(sub_eq_zero.mp h₁).symm, (sub_eq_zero.mp h₂).symm⟩
  · exact Or.inl ⟨sub_eq_zero.mpr h₁.symm, sub_eq_zero.mpr h₂.symm⟩
  · exact Or.inr ⟨sub_eq_zero.mpr h₁.symm, sub_eq_zero.mpr h₂.symm⟩

/-- Archimedean counterexample on `(ℝ^2, ‖·‖_1)`: without `[IsUltrametricDist K]`, the three
pairwise distinct points `(0, 0)`, `(2, 2)`, and `(1, 1)` satisfy `‖x - y‖ = ‖x - z‖ + ‖y - z‖`
even though `(1, 1)` shares neither coordinate with `(0, 0)` or `(2, 2)`. -/
theorem not_planeL1_norm_sub_eq_add_iff_real :
    ∃ x y z : WithLp 1 (ℝ × ℝ),
      [x, y, z].Nodup ∧
      ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ∧
      ¬ ((x.fst - z.fst = 0 ∧ y.snd - z.snd = 0) ∨
        (y.fst - z.fst = 0 ∧ x.snd - z.snd = 0)) := by
  refine ⟨WithLp.toLp 1 (0, 0), WithLp.toLp 1 (2, 2), WithLp.toLp 1 (1, 1), ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, List.nodup_singleton _⟩ <;>
    · intro h
      have h1 := congrArg WithLp.fst h
      norm_num at h1
  · simp only [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
      WithLp.toLp_snd]
    norm_num
  · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    norm_num

/-! ### Bijective isometries of the `ℓ^1` plane `(K^2, ‖·‖_1)` -/

/-- The coordinate-swap isometric equivalence `(a, b) ↦ (b, a)` on `WithLp 1 (K × K)`. -/
noncomputable def planeL1CoordSwap (K : Type*) [NormedField K] :
    WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K) where
  toFun x := WithLp.toLp 1 (x.snd, x.fst)
  invFun x := WithLp.toLp 1 (x.snd, x.fst)
  left_inv x := planeL1_ext rfl rfl
  right_inv x := planeL1_ext rfl rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq_norm, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, add_comm]

/-- Pointwise evaluation of `planeL1CoordSwap`. -/
@[simp, grind =]
theorem planeL1CoordSwap_apply {K : Type*} [NormedField K] (x : WithLp 1 (K × K)) :
    planeL1CoordSwap K x = WithLp.toLp 1 (x.snd, x.fst) := by
  rfl

/-- `planeL1CoordSwap` is self-inverse. -/
@[simp, grind =]
theorem planeL1CoordSwap_symm (K : Type*) [NormedField K] :
    (planeL1CoordSwap K).symm = planeL1CoordSwap K := by
  rfl

/-- `planeL1CoordSwap` is a centred isometry. -/
theorem isCentredIsometry_planeL1CoordSwap (K : Type*) [NormedField K] :
    IsCentredIsometry (planeL1CoordSwap K) :=
  (isCentredIsometry_iff _).mpr (planeL1_ext rfl rfl)

/-- Axis-preserving affine-like planar `ℓ^1` bijective isometry
`x ↦ c + (τ₁ x.fst, τ₂ x.snd)` on `WithLp 1 (K × K)`. -/
noncomputable def planeL1DirectIsometry {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K) where
  toFun x := c + WithLp.toLp 1 (τ₁ x.fst, τ₂ x.snd)
  invFun y := WithLp.toLp 1 (τ₁.symm (y - c).fst, τ₂.symm (y - c).snd)
  left_inv x := by
    apply planeL1_ext <;> simp
  right_inv y := by
    apply planeL1_ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst,
      WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    simpa only [dist_eq_norm] using congrArg₂ (· + ·) (τ₁.dist_eq x.fst y.fst)
      (τ₂.dist_eq x.snd y.snd)

/-- Unfolding lemma for `planeL1DirectIsometry`. -/
theorem planeL1DirectIsometry_def {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    planeL1DirectIsometry c τ₁ τ₂ x = c + WithLp.toLp 1 (τ₁ x.fst, τ₂ x.snd) := by
  rfl

/-- Pointwise evaluation of `planeL1DirectIsometry`. -/
@[simp, grind =]
theorem planeL1DirectIsometry_apply {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    planeL1DirectIsometry c τ₁ τ₂ x = c + WithLp.toLp 1 (τ₁ x.fst, τ₂ x.snd) := by
  rfl

/-- First coordinate of `planeL1DirectIsometry c τ₁ τ₂ x`. -/
theorem planeL1DirectIsometry_fst {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    (planeL1DirectIsometry c τ₁ τ₂ x).fst = c.fst + τ₁ x.fst := by
  rfl

/-- Second coordinate of `planeL1DirectIsometry c τ₁ τ₂ x`. -/
theorem planeL1DirectIsometry_snd {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    (planeL1DirectIsometry c τ₁ τ₂ x).snd = c.snd + τ₂ x.snd := by
  rfl

/-- Inverse evaluation of `planeL1DirectIsometry`. -/
@[simp, grind =]
theorem planeL1DirectIsometry_symm_apply {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (y : WithLp 1 (K × K)) :
    (planeL1DirectIsometry c τ₁ τ₂).symm y =
      WithLp.toLp 1 (τ₁.symm (y - c).fst, τ₂.symm (y - c).snd) := by
  rfl

/-- Axis-swapping planar `ℓ^1` bijective isometry `x ↦ c + (τ₂ x.snd, τ₁ x.fst)` on
`WithLp 1 (K × K)`. -/
noncomputable def planeL1SwapIsometry {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K) where
  toFun x := c + WithLp.toLp 1 (τ₂ x.snd, τ₁ x.fst)
  invFun y := WithLp.toLp 1 (τ₁.symm (y - c).snd, τ₂.symm (y - c).fst)
  left_inv x := by
    apply planeL1_ext <;> simp
  right_inv y := by
    apply planeL1_ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst,
      WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    have h₁ := τ₁.dist_eq x.fst y.fst
    have h₂ := τ₂.dist_eq x.snd y.snd
    simp only [dist_eq_norm] at h₁ h₂
    linarith

/-- Unfolding lemma for `planeL1SwapIsometry`. -/
theorem planeL1SwapIsometry_def {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    planeL1SwapIsometry c τ₁ τ₂ x = c + WithLp.toLp 1 (τ₂ x.snd, τ₁ x.fst) := by
  rfl

/-- Pointwise evaluation of `planeL1SwapIsometry`. -/
@[simp, grind =]
theorem planeL1SwapIsometry_apply {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    planeL1SwapIsometry c τ₁ τ₂ x = c + WithLp.toLp 1 (τ₂ x.snd, τ₁ x.fst) := by
  rfl

/-- First coordinate of `planeL1SwapIsometry c τ₁ τ₂ x`. -/
theorem planeL1SwapIsometry_fst {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    (planeL1SwapIsometry c τ₁ τ₂ x).fst = c.fst + τ₂ x.snd := by
  rfl

/-- Second coordinate of `planeL1SwapIsometry c τ₁ τ₂ x`. -/
theorem planeL1SwapIsometry_snd {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (x : WithLp 1 (K × K)) :
    (planeL1SwapIsometry c τ₁ τ₂ x).snd = c.snd + τ₁ x.fst := by
  rfl

/-- Inverse evaluation of `planeL1SwapIsometry`. -/
@[simp, grind =]
theorem planeL1SwapIsometry_symm_apply {K : Type*} [NormedField K] (c : WithLp 1 (K × K))
    (τ₁ τ₂ : K ≃ᵢ K) (y : WithLp 1 (K × K)) :
    (planeL1SwapIsometry c τ₁ τ₂).symm y =
      WithLp.toLp 1 (τ₁.symm (y - c).snd, τ₂.symm (y - c).fst) := by
  rfl

/-- Over any normed field `K`, both unswapped maps `x ↦ c + (τ₁ x.fst, τ₂ x.snd)` and
`x ↦ c + (τ₂ x.fst, τ₁ x.snd)` as well as the coordinate-swapped map
`x ↦ c + (τ₂ x.snd, τ₁ x.fst)` are bijective isometries on `WithLp 1 (K × K)`. -/
theorem planeL1_direct_and_swapped_pair_are_isometries {K : Type*} [NormedField K]
    (c : WithLp 1 (K × K)) (τ₁ τ₂ : K ≃ᵢ K) :
    (Function.Bijective (fun x : WithLp 1 (K × K) ↦ c + WithLp.toLp 1 (τ₁ x.fst, τ₂ x.snd)) ∧
      Isometry (fun x : WithLp 1 (K × K) ↦ c + WithLp.toLp 1 (τ₁ x.fst, τ₂ x.snd))) ∧
    (Function.Bijective (fun x : WithLp 1 (K × K) ↦ c + WithLp.toLp 1 (τ₂ x.fst, τ₁ x.snd)) ∧
      Isometry (fun x : WithLp 1 (K × K) ↦ c + WithLp.toLp 1 (τ₂ x.fst, τ₁ x.snd))) ∧
    (Function.Bijective (fun x : WithLp 1 (K × K) ↦ c + WithLp.toLp 1 (τ₂ x.snd, τ₁ x.fst)) ∧
      Isometry (fun x : WithLp 1 (K × K) ↦ c + WithLp.toLp 1 (τ₂ x.snd, τ₁ x.fst))) :=
  ⟨⟨(planeL1DirectIsometry c τ₁ τ₂).bijective, (planeL1DirectIsometry c τ₁ τ₂).isometry⟩,
    ⟨(planeL1DirectIsometry c τ₂ τ₁).bijective, (planeL1DirectIsometry c τ₂ τ₁).isometry⟩,
    ⟨(planeL1SwapIsometry c τ₁ τ₂).bijective, (planeL1SwapIsometry c τ₁ τ₂).isometry⟩⟩

/-- Over any normed field `K`, the centred bijective isometry `planeL1CoordSwap K`
(`(a, b) ↦ (b, a)`) cannot be written in the unswapped form `c + (τ₁ a, τ₂ b)` for any
`c : WithLp 1 (K × K)` and maps `τ₁, τ₂ : K → K` (in particular, neither as `c + (τ₁ a, τ₂ b)` nor
as `c + (τ₂ a, τ₁ b)`). -/
theorem planeL1CoordSwap_not_eq_unswapped (K : Type*) [NormedField K] :
    IsCentredIsometry (planeL1CoordSwap K) ∧
      ¬ ∃ (c : WithLp 1 (K × K)) (τ₁ τ₂ : K → K),
        ∀ a b : K,
          planeL1CoordSwap K (WithLp.toLp 1 (a, b)) = c + WithLp.toLp 1 (τ₁ a, τ₂ b) := by
  refine ⟨isCentredIsometry_planeL1CoordSwap K, ?_⟩
  rintro ⟨c, τ₁, τ₂, h⟩
  have h00 := congrArg WithLp.fst (h 0 0)
  have h01 := congrArg WithLp.fst (h 0 1)
  simp only [planeL1CoordSwap_apply, WithLp.add_fst, WithLp.toLp_fst, WithLp.toLp_snd] at h00 h01
  exact one_ne_zero (h01.trans h00.symm)

/-- Concrete `p`-adic specialization of `planeL1CoordSwap_not_eq_unswapped` on
`WithLp 1 (ℚ_[p] × ℚ_[p])`. -/
theorem planeL1CoordSwap_not_eq_unswapped_padic (p : ℕ) [Fact p.Prime] :
    IsCentredIsometry (planeL1CoordSwap ℚ_[p]) ∧
      (¬ ∃ (c : WithLp 1 (ℚ_[p] × ℚ_[p])) (τ₁ τ₂ : ℚ_[p] ≃ᵢ ℚ_[p]),
        planeL1CoordSwap ℚ_[p] = planeL1DirectIsometry c τ₁ τ₂) ∧
      (¬ ∃ (c : WithLp 1 (ℚ_[p] × ℚ_[p])) (τ₁ τ₂ : ℚ_[p] ≃ᵢ ℚ_[p]),
        planeL1CoordSwap ℚ_[p] = planeL1DirectIsometry c τ₂ τ₁) := by
  have hnot := (planeL1CoordSwap_not_eq_unswapped ℚ_[p]).2
  refine ⟨isCentredIsometry_planeL1CoordSwap ℚ_[p], ?_, ?_⟩
  · rintro ⟨c, τ₁, τ₂, heq⟩
    exact hnot ⟨c, τ₁, τ₂, fun a b ↦ by simpa using congrArg (· (WithLp.toLp 1 (a, b))) heq⟩
  · rintro ⟨c, τ₁, τ₂, heq⟩
    exact hnot ⟨c, τ₂, τ₁, fun a b ↦ by simpa using congrArg (· (WithLp.toLp 1 (a, b))) heq⟩

private theorem planeL1_axis_dichotomy_of_isCentredIsometry {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)}
    (hϕ : IsCentredIsometry ϕ) :
    ((∀ a : K, (ϕ (WithLp.toLp 1 (a, 0))).snd = 0) ∧
      (∀ b : K, (ϕ (WithLp.toLp 1 (0, b))).fst = 0)) ∨
    ((∀ a : K, (ϕ (WithLp.toLp 1 (a, 0))).fst = 0) ∧
      (∀ b : K, (ϕ (WithLp.toLp 1 (0, b))).snd = 0)) := by
  have horth : ∀ a b : K,
      ‖ϕ (WithLp.toLp 1 (a, 0)) - ϕ (WithLp.toLp 1 (0, b))‖ =
        ‖ϕ (WithLp.toLp 1 (a, 0))‖ + ‖ϕ (WithLp.toLp 1 (0, b))‖ := by
    intro a b
    have hd := ϕ.dist_eq (WithLp.toLp 1 (a, 0)) (WithLp.toLp 1 (0, b))
    rw [dist_eq_norm, dist_eq_norm] at hd
    rw [hd, hϕ.norm_map, hϕ.norm_map]
    simp [WithLp.prod_norm_eq_of_L1]
  let e₁ : WithLp 1 (K × K) := WithLp.toLp 1 (1, 0)
  let e₂ : WithLp 1 (K × K) := WithLp.toLp 1 (0, 1)
  have he₁_ne : ϕ e₁ ≠ 0 := by
    rw [← hϕ.map_zero, ϕ.injective.ne_iff]
    intro h
    exact one_ne_zero (congrArg WithLp.fst h)
  have he₂_ne : ϕ e₂ ≠ 0 := by
    rw [← hϕ.map_zero, ϕ.injective.ne_iff]
    intro h
    exact one_ne_zero (congrArg WithLp.snd h)
  have h12 :
      ((ϕ e₁).fst = 0 ∧ (ϕ e₂).snd = 0) ∨ ((ϕ e₂).fst = 0 ∧ (ϕ e₁).snd = 0) := by
    have hEq : ‖ϕ e₁ - ϕ e₂‖ = ‖ϕ e₁ - 0‖ + ‖ϕ e₂ - 0‖ := by
      simpa using horth 1 1
    have hiff := (planeL1_norm_sub_eq_add_iff_of_ne he₁_ne he₂_ne).mp hEq
    simpa using hiff
  rcases h12 with ⟨he₁_fst, he₂_snd⟩ | ⟨he₂_fst, he₁_snd⟩
  · right
    have he₁_snd_ne : (ϕ e₁).snd ≠ 0 := fun h0 ↦ he₁_ne (planeL1_ext he₁_fst h0)
    have he₂_fst_ne : (ϕ e₂).fst ≠ 0 := fun h0 ↦ he₂_ne (planeL1_ext h0 he₂_snd)
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · rcases eq_or_ne a 0 with rfl | ha
      · have h0 : WithLp.toLp 1 ((0 : K), (0 : K)) = 0 := planeL1_ext rfl rfl
        rw [h0, hϕ.map_zero, WithLp.zero_fst]
      · have ha_ne : ϕ (WithLp.toLp 1 (a, 0)) ≠ 0 := by
          rw [← hϕ.map_zero, ϕ.injective.ne_iff]
          intro h
          exact ha (congrArg WithLp.fst h)
        have hEq : ‖ϕ (WithLp.toLp 1 (a, 0)) - ϕ e₂‖ =
            ‖ϕ (WithLp.toLp 1 (a, 0)) - 0‖ + ‖ϕ e₂ - 0‖ := by
          simpa [e₂] using horth a 1
        rcases (planeL1_norm_sub_eq_add_iff_of_ne ha_ne he₂_ne).mp hEq with ⟨h₁, _⟩ | ⟨h₁, _⟩
        · simpa using h₁
        · exact False.elim (he₂_fst_ne (by simpa using h₁))
    · rcases eq_or_ne b 0 with rfl | hb
      · have h0 : WithLp.toLp 1 ((0 : K), (0 : K)) = 0 := planeL1_ext rfl rfl
        rw [h0, hϕ.map_zero, WithLp.zero_snd]
      · have hb_ne : ϕ (WithLp.toLp 1 (0, b)) ≠ 0 := by
          rw [← hϕ.map_zero, ϕ.injective.ne_iff]
          intro h
          exact hb (congrArg WithLp.snd h)
        have hEq : ‖ϕ e₁ - ϕ (WithLp.toLp 1 (0, b))‖ =
            ‖ϕ e₁ - 0‖ + ‖ϕ (WithLp.toLp 1 (0, b)) - 0‖ := by
          simpa [e₁] using horth 1 b
        rcases (planeL1_norm_sub_eq_add_iff_of_ne he₁_ne hb_ne).mp hEq with ⟨_, h₂⟩ | ⟨_, h₂⟩
        · simpa using h₂
        · exact False.elim (he₁_snd_ne (by simpa using h₂))
  · left
    have he₁_fst_ne : (ϕ e₁).fst ≠ 0 := fun h0 ↦ he₁_ne (planeL1_ext h0 he₁_snd)
    have he₂_snd_ne : (ϕ e₂).snd ≠ 0 := fun h0 ↦ he₂_ne (planeL1_ext he₂_fst h0)
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · rcases eq_or_ne a 0 with rfl | ha
      · have h0 : WithLp.toLp 1 ((0 : K), (0 : K)) = 0 := planeL1_ext rfl rfl
        rw [h0, hϕ.map_zero, WithLp.zero_snd]
      · have ha_ne : ϕ (WithLp.toLp 1 (a, 0)) ≠ 0 := by
          rw [← hϕ.map_zero, ϕ.injective.ne_iff]
          intro h
          exact ha (congrArg WithLp.fst h)
        have hEq : ‖ϕ (WithLp.toLp 1 (a, 0)) - ϕ e₂‖ =
            ‖ϕ (WithLp.toLp 1 (a, 0)) - 0‖ + ‖ϕ e₂ - 0‖ := by
          simpa [e₂] using horth a 1
        rcases (planeL1_norm_sub_eq_add_iff_of_ne ha_ne he₂_ne).mp hEq with ⟨_, h₂⟩ | ⟨_, h₂⟩
        · exact False.elim (he₂_snd_ne (by simpa using h₂))
        · simpa using h₂
    · rcases eq_or_ne b 0 with rfl | hb
      · have h0 : WithLp.toLp 1 ((0 : K), (0 : K)) = 0 := planeL1_ext rfl rfl
        rw [h0, hϕ.map_zero, WithLp.zero_fst]
      · have hb_ne : ϕ (WithLp.toLp 1 (0, b)) ≠ 0 := by
          rw [← hϕ.map_zero, ϕ.injective.ne_iff]
          intro h
          exact hb (congrArg WithLp.snd h)
        have hEq : ‖ϕ e₁ - ϕ (WithLp.toLp 1 (0, b))‖ =
            ‖ϕ e₁ - 0‖ + ‖ϕ (WithLp.toLp 1 (0, b)) - 0‖ := by
          simpa [e₁] using horth 1 b
        rcases (planeL1_norm_sub_eq_add_iff_of_ne he₁_ne hb_ne).mp hEq with ⟨h₁, _⟩ | ⟨h₁, _⟩
        · exact False.elim (he₁_fst_ne (by simpa using h₁))
        · simpa using h₁

private theorem planeL1_symm_axis_preserving {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)}
    (hϕ : IsCentredIsometry ϕ)
    (h₁ : ∀ a : K, (ϕ (WithLp.toLp 1 (a, 0))).snd = 0) :
    (∀ a : K, (ϕ.symm (WithLp.toLp 1 (a, 0))).snd = 0) ∧
      (∀ b : K, (ϕ.symm (WithLp.toLp 1 (0, b))).fst = 0) := by
  rcases planeL1_axis_dichotomy_of_isCentredIsometry hϕ.symm with hs | hs
  · exact hs
  · exfalso
    let c := (ϕ (WithLp.toLp 1 (1, 0))).fst
    have hc : ϕ (WithLp.toLp 1 (1, 0)) = WithLp.toLp 1 (c, 0) := planeL1_ext rfl (h₁ 1)
    have hback : ϕ.symm (WithLp.toLp 1 (c, 0)) = WithLp.toLp 1 (1, 0) := by
      rw [← hc, ϕ.symm_apply_apply]
    have hzero := hs.1 c
    rw [hback, WithLp.toLp_fst] at hzero
    exact one_ne_zero hzero

private theorem planeL1_axes_eq_of_axis_preserving {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)}
    (hϕ : IsCentredIsometry ϕ)
    (h₁ : ∀ a : K, (ϕ (WithLp.toLp 1 (a, 0))).snd = 0)
    (h₂ : ∀ b : K, (ϕ (WithLp.toLp 1 (0, b))).fst = 0) :
    ϕ '' {x | x.fst = 0} = {x | x.fst = 0} ∧ ϕ '' {x | x.snd = 0} = {x | x.snd = 0} := by
  have hsymm := planeL1_symm_axis_preserving hϕ h₁
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx : x.fst = 0, rfl⟩
    rw [(planeL1_ext hx rfl : x = WithLp.toLp 1 (0, x.snd))]
    exact h₂ x.snd
  · intro y (hy : y.fst = 0)
    refine ⟨ϕ.symm y, ?_, ϕ.apply_symm_apply y⟩
    rw [(planeL1_ext hy rfl : y = WithLp.toLp 1 (0, y.snd))]
    exact hsymm.2 y.snd
  · rintro _ ⟨x, hx : x.snd = 0, rfl⟩
    rw [(planeL1_ext rfl hx : x = WithLp.toLp 1 (x.fst, 0))]
    exact h₁ x.fst
  · intro y (hy : y.snd = 0)
    refine ⟨ϕ.symm y, ?_, ϕ.apply_symm_apply y⟩
    rw [(planeL1_ext rfl hy : y = WithLp.toLp 1 (y.fst, 0))]
    exact hsymm.1 y.fst

/-- Over an ultrametric normed field `K`, every centred bijective isometry of `WithLp 1 (K × K)`
either maps each coordinate axis onto itself or swaps the two coordinate axes. -/
theorem planeL1_axes_preserved_of_isCentredIsometry {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)}
    (hϕ : IsCentredIsometry ϕ) :
    (ϕ '' {x | x.fst = 0} = {x | x.fst = 0} ∧ ϕ '' {x | x.snd = 0} = {x | x.snd = 0}) ∨
    (ϕ '' {x | x.fst = 0} = {x | x.snd = 0} ∧ ϕ '' {x | x.snd = 0} = {x | x.fst = 0}) := by
  rcases planeL1_axis_dichotomy_of_isCentredIsometry hϕ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (planeL1_axes_eq_of_axis_preserving hϕ h₁ h₂)
  · right
    let ψ := ϕ.trans (planeL1CoordSwap K)
    have hψ : IsCentredIsometry ψ := hϕ.trans (isCentredIsometry_planeL1CoordSwap K)
    obtain ⟨he₁, he₂⟩ := planeL1_axes_eq_of_axis_preserving hψ h₁ h₂
    refine ⟨?_, ?_⟩ <;> ext y <;> constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : ψ x ∈ ψ '' {z | z.fst = 0} := ⟨x, hx, rfl⟩
      rw [he₁] at hmem
      exact hmem
    · intro (hy : y.snd = 0)
      have hmem : planeL1CoordSwap K y ∈ ψ '' {z | z.fst = 0} := by
        rw [he₁]
        exact hy
      rcases hmem with ⟨x, hx, hxEq⟩
      refine ⟨x, hx, ?_⟩
      have hswap := congrArg (planeL1CoordSwap K) hxEq
      exact planeL1_ext (by simpa [ψ] using congrArg WithLp.fst hswap)
        (by simpa [ψ] using congrArg WithLp.snd hswap)
    · rintro ⟨x, hx, rfl⟩
      have hmem : ψ x ∈ ψ '' {z | z.snd = 0} := ⟨x, hx, rfl⟩
      rw [he₂] at hmem
      exact hmem
    · intro (hy : y.fst = 0)
      have hmem : planeL1CoordSwap K y ∈ ψ '' {z | z.snd = 0} := by
        rw [he₂]
        exact hy
      rcases hmem with ⟨x, hx, hxEq⟩
      refine ⟨x, hx, ?_⟩
      have hswap := congrArg (planeL1CoordSwap K) hxEq
      exact planeL1_ext (by simpa [ψ] using congrArg WithLp.fst hswap)
        (by simpa [ψ] using congrArg WithLp.snd hswap)

private theorem planeL1_eq_direct_of_axis_preserving {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)}
    (hϕ : IsCentredIsometry ϕ)
    (h₁ : ∀ a : K, (ϕ (WithLp.toLp 1 (a, 0))).snd = 0)
    (h₂ : ∀ b : K, (ϕ (WithLp.toLp 1 (0, b))).fst = 0) :
    ∃ τ₁ τ₂ : K ≃ᵢ K,
      IsCentredIsometry τ₁ ∧ IsCentredIsometry τ₂ ∧ ϕ = planeL1DirectIsometry 0 τ₁ τ₂ := by
  have hsymm := planeL1_symm_axis_preserving hϕ h₁
  let τ₁ : K ≃ᵢ K :=
    { toFun := fun a ↦ (ϕ (WithLp.toLp 1 (a, 0))).fst
      invFun := fun c ↦ (ϕ.symm (WithLp.toLp 1 (c, 0))).fst
      left_inv := fun a ↦ by
        dsimp only
        have hEq : WithLp.toLp 1 ((ϕ (WithLp.toLp 1 (a, 0))).fst, 0) =
            ϕ (WithLp.toLp 1 (a, 0)) := planeL1_ext rfl (h₁ a).symm
        rw [hEq, ϕ.symm_apply_apply, WithLp.toLp_fst]
      right_inv := fun c ↦ by
        dsimp only
        have hEq : WithLp.toLp 1 ((ϕ.symm (WithLp.toLp 1 (c, 0))).fst, 0) =
            ϕ.symm (WithLp.toLp 1 (c, 0)) := planeL1_ext rfl (hsymm.1 c).symm
        rw [hEq, ϕ.apply_symm_apply, WithLp.toLp_fst]
      isometry_toFun := Isometry.of_dist_eq fun a a' ↦ by
        have hd := ϕ.dist_eq (WithLp.toLp 1 (a, 0)) (WithLp.toLp 1 (a', 0))
        simp only [dist_eq_norm, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
          h₁ a, h₁ a', WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, norm_zero, add_zero] at hd ⊢
        exact hd }
  let τ₂ : K ≃ᵢ K :=
    { toFun := fun b ↦ (ϕ (WithLp.toLp 1 (0, b))).snd
      invFun := fun d ↦ (ϕ.symm (WithLp.toLp 1 (0, d))).snd
      left_inv := fun b ↦ by
        dsimp only
        have hEq : WithLp.toLp 1 (0, (ϕ (WithLp.toLp 1 (0, b))).snd) =
            ϕ (WithLp.toLp 1 (0, b)) := planeL1_ext (h₂ b).symm rfl
        rw [hEq, ϕ.symm_apply_apply, WithLp.toLp_snd]
      right_inv := fun d ↦ by
        dsimp only
        have hEq : WithLp.toLp 1 (0, (ϕ.symm (WithLp.toLp 1 (0, d))).snd) =
            ϕ.symm (WithLp.toLp 1 (0, d)) := planeL1_ext (hsymm.2 d).symm rfl
        rw [hEq, ϕ.apply_symm_apply, WithLp.toLp_snd]
      isometry_toFun := Isometry.of_dist_eq fun b b' ↦ by
        have hd := ϕ.dist_eq (WithLp.toLp 1 (0, b)) (WithLp.toLp 1 (0, b'))
        simp only [dist_eq_norm, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
          h₂ b, h₂ b', WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, norm_zero, zero_add] at hd ⊢
        exact hd }
  have h00 : WithLp.toLp 1 ((0 : K), (0 : K)) = 0 := planeL1_ext rfl rfl
  have hτ₁0 : IsCentredIsometry τ₁ := by
    rw [isCentredIsometry_iff]
    change (ϕ (WithLp.toLp 1 (0, 0))).fst = 0
    rw [h00, hϕ.map_zero, WithLp.zero_fst]
  have hτ₂0 : IsCentredIsometry τ₂ := by
    rw [isCentredIsometry_iff]
    change (ϕ (WithLp.toLp 1 (0, 0))).snd = 0
    rw [h00, hϕ.map_zero, WithLp.zero_snd]
  have hmap₁ : ∀ a : K, ϕ (WithLp.toLp 1 (a, 0)) = WithLp.toLp 1 (τ₁ a, 0) := fun a ↦
    planeL1_ext rfl (h₁ a)
  have hmap₂ : ∀ b : K, ϕ (WithLp.toLp 1 (0, b)) = WithLp.toLp 1 (0, τ₂ b) := fun b ↦
    planeL1_ext (h₂ b) rfl
  refine ⟨τ₁, τ₂, hτ₁0, hτ₂0, ?_⟩
  ext p
  rw [planeL1DirectIsometry_apply, zero_add]
  rcases eq_or_ne p.fst 0 with ha | ha
  · have hp0 : p = WithLp.toLp 1 (0, p.snd) := planeL1_ext ha rfl
    rw [ha, hτ₁0.map_zero, hp0, hmap₂ p.snd]
    rfl
  rcases eq_or_ne p.snd 0 with hb | hb
  · have hp0 : p = WithLp.toLp 1 (p.fst, 0) := planeL1_ext rfl hb
    rw [hb, hτ₂0.map_zero, hp0, hmap₁ p.fst]
    rfl
  let u : WithLp 1 (K × K) := WithLp.toLp 1 (p.fst, 0)
  let v : WithLp 1 (K × K) := WithLp.toLp 1 (0, p.snd)
  have huq : ϕ u ≠ ϕ p := by
    rw [ϕ.injective.ne_iff]
    intro h
    exact hb (congrArg WithLp.snd h).symm
  have hvq : ϕ v ≠ ϕ p := by
    rw [ϕ.injective.ne_iff]
    intro h
    exact ha (congrArg WithLp.fst h).symm
  have hcol : ‖ϕ u - ϕ v‖ = ‖ϕ u - ϕ p‖ + ‖ϕ v - ϕ p‖ := by
    have h₁' := ϕ.dist_eq u v
    have h₂' := ϕ.dist_eq u p
    have h₃' := ϕ.dist_eq v p
    simp only [dist_eq_norm] at h₁' h₂' h₃'
    rw [h₁', h₂', h₃']
    simp only [u, v, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, sub_self, sub_zero, zero_sub, norm_zero, norm_neg]
    ring
  rcases (planeL1_norm_sub_eq_add_iff_share_coord_of_ne huq hvq).mp hcol with
    ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · rw [hmap₁ p.fst, WithLp.toLp_fst] at hc₁
    rw [hmap₂ p.snd, WithLp.toLp_snd] at hc₂
    exact planeL1_ext hc₁ hc₂
  · rw [hmap₂ p.snd, WithLp.toLp_fst] at hc₁
    rw [hmap₁ p.fst, WithLp.toLp_snd] at hc₂
    exfalso
    have hp0 : ϕ p = ϕ 0 := by
      rw [hϕ.map_zero]
      exact planeL1_ext hc₁ hc₂
    exact ha (congrArg WithLp.fst (ϕ.injective hp0))

/-- Over an ultrametric normed field `K`, every centred bijective isometry of `WithLp 1 (K × K)` is
either `planeL1DirectIsometry 0 τ₁ τ₂` or `planeL1SwapIsometry 0 τ₁ τ₂` for centred isometries
`τ₁, τ₂ : K ≃ᵢ K`. -/
theorem planeL1_eq_direct_or_swap_of_isCentredIsometry {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)}
    (hϕ : IsCentredIsometry ϕ) :
    (∃ τ₁ τ₂ : K ≃ᵢ K,
        IsCentredIsometry τ₁ ∧ IsCentredIsometry τ₂ ∧ ϕ = planeL1DirectIsometry 0 τ₁ τ₂) ∨
      (∃ τ₁ τ₂ : K ≃ᵢ K,
        IsCentredIsometry τ₁ ∧ IsCentredIsometry τ₂ ∧ ϕ = planeL1SwapIsometry 0 τ₁ τ₂) := by
  rcases planeL1_axis_dichotomy_of_isCentredIsometry hϕ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (planeL1_eq_direct_of_axis_preserving hϕ h₁ h₂)
  · right
    let ψ := ϕ.trans (planeL1CoordSwap K)
    have hψ : IsCentredIsometry ψ := hϕ.trans (isCentredIsometry_planeL1CoordSwap K)
    have hψ₁ : ∀ a : K, (ψ (WithLp.toLp 1 (a, 0))).snd = 0 := fun a ↦ h₁ a
    have hψ₂ : ∀ b : K, (ψ (WithLp.toLp 1 (0, b))).fst = 0 := fun b ↦ h₂ b
    obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hψ_eq⟩ := planeL1_eq_direct_of_axis_preserving hψ hψ₁ hψ₂
    refine ⟨τ₁, τ₂, hτ₁, hτ₂, ?_⟩
    ext x
    have happ := congrArg (fun f : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K) ↦ planeL1CoordSwap K (f x))
      hψ_eq
    dsimp only [ψ, IsometryEquiv.trans_apply] at happ
    apply planeL1_ext
    · have hf := congrArg WithLp.fst happ
      simpa using hf
    · have hs := congrArg WithLp.snd happ
      simpa using hs

/-- Classification of all bijective `ℓ^1` isometries of `WithLp 1 (K × K)` over an ultrametric
normed field `K`: every `ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)` has the form
`planeL1DirectIsometry (ϕ 0) τ₁ τ₂` or `planeL1SwapIsometry (ϕ 0) τ₁ τ₂` for centred isometries
`τ₁, τ₂ : K ≃ᵢ K`. -/
theorem planeL1_isometryEquiv_eq_direct_or_swap {K : Type*} [NormedField K] [IsUltrametricDist K]
    (ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K)) :
    (∃ τ₁ τ₂ : K ≃ᵢ K,
        IsCentredIsometry τ₁ ∧ IsCentredIsometry τ₂ ∧ ϕ = planeL1DirectIsometry (ϕ 0) τ₁ τ₂) ∨
      (∃ τ₁ τ₂ : K ≃ᵢ K,
        IsCentredIsometry τ₁ ∧ IsCentredIsometry τ₂ ∧ ϕ = planeL1SwapIsometry (ϕ 0) τ₁ τ₂) := by
  let c := ϕ 0
  let ψ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K) := ϕ.trans (IsometryEquiv.addRight (-c))
  have hψ : IsCentredIsometry ψ := by
    rw [isCentredIsometry_iff]
    change ϕ 0 + -c = 0
    exact add_neg_cancel c
  rcases planeL1_eq_direct_or_swap_of_isCentredIsometry hψ with
    ⟨τ₁, τ₂, hτ₁, hτ₂, hEq⟩ | ⟨τ₁, τ₂, hτ₁, hτ₂, hEq⟩
  · left
    refine ⟨τ₁, τ₂, hτ₁, hτ₂, ?_⟩
    ext x
    have hx := congrArg (· x) hEq
    change ϕ x + -c = (0 : WithLp 1 (K × K)) + WithLp.toLp 1 (τ₁ x.fst, τ₂ x.snd) at hx
    rw [zero_add] at hx
    calc
      ϕ x = c + (ϕ x + -c) := by abel
      _ = planeL1DirectIsometry c τ₁ τ₂ x := by rw [hx, planeL1DirectIsometry_apply]
  · right
    refine ⟨τ₁, τ₂, hτ₁, hτ₂, ?_⟩
    ext x
    have hx := congrArg (· x) hEq
    change ϕ x + -c = (0 : WithLp 1 (K × K)) + WithLp.toLp 1 (τ₂ x.snd, τ₁ x.fst) at hx
    rw [zero_add] at hx
    calc
      ϕ x = c + (ϕ x + -c) := by abel
      _ = planeL1SwapIsometry c τ₁ τ₂ x := by rw [hx, planeL1SwapIsometry_apply]

/-- Necessary and sufficient characterization of bijective distance-preserving self-maps of
`WithLp 1 (K × K)` over an ultrametric normed field `K`. -/
theorem planeL1_bijective_isometry_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    (f : WithLp 1 (K × K) → WithLp 1 (K × K)) :
    (Function.Bijective f ∧ Isometry f) ↔
      (∃ (c : WithLp 1 (K × K)) (τ₁ τ₂ : K ≃ᵢ K), f = ⇑(planeL1DirectIsometry c τ₁ τ₂)) ∨
        (∃ (c : WithLp 1 (K × K)) (τ₁ τ₂ : K ≃ᵢ K), f = ⇑(planeL1SwapIsometry c τ₁ τ₂)) := by
  refine ⟨fun ⟨hbij, hiso⟩ ↦ ?_, ?_⟩
  · let ϕ : WithLp 1 (K × K) ≃ᵢ WithLp 1 (K × K) :=
      { Equiv.ofBijective f hbij with isometry_toFun := hiso }
    rcases planeL1_isometryEquiv_eq_direct_or_swap ϕ with
      ⟨τ₁, τ₂, _, _, hEq⟩ | ⟨τ₁, τ₂, _, _, hEq⟩
    · exact Or.inl ⟨ϕ 0, τ₁, τ₂, congrArg DFunLike.coe hEq⟩
    · exact Or.inr ⟨ϕ 0, τ₁, τ₂, congrArg DFunLike.coe hEq⟩
  · rintro (⟨c, τ₁, τ₂, rfl⟩ | ⟨c, τ₁, τ₂, rfl⟩)
    · exact ⟨(planeL1DirectIsometry c τ₁ τ₂).bijective, (planeL1DirectIsometry c τ₁ τ₂).isometry⟩
    · exact ⟨(planeL1SwapIsometry c τ₁ τ₂).bijective, (planeL1SwapIsometry c τ₁ τ₂).isometry⟩

/-! ### Metric betweenness and `2^k` support-interval counting in `(K^n, ‖·‖_1)` -/

/-- Over an ultrametric normed field `K` and any finite index type `ι`, three vectors
`x, y, z : PiLp 1 (fun _ : ι ↦ K)` satisfy `‖x - y‖ = ‖x - z‖ + ‖y - z‖` if and only if
`z i = x i ∨ z i = y i` for every `i : ι`. -/
theorem piLp_one_norm_sub_eq_add_iff {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype ι] (x y z : PiLp 1 (fun _ : ι ↦ K)) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔ ∀ i : ι, z i = x i ∨ z i = y i := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, ← Finset.sum_add_distrib]
  have hle : ∀ i ∈ (Finset.univ : Finset ι), ‖(x - y) i‖ ≤ ‖(x - z) i‖ + ‖(y - z) i‖ := by
    intro i _
    simpa only [PiLp.sub_apply, sub_sub_sub_cancel_right] using
      norm_sub_le (x i - z i) (y i - z i)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  simp only [Finset.mem_univ, forall_true_left, PiLp.sub_apply,
    norm_sub_eq_norm_sub_add_norm_sub_iff]

/-- Set-membership formulation of `ℓ^1` metric betweenness on `SpaceL1 n K`:
`‖x - y‖ = ‖x - z‖ + ‖y - z‖` holds if and only if `z i ∈ ({x i, y i} : Set K)` for every
`i : Fin n`. -/
theorem spaceL1_norm_sub_eq_add_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (x y z : SpaceL1 n K) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔ ∀ i : Fin n, z i ∈ ({x i, y i} : Set K) := by
  simp only [piLp_one_norm_sub_eq_add_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Disjunctive formulation of `spaceL1_norm_sub_eq_add_iff`. -/
theorem spaceL1_norm_sub_eq_add_iff_or {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (x y z : SpaceL1 n K) :
    ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ↔ ∀ i : Fin n, z i = x i ∨ z i = y i :=
  piLp_one_norm_sub_eq_add_iff x y z

/-- Origin-anchored `ℓ^1` metric interval characterization on `SpaceL1 n K`:
`‖x‖ = ‖x - z‖ + ‖z‖` holds if and only if `z i = 0 ∨ z i = x i` for every `i : Fin n`. -/
theorem spaceL1_norm_eq_norm_sub_add_norm_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (x z : SpaceL1 n K) :
    ‖x‖ = ‖x - z‖ + ‖z‖ ↔ ∀ i : Fin n, z i = 0 ∨ z i = x i := by
  simpa only [sub_zero, zero_sub, norm_neg, PiLp.zero_apply, or_comm] using
    piLp_one_norm_sub_eq_add_iff x 0 z

/-- Archimedean counterexample on `SpaceL1 n ℝ` (`n ≥ 2`): without `[IsUltrametricDist K]`,
`‖x - y‖ = ‖x - z‖ + ‖y - z‖` does not force `z i ∈ {x i, y i}`. -/
theorem not_spaceL1_norm_sub_eq_add_iff_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y z : SpaceL1 n ℝ,
      ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ∧ ¬ ∀ i : Fin n, z i ∈ ({x i, y i} : Set ℝ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨0, PiLp.single 1 i₀ (2 : ℝ), PiLp.single 1 i₀ (1 : ℝ), ?_, ?_⟩
  · simp only [PiLp.norm_eq_of_L1, zero_sub, norm_neg, PiLp.sub_apply]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · simp only [PiLp.single_eq_same]
      norm_num
    · intro j _ hj; simp [hj]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
    · intro j _ hj; simp [hj]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
    · intro j _ hj; simp [hj]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  · intro h
    have hi₀ := h i₀
    simp only [PiLp.zero_apply, PiLp.single_eq_same, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi₀
    norm_num at hi₀

private noncomputable def intervalFinset {K : Type*} [NormedField K] [DecidableEq K] {n : ℕ}
    (x : SpaceL1 n K) : Finset (SpaceL1 n K) :=
  (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).powerset.image
    (fun T : Finset (Fin n) ↦ WithLp.toLp 1 (fun i : Fin n ↦ if i ∈ T then x i else 0))

private theorem mem_intervalFinset_iff {K : Type*} [NormedField K] [DecidableEq K] {n : ℕ}
    (x z : SpaceL1 n K) :
    z ∈ intervalFinset x ↔ ∀ i : Fin n, z i = 0 ∨ z i = x i := by
  simp only [intervalFinset, Finset.mem_image, Finset.mem_powerset]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨T, _, rfl⟩ i
    change (if i ∈ T then x i else 0) = 0 ∨ (if i ∈ T then x i else 0) = x i
    split_ifs <;> simp
  · refine ⟨Finset.univ.filter (fun i : Fin n ↦ z i ≠ 0), ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hz i with h0 | hxi
      · exact False.elim (hi h0)
      · rwa [← hxi]
    · ext i
      change (if i ∈ Finset.univ.filter (fun j : Fin n ↦ z j ≠ 0) then x i else 0) = z i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hzi
      · rcases hz i with h0 | hxi
        · exact False.elim (hzi h0)
        · exact hxi.symm
      · push Not at hzi
        exact hzi.symm

private theorem card_intervalFinset {K : Type*} [NormedField K] [DecidableEq K] {n : ℕ}
    (x : SpaceL1 n K) :
    (intervalFinset x).card = 2 ^ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card := by
  let S := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)
  let g : Finset (Fin n) → SpaceL1 n K :=
    fun T ↦ WithLp.toLp 1 (fun i : Fin n ↦ if i ∈ T then x i else 0)
  change (S.powerset.image g).card = 2 ^ S.card
  rw [Finset.card_image_of_injOn, Finset.card_powerset]
  intro T₁ hT₁ T₂ hT₂ hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  ext i
  have hi : (g T₁) i = (g T₂) i := congrArg (fun v : SpaceL1 n K ↦ v i) hEq
  change (if i ∈ T₁ then x i else 0) = (if i ∈ T₂ then x i else 0) at hi
  split_ifs at hi with h₁ h₂ h₂
  · simp [h₁, h₂]
  · exfalso
    have hxi : x i ≠ 0 := by
      have hmem := hT₁ h₁
      simpa [S] using hmem
    exact hxi hi
  · exfalso
    have hxi : x i ≠ 0 := by
      have hmem := hT₂ h₂
      simpa [S] using hmem
    exact hxi hi.symm
  · simp [h₁, h₂]

/-- Over an ultrametric normed field `K`, the metric interval
`{z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖}` between `0` and `x` is finite. -/
theorem finite_spaceL1_metricInterval_zero {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (x : SpaceL1 n K) :
    {z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖}.Finite := by
  classical
  have hcoe : ((intervalFinset x : Finset (SpaceL1 n K)) : Set (SpaceL1 n K)) =
      {z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖} := by
    ext z
    simp [mem_intervalFinset_iff, spaceL1_norm_eq_norm_sub_add_norm_iff]
  rw [← hcoe]
  exact (intervalFinset x).finite_toSet

/-- Over an ultrametric normed field `K`, if `x : SpaceL1 n K` has `k` nonzero coordinates, then
there are `2^k` vectors `z : SpaceL1 n K` satisfying `‖x‖ = ‖x - z‖ + ‖z‖`. -/
theorem ncard_spaceL1_metricInterval_zero {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (x : SpaceL1 n K) :
    {z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖}.ncard = 2 ^ {i : Fin n | x i ≠ 0}.ncard := by
  classical
  have hcoe : ((intervalFinset x : Finset (SpaceL1 n K)) : Set (SpaceL1 n K)) =
      {z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖} := by
    ext z
    simp [mem_intervalFinset_iff, spaceL1_norm_eq_norm_sub_add_norm_iff]
  have hsupp : ((Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) : Finset (Fin n)) : Set (Fin n)) =
      {i : Fin n | x i ≠ 0} := by
    ext i
    simp
  rw [← hcoe, ← hsupp, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact card_intervalFinset x

/-- Every centred bijective isometry of `SpaceL1 n K` over an ultrametric normed field `K`
preserves the number of nonzero coordinates of every vector. -/
theorem ncard_support_map_of_isCentredIsometry {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} {ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K} (hϕ : IsCentredIsometry ϕ) (x : SpaceL1 n K) :
    {i : Fin n | (ϕ x) i ≠ 0}.ncard = {i : Fin n | x i ≠ 0}.ncard := by
  have himg : ϕ '' {z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖} =
      {w : SpaceL1 n K | ‖ϕ x‖ = ‖ϕ x - w‖ + ‖w‖} := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨ϕ.symm w, ?_, ϕ.apply_symm_apply w⟩⟩
    · rintro ⟨z, hz : ‖x‖ = ‖x - z‖ + ‖z‖, rfl⟩
      have hd := ϕ.dist_eq x z
      rw [dist_eq_norm, dist_eq_norm] at hd
      change ‖ϕ x‖ = ‖ϕ x - ϕ z‖ + ‖ϕ z‖
      rw [hϕ.norm_map, hϕ.norm_map, hd, hz]
    · change ‖x‖ = ‖x - ϕ.symm w‖ + ‖ϕ.symm w‖
      change ‖ϕ x‖ = ‖ϕ x - w‖ + ‖w‖ at hw
      have hd := ϕ.symm.dist_eq (ϕ x) w
      rw [ϕ.symm_apply_apply, dist_eq_norm, dist_eq_norm] at hd
      rw [← hϕ.norm_map x, hϕ.symm.norm_map w, hd]
      exact hw
  have hcard : {w : SpaceL1 n K | ‖ϕ x‖ = ‖ϕ x - w‖ + ‖w‖}.ncard =
      {z : SpaceL1 n K | ‖x‖ = ‖x - z‖ + ‖z‖}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ ϕ.injective]
  rw [ncard_spaceL1_metricInterval_zero, ncard_spaceL1_metricInterval_zero] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hcard

/-! ### Monomial isometries and characterization of `(K^n, ‖·‖_1)` isometries -/

/-- The `n`-dimensional monomial `ℓ^1` isometric equivalence on `SpaceL1 n K` defined by a
coordinate permutation `σ : Equiv.Perm (Fin n)` and component bijective isometries
`τ : Fin n → (K ≃ᵢ K)`: `(spaceL1MonomialIsometry σ τ a) i = τ i (a (σ i))`. -/
noncomputable def spaceL1MonomialIsometry {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)) : SpaceL1 n K ≃ᵢ SpaceL1 n K where
  toFun a := WithLp.toLp 1 (fun i : Fin n ↦ τ i (a (σ i)))
  invFun b := WithLp.toLp 1 (fun j : Fin n ↦ (τ (σ.symm j)).symm (b (σ.symm j)))
  left_inv a := by
    ext j
    change (τ (σ.symm j)).symm (τ (σ.symm j) (a (σ (σ.symm j)))) = a j
    rw [IsometryEquiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv b := by
    ext i
    change τ i ((τ (σ.symm (σ i))).symm (b (σ.symm (σ i)))) = b i
    rw [Equiv.symm_apply_apply, IsometryEquiv.apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    simp only [dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.sub_apply]
    have hcoord : ∀ i : Fin n, ‖τ i (a (σ i)) - τ i (b (σ i))‖ = ‖a (σ i) - b (σ i)‖ := fun i ↦ by
      simpa only [dist_eq_norm] using (τ i).dist_eq (a (σ i)) (b (σ i))
    simp_rw [hcoord]
    exact Equiv.sum_comp σ (fun j : Fin n ↦ ‖a j - b j‖)

/-- Unfolding lemma for `spaceL1MonomialIsometry`. -/
theorem spaceL1MonomialIsometry_def {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)) (a : SpaceL1 n K) :
    spaceL1MonomialIsometry σ τ a = WithLp.toLp 1 (fun i : Fin n ↦ τ i (a (σ i))) := by
  rfl

/-- Coordinatewise evaluation of `spaceL1MonomialIsometry`. -/
@[simp, grind =]
theorem spaceL1MonomialIsometry_apply_coord {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)) (a : SpaceL1 n K) (i : Fin n) :
    spaceL1MonomialIsometry σ τ a i = τ i (a (σ i)) := by
  rfl

/-- Inverse of `spaceL1MonomialIsometry σ τ`. -/
@[simp, grind =]
theorem spaceL1MonomialIsometry_symm {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)) :
    (spaceL1MonomialIsometry σ τ).symm =
      spaceL1MonomialIsometry σ.symm (fun j : Fin n ↦ (τ (σ.symm j)).symm) := by
  ext b j
  rfl

/-- `spaceL1MonomialIsometry` for the identity permutation and identity component isometries is
`IsometryEquiv.refl`. -/
@[simp, grind =]
theorem spaceL1MonomialIsometry_refl {K : Type*} [NormedField K] {n : ℕ} :
    spaceL1MonomialIsometry (Equiv.refl (Fin n)) (fun _ : Fin n ↦ IsometryEquiv.refl K) =
      IsometryEquiv.refl (SpaceL1 n K) := by
  ext a i
  rfl

/-- `spaceL1MonomialIsometry σ τ` is a centred isometry (`ϕ 0 = 0`) if and only if every component
isometry `τ i` (`i : Fin n`) is a centred isometry (`τ i 0 = 0`). -/
@[grind =]
theorem isCentredIsometry_spaceL1MonomialIsometry_iff {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)) :
    IsCentredIsometry (spaceL1MonomialIsometry σ τ) ↔ ∀ i : Fin n, IsCentredIsometry (τ i) := by
  simp only [isCentredIsometry_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrArg (fun v : SpaceL1 n K ↦ v i) h
    simpa using hi
  · ext i
    simpa using h i

/-- For any normed field `K` and dimension `n ≥ 1`, choosing the non-centred translation isometries
`τ i = IsometryEquiv.addRight 1` yields a monomial bijective isometry on `SpaceL1 n K` that is not
centred (`ϕ 0 ≠ 0`). -/
theorem not_isCentredIsometry_spaceL1MonomialIsometry_addRight (K : Type*) [NormedField K]
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCentredIsometry
      (spaceL1MonomialIsometry (Equiv.refl (Fin n))
        (fun _ : Fin n ↦ IsometryEquiv.addRight (1 : K))) := by
  rw [isCentredIsometry_spaceL1MonomialIsometry_iff]
  intro h
  have h0 := h ⟨0, hn⟩
  rw [isCentredIsometry_iff] at h0
  change (0 : K) + 1 = 0 at h0
  rw [zero_add] at h0
  exact one_ne_zero h0

/-- Concrete `p`-adic specialization of `not_isCentredIsometry_spaceL1MonomialIsometry_addRight` on
`SpaceL1 n ℚ_[p]` (`n ≥ 1`). -/
theorem not_isCentredIsometry_spaceL1MonomialIsometry_addRight_padic (p : ℕ) [Fact p.Prime]
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCentredIsometry
      (spaceL1MonomialIsometry (Equiv.refl (Fin n))
        (fun _ : Fin n ↦ IsometryEquiv.addRight (1 : ℚ_[p]))) :=
  not_isCentredIsometry_spaceL1MonomialIsometry_addRight ℚ_[p] hn

/-- Injectivity of the monomial parametrization `(σ, τ) ↦ spaceL1MonomialIsometry σ τ`: both the
coordinate permutation `σ` and every component isometry `τ i` are uniquely determined by the
resulting map on `SpaceL1 n K`. -/
theorem spaceL1MonomialIsometry_inj {K : Type*} [NormedField K] {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {τ₁ τ₂ : Fin n → (K ≃ᵢ K)} :
    spaceL1MonomialIsometry σ₁ τ₁ = spaceL1MonomialIsometry σ₂ τ₂ ↔ σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hτ⟩ ↦ by rw [hσ, hτ]⟩
  have happ : ∀ (a : SpaceL1 n K) (i : Fin n), τ₁ i (a (σ₁ i)) = τ₂ i (a (σ₂ i)) := fun a i ↦
    congrArg (fun v : SpaceL1 n K ↦ v i) (congrArg (· a) h)
  have hσ : σ₁ = σ₂ := by
    ext i
    by_contra hne
    have hne' : σ₁ i ≠ σ₂ i := fun heq ↦ hne (congrArg Fin.val heq)
    have h0 := happ 0 i
    simp only [PiLp.zero_apply] at h0
    have h1 := happ (PiLp.single 1 (σ₁ i) (1 : K)) i
    simp only [PiLp.single_eq_same, PiLp.single_eq_of_ne' _ hne'] at h1
    rw [← h0] at h1
    exact one_ne_zero ((τ₁ i).injective h1)
  subst hσ
  refine ⟨rfl, ?_⟩
  ext i c
  simpa using happ (WithLp.toLp 1 (fun _ : Fin n ↦ c)) i

private theorem exists_axis_index_of_isCentredIsometry {K : Type*} [NormedField K]
    [IsUltrametricDist K] {n : ℕ} {ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K}
    (hϕ : IsCentredIsometry ϕ) :
    ∃ f : Fin n → Fin n,
      ∀ (k : Fin n) (a : K),
        ϕ (PiLp.single 1 k a) = PiLp.single 1 (f k) (ϕ (PiLp.single 1 k a) (f k)) := by
  classical
  have hcard_map : ∀ x : SpaceL1 n K,
      (Finset.univ.filter (fun j : Fin n ↦ (ϕ x) j ≠ 0)).card =
        (Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0)).card := by
    intro x
    have hnc := ncard_support_map_of_isCentredIsometry hϕ x
    have hs₁ : ((Finset.univ.filter (fun j : Fin n ↦ (ϕ x) j ≠ 0) : Finset (Fin n)) : Set (Fin n)) =
        {j : Fin n | (ϕ x) j ≠ 0} := by ext j; simp
    have hs₂ : ((Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0) : Finset (Fin n)) : Set (Fin n)) =
        {j : Fin n | x j ≠ 0} := by ext j; simp
    rw [← hs₁, ← hs₂, Set.ncard_coe_finset, Set.ncard_coe_finset] at hnc
    exact hnc
  have hsingle_supp : ∀ (k : Fin n) {a : K}, a ≠ 0 →
      ∃ j : Fin n, ϕ (PiLp.single 1 k a) j ≠ 0 ∧
        ϕ (PiLp.single 1 k a) = PiLp.single 1 j (ϕ (PiLp.single 1 k a) j) := by
    intro k a ha
    have hsupp_in :
        Finset.univ.filter (fun j : Fin n ↦ (PiLp.single 1 k a : SpaceL1 n K) j ≠ 0) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases eq_or_ne j k with rfl | hjk
      · simp [ha]
      · simp [hjk]
    have hcard₁ :
        (Finset.univ.filter (fun j : Fin n ↦ (ϕ (PiLp.single 1 k a)) j ≠ 0)).card = 1 := by
      rw [hcard_map, hsupp_in, Finset.card_singleton]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard₁
    have hj_mem : j ∈ Finset.univ.filter (fun m : Fin n ↦ (ϕ (PiLp.single 1 k a)) m ≠ 0) := by
      rw [hj]
      exact Finset.mem_singleton_self j
    have hj_ne : ϕ (PiLp.single 1 k a) j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_ne, ?_⟩
    ext m
    rcases eq_or_ne m j with rfl | hmj
    · simp
    · simp only [PiLp.single_eq_of_ne _ hmj]
      by_contra hm_ne
      have hm_mem : m ∈ Finset.univ.filter (fun r : Fin n ↦ (ϕ (PiLp.single 1 k a)) r ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩
      rw [hj, Finset.mem_singleton] at hm_mem
      exact hmj hm_mem
  have hex : ∀ k : Fin n, ∃ j : Fin n,
      ϕ (PiLp.single 1 k (1 : K)) j ≠ 0 ∧
        ϕ (PiLp.single 1 k (1 : K)) = PiLp.single 1 j (ϕ (PiLp.single 1 k (1 : K)) j) :=
    fun k ↦ hsingle_supp k one_ne_zero
  choose f hf_ne hf_eq using hex
  refine ⟨f, fun k a ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : (PiLp.single 1 k (0 : K) : SpaceL1 n K) = 0 := by simp
    rw [h0, hϕ.map_zero]
    exact ((PiLp.single_eq_zero_iff 1 (f k)).mpr rfl).symm
  · obtain ⟨j, hj_ne, hj_eq⟩ := hsingle_supp k ha
    suffices j = f k by
      subst this
      exact hj_eq
    by_contra hne
    change j ≠ f k at hne
    let u : SpaceL1 n K := PiLp.single 1 k (1 : K)
    let v : SpaceL1 n K := PiLp.single 1 k a
    have hdist : ‖u - v‖ = ‖ϕ u - ϕ v‖ := by
      simpa only [dist_eq_norm] using (ϕ.dist_eq u v).symm
    have huv_norm : ‖u - v‖ = ‖(1 : K) - a‖ := by
      rw [← PiLp.single_sub]
      simp
    have hϕuv_norm : ‖ϕ u - ϕ v‖ = ‖(1 : K)‖ + ‖a‖ := by
      have hu_norm : ‖ϕ u‖ = ‖(1 : K)‖ := by
        rw [hϕ.norm_map]
        simp [u]
      have hv_norm : ‖ϕ v‖ = ‖a‖ := by
        rw [hϕ.norm_map]
        simp [v]
      have hϕu_eq : ϕ u = PiLp.single 1 (f k) (ϕ u (f k)) := hf_eq k
      have hϕv_eq : ϕ v = PiLp.single 1 j (ϕ v j) := hj_eq
      have hsum : ‖ϕ u - ϕ v‖ = ‖ϕ u (f k)‖ + ‖ϕ v j‖ := by
        rw [hϕu_eq, hϕv_eq, PiLp.norm_eq_of_L1]
        have hsub : ({f k, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (Ne.symm hne)]
          simp [hne, Ne.symm hne]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [hm.1, hm.2]
      have hnu : ‖ϕ u‖ = ‖ϕ u (f k)‖ := by
        rw [hϕu_eq]
        simp
      have hnv : ‖ϕ v‖ = ‖ϕ v j‖ := by
        rw [hϕv_eq]
        simp
      linarith
    have hscalar : ‖(1 : K) - a‖ = ‖(1 : K)‖ + ‖a‖ := by linarith
    rcases (norm_sub_eq_add_norm_iff (1 : K) a).mp hscalar with h10 | ha0
    · exact one_ne_zero h10
    · exact ha ha0

private theorem exists_axis_perm_of_isCentredIsometry {K : Type*} [NormedField K]
    [IsUltrametricDist K] {n : ℕ} {ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K}
    (hϕ : IsCentredIsometry ϕ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ (i : Fin n) (a : K),
        ϕ (PiLp.single 1 (σ i) a) = PiLp.single 1 i (ϕ (PiLp.single 1 (σ i) a) i)) ∧
      (∀ (i : Fin n) (b : K),
        ϕ.symm (PiLp.single 1 i b) = PiLp.single 1 (σ i) (ϕ.symm (PiLp.single 1 i b) (σ i))) := by
  obtain ⟨f, hf⟩ := exists_axis_index_of_isCentredIsometry hϕ
  obtain ⟨g, hg⟩ := exists_axis_index_of_isCentredIsometry hϕ.symm
  have hgf : ∀ k : Fin n, g (f k) = k := by
    intro k
    have h1 := hf k (1 : K)
    let c := ϕ (PiLp.single 1 k (1 : K)) (f k)
    have h2 : PiLp.single 1 k (1 : K) = ϕ.symm (PiLp.single 1 (f k) c) := by
      rw [← h1, ϕ.symm_apply_apply]
    rw [hg (f k) c] at h2
    have hk := congrArg (fun v : SpaceL1 n K ↦ v k) h2
    simp only [PiLp.single_eq_same] at hk
    by_contra hne
    change g (f k) ≠ k at hne
    simp only [PiLp.single_eq_of_ne' _ hne] at hk
    exact one_ne_zero hk
  have hfg : ∀ i : Fin n, f (g i) = i := by
    intro i
    have h1 := hg i (1 : K)
    let d := ϕ.symm (PiLp.single 1 i (1 : K)) (g i)
    have h2 : PiLp.single 1 i (1 : K) = ϕ (PiLp.single 1 (g i) d) := by
      rw [← h1, ϕ.apply_symm_apply]
    rw [hf (g i) d] at h2
    have hi := congrArg (fun v : SpaceL1 n K ↦ v i) h2
    simp only [PiLp.single_eq_same] at hi
    by_contra hne
    change f (g i) ≠ i at hne
    simp only [PiLp.single_eq_of_ne' _ hne] at hi
    exact one_ne_zero hi
  let σ : Equiv.Perm (Fin n) :=
    { toFun := g
      invFun := f
      left_inv := hfg
      right_inv := hgf }
  refine ⟨σ, fun i a ↦ ?_, fun i b ↦ hg i b⟩
  have hEq := hf (σ i) a
  have hfi : f (σ i) = i := hfg i
  rwa [hfi] at hEq

/-- Over an ultrametric normed field `K`, every centred bijective isometry of `SpaceL1 n K`
permutes the coordinate axes: there exists a permutation `σ : Equiv.Perm (Fin n)` mapping the
`σ i`-th coordinate axis onto the `i`-th coordinate axis for every `i : Fin n`. -/
theorem spaceL1_axis_image_of_isCentredIsometry {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} {ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K} (hϕ : IsCentredIsometry ϕ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n,
        ϕ '' Set.range (PiLp.single 1 (σ i)) = Set.range (PiLp.single 1 i) := by
  obtain ⟨σ, hfσ, hgσ⟩ := exists_axis_perm_of_isCentredIsometry hϕ
  refine ⟨σ, fun i ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨ϕ (PiLp.single 1 (σ i) a) i, (hfσ i a).symm⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨ϕ.symm (PiLp.single 1 i b), ?_, ϕ.apply_symm_apply _⟩
    exact ⟨ϕ.symm (PiLp.single 1 i b) (σ i), (hgσ i b).symm⟩

/-- Characterization of centred bijective `ℓ^1` isometries of `SpaceL1 n K` over an ultrametric
normed field `K`: `ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K` is a centred isometry if and only if there exist
a coordinate permutation `σ : Equiv.Perm (Fin n)` and centred one-dimensional bijective isometries
`τ : Fin n → (K ≃ᵢ K)` such that `ϕ = spaceL1MonomialIsometry σ τ`. -/
theorem isCentredIsometry_spaceL1_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K) :
    IsCentredIsometry ϕ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)),
        (∀ i : Fin n, IsCentredIsometry (τ i)) ∧ ϕ = spaceL1MonomialIsometry σ τ := by
  refine ⟨fun hϕ ↦ ?_, ?_⟩
  · classical
    obtain ⟨σ, hfσ, hgσ⟩ := exists_axis_perm_of_isCentredIsometry hϕ
    let τ : Fin n → (K ≃ᵢ K) := fun i ↦
      { toFun := fun a ↦ ϕ (PiLp.single 1 (σ i) a) i
        invFun := fun b ↦ ϕ.symm (PiLp.single 1 i b) (σ i)
        left_inv := fun a ↦ by
          have hEq := (hfσ i a).symm
          have hback : ϕ.symm (PiLp.single 1 i (ϕ (PiLp.single 1 (σ i) a) i)) =
              PiLp.single 1 (σ i) a := by
            rw [hEq, ϕ.symm_apply_apply]
          simpa using congrArg (fun v : SpaceL1 n K ↦ v (σ i)) hback
        right_inv := fun b ↦ by
          have hEq := (hgσ i b).symm
          have hback : ϕ (PiLp.single 1 (σ i) (ϕ.symm (PiLp.single 1 i b) (σ i))) =
              PiLp.single 1 i b := by
            rw [hEq, ϕ.apply_symm_apply]
          simpa using congrArg (fun v : SpaceL1 n K ↦ v i) hback
        isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
          have hd := ϕ.dist_eq (PiLp.single 1 (σ i) a₁) (PiLp.single 1 (σ i) a₂)
          rw [hfσ i a₁, hfσ i a₂, dist_eq_norm, dist_eq_norm, ← PiLp.single_sub,
            ← PiLp.single_sub] at hd
          simpa [dist_eq_norm] using hd }
    have hτ_centred : ∀ i : Fin n, IsCentredIsometry (τ i) := by
      intro i
      rw [isCentredIsometry_iff]
      change ϕ (PiLp.single 1 (σ i) (0 : K)) i = 0
      have h0 : (PiLp.single 1 (σ i) (0 : K) : SpaceL1 n K) = 0 := by simp
      rw [h0, hϕ.map_zero]
      rfl
    refine ⟨σ, τ, hτ_centred, ?_⟩
    ext x i
    have hCoord_of_ne : ∀ r : Fin n, x (σ r) ≠ 0 → (ϕ x) r = τ r (x (σ r)) := by
      intro r hxr
      let z : SpaceL1 n K := PiLp.single 1 (σ r) (x (σ r))
      have hz_mem : ‖x‖ = ‖x - z‖ + ‖z‖ := by
        rw [spaceL1_norm_eq_norm_sub_add_norm_iff]
        intro j
        rcases eq_or_ne j (σ r) with rfl | hj
        · exact Or.inr (by simp [z])
        · exact Or.inl (by simp [z, hj])
      have hϕz_mem : ‖ϕ x‖ = ‖ϕ x - ϕ z‖ + ‖ϕ z‖ := by
        have hd := ϕ.dist_eq x z
        rw [dist_eq_norm, dist_eq_norm] at hd
        rw [hϕ.norm_map, hϕ.norm_map, hd]
        exact hz_mem
      have hϕz_eq : ϕ z = PiLp.single 1 r (τ r (x (σ r))) := hfσ r (x (σ r))
      have hcoord_or := (spaceL1_norm_eq_norm_sub_add_norm_iff (ϕ x) (ϕ z)).mp hϕz_mem r
      rw [hϕz_eq, PiLp.single_eq_same] at hcoord_or
      rcases hcoord_or with hzero | heq
      · exfalso
        have hτ0 : τ r (x (σ r)) = τ r 0 := hzero.trans (hτ_centred r).map_zero.symm
        exact hxr ((τ r).injective hτ0)
      · exact heq.symm
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ x (σ r) ≠ 0)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ (ϕ x) r ≠ 0)
    have hsub : S₁ ⊆ S₂ := by
      intro r hr
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hCoord_of_ne r hr]
      intro h0
      have hτ0 : τ r (x (σ r)) = τ r 0 := h0.trans (hτ_centred r).map_zero.symm
      exact hr ((τ r).injective hτ0)
    have hcard_S₁ : S₁.card = (Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0)).card := by
      have hmap : (Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0)).map σ.symm.toEmbedding = S₁ := by
        ext r
        simp [S₁]
      rw [← hmap, Finset.card_map]
    have hcard_S₂ : S₂.card = (Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0)).card := by
      have hnc := ncard_support_map_of_isCentredIsometry hϕ x
      have hs₂ : (S₂ : Set (Fin n)) = {j : Fin n | (ϕ x) j ≠ 0} := by ext j; simp [S₂]
      have hsx : ((Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0) : Finset (Fin n)) : Set (Fin n)) =
          {j : Fin n | x j ≠ 0} := by ext j; simp
      rw [← hs₂, ← hsx, Set.ncard_coe_finset, Set.ncard_coe_finset] at hnc
      exact hnc
    have hS_eq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_S₁, hcard_S₂])
    rw [spaceL1MonomialIsometry_apply_coord]
    rcases eq_or_ne (x (σ i)) 0 with hxi0 | hxi
    · have hi_not_S₁ : i ∉ S₁ := by simp [S₁, hxi0]
      have hi_not_S₂ : i ∉ S₂ := by rwa [← hS_eq]
      have hϕi0 : (ϕ x) i = 0 := by
        simpa [S₂] using hi_not_S₂
      rw [hϕi0, hxi0, (hτ_centred i).map_zero]
    · exact hCoord_of_ne i hxi
  · rintro ⟨σ, τ, hτ, rfl⟩
    exact (isCentredIsometry_spaceL1MonomialIsometry_iff σ τ).mpr hτ

/-- Function-level characterization of centred bijective distance-preserving self-maps of
`SpaceL1 n K` over an ultrametric normed field `K`. -/
theorem spaceL1_centred_bijective_isometry_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (f : SpaceL1 n K → SpaceL1 n K) :
    (Function.Bijective f ∧ Isometry f ∧ f 0 = 0) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)),
        (∀ i : Fin n, IsCentredIsometry (τ i)) ∧ f = ⇑(spaceL1MonomialIsometry σ τ) := by
  refine ⟨fun ⟨hbij, hiso, hf0⟩ ↦ ?_, ?_⟩
  · let ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K :=
      { Equiv.ofBijective f hbij with isometry_toFun := hiso }
    have hϕ : IsCentredIsometry ϕ := (isCentredIsometry_iff _).mpr hf0
    obtain ⟨σ, τ, hτ, hEq⟩ := (isCentredIsometry_spaceL1_iff ϕ).mp hϕ
    exact ⟨σ, τ, hτ, congrArg DFunLike.coe hEq⟩
  · rintro ⟨σ, τ, hτ, rfl⟩
    exact ⟨(spaceL1MonomialIsometry σ τ).bijective, (spaceL1MonomialIsometry σ τ).isometry,
      (isCentredIsometry_iff _).mp
        ((isCentredIsometry_spaceL1MonomialIsometry_iff σ τ).mpr hτ)⟩

/-- Every (not necessarily centred) bijective `ℓ^1` isometry `ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K` over
an ultrametric normed field `K` arises as `spaceL1MonomialIsometry σ τ` for some permutation
`σ : Equiv.Perm (Fin n)` and (possibly non-centred) one-dimensional bijective isometries
`τ : Fin n → (K ≃ᵢ K)`. -/
theorem spaceL1_isometryEquiv_eq_monomial {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K) :
    ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)), ϕ = spaceL1MonomialIsometry σ τ := by
  let c := ϕ 0
  let ψ : SpaceL1 n K ≃ᵢ SpaceL1 n K := ϕ.trans (IsometryEquiv.addRight (-c))
  have hψ : IsCentredIsometry ψ := by
    rw [isCentredIsometry_iff]
    change ϕ 0 + -c = 0
    exact add_neg_cancel c
  obtain ⟨σ, τ₀, _, hEq⟩ := (isCentredIsometry_spaceL1_iff ψ).mp hψ
  refine ⟨σ, fun i ↦ (τ₀ i).trans (IsometryEquiv.addLeft (c i)), ?_⟩
  ext x i
  have hx := congrArg (fun v : SpaceL1 n K ↦ v i) (congrArg (· x) hEq)
  change (ϕ x + -c) i = τ₀ i (x (σ i)) at hx
  rw [PiLp.add_apply, PiLp.neg_apply] at hx
  rw [spaceL1MonomialIsometry_apply_coord, IsometryEquiv.trans_apply]
  change (ϕ x) i = c i + τ₀ i (x (σ i))
  rw [← hx]
  abel

/-- Existence and uniqueness of the monomial representation `(σ, τ)` for every bijective `ℓ^1`
isometry `ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K` over an ultrametric normed field `K`. -/
theorem existsUnique_spaceL1MonomialIsometry {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K) :
    ∃! p : Equiv.Perm (Fin n) × (Fin n → (K ≃ᵢ K)), ϕ = spaceL1MonomialIsometry p.1 p.2 := by
  obtain ⟨σ, τ, hEq⟩ := spaceL1_isometryEquiv_eq_monomial ϕ
  refine ⟨(σ, τ), hEq, ?_⟩
  rintro ⟨σ', τ'⟩ hEq'
  obtain ⟨rfl, rfl⟩ := spaceL1MonomialIsometry_inj.mp (hEq'.symm.trans hEq)
  rfl

/-- Function-level characterization of all (not necessarily centred) bijective distance-preserving
self-maps of `SpaceL1 n K` over an ultrametric normed field `K`. -/
theorem spaceL1_bijective_isometry_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (f : SpaceL1 n K → SpaceL1 n K) :
    (Function.Bijective f ∧ Isometry f) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → (K ≃ᵢ K)), f = ⇑(spaceL1MonomialIsometry σ τ) := by
  refine ⟨fun ⟨hbij, hiso⟩ ↦ ?_, ?_⟩
  · let ϕ : SpaceL1 n K ≃ᵢ SpaceL1 n K :=
      { Equiv.ofBijective f hbij with isometry_toFun := hiso }
    obtain ⟨σ, τ, hEq⟩ := spaceL1_isometryEquiv_eq_monomial ϕ
    exact ⟨σ, τ, congrArg DFunLike.coe hEq⟩
  · rintro ⟨σ, τ, rfl⟩
    exact ⟨(spaceL1MonomialIsometry σ τ).bijective, (spaceL1MonomialIsometry σ τ).isometry⟩

/-- Concrete non-vacuous specialization to the `p`-adic `ℓ^1` space `SpaceL1 n ℚ_[p]` (`p` prime):
a bijective isometry `ϕ : SpaceL1 n ℚ_[p] ≃ᵢ SpaceL1 n ℚ_[p]` is centred if and only if it is
induced by a coordinate permutation `σ ∈ S_n` and centred `p`-adic isometries
`τ : Fin n → (ℚ_[p] ≃ᵢ ℚ_[p])`. -/
theorem padic_spaceL1_centred_isometry_iff (p : ℕ) [Fact p.Prime] (n : ℕ)
    (ϕ : SpaceL1 n ℚ_[p] ≃ᵢ SpaceL1 n ℚ_[p]) :
    IsCentredIsometry ϕ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → (ℚ_[p] ≃ᵢ ℚ_[p])),
        (∀ i : Fin n, IsCentredIsometry (τ i)) ∧ ϕ = spaceL1MonomialIsometry σ τ :=
  isCentredIsometry_spaceL1_iff ϕ

end Papers.arxiv_2108_12400
