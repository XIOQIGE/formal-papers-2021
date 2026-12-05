module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, José Navarro
   Garmendia, "Isometries of ultrametric normed spaces", arXiv:2108.00812,
   https://arxiv.org/abs/2108.00812. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2108_00812.Fractality

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Concrete Fractal Structure of $\mathrm{Iso}_0(\mathbb{Q}_3^2)$

This module formalizes Section 2, Example 2.4 of Cabello Sánchez and Navarro Garmendia
(`arXiv:2108.00812v1`) under standard Lean axioms, instantiating the fractal characterization
of ultrametric isometries from `Papers.arxiv-2108.00812.Fractality` on $X = \mathbb{Q}_3 \times
\mathbb{Q}_3$ with the supremum $3$-adic norm.

## Main declarations

* `Papers.arxiv_2108_00812.padicThree_norm_mul_zpow`,
  `Papers.arxiv_2108_00812.padicThree_norm_mem`,
  `Papers.arxiv_2108_00812.padicThreeSq_norm_mem`: discrete $3$-adic norm spectrum
  $\{0\} \cup \{3^n : n \in \mathbb{Z}\}$ on $\mathbb{Q}_3$ and $\mathbb{Q}_3^2$.
* `Papers.arxiv_2108_00812.padicThreeSq_ball_one_eq_closedBall`,
  `Papers.arxiv_2108_00812.padicThreeSq_quotientBall_eq_closedBall`,
  `Papers.arxiv_2108_00812.padicThreeSq_unitSphere_eq_iUnion_closedBall`: identity
  $B_X(x, 1) = B_X[x, 1/3]$ and decomposition of the unit sphere $S_X(1)$ into closed balls
  of radius $1/3$.
* `Papers.arxiv_2108_00812.padicThreeSq_sphereBallQuotientEquiv`,
  `Papers.arxiv_2108_00812.padicThreeSq_card_sphereBallQuotient`: canonical bijection between
  $S_X(1)/{\sim_1}$ and nonzero vectors of $(\mathbb{Z}/3\mathbb{Z})^2$, establishing $k = 8$.
* `Papers.arxiv_2108_00812.intEquivNat`,
  `Papers.arxiv_2108_00812.centeredIsometrySubgroup`,
  `Papers.arxiv_2108_00812.centeredSubsetIsometrySubgroup`,
  `Papers.arxiv_2108_00812.padicThreeSq_centeredIsoEquivIntPi`,
  `Papers.arxiv_2108_00812.padicThreeSq_closedUnitBallCenteredIsoEquivNatPi`,
  `Papers.arxiv_2108_00812.padicThreeSq_centeredIsoMulEquivClosedUnitBall`,
  `Papers.arxiv_2108_00812.padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall`,
  `Papers.arxiv_2108_00812.padicThreeSq_closedUnitBallCenteredIsoMulEquivClosedThirdBall`,
  `Papers.arxiv_2108_00812.padicThreeSq_centeredIsoMulEquivClosedThirdBall`: explicit group
  isomorphisms identifying the centred autoisometries of $\mathbb{Q}_3^2$, $B_X[0, 1]$, and
  $B_X[0, 1/3]$.

## Source correspondence

* Section 2, Example 2.4 (`` & ``): all declarations in this
  module formalize the concrete fractal structure of $\mathrm{Iso}_0(\mathbb{Q}_3^2)$.

## Implementation notes

* In Section 2, Example 2.4 (line 322 of `NAIsometries.tex`), the illustrative formula for a
  bijection $\mathbb{Z} \to \mathbb{N} \cup \{0\}$ has a minor typographical sign slip
  ($-n \mapsto -2n - 1$ rather than $-n \mapsto 2n - 1$ for positive $n$); `intEquivNat` uses
  $-n \mapsto 2n - 1$ so negative integers map onto odd positive natural numbers.

## Formalization Notes

None.
-/

public section

open Function Set

namespace Papers.arxiv_2108_00812

/-! ### Section 2, Example 2.4: Concrete fractal description of $\mathrm{Iso}_0(\mathbb{Q}_3^2)$ -/

private theorem padicThree_norm_three : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 3)

private theorem padicThree_norm_zpow (n : ℤ) : ‖(3 : ℚ_[3]) ^ n‖ = (3 : ℝ) ^ (-n) := by
  rw [norm_zpow, padicThree_norm_three, inv_zpow, ← zpow_neg]

/-- On `ℚ_[3]`, any rational element of the form `3^n * (a / b)` with `a, b` coprime to `3` has
`3`-adic norm `3^(-n)`. -/
theorem padicThree_norm_mul_zpow {a b : ℤ} (ha : IsCoprime a 3) (hb : IsCoprime b 3) (n : ℤ) :
    ‖(3 : ℚ_[3]) ^ n * ((a : ℚ_[3]) / (b : ℚ_[3]))‖ = (3 : ℝ) ^ (-n) := by
  rw [norm_mul, padicThree_norm_zpow, norm_div, Padic.norm_intCast_eq_one_iff.mpr ha,
    Padic.norm_intCast_eq_one_iff.mpr hb, div_one, mul_one]

/-- Every element of `ℚ_[3]` is either `0` or has norm `3^n` for some integer `n : ℤ`. -/
theorem padicThree_norm_mem (q : ℚ_[3]) : q = 0 ∨ ∃ n : ℤ, ‖q‖ = (3 : ℝ) ^ n := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · obtain ⟨m, hm⟩ := Padic.padicNormE.image hq
    exact Or.inr ⟨-m, by rw [hm]; push_cast; rfl⟩

/-- Under the supremum norm `‖(λ, μ)‖ = max ‖λ‖ ‖μ‖`, the norm on `ℚ_[3] × ℚ_[3]` takes values
exclusively in `{0} ∪ {3^n : n ∈ ℤ}`. -/
theorem padicThreeSq_norm_mem (x : ℚ_[3] × ℚ_[3]) :
    x = 0 ∨ ∃ n : ℤ, ‖x‖ = (3 : ℝ) ^ n := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Prod.norm_def] at hpos ⊢
    rcases le_total ‖x.1‖ ‖x.2‖ with hle | hle
    · rw [max_eq_right hle] at hpos ⊢
      exact (padicThree_norm_mem x.2).resolve_left (norm_ne_zero_iff.mp hpos.ne')
    · rw [max_eq_left hle] at hpos ⊢
      exact (padicThree_norm_mem x.1).resolve_left (norm_ne_zero_iff.mp hpos.ne')

/-- On `ℚ_[3] × ℚ_[3]`, strict inequality `‖y‖ < 1` is equivalent to `‖y‖ ≤ 1 / 3`. -/
theorem padicThreeSq_norm_lt_one_iff_le_one_third {y : ℚ_[3] × ℚ_[3]} :
    ‖y‖ < 1 ↔ ‖y‖ ≤ 1 / 3 := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith⟩
  rcases padicThreeSq_norm_mem y with rfl | ⟨n, hn⟩
  · norm_num
  · rw [hn] at hlt ⊢
    have hlt0 : (3 : ℝ) ^ n < (3 : ℝ) ^ (0 : ℤ) := by simpa using hlt
    have hn1 : n ≤ -1 := Int.le_sub_one_of_lt
      ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hlt0)
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn1).trans_eq (by norm_num)

/-- Every open ball of radius `1` in `ℚ_[3] × ℚ_[3]` coincides with the closed ball of radius
`1 / 3` with the same centre: `B_X(x, 1) = B_X[x, 1/3]`. -/
theorem padicThreeSq_ball_one_eq_closedBall (x : ℚ_[3] × ℚ_[3]) :
    Metric.ball x 1 = Metric.closedBall x (1 / 3) := by
  ext y
  simp only [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm,
    padicThreeSq_norm_lt_one_iff_le_one_third]

/-- For every equivalence class `q` in `S_X(1) / ~_1` on `ℚ_[3] × ℚ_[3]`, the open ball
`quotientBall one_pos q` equals `Metric.closedBall (q.out : ℚ_[3] × ℚ_[3]) (1 / 3)`. -/
theorem padicThreeSq_quotientBall_eq_closedBall
    (q : SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos) :
    quotientBall one_pos q =
      Metric.closedBall ((Quotient.out q : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) : ℚ_[3] × ℚ_[3])
        (1 / 3) := by
  conv_lhs => rw [← Quotient.out_eq q]
  rw [quotientBall_mk, padicThreeSq_ball_one_eq_closedBall]

/-- Decomposition of the unit sphere of `ℚ_[3] × ℚ_[3]` as a disjoint union of closed balls of
radius `1 / 3` indexed by `S_X(1) / ~_1`. -/
theorem padicThreeSq_unitSphere_eq_iUnion_closedBall :
    (⋃ q : SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos,
        Metric.closedBall
          ((Quotient.out q : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) : ℚ_[3] × ℚ_[3]) (1 / 3)) =
      Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ∧
    Pairwise (Disjoint on fun q : SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos ↦
      Metric.closedBall
        ((Quotient.out q : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) : ℚ_[3] × ℚ_[3]) (1 / 3)) := by
  have hfun :
      (fun q : SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos ↦
        Metric.closedBall
          ((Quotient.out q : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) : ℚ_[3] × ℚ_[3]) (1 / 3)) =
        quotientBall (X := ℚ_[3] × ℚ_[3]) one_pos :=
    funext fun q ↦ (padicThreeSq_quotientBall_eq_closedBall q).symm
  rw [hfun]
  exact ⟨iUnion_quotientBall_eq_sphere one_pos, pairwise_disjoint_quotientBall one_pos⟩

private theorem padicInt_toZMod_eq_zero_iff_norm_lt_one (z : ℤ_[3]) :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]

private noncomputable def padicThreeSqSphereToZMod
    (x : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) : {p : ZMod 3 × ZMod 3 // p ≠ 0} :=
  have hx_norm : max ‖(x : ℚ_[3] × ℚ_[3]).1‖ ‖(x : ℚ_[3] × ℚ_[3]).2‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm, Prod.norm_def] using x.2
  let z₁ : ℤ_[3] := Padic.lift (x : ℚ_[3] × ℚ_[3]).1 ((le_max_left _ _).trans hx_norm.le)
  let z₂ : ℤ_[3] := Padic.lift (x : ℚ_[3] × ℚ_[3]).2 ((le_max_right _ _).trans hx_norm.le)
  ⟨(PadicInt.toZMod z₁, PadicInt.toZMod z₂), fun hzero ↦ by
    have hz1 : ‖(x : ℚ_[3] × ℚ_[3]).1‖ < 1 :=
      (padicInt_toZMod_eq_zero_iff_norm_lt_one z₁).mp (congr_arg Prod.fst hzero)
    have hz2 : ‖(x : ℚ_[3] × ℚ_[3]).2‖ < 1 :=
      (padicInt_toZMod_eq_zero_iff_norm_lt_one z₂).mp (congr_arg Prod.snd hzero)
    exact (max_lt hz1 hz2).ne hx_norm⟩

private noncomputable def zmodToPadicThreeSqSphere
    (p : {p : ZMod 3 × ZMod 3 // p ≠ 0}) : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
  ⟨((p.1.1.val : ℚ_[3]), (p.1.2.val : ℚ_[3])), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def]
    have hle : ∀ c : ZMod 3, ‖(c.val : ℚ_[3])‖ ≤ 1 := fun c ↦ by
      simpa using Padic.norm_int_le_one (p := 3) (c.val : ℤ)
    have h1 : ∀ {c : ZMod 3}, c ≠ 0 → ‖(c.val : ℚ_[3])‖ = 1 := fun {c} hc ↦ by
      have hval_ne : c.val ≠ 0 := fun h0 ↦ hc ((ZMod.val_eq_zero c).mp h0)
      have hval_lt : c.val < 3 := c.val_lt
      rw [Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (by omega)
    by_cases hp1 : p.1.1 = 0
    · rw [h1 (fun hp2 ↦ p.2 (Prod.ext hp1 hp2)), max_eq_right (hle p.1.1)]
    · rw [h1 hp1, max_eq_left (hle p.1.2)]⟩

/-- Canonical equivalence between the unit-sphere ball quotient `S_X(1) / ~_1` of `ℚ_[3] × ℚ_[3]`
and the eight nonzero vectors of `(ℤ / 3ℤ)²`. -/
noncomputable def padicThreeSq_sphereBallQuotientEquiv :
    SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos ≃ {p : ZMod 3 × ZMod 3 // p ≠ 0} where
  toFun := Quotient.lift padicThreeSqSphereToZMod fun x y hxy ↦ by
    have hlt : max ‖(y : ℚ_[3] × ℚ_[3]).1 - (x : ℚ_[3] × ℚ_[3]).1‖
        ‖(y : ℚ_[3] × ℚ_[3]).2 - (x : ℚ_[3] × ℚ_[3]).2‖ < 1 := by
      simpa only [sphereBallSetoid_rel, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        using (sphereBallSetoid_rel one_pos).mp hxy
    have hfst : ∀ (a b : ℚ_[3]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1), ‖b - a‖ < 1 →
        PadicInt.toZMod (Padic.lift a ha) = PadicInt.toZMod (Padic.lift b hb) := by
      intro a b ha hb hba
      rw [← sub_eq_zero, ← map_sub PadicInt.toZMod, padicInt_toZMod_eq_zero_iff_norm_lt_one,
        PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_lift, PadicInt.coe_lift, norm_sub_rev]
      exact hba
    exact Subtype.ext <| Prod.ext
      (hfst _ _ _ _ ((le_max_left _ _).trans_lt hlt))
      (hfst _ _ _ _ ((le_max_right _ _).trans_lt hlt))
  invFun p := ⟦zmodToPadicThreeSqSphere p⟧
  left_inv q := Quotient.inductionOn q fun x ↦ by
    rw [Quotient.lift_mk, sphereBallQuotient_mk_eq_iff, Prod.norm_def]
    have hx_norm : max ‖(x : ℚ_[3] × ℚ_[3]).1‖ ‖(x : ℚ_[3] × ℚ_[3]).2‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm, Prod.norm_def] using x.2
    let z₁ : ℤ_[3] := Padic.lift (x : ℚ_[3] × ℚ_[3]).1 ((le_max_left _ _).trans hx_norm.le)
    let z₂ : ℤ_[3] := Padic.lift (x : ℚ_[3] × ℚ_[3]).2 ((le_max_right _ _).trans hx_norm.le)
    have hcoord : ∀ z : ℤ_[3], ‖(z : ℚ_[3]) - ((PadicInt.toZMod z).val : ℚ_[3])‖ < 1 := fun z ↦ by
      rw [PadicInt.val_toZMod_eq_zmodRepr]
      exact z.norm_sub_zmodRepr_lt_one
    change max ‖(x : ℚ_[3] × ℚ_[3]).1 - ((PadicInt.toZMod z₁).val : ℚ_[3])‖
      ‖(x : ℚ_[3] × ℚ_[3]).2 - ((PadicInt.toZMod z₂).val : ℚ_[3])‖ < 1
    exact max_lt (hcoord z₁) (hcoord z₂)
  right_inv p := by
    have hval : ∀ c : ZMod 3, (hc : ‖(c.val : ℚ_[3])‖ ≤ 1) →
        PadicInt.toZMod (Padic.lift (c.val : ℚ_[3]) hc) = c := fun c hc ↦ by
      have heq : Padic.lift (c.val : ℚ_[3]) hc = (c.val : ℤ_[3]) := Subtype.ext rfl
      rw [heq, map_natCast, ZMod.natCast_zmod_val]
    exact Subtype.ext <| Prod.ext (hval _ _) (hval _ _)

/-- The quotient `S_X(1) / ~_1` on `ℚ_[3] × ℚ_[3]` is finite. -/
instance instFinitePadicThreeSqSphereBallQuotient :
    Finite (SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos) :=
  Finite.of_equiv _ padicThreeSq_sphereBallQuotientEquiv.symm

/-- The unit sphere of `ℚ_[3] × ℚ_[3]` partitions into `k = 8` open balls of radius `1`
(equivalently closed balls of radius `1 / 3`). -/
theorem padicThreeSq_card_sphereBallQuotient :
    Nat.card (SphereBallQuotient (ℚ_[3] × ℚ_[3]) 1 one_pos) = 8 := by
  rw [Nat.card_congr padicThreeSq_sphereBallQuotientEquiv, Nat.card_eq_fintype_card]
  decide

/-- Explicit bijection `ℤ ≃ ℕ` sending `0 ↦ 0`, `n ↦ 2 * n` for `n ≥ 0`, and `-n ↦ 2 * n - 1`
for `n > 0`. -/
def intEquivNat : ℤ ≃ ℕ where
  toFun
    | Int.ofNat n => 2 * n
    | Int.negSucc k => 2 * k + 1
  invFun m :=
    if m % 2 = 0 then (m / 2 : ℕ) else Int.negSucc (m / 2)
  left_inv z := by
    cases z with
    | ofNat n =>
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      dsimp only; rw [ite_eq_left hmod, hdiv]; rfl
    | negSucc k =>
      have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      dsimp only; rw [ite_eq_right hmod, hdiv]
  right_inv m := by
    by_cases hm : m % 2 = 0
    · dsimp only; rw [ite_eq_left hm]; change 2 * (m / 2) = m; omega
    · dsimp only; rw [ite_eq_right hm]; change 2 * (m / 2) + 1 = m; omega

@[simp]
theorem intEquivNat_zero : intEquivNat 0 = 0 := by rfl

@[simp]
theorem intEquivNat_natCast (n : ℕ) : intEquivNat (n : ℤ) = 2 * n := by rfl

@[simp]
theorem intEquivNat_neg_natCast {n : ℕ} (hn : 0 < n) :
    intEquivNat (-(n : ℤ)) = 2 * n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change 2 * k + 1 = 2 * (k + 1) - 1
  omega

/-- Subgroup of centred autoisometries `{e : X ≃ᵢ X | e 0 = 0}` of a normed additive group. -/
def centeredIsometrySubgroup (X : Type*) [NormedAddCommGroup X] : Subgroup (X ≃ᵢ X) where
  carrier := {e : X ≃ᵢ X | e 0 = 0}
  one_mem' := rfl
  mul_mem' {e₁ e₂} he₁ he₂ := by change e₁ (e₂ 0) = 0; rw [he₂, he₁]
  inv_mem' {e} he := by change e.symm 0 = 0; rw [IsometryEquiv.symm_apply_eq, he]

@[simp]
theorem mem_centeredIsometrySubgroup {X : Type*} [NormedAddCommGroup X] {e : X ≃ᵢ X} :
    e ∈ centeredIsometrySubgroup X ↔ e 0 = 0 := by rfl

/-- Subgroup of centred autoisometries `{e : A ≃ᵢ A | (e ⟨0, h0⟩ : X) = 0}` of a subset `A`
containing the origin. -/
def centeredSubsetIsometrySubgroup {X : Type*} [NormedAddCommGroup X] (A : Set X)
    (h0 : (0 : X) ∈ A) : Subgroup (A ≃ᵢ A) where
  carrier := {e : A ≃ᵢ A | (e ⟨0, h0⟩ : X) = 0}
  one_mem' := rfl
  mul_mem' {e₁ e₂} he₁ he₂ := by
    change (e₁ (e₂ ⟨0, h0⟩) : X) = 0
    have hpt : e₂ ⟨0, h0⟩ = ⟨0, h0⟩ := Subtype.ext he₂
    rw [hpt, he₁]
  inv_mem' {e} he := by
    change (e.symm ⟨0, h0⟩ : X) = 0
    have h0' : e ⟨0, h0⟩ = ⟨0, h0⟩ := Subtype.ext he
    exact congr_arg Subtype.val ((IsometryEquiv.symm_apply_eq e).mpr h0'.symm)

@[simp]
theorem mem_centeredSubsetIsometrySubgroup {X : Type*} [NormedAddCommGroup X] {A : Set X}
    {h0 : (0 : X) ∈ A} {e : A ≃ᵢ A} :
    e ∈ centeredSubsetIsometrySubgroup A h0 ↔ (e ⟨0, h0⟩ : X) = 0 := Iff.rfl

private def smulSubsetIsoConj {K X : Type*} [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] {c : K} (hc : c ≠ 0) {A B : Set X}
    (hAB : Set.MapsTo (c • ·) A B) (hBA : Set.MapsTo (c⁻¹ • ·) B A) :
    (A ≃ᵢ A) ≃* (B ≃ᵢ B) where
  toFun e :=
    { toFun := fun b ↦ ⟨c • (e ⟨c⁻¹ • (b : X), hBA b.2⟩ : X), hAB (e _).2⟩
      invFun := fun b ↦ ⟨c • (e.symm ⟨c⁻¹ • (b : X), hBA b.2⟩ : X), hAB (e.symm _).2⟩
      left_inv := fun b ↦ Subtype.ext <| by
        change c • (e.symm ⟨c⁻¹ • (c • (e ⟨c⁻¹ • (b : X), hBA b.2⟩ : X)), _⟩ : X) = (b : X)
        have h1 : (⟨c⁻¹ • (c • (e ⟨c⁻¹ • (b : X), hBA b.2⟩ : X)),
            hBA (hAB (e ⟨c⁻¹ • (b : X), hBA b.2⟩).2)⟩ : A) =
            e ⟨c⁻¹ • (b : X), hBA b.2⟩ := Subtype.ext (inv_smul_smul₀ hc _)
        rw [h1, e.symm_apply_apply, smul_inv_smul₀ hc]
      right_inv := fun b ↦ Subtype.ext <| by
        change c • (e ⟨c⁻¹ • (c • (e.symm ⟨c⁻¹ • (b : X), hBA b.2⟩ : X)), _⟩ : X) = (b : X)
        have h1 : (⟨c⁻¹ • (c • (e.symm ⟨c⁻¹ • (b : X), hBA b.2⟩ : X)),
            hBA (hAB (e.symm ⟨c⁻¹ • (b : X), hBA b.2⟩).2)⟩ : A) =
            e.symm ⟨c⁻¹ • (b : X), hBA b.2⟩ := Subtype.ext (inv_smul_smul₀ hc _)
        rw [h1, e.apply_symm_apply, smul_inv_smul₀ hc]
      isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun x y ↦ by
        dsimp only
        rw [← smul_sub, norm_smul, isometry_subtype_iff_norm_sub.mp e.isometry _ _,
          ← smul_sub, norm_smul, norm_inv, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] }
  invFun e :=
    { toFun := fun a ↦ ⟨c⁻¹ • (e ⟨c • (a : X), hAB a.2⟩ : X), hBA (e _).2⟩
      invFun := fun a ↦ ⟨c⁻¹ • (e.symm ⟨c • (a : X), hAB a.2⟩ : X), hBA (e.symm _).2⟩
      left_inv := fun a ↦ Subtype.ext <| by
        change c⁻¹ • (e.symm ⟨c • (c⁻¹ • (e ⟨c • (a : X), hAB a.2⟩ : X)), _⟩ : X) = (a : X)
        have h1 : (⟨c • (c⁻¹ • (e ⟨c • (a : X), hAB a.2⟩ : X)),
            hAB (hBA (e ⟨c • (a : X), hAB a.2⟩).2)⟩ : B) =
            e ⟨c • (a : X), hAB a.2⟩ := Subtype.ext (smul_inv_smul₀ hc _)
        rw [h1, e.symm_apply_apply, inv_smul_smul₀ hc]
      right_inv := fun a ↦ Subtype.ext <| by
        change c⁻¹ • (e ⟨c • (c⁻¹ • (e.symm ⟨c • (a : X), hAB a.2⟩ : X)), _⟩ : X) = (a : X)
        have h1 : (⟨c • (c⁻¹ • (e.symm ⟨c • (a : X), hAB a.2⟩ : X)),
            hAB (hBA (e.symm ⟨c • (a : X), hAB a.2⟩).2)⟩ : B) =
            e.symm ⟨c • (a : X), hAB a.2⟩ := Subtype.ext (smul_inv_smul₀ hc _)
        rw [h1, e.apply_symm_apply, inv_smul_smul₀ hc]
      isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun x y ↦ by
        dsimp only
        rw [← smul_sub, norm_smul, norm_inv, isometry_subtype_iff_norm_sub.mp e.isometry _ _,
          ← smul_sub, norm_smul, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] }
  left_inv e := IsometryEquiv.ext fun a ↦ Subtype.ext <| by
    change c⁻¹ • (c • (e ⟨c⁻¹ • (c • (a : X)), _⟩ : X)) = (e a : X)
    have h1 : (⟨c⁻¹ • (c • (a : X)), hBA (hAB a.2)⟩ : A) = a := Subtype.ext (inv_smul_smul₀ hc _)
    rw [h1, inv_smul_smul₀ hc]
  right_inv e := IsometryEquiv.ext fun b ↦ Subtype.ext <| by
    change c • (c⁻¹ • (e ⟨c • (c⁻¹ • (b : X)), _⟩ : X)) = (e b : X)
    have h1 : (⟨c • (c⁻¹ • (b : X)), hAB (hBA b.2)⟩ : B) = b := Subtype.ext (smul_inv_smul₀ hc _)
    rw [h1, smul_inv_smul₀ hc]
  map_mul' e₁ e₂ := IsometryEquiv.ext fun b ↦ Subtype.ext <| by
    change c • (e₁ (e₂ ⟨c⁻¹ • (b : X), hBA b.2⟩) : X) =
      c • (e₁ ⟨c⁻¹ • (c • (e₂ ⟨c⁻¹ • (b : X), hBA b.2⟩ : X)), _⟩ : X)
    have h1 : (⟨c⁻¹ • (c • (e₂ ⟨c⁻¹ • (b : X), hBA b.2⟩ : X)),
        hBA (hAB (e₂ ⟨c⁻¹ • (b : X), hBA b.2⟩).2)⟩ : A) =
        e₂ ⟨c⁻¹ • (b : X), hBA b.2⟩ := Subtype.ext (inv_smul_smul₀ hc _)
    rw [h1]

private theorem padicThree_smul_norm (n : ℤ) (x : ℚ_[3] × ℚ_[3]) :
    ‖((3 : ℚ_[3]) ^ n) • x‖ = (3 : ℝ) ^ (-n) * ‖x‖ := by
  rw [norm_smul, padicThree_norm_zpow]

private theorem mapsTo_padicThreeSq_sphere_scale (n : ℤ) :
    Set.MapsTo (((3 : ℚ_[3]) ^ (-n)) • ·) (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1)
      (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) ((3 : ℝ) ^ n)) := fun x hx ↦ by
  rw [mem_sphere_zero_iff_norm, padicThree_smul_norm, neg_neg,
    mem_sphere_zero_iff_norm.mp hx, mul_one]

private theorem mapsTo_padicThreeSq_sphere_unscale (n : ℤ) :
    Set.MapsTo ((((3 : ℚ_[3]) ^ (-n))⁻¹) • ·) (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) ((3 : ℝ) ^ n))
      (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) := fun x hx ↦ by
  rw [zpow_neg, inv_inv, mem_sphere_zero_iff_norm, padicThree_smul_norm,
    mem_sphere_zero_iff_norm.mp hx, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    neg_add_cancel, zpow_zero]

private noncomputable def padicThreeSqScaleSphere (n : ℤ) :
    (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) ≃*
      (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) ((3 : ℝ) ^ n) ≃ᵢ
        Metric.sphere (0 : ℚ_[3] × ℚ_[3]) ((3 : ℝ) ^ n)) :=
  smulSubsetIsoConj (zpow_ne_zero (-n) (by norm_num : (3 : ℚ_[3]) ≠ 0))
    (mapsTo_padicThreeSq_sphere_scale n) (mapsTo_padicThreeSq_sphere_unscale n)

private noncomputable def padicThreeSqGlueFromInt
    (α : ℤ → (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1)) :
    centeredIsometrySubgroup (ℚ_[3] × ℚ_[3]) :=
  ⟨glueGlobalSphereIsometries fun r' _ ↦
    let _ := Classical.propDecidable
    if h : ∃ n : ℤ, r' = (3 : ℝ) ^ n then
      (Classical.choose_spec h) ▸ padicThreeSqScaleSphere (Classical.choose h)
        (α (Classical.choose h))
    else IsometryEquiv.refl _,
    glueGlobalSphereIsometries_zero _⟩

private theorem cast_sphere_iso_apply {X : Type*} [NormedAddCommGroup X] {r₁ r₂ : ℝ}
    (h : r₁ = r₂) (e : Metric.sphere (0 : X) r₂ ≃ᵢ Metric.sphere (0 : X) r₂)
    (x : X) (hx₁ : x ∈ Metric.sphere (0 : X) r₁) (hx₂ : x ∈ Metric.sphere (0 : X) r₂) :
    ((h ▸ e) ⟨x, hx₁⟩ : X) = (e ⟨x, hx₂⟩ : X) := by
  subst h; rfl

private theorem scale_sphere_apply_eq {m n : ℤ} (h : m = n)
    (α : ℤ → (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1))
    (s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) :
    ((3 : ℚ_[3]) ^ (-m)) • (α m s : ℚ_[3] × ℚ_[3]) =
      ((3 : ℚ_[3]) ^ (-n)) • (α n s : ℚ_[3] × ℚ_[3]) := by
  subst h; rfl

private theorem padicThreeSqGlueFromInt_apply_pow
    (α : ℤ → (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1))
    (n : ℤ) (s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) :
    (padicThreeSqGlueFromInt α).1 (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3])) =
      ((3 : ℚ_[3]) ^ (-n)) • (α n s : ℚ_[3] × ℚ_[3]) := by
  have hrpos : 0 < (3 : ℝ) ^ n := zpow_pos (by norm_num : (0 : ℝ) < 3) n
  have hs_mem : ((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3]) ∈
      Metric.sphere (0 : ℚ_[3] × ℚ_[3]) ((3 : ℝ) ^ n) :=
    mapsTo_padicThreeSq_sphere_scale n s.2
  change glueGlobalSphereIsometries _ (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3])) = _
  rw [glueGlobalSphereIsometries_of_mem_sphere _ hrpos hs_mem]
  have hex : ∃ m : ℤ, (3 : ℝ) ^ n = (3 : ℝ) ^ m := ⟨n, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hchoose : Classical.choose hex = n :=
    zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hspec.symm
  rw [cast_sphere_iso_apply hspec _ _ hs_mem (hspec ▸ hs_mem)]
  have hmem1 : (((3 : ℚ_[3]) ^ (-Classical.choose hex))⁻¹) •
      (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3])) ∈ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
    mapsTo_padicThreeSq_sphere_unscale (Classical.choose hex) (hspec ▸ hs_mem)
  have harg :
      (⟨(((3 : ℚ_[3]) ^ (-Classical.choose hex))⁻¹) •
          (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3])), hmem1⟩ :
        Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1) = s := by
    apply Subtype.ext
    change (((3 : ℚ_[3]) ^ (-Classical.choose hex))⁻¹) •
        (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3])) = (s : ℚ_[3] × ℚ_[3])
    rw [hchoose, inv_smul_smul₀ (zpow_ne_zero (-n) (by norm_num : (3 : ℚ_[3]) ≠ 0))]
  change ((3 : ℚ_[3]) ^ (-Classical.choose hex)) •
      (α (Classical.choose hex) ⟨(((3 : ℚ_[3]) ^ (-Classical.choose hex))⁻¹) •
        (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3])), hmem1⟩ : ℚ_[3] × ℚ_[3]) = _
  rw [harg]
  exact scale_sphere_apply_eq hchoose α s

private def restrictCenteredSubsetToSphere {X : Type*} [NormedAddCommGroup X] {A : Set X}
    {h0 : (0 : X) ∈ A} (f : centeredSubsetIsometrySubgroup A h0) {r : ℝ}
    (hsub : Metric.sphere (0 : X) r ⊆ A) :
    Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r where
  toFun s := ⟨(f.1 ⟨(s : X), hsub s.2⟩ : X), by
    have hn := isometry_subtype_iff_norm_sub.mp f.1.isometry ⟨0, h0⟩ ⟨(s : X), hsub s.2⟩
    rw [mem_centeredSubsetIsometrySubgroup.mp f.2, sub_zero, sub_zero] at hn
    rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp s.2]⟩
  invFun s := ⟨(f.1.symm ⟨(s : X), hsub s.2⟩ : X), by
    have hn := isometry_subtype_iff_norm_sub.mp f.1.symm.isometry ⟨0, h0⟩ ⟨(s : X), hsub s.2⟩
    have h0' : (f.1.symm ⟨0, h0⟩ : X) = 0 :=
      mem_centeredSubsetIsometrySubgroup.mp (Subgroup.inv_mem _ f.2)
    rw [h0', sub_zero, sub_zero] at hn
    rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp s.2]⟩
  left_inv s := Subtype.ext <| by
    let p : A := ⟨(s : X), hsub s.2⟩
    have hp : (f.1 p : X) ∈ Metric.sphere (0 : X) r := by
      have hn := isometry_subtype_iff_norm_sub.mp f.1.isometry ⟨0, h0⟩ p
      rw [mem_centeredSubsetIsometrySubgroup.mp f.2, sub_zero, sub_zero] at hn
      rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp s.2]
    have h1 : (⟨(f.1 p : X), hsub hp⟩ : A) = f.1 p := Subtype.ext rfl
    change (f.1.symm ⟨(f.1 p : X), hsub hp⟩ : X) = (s : X)
    rw [h1, f.1.symm_apply_apply]
  right_inv s := Subtype.ext <| by
    let p : A := ⟨(s : X), hsub s.2⟩
    have hp : (f.1.symm p : X) ∈ Metric.sphere (0 : X) r := by
      have hn := isometry_subtype_iff_norm_sub.mp f.1.symm.isometry ⟨0, h0⟩ p
      have h0' : (f.1.symm ⟨0, h0⟩ : X) = 0 :=
        mem_centeredSubsetIsometrySubgroup.mp (Subgroup.inv_mem _ f.2)
      rw [h0', sub_zero, sub_zero] at hn
      rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp s.2]
    have h1 : (⟨(f.1.symm p : X), hsub hp⟩ : A) = f.1.symm p := Subtype.ext rfl
    change (f.1 ⟨(f.1.symm p : X), hsub hp⟩ : X) = (s : X)
    rw [h1, f.1.apply_symm_apply]
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦
    isometry_subtype_iff_norm_sub.mp f.1.isometry ⟨(a : X), hsub a.2⟩ ⟨(b : X), hsub b.2⟩

private def restrictGlobalCenteredToSphere {X : Type*} [NormedAddCommGroup X]
    (f : centeredIsometrySubgroup X) (r : ℝ) :
    Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r where
  toFun s := ⟨f.1 (s : X), by
    have hn := isometry_iff_norm_sub.mp f.1.isometry 0 (s : X)
    rw [mem_centeredIsometrySubgroup.mp f.2, sub_zero, sub_zero] at hn
    rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp s.2]⟩
  invFun s := ⟨f.1.symm (s : X), by
    have hn := isometry_iff_norm_sub.mp f.1.symm.isometry 0 (s : X)
    have h0 : f.1.symm 0 = 0 := mem_centeredIsometrySubgroup.mp (Subgroup.inv_mem _ f.2)
    rw [h0, sub_zero, sub_zero] at hn
    rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp s.2]⟩
  left_inv s := Subtype.ext (f.1.symm_apply_apply (s : X))
  right_inv s := Subtype.ext (f.1.apply_symm_apply (s : X))
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦
    isometry_iff_norm_sub.mp f.1.isometry (a : X) (b : X)

/-- Group isomorphism between the centred autoisometry group of `ℚ_[3] × ℚ_[3]` and the `ℤ`-indexed
product of unit-sphere autoisometry groups `ℤ → (S_X(1) ≃ᵢ S_X(1))`. -/
noncomputable def padicThreeSq_centeredIsoEquivIntPi :
    centeredIsometrySubgroup (ℚ_[3] × ℚ_[3]) ≃*
      (ℤ → (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1)) where
  toFun f n := (padicThreeSqScaleSphere n).symm (restrictGlobalCenteredToSphere f ((3 : ℝ) ^ n))
  invFun := padicThreeSqGlueFromInt
  left_inv f := by
    apply Subtype.ext; ext x : 1
    rcases padicThreeSq_norm_mem x with rfl | ⟨n, hn⟩
    · rw [mem_centeredIsometrySubgroup.mp (padicThreeSqGlueFromInt _).2,
        mem_centeredIsometrySubgroup.mp f.2]
    · let s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
        ⟨(((3 : ℚ_[3]) ^ (-n))⁻¹) • x,
          mapsTo_padicThreeSq_sphere_unscale n (mem_sphere_zero_iff_norm.mpr hn)⟩
      have hx_eq : x = ((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3]) :=
        (smul_inv_smul₀ (zpow_ne_zero (-n) (by norm_num : (3 : ℚ_[3]) ≠ 0)) x).symm
      conv_lhs => rw [hx_eq]
      rw [padicThreeSqGlueFromInt_apply_pow]
      change ((3 : ℚ_[3]) ^ (-n)) •
        ((((3 : ℚ_[3]) ^ (-n))⁻¹) • f.1 (((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3]))) = f.1 x
      rw [smul_inv_smul₀ (zpow_ne_zero (-n) (by norm_num : (3 : ℚ_[3]) ≠ 0)), ← hx_eq]
  right_inv α := by
    funext n; apply (padicThreeSqScaleSphere n).injective; rw [MulEquiv.apply_symm_apply]
    ext x : 1; apply Subtype.ext
    let s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
      ⟨(((3 : ℚ_[3]) ^ (-n))⁻¹) • (x : ℚ_[3] × ℚ_[3]), mapsTo_padicThreeSq_sphere_unscale n x.2⟩
    have hx_eq : (x : ℚ_[3] × ℚ_[3]) = ((3 : ℚ_[3]) ^ (-n)) • (s : ℚ_[3] × ℚ_[3]) :=
      (smul_inv_smul₀ (zpow_ne_zero (-n) (by norm_num : (3 : ℚ_[3]) ≠ 0)) _).symm
    change (padicThreeSqGlueFromInt α).1 (x : ℚ_[3] × ℚ_[3]) =
      ((3 : ℚ_[3]) ^ (-n)) • (α n s : ℚ_[3] × ℚ_[3])
    conv_lhs => rw [hx_eq]
    exact padicThreeSqGlueFromInt_apply_pow α n s
  map_mul' f g := by
    funext n
    change (padicThreeSqScaleSphere n).symm (restrictGlobalCenteredToSphere (f * g) ((3 : ℝ) ^ n)) =
      (padicThreeSqScaleSphere n).symm (restrictGlobalCenteredToSphere f ((3 : ℝ) ^ n)) *
        (padicThreeSqScaleSphere n).symm (restrictGlobalCenteredToSphere g ((3 : ℝ) ^ n))
    rw [← map_mul (padicThreeSqScaleSphere n).symm]
    congr 1

private theorem padicThreeSq_sphere_neg_pow_subset_closedBall (m : ℕ) :
    Metric.sphere (0 : ℚ_[3] × ℚ_[3]) ((3 : ℝ) ^ (-(m : ℤ))) ⊆
      Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1 := fun _ hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
  exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (by simp)

private noncomputable def padicThreeSqGlueClosedUnitBall
    (β : ℕ → (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1)) :
    centeredSubsetIsometrySubgroup (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1)
      (Metric.mem_closedBall_self zero_le_one) :=
  let G := padicThreeSqGlueFromInt (fun n ↦ if n ≤ 0 then β (-n).toNat else 1)
  ⟨{ toFun := fun x ↦ ⟨G.1 (x : ℚ_[3] × ℚ_[3]), by
       have hn : ‖G.1 (x : ℚ_[3] × ℚ_[3])‖ = ‖(x : ℚ_[3] × ℚ_[3])‖ := by
         change ‖glueGlobalSphereIsometries _ _‖ = _
         exact norm_glueGlobalSphereIsometries _ _
       rw [Metric.mem_closedBall, dist_zero_right, hn]
       simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
     invFun := fun y ↦ ⟨G.1.symm (y : ℚ_[3] × ℚ_[3]), by
       have hn : ‖G.1.symm (y : ℚ_[3] × ℚ_[3])‖ = ‖(y : ℚ_[3] × ℚ_[3])‖ := by
         change ‖(glueGlobalSphereIsometries _).symm _‖ = _
         rw [glueGlobalSphereIsometries_symm]
         exact norm_glueGlobalSphereIsometries _ _
       rw [Metric.mem_closedBall, dist_zero_right, hn]
       simpa only [Metric.mem_closedBall, dist_zero_right] using y.2⟩
     left_inv := fun x ↦ Subtype.ext (G.1.symm_apply_apply (x : ℚ_[3] × ℚ_[3]))
     right_inv := fun y ↦ Subtype.ext (G.1.apply_symm_apply (y : ℚ_[3] × ℚ_[3]))
     isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦
       isometry_iff_norm_sub.mp G.1.isometry (a : ℚ_[3] × ℚ_[3]) (b : ℚ_[3] × ℚ_[3]) },
   mem_centeredIsometrySubgroup.mp G.2⟩

/-- Group isomorphism between the centred autoisometry group of the closed unit ball `B_X[0, 1]`
of `ℚ_[3] × ℚ_[3]` and the `ℕ`-indexed product `ℕ → (S_X(1) ≃ᵢ S_X(1))`. -/
noncomputable def padicThreeSq_closedUnitBallCenteredIsoEquivNatPi :
    centeredSubsetIsometrySubgroup (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1)
      (Metric.mem_closedBall_self zero_le_one) ≃*
      (ℕ → (Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1)) where
  toFun f m := (padicThreeSqScaleSphere (-(m : ℤ))).symm
    (restrictCenteredSubsetToSphere f (padicThreeSq_sphere_neg_pow_subset_closedBall m))
  invFun := padicThreeSqGlueClosedUnitBall
  left_inv f := by
    apply Subtype.ext; ext x : 1; apply Subtype.ext
    rcases padicThreeSq_norm_mem (x : ℚ_[3] × ℚ_[3]) with hx0 | ⟨n, hn⟩
    · have hx_zero : x = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext hx0
      rw [hx_zero]
      exact (mem_centeredSubsetIsometrySubgroup.mp (padicThreeSqGlueClosedUnitBall _).2).trans
        (mem_centeredSubsetIsometrySubgroup.mp f.2).symm
    · have hx_le : (3 : ℝ) ^ n ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right, hn] using x.2
      have hn_le : n ≤ 0 := (zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hx_le
      let m : ℕ := (-n).toNat
      have hm : -(m : ℤ) = n := by omega
      have hm_norm : ‖(x : ℚ_[3] × ℚ_[3])‖ = (3 : ℝ) ^ (-(m : ℤ)) := by rw [hm, hn]
      let s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
        ⟨(((3 : ℚ_[3]) ^ (-(-(m : ℤ))))⁻¹) • (x : ℚ_[3] × ℚ_[3]),
          mapsTo_padicThreeSq_sphere_unscale (-(m : ℤ)) (mem_sphere_zero_iff_norm.mpr hm_norm)⟩
      have hc : (3 : ℚ_[3]) ^ (-(-(m : ℤ))) ≠ 0 := zpow_ne_zero _ (by norm_num : (3 : ℚ_[3]) ≠ 0)
      have hx_eq : (x : ℚ_[3] × ℚ_[3]) = ((3 : ℚ_[3]) ^ (-(-(m : ℤ)))) • (s : ℚ_[3] × ℚ_[3]) :=
        (smul_inv_smul₀ hc _).symm
      have hpow := padicThreeSqGlueFromInt_apply_pow
        (fun k ↦ if k ≤ 0 then
          (padicThreeSqScaleSphere (-((-k).toNat : ℤ))).symm
            (restrictCenteredSubsetToSphere f
              (padicThreeSq_sphere_neg_pow_subset_closedBall (-k).toNat))
         else 1) (-(m : ℤ)) s
      simp only [neg_neg, Left.neg_nonpos_iff, Nat.cast_nonneg, ite_true] at hpow
      change (padicThreeSqGlueFromInt _).1 (x : ℚ_[3] × ℚ_[3]) = (f.1 x : ℚ_[3] × ℚ_[3])
      conv_lhs => rw [hx_eq]
      rw [neg_neg] at hpow ⊢; rw [hpow]
      change ((3 : ℚ_[3]) ^ (m : ℤ)) • ((((3 : ℚ_[3]) ^ (-(-(m : ℤ))))⁻¹) •
        (f.1 ⟨((3 : ℚ_[3]) ^ (-(-(m : ℤ)))) • (s : ℚ_[3] × ℚ_[3]),
          padicThreeSq_sphere_neg_pow_subset_closedBall m
            (mapsTo_padicThreeSq_sphere_scale (-(m : ℤ)) s.2)⟩ : ℚ_[3] × ℚ_[3])) =
        (f.1 x : ℚ_[3] × ℚ_[3])
      have hsub : (⟨((3 : ℚ_[3]) ^ (-(-(m : ℤ)))) • (s : ℚ_[3] × ℚ_[3]),
          padicThreeSq_sphere_neg_pow_subset_closedBall m
            (mapsTo_padicThreeSq_sphere_scale (-(m : ℤ)) s.2)⟩ :
          Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1) = x := Subtype.ext hx_eq.symm
      rw [hsub, neg_neg, smul_inv_smul₀ (zpow_ne_zero _ (by norm_num : (3 : ℚ_[3]) ≠ 0))]
  right_inv β := by
    funext m; apply (padicThreeSqScaleSphere (-(m : ℤ))).injective
    rw [MulEquiv.apply_symm_apply]; ext x : 1; apply Subtype.ext
    let s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
      ⟨(((3 : ℚ_[3]) ^ (-(-(m : ℤ))))⁻¹) • (x : ℚ_[3] × ℚ_[3]),
        mapsTo_padicThreeSq_sphere_unscale (-(m : ℤ)) x.2⟩
    have hc : (3 : ℚ_[3]) ^ (-(-(m : ℤ))) ≠ 0 := zpow_ne_zero _ (by norm_num : (3 : ℚ_[3]) ≠ 0)
    have hx_eq : (x : ℚ_[3] × ℚ_[3]) = ((3 : ℚ_[3]) ^ (-(-(m : ℤ)))) • (s : ℚ_[3] × ℚ_[3]) :=
      (smul_inv_smul₀ hc _).symm
    have hpow := padicThreeSqGlueFromInt_apply_pow
      (fun k ↦ if k ≤ 0 then β (-k).toNat else 1) (-(m : ℤ)) s
    simp only [neg_neg, Left.neg_nonpos_iff, Nat.cast_nonneg, ite_true, Int.toNat_natCast] at hpow
    change (padicThreeSqGlueFromInt _).1 (x : ℚ_[3] × ℚ_[3]) =
      ((3 : ℚ_[3]) ^ (-(-(m : ℤ)))) • (β m s : ℚ_[3] × ℚ_[3])
    conv_lhs => rw [hx_eq]
    simpa only [neg_neg] using hpow
  map_mul' f g := by
    funext m
    change (padicThreeSqScaleSphere (-(m : ℤ))).symm
        (restrictCenteredSubsetToSphere (f * g) (padicThreeSq_sphere_neg_pow_subset_closedBall m)) =
      (padicThreeSqScaleSphere (-(m : ℤ))).symm
        (restrictCenteredSubsetToSphere f (padicThreeSq_sphere_neg_pow_subset_closedBall m)) *
      (padicThreeSqScaleSphere (-(m : ℤ))).symm
        (restrictCenteredSubsetToSphere g (padicThreeSq_sphere_neg_pow_subset_closedBall m))
    rw [← map_mul (padicThreeSqScaleSphere (-(m : ℤ))).symm]
    congr 1

/-- Explicit group isomorphism between the centred autoisometries of `ℚ_[3] × ℚ_[3]` and the
centred autoisometries of its closed unit ball `B_X[0, 1]`, induced by sphere decomposition and
`intEquivNat`. -/
noncomputable def padicThreeSq_centeredIsoMulEquivClosedUnitBall :
    centeredIsometrySubgroup (ℚ_[3] × ℚ_[3]) ≃*
      centeredSubsetIsometrySubgroup (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1)
        (Metric.mem_closedBall_self zero_le_one) :=
  padicThreeSq_centeredIsoEquivIntPi.trans <|
    ({ Equiv.piCongrLeft'
        (fun _ ↦ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1)
        intEquivNat with
       map_mul' := fun _ _ ↦ rfl } : (ℤ → _) ≃* (ℕ → _)).trans
    padicThreeSq_closedUnitBallCenteredIsoEquivNatPi.symm

private theorem mapsTo_padicThreeSq_closedUnit_to_third :
    Set.MapsTo ((3 : ℚ_[3]) • ·) (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1)
      (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3)) := fun x hx ↦ by
  have hx_le : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, padicThree_norm_three]; linarith

private theorem mapsTo_padicThreeSq_closedThird_to_unit :
    Set.MapsTo (((3 : ℚ_[3])⁻¹) • ·) (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3))
      (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1) := fun x hx ↦ by
  have hx_le : ‖x‖ ≤ 1 / 3 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, padicThree_norm_three, inv_inv]
  linarith

/-- Conjugation by scalar multiplication by `3` identifies the full autoisometry group of
`B_X[0, 1]` with the full autoisometry group of `B_X[0, 1/3]` in `ℚ_[3] × ℚ_[3]`. -/
noncomputable def padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall :
    (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1) ≃*
      (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3) ≃ᵢ
        Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3)) :=
  smulSubsetIsoConj (by norm_num : (3 : ℚ_[3]) ≠ 0)
    mapsTo_padicThreeSq_closedUnit_to_third mapsTo_padicThreeSq_closedThird_to_unit

/-- Group isomorphism between the centred autoisometry groups of `B_X[0, 1]` and `B_X[0, 1/3]`
in `ℚ_[3] × ℚ_[3]`. -/
noncomputable def padicThreeSq_closedUnitBallCenteredIsoMulEquivClosedThirdBall :
    centeredSubsetIsometrySubgroup (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1)
      (Metric.mem_closedBall_self zero_le_one) ≃*
    centeredSubsetIsometrySubgroup (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3))
      (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 3)) where
  toFun f :=
    ⟨padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall f.1, by
      rw [mem_centeredSubsetIsometrySubgroup]
      have h0 :
          (⟨((3 : ℚ_[3])⁻¹) • (0 : ℚ_[3] × ℚ_[3]),
            mapsTo_padicThreeSq_closedThird_to_unit
              (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 3))⟩ :
            Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) 1) =
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext (smul_zero _)
      change (3 : ℚ_[3]) •
          (f.1 ⟨((3 : ℚ_[3])⁻¹) • (0 : ℚ_[3] × ℚ_[3]), _⟩ : ℚ_[3] × ℚ_[3]) = 0
      rw [h0, mem_centeredSubsetIsometrySubgroup.mp f.2, smul_zero]⟩
  invFun g :=
    ⟨padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall.symm g.1, by
      rw [mem_centeredSubsetIsometrySubgroup]
      have h0 :
          (⟨(3 : ℚ_[3]) • (0 : ℚ_[3] × ℚ_[3]),
            mapsTo_padicThreeSq_closedUnit_to_third
              (Metric.mem_closedBall_self zero_le_one)⟩ :
            Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3)) =
          ⟨0, Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 3)⟩ :=
        Subtype.ext (smul_zero _)
      change ((3 : ℚ_[3])⁻¹) •
          (g.1 ⟨(3 : ℚ_[3]) • (0 : ℚ_[3] × ℚ_[3]), _⟩ : ℚ_[3] × ℚ_[3]) = 0
      rw [h0, mem_centeredSubsetIsometrySubgroup.mp g.2, smul_zero]⟩
  left_inv f := Subtype.ext
    (padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall.symm_apply_apply f.1)
  right_inv g := Subtype.ext
    (padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall.apply_symm_apply g.1)
  map_mul' f₁ f₂ := Subtype.ext
    (padicThreeSq_closedUnitBallIsoMulEquivClosedThirdBall.map_mul f₁.1 f₂.1)

/-- Explicit group isomorphism between the centred autoisometries of `ℚ_[3] × ℚ_[3]` and the
centred autoisometries of `B_X[0, 1/3]`. -/
noncomputable def padicThreeSq_centeredIsoMulEquivClosedThirdBall :
    centeredIsometrySubgroup (ℚ_[3] × ℚ_[3]) ≃*
      centeredSubsetIsometrySubgroup (Metric.closedBall (0 : ℚ_[3] × ℚ_[3]) (1 / 3))
        (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 3)) :=
  padicThreeSq_centeredIsoMulEquivClosedUnitBall.trans
    padicThreeSq_closedUnitBallCenteredIsoMulEquivClosedThirdBall

end Papers.arxiv_2108_00812
