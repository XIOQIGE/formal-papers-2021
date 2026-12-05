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

public import Papers.arxiv_2101_06576.SemisplitRatFunc

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Examples 2 and 3 on `(x, t)`-Separability (Section 4.2)

This module formalizes both counterexamples from Section 4.2 of
`main.tex` (`arXiv:2101.06576`):
- **Example 2** (`nonSimilarSeparableOp`, `non_similar_separable_example`, `main.tex:651-659`):
  for `n = 2`, the monic `(x, t)`-separable operator
  `∂_t^2 + (((t-1)^2 x₁ + (t+1)^2 x₂) / ((t^2-1)((t-1) x₁ + (t+1) x₂))) ∂_t` is regular at every
  `c ∈ k² \ {(0, 0)}`, yet is not similar to `P_{x=c}` for any `c ∈ k² \ {(0, 0)}` (showing that
  complete reducibility is essential in Lemma `LM:similarity`).
- **Example 3** (`nonSeparableLeftFactorOp`, `nonSeparableRightFactorOp`,
  `non_separable_left_factor_example`, `main.tex:735-738`): for `n = 1`,
  `∂_t^2 = (∂_t + x/(xt+1)) * (∂_t - x/(xt+1))` is `(x, t)`-separable, while its left factor
  `∂_t + x/(xt+1)` is not `(x, t)`-separable.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section Example3

variable (k : Type*) [Field k] [CharZero k]

/-- The left factor `∂_t + x / (x t + 1)` in Example 3 (`main.tex:735-738`). -/
def nonSeparableLeftFactorOp : DiffOpK k 1 :=
  OreExtension.X + OreExtension.C (varX k 1 0 / (varX k 1 0 * varT k 1 + 1))

/-- The right factor `∂_t - x / (x t + 1)` in Example 3 (`main.tex:735-738`). -/
def nonSeparableRightFactorOp : DiffOpK k 1 :=
  OreExtension.X - OreExtension.C (varX k 1 0 / (varX k 1 0 * varT k 1 + 1))

/-- **Example 3** (`main.tex:735-738`):
In `k(x, t)⟨∂_t⟩`, the `(x, t)`-separable operator `∂_t^2` factors as
`∂_t^2 = (∂_t + x/(xt+1)) * (∂_t - x/(xt+1))`, yet its left factor `∂_t + x/(xt+1)` is not
`(x, t)`-separable (its solution `1 / (xt + 1)` is not semisplit). -/
theorem non_separable_left_factor_example :
    nonSeparableLeftFactorOp k * nonSeparableRightFactorOp k = OreExtension.X ^ 2 ∧
      IsSeparableOp k 1 (OreExtension.X ^ 2 : DiffOpK k 1) ∧
      ¬ IsSeparableOp k 1 (nonSeparableLeftFactorOp k) := by
  let x : ParamRatFunc k 1 := varX k 1 0
  let t : ParamRatFunc k 1 := varT k 1
  let d : ParamRatFunc k 1 := x * t + 1
  let a : ParamRatFunc k 1 := x / d
  have hx_ne : x ≠ 0 := by
    intro h0
    have hd := congrArg (derivX k 1 0) h0
    simp only [x, derivX_varX_self, map_zero] at hd
    exact one_ne_zero hd
  have hdt_d : derivT k 1 d = x := by
    dsimp only [d, x, t]
    rw [map_add, Derivation.map_one_eq_zero, add_zero, Derivation.leibniz, derivT_varT,
      derivT_varX, smul_zero, add_zero, smul_eq_mul, mul_one]
  have hd_ne : d ≠ 0 := by
    intro h0
    have hd := congrArg (derivT k 1) h0
    rw [hdt_d, map_zero] at hd
    exact hx_ne hd
  have hdt_a : derivT k 1 a = -(a ^ 2) := by
    dsimp only [a]
    rw [derivation_div, derivT_varX, hdt_d, mul_zero, zero_sub]
    field_simp [hd_ne]
  have hfac : nonSeparableLeftFactorOp k * nonSeparableRightFactorOp k = OreExtension.X ^ 2 := by
    change (OreExtension.X + OreExtension.C a) * (OreExtension.X - OreExtension.C a) =
      OreExtension.X ^ 2
    have hXmul : (OreExtension.X : DiffOpK k 1) * OreExtension.C a =
        OreExtension.C a * OreExtension.X + OreExtension.C (derivT k 1 a) := by
      simpa [derivToSigma_apply] using
        (OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k 1))
          (δ := derivToSigma k (ParamRatFunc k 1) (derivT k 1)) a)
    rw [add_mul, mul_sub, mul_sub, hXmul, ← sq, ← OreExtension.C_mul, ← sq, hdt_a, map_neg]
    abel
  have hX2sep : IsSeparableOp k 1 (OreExtension.X ^ 2 : DiffOpK k 1) :=
    (isSeparableOp_iff k 1).mpr
      ⟨isMonicOp_ne_zero k _ (isMonicOp_X_pow k _ 2), OreExtension.X ^ 2,
        isMonicOp_ne_zero k _ (isMonicOp_X_pow k _ 2),
        by rw [map_pow, embedOpT_X]; exact rightDivides_refl k _ _⟩
  refine ⟨hfac, hX2sep, ?_⟩
  intro hsep
  rcases (isSeparableOp_iff k 1).mp hsep with ⟨_, L, hLne, hdvd⟩
  have hsol : diffOpKApply k 1 (ParamRatFunc k 1) (nonSeparableLeftFactorOp k) (1 / d) = 0 := by
    change diffOpKApply k 1 (ParamRatFunc k 1) (OreExtension.X + OreExtension.C a) (1 / d) = 0
    rw [diffOpKApply_add_left, diffOpKApply_X, diffOpKApply_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hderiv_self : extDerivT k 1 (ParamRatFunc k 1) (1 / d) = derivT k 1 (1 / d) := by
      have h1 := extDerivT_algebraMap k 1 (ParamRatFunc k 1) (1 / d)
      simpa using h1
    rw [hderiv_self, derivation_div, Derivation.map_one_eq_zero, hdt_d]
    dsimp only [a]
    field_simp [hd_ne]
    ring
  have hLz : diffOpKApply k 1 (ParamRatFunc k 1) (embedOpT k 1 L) (1 / d) = 0 := by
    rcases (rightDivides_iff k _).mp hdvd with ⟨Q, hQ⟩
    rw [hQ, diffOpKApply_mul, hsol, diffOpKApply_zero_right]
  let xX : XRatFunc k 1 := xVarX k 1 0
  have hxX_ne : xX ≠ 0 := fun h0 ↦ hx_ne (by
    dsimp only [x]
    rw [← xRatFuncToParam_xVarX k 1 0, show xVarX k 1 0 = xX from rfl, h0, map_zero])
  let r : Polynomial (XRatFunc k 1) := Polynomial.X + Polynomial.C xX⁻¹
  have hrmon : r.Monic := Polynomial.monic_X_add_C xX⁻¹
  have hrirr : Irreducible r :=
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C _)
  have hr_not_k : ¬ ∃ r₀ : Polynomial k, r = r₀.map (algebraMap k (XRatFunc k 1)) := by
    rintro ⟨r₀, hr₀⟩
    have hc := congrArg (fun f : Polynomial (XRatFunc k 1) ↦ f.coeff 0) hr₀
    simp only [r, Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add,
      Polynomial.coeff_map] at hc
    have hdx := congrArg (derivXRatFunc k 1 0) hc
    rw [Derivation.map_algebraMap, derivation_inv, derivXRatFunc_xVarX_self, div_eq_zero_iff] at hdx
    exact one_ne_zero (neg_eq_zero.mp (hdx.resolve_right (pow_ne_zero 2 hxX_ne)))
  have hrepr : 1 / d = xPolyToParam k 1 (Polynomial.C xX⁻¹) / xPolyToParam k 1 r := by
    dsimp only [r, d, t, xX, x]
    rw [map_add, xPolyToParam_X, xPolyToParam_C, map_inv₀, xRatFuncToParam_xVarX]
    have hden' : varT k 1 + (varX k 1 0)⁻¹ ≠ 0 := by
      intro h0
      apply hd_ne
      have h1 := congrArg (varX k 1 0 * ·) h0
      rw [mul_add, mul_inv_cancel₀ hx_ne, mul_zero] at h1
      exact h1
    dsimp only [d, x, t] at hd_ne
    dsimp only [x] at hx_ne
    rw [div_eq_div_iff hd_ne hden']
    field_simp [hx_ne]
  rw [hrepr] at hLz
  have hrp : ¬ r ∣ Polynomial.C xX⁻¹ := by
    intro hdvd'
    have hle := Polynomial.natDegree_le_of_dvd hdvd' (Polynomial.C_ne_zero.mpr (inv_ne_zero hxX_ne))
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_add_C] at hle
    omega
  exact not_ann_diffOpT_of_non_split_pole k 1 hrmon hrirr dvd_rfl hrp hrmon.ne_zero
    hr_not_k hLne hLz

end Example3

section Example2

variable (k : Type*) [Field k] [CharZero k]

/-- The operator `P = ∂_t^2 + (((t-1)^2 x₁ + (t+1)^2 x₂) / ((t^2-1)((t-1) x₁ + (t+1) x₂))) ∂_t`
from Example 2 (`main.tex:651-659`). -/
def nonSimilarSeparableOp : DiffOpK k 2 :=
  let x₁ := varX k 2 0
  let x₂ := varX k 2 1
  let t := varT k 2
  let A : ParamRatFunc k 2 :=
    ((t - 1) ^ 2 * x₁ + (t + 1) ^ 2 * x₂) / ((t ^ 2 - 1) * ((t - 1) * x₁ + (t + 1) * x₂))
  OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X

/-- No rational function derivative `∂_t(w)` (`w ∈ k(x)[t]`) can equal a nontrivial combination
of simple poles `α / (t + 1) + β / (t - 1)` with `α, β ∈ k(x)`. -/
private lemma derivT_eq_simple_poles_imp_zero {n : ℕ} (w : ParamRatFunc k n) (α β : XRatFunc k n)
    (hw : derivT k n w =
      xRatFuncToParam k n α / (varT k n + 1) + xRatFuncToParam k n β / (varT k n - 1)) :
    α = 0 ∧ β = 0 := by
  have : CharZero (XRatFunc k n) :=
    ⟨fun a b h ↦ Nat.cast_injective (R := k)
      ((algebraMap k (XRatFunc k n)).injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨p, q, hq_mon, hcop, rfl⟩ := exists_coprime_monic_xPoly_div k n w
  have hqx_ne : xPolyToParam k n q ≠ 0 := fun h0 ↦
    hq_mon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
  let tp1 : Polynomial (XRatFunc k n) := Polynomial.X + 1
  let tm1 : Polynomial (XRatFunc k n) := Polynomial.X - 1
  have htp1_mon : tp1.Monic := Polynomial.monic_X_add_C 1
  have htm1_mon : tm1.Monic := Polynomial.monic_X_sub_C 1
  have htp1_irr : Irreducible tp1 :=
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C _)
  have htm1_irr : Irreducible tm1 :=
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C _)
  have htp1_x : xPolyToParam k n tp1 = varT k n + 1 := by simp [tp1]
  have htm1_x : xPolyToParam k n tm1 = varT k n - 1 := by simp [tm1]
  have htp1_ne : varT k n + 1 ≠ 0 := by
    rw [← htp1_x]
    exact fun h0 ↦ htp1_mon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
  have htm1_ne : varT k n - 1 ≠ 0 := by
    rw [← htm1_x]
    exact fun h0 ↦ htm1_mon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
  rw [derivation_div, derivT_xPolyToParam, derivT_xPolyToParam] at hw
  have hpoly : (q * p.derivative - p * q.derivative) * (tp1 * tm1) =
      (Polynomial.C α * tm1 + Polynomial.C β * tp1) * q ^ 2 := by
    apply xPolyToParam_injective k n
    simp only [map_mul, map_sub, map_add, map_pow, xPolyToParam_C, htp1_x, htm1_x]
    have h1 := congrArg
      (fun z ↦ z * (xPolyToParam k n q ^ 2 * ((varT k n + 1) * (varT k n - 1)))) hw
    field_simp [hqx_ne, htp1_ne, htm1_ne] at h1 ⊢
    linear_combination h1
  have hnot_dvd : ∀ (r other : Polynomial (XRatFunc k n)) (c₁ c₂ : XRatFunc k n),
      r.Monic → Irreducible r → r.derivative = 1 → ¬ r ∣ other →
      (q * p.derivative - p * q.derivative) * (r * other) =
        (Polynomial.C c₁ * other + Polynomial.C c₂ * r) * q ^ 2 →
      ¬ r ∣ q ∧ r ∣ Polynomial.C c₁ * other := by
    intro r other c₁ c₂ hrmon hrirr hr'1 hrother heq
    have hnot_q : ¬ r ∣ q := by
      intro hrq
      have hex_m : ∀ d : ℕ, ∀ f : Polynomial (XRatFunc k n),
          f ≠ 0 → f.natDegree ≤ d → r ∣ f →
          ∃ (m : ℕ) (u : Polynomial (XRatFunc k n)), 1 ≤ m ∧ ¬ r ∣ u ∧ f = r ^ m * u := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro f hf hfd hdvd'
          obtain ⟨g, rfl⟩ := hdvd'
          have hg_ne : g ≠ 0 := fun h0 ↦ hf (by rw [h0, mul_zero])
          have hdeg_r : 1 ≤ r.natDegree := by
            by_contra hlt
            exact hrirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hrmon (by omega) ▸
              isUnit_one)
          by_cases hrg : r ∣ g
          · have hg_lt : g.natDegree < d := by
              rw [Polynomial.natDegree_mul hrmon.ne_zero hg_ne] at hfd; omega
            obtain ⟨m, u, hm, hru, rfl⟩ := ih g.natDegree hg_lt g hg_ne le_rfl hrg
            exact ⟨m + 1, u, by omega, hru, by rw [pow_succ', mul_assoc]⟩
          · exact ⟨1, g, le_rfl, hrg, by rw [pow_one]⟩
      obtain ⟨m, u, hm, hru, hqeq⟩ := hex_m q.natDegree q hq_mon.ne_zero le_rfl hrq
      have hrm : r ^ m = r ^ (m - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      have hq' : q.derivative = r ^ (m - 1) *
          (((m : ℕ) : Polynomial (XRatFunc k n)) * u + r * u.derivative) := by
        rw [hqeq, Polynomial.derivative_mul, Polynomial.derivative_pow, hr'1, mul_one, hrm]
        simp only [map_natCast]
        ring
      have hcancel : r ^ m * ((r * (u * p.derivative - p * u.derivative) -
          ((m : ℕ) : Polynomial (XRatFunc k n)) * p * u) * other) =
          r ^ m * ((Polynomial.C c₁ * other + Polynomial.C c₂ * r) * (r ^ m * u ^ 2)) := by
        calc r ^ m * ((r * (u * p.derivative - p * u.derivative) -
              ((m : ℕ) : Polynomial (XRatFunc k n)) * p * u) * other)
            = (q * p.derivative - p * q.derivative) * (r * other) := by
              rw [hq', hqeq, hrm]; ring
          _ = (Polynomial.C c₁ * other + Polynomial.C c₂ * r) * q ^ 2 := heq
          _ = r ^ m * ((Polynomial.C c₁ * other + Polynomial.C c₂ * r) * (r ^ m * u ^ 2)) := by
              rw [hqeq]; ring
      have heq2 := mul_left_cancel₀ (pow_ne_zero m hrmon.ne_zero) hcancel
      have hrdvd_rhs : r ∣ (Polynomial.C c₁ * other + Polynomial.C c₂ * r) * (r ^ m * u ^ 2) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _) _
      rw [← heq2] at hrdvd_rhs
      have hrdvd_mp : r ∣ ((m : ℕ) : Polynomial (XRatFunc k n)) * p * u * other := by
        obtain ⟨t, ht⟩ := hrdvd_rhs
        refine ⟨(u * p.derivative - p * u.derivative) * other - t, ?_⟩
        linear_combination -ht
      have hm_ne : ((m : ℕ) : XRatFunc k n) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrdvd_puo : r ∣ p * u * other := by
        obtain ⟨t, ht⟩ := hrdvd_mp
        refine ⟨Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * t, ?_⟩
        have hC : ((m : ℕ) : Polynomial (XRatFunc k n)) =
            Polynomial.C ((m : ℕ) : XRatFunc k n) := by simp
        rw [hC] at ht
        have h1 := congrArg (Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * ·) ht
        calc p * u * other
            = (Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ *
                Polynomial.C ((m : ℕ) : XRatFunc k n)) * (p * u * other) := by
              rw [← Polynomial.C_mul, inv_mul_cancel₀ hm_ne, map_one, one_mul]
          _ = Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ *
                (Polynomial.C ((m : ℕ) : XRatFunc k n) * p * u * other) := by ring
          _ = Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * (r * t) := h1
          _ = r * (Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * t) := by ring
      have hrp : ¬ r ∣ p := fun hrp' ↦
        hrirr.not_isUnit (isUnit_of_dvd_one (hcop.isUnit_of_dvd' hrp' hrq).dvd)
      rcases hrirr.prime.dvd_or_dvd hrdvd_puo with h1 | h2
      · rcases hrirr.prime.dvd_or_dvd h1 with h3 | h4
        · exact hrp h3
        · exact hru h4
      · exact hrother h2
    refine ⟨hnot_q, ?_⟩
    have hrdvd_lhs : r ∣ (Polynomial.C c₁ * other + Polynomial.C c₂ * r) * q ^ 2 := by
      rw [← heq]
      exact dvd_mul_of_dvd_right (dvd_mul_right r other) _
    have hrdvd_sum : r ∣ Polynomial.C c₁ * other + Polynomial.C c₂ * r := by
      rcases hrirr.prime.dvd_or_dvd hrdvd_lhs with h1 | h2
      · exact h1
      · exact absurd (hrirr.prime.dvd_of_dvd_pow h2) hnot_q
    obtain ⟨t, ht⟩ := hrdvd_sum
    exact ⟨t - Polynomial.C c₂, by linear_combination ht⟩
  have h2ne : (2 : XRatFunc k n) ≠ 0 := by
    have h2k : (2 : k) ≠ 0 := two_ne_zero
    intro h0
    exact h2k ((algebraMap k (XRatFunc k n)).injective
      (by simpa only [map_ofNat, map_zero] using h0))
  have htp1_not_tm1 : ¬ tp1 ∣ tm1 := by
    intro hdvd
    obtain ⟨u, hu⟩ := hdvd
    have hev := congrArg (Polynomial.eval (-1 : XRatFunc k n)) hu
    simp only [tp1, tm1, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, neg_add_cancel, zero_mul] at hev
    exact h2ne (by linear_combination -hev)
  have htm1_not_tp1 : ¬ tm1 ∣ tp1 := by
    intro hdvd
    obtain ⟨u, hu⟩ := hdvd
    have hev := congrArg (Polynomial.eval (1 : XRatFunc k n)) hu
    simp only [tp1, tm1, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, sub_self, zero_mul] at hev
    exact h2ne (by linear_combination hev)
  have hα_dvd := (hnot_dvd tp1 tm1 α β htp1_mon htp1_irr (by simp [tp1]) htp1_not_tm1 hpoly).2
  have hβ_dvd := (hnot_dvd tm1 tp1 β α htm1_mon htm1_irr (by simp [tm1]) htm1_not_tp1
    (by linear_combination hpoly)).2
  constructor
  · obtain ⟨u, hu⟩ := hα_dvd
    have hev := congrArg (Polynomial.eval (-1 : XRatFunc k n)) hu
    simp only [tp1, tm1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, neg_add_cancel, zero_mul] at hev
    have h1 : α * (-2) = 0 := by linear_combination hev
    exact (mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr h2ne)
  · obtain ⟨u, hu⟩ := hβ_dvd
    have hev := congrArg (Polynomial.eval (1 : XRatFunc k n)) hu
    simp only [tp1, tm1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul] at hev
    have h1 : β * 2 = 0 := by linear_combination hev
    exact (mul_eq_zero.mp h1).resolve_right h2ne

omit [CharZero k] in
private lemma polyT_alg_eval_rPoly (c : Fin 2 → k) :
    algebraMap (ParamPoly k 2) (ParamRatFunc k 2) (polyTToParam k 2
      ((Polynomial.X ^ 2 - 1) *
        ((Polynomial.X - 1) * Polynomial.C (c 0) + (Polynomial.X + 1) * Polynomial.C (c 1)))) =
      (varT k 2 ^ 2 - 1) *
        ((varT k 2 - 1) * algebraMap k (ParamRatFunc k 2) (c 0) +
          (varT k 2 + 1) * algebraMap k (ParamRatFunc k 2) (c 1)) := by
  have hC : ∀ a : k, algebraMap (ParamPoly k 2) (ParamRatFunc k 2)
      (polyTToParam k 2 (Polynomial.C a)) = algebraMap k (ParamRatFunc k 2) a := fun a ↦ by
    rw [polyTToParam_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k (ParamPoly k 2) (ParamRatFunc k 2)]
  have hX : algebraMap (ParamPoly k 2) (ParamRatFunc k 2)
      (polyTToParam k 2 Polynomial.X) = varT k 2 := by rw [polyTToParam_X, ← varT_eq]
  simp only [map_mul, map_add, map_sub, map_pow, map_one, hX, hC]

omit [CharZero k] in
private lemma polyT_alg_eval_numPoly (c : Fin 2 → k) :
    algebraMap (ParamPoly k 2) (ParamRatFunc k 2) (polyTToParam k 2
      ((Polynomial.X - 1) ^ 2 * Polynomial.C (c 0) +
        (Polynomial.X + 1) ^ 2 * Polynomial.C (c 1))) =
      (varT k 2 - 1) ^ 2 * algebraMap k (ParamRatFunc k 2) (c 0) +
        (varT k 2 + 1) ^ 2 * algebraMap k (ParamRatFunc k 2) (c 1) := by
  have hC : ∀ a : k, algebraMap (ParamPoly k 2) (ParamRatFunc k 2)
      (polyTToParam k 2 (Polynomial.C a)) = algebraMap k (ParamRatFunc k 2) a := fun a ↦ by
    rw [polyTToParam_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k (ParamPoly k 2) (ParamRatFunc k 2)]
  have hX : algebraMap (ParamPoly k 2) (ParamRatFunc k 2)
      (polyTToParam k 2 Polynomial.X) = varT k 2 := by rw [polyTToParam_X, ← varT_eq]
  simp only [map_mul, map_add, map_sub, map_pow, map_one, hX, hC]

omit [CharZero k] in
private lemma coeff_mul_X_zero_k2 (T : DiffOpK k 2) :
    (T * (OreExtension.X : DiffOpK k 2)).coeff 0 = 0 := by
  classical
  rw [← OreExtension.sum_monomial_eq T, Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
    OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  simp

private def ex2Lin : ParamRatFunc k 2 :=
  (varT k 2 - 1) * varX k 2 0 + (varT k 2 + 1) * varX k 2 1

private def ex2Num : ParamRatFunc k 2 :=
  (varT k 2 - 1) ^ 2 * varX k 2 0 + (varT k 2 + 1) ^ 2 * varX k 2 1

private def ex2A : ParamRatFunc k 2 :=
  ex2Num k / ((varT k 2 ^ 2 - 1) * ex2Lin k)

private def ex2Yp : ParamRatFunc k 2 :=
  varX k 2 0 / (varT k 2 + 1) + varX k 2 1 / (varT k 2 - 1)

omit [CharZero k] in
private lemma ex2_basic_facts :
    (varT k 2 + 1 ≠ 0) ∧
      (varT k 2 - 1 ≠ 0) ∧
      (varT k 2 ^ 2 - 1 ≠ 0) ∧
      (ex2Lin k ≠ 0) ∧
      (ex2Yp k = ex2Lin k / (varT k 2 ^ 2 - 1)) ∧
      (ex2Yp k ≠ 0) ∧
      (derivT k 2 (ex2Lin k) = varX k 2 0 + varX k 2 1) ∧
      (derivT k 2 (varT k 2 ^ 2 - 1) = 2 * varT k 2) ∧
      (derivT k 2 (ex2Yp k) = -(ex2A k * ex2Yp k)) := by
  have htp1_ne : varT k 2 + 1 ≠ 0 := by
    intro h0
    have hd := congrArg (derivT k 2) h0
    simp only [map_add, derivT_varT, Derivation.map_one_eq_zero, add_zero, map_zero] at hd
    exact one_ne_zero hd
  have htm1_ne : varT k 2 - 1 ≠ 0 := by
    intro h0
    have hd := congrArg (derivT k 2) h0
    simp only [map_sub, derivT_varT, Derivation.map_one_eq_zero, sub_zero, map_zero] at hd
    exact one_ne_zero hd
  have ht2m1_eq : varT k 2 ^ 2 - 1 = (varT k 2 - 1) * (varT k 2 + 1) := by ring
  have ht2m1_ne : varT k 2 ^ 2 - 1 ≠ 0 := by rw [ht2m1_eq]; exact mul_ne_zero htm1_ne htp1_ne
  have hlin_ne : ex2Lin k ≠ 0 := by
    intro h0
    have hd := congrArg (derivX k 2 0) h0
    have hdx : derivX k 2 0 (ex2Lin k) = varT k 2 - 1 := by
      unfold ex2Lin
      rw [map_add, Derivation.leibniz, derivX_varX_self, map_sub, derivX_varT,
        Derivation.map_one_eq_zero, sub_zero, smul_zero, add_zero, smul_eq_mul, mul_one,
        Derivation.leibniz, derivX_varX_of_ne k 2 (by decide : (1 : Fin 2) ≠ 0), map_add,
        derivX_varT, Derivation.map_one_eq_zero, add_zero, smul_zero, smul_zero, add_zero, add_zero]
    rw [hdx, map_zero] at hd
    exact htm1_ne hd
  have hyp_eq : ex2Yp k = ex2Lin k / (varT k 2 ^ 2 - 1) := by
    unfold ex2Yp ex2Lin
    rw [ht2m1_eq]
    field_simp [htp1_ne, htm1_ne]
  have hyp_ne : ex2Yp k ≠ 0 := by rw [hyp_eq]; exact div_ne_zero hlin_ne ht2m1_ne
  have hdt_lin : derivT k 2 (ex2Lin k) = varX k 2 0 + varX k 2 1 := by
    unfold ex2Lin
    rw [map_add, Derivation.leibniz, derivT_varX, smul_zero, zero_add, map_sub, derivT_varT,
      Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, mul_one,
      Derivation.leibniz, derivT_varX, smul_zero, zero_add, map_add, derivT_varT,
      Derivation.map_one_eq_zero, add_zero, smul_eq_mul, mul_one]
  have hdt_t2m1 : derivT k 2 (varT k 2 ^ 2 - 1) = 2 * varT k 2 := by
    rw [map_sub, Derivation.leibniz_pow, derivT_varT, Derivation.map_one_eq_zero, sub_zero,
      nsmul_eq_mul, Nat.cast_ofNat, pow_one, smul_eq_mul, mul_one]
  have hdt_yp : derivT k 2 (ex2Yp k) = -(ex2A k * ex2Yp k) := by
    rw [hyp_eq, derivation_div, hdt_lin, hdt_t2m1]
    unfold ex2A
    field_simp [ht2m1_ne, hlin_ne]
    unfold ex2Num ex2Lin
    ring
  exact ⟨htp1_ne, htm1_ne, ht2m1_ne, hlin_ne, hyp_eq, hyp_ne, hdt_lin, hdt_t2m1, hdt_yp⟩

omit [CharZero k] in
/-- First half of Example 2 (`main.tex:651-653`): `nonSimilarSeparableOp k` is monic of order 2
and `(x, t)`-separable. -/
private lemma nonSimilarSeparableOp_monic_and_separable :
    IsMonicOp k (ParamRatFunc k 2) (nonSimilarSeparableOp k) ∧
      opDeg k (ParamRatFunc k 2) (nonSimilarSeparableOp k) = 2 ∧
      IsSeparableOp k 2 (nonSimilarSeparableOp k) := by
  obtain ⟨_, _, ht2m1_ne, _, hyp_eq, hyp_ne, hdt_lin, hdt_t2m1, hdt_yp⟩ := ex2_basic_facts k
  let t : ParamRatFunc k 2 := varT k 2
  let t2m1 : ParamRatFunc k 2 := t ^ 2 - 1
  let A : ParamRatFunc k 2 := ex2A k
  let yp : ParamRatFunc k 2 := ex2Yp k
  have ht2m1_ne' : t2m1 ≠ 0 := ht2m1_ne
  have hyp_eq' : yp = ex2Lin k / t2m1 := hyp_eq
  have hyp_ne' : yp ≠ 0 := hyp_ne
  have hdt_t2m1' : derivT k 2 t2m1 = 2 * t := hdt_t2m1
  have hdt_yp' : derivT k 2 yp = -(A * yp) := hdt_yp
  -- Derive `t2m1 * A' + (4 t - t2m1 * A) * A = 2` directly from `(t2m1 * yp)'' = lin'' = 0`!
  have hcoeff_eq : t2m1 * derivT k 2 A + (4 * t - t2m1 * A) * A = 2 := by
    have hprod : t2m1 * yp = ex2Lin k := by rw [hyp_eq', mul_div_cancel₀ _ ht2m1_ne']
    have hd1 : derivT k 2 (t2m1 * yp) = (2 * t - t2m1 * A) * yp := by
      rw [Derivation.leibniz, hdt_t2m1', hdt_yp', smul_eq_mul, smul_eq_mul]
      ring
    have hd2_zero : derivT k 2 (derivT k 2 (t2m1 * yp)) = 0 := by
      rw [hprod, hdt_lin, map_add, derivT_varX, derivT_varX, add_zero]
    have hdt_2t : derivT k 2 (2 * t) = 2 := by
      dsimp only [t]
      rw [Derivation.leibniz, derivT_varT,
        show derivT k 2 (2 : ParamRatFunc k 2) = 0 from by
          rw [← map_ofNat (algebraMap k (ParamRatFunc k 2)) 2, Derivation.map_algebraMap],
        smul_zero, add_zero, smul_eq_mul, mul_one]
    rw [hd1, Derivation.leibniz, map_sub, hdt_2t, Derivation.leibniz, hdt_t2m1', hdt_yp',
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hd2_zero
    have hfac : (2 - (t2m1 * derivT k 2 A + (4 * t - t2m1 * A) * A)) * yp = 0 := by
      linear_combination hd2_zero
    have h0 := (mul_eq_zero.mp hfac).resolve_right hyp_ne'
    linear_combination -h0
  have hPdeg_and_mon : opDeg k (ParamRatFunc k 2) (nonSimilarSeparableOp k) = 2 ∧
      IsMonicOp k (ParamRatFunc k 2) (nonSimilarSeparableOp k) := by
    have hPdef : nonSimilarSeparableOp k =
        OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X := rfl
    have hdeg1 : opDeg k (ParamRatFunc k 2)
        (OreExtension.C A * OreExtension.X : DiffOpK k 2) ≤ 1 := by
      by_cases hA0 : A = 0
      · rw [hA0, map_zero, zero_mul, opDeg_zero]; omega
      · have hCne : (OreExtension.C A : DiffOpK k 2) ≠ 0 := by
          intro h
          have hc := congrArg (fun q : DiffOpK k 2 ↦ q.coeff 0) h
          simp only [OreExtension.coeff_C, ↓reduceIte, OreExtension.coeff_zero] at hc
          exact hA0 hc
        rw [opDeg_mul k _ hCne (isMonicOp_ne_zero k _ (isMonicOp_X k _)), opDeg_C, opDeg_X]
    have hX2coeff : (OreExtension.X ^ 2 : DiffOpK k 2).coeff 2 = 1 := by
      rw [← one_mul (OreExtension.X ^ 2), ← OreExtension.C_one,
        OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]; simp
    have hcoeff1 : (OreExtension.C A * OreExtension.X : DiffOpK k 2).coeff 2 = 0 :=
      coeff_eq_zero_of_opDeg_lt k _ (P := OreExtension.C A * OreExtension.X) (by omega)
    have hdegP : opDeg k (ParamRatFunc k 2) (nonSimilarSeparableOp k) = 2 := by
      rw [hPdef]
      apply le_antisymm
      · exact le_trans (opDeg_add_le k _ _ _) (max_le (le_of_eq (opDeg_X_pow k _ 2)) (by omega))
      · apply le_opDeg_of_ne_zero k _
        rw [OreExtension.coeff_add, hcoeff1, add_zero, hX2coeff]; exact one_ne_zero
    refine ⟨hdegP, ?_⟩
    rw [isMonicOp_iff, opLC_eq, hdegP, hPdef, OreExtension.coeff_add, hcoeff1, add_zero, hX2coeff]
  have hPdeg := hPdeg_and_mon.1
  have hmon := hPdeg_and_mon.2
  let tT : RatFunc k := algebraMap (Polynomial k) (RatFunc k) Polynomial.X
  let L : DiffOpT k :=
    OreExtension.C (tT ^ 2 - 1) * OreExtension.X ^ 3 +
      OreExtension.C (4 * tT) * OreExtension.X ^ 2 +
      OreExtension.C 2 * OreExtension.X
  have hLemb : embedOpT k 2 L =
      OreExtension.C t2m1 * OreExtension.X ^ 3 +
        OreExtension.C (4 * t) * OreExtension.X ^ 2 +
        OreExtension.C 2 * OreExtension.X := by
    dsimp only [L, t2m1, tT, t]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, embedOpT_C, embedOpT_X,
      ratFuncToParam_algebraMap_X]
  have hLne : L ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : DiffOpK k 2 ↦ T.coeff 3) (congrArg (embedOpT k 2) h0)
    rw [map_zero, hLemb, OreExtension.coeff_zero, OreExtension.coeff_add, OreExtension.coeff_add,
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.C_mul_X_pow_eq_monomial,
      show (OreExtension.C 2 * OreExtension.X : DiffOpK k 2) =
        OreExtension.C 2 * OreExtension.X ^ 1 by rw [pow_one],
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
      OreExtension.coeff_monomial, OreExtension.coeff_monomial] at h1
    simp only [↓reduceIte, show ¬(2 = 3) by decide, show ¬(1 = 3) by decide, add_zero] at h1
    exact ht2m1_ne h1
  have hLfac : (OreExtension.C t2m1 * OreExtension.X + OreExtension.C (4 * t - t2m1 * A)) *
      nonSimilarSeparableOp k = embedOpT k 2 L := by
    have hXmul : ∀ c : ParamRatFunc k 2,
        (OreExtension.X : DiffOpK k 2) * OreExtension.C c =
          OreExtension.C c * OreExtension.X + OreExtension.C (derivT k 2 c) := fun c ↦ by
      simpa [derivToSigma_apply] using
        (OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k 2))
          (δ := derivToSigma k (ParamRatFunc k 2) (derivT k 2)) c)
    have hPdef : nonSimilarSeparableOp k =
        OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X := rfl
    rw [hPdef, hLemb, add_mul, mul_add, mul_add, mul_assoc (OreExtension.C t2m1),
      show (OreExtension.X : DiffOpK k 2) * OreExtension.X ^ 2 = OreExtension.X ^ 3 by
        rw [← pow_succ'],
      mul_assoc (OreExtension.C t2m1), ← mul_assoc (OreExtension.X : DiffOpK k 2), hXmul A,
      add_mul, show (OreExtension.C A * OreExtension.X : DiffOpK k 2) * OreExtension.X =
        OreExtension.C A * OreExtension.X ^ 2 by rw [mul_assoc, sq],
      mul_add, ← mul_assoc (OreExtension.C t2m1), ← OreExtension.C_mul,
      ← mul_assoc (OreExtension.C t2m1), ← OreExtension.C_mul,
      ← mul_assoc (OreExtension.C (4 * t - t2m1 * A)), ← OreExtension.C_mul]
    have h2 : (OreExtension.C (t2m1 * A) + OreExtension.C (4 * t - t2m1 * A)) *
        (OreExtension.X : DiffOpK k 2) ^ 2 = OreExtension.C (4 * t) * OreExtension.X ^ 2 := by
      rw [← map_add]; congr 2; ring
    have h1 : (OreExtension.C (t2m1 * derivT k 2 A) +
        OreExtension.C ((4 * t - t2m1 * A) * A)) * (OreExtension.X : DiffOpK k 2) =
        OreExtension.C 2 * OreExtension.X := by
      rw [← map_add, hcoeff_eq]
    rw [← h2, ← h1, add_mul, add_mul]
    abel
  have hsep : IsSeparableOp k 2 (nonSimilarSeparableOp k) :=
    (isSeparableOp_iff k 2).mpr ⟨isMonicOp_ne_zero k _ hmon, L, hLne,
      (rightDivides_iff k _).mpr ⟨_, hLfac.symm⟩⟩
  exact ⟨hmon, hPdeg, hsep⟩

/-- Regularity and explicit specialization formula for `nonSimilarSeparableOp k` at any
`c ∈ k² \ {(0, 0)}`. -/
private lemma nonSimilarSeparableOp_regular_and_eval (c : Fin 2 → k) (hc : c ≠ 0) :
    let t := varT k 2
    let c₀K := algebraMap k (ParamRatFunc k 2) (c 0)
    let c₁K := algebraMap k (ParamRatFunc k 2) (c 1)
    let linC := (t - 1) * c₀K + (t + 1) * c₁K
    let numC := (t - 1) ^ 2 * c₀K + (t + 1) ^ 2 * c₁K
    let Ac := numC / ((t ^ 2 - 1) * linC)
    IsRegularAtX k 2 c (nonSimilarSeparableOp k) ∧
      linC ≠ 0 ∧
      embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k)) =
        OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X := by
  let t : ParamRatFunc k 2 := varT k 2
  let t2m1 : ParamRatFunc k 2 := t ^ 2 - 1
  let A : ParamRatFunc k 2 := ex2A k
  let rPoly : ParamPoly k 2 :=
    (polyT k 2 ^ 2 - 1) * ((polyT k 2 - 1) * polyX k 2 0 + (polyT k 2 + 1) * polyX k 2 1)
  let numPoly : ParamPoly k 2 :=
    (polyT k 2 - 1) ^ 2 * polyX k 2 0 + (polyT k 2 + 1) ^ 2 * polyX k 2 1
  have hrPoly_eval : evalPolyAtX k 2 c rPoly =
      (Polynomial.X ^ 2 - 1) *
        ((Polynomial.X - 1) * Polynomial.C (c 0) + (Polynomial.X + 1) * Polynomial.C (c 1)) := by
    dsimp only [rPoly]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, evalPolyAtX_polyT, evalPolyAtX_polyX]
  have hrPoly_eval_ne : evalPolyAtX k 2 c rPoly ≠ 0 := by
    rw [hrPoly_eval]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have hev := congrArg (Polynomial.eval (0 : k)) h0
      simp at hev
    · intro h0
      have hev1 := congrArg (Polynomial.eval (1 : k)) h0
      have hevm1 := congrArg (Polynomial.eval (-1 : k)) h0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero, sub_self, zero_mul, zero_add,
        neg_add_cancel, add_zero] at hev1 hevm1
      have hc1 : c 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination hev1 : (2 : k) * c 1 = 0)).resolve_left two_ne_zero
      have hc0 : c 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination hevm1 : (-2 : k) * c 0 = 0)).resolve_left
          (neg_ne_zero.mpr two_ne_zero)
      apply hc; ext i; fin_cases i <;> assumption
  have hA_eq_poly : A = algebraMap (ParamPoly k 2) (ParamRatFunc k 2) numPoly /
      algebraMap (ParamPoly k 2) (ParamRatFunc k 2) rPoly := by
    dsimp only [A, ex2A, ex2Num, ex2Lin, numPoly, rPoly]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, varT_eq, varX_eq]
  have hA_reg : A ∈ evalAtXSubalgebra k 2 c := by
    rw [hA_eq_poly, mem_evalAtXSubalgebra_iff]
    exact ⟨numPoly, rPoly, hrPoly_eval_ne, rfl⟩
  have hPreg : IsRegularAtX k 2 c (nonSimilarSeparableOp k) := by
    rw [isRegularAtX_iff]
    intro i
    change (OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X : DiffOpK k 2).coeff i ∈ _
    rw [OreExtension.coeff_add,
      show (OreExtension.X ^ 2 : DiffOpK k 2) = OreExtension.monomial 2 1 by
        rw [OreExtension.X_pow_eq_monomial],
      show (OreExtension.C A * OreExtension.X : DiffOpK k 2) = OreExtension.monomial 1 A by
        simpa using OreExtension.C_mul_X_pow_eq_monomial A 1,
      OreExtension.coeff_monomial, OreExtension.coeff_monomial]
    by_cases h2 : i = 2
    · subst h2; simp [(evalAtXSubalgebra k 2 c).one_mem]
    · by_cases h1 : i = 1
      · subst h1; simp [hA_reg]
      · simp [Ne.symm h2, Ne.symm h1, (evalAtXSubalgebra k 2 c).zero_mem]
  let c₀K : ParamRatFunc k 2 := algebraMap k (ParamRatFunc k 2) (c 0)
  let c₁K : ParamRatFunc k 2 := algebraMap k (ParamRatFunc k 2) (c 1)
  let linC : ParamRatFunc k 2 := (t - 1) * c₀K + (t + 1) * c₁K
  let numC : ParamRatFunc k 2 := (t - 1) ^ 2 * c₀K + (t + 1) ^ 2 * c₁K
  let Ac : ParamRatFunc k 2 := numC / (t2m1 * linC)
  have hlinC_ne : linC ≠ 0 := by
    have heq : algebraMap (ParamPoly k 2) (ParamRatFunc k 2)
        (polyTToParam k 2 (evalPolyAtX k 2 c rPoly)) = t2m1 * linC := by
      rw [hrPoly_eval]
      exact polyT_alg_eval_rPoly k c
    intro h0
    rw [h0, mul_zero] at heq
    have hpoly0 : polyTToParam k 2 (evalPolyAtX k 2 c rPoly) = 0 :=
      FaithfulSMul.algebraMap_injective (ParamPoly k 2) (ParamRatFunc k 2)
        (heq.trans (map_zero (algebraMap (ParamPoly k 2) (ParamRatFunc k 2))).symm)
    exact hrPoly_eval_ne (polyTToParam_injective k 2
      (hpoly0.trans (map_zero (polyTToParam k 2)).symm))
  have hAc_eq : ratFuncToParam k 2 (evalAtXAlgHom k 2 c ⟨A, hA_reg⟩) = Ac := by
    have hsub : (⟨A, hA_reg⟩ : evalAtXSubalgebra k 2 c) =
        ⟨algebraMap (ParamPoly k 2) (ParamRatFunc k 2) numPoly /
            algebraMap (ParamPoly k 2) (ParamRatFunc k 2) rPoly,
          (mem_evalAtXSubalgebra_iff k 2 c _).mpr ⟨numPoly, rPoly, hrPoly_eval_ne, rfl⟩⟩ :=
      Subtype.ext hA_eq_poly
    rw [hsub, evalAtXAlgHom_mk k 2 c numPoly rPoly hrPoly_eval_ne, map_div₀,
      ratFuncToParam_algebraMap, ratFuncToParam_algebraMap]
    have hnum_eval : evalPolyAtX k 2 c numPoly =
        (Polynomial.X - 1) ^ 2 * Polynomial.C (c 0) +
          (Polynomial.X + 1) ^ 2 * Polynomial.C (c 1) := by
      dsimp only [numPoly]
      simp only [map_mul, map_add, map_sub, map_pow, map_one, evalPolyAtX_polyT, evalPolyAtX_polyX]
    rw [hnum_eval, hrPoly_eval, polyT_alg_eval_numPoly k c, polyT_alg_eval_rPoly k c]
  have hPc_emb : embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k)) =
      OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X := by
    apply OreExtension.ext
    intro i
    rw [embedOpT_coeff, evalOpAtX_coeff k 2 c hPreg i, OreExtension.coeff_add,
      show (OreExtension.X ^ 2 : DiffOpK k 2) = OreExtension.monomial 2 1 by
        rw [OreExtension.X_pow_eq_monomial],
      show (OreExtension.C Ac * OreExtension.X : DiffOpK k 2) = OreExtension.monomial 1 Ac by
        simpa using OreExtension.C_mul_X_pow_eq_monomial Ac 1,
      OreExtension.coeff_monomial, OreExtension.coeff_monomial]
    have hPcoeff : ∀ j, (nonSimilarSeparableOp k).coeff j =
        (if 2 = j then 1 else 0) + (if 1 = j then A else 0) := fun j ↦ by
      change (OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X : DiffOpK k 2).coeff j = _
      rw [OreExtension.coeff_add, show (OreExtension.X ^ 2 : DiffOpK k 2) =
        OreExtension.monomial 2 1 by rw [OreExtension.X_pow_eq_monomial],
        show (OreExtension.C A * OreExtension.X : DiffOpK k 2) = OreExtension.monomial 1 A by
          simpa using OreExtension.C_mul_X_pow_eq_monomial A 1,
        OreExtension.coeff_monomial, OreExtension.coeff_monomial]
    by_cases h2 : i = 2
    · subst h2
      have hsub : (⟨(nonSimilarSeparableOp k).coeff 2, (isRegularAtX_iff k 2).mp hPreg 2⟩ :
          evalAtXSubalgebra k 2 c) = 1 := Subtype.ext (by simp [hPcoeff])
      rw [hsub, map_one, map_one]; simp
    · by_cases h1 : i = 1
      · subst h1
        have hsub : (⟨(nonSimilarSeparableOp k).coeff 1, (isRegularAtX_iff k 2).mp hPreg 1⟩ :
            evalAtXSubalgebra k 2 c) = ⟨A, hA_reg⟩ := Subtype.ext (by simp [hPcoeff])
        rw [hsub, hAc_eq]; simp
      · have hsub : (⟨(nonSimilarSeparableOp k).coeff i, (isRegularAtX_iff k 2).mp hPreg i⟩ :
            evalAtXSubalgebra k 2 c) = 0 := Subtype.ext (by simp [hPcoeff, Ne.symm h2, Ne.symm h1])
        rw [hsub, map_zero, map_zero]; simp [Ne.symm h2, Ne.symm h1]
  exact ⟨hPreg, hlinC_ne, hPc_emb⟩

omit [CharZero k] in
private lemma quad_mul_linear_exp (A a b : ParamRatFunc k 2) :
    (OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X : DiffOpK k 2) *
        (OreExtension.C a * OreExtension.X + OreExtension.C b) =
      OreExtension.C a * OreExtension.X ^ 3 +
        OreExtension.C (2 * derivT k 2 a + b + A * a) * OreExtension.X ^ 2 +
        OreExtension.C (derivT k 2 (derivT k 2 a) + 2 * derivT k 2 b + A * derivT k 2 a + A * b) *
          OreExtension.X +
        OreExtension.C (derivT k 2 (derivT k 2 b) + A * derivT k 2 b) := by
  have hXmul : ∀ f : ParamRatFunc k 2,
      (OreExtension.X : DiffOpK k 2) * OreExtension.C f =
        OreExtension.C f * OreExtension.X + OreExtension.C (derivT k 2 f) := fun f ↦ by
    simpa [derivToSigma_apply] using
      (OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k 2))
        (δ := derivToSigma k (ParamRatFunc k 2) (derivT k 2)) f)
  have hX2mul : ∀ f : ParamRatFunc k 2,
      (OreExtension.X : DiffOpK k 2) ^ 2 * OreExtension.C f =
        OreExtension.C f * OreExtension.X ^ 2 +
          OreExtension.C (2 * derivT k 2 f) * OreExtension.X +
          OreExtension.C (derivT k 2 (derivT k 2 f)) := fun f ↦ by
    rw [sq, mul_assoc, hXmul f, mul_add, ← mul_assoc, hXmul f, add_mul, hXmul (derivT k 2 f),
      mul_assoc (OreExtension.C f), ← sq]
    have h2f : OreExtension.C (2 * derivT k 2 f) * (OreExtension.X : DiffOpK k 2) =
        OreExtension.C (derivT k 2 f) * OreExtension.X +
          OreExtension.C (derivT k 2 f) * OreExtension.X := by
      rw [← add_mul, ← map_add]; congr 2; ring
    rw [h2f]
    abel
  rw [add_mul, mul_add, mul_add, ← mul_assoc (OreExtension.X ^ 2), hX2mul a, hX2mul b,
    mul_assoc (OreExtension.C A), ← mul_assoc (OreExtension.X : DiffOpK k 2), hXmul a,
    mul_assoc (OreExtension.C A), hXmul b]
  simp only [add_mul, mul_add, ← mul_assoc (OreExtension.C A), ← OreExtension.C_mul]
  have hx3 : ∀ f : ParamRatFunc k 2,
      (OreExtension.C f * (OreExtension.X : DiffOpK k 2) ^ 2) * OreExtension.X =
        OreExtension.C f * OreExtension.X ^ 3 := fun f ↦ by rw [mul_assoc, ← pow_succ]
  have hx2 : ∀ f : ParamRatFunc k 2,
      (OreExtension.C f * (OreExtension.X : DiffOpK k 2)) * OreExtension.X =
        OreExtension.C f * OreExtension.X ^ 2 := fun f ↦ by rw [mul_assoc, sq]
  rw [hx3, hx2, hx2]
  have hsum2 :
      OreExtension.C (2 * derivT k 2 a + b + A * a) * (OreExtension.X : DiffOpK k 2) ^ 2 =
      OreExtension.C (2 * derivT k 2 a) * OreExtension.X ^ 2 +
        OreExtension.C b * OreExtension.X ^ 2 +
        OreExtension.C (A * a) * OreExtension.X ^ 2 := by simp only [map_add, add_mul]
  have hsum1 : OreExtension.C (derivT k 2 (derivT k 2 a) + 2 * derivT k 2 b +
        A * derivT k 2 a + A * b) * (OreExtension.X : DiffOpK k 2) =
      OreExtension.C (derivT k 2 (derivT k 2 a)) * OreExtension.X +
        OreExtension.C (2 * derivT k 2 b) * OreExtension.X +
        OreExtension.C (A * derivT k 2 a) * OreExtension.X +
        OreExtension.C (A * b) * OreExtension.X := by simp only [map_add, add_mul]
  have hsum0 : (OreExtension.C (derivT k 2 (derivT k 2 b) + A * derivT k 2 b) : DiffOpK k 2) =
      OreExtension.C (derivT k 2 (derivT k 2 b)) + OreExtension.C (A * derivT k 2 b) := by
    rw [map_add]
  rw [hsum2, hsum1, hsum0]
  abel

omit [CharZero k] in
private lemma linear_mul_quad_exp (r₁ r₀ Ac : ParamRatFunc k 2) :
    (OreExtension.C r₁ * OreExtension.X + OreExtension.C r₀ : DiffOpK k 2) *
        (OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X) =
      OreExtension.C r₁ * OreExtension.X ^ 3 +
        OreExtension.C (r₁ * Ac + r₀) * OreExtension.X ^ 2 +
        OreExtension.C (r₁ * derivT k 2 Ac + r₀ * Ac) * OreExtension.X := by
  have hXmul : (OreExtension.X : DiffOpK k 2) * OreExtension.C Ac =
      OreExtension.C Ac * OreExtension.X + OreExtension.C (derivT k 2 Ac) := by
    simpa [derivToSigma_apply] using
      (OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k 2))
        (δ := derivToSigma k (ParamRatFunc k 2) (derivT k 2)) Ac)
  have hX3 : (OreExtension.X : DiffOpK k 2) * OreExtension.X ^ 2 = OreExtension.X ^ 3 := by
    rw [← pow_succ']
  have hAcX2 : (OreExtension.C Ac * OreExtension.X : DiffOpK k 2) * OreExtension.X =
      OreExtension.C Ac * OreExtension.X ^ 2 := by rw [mul_assoc, sq]
  rw [add_mul, mul_add, mul_add, mul_assoc (OreExtension.C r₁), hX3,
    mul_assoc (OreExtension.C r₁), ← mul_assoc (OreExtension.X : DiffOpK k 2), hXmul, add_mul,
    hAcX2, mul_add]
  have h1 : OreExtension.C r₁ * (OreExtension.C Ac * (OreExtension.X : DiffOpK k 2) ^ 2) =
      OreExtension.C (r₁ * Ac) * OreExtension.X ^ 2 := by rw [← mul_assoc, ← OreExtension.C_mul]
  have h2 : OreExtension.C r₁ * (OreExtension.C (derivT k 2 Ac) * (OreExtension.X : DiffOpK k 2)) =
      OreExtension.C (r₁ * derivT k 2 Ac) * OreExtension.X := by
    rw [← mul_assoc, ← OreExtension.C_mul]
  have h3 : OreExtension.C r₀ * (OreExtension.C Ac * (OreExtension.X : DiffOpK k 2)) =
      OreExtension.C (r₀ * Ac) * OreExtension.X := by rw [← mul_assoc, ← OreExtension.C_mul]
  rw [h1, h2, h3]
  simp only [map_add, add_mul]
  abel

omit [CharZero k] in
/-- Algebraic ODE consequences of an intertwining relation
`(∂_t^2 + A ∂_t) (a ∂_t + b) = R (∂_t^2 + Ac ∂_t)` with `ord(R) ≤ 1`. -/
private lemma second_order_intertwining_odes
    (A Ac a b : ParamRatFunc k 2) (R : DiffOpK k 2)
    (hR_deg : opDeg k (ParamRatFunc k 2) R ≤ 1)
    (hR : (OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X) *
        (OreExtension.C a * OreExtension.X + OreExtension.C b) =
      R * (OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X)) :
    (derivT k 2 (derivT k 2 b) + A * derivT k 2 b = 0) ∧
      (derivT k 2 b = 0 →
        derivT k 2 (derivT k 2 a) + A * derivT k 2 a + A * b =
          a * derivT k 2 Ac + (2 * derivT k 2 a + b + A * a - a * Ac) * Ac) := by
  have hPQ_exp := quad_mul_linear_exp k A a b
  have hR_c0 : (((OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X : DiffOpK k 2) *
      (OreExtension.C a * OreExtension.X + OreExtension.C b))).coeff 0 = 0 := by
    rw [hR, show (OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X : DiffOpK k 2) =
      (OreExtension.X + OreExtension.C Ac) * OreExtension.X by rw [add_mul, sq],
      ← mul_assoc]
    exact coeff_mul_X_zero_k2 k _
  have hb_ode : derivT k 2 (derivT k 2 b) + A * derivT k 2 b = 0 := by
    rw [hPQ_exp] at hR_c0
    simp only [OreExtension.coeff_add, OreExtension.C_mul_X_pow_eq_monomial,
      show ∀ f : ParamRatFunc k 2, (OreExtension.C f * OreExtension.X : DiffOpK k 2) =
        OreExtension.monomial 1 f by intro f; simpa using OreExtension.C_mul_X_pow_eq_monomial f 1,
      OreExtension.coeff_monomial, OreExtension.coeff_C,
      show ¬(3 = 0) by decide, show ¬(2 = 0) by decide, show ¬(1 = 0) by decide,
      ↓reduceIte, zero_add] at hR_c0
    exact hR_c0
  refine ⟨hb_ode, ?_⟩
  intro hdb0
  let r₁ := R.coeff 1
  let r₀ := R.coeff 0
  have hRform : R = OreExtension.C r₁ * OreExtension.X + OreExtension.C r₀ := by
    apply OreExtension.ext
    intro i
    rw [OreExtension.coeff_add,
      show (OreExtension.C r₁ * OreExtension.X : DiffOpK k 2) = OreExtension.monomial 1 r₁ by
        simpa using OreExtension.C_mul_X_pow_eq_monomial r₁ 1,
      OreExtension.coeff_monomial, OreExtension.coeff_C]
    match i with
    | 0 => simp [r₀]
    | 1 => simp [r₁]
    | i + 2 =>
      simp only [show ¬(1 = i + 2) by omega, show ¬(i + 2 = 0) by omega, ↓reduceIte, add_zero]
      exact coeff_eq_zero_of_opDeg_lt k _ (by omega)
  have hRprod : R * (OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X) =
      OreExtension.C r₁ * OreExtension.X ^ 3 +
        OreExtension.C (r₁ * Ac + r₀) * OreExtension.X ^ 2 +
        OreExtension.C (r₁ * derivT k 2 Ac + r₀ * Ac) * OreExtension.X := by
    rw [hRform]; exact linear_mul_quad_exp k r₁ r₀ Ac
  have heq_both := hPQ_exp.symm.trans (hR.trans hRprod)
  have hc3 := congrArg (fun T : DiffOpK k 2 ↦ T.coeff 3) heq_both
  have hc2 := congrArg (fun T : DiffOpK k 2 ↦ T.coeff 2) heq_both
  have hc1 := congrArg (fun T : DiffOpK k 2 ↦ T.coeff 1) heq_both
  simp only [OreExtension.coeff_add, OreExtension.C_mul_X_pow_eq_monomial,
    show ∀ f : ParamRatFunc k 2, (OreExtension.C f * OreExtension.X : DiffOpK k 2) =
      OreExtension.monomial 1 f by intro f; simpa using OreExtension.C_mul_X_pow_eq_monomial f 1,
    OreExtension.coeff_monomial, OreExtension.coeff_C,
    show ¬(3 = 2) by decide, show ¬(2 = 3) by decide, show ¬(1 = 3) by decide,
    show ¬(1 = 2) by decide, show ¬(3 = 0) by decide, show ¬(2 = 0) by decide,
    show ¬(3 = 1) by decide, show ¬(2 = 1) by decide, show ¬(1 = 0) by decide,
    ↓reduceIte, add_zero, zero_add] at hc3 hc2 hc1
  rw [hdb0, mul_zero, add_zero] at hc1
  have hr₀ : r₀ = 2 * derivT k 2 a + b + A * a - a * Ac := by
    rw [← hc3] at hc2; linear_combination -hc2
  rw [← hc3, hr₀] at hc1
  exact hc1

/-- **Example 2** (`main.tex:651-659`):
The operator `P = ∂_t^2 + (((t-1)^2 x₁ + (t+1)^2 x₂) / ((t^2-1)((t-1) x₁ + (t+1) x₂))) ∂_t` is
monic and `(x, t)`-separable, yet is NOT similar to `P_{x=c}` for any `c ∈ k² \ {(0, 0)}`
(showing that Lemma `LM:similarity` fails without complete reducibility). -/
theorem non_similar_separable_example :
    IsMonicOp k (ParamRatFunc k 2) (nonSimilarSeparableOp k) ∧
      IsSeparableOp k 2 (nonSimilarSeparableOp k) ∧
      ∀ c : Fin 2 → k, c ≠ 0 →
        IsRegularAtX k 2 c (nonSimilarSeparableOp k) ∧
        ¬ IsSimilar k (ParamRatFunc k 2) (nonSimilarSeparableOp k)
            (embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k))) := by
  obtain ⟨hmon, hPdeg, hsep⟩ := nonSimilarSeparableOp_monic_and_separable k
  refine ⟨hmon, hsep, ?_⟩
  intro c hc
  obtain ⟨hPreg, hlinC_ne, hPc_emb⟩ := nonSimilarSeparableOp_regular_and_eval k c hc
  refine ⟨hPreg, ?_⟩
  obtain ⟨htp1_ne, htm1_ne, ht2m1_ne, _, _, hyp_ne, _, hdt_t2m1, hdt_yp⟩ := ex2_basic_facts k
  let t : ParamRatFunc k 2 := varT k 2
  let t2m1 : ParamRatFunc k 2 := t ^ 2 - 1
  let A : ParamRatFunc k 2 := ex2A k
  let yp : ParamRatFunc k 2 := ex2Yp k
  have ht2m1_eq : t2m1 = (t - 1) * (t + 1) := by dsimp only [t2m1]; ring
  let c₀K : ParamRatFunc k 2 := algebraMap k (ParamRatFunc k 2) (c 0)
  let c₁K : ParamRatFunc k 2 := algebraMap k (ParamRatFunc k 2) (c 1)
  let linC : ParamRatFunc k 2 := (t - 1) * c₀K + (t + 1) * c₁K
  let numC : ParamRatFunc k 2 := (t - 1) ^ 2 * c₀K + (t + 1) ^ 2 * c₁K
  let Ac : ParamRatFunc k 2 := numC / (t2m1 * linC)
  let ycp : ParamRatFunc k 2 := c₀K / (t + 1) + c₁K / (t - 1)
  have hlinC_ne' : linC ≠ 0 := hlinC_ne
  have hPc_emb' : embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k)) =
      OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X := hPc_emb
  intro hsim
  have hPc_mon : IsMonicOp k (ParamRatFunc k 2)
      (embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k))) :=
    (embedOpT_isMonicOp_iff k 2 _).mpr (evalOpAtX_isMonicOp k 2 c hPreg hmon)
  have hPc_deg : opDeg k (ParamRatFunc k 2)
      (embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k))) = 2 := by
    rw [embedOpT_opDeg, evalOpAtX_opDeg_of_isMonicOp k 2 c hPreg hmon, hPdeg]
  obtain ⟨Q₀, hQ₀⟩ := (isSimilar_iff k _).mp hsim
  obtain ⟨Q, hQsim, hQlt⟩ := exists_isSimilarBy_lt_opDeg k _ hPc_mon (by omega) hQ₀
  rw [hPc_deg] at hQlt
  let a : ParamRatFunc k 2 := Q.coeff 1
  let b : ParamRatFunc k 2 := Q.coeff 0
  have hQeq : Q = OreExtension.C a * OreExtension.X + OreExtension.C b := by
    apply OreExtension.ext
    intro i
    rw [OreExtension.coeff_add,
      show (OreExtension.C a * OreExtension.X : DiffOpK k 2) = OreExtension.monomial 1 a by
        simpa using OreExtension.C_mul_X_pow_eq_monomial a 1,
      OreExtension.coeff_monomial, OreExtension.coeff_C]
    match i with
    | 0 => simp [b]
    | 1 => simp [a]
    | i + 2 =>
      simp only [show ¬(1 = i + 2) by omega, show ¬(i + 2 = 0) by omega, ↓reduceIte, add_zero]
      exact coeff_eq_zero_of_opDeg_lt k _ (by omega)
  have hdvd_PQ : RightDivides k (ParamRatFunc k 2)
      (OreExtension.X ^ 2 + OreExtension.C Ac * OreExtension.X)
      ((OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X) * Q) := by
    rw [← hPc_emb']
    exact rightDivides_of_isSimilarBy k _ (isMonicOp_ne_zero k _ hPc_mon) hQsim
  rcases (rightDivides_iff k _).mp hdvd_PQ with ⟨R, hR⟩
  have hR_deg : opDeg k (ParamRatFunc k 2) R ≤ 1 := by
    have hPQ_deg : opDeg k (ParamRatFunc k 2)
        ((OreExtension.X ^ 2 + OreExtension.C A * OreExtension.X) * Q) ≤ 3 := by
      change opDeg k (ParamRatFunc k 2) (nonSimilarSeparableOp k * Q) ≤ 3
      rw [opDeg_mul k _ (isMonicOp_ne_zero k _ hmon) ((isSimilarBy_iff k _).mp hQsim).1]
      omega
    by_cases hR0 : R = 0
    · rw [hR0, opDeg_zero]; omega
    · rw [hR, opDeg_mul k _ hR0 (isMonicOp_ne_zero k _ (hPc_emb' ▸ hPc_mon)),
        ← hPc_emb', hPc_deg] at hPQ_deg
      omega
  obtain ⟨hb_ode, hc1_imp⟩ := second_order_intertwining_odes k A Ac a b R hR_deg (hQeq ▸ hR)
  have hdt_b_div : derivT k 2 (derivT k 2 b / yp) = 0 := by
    rw [derivation_div, hdt_yp]
    have hnum : yp * derivT k 2 (derivT k 2 b) - derivT k 2 b * -(A * yp) =
        yp * (derivT k 2 (derivT k 2 b) + A * derivT k 2 b) := by ring
    rw [hnum, hb_ode, mul_zero, zero_div]
  obtain ⟨u, hu⟩ := (mem_range_xRatFuncToParam_iff_derivT_eq_zero k 2 _).mpr hdt_b_div
  let X0 : XRatFunc k 2 := xVarX k 2 0
  let X1 : XRatFunc k 2 := xVarX k 2 1
  have hdb_eq : derivT k 2 b =
      xRatFuncToParam k 2 (u * X0) / (t + 1) + xRatFuncToParam k 2 (u * X1) / (t - 1) := by
    have h1 : derivT k 2 b = xRatFuncToParam k 2 u * yp := (div_eq_iff hyp_ne).mp hu.symm
    rw [h1]
    dsimp only [yp, ex2Yp, X0, X1]
    simp only [map_mul, xRatFuncToParam_xVarX]
    ring
  have hu0 : u = 0 := by
    have hpair := derivT_eq_simple_poles_imp_zero k b _ _ hdb_eq
    have hX0_ne : X0 ≠ 0 := by
      intro h0
      have hd := congrArg (derivXRatFunc k 2 0) h0
      rw [derivXRatFunc_xVarX_self, map_zero] at hd
      exact one_ne_zero hd
    exact (mul_eq_zero.mp hpair.1).resolve_right hX0_ne
  have hdb0 : derivT k 2 b = 0 := by
    rw [hu0, zero_mul, zero_mul, map_zero, zero_div, zero_div, add_zero] at hdb_eq
    exact hdb_eq
  obtain ⟨bX, hbX⟩ := (mem_range_xRatFuncToParam_iff_derivT_eq_zero k 2 b).mpr hdb0
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hg1 : gcrd k (ParamRatFunc k 2)
        (embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k))) Q = 1 :=
      ((isSimilarBy_iff k _).mp hQsim).2.1
    have hX_Pc : RightDivides k (ParamRatFunc k 2) OreExtension.X
        (embedOpT k 2 (evalOpAtX k 2 c (nonSimilarSeparableOp k))) :=
      (rightDivides_iff k _).mpr
        ⟨OreExtension.X + OreExtension.C Ac, by rw [hPc_emb', add_mul, sq]⟩
    have hX_Q : RightDivides k (ParamRatFunc k 2) OreExtension.X Q :=
      (rightDivides_iff k _).mpr ⟨OreExtension.C a, by rw [hQeq, hb0, map_zero, add_zero]⟩
    have hX_g : RightDivides k (ParamRatFunc k 2) (OreExtension.X : DiffOpK k 2) 1 := by
      rw [← hg1]
      exact ((isGcrd_iff k _).mp (gcrd_spec k _ (Or.inl (isMonicOp_ne_zero k _ hPc_mon)))).2.2.2
        OreExtension.X hX_Pc hX_Q
    have hle := opDeg_le_of_rightDivides k _ one_ne_zero hX_g
    rw [opDeg_X, opDeg_one] at hle
    omega
  have hc1_eq := hc1_imp hdb0
  have hycp_eq : ycp = linC / t2m1 := by
    dsimp only [ycp, linC]; rw [ht2m1_eq]; dsimp only [t]; field_simp [htp1_ne, htm1_ne]
  have hdt_c0 : derivT k 2 c₀K = 0 := Derivation.map_algebraMap _ _
  have hdt_c1 : derivT k 2 c₁K = 0 := Derivation.map_algebraMap _ _
  have hdt_linC : derivT k 2 linC = c₀K + c₁K := by
    dsimp only [linC, t]
    rw [map_add, Derivation.leibniz, hdt_c0, smul_zero, zero_add, map_sub, derivT_varT,
      Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, mul_one,
      Derivation.leibniz, hdt_c1, smul_zero, zero_add, map_add, derivT_varT,
      Derivation.map_one_eq_zero, add_zero, smul_eq_mul, mul_one]
  have hdt_ycp : derivT k 2 ycp = -(Ac * ycp) := by
    have ht2m1_ne' : t2m1 ≠ 0 := ht2m1_ne
    have hdt_t2m1' : derivT k 2 t2m1 = 2 * t := hdt_t2m1
    rw [hycp_eq, derivation_div, hdt_linC, hdt_t2m1']
    dsimp only [Ac]
    field_simp [ht2m1_ne', hlinC_ne']
    dsimp only [numC, linC, t2m1]
    ring
  let w : ParamRatFunc k 2 := a * ycp
  have hdw : derivT k 2 w = derivT k 2 a * ycp - a * Ac * ycp := by
    dsimp only [w]
    rw [Derivation.leibniz, hdt_ycp, smul_eq_mul, smul_eq_mul]
    ring
  have hd2w : derivT k 2 (derivT k 2 w) =
      (derivT k 2 (derivT k 2 a) - 2 * derivT k 2 a * Ac -
        a * derivT k 2 Ac + a * Ac ^ 2) * ycp := by
    rw [hdw, map_sub, Derivation.leibniz, hdt_ycp, Derivation.leibniz, hdt_ycp, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hw_ode : derivT k 2 (derivT k 2 w + b * ycp) + A * (derivT k 2 w + b * ycp) = 0 := by
    rw [map_add, hd2w, Derivation.leibniz, hdb0, hdt_ycp, smul_zero, add_zero, smul_eq_mul, hdw]
    have hfac : (derivT k 2 (derivT k 2 a) - 2 * derivT k 2 a * Ac - a * derivT k 2 Ac +
          a * Ac ^ 2) * ycp + b * -(Ac * ycp) +
          A * (derivT k 2 a * ycp - a * Ac * ycp + b * ycp) =
        ((derivT k 2 (derivT k 2 a) + A * derivT k 2 a + A * b) -
          (a * derivT k 2 Ac + (2 * derivT k 2 a + b + A * a - a * Ac) * Ac)) * ycp := by ring
    rw [hfac, hc1_eq, sub_self, zero_mul]
  have hdt_ratio : derivT k 2 ((derivT k 2 w + b * ycp) / yp) = 0 := by
    rw [derivation_div, hdt_yp]
    have hnum : yp * derivT k 2 (derivT k 2 w + b * ycp) -
        (derivT k 2 w + b * ycp) * -(A * yp) =
        yp * (derivT k 2 (derivT k 2 w + b * ycp) + A * (derivT k 2 w + b * ycp)) := by ring
    rw [hnum, hw_ode, mul_zero, zero_div]
  obtain ⟨dX, hdX⟩ := (mem_range_xRatFuncToParam_iff_derivT_eq_zero k 2 _).mpr hdt_ratio
  have hdw_poles : derivT k 2 w =
      xRatFuncToParam k 2 (dX * X0 - bX * algebraMap k (XRatFunc k 2) (c 0)) / (t + 1) +
      xRatFuncToParam k 2 (dX * X1 - bX * algebraMap k (XRatFunc k 2) (c 1)) / (t - 1) := by
    have h1 : derivT k 2 w + b * ycp = xRatFuncToParam k 2 dX * yp :=
      (div_eq_iff hyp_ne).mp hdX.symm
    have h2 : derivT k 2 w = xRatFuncToParam k 2 dX * yp - b * ycp := eq_sub_of_add_eq h1
    rw [h2, ← hbX]
    dsimp only [yp, ex2Yp, ycp, c₀K, c₁K, X0, X1]
    simp only [map_sub, map_mul, xRatFuncToParam_xVarX, AlgHom.commutes]
    ring
  have hres := derivT_eq_simple_poles_imp_zero k w _ _ hdw_poles
  have hbX_ne : bX ≠ 0 := fun h0 ↦ hb_ne (by rw [← hbX, h0, map_zero])
  have hdet0 : bX * (algebraMap k (XRatFunc k 2) (c 0) * X1 -
      algebraMap k (XRatFunc k 2) (c 1) * X0) = 0 := by
    linear_combination -X1 * hres.1 + X0 * hres.2
  have hlin_rel : algebraMap k (XRatFunc k 2) (c 0) * X1 -
      algebraMap k (XRatFunc k 2) (c 1) * X0 = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left hbX_ne
  have hc0_zero : c 0 = 0 := by
    have hd := congrArg (derivXRatFunc k 2 1) hlin_rel
    dsimp only [X0, X1] at hd
    rw [map_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      derivXRatFunc_xVarX_self, smul_eq_mul, mul_one,
      Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      derivXRatFunc_xVarX_of_ne k 2 (by decide : (0 : Fin 2) ≠ 1),
      smul_zero, sub_zero, map_zero] at hd
    exact (algebraMap k (XRatFunc k 2)).injective (hd.trans (map_zero _).symm)
  have hc1_zero : c 1 = 0 := by
    have hd := congrArg (derivXRatFunc k 2 0) hlin_rel
    dsimp only [X0, X1] at hd
    rw [map_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      derivXRatFunc_xVarX_of_ne k 2 (by decide : (1 : Fin 2) ≠ 0),
      smul_zero, zero_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_zero,
      add_zero, derivXRatFunc_xVarX_self, smul_eq_mul, mul_one, map_zero, neg_eq_zero] at hd
    exact (algebraMap k (XRatFunc k 2)).injective (hd.trans (map_zero _).symm)
  apply hc
  ext i
  fin_cases i
  · exact hc0_zero
  · exact hc1_zero

end Example2

end Papers.arxiv_2101_06576
