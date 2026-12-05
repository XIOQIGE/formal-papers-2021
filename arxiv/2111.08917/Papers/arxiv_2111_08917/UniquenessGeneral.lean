module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An, Nguyen Viet Phuong,
   "Non-Archimedean second main theorem sharing small functions", arXiv:2111.08917,
   https://arxiv.org/abs/2111.08917. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08917.SecondMainTheoremSmall
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Section 4: Auxiliary Function and General-Truncation Uniqueness Theorem

This module formalizes Section 4 of the paper on non-Archimedean small-function sharing:

* Auxiliary meromorphic functions `lm2T` and `lm2Q`, together with the 10-term expansion
  `lm2Q_eq_expanded`, denominator-clearing factorization `lm2T_eq_factor`, logarithmic-derivative
  decomposition `lm2T_eq_logDeriv`, and nonvanishing criterion `lm2T_ne_zero`.
* `lemma2`: For two distinct nonconstant meromorphic functions `f ≠ g` over an algebraically
  closed complete ultrametric field `K` of characteristic zero sharing `q` distinct small
  functions `a_1, ..., a_q` up to truncation levels `k_1, ..., k_q : ℕ∞`, and any 4-element
  subset `I ⊆ Fin q`, the truncated counting sum of `f` outside `I` is bounded by the
  higher-multiplicity tails of `f` and `g` on `I` up to small error terms.
* `sharing_reducedValence_bound`: Averaging `lemma2` over all 4-subsets for `q ≥ 5` gives the
  combined sharing inequality.
* `theorem2`: Uniqueness when `∑ j, (k_j + 1)⁻¹ < 2 * q * (q - 4) / (5 * (q + 4))`.

## Source correspondence

* `main.tex`:
  - Section 4, `\eqref{2.2}`–`\eqref{2.10}` (lines 306–360): `lm2T`, `lm2Q`, `lm2Q_eq_expanded`,
    `lm2T_eq_factor`, `lm2T_eq_logDeriv`, `lm2T_ne_zero`, proximity and pole bounds.
  - Section 4, Lemma `\ref{lm2}` (lines 291–363): `lemma2` (with `[CharZero K]`; see
    `README.md#formalization-notes`).
  - Section 4, `\eqref{th2.2}` (lines 388–391): `sharing_reducedValence_bound`.
  - Section 1 & 4, Theorem `\ref{th2}` (lines 97–100, 365–412): `theorem2` (with `[CharZero K]`).
-/

public section

namespace Papers.arxiv_2111_08917

open Filter PaperLib.NonarchimedeanNevanlinna Real Set
open scoped Topology Asymptotics ENNReal

section AuxiliaryAlgebra

variable {K : Type*} [NormedField K]

/-- Auxiliary meromorphic function `T` constructed for normalized targets `(0, ⊤, 1, a)`. -/
noncomputable def lm2T (f g a : MeromorphicFun K) : MeromorphicFun K :=
  (deriv f * (deriv a * g - a * deriv g) * (f - g)) /
      (f * (f - 1) * g * (g - a)) -
    (deriv g * (deriv a * f - a * deriv f) * (f - g)) /
      (g * (g - 1) * f * (f - a))

/-- Auxiliary numerator `Q` in the factored representation of `lm2T`. -/
noncomputable def lm2Q (f g a : MeromorphicFun K) : MeromorphicFun K :=
  deriv f * (deriv a * g - a * deriv g) * (f - a) * (g - 1) -
    deriv g * (deriv a * f - a * deriv f) * (g - a) * (f - 1)

/-- Defining formula for `lm2T`. -/
theorem lm2T_def (f g a : MeromorphicFun K) :
    lm2T f g a =
      (deriv f * (deriv a * g - a * deriv g) * (f - g)) /
          (f * (f - 1) * g * (g - a)) -
        (deriv g * (deriv a * f - a * deriv f) * (f - g)) /
          (g * (g - 1) * f * (f - a)) := by
  rw [lm2T]

/-- Defining formula for `lm2Q`. -/
theorem lm2Q_def (f g a : MeromorphicFun K) :
    lm2Q f g a =
      deriv f * (deriv a * g - a * deriv g) * (f - a) * (g - 1) -
        deriv g * (deriv a * f - a * deriv f) * (g - a) * (f - 1) := by
  rw [lm2Q]

/-- Ten-term polynomial expansion of `lm2Q f g a`. -/
theorem lm2Q_eq_expanded (f g a : MeromorphicFun K) :
    lm2Q f g a =
      deriv a * f * deriv f * g ^ 2 - deriv a * f * deriv f * g -
        a * (a - 1) * f * deriv f * deriv g - a * deriv a * deriv f * g ^ 2 +
        a * deriv a * deriv f * g - deriv a * f ^ 2 * g * deriv g +
        deriv a * f * g * deriv g + a * (a - 1) * deriv f * g * deriv g +
        a * deriv a * f ^ 2 * deriv g - a * deriv a * f * deriv g := by
  rw [lm2Q_def]; ring

/-- Factored rational expression for `lm2T f g a` in terms of `(f - g) * lm2Q f g a`. -/
theorem lm2T_eq_factor {f g a : MeromorphicFun K}
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0) :
    lm2T f g a =
      ((f - g) * lm2Q f g a) / (f * (f - 1) * (f - a) * g * (g - 1) * (g - a)) := by
  rw [lm2T_def, lm2Q_def]; field_simp

/-- Logarithmic-derivative decomposition of `lm2T f g a`. -/
theorem lm2T_eq_logDeriv {f g a : MeromorphicFun K}
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0) :
    lm2T f g a =
      (deriv (f - 1) / (f - 1)) * (deriv g / g - deriv (g - a) / (g - a)) -
        (deriv (f - 1) / (f - 1) - deriv f / f) *
          (deriv a - a * (deriv (g - a) / (g - a))) +
        (deriv (g - 1) / (g - 1)) * (deriv f / f - deriv (f - a) / (f - a)) -
        (deriv (g - 1) / (g - 1) - deriv g / g) *
          (deriv a - a * (deriv (f - a) / (f - a))) := by
  rw [lm2T_def, deriv_sub, deriv_sub, deriv_sub, deriv_sub, deriv_one, sub_zero, sub_zero]
  field_simp; ring

/-- Simplified product form of `lm2T f g a` when `a` is constant (`deriv a = 0`). -/
private theorem lm2T_eq_of_deriv_eq_zero {f g a : MeromorphicFun K}
    (hda : deriv a = 0)
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0) :
    lm2T f g a =
      (a * (1 - a) * deriv f * deriv g * (f - g) ^ 2) /
        (f * (f - 1) * g * (g - 1) * (f - a) * (g - a)) := by
  rw [lm2T_def, hda]; field_simp; ring

/-- Differential identity deduced from `lm2T f g a = 0` when `deriv a ≠ 0`. -/
private theorem logDeriv_sub_eq_of_lm2T_eq_zero {f g a : MeromorphicFun K}
    (hT : lm2T f g a = 0)
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0)
    (hfg : f ≠ g) (hda : deriv a ≠ 0) :
    (deriv f - deriv g) / (f - g) =
      ((1 - a) * deriv g * (deriv a * f - a * deriv f)) /
        (deriv a * g * (g - 1) * (f - a)) +
        deriv g / g := by
  have hfac := lm2T_eq_factor hf0 hf1 hfa hg0 hg1 hga
  rw [hT] at hfac
  have hden : f * (f - 1) * (f - a) * g * (g - 1) * (g - a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hf1) hfa) hg0) hg1) hga
  have hQ0 : lm2Q f g a = 0 := (mul_eq_zero.mp
    ((div_eq_zero_iff.mp hfac.symm).resolve_right hden)).resolve_left (sub_ne_zero.mpr hfg)
  rw [lm2Q_def] at hQ0
  field_simp; linear_combination hQ0

end AuxiliaryAlgebra

section OrderAndSmallHelpers

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma zero_le_divOrder_of_poleOrder_eq_zero {x : MeromorphicFun K} {z : K}
    (hx : poleOrder x z = 0) : (0 : ℤ) ≤ divOrder x z := by
  have := neg_poleOrder_le_divOrder x z; omega

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma order_eq_zero_of_divOrder {x : MeromorphicFun K} {z : K} (h : divOrder x z = 0) :
    zeroOrder x z = 0 ∧ poleOrder x z = 0 := by
  rw [zeroOrder_def, poleOrder_def, h]; exact ⟨rfl, rfl⟩

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_add_ge_of_terms {x y : MeromorphicFun K} (m : ℤ) {z : K}
    (hx : x ≠ 0 → m ≤ divOrder x z) (hy : y ≠ 0 → m ≤ divOrder y z) :
    x + y ≠ 0 → m ≤ divOrder (x + y) z := fun hxy ↦ by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_add] at hxy ⊢; exact hy hxy
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [add_zero] at hxy ⊢; exact hx hxy
  exact (le_min (hx hx0) (hy hy0)).trans (divOrder_add_ge hx0 hy0 hxy z)

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_sub_ge_of_terms {x y : MeromorphicFun K} (m : ℤ) {z : K}
    (hx : x ≠ 0 → m ≤ divOrder x z) (hy : y ≠ 0 → m ≤ divOrder y z) :
    x - y ≠ 0 → m ≤ divOrder (x - y) z := fun hxy ↦ by
  rw [sub_eq_add_neg] at hxy ⊢
  exact divOrder_add_ge_of_terms m hx
    (fun hy0 ↦ by rw [divOrder_neg]; exact hy (neg_ne_zero.mp hy0)) hxy

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_mul_ge_of_terms {x y : MeromorphicFun K} {m n d : ℤ} {z : K}
    (hx : x ≠ 0 → m ≤ divOrder x z) (hy : y ≠ 0 → n ≤ divOrder y z) (hd : d ≤ m + n) :
    x * y ≠ 0 → d ≤ divOrder (x * y) z := fun hxy ↦ by
  obtain ⟨hx0, hy0⟩ := mul_ne_zero_iff.mp hxy
  rw [divOrder_mul hx0 hy0 z]
  have h1 := hx hx0; have h2 := hy hy0; omega

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_sub_eq_min_zero {u w : MeromorphicFun K} {z : K}
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) (hw : divOrder w z = 0) (hu : divOrder u z ≠ 0) :
    divOrder (u - w) z = min (divOrder u z) 0 := by
  rw [divOrder_sub_eq_min hu0 hw0 z (by rw [hw]; exact hu), hw]

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_mul6 {u₁ u₂ u₃ u₄ u₅ u₆ : MeromorphicFun K} {z : K}
    (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (h₄ : u₄ ≠ 0) (h₅ : u₅ ≠ 0) (h₆ : u₆ ≠ 0) :
    u₁ * u₂ * u₃ * u₄ * u₅ * u₆ ≠ 0 ∧
      divOrder (u₁ * u₂ * u₃ * u₄ * u₅ * u₆) z =
        divOrder u₁ z + divOrder u₂ z + divOrder u₃ z +
          divOrder u₄ z + divOrder u₅ z + divOrder u₆ z := by
  have h12 := mul_ne_zero h₁ h₂
  have h123 := mul_ne_zero h12 h₃
  have h1234 := mul_ne_zero h123 h₄
  have h12345 := mul_ne_zero h1234 h₅
  refine ⟨mul_ne_zero h12345 h₆, ?_⟩
  rw [divOrder_mul h12345 h₆ z, divOrder_mul h1234 h₅ z, divOrder_mul h123 h₄ z,
    divOrder_mul h12 h₃ z, divOrder_mul h₁ h₂ z]

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_regular_shift {u w : MeromorphicFun K} {z : K}
    (hw : w ≠ 0) (huw : 0 < zeroOrder (u - w) z)
    (hwz : zeroOrder w z = 0) (hwp : poleOrder w z = 0) :
    divOrder u z = 0 := by
  have huw0 : u - w ≠ 0 := fun h0 ↦ by rw [h0, zeroOrder_zero] at huw; omega
  have hpos : 0 < divOrder (u - w) z := by rw [zeroOrder_def] at huw; omega
  have hw0 : divOrder w z = 0 := by rw [divOrder_eq_zeroOrder_sub_poleOrder, hwz, hwp]; rfl
  rw [show u = (u - w) + w by ring, divOrder_add_eq_min huw0 hw z (by omega), hw0,
    min_eq_right hpos.le]

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma poleOrder_add_eq_zero_of_eq_zero {x y : MeromorphicFun K} {z : K}
    (hx : poleOrder x z = 0) (hy : poleOrder y z = 0) : poleOrder (x + y) z = 0 :=
  Nat.eq_zero_of_le_zero ((poleOrder_add_le_max x y z).trans (by rw [hx, hy, max_self]))

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma poleOrder_sub_eq_zero_of_eq_zero {x y : MeromorphicFun K} {z : K}
    (hx : poleOrder x z = 0) (hy : poleOrder y z = 0) : poleOrder (x - y) z = 0 :=
  Nat.eq_zero_of_le_zero ((poleOrder_sub_le_max x y z).trans (by rw [hx, hy, max_self]))

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma poleOrder_mul_eq_zero_of_eq_zero {x y : MeromorphicFun K} {z : K}
    (hx : poleOrder x z = 0) (hy : poleOrder y z = 0) : poleOrder (x * y) z = 0 :=
  Nat.eq_zero_of_le_zero ((poleOrder_mul_le x y z).trans (by rw [hx, hy]))

private lemma target_factors_ne_zero {f a : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hfa : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    f ≠ 0 ∧ f - 1 ≠ 0 ∧ f - a ≠ 0 := by
  have hf1 : IsSmallFun f ((1 : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
    isSmallFun_one hf
  exact ⟨fun h ↦ hf (h ▸ isConst_zero),
    fun h ↦ not_isSmallFun_self hf ((sub_eq_zero.mp h) ▸ hf1),
    fun h ↦ not_isSmallFun_self hf ((sub_eq_zero.mp h) ▸ hfa)⟩

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_sub_pos_of_common_zero {f g b : MeromorphicFun K} {z : K}
    (hfg : f ≠ g) (hzf : 0 < zeroOrder (f - b) z) (hzg : 0 < zeroOrder (g - b) z) :
    0 < divOrder (f - g) z := by
  have hfb0 : f - b ≠ 0 := fun h ↦ by rw [h, zeroOrder_zero] at hzf; omega
  have hgb0 : g - b ≠ 0 := fun h ↦ by rw [h, zeroOrder_zero] at hzg; omega
  have hfb_pos : 0 < divOrder (f - b) z := by rw [zeroOrder_def] at hzf; omega
  have hgb_pos : 0 < divOrder (g - b) z := by rw [zeroOrder_def] at hzg; omega
  rw [show f - g = (f - b) - (g - b) by ring]
  exact (lt_min hfb_pos hgb_pos).trans_le (divOrder_sub_ge hfb0 hgb0 (by
    rw [show (f - b) - (g - b) = f - g by ring]; exact sub_ne_zero.mpr hfg) z)

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_targets_eq_zero_of_zero {u a b : MeromorphicFun K} {z : K}
    (hb0 : b ≠ 0) (hzu : 0 < zeroOrder (u - b) z)
    (hap : poleOrder a z = 0) (hbp : poleOrder b z = 0) (hbz : zeroOrder b z = 0)
    (h1 : b ≠ 1 → zeroOrder (b - 1) z = 0) (ha : b ≠ a → zeroOrder (b - a) z = 0) :
    divOrder u z = 0 ∧ (b ≠ 1 → divOrder (u - 1) z = 0) ∧
      (b ≠ a → divOrder (u - a) z = 0) := by
  have hshift : ∀ {w : MeromorphicFun K}, b ≠ w → poleOrder w z = 0 →
      zeroOrder (b - w) z = 0 → divOrder (u - w) z = 0 := fun hbw hwp hzw ↦
    divOrder_regular_shift (sub_ne_zero.mpr hbw)
      (by rwa [sub_sub_sub_cancel_right]) hzw (poleOrder_sub_eq_zero_of_eq_zero hbp hwp)
  exact ⟨divOrder_regular_shift hb0 hzu hbz hbp,
    fun hb1 ↦ hshift hb1 (poleOrder_one z) (h1 hb1),
    fun hba ↦ hshift hba hap (ha hba)⟩

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
private noncomputable def normTarget (a : MeromorphicFun K) : Fin 4 → WithTop (MeromorphicFun K)
  | 0 => ((0 : MeromorphicFun K) : WithTop _)
  | 1 => ⊤
  | 2 => ((1 : MeromorphicFun K) : WithTop _)
  | 3 => a

end OrderAndSmallHelpers

section AuxiliaryNonvanishingAndBounds

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Nonvanishing of `lm2T f g a` under the normalized sharing setup with a regular common zero
`z₀` of `f - b` and `g - b`. -/
theorem lm2T_ne_zero [CharZero K] {f g a b : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst) (hfg : f ≠ g)
    (hfa : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hga : IsSmallFun g (a : WithTop (MeromorphicFun K)))
    (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hba : b ≠ a)
    {z₀ : K}
    (hzf : 0 < zeroOrder (f - b) z₀) (hzg : 0 < zeroOrder (g - b) z₀)
    (hap : poleOrder a z₀ = 0) (hdaz : zeroOrder (deriv a) z₀ = 0)
    (hbp : poleOrder b z₀ = 0) (hbz : zeroOrder b z₀ = 0)
    (hb1z : zeroOrder (b - 1) z₀ = 0) (hbaz : zeroOrder (b - a) z₀ = 0) :
    lm2T f g a ≠ 0 := by
  obtain ⟨hf0, hf1, hfa0⟩ := target_factors_ne_zero hf hfa
  obtain ⟨hg0, hg1, hga0⟩ := target_factors_ne_zero hg hga
  by_cases hac : a.IsConst
  · obtain ⟨c, rfl⟩ := isConst_def.mp hac
    rw [lm2T_eq_of_deriv_eq_zero (deriv_algebraMap c) hf0 hf1 hfa0 hg0 hg1 hga0]
    have hnum : algebraMap K (MeromorphicFun K) c *
        (1 - algebraMap K (MeromorphicFun K) c) * deriv f * deriv g * (f - g) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 (sub_ne_zero.mpr ha1.symm))
        (fun h ↦ hf ((deriv_eq_zero_iff f).mp h)))
        (fun h ↦ hg ((deriv_eq_zero_iff g).mp h))) (pow_ne_zero 2 (sub_ne_zero.mpr hfg))
    have hden := (divOrder_mul6 hf0 hf1 hg0 hg1 hfa0 hga0 (z := z₀)).1
    exact div_ne_zero hnum (by rwa [show f * (f - 1) * g * (g - 1) *
      (f - algebraMap K (MeromorphicFun K) c) * (g - algebraMap K (MeromorphicFun K) c) =
      f * (f - 1) * g * (g - 1) * (f - algebraMap K (MeromorphicFun K) c) *
        (g - algebraMap K (MeromorphicFun K) c) from rfl])
  · intro hT0
    have hda : deriv a ≠ 0 := fun h ↦ hac ((deriv_eq_zero_iff a).mp h)
    have h26 := logDeriv_sub_eq_of_lm2T_eq_zero hT0 hf0 hf1 hfa0 hg0 hg1 hga0 hfg hda
    have hfg_pos := divOrder_sub_pos_of_common_zero hfg hzf hzg
    have hlhs_p : poleOrder ((deriv f - deriv g) / (f - g)) z₀ = 1 := by
      rw [← deriv_sub, poleOrder_deriv_div_self]; split_ifs with h0 <;> [omega; rfl]
    obtain ⟨hdivf, -, hdivfa_fn⟩ := divOrder_targets_eq_zero_of_zero hb0 hzf hap hbp hbz
      (fun _ ↦ hb1z) (fun _ ↦ hbaz)
    obtain ⟨hdivg, hdivg1_fn, -⟩ := divOrder_targets_eq_zero_of_zero hb0 hzg hap hbp hbz
      (fun _ ↦ hb1z) (fun _ ↦ hbaz)
    obtain ⟨_, hpf⟩ := order_eq_zero_of_divOrder hdivf
    obtain ⟨hzg0, hpg⟩ := order_eq_zero_of_divOrder hdivg
    obtain ⟨hzg1, _⟩ := order_eq_zero_of_divOrder (hdivg1_fn hb1)
    obtain ⟨hzfa, _⟩ := order_eq_zero_of_divOrder (hdivfa_fn hba)
    have hpdf := poleOrder_deriv_of_poleOrder_eq_zero hpf
    have hpdg := poleOrder_deriv_of_poleOrder_eq_zero hpg
    have hpda := poleOrder_deriv_of_poleOrder_eq_zero hap
    have hnum_p : poleOrder ((1 - a) * deriv g * (deriv a * f - a * deriv f)) z₀ = 0 :=
      poleOrder_mul_eq_zero_of_eq_zero
        (poleOrder_mul_eq_zero_of_eq_zero
          (poleOrder_sub_eq_zero_of_eq_zero (poleOrder_one z₀) hap) hpdg)
        (poleOrder_sub_eq_zero_of_eq_zero (poleOrder_mul_eq_zero_of_eq_zero hpda hpf)
          (poleOrder_mul_eq_zero_of_eq_zero hap hpdf))
    have hden_z : zeroOrder (deriv a * g * (g - 1) * (f - a)) z₀ = 0 := by
      have h1 := zeroOrder_mul_le (deriv a * g * (g - 1)) (f - a) z₀
      have h2 := zeroOrder_mul_le (deriv a * g) (g - 1) z₀
      have h3 := zeroOrder_mul_le (deriv a) g z₀
      omega
    have hrhs_p : poleOrder (((1 - a) * deriv g * (deriv a * f - a * deriv f)) /
        (deriv a * g * (g - 1) * (f - a)) + deriv g / g) z₀ = 0 :=
      poleOrder_add_eq_zero_of_eq_zero
        (Nat.eq_zero_of_le_zero ((poleOrder_div_le _ _ z₀).trans (by rw [hnum_p, hden_z])))
        (Nat.eq_zero_of_le_zero ((poleOrder_div_le (deriv g) g z₀).trans (by rw [hpdg, hzg0])))
    rw [h26, hrhs_p] at hlhs_p; omega

/-- Proximity bound for `lm2T f g a`: `m(r, lm2T f g a) ≤ S(r, f)`. -/
private theorem normalized_proximity_lm2T [CharZero K] {f g a : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (hfa : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hga : IsSmallFun g (a : WithTop (MeromorphicFun K))) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop, proximity (lm2T f g a) r ≤ S r := by
  obtain ⟨hf0, hf1, hfa0⟩ := target_factors_ne_zero hf hfa
  obtain ⟨hg0, hg1, hga0⟩ := target_factors_ne_zero hg hga
  refine ⟨fun r ↦ 2 * (proximity (deriv a) r + proximity a r),
    (hfa.deriv.proximity.add hfa.proximity).const_mul 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  rw [lm2T_eq_logDeriv hf0 hf1 hfa0 hg0 hg1 hga0]
  have hlog : ∀ u : MeromorphicFun K, proximity (deriv u / u) r = 0 := fun u ↦
    proximity_deriv_div_self_eq_zero u hr
  have hsub0 : ∀ {u v : MeromorphicFun K},
      proximity u r = 0 → proximity v r = 0 → proximity (u - v) r = 0 := fun hu hv ↦
    le_antisymm ((proximity_sub_le _ _ hrpos).trans (by linarith)) (proximity_nonneg _ r)
  have htA : ∀ u₁ u₂ u₃ : MeromorphicFun K,
      proximity ((deriv u₁ / u₁) * (deriv u₂ / u₂ - deriv u₃ / u₃)) r ≤ 0 := fun u₁ u₂ u₃ ↦
    (proximity_mul_le _ _ hrpos).trans (by rw [hlog u₁, hsub0 (hlog u₂) (hlog u₃), add_zero])
  have htB : ∀ u₁ u₂ u₃ : MeromorphicFun K,
      proximity ((deriv u₁ / u₁ - deriv u₂ / u₂) * (deriv a - a * (deriv u₃ / u₃))) r ≤
        proximity (deriv a) r + proximity a r := fun u₁ u₂ u₃ ↦
    (proximity_mul_le _ _ hrpos).trans (by
      rw [hsub0 (hlog u₁) (hlog u₂), zero_add]
      exact (proximity_sub_le _ _ hrpos).trans
        (add_le_add le_rfl ((proximity_mul_le _ _ hrpos).trans (by rw [hlog u₃, add_zero]))))
  have h12 := (proximity_sub_le _ _ hrpos).trans
    (add_le_add (htA (f - 1) g (g - a)) (htB (f - 1) f (g - a)))
  have h123 := (proximity_add_le _ _ hrpos).trans (add_le_add h12 (htA (g - 1) f (f - a)))
  have h1234 := (proximity_sub_le _ _ hrpos).trans (add_le_add h123 (htB (g - 1) g (f - a)))
  linarith

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma poleOrder_lm2T_eq_zero_of_divOrder
    {f g a : MeromorphicFun K} {z : K}
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0)
    {dQ dD : ℤ}
    (hfg_ord : f - g ≠ 0 → dD - dQ ≤ divOrder (f - g) z)
    (hQ_ord : lm2Q f g a ≠ 0 → dQ ≤ divOrder (lm2Q f g a) z)
    (hD_ord : divOrder (f * (f - 1) * (f - a) * g * (g - 1) * (g - a)) z ≤ dD) :
    poleOrder (lm2T f g a) z = 0 := by
  rcases eq_or_ne (lm2T f g a) 0 with h0 | hT
  · rw [h0, poleOrder_zero]
  rw [lm2T_eq_factor hf0 hf1 hfa hg0 hg1 hga] at hT ⊢
  have hden0 := (divOrder_mul6 hf0 hf1 hfa hg0 hg1 hga (z := z)).1
  have hnum0 : (f - g) * lm2Q f g a ≠ 0 := fun h0 ↦ hT (by rw [h0, zero_div])
  obtain ⟨hfg0, hQ0⟩ := mul_ne_zero_iff.mp hnum0
  have hdiv : 0 ≤ divOrder (((f - g) * lm2Q f g a) /
      (f * (f - 1) * (f - a) * g * (g - 1) * (g - a))) z := by
    rw [divOrder_div hnum0 hden0 z, divOrder_mul hfg0 hQ0 z]
    have h1 := hfg_ord hfg0; have h2 := hQ_ord hQ0; omega
  rw [poleOrder_def]; omega

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma divOrder_lm2Q_term_ge {c u₁ u₂ u₃ u₄ : MeromorphicFun K} {z : K}
    (hc : poleOrder c z = 0) {d₁ d₂ d₃ d₄ : ℤ} (d : ℤ)
    (h₁ : u₁ ≠ 0 → d₁ ≤ divOrder u₁ z) (h₂ : u₂ ≠ 0 → d₂ ≤ divOrder u₂ z)
    (h₃ : u₃ ≠ 0 → d₃ ≤ divOrder u₃ z) (h₄ : u₄ ≠ 0 → d₄ ≤ divOrder u₄ z)
    (hd : d ≤ d₁ + d₂ + d₃ + d₄) :
    c * u₁ * u₂ * u₃ * u₄ ≠ 0 → d ≤ divOrder (c * u₁ * u₂ * u₃ * u₄) z := fun hne ↦
  divOrder_mul_ge_of_terms
    (divOrder_mul_ge_of_terms
      (divOrder_mul_ge_of_terms
        (divOrder_mul_ge_of_terms (fun _ ↦ zero_le_divOrder_of_poleOrder_eq_zero hc) h₁ le_rfl)
        h₂ le_rfl)
      h₃ le_rfl)
    h₄ (by omega) hne

private lemma divOrder_lm2Q_expanded_ge [CharZero K] {f g a : MeromorphicFun K} {z : K}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hap : poleOrder a z = 0)
    {df dg d : ℤ} (hdf : divOrder f z = df) (hdg : divOrder g z = dg)
    (hdf_ne : df ≠ 0) (hdg_ne : dg ≠ 0)
    (ht1 : d ≤ df + (df - 1) + 2 * dg) (ht3 : d ≤ df + (df - 1) + (dg - 1))
    (ht5 : d ≤ (df - 1) + dg) (ht8 : d ≤ (df - 1) + dg + (dg - 1)) :
    lm2Q f g a ≠ 0 → d ≤ divOrder (lm2Q f g a) z := by
  rw [lm2Q_eq_expanded]
  have hpda := poleOrder_deriv_of_poleOrder_eq_zero hap
  have hpa1 := poleOrder_mul_eq_zero_of_eq_zero hap
    (poleOrder_sub_eq_zero_of_eq_zero hap (poleOrder_one z))
  have hpada := poleOrder_mul_eq_zero_of_eq_zero hap hpda
  have h_f : f ≠ 0 → df ≤ divOrder f z := fun _ ↦ by rw [hdf]
  have h_g : g ≠ 0 → dg ≤ divOrder g z := fun _ ↦ by rw [hdg]
  have h_f2 : f ^ 2 ≠ 0 → 2 * df ≤ divOrder (f ^ 2) z := fun _ ↦ by
    rw [divOrder_pow, hdf]; omega
  have h_g2 : g ^ 2 ≠ 0 → 2 * dg ≤ divOrder (g ^ 2) z := fun _ ↦ by
    rw [divOrder_pow, hdg]; omega
  have h_df : deriv f ≠ 0 → df - 1 ≤ divOrder (deriv f) z := fun _ ↦ by
    rw [divOrder_deriv_of_ne_zero hf0 (by rw [hdf]; exact hdf_ne), hdf]
  have h_dg : deriv g ≠ 0 → dg - 1 ≤ divOrder (deriv g) z := fun _ ↦ by
    rw [divOrder_deriv_of_ne_zero hg0 (by rw [hdg]; exact hdg_ne), hdg]
  have h_1 : (1 : MeromorphicFun K) ≠ 0 → (0 : ℤ) ≤ divOrder (1 : MeromorphicFun K) z :=
    fun _ ↦ by rw [divOrder_one]
  have u1 := divOrder_lm2Q_term_ge hpda d h_f h_df h_g2 h_1 (by omega)
  have u2 := divOrder_lm2Q_term_ge hpda d h_f h_df h_g h_1 (by omega)
  have u3 := divOrder_lm2Q_term_ge hpa1 d h_f h_df h_dg h_1 (by omega)
  have u4 := divOrder_lm2Q_term_ge hpada d h_df h_g2 h_1 h_1 (by omega)
  have u5 := divOrder_lm2Q_term_ge hpada d h_df h_g h_1 h_1 (by omega)
  have u6 := divOrder_lm2Q_term_ge hpda d h_f2 h_g h_dg h_1 (by omega)
  have u7 := divOrder_lm2Q_term_ge hpda d h_f h_g h_dg h_1 (by omega)
  have u8 := divOrder_lm2Q_term_ge hpa1 d h_df h_g h_dg h_1 (by omega)
  have u9 := divOrder_lm2Q_term_ge hpada d h_f2 h_dg h_1 h_1 (by omega)
  have u10 := divOrder_lm2Q_term_ge hpada d h_f h_dg h_1 h_1 (by omega)
  simp only [mul_one] at u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  exact divOrder_sub_ge_of_terms d (divOrder_add_ge_of_terms d (divOrder_add_ge_of_terms d
    (divOrder_add_ge_of_terms d (divOrder_sub_ge_of_terms d (divOrder_add_ge_of_terms d
      (divOrder_sub_ge_of_terms d (divOrder_sub_ge_of_terms d (divOrder_sub_ge_of_terms d u1 u2)
        u3) u4) u5) u6) u7) u8) u9) u10

private lemma poleOrder_lm2T_same_target_eq_zero [CharZero K] {f g a : MeromorphicFun K} {z : K}
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hap : poleOrder a z = 0) (haz : zeroOrder a z = 0) (ha1z : zeroOrder (a - 1) z = 0)
    (hsame : (0 < poleOrder f z ∧ 0 < poleOrder g z) ∨
      (0 < zeroOrder f z ∧ 0 < zeroOrder g z) ∨
      (0 < zeroOrder (f - 1) z ∧ 0 < zeroOrder (g - 1) z) ∨
      (0 < zeroOrder (f - a) z ∧ 0 < zeroOrder (g - a) z)) :
    poleOrder (lm2T f g a) z = 0 := by
  have hpda := poleOrder_deriv_of_poleOrder_eq_zero hap
  have hadiv : divOrder a z = 0 := by rw [divOrder_eq_zeroOrder_sub_poleOrder, haz, hap]; rfl
  have hden_eq := (divOrder_mul6 hf0 hf1 hfa hg0 hg1 hga (z := z)).2
  rcases hsame with ⟨hpf, hpg⟩ | ⟨hzf, hzg⟩ | ⟨hzf1, hzg1⟩ | ⟨hzfa, hzga⟩
  · set p := poleOrder f z; set q := poleOrder g z
    have hzf0 := (zeroOrder_eq_zero_or_poleOrder_eq_zero f z).resolve_right hpf.ne'
    have hzg0 := (zeroOrder_eq_zero_or_poleOrder_eq_zero g z).resolve_right hpg.ne'
    have hdf : divOrder f z = -(p : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hzf0, Nat.cast_zero, zero_sub]
    have hdg : divOrder g z = -(q : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hzg0, Nat.cast_zero, zero_sub]
    have hdf1 : divOrder (f - 1) z = -(p : ℤ) := by
      rw [divOrder_sub_eq_min_zero hf0 one_ne_zero (divOrder_one z) (by rw [hdf]; omega), hdf]
      omega
    have hdg1 : divOrder (g - 1) z = -(q : ℤ) := by
      rw [divOrder_sub_eq_min_zero hg0 one_ne_zero (divOrder_one z) (by rw [hdg]; omega), hdg]
      omega
    have hdfa : divOrder (f - a) z = -(p : ℤ) := by
      rw [divOrder_sub_eq_min_zero hf0 ha0 hadiv (by rw [hdf]; omega), hdf]; omega
    have hdga : divOrder (g - a) z = -(q : ℤ) := by
      rw [divOrder_sub_eq_min_zero hg0 ha0 hadiv (by rw [hdg]; omega), hdg]; omega
    refine poleOrder_lm2T_eq_zero_of_divOrder hf0 hf1 hfa hg0 hg1 hga
      (dQ := -2 * (p : ℤ) - 2 * (q : ℤ) - 1) (dD := -3 * (p : ℤ) - 3 * (q : ℤ)) ?_ ?_ ?_
    · intro hfg0; have := divOrder_sub_ge hf0 hg0 hfg0 z; rw [hdf, hdg] at this; omega
    · exact divOrder_lm2Q_expanded_ge hf0 hg0 hap hdf hdg (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · rw [hden_eq, hdf, hdf1, hdfa, hdg, hdg1, hdga]; omega
  · set p := zeroOrder f z; set q := zeroOrder g z
    have hpf0 := (zeroOrder_eq_zero_or_poleOrder_eq_zero f z).resolve_left hzf.ne'
    have hpg0 := (zeroOrder_eq_zero_or_poleOrder_eq_zero g z).resolve_left hzg.ne'
    have hdf : divOrder f z = (p : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hpf0, Nat.cast_zero, sub_zero]
    have hdg : divOrder g z = (q : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hpg0, Nat.cast_zero, sub_zero]
    have hdf1 : divOrder (f - 1) z = 0 := by
      rw [divOrder_sub_eq_min_zero hf0 one_ne_zero (divOrder_one z) (by rw [hdf]; omega), hdf]
      omega
    have hdg1 : divOrder (g - 1) z = 0 := by
      rw [divOrder_sub_eq_min_zero hg0 one_ne_zero (divOrder_one z) (by rw [hdg]; omega), hdg]
      omega
    have hdfa : divOrder (f - a) z = 0 := by
      rw [divOrder_sub_eq_min_zero hf0 ha0 hadiv (by rw [hdf]; omega), hdf]; omega
    have hdga : divOrder (g - a) z = 0 := by
      rw [divOrder_sub_eq_min_zero hg0 ha0 hadiv (by rw [hdg]; omega), hdg]; omega
    refine poleOrder_lm2T_eq_zero_of_divOrder hf0 hf1 hfa hg0 hg1 hga
      (dQ := (p : ℤ) + (q : ℤ) - 1) (dD := (p : ℤ) + (q : ℤ)) ?_ ?_ ?_
    · intro hfg0; have := divOrder_sub_ge hf0 hg0 hfg0 z; rw [hdf, hdg] at this; omega
    · exact divOrder_lm2Q_expanded_ge hf0 hg0 hap hdf hdg (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · rw [hden_eq, hdf, hdf1, hdfa, hdg, hdg1, hdga]; omega
  · set p := zeroOrder (f - 1) z; set q := zeroOrder (g - 1) z
    have hpf1 := (zeroOrder_eq_zero_or_poleOrder_eq_zero (f - 1) z).resolve_left hzf1.ne'
    have hpg1 := (zeroOrder_eq_zero_or_poleOrder_eq_zero (g - 1) z).resolve_left hzg1.ne'
    have hdf1 : divOrder (f - 1) z = (p : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hpf1, Nat.cast_zero, sub_zero]
    have hdg1 : divOrder (g - 1) z = (q : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hpg1, Nat.cast_zero, sub_zero]
    have h1az : 1 ≠ a → zeroOrder (1 - a) z = 0 := fun _ ↦ by
      rw [show (1 : MeromorphicFun K) - a = -(a - 1) by ring, zeroOrder_neg]; exact ha1z
    obtain ⟨hdf, -, hdfa_fn⟩ := divOrder_targets_eq_zero_of_zero one_ne_zero hzf1 hap
      (poleOrder_one z) (zeroOrder_one z) (fun h ↦ absurd rfl h) h1az
    obtain ⟨hdg, -, hdga_fn⟩ := divOrder_targets_eq_zero_of_zero one_ne_zero hzg1 hap
      (poleOrder_one z) (zeroOrder_one z) (fun h ↦ absurd rfl h) h1az
    have hdfa := hdfa_fn ha1.symm; have hdga := hdga_fn ha1.symm
    have h_au : ∀ {u : MeromorphicFun K}, poleOrder u z = 0 →
        deriv a * u - a * deriv u ≠ 0 → (0 : ℤ) ≤ divOrder (deriv a * u - a * deriv u) z :=
      fun hpu _ ↦ zero_le_divOrder_of_poleOrder_eq_zero (poleOrder_sub_eq_zero_of_eq_zero
        (poleOrder_mul_eq_zero_of_eq_zero hpda hpu)
        (poleOrder_mul_eq_zero_of_eq_zero hap (poleOrder_deriv_of_poleOrder_eq_zero hpu)))
    refine poleOrder_lm2T_eq_zero_of_divOrder hf0 hf1 hfa hg0 hg1 hga
      (dQ := (p : ℤ) + (q : ℤ) - 1) (dD := (p : ℤ) + (q : ℤ)) ?_ ?_ ?_
    · intro hfg0; rw [show f - g = (f - 1) - (g - 1) by ring] at hfg0 ⊢
      have := divOrder_sub_ge hf1 hg1 hfg0 z; rw [hdf1, hdg1] at this; omega
    · rw [lm2Q_def]
      have h_df : deriv f ≠ 0 → (p : ℤ) - 1 ≤ divOrder (deriv f) z := fun _ ↦ by
        rw [show deriv f = deriv (f - 1) by rw [deriv_sub, deriv_one, sub_zero],
          divOrder_deriv_of_ne_zero hf1 (by rw [hdf1]; omega), hdf1]
      have h_dg : deriv g ≠ 0 → (q : ℤ) - 1 ≤ divOrder (deriv g) z := fun _ ↦ by
        rw [show deriv g = deriv (g - 1) by rw [deriv_sub, deriv_one, sub_zero],
          divOrder_deriv_of_ne_zero hg1 (by rw [hdg1]; omega), hdg1]
      have u1 := divOrder_lm2Q_term_ge (poleOrder_one z) ((p : ℤ) + (q : ℤ) - 1) h_df
        (h_au (order_eq_zero_of_divOrder hdg).2) (fun _ ↦ by rw [hdfa])
        (fun _ ↦ by rw [hdg1]) (by omega)
      have u2 := divOrder_lm2Q_term_ge (poleOrder_one z) ((p : ℤ) + (q : ℤ) - 1) h_dg
        (h_au (order_eq_zero_of_divOrder hdf).2) (fun _ ↦ by rw [hdga])
        (fun _ ↦ by rw [hdf1]) (by omega)
      simp only [one_mul] at u1 u2
      exact divOrder_sub_ge_of_terms ((p : ℤ) + (q : ℤ) - 1) u1 u2
    · rw [hden_eq, hdf, hdf1, hdfa, hdg, hdg1, hdga]; omega
  · set p := zeroOrder (f - a) z; set q := zeroOrder (g - a) z
    have hpfa := (zeroOrder_eq_zero_or_poleOrder_eq_zero (f - a) z).resolve_left hzfa.ne'
    have hpga := (zeroOrder_eq_zero_or_poleOrder_eq_zero (g - a) z).resolve_left hzga.ne'
    have hdfa : divOrder (f - a) z = (p : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hpfa, Nat.cast_zero, sub_zero]
    have hdga : divOrder (g - a) z = (q : ℤ) := by
      rw [divOrder_eq_zeroOrder_sub_poleOrder, hpga, Nat.cast_zero, sub_zero]
    obtain ⟨hdf, hdf1_fn, -⟩ := divOrder_targets_eq_zero_of_zero ha0 hzfa hap hap haz
      (fun _ ↦ ha1z) (fun h ↦ absurd rfl h)
    obtain ⟨hdg, hdg1_fn, -⟩ := divOrder_targets_eq_zero_of_zero ha0 hzga hap hap haz
      (fun _ ↦ ha1z) (fun h ↦ absurd rfl h)
    have hdf1 := hdf1_fn ha1; have hdg1 := hdg1_fn ha1
    have h_au : ∀ {u : MeromorphicFun K} {m : ℕ}, u - a ≠ 0 → divOrder (u - a) z = (m : ℤ) →
        0 < m → deriv a * u - a * deriv u ≠ 0 →
        (m : ℤ) - 1 ≤ divOrder (deriv a * u - a * deriv u) z := by
      intro u m hua hdua hm
      rw [show deriv a * u - a * deriv u = deriv a * (u - a) - a * deriv (u - a) by
        rw [deriv_sub]; ring]
      exact divOrder_sub_ge_of_terms ((m : ℤ) - 1)
        (divOrder_mul_ge_of_terms
          (fun _ ↦ zero_le_divOrder_of_poleOrder_eq_zero hpda) (fun _ ↦ by rw [hdua]) (by omega))
        (divOrder_mul_ge_of_terms
          (fun _ ↦ zero_le_divOrder_of_poleOrder_eq_zero hap)
          (fun _ ↦ by rw [divOrder_deriv_of_ne_zero hua (by rw [hdua]; omega), hdua]) (by omega))
    refine poleOrder_lm2T_eq_zero_of_divOrder hf0 hf1 hfa hg0 hg1 hga
      (dQ := (p : ℤ) + (q : ℤ) - 1) (dD := (p : ℤ) + (q : ℤ)) ?_ ?_ ?_
    · intro hfg0; rw [show f - g = (f - a) - (g - a) by ring] at hfg0 ⊢
      have := divOrder_sub_ge hfa hga hfg0 z; rw [hdfa, hdga] at this; omega
    · rw [lm2Q_def]
      have h_df : deriv f ≠ 0 → (0 : ℤ) ≤ divOrder (deriv f) z := fun _ ↦
        zero_le_divOrder_of_poleOrder_eq_zero
          (poleOrder_deriv_of_poleOrder_eq_zero (order_eq_zero_of_divOrder hdf).2)
      have h_dg : deriv g ≠ 0 → (0 : ℤ) ≤ divOrder (deriv g) z := fun _ ↦
        zero_le_divOrder_of_poleOrder_eq_zero
          (poleOrder_deriv_of_poleOrder_eq_zero (order_eq_zero_of_divOrder hdg).2)
      have u1 := divOrder_lm2Q_term_ge (poleOrder_one z) ((p : ℤ) + (q : ℤ) - 1) h_df
        (h_au hga hdga hzga) (fun _ ↦ by rw [hdfa]) (fun _ ↦ by rw [hdg1]) (by omega)
      have u2 := divOrder_lm2Q_term_ge (poleOrder_one z) ((p : ℤ) + (q : ℤ) - 1) h_dg
        (h_au hfa hdfa hzfa) (fun _ ↦ by rw [hdga]) (fun _ ↦ by rw [hdf1]) (by omega)
      simp only [one_mul] at u1 u2
      exact divOrder_sub_ge_of_terms ((p : ℤ) + (q : ℤ) - 1) u1 u2
    · rw [hden_eq, hdf, hdf1, hdfa, hdg, hdg1, hdga]; omega

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma poleOrder_lm2T_le_of_logDeriv {f g a : MeromorphicFun K} {z : K}
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0) (hfa : f - a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hga : g - a ≠ 0)
    {mf mg pa pda : ℕ}
    (hpa : poleOrder a z ≤ pa) (hpda : poleOrder (deriv a) z ≤ pda)
    (hf_0 : poleOrder (deriv f / f) z ≤ mf)
    (hf_1 : poleOrder (deriv (f - 1) / (f - 1)) z ≤ mf)
    (hf_a : poleOrder (deriv (f - a) / (f - a)) z ≤ mf)
    (hg_0 : poleOrder (deriv g / g) z ≤ mg)
    (hg_1 : poleOrder (deriv (g - 1) / (g - 1)) z ≤ mg)
    (hg_a : poleOrder (deriv (g - a) / (g - a)) z ≤ mg) :
    poleOrder (lm2T f g a) z ≤ mf + mg + pa + pda := by
  rw [lm2T_eq_logDeriv hf0 hf1 hfa hg0 hg1 hga]
  have hsub : ∀ {u v : MeromorphicFun K} {m : ℕ},
      poleOrder u z ≤ m → poleOrder v z ≤ m → poleOrder (u - v) z ≤ m := fun hu hv ↦
    (poleOrder_sub_le_max _ _ z).trans (max_le hu hv)
  have htA : ∀ {u v w : MeromorphicFun K} {m n : ℕ},
      poleOrder u z ≤ m → poleOrder v z ≤ n → poleOrder w z ≤ n →
      poleOrder (u * (v - w)) z ≤ m + n := fun hu hv hw ↦
    (poleOrder_mul_le _ _ z).trans (Nat.add_le_add hu (hsub hv hw))
  have htB : ∀ {u₁ u₂ v : MeromorphicFun K} {m n : ℕ},
      poleOrder u₁ z ≤ m → poleOrder u₂ z ≤ m → poleOrder v z ≤ n →
      poleOrder ((u₁ - u₂) * (deriv a - a * v)) z ≤ m + n + pa + pda := by
    intro u₁ u₂ v m n hu₁ hu₂ hv
    have hm1 := poleOrder_mul_le (u₁ - u₂) (deriv a - a * v) z
    have hs1 := hsub hu₁ hu₂
    have hs2 := poleOrder_sub_le_max (deriv a) (a * v) z
    have hm2 := poleOrder_mul_le a v z
    omega
  have h12 := (poleOrder_sub_le_max _ _ z).trans
    (max_le ((htA hf_1 hg_0 hg_a).trans (by omega)) (htB hf_1 hf_0 hg_a))
  have h123 := (poleOrder_add_le_max _ _ z).trans
    (max_le h12 ((htA hg_1 hf_0 hf_a).trans (by omega)))
  exact (poleOrder_sub_le_max _ _ z).trans (max_le h123 (by have := htB hg_1 hg_0 hf_a; omega))

private lemma sum_weightedValence_le_outside_bad
    {ι κ β₁ β₂ : Type*} [Fintype κ] [Finite β₁] [Finite β₂]
    {f g : MeromorphicFun K}
    (s : Finset ι) (w : ι → ℕ → ℕ) (u : ι → MeromorphicFun K) (hw0 : ∀ i ∈ s, w i 0 = 0)
    (c : κ → ℝ) (v : κ → ℕ → ℕ) (h : κ → MeromorphicFun K) (hv0 : ∀ k : κ, v k 0 = 0)
    (badF : β₁ → MeromorphicFun K) (badG : β₂ → MeromorphicFun K)
    (hbadF : ∀ i : β₁, IsSmallError f (reducedValence (badF i)))
    (hbadG : ∀ i : β₂, IsSmallError g (reducedValence (badG i)))
    (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ z : K, (∀ i : β₁, poleOrder (badF i) z = 0) →
      (∀ i : β₂, poleOrder (badG i) z = 0) →
      (∑ i ∈ s, (w i (poleOrder (u i) z) : ℝ)) ≤
        ∑ k : κ, c k * (v k (poleOrder (h k) z) : ℝ))
    (hany : ∀ z : K, (∑ i ∈ s, (w i (poleOrder (u i) z) : ℝ)) ≤
        (∑ k : κ, c k * (v k (poleOrder (h k) z) : ℝ)) + C) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧ ∀ᶠ r in atTop,
      (∑ i ∈ s, weightedValence (w i) (u i) r) ≤
        (∑ k : κ, c k * weightedValence (v k) (h k) r) + S₁ r + S₂ r := by
  classical
  have _ : Fintype β₁ := Fintype.ofFinite β₁
  have _ : Fintype β₂ := Fintype.ofFinite β₂
  let red : ℕ → ℕ := fun m ↦ if m = 0 then 0 else 1
  let S₁ : ℝ → ℝ := fun r ↦ C * ∑ i : β₁, reducedValence (badF i) r
  let S₂ : ℝ → ℝ := fun r ↦ C * ∑ i : β₂, reducedValence (badG i) r
  refine ⟨S₁, S₂,
    (IsSmallError.sum Finset.univ _ fun i _ ↦ hbadF i).const_mul C,
    (IsSmallError.sum Finset.univ _ fun i _ ↦ hbadG i).const_mul C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hint := sum_weightedValence_le_of_pointwise
    (s := s) (t := (Finset.univ : Finset (κ ⊕ β₁ ⊕ β₂)))
    (a := fun _ ↦ 1) (w := w) (u := u)
    (b := Sum.elim c (fun _ ↦ C)) (v := Sum.elim v (fun _ ↦ red))
    (f := Sum.elim h (Sum.elim badF badG))
    (fun i hi ↦ hw0 i hi)
    (fun x _ ↦ by rcases x with k | (i | i) <;> [exact hv0 k; simp [red]; simp [red]])
    (fun z ↦ by
      simp only [one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
      by_cases hr : (∀ i : β₁, poleOrder (badF i) z = 0) ∧
          (∀ i : β₂, poleOrder (badG i) z = 0)
      · have h0 := hreg z hr.1 hr.2
        have hnn : 0 ≤ C * (∑ i : β₁, (red (poleOrder (badF i) z) : ℝ)) +
            C * (∑ i : β₂, (red (poleOrder (badG i) z) : ℝ)) :=
          add_nonneg (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
            (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        linarith
      · have hnat : 1 ≤ (∑ i : β₁, red (poleOrder (badF i) z)) +
            (∑ i : β₂, red (poleOrder (badG i) z)) := by
          have hex : (∃ i : β₁, poleOrder (badF i) z ≠ 0) ∨
              (∃ i : β₂, poleOrder (badG i) z ≠ 0) := by
            by_contra hnone; push Not at hnone; exact hr hnone
          rcases hex with ⟨i, hi⟩ | ⟨i, hi⟩
          · have hle : 1 ≤ ∑ i' : β₁, red (poleOrder (badF i') z) :=
              calc 1 = red (poleOrder (badF i) z) := by simp [red, hi]
                _ ≤ ∑ i' : β₁, red (poleOrder (badF i') z) :=
                  Finset.single_le_sum (f := fun i' : β₁ ↦ red (poleOrder (badF i') z))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          · have hle : 1 ≤ ∑ i' : β₂, red (poleOrder (badG i') z) :=
              calc 1 = red (poleOrder (badG i) z) := by simp [red, hi]
                _ ≤ ∑ i' : β₂, red (poleOrder (badG i') z) :=
                  Finset.single_le_sum (f := fun i' : β₂ ↦ red (poleOrder (badG i') z))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
        have hmul : C ≤ C * (∑ i : β₁, (red (poleOrder (badF i) z) : ℝ)) +
            C * (∑ i : β₂, (red (poleOrder (badG i) z) : ℝ)) := by
          rw [← mul_add]; exact le_mul_of_one_le_right hC (by exact_mod_cast hnat)
        have ha := hany z; linarith) hr
  simp only [one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum] at hint
  have hrf : (∑ i : β₁, weightedValence red (badF i) r) = ∑ i : β₁, reducedValence (badF i) r :=
    Finset.sum_congr rfl fun i _ ↦ (reducedValence_def _ r).symm
  have hrg : (∑ i : β₂, weightedValence red (badG i) r) = ∑ i : β₂, reducedValence (badG i) r :=
    Finset.sum_congr rfl fun i _ ↦ (reducedValence_def _ r).symm
  rw [hrf, hrg] at hint
  dsimp only [S₁, S₂]; linarith

/-- Pole valence bound for `lm2T f g a` under normalized targets `(0, ⊤, 1, a)`. -/
private theorem normalized_pole_lm2T [CharZero K] {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {f g a : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (hfa : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hga : IsSmallFun g (a : WithTop (MeromorphicFun K)))
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (k : Fin 4 → ℕ∞)
    (regF : ι₁ → MeromorphicFun K) (hregF_sm : ∀ i : ι₁, IsSmallFun f (regF i : WithTop _))
    (regG : ι₂ → MeromorphicFun K) (hregG_sm : ∀ i : ι₂, IsSmallFun g (regG i : WithTop _))
    (hshare_reg : ∀ s : Fin 4, ∀ z : K,
      (∀ i : ι₁, poleOrder (regF i) z = 0) → (∀ i : ι₂, poleOrder (regG i) z = 0) →
      (z ∈ targetZeroSet f (normTarget a s) (k s) ↔
        z ∈ targetZeroSet g (normTarget a s) (k s))) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧ ∀ᶠ r in atTop,
      valence (lm2T f g a) r ≤
        (∑ s : Fin 4, (targetReducedValenceGT f (normTarget a s) (k s) r +
          targetReducedValenceGT g (normTarget a s) (k s) r)) + S₁ r + S₂ r := by
  obtain ⟨hf0, hf1, hfa0⟩ := target_factors_ne_zero hf hfa
  obtain ⟨hg0, hg1, hga0⟩ := target_factors_ne_zero hg hga
  let ind : MeromorphicFun K → K → ℕ := fun u z ↦
    if poleOrder u z = 0 ∧ zeroOrder u z = 0 ∧
        zeroOrder (u - 1) z = 0 ∧ zeroOrder (u - a) z = 0 then 0 else 1
  have hind_log : ∀ (u : MeromorphicFun K) (z : K), poleOrder a z = 0 →
      poleOrder (deriv u / u) z ≤ ind u z ∧
      poleOrder (deriv (u - 1) / (u - 1)) z ≤ ind u z ∧
      poleOrder (deriv (u - a) / (u - a)) z ≤ ind u z := fun u z hap ↦ by
    dsimp only [ind]; split_ifs with hreg
    · rcases hreg with ⟨hpu, hzu, hzu1, hzua⟩
      have h0 : ∀ {w : MeromorphicFun K}, zeroOrder w z = 0 → poleOrder w z = 0 →
          poleOrder (deriv w / w) z = 0 := by
        intro w hzw hpw
        have hd : divOrder w z = 0 := by rw [divOrder_eq_zeroOrder_sub_poleOrder, hzw, hpw]; rfl
        rw [poleOrder_deriv_div_self]; simp [hd]
      exact ⟨(h0 hzu hpu).le,
        (h0 hzu1 (poleOrder_sub_eq_zero_of_eq_zero hpu (poleOrder_one z))).le,
        (h0 hzua (poleOrder_sub_eq_zero_of_eq_zero hpu hap)).le⟩
    · exact ⟨poleOrder_deriv_div_self_le u z, poleOrder_deriv_div_self_le (u - 1) z,
        poleOrder_deriv_div_self_le (u - a) z⟩
  have hpole_le_any : ∀ z : K,
      poleOrder (lm2T f g a) z ≤ 2 + poleOrder a z + poleOrder (deriv a) z := fun z ↦ by
    have h := poleOrder_lm2T_le_of_logDeriv hf0 hf1 hfa0 hg0 hg1 hga0 le_rfl le_rfl
      (poleOrder_deriv_div_self_le f z) (poleOrder_deriv_div_self_le (f - 1) z)
      (poleOrder_deriv_div_self_le (f - a) z) (poleOrder_deriv_div_self_le g z)
      (poleOrder_deriv_div_self_le (g - 1) z) (poleOrder_deriv_div_self_le (g - a) z)
    omega
  have hpole_le_ind : ∀ z : K, poleOrder a z = 0 →
      poleOrder (lm2T f g a) z ≤ ind f z + ind g z := fun z hap ↦ by
    obtain ⟨hf_0, hf_1, hf_a⟩ := hind_log f z hap
    obtain ⟨hg_0, hg_1, hg_a⟩ := hind_log g z hap
    have h := poleOrder_lm2T_le_of_logDeriv hf0 hf1 hfa0 hg0 hg1 hga0
      (Nat.le_of_eq hap) (Nat.le_of_eq (poleOrder_deriv_of_poleOrder_eq_zero hap))
      hf_0 hf_1 hf_a hg_0 hg_1 hg_a
    omega
  let badA : Fin 3 → MeromorphicFun K
    | 0 => a
    | 1 => a⁻¹
    | 2 => (a - 1)⁻¹
  have hbadA_sm : ∀ j : Fin 3, IsSmallFun f (badA j : WithTop (MeromorphicFun K)) := fun j ↦ by
    fin_cases j <;> [exact hfa; exact hfa.inv hf; exact (hfa.sub (isSmallFun_one hf)).inv hf]
  have hind_gt : ∀ (u v : MeromorphicFun K) (z : K),
      (∀ s : Fin 4, ¬ (0 < poleOrder (targetRecip u (normTarget a s)) z ∧
        0 < poleOrder (targetRecip v (normTarget a s)) z)) →
      (∀ s : Fin 4, z ∈ targetZeroSet u (normTarget a s) (k s) ↔
        z ∈ targetZeroSet v (normTarget a s) (k s)) →
      ind u z ≤ ∑ s : Fin 4, truncGTWeight (k s) (poleOrder (targetRecip u (normTarget a s)) z) :=
      fun u v z hno hsh ↦ by
    dsimp only [ind]; split_ifs with hreg
    · exact Nat.zero_le _
    · have hhit : ∃ s : Fin 4, 0 < poleOrder (targetRecip u (normTarget a s)) z := by
        by_contra hnone; push Not at hnone
        have h0 := hnone 0; have h1 := hnone 1; have h2 := hnone 2; have h3 := hnone 3
        simp only [normTarget, targetRecip_coe, targetRecip_top, sub_zero, poleOrder_inv,
          Nat.le_zero] at h0 h1 h2 h3
        exact hreg ⟨h1, h0, h2, h3⟩
      obtain ⟨s, hs⟩ := hhit
      have hsv : poleOrder (targetRecip v (normTarget a s)) z = 0 := by
        by_contra hpos; exact hno s ⟨hs, Nat.pos_of_ne_zero hpos⟩
      have hnot_u : z ∉ targetZeroSet u (normTarget a s) (k s) := fun hu ↦ by
        have hv := (hsh s).mp hu; rw [mem_targetZeroSet_iff, hsv] at hv; omega
      rw [mem_targetZeroSet_iff] at hnot_u
      have hlt : k s < (poleOrder (targetRecip u (normTarget a s)) z : ℕ∞) := by
        by_contra hle; push Not at hle; exact hnot_u ⟨hs, hle⟩
      have hgt1 : truncGTWeight (k s) (poleOrder (targetRecip u (normTarget a s)) z) = 1 := by
        rw [truncGTWeight_def]; split_ifs; rfl
      calc (1 : ℕ) = truncGTWeight (k s) (poleOrder (targetRecip u (normTarget a s)) z) :=
            hgt1.symm
        _ ≤ ∑ t : Fin 4, truncGTWeight (k t) (poleOrder (targetRecip u (normTarget a t)) z) :=
          Finset.single_le_sum (f := fun t : Fin 4 ↦
            truncGTWeight (k t) (poleOrder (targetRecip u (normTarget a t)) z))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  let rhsH : Fin 4 ⊕ Fin 4 ⊕ Fin 2 → MeromorphicFun K
    | Sum.inl s => targetRecip f (normTarget a s)
    | Sum.inr (Sum.inl s) => targetRecip g (normTarget a s)
    | Sum.inr (Sum.inr 0) => a
    | Sum.inr (Sum.inr 1) => deriv a
  let rhsV : Fin 4 ⊕ Fin 4 ⊕ Fin 2 → ℕ → ℕ
    | Sum.inl s => truncGTWeight (k s)
    | Sum.inr (Sum.inl s) => truncGTWeight (k s)
    | Sum.inr (Sum.inr _) => id
  obtain ⟨S₁', S₂', hS₁', hS₂', hev⟩ := sum_weightedValence_le_outside_bad
    (f := f) (g := g)
    (s := ({0} : Finset (Fin 1))) (w := fun _ ↦ id) (u := fun _ ↦ lm2T f g a)
    (fun _ _ ↦ rfl) (c := fun _ ↦ (1 : ℝ)) (v := rhsV) (h := rhsH)
    (fun x ↦ by rcases x with s | (s | idx) <;> [exact truncGTWeight_zero (k s);
      exact truncGTWeight_zero (k s); rfl])
    (badF := Sum.elim badA regF) (badG := regG)
    (fun | Sum.inl j => (hbadA_sm j).reducedValence | Sum.inr i => (hregF_sm i).reducedValence)
    (fun i ↦ (hregG_sm i).reducedValence)
    2 (by norm_num)
    (fun z h1 h2 ↦ by
      simp only [Finset.sum_singleton, Fintype.sum_sum_type, Fin.sum_univ_two, one_mul, id_eq,
        rhsH, rhsV]
      have hap : poleOrder a z = 0 := h1 (Sum.inl 0)
      have haz : zeroOrder a z = 0 := by
        have h := h1 (Sum.inl 1); dsimp only [Sum.elim_inl, badA] at h; rwa [poleOrder_inv] at h
      have ha1z : zeroOrder (a - 1) z = 0 := by
        have h := h1 (Sum.inl 2); dsimp only [Sum.elim_inl, badA] at h; rwa [poleOrder_inv] at h
      have hsh := fun s ↦ hshare_reg s z (fun i ↦ h1 (Sum.inr i)) h2
      have hpt : (poleOrder (lm2T f g a) z : ℝ) ≤
          (∑ s : Fin 4,
            (truncGTWeight (k s) (poleOrder (targetRecip f (normTarget a s)) z) : ℝ)) +
            ∑ s : Fin 4,
              (truncGTWeight (k s) (poleOrder (targetRecip g (normTarget a s)) z) : ℝ) := by
        by_cases hsame : (0 < poleOrder f z ∧ 0 < poleOrder g z) ∨
            (0 < zeroOrder f z ∧ 0 < zeroOrder g z) ∨
            (0 < zeroOrder (f - 1) z ∧ 0 < zeroOrder (g - 1) z) ∨
            (0 < zeroOrder (f - a) z ∧ 0 < zeroOrder (g - a) z)
        · rw [poleOrder_lm2T_same_target_eq_zero hf0 hf1 hfa0 hg0 hg1 hga0 ha0 ha1
            hap haz ha1z hsame, Nat.cast_zero]; positivity
        · have hno : ∀ s : Fin 4, ¬ (0 < poleOrder (targetRecip f (normTarget a s)) z ∧
              0 < poleOrder (targetRecip g (normTarget a s)) z) := fun s ⟨hsf, hsg⟩ ↦ by
            fin_cases s <;> simp only [normTarget, targetRecip_coe, targetRecip_top, sub_zero,
              poleOrder_inv] at hsf hsg
            · exact hsame (Or.inr (Or.inl ⟨hsf, hsg⟩))
            · exact hsame (Or.inl ⟨hsf, hsg⟩)
            · exact hsame (Or.inr (Or.inr (Or.inl ⟨hsf, hsg⟩)))
            · exact hsame (Or.inr (Or.inr (Or.inr ⟨hsf, hsg⟩)))
          exact_mod_cast (hpole_le_ind z hap).trans (Nat.add_le_add (hind_gt f g z hno hsh)
            (hind_gt g f z (fun s h ↦ hno s h.symm) (fun s ↦ (hsh s).symm)))
      have hnn : (0 : ℝ) ≤ poleOrder a z + poleOrder (deriv a) z := by positivity
      linarith)
    (fun z ↦ by
      simp only [Finset.sum_singleton, Fintype.sum_sum_type, Fin.sum_univ_two, one_mul, id_eq,
        rhsH, rhsV]
      have hany : (poleOrder (lm2T f g a) z : ℝ) ≤ 2 + poleOrder a z + poleOrder (deriv a) z := by
        exact_mod_cast hpole_le_any z
      have hgt_nn : 0 ≤ (∑ s : Fin 4,
          (truncGTWeight (k s) (poleOrder (targetRecip f (normTarget a s)) z) : ℝ)) +
          ∑ s : Fin 4,
            (truncGTWeight (k s) (poleOrder (targetRecip g (normTarget a s)) z) : ℝ) := by
        positivity
      linarith)
  refine ⟨fun r ↦ valence a r + valence (deriv a) r + S₁' r, S₂',
    (hfa.valence.add hfa.deriv.valence).add hS₁', hS₂', ?_⟩
  filter_upwards [hev] with r hr
  simp only [Finset.sum_singleton, Fintype.sum_sum_type, Fin.sum_univ_two, one_mul, rhsH, rhsV,
    ← valence_def, ← targetReducedValenceGT_def] at hr
  rw [Finset.sum_add_distrib]; linarith

end AuxiliaryNonvanishingAndBounds

section Section4MainTheorems

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

private lemma mobiusFun_ne_of_ne {f g : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    {a₁ a₂ a₃ : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hsf₁ : IsSmallFun f a₁) (hsf₂ : IsSmallFun f a₂) (hsf₃ : IsSmallFun f a₃)
    (hsg₁ : IsSmallFun g a₁) (hfg : f ≠ g) :
    mobiusFun a₁ a₂ a₃ f ≠ mobiusFun a₁ a₂ a₃ g := by
  obtain ⟨c, d, hc0, _, _, haff⟩ :=
    exists_mobius_targetRecip_affine hf h12 h13 h23 hsf₁ hsf₂ hsf₃ (isSmallFun_top f)
  have hf1 : (f : WithTop (MeromorphicFun K)) ≠ a₁ := fun h ↦ not_isSmallFun_self hf (h ▸ hsf₁)
  have hg1 : (g : WithTop (MeromorphicFun K)) ≠ a₁ := fun h ↦ not_isSmallFun_self hg (h ▸ hsg₁)
  intro heq
  have h1 := haff f hf1 WithTop.coe_ne_top
  have h2 := haff g hg1 WithTop.coe_ne_top
  rw [heq, h2, targetRecip_top, targetRecip_top] at h1
  exact hfg (mul_left_cancel₀ hc0 (add_right_cancel h1.symm))

private lemma exists_mobius_targetZeroSet_affine
    {f g : MeromorphicFun K} (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    {a₁ a₂ a₃ b : WithTop (MeromorphicFun K)}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hsf₁ : IsSmallFun f a₁) (hsf₂ : IsSmallFun f a₂) (hsf₃ : IsSmallFun f a₃)
    (hsfb : IsSmallFun f b)
    (hsg₁ : IsSmallFun g a₁) (hsg₂ : IsSmallFun g a₂) (hsg₃ : IsSmallFun g a₃)
    (hsgb : IsSmallFun g b) (k : ℕ∞)
    (hsh : targetZeroSet f b k = targetZeroSet g b k) :
    ∃ (badF badG : Fin 3 → MeromorphicFun K),
      (∀ i : Fin 3, IsSmallFun f (badF i : WithTop (MeromorphicFun K))) ∧
      (∀ i : Fin 3, IsSmallFun g (badG i : WithTop (MeromorphicFun K))) ∧
      (∀ z : K, (∀ i : Fin 3, poleOrder (badF i) z = 0) →
        (∀ i : Fin 3, poleOrder (badG i) z = 0) →
        (z ∈ targetZeroSet (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b) k ↔
          z ∈ targetZeroSet (mobiusFun a₁ a₂ a₃ g) (mobiusTarget a₁ a₂ a₃ b) k)) := by
  obtain ⟨c₁, d₁, hc₁0, hc₁s, hd₁s, haff₁⟩ :=
    exists_mobius_targetRecip_affine hf h12 h13 h23 hsf₁ hsf₂ hsf₃ hsfb
  obtain ⟨c₂, d₂, hc₂0, hc₂s, hd₂s, haff₂⟩ :=
    exists_mobius_targetRecip_affine hg h12 h13 h23 hsg₁ hsg₂ hsg₃ hsgb
  let badF : Fin 3 → MeromorphicFun K | 0 => c₁ | 1 => c₁⁻¹ | 2 => d₁
  let badG : Fin 3 → MeromorphicFun K | 0 => c₂ | 1 => c₂⁻¹ | 2 => d₂
  have hf1 : (f : WithTop (MeromorphicFun K)) ≠ a₁ := fun h ↦ not_isSmallFun_self hf (h ▸ hsf₁)
  have hfb : (f : WithTop (MeromorphicFun K)) ≠ b := fun h ↦ not_isSmallFun_self hf (h ▸ hsfb)
  have hg1 : (g : WithTop (MeromorphicFun K)) ≠ a₁ := fun h ↦ not_isSmallFun_self hg (h ▸ hsg₁)
  have hgb : (g : WithTop (MeromorphicFun K)) ≠ b := fun h ↦ not_isSmallFun_self hg (h ▸ hsgb)
  refine ⟨badF, badG, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> [exact hc₁s; exact hc₁s.inv hf; exact hd₁s]
  · intro i; fin_cases i <;> [exact hc₂s; exact hc₂s.inv hg; exact hd₂s]
  · intro z hF hG
    have hpF : poleOrder (targetRecip (mobiusFun a₁ a₂ a₃ f) (mobiusTarget a₁ a₂ a₃ b)) z =
        poleOrder (targetRecip f b) z := by
      rw [haff₁ f hf1 hfb]
      have h1 : zeroOrder c₁ z = 0 := by
        have h := hF 1; dsimp [badF] at h; rwa [poleOrder_inv] at h
      exact poleOrder_mul_add_eq_of_regular hc₁0 (hF 0) h1 (hF 2)
    have hpG : poleOrder (targetRecip (mobiusFun a₁ a₂ a₃ g) (mobiusTarget a₁ a₂ a₃ b)) z =
        poleOrder (targetRecip g b) z := by
      rw [haff₂ g hg1 hgb]
      have h1 : zeroOrder c₂ z = 0 := by
        have h := hG 1; dsimp [badG] at h; rwa [poleOrder_inv] at h
      exact poleOrder_mul_add_eq_of_regular hc₂0 (hG 0) h1 (hG 2)
    rw [mem_targetZeroSet_iff, mem_targetZeroSet_iff, hpF, hpG,
      ← mem_targetZeroSet_iff, ← mem_targetZeroSet_iff]
    exact Set.ext_iff.mp hsh z

/-- Sharing-target truncation bound: for distinct nonconstant meromorphic functions `f ≠ g`
sharing `q` distinct small functions `a_j` up to multiplicities `k_j`, and every `4`-element
subset `I ⊆ Fin q`, the truncated counting sum of `f` outside `I` is bounded by the
higher-multiplicity tails of `f` and `g` on `I` up to small error terms. -/
theorem lemma2 [CharZero K] {q : ℕ} {f g : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsf : ∀ j : Fin q, IsSmallFun f (a j)) (hsg : ∀ j : Fin q, IsSmallFun g (a j))
    (k : Fin q → ℕ∞)
    (hshare : ∀ j : Fin q, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j))
    (hfg : f ≠ g)
    (I : Finset (Fin q)) (hI : I.card = 4) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧
      ∀ᶠ r in atTop,
        (∑ j ∈ Finset.univ \ I, targetReducedValenceLE f (a j) (k j) r) ≤
          (∑ s ∈ I,
            (targetReducedValenceGT f (a s) (k s) r +
              targetReducedValenceGT g (a s) (k s) r)) +
            S₁ r + S₂ r := by
  classical
  let eI : Fin 4 ≃ I := (Fintype.equivFinOfCardEq (by simp [hI])).symm
  let aI : Fin 4 → WithTop (MeromorphicFun K) := fun s ↦ a (eI s).1
  let kI : Fin 4 → ℕ∞ := fun s ↦ k (eI s).1
  let J : Finset (Fin q) := Finset.univ \ I
  have heI_inj : Function.Injective (fun s : Fin 4 ↦ (eI s).1) := fun s₁ s₂ h ↦
    eI.injective (Subtype.ext h)
  have h10 : aI 1 ≠ aI 0 := fun h ↦ by have := heI_inj (hinj h); omega
  have h12 : aI 1 ≠ aI 2 := fun h ↦ by have := heI_inj (hinj h); omega
  have h02 : aI 0 ≠ aI 2 := fun h ↦ by have := heI_inj (hinj h); omega
  let F := mobiusFun (aI 1) (aI 0) (aI 2) f
  let G := mobiusFun (aI 1) (aI 0) (aI 2) g
  let L := mobiusTarget (aI 1) (aI 0) (aI 2)
  have hF_nc : ¬ F.IsConst := mobiusFun_not_isConst hf h10 h12 h02 (hsf _) (hsf _) (hsf _)
  have hG_nc : ¬ G.IsConst := mobiusFun_not_isConst hg h10 h12 h02 (hsg _) (hsg _) (hsg _)
  have hFG_ne : F ≠ G := mobiusFun_ne_of_ne hf hg h10 h12 h02 (hsf _) (hsf _) (hsf _) (hsg _) hfg
  have hL_inj : Function.Injective L := mobiusTarget_injective h10 h12 h02
  have hL0 : L (aI 0) = ((0 : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
    mobiusTarget_second h10 h12 h02
  have hL1 : L (aI 1) = ⊤ := mobiusTarget_first h10 h12 h02
  have hL2 : L (aI 2) = ((1 : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
    mobiusTarget_third h10 h12 h02
  have hL_ne : ∀ {x y : Fin q}, x ≠ y → L (a x) ≠ L (a y) := fun hxy h ↦ hxy (hinj (hL_inj h))
  have hL3_nt : L (aI 3) ≠ ⊤ := fun h ↦ by
    have : (eI 3).1 = (eI 1).1 := hinj (hL_inj (h.trans hL1.symm)); have := heI_inj this; omega
  let a₄ : MeromorphicFun K := (L (aI 3)).untop hL3_nt
  have ha₄_eq : (a₄ : WithTop (MeromorphicFun K)) = L (aI 3) := WithTop.coe_untop _ hL3_nt
  have ha₄_0 : a₄ ≠ 0 := fun h ↦ by
    have : L (aI 3) = L (aI 0) := by rw [← ha₄_eq, h, hL0]
    have := heI_inj (hinj (hL_inj this)); omega
  have ha₄_1 : a₄ ≠ 1 := fun h ↦ by
    have : L (aI 3) = L (aI 2) := by rw [← ha₄_eq, h, hL2]
    have := heI_inj (hinj (hL_inj this)); omega
  have ha₄_smF : IsSmallFun F (a₄ : WithTop (MeromorphicFun K)) := by
    rw [ha₄_eq]; exact isSmallFun_mobiusTarget hf h10 h12 h02 (hsf _) (hsf _) (hsf _) (hsf _)
  have ha₄_smG : IsSmallFun G (a₄ : WithTop (MeromorphicFun K)) := by
    rw [ha₄_eq]; exact isSmallFun_mobiusTarget hg h10 h12 h02 (hsg _) (hsg _) (hsg _) (hsg _)
  have hjs : ∀ (j : ↥J) (s : Fin 4), j.1 ≠ (eI s).1 := fun j s h ↦
    (Finset.mem_sdiff.mp j.2).2 (h ▸ (eI s).2)
  have hLj_nt : ∀ j : ↥J, L (a j.1) ≠ ⊤ := fun j h ↦
    hjs j 1 (hinj (hL_inj (h.trans hL1.symm)))
  let bJ : ↥J → MeromorphicFun K := fun j ↦ (L (a j.1)).untop (hLj_nt j)
  have hbJ_eq : ∀ j : ↥J, (bJ j : WithTop (MeromorphicFun K)) = L (a j.1) := fun j ↦
    WithTop.coe_untop _ (hLj_nt j)
  have hbJ_0 : ∀ j : ↥J, bJ j ≠ 0 := fun j h ↦ hL_ne (hjs j 0) (by rw [← hbJ_eq j, h, hL0])
  have hbJ_1 : ∀ j : ↥J, bJ j ≠ 1 := fun j h ↦ hL_ne (hjs j 2) (by rw [← hbJ_eq j, h, hL2])
  have hbJ_a4 : ∀ j : ↥J, bJ j ≠ a₄ := fun j h ↦
    hL_ne (hjs j 3) (by rw [← hbJ_eq j, ← ha₄_eq, h])
  have hbJ_inj : Function.Injective bJ := fun j₁ j₂ h ↦
    Subtype.ext (hinj (hL_inj (by rw [← hbJ_eq j₁, ← hbJ_eq j₂, h])))
  have hbJ_smF : ∀ j : ↥J, IsSmallFun F (bJ j : WithTop (MeromorphicFun K)) := fun j ↦ by
    rw [hbJ_eq j]; exact isSmallFun_mobiusTarget hf h10 h12 h02 (hsf _) (hsf _) (hsf _) (hsf j.1)
  choose badF badG hbad using fun x : Fin q ↦ exists_mobius_targetZeroSet_affine hf hg h10 h12 h02
    (hsf _) (hsf _) (hsf _) (hsf x) (hsg _) (hsg _) (hsg _) (hsg x) (k x) (hshare x)
  let BadIdx := Fin 4 ⊕ (↥J × Fin 4) ⊕ (↥J × ↥J)
  let badS : BadIdx → MeromorphicFun K
    | Sum.inl 0 => a₄ | Sum.inl 1 => a₄⁻¹ | Sum.inl 2 => (a₄ - 1)⁻¹ | Sum.inl 3 => (deriv a₄)⁻¹
    | Sum.inr (Sum.inl (j, 0)) => bJ j | Sum.inr (Sum.inl (j, 1)) => (bJ j)⁻¹
    | Sum.inr (Sum.inl (j, 2)) => (bJ j - 1)⁻¹ | Sum.inr (Sum.inl (j, 3)) => (bJ j - a₄)⁻¹
    | Sum.inr (Sum.inr (j₁, j₂)) => (bJ j₁ - bJ j₂)⁻¹
  have hbadS_sm : ∀ idx : BadIdx, IsSmallFun F (badS idx : WithTop (MeromorphicFun K)) := by
    intro idx; rcases idx with i | (⟨j, i⟩ | ⟨j₁, j₂⟩)
    · fin_cases i <;> [exact ha₄_smF; exact ha₄_smF.inv hF_nc;
        exact (ha₄_smF.sub (isSmallFun_one hF_nc)).inv hF_nc; exact ha₄_smF.deriv.inv hF_nc]
    · fin_cases i <;> [exact hbJ_smF j; exact (hbJ_smF j).inv hF_nc;
        exact ((hbJ_smF j).sub (isSmallFun_one hF_nc)).inv hF_nc;
        exact ((hbJ_smF j).sub ha₄_smF).inv hF_nc]
    · exact ((hbJ_smF j₁).sub (hbJ_smF j₂)).inv hF_nc
  have toF : ∀ {E : ℝ → ℝ}, IsSmallError F E → IsSmallError f E := fun h ↦
    (isSmallError_mobiusFun_iff hf h10 h12 h02 (hsf _) (hsf _) (hsf _)).mp h
  have toG : ∀ {E : ℝ → ℝ}, IsSmallError G E → IsSmallError g E := fun h ↦
    (isSmallError_mobiusFun_iff hg h10 h12 h02 (hsg _) (hsg _) (hsg _)).mp h
  let regPoint : K → Prop := fun z ↦
    (∀ x : Fin q, ∀ i : Fin 3, poleOrder (badF x i) z = 0) ∧
    (∀ x : Fin q, ∀ i : Fin 3, poleOrder (badG x i) z = 0) ∧
    (∀ idx : BadIdx, poleOrder (badS idx) z = 0)
  have hbad_inv : ∀ (j : ↥J) (z : K), regPoint z →
      poleOrder (bJ j) z = 0 ∧ zeroOrder (bJ j) z = 0 ∧
        zeroOrder (bJ j - 1) z = 0 ∧ zeroOrder (bJ j - a₄) z = 0 := fun j z hrz ↦ by
    have h1 := hrz.2.2 (Sum.inr (Sum.inl (j, 1)))
    have h2 := hrz.2.2 (Sum.inr (Sum.inl (j, 2)))
    have h3 := hrz.2.2 (Sum.inr (Sum.inl (j, 3)))
    dsimp only [badS] at h1 h2 h3; rw [poleOrder_inv] at h1 h2 h3
    exact ⟨hrz.2.2 (Sum.inr (Sum.inl (j, 0))), h1, h2, h3⟩
  have hz_pos : ∀ {u : MeromorphicFun K} (j : ↥J) {z : K},
      z ∈ targetZeroSet u (L (a j.1)) (k j.1) → 0 < zeroOrder (u - bJ j) z := by
    intro u j z hz
    rw [← hbJ_eq j, mem_targetZeroSet_iff, targetRecip_coe, poleOrder_inv] at hz; exact hz.1
  have hsum_zero : ∀ z : K, (∀ j : ↥J, z ∉ targetZeroSet F (L (a j.1)) (k j.1)) →
      (∑ x ∈ J, (truncLEWeight (k x) (poleOrder (targetRecip F (L (a x))) z) : ℝ)) = 0 :=
    fun z hnot ↦ Finset.sum_eq_zero fun x hx ↦ by
      have hn := hnot ⟨x, hx⟩; rw [mem_targetZeroSet_iff] at hn
      rw [truncLEWeight_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hn), Nat.cast_zero]
  have hle_of_reg_pt : ∀ (u : MeromorphicFun K),
      (∀ z : K, regPoint z →
        (∑ j ∈ J, (truncLEWeight (k j) (poleOrder (targetRecip F (L (a j))) z) : ℝ)) ≤
          (poleOrder u⁻¹ z : ℝ)) →
      ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧ ∀ᶠ r in atTop,
        (∑ j ∈ J, targetReducedValenceLE F (L (a j)) (k j) r) ≤ valence u⁻¹ r + S₁ r + S₂ r := by
    intro u hreg_pt
    obtain ⟨S₁, S₂, hS₁, hS₂, hev⟩ := sum_weightedValence_le_outside_bad
      (f := f) (g := g) (s := J) (w := fun j ↦ truncLEWeight (k j))
      (u := fun j ↦ targetRecip F (L (a j))) (fun j _ ↦ truncLEWeight_zero (k j))
      (κ := Fin 1) (c := fun _ ↦ 1) (v := fun _ ↦ id) (h := fun _ ↦ u⁻¹) (fun _ ↦ rfl)
      (badF := Sum.elim (fun p : Fin q × Fin 3 ↦ badF p.1 p.2) badS)
      (badG := fun p : Fin q × Fin 3 ↦ badG p.1 p.2)
      (fun x ↦ by
        rcases x with p | idx
        · exact (hbad p.1).1 p.2 |>.reducedValence
        · exact toF (hbadS_sm idx).reducedValence)
      (fun p ↦ (hbad p.1).2.1 p.2 |>.reducedValence) (J.card : ℝ) (Nat.cast_nonneg _)
      (fun z h1 h2 ↦ by
        simp only [Fin.sum_univ_one, one_mul, id_eq]
        exact hreg_pt z ⟨fun x i ↦ h1 (Sum.inl (x, i)), fun x i ↦ h2 (x, i),
          fun idx ↦ h1 (Sum.inr idx)⟩)
      (fun z ↦ by
        simp only [Fin.sum_univ_one, one_mul, id_eq]
        have hJ : (∑ j ∈ J, (truncLEWeight (k j)
            (poleOrder (targetRecip F (L (a j))) z) : ℝ)) ≤ (J.card : ℝ) := by
          calc _ ≤ ∑ _ ∈ J, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ by exact_mod_cast truncLEWeight_le_one (k j) _
            _ = (J.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hup : (0 : ℝ) ≤ poleOrder u⁻¹ z := Nat.cast_nonneg _
        linarith)
    refine ⟨S₁, S₂, hS₁, hS₂, ?_⟩
    filter_upwards [hev] with r hr
    simp only [Fin.sum_univ_one, one_mul, ← targetReducedValenceLE_def, ← valence_def] at hr
    exact hr
  have hnorm_ineq : ∃ SF SG : ℝ → ℝ, IsSmallError f SF ∧ IsSmallError g SG ∧ ∀ᶠ r in atTop,
      (∑ j ∈ J, targetReducedValenceLE F (L (a j)) (k j) r) ≤
        (∑ s : Fin 4, (targetReducedValenceGT F (L (aI s)) (kI s) r +
          targetReducedValenceGT G (L (aI s)) (kI s) r)) + SF r + SG r := by
    by_cases hex : ∃ (j₀ : ↥J) (z₀ : K), regPoint z₀ ∧ z₀ ∈ targetZeroSet F (L (a j₀.1)) (k j₀.1)
    · obtain ⟨j₀, z₀, hrz₀, hz₀F⟩ := hex
      have hz₀G := ((hbad j₀.1).2.2 z₀ (hrz₀.1 j₀.1) (hrz₀.2.1 j₀.1)).mp hz₀F
      obtain ⟨hbp₀, hbz₀, hb1z₀, hbaz₀⟩ := hbad_inv j₀ z₀ hrz₀
      have hdaz₀ : zeroOrder (deriv a₄) z₀ = 0 := by
        have h := hrz₀.2.2 (Sum.inl 3); dsimp only [badS] at h; rwa [poleOrder_inv] at h
      have hT_ne : lm2T F G a₄ ≠ 0 := lm2T_ne_zero hF_nc hG_nc hFG_ne ha₄_smF ha₄_smG
        ha₄_0 ha₄_1 (hbJ_0 j₀) (hbJ_1 j₀) (hbJ_a4 j₀) (hz_pos j₀ hz₀F) (hz_pos j₀ hz₀G)
        (hrz₀.2.2 (Sum.inl 0)) hdaz₀ hbp₀ hbz₀ hb1z₀ hbaz₀
      have hreg_pt : ∀ z : K, regPoint z →
          (∑ j ∈ J, (truncLEWeight (k j) (poleOrder (targetRecip F (L (a j))) z) : ℝ)) ≤
            (poleOrder (lm2T F G a₄)⁻¹ z : ℝ) := fun z hrz ↦ by
        by_cases hhit : ∃ j : ↥J, z ∈ targetZeroSet F (L (a j.1)) (k j.1)
        · obtain ⟨j, hjF⟩ := hhit
          have hj_uniq : ∀ j' ∈ J, j' ≠ j.1 →
              truncLEWeight (k j') (poleOrder (targetRecip F (L (a j'))) z) = 0 := by
            intro j' hj' hne; by_contra hnz; rw [truncLEWeight_def] at hnz
            split_ifs at hnz with hmem
            · have h1 := hz_pos j hjF
              have h2 := hz_pos ⟨j', hj'⟩ (mem_targetZeroSet_iff.mpr hmem)
              have hfb1 : F - bJ j ≠ 0 := fun h0 ↦ by rw [h0, zeroOrder_zero] at h1; omega
              have hfb2 : F - bJ ⟨j', hj'⟩ ≠ 0 := fun h0 ↦ by
                rw [h0, zeroOrder_zero] at h2; omega
              have hdiff : bJ ⟨j', hj'⟩ - bJ j ≠ 0 :=
                sub_ne_zero.mpr fun h ↦ hne (congrArg Subtype.val (hbJ_inj h))
              have h1d : 0 < divOrder (F - bJ j) z := by rw [zeroOrder_def] at h1; omega
              have h2d : 0 < divOrder (F - bJ ⟨j', hj'⟩) z := by rw [zeroOrder_def] at h2; omega
              have hsub := divOrder_sub_ge hfb1 hfb2
                (by rw [show (F - bJ j) - (F - bJ ⟨j', hj'⟩) = bJ ⟨j', hj'⟩ - bJ j by ring]
                    exact hdiff) z
              rw [show (F - bJ j) - (F - bJ ⟨j', hj'⟩) = bJ ⟨j', hj'⟩ - bJ j by ring] at hsub
              have hzo : 0 < zeroOrder (bJ ⟨j', hj'⟩ - bJ j) z := by rw [zeroOrder_def]; omega
              have hp0 := hrz.2.2 (Sum.inr (Sum.inr (⟨j', hj'⟩, j)))
              dsimp only [badS] at hp0; rw [poleOrder_inv] at hp0; omega
            · exact hnz rfl
          have hsum_le1 : (∑ x ∈ J, (truncLEWeight (k x)
              (poleOrder (targetRecip F (L (a x))) z) : ℝ)) ≤ 1 := by
            rw [Finset.sum_eq_single j.1 (fun x hx hne ↦ by simp [hj_uniq x hx hne])
              (fun hnot ↦ absurd j.2 hnot)]
            exact_mod_cast truncLEWeight_le_one (k j.1) _
          have hjG := ((hbad j.1).2.2 z (hrz.1 j.1) (hrz.2.1 j.1)).mp hjF
          have hzf := hz_pos j hjF; have hzg := hz_pos j hjG
          have hap : poleOrder a₄ z = 0 := hrz.2.2 (Sum.inl 0)
          obtain ⟨hbp, hbz, hb1z, hbaz⟩ := hbad_inv j z hrz
          obtain ⟨hdivF, hdivF1_fn, hdivFa_fn⟩ := divOrder_targets_eq_zero_of_zero (hbJ_0 j) hzf
            hap hbp hbz (fun _ ↦ hb1z) (fun _ ↦ hbaz)
          obtain ⟨hdivG, hdivG1_fn, hdivGa_fn⟩ := divOrder_targets_eq_zero_of_zero (hbJ_0 j) hzg
            hap hbp hbz (fun _ ↦ hb1z) (fun _ ↦ hbaz)
          obtain ⟨hF0, hF1, hFa⟩ := target_factors_ne_zero hF_nc ha₄_smF
          obtain ⟨hG0, hG1, hGa⟩ := target_factors_ne_zero hG_nc ha₄_smG
          have hFG0 : F - G ≠ 0 := sub_ne_zero.mpr hFG_ne
          have hQ0 : lm2Q F G a₄ ≠ 0 := fun hQ ↦
            hT_ne (by rw [lm2T_eq_factor hF0 hF1 hFa hG0 hG1 hGa, hQ, mul_zero, zero_div])
          have hpF := (order_eq_zero_of_divOrder hdivF).2
          have hpG := (order_eq_zero_of_divOrder hdivG).2
          have hpQ : poleOrder (lm2Q F G a₄) z = 0 := by
            have hpda := poleOrder_deriv_of_poleOrder_eq_zero hap
            have hterm : ∀ {u v : MeromorphicFun K}, poleOrder u z = 0 → poleOrder v z = 0 →
                poleOrder (deriv u * (deriv a₄ * v - a₄ * deriv v) * (u - a₄) * (v - 1)) z = 0 :=
              fun hpu hpv ↦ poleOrder_mul_eq_zero_of_eq_zero (poleOrder_mul_eq_zero_of_eq_zero
                (poleOrder_mul_eq_zero_of_eq_zero (poleOrder_deriv_of_poleOrder_eq_zero hpu)
                  (poleOrder_sub_eq_zero_of_eq_zero (poleOrder_mul_eq_zero_of_eq_zero hpda hpv)
                    (poleOrder_mul_eq_zero_of_eq_zero hap
                      (poleOrder_deriv_of_poleOrder_eq_zero hpv))))
                (poleOrder_sub_eq_zero_of_eq_zero hpu hap))
                (poleOrder_sub_eq_zero_of_eq_zero hpv (poleOrder_one z))
            rw [lm2Q_def]
            exact poleOrder_sub_eq_zero_of_eq_zero (hterm hpF hpG) (hterm hpG hpF)
          obtain ⟨hden0, hdivD⟩ := divOrder_mul6 hF0 hF1 hFa hG0 hG1 hGa (z := z)
          have hdivT : 1 ≤ divOrder (lm2T F G a₄) z := by
            have h1 := zero_le_divOrder_of_poleOrder_eq_zero hpQ
            have h2 := divOrder_sub_pos_of_common_zero hFG_ne hzf hzg
            rw [lm2T_eq_factor hF0 hF1 hFa hG0 hG1 hGa,
              divOrder_div (mul_ne_zero hFG0 hQ0) hden0 z, divOrder_mul hFG0 hQ0 z, hdivD,
              hdivF, hdivF1_fn (hbJ_1 j), hdivFa_fn (hbJ_a4 j),
              hdivG, hdivG1_fn (hbJ_1 j), hdivGa_fn (hbJ_a4 j)]
            omega
          have hpTinv : 1 ≤ poleOrder (lm2T F G a₄)⁻¹ z := by
            rw [poleOrder_inv, zeroOrder_def]; omega
          have hpTinvR : (1 : ℝ) ≤ poleOrder (lm2T F G a₄)⁻¹ z := by exact_mod_cast hpTinv
          linarith
        · push Not at hhit; rw [hsum_zero z hhit]; exact Nat.cast_nonneg _
      obtain ⟨S_badF, S_badG, hS_badF, hS_badG, h27⟩ := hle_of_reg_pt (lm2T F G a₄) hreg_pt
      obtain ⟨S_prox, hS_proxF, hprox⟩ := normalized_proximity_lm2T hF_nc hG_nc ha₄_smF ha₄_smG
      let regF : Fin 4 × Fin 3 → MeromorphicFun K := fun p ↦ badF (eI p.1).1 p.2
      let regG : Fin 4 × Fin 3 → MeromorphicFun K := fun p ↦ badG (eI p.1).1 p.2
      obtain ⟨S_pF, S_pG, hS_pF, hS_pG, hpole⟩ := normalized_pole_lm2T hF_nc hG_nc ha₄_smF ha₄_smG
        ha₄_0 ha₄_1 kI regF
        (fun p ↦ isSmallFun_coe_iff.mpr
          ((isSmallError_mobiusFun_iff hf h10 h12 h02 (hsf _) (hsf _) (hsf _)).mpr
            (isSmallFun_coe_iff.mp ((hbad (eI p.1).1).1 p.2))))
        regG
        (fun p ↦ isSmallFun_coe_iff.mpr
          ((isSmallError_mobiusFun_iff hg h10 h12 h02 (hsg _) (hsg _) (hsg _)).mpr
            (isSmallFun_coe_iff.mp ((hbad (eI p.1).1).2.1 p.2))))
        (fun s z hF0 hG0 ↦ by
          fin_cases s <;> dsimp only [normTarget]
          · rw [← hL0]; exact (hbad (eI 0).1).2.2 z (fun i ↦ hF0 (0, i)) (fun i ↦ hG0 (0, i))
          · rw [← hL1]; exact (hbad (eI 1).1).2.2 z (fun i ↦ hF0 (1, i)) (fun i ↦ hG0 (1, i))
          · rw [← hL2]; exact (hbad (eI 2).1).2.2 z (fun i ↦ hF0 (2, i)) (fun i ↦ hG0 (2, i))
          · rw [ha₄_eq]; exact (hbad (eI 3).1).2.2 z (fun i ↦ hF0 (3, i)) (fun i ↦ hG0 (3, i)))
      have hfmt : IsSmallError F
          (fun r ↦ characteristic (lm2T F G a₄)⁻¹ r - characteristic (lm2T F G a₄) r) :=
        isSmallError_of_isBigO_one hF_nc (characteristic_inv_sub_isBigO_one hT_ne)
      refine ⟨fun r ↦ S_badF r + S_prox r + S_pF r +
          (characteristic (lm2T F G a₄)⁻¹ r - characteristic (lm2T F G a₄) r),
        fun r ↦ S_badG r + S_pG r,
        ((hS_badF.add (toF hS_proxF)).add (toF hS_pF)).add (toF hfmt),
        hS_badG.add (toG hS_pG), ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h27, hprox, hpole]
        with r hr hr27 hrp hrpole
      have hm_nn := proximity_nonneg (lm2T F G a₄)⁻¹ r
      have hch1 := characteristic_def (lm2T F G a₄)⁻¹ r
      have hch2 := characteristic_def (lm2T F G a₄) r
      have hL_eq : ∀ s : Fin 4, L (aI s) = normTarget a₄ s := fun s ↦ by
        fin_cases s <;> simp [normTarget, hL0, hL1, hL2, ha₄_eq]
      simp_rw [hL_eq]; linarith
    · push Not at hex
      obtain ⟨SF, SG, hSF, hSG, hev⟩ := hle_of_reg_pt 0 fun z hrz ↦ by
        rw [hsum_zero z fun j ↦ hex j z hrz]; exact Nat.cast_nonneg _
      refine ⟨SF, SG, hSF, hSG, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hev] with r hr hr_le
      rw [inv_zero, valence_zero] at hr_le
      have hgt_nn : 0 ≤ ∑ s : Fin 4,
          (targetReducedValenceGT F (L (aI s)) (kI s) r +
            targetReducedValenceGT G (L (aI s)) (kI s) r) :=
        Finset.sum_nonneg fun s _ ↦ add_nonneg
          (targetReducedValenceGT_nonneg _ _ _ hr) (targetReducedValenceGT_nonneg _ _ _ hr)
      linarith
  obtain ⟨SF, SG, hSF, hSG, hnorm⟩ := hnorm_ineq
  have hLE_diff : ∀ j ∈ J, IsSmallError f
      (fun r ↦ targetReducedValenceLE f (a j) (k j) r -
        targetReducedValenceLE F (L (a j)) (k j) r) := fun j _ ↦ by
    have h := (targetReducedValenceLE_mobiusFun_sub_isSmallError hf (k j) h10 h12 h02
      (hsf _) (hsf _) (hsf _) (hsf j)).neg
    simpa only [F, L, neg_sub] using h
  have hGT_diffF : ∀ s : Fin 4, IsSmallError f
      (fun r ↦ targetReducedValenceGT F (L (aI s)) (kI s) r -
        targetReducedValenceGT f (aI s) (kI s) r) := fun s ↦
    targetReducedValenceGT_mobiusFun_sub_isSmallError hf (kI s) h10 h12 h02
      (hsf _) (hsf _) (hsf _) (hsf _)
  have hGT_diffG : ∀ s : Fin 4, IsSmallError g
      (fun r ↦ targetReducedValenceGT G (L (aI s)) (kI s) r -
        targetReducedValenceGT g (aI s) (kI s) r) := fun s ↦
    targetReducedValenceGT_mobiusFun_sub_isSmallError hg (kI s) h10 h12 h02
      (hsg _) (hsg _) (hsg _) (hsg _)
  refine ⟨fun r ↦ SF r +
      (∑ j ∈ J, (targetReducedValenceLE f (a j) (k j) r -
        targetReducedValenceLE F (L (a j)) (k j) r)) +
      (∑ s : Fin 4, (targetReducedValenceGT F (L (aI s)) (kI s) r -
        targetReducedValenceGT f (aI s) (kI s) r)),
    fun r ↦ SG r +
      (∑ s : Fin 4, (targetReducedValenceGT G (L (aI s)) (kI s) r -
        targetReducedValenceGT g (aI s) (kI s) r)),
    (hSF.add (IsSmallError.sum J _ hLE_diff)).add
      (IsSmallError.sum Finset.univ _ fun s _ ↦ hGT_diffF s),
    hSG.add (IsSmallError.sum Finset.univ _ fun s _ ↦ hGT_diffG s), ?_⟩
  filter_upwards [hnorm] with r hr
  have hsumI : ∀ u : MeromorphicFun K,
      (∑ s : Fin 4, targetReducedValenceGT u (aI s) (kI s) r) =
      ∑ s ∈ I, targetReducedValenceGT u (a s) (k s) r := fun u ↦
    (Equiv.sum_comp eI (fun x : I ↦ targetReducedValenceGT u (a x.1) (k x.1) r)).trans
      (Finset.sum_coe_sort I (fun s ↦ targetReducedValenceGT u (a s) (k s) r))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hr ⊢
  rw [← hsumI f, ← hsumI g]; linarith

private theorem sharing_reducedValenceLE_one_bound [CharZero K] {q : ℕ} (hq : 5 ≤ q)
    {f g : MeromorphicFun K} (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsf : ∀ j : Fin q, IsSmallFun f (a j)) (hsg : ∀ j : Fin q, IsSmallFun g (a j))
    (k : Fin q → ℕ∞)
    (hshare : ∀ j : Fin q, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j))
    (hfg : f ≠ g) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧
      ∀ᶠ r in atTop,
        ((q : ℝ) - 4) * (∑ j : Fin q, targetReducedValenceLE f (a j) (k j) r) ≤
          4 * (∑ j : Fin q,
            (targetReducedValenceGT f (a j) (k j) r +
              targetReducedValenceGT g (a j) (k j) r)) +
            S₁ r + S₂ r := by
  classical
  let subs : Finset (Finset (Fin q)) := (Finset.univ : Finset (Fin q)).powersetCard 4
  choose S₁_sub S₂_sub hS₁_sub hS₂_sub h_ev using fun I (hI : I ∈ subs) ↦
    lemma2 hf hg a hinj hsf hsg k hshare hfg I (Finset.mem_powersetCard.mp hI).2
  have hchoose_pos : (0 : ℝ) < ((q - 1).choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ q - 1)
  have hcard_subs : subs.card = q.choose 4 := by simp [subs, Finset.card_powersetCard]
  have hcount_j : ∀ j : Fin q, (subs.filter (fun I ↦ j ∈ I)).card = (q - 1).choose 3 := fun j ↦ by
    have hbij : (subs.filter (fun I ↦ j ∈ I)).card =
        ((Finset.univ.erase j : Finset (Fin q)).powersetCard 3).card := by
      refine Finset.card_bij (fun I _ ↦ I.erase j) ?_ ?_ ?_
      · intro I hI; rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
        rw [Finset.mem_powersetCard]
        exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩,
          by rw [Finset.card_erase_of_mem hI.2, hI.1.2]⟩
      · intro I₁ hI₁ I₂ hI₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hI₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hI₂).2, heq]
      · intro t ht; rw [Finset.mem_powersetCard] at ht
        have hj_nt : j ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
        refine ⟨insert j t, ?_, Finset.erase_insert hj_nt⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hj_nt, ht.2]⟩,
          Finset.mem_insert_self j t⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  have hchoose_id : (q : ℝ) * ((q - 1).choose 3 : ℝ) = 4 * (q.choose 4 : ℝ) := by
    have hnat : q * (q - 1).choose 3 = 4 * q.choose 4 := by
      have h := Nat.add_one_mul_choose_eq (q - 1) 3
      rw [show q - 1 + 1 = q by omega] at h; linarith
    exact_mod_cast hnat
  let S₁_avg : ℝ → ℝ := fun r ↦
    ((q - 1).choose 3 : ℝ)⁻¹ * (4 * ∑ I ∈ subs.attach, S₁_sub I.1 I.2 r)
  let S₂_avg : ℝ → ℝ := fun r ↦
    ((q - 1).choose 3 : ℝ)⁻¹ * (4 * ∑ I ∈ subs.attach, S₂_sub I.1 I.2 r)
  refine ⟨S₁_avg, S₂_avg,
    ((IsSmallError.sum subs.attach _ fun I _ ↦ hS₁_sub I.1 I.2).const_mul 4).const_mul _,
    ((IsSmallError.sum subs.attach _ fun I _ ↦ hS₂_sub I.1 I.2).const_mul 4).const_mul _, ?_⟩
  have hall := Filter.eventually_all_finset subs.attach |>.mpr fun I _ ↦ h_ev I.1 I.2
  filter_upwards [hall] with r hr
  let sumLE := ∑ j : Fin q, targetReducedValenceLE f (a j) (k j) r
  let sumGT := ∑ j : Fin q,
    (targetReducedValenceGT f (a j) (k j) r + targetReducedValenceGT g (a j) (k j) r)
  have hdouble : ∀ (u : Fin q → ℝ),
      (∑ I ∈ subs.attach, ∑ s ∈ I.1, u s) =
        ((q - 1).choose 3 : ℝ) * ∑ j : Fin q, u j := fun u ↦ by
    rw [Finset.sum_attach subs (fun I ↦ ∑ s ∈ I, u s)]
    have h2 : (∑ I ∈ subs, ∑ s ∈ I, u s) =
        ∑ I ∈ subs, ∑ j : Fin q, if j ∈ I then u j else 0 := Finset.sum_congr rfl fun I _ ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, hcount_j j, nsmul_eq_mul]
  have hsum_le : ∑ I ∈ subs.attach, (sumLE - ∑ s ∈ I.1, targetReducedValenceLE f (a s) (k s) r) ≤
      ∑ I ∈ subs.attach, ((∑ s ∈ I.1, (targetReducedValenceGT f (a s) (k s) r +
        targetReducedValenceGT g (a s) (k s) r)) + S₁_sub I.1 I.2 r + S₂_sub I.1 I.2 r) := by
    refine Finset.sum_le_sum fun I hI ↦ ?_
    have hsdiff := Finset.sum_sdiff (f := fun j ↦ targetReducedValenceLE f (a j) (k j) r)
      (Finset.subset_univ I.1)
    have hI_le := hr I hI; dsimp only [sumLE]; linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, hcard_subs, nsmul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hdouble, hdouble] at hsum_le
  have hL : ((q - 1).choose 3 : ℝ) * (((q : ℝ) - 4) * sumLE) =
      4 * ((q.choose 4 : ℝ) * sumLE - ((q - 1).choose 3 : ℝ) * sumLE) := by
    calc ((q - 1).choose 3 : ℝ) * (((q : ℝ) - 4) * sumLE)
        = ((q : ℝ) * ((q - 1).choose 3 : ℝ) - 4 * ((q - 1).choose 3 : ℝ)) * sumLE := by ring
      _ = (4 * (q.choose 4 : ℝ) - 4 * ((q - 1).choose 3 : ℝ)) * sumLE := by rw [hchoose_id]
      _ = 4 * ((q.choose 4 : ℝ) * sumLE - ((q - 1).choose 3 : ℝ) * sumLE) := by ring
  have hR : ((q - 1).choose 3 : ℝ) * (4 * sumGT + S₁_avg r + S₂_avg r) =
      4 * (((q - 1).choose 3 : ℝ) * sumGT +
        (∑ I ∈ subs.attach, S₁_sub I.1 I.2 r) + (∑ I ∈ subs.attach, S₂_sub I.1 I.2 r)) := by
    dsimp only [S₁_avg, S₂_avg]
    rw [mul_add, mul_add, ← mul_assoc _ _ (4 * _), ← mul_assoc _ _ (4 * _),
      mul_inv_cancel₀ hchoose_pos.ne', one_mul, one_mul]; ring
  exact le_of_mul_le_mul_left (by rw [hL, hR]; linarith) hchoose_pos

/-- Sharing-target reduced-valence inequality: for `q ≥ 5` distinct small functions `a_j` shared
by distinct nonconstant meromorphic functions `f ≠ g` up to multiplicities `k_j`, the weighted sum
of reduced valences of `f` and `g` is controlled by the higher-multiplicity tails with factor
`(q + 4) / (q - 4)`. -/
theorem sharing_reducedValence_bound [CharZero K] {q : ℕ} (hq : 5 ≤ q)
    {f g : MeromorphicFun K} (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsf : ∀ j : Fin q, IsSmallFun f (a j)) (hsg : ∀ j : Fin q, IsSmallFun g (a j))
    (k : Fin q → ℕ∞)
    (hshare : ∀ j : Fin q, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j))
    (hfg : f ≠ g) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧
      ∀ᶠ r in atTop,
        ((q : ℝ) - 4) *
          (∑ j : Fin q, (targetReducedValence f (a j) r + targetReducedValence g (a j) r)) ≤
          ((q : ℝ) + 4) *
            (∑ j : Fin q,
              (targetReducedValenceGT f (a j) (k j) r +
                targetReducedValenceGT g (a j) (k j) r)) +
            S₁ r + S₂ r := by
  obtain ⟨S₁f, S₂f, hS₁f, hS₂f, hbf⟩ :=
    sharing_reducedValenceLE_one_bound hq hf hg a hinj hsf hsg k hshare hfg
  obtain ⟨S₁g, S₂g, hS₁g, hS₂g, hbg⟩ :=
    sharing_reducedValenceLE_one_bound hq hg hf a hinj hsg hsf k
      (fun j ↦ (hshare j).symm) hfg.symm
  refine ⟨fun r ↦ S₁f r + S₂g r, fun r ↦ S₂f r + S₁g r, hS₁f.add hS₂g, hS₂f.add hS₁g, ?_⟩
  filter_upwards [hbf, hbg] with r hrf hrg
  have hdec_fg :
      (∑ j : Fin q, (targetReducedValence f (a j) r + targetReducedValence g (a j) r)) =
      (∑ j : Fin q, targetReducedValenceLE f (a j) (k j) r) +
        (∑ j : Fin q, targetReducedValenceLE g (a j) (k j) r) +
        (∑ j : Fin q, (targetReducedValenceGT f (a j) (k j) r +
          targetReducedValenceGT g (a j) (k j) r)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := targetReducedValenceLE_add_targetReducedValenceGT f (a j) (k j) r
    have h2 := targetReducedValenceLE_add_targetReducedValenceGT g (a j) (k j) r
    linarith
  have hswap : (∑ j : Fin q,
      (targetReducedValenceGT g (a j) (k j) r + targetReducedValenceGT f (a j) (k j) r)) =
      ∑ j : Fin q, (targetReducedValenceGT f (a j) (k j) r +
        targetReducedValenceGT g (a j) (k j) r) :=
    Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  rw [hswap] at hrg; rw [hdec_fg]; linarith

/-- Uniqueness theorem with general truncated multiplicities: if two nonconstant meromorphic
functions `f` and `g` share `q ≥ 5` distinct small functions `a_j` up to truncation levels
`k_j : ℕ∞` satisfying `∑ j, (k_j + 1)⁻¹ < 2 * q * (q - 4) / (5 * (q + 4))`, then `f = g`. -/
theorem theorem2 [CharZero K] {q : ℕ} (hq : 5 ≤ q)
    {f g : MeromorphicFun K} (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsf : ∀ j : Fin q, IsSmallFun f (a j)) (hsg : ∀ j : Fin q, IsSmallFun g (a j))
    (k : Fin q → ℕ∞)
    (hlt : (∑ j : Fin q, (((k j : ℝ≥0∞) + 1)⁻¹).toReal) <
      (2 * (q : ℝ) * ((q : ℝ) - 4)) / (5 * ((q : ℝ) + 4)))
    (hshare : ∀ j : Fin q, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j)) :
    f = g := by
  by_contra hfg
  let w : Fin q → ℝ := fun j ↦ (((k j : ℝ≥0∞) + 1)⁻¹).toReal
  obtain ⟨S_s1, S_s2, hSs1, hSs2, hshare_bnd⟩ :=
    sharing_reducedValence_bound hq hf hg a hinj hsf hsg k hshare hfg
  obtain ⟨S_t1, hSt1, hth1f⟩ := theorem1 hq hf a hinj hsf
  obtain ⟨S_t2, hSt2, hth1g⟩ := theorem1 hq hg a hinj hsg
  have hgt_bound : ∀ {u : MeromorphicFun K}, ¬ u.IsConst →
      (∀ j : Fin q, IsSmallFun u (a j)) →
      ∃ S : ℝ → ℝ, IsSmallError u S ∧ ∀ᶠ r in atTop,
        (∑ j : Fin q, targetReducedValenceGT u (a j) (k j) r) ≤
          (∑ j : Fin q, w j) * characteristic u r + S r := by
    intro u hu hsu
    choose S_v hSv hv using fun j : Fin q ↦
      targetValence_le_characteristic_add_isSmallError hu (hsu j)
    refine ⟨fun r ↦ ∑ j : Fin q, w j * S_v j r,
      IsSmallError.sum Finset.univ _ fun j _ ↦ (hSv j).const_mul (w j), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hpt_j : ∀ j : Fin q,
        targetReducedValenceGT u (a j) (k j) r ≤ w j * (characteristic u r + S_v j r) := by
      intro j; dsimp only [w]
      cases hkj : k j with
      | top =>
        rw [targetReducedValenceGT_top, ENat.toENNReal_top, top_add, ENNReal.inv_top,
          ENNReal.toReal_zero, zero_mul]
      | coe n =>
        rw [ENat.toENNReal_coe, ENNReal.toReal_inv,
          ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
        have h1 := mul_targetReducedValenceGT_le_targetValenceGT u (a j) n hr
        have h2 := targetValenceGT_le_targetValence u (a j) n hr
        have h3 := hv j r; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact le_of_mul_le_mul_left (by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]; linarith) hpos
    calc (∑ j : Fin q, targetReducedValenceGT u (a j) (k j) r)
        ≤ ∑ j : Fin q, w j * (characteristic u r + S_v j r) := Finset.sum_le_sum fun j _ ↦ hpt_j j
      _ = (∑ j : Fin q, w j) * characteristic u r + ∑ j : Fin q, w j * S_v j r := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  obtain ⟨S_vf, hSvf, hgt_f⟩ := hgt_bound hf hsf
  obtain ⟨S_vg, hSvg, hgt_g⟩ := hgt_bound hg hsg
  have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub4_pos : (0 : ℝ) < (q : ℝ) - 4 := by linarith
  have hq_add4_pos : (0 : ℝ) < (q : ℝ) + 4 := by linarith
  let c : ℝ := (2 * (q : ℝ) * ((q : ℝ) - 4)) / 5 - ((q : ℝ) + 4) * (∑ j : Fin q, w j)
  have hc_pos : 0 < c := by
    have hmul := mul_lt_mul_of_pos_left hlt hq_add4_pos
    have heq : ((q : ℝ) + 4) * ((2 * (q : ℝ) * ((q : ℝ) - 4)) / (5 * ((q : ℝ) + 4))) =
        (2 * (q : ℝ) * ((q : ℝ) - 4)) / 5 := by field_simp
    dsimp only [c, w]; linarith
  let S₁ : ℝ → ℝ := fun r ↦ ((q : ℝ) - 4) * S_t1 r + S_s1 r + ((q : ℝ) + 4) * S_vf r
  let S₂ : ℝ → ℝ := fun r ↦ ((q : ℝ) - 4) * S_t2 r + S_s2 r + ((q : ℝ) + 4) * S_vg r
  have hS₁ : IsSmallError f S₁ := ((hSt1.const_mul _).add hSs1).add (hSvf.const_mul _)
  have hS₂ : IsSmallError g S₂ := ((hSt2.const_mul _).add hSs2).add (hSvg.const_mul _)
  have hcontr : ∀ᶠ r in atTop, c * (characteristic f r + characteristic g r) ≤ S₁ r + S₂ r := by
    filter_upwards [hshare_bnd, hth1f, hth1g, hgt_f, hgt_g]
      with r hr_sh hr_t1f hr_t1g hr_gtf hr_gtg
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hr_t1f hr_t1g) hq_sub4_pos.le
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hr_gtf hr_gtg) hq_add4_pos.le
    simp only [Finset.sum_add_distrib] at hr_sh
    have hL1 : ((q : ℝ) - 4) * (2 * (q : ℝ) / 5 * characteristic f r +
        2 * (q : ℝ) / 5 * characteristic g r) =
      (2 * (q : ℝ) * ((q : ℝ) - 4) / 5) * (characteristic f r + characteristic g r) := by ring
    have hR1 : ((q : ℝ) - 4) * ((∑ i : Fin q, targetReducedValence f (a i) r) + S_t1 r +
        ((∑ i : Fin q, targetReducedValence g (a i) r) + S_t2 r)) =
      ((q : ℝ) - 4) * ((∑ i : Fin q, targetReducedValence f (a i) r) +
        (∑ i : Fin q, targetReducedValence g (a i) r)) +
        ((q : ℝ) - 4) * S_t1 r + ((q : ℝ) - 4) * S_t2 r := by ring
    have hR2 : ((q : ℝ) + 4) * ((∑ j : Fin q, w j) * characteristic f r + S_vf r +
        ((∑ j : Fin q, w j) * characteristic g r + S_vg r)) =
      ((q : ℝ) + 4) * (∑ j : Fin q, w j) * (characteristic f r + characteristic g r) +
        ((q : ℝ) + 4) * S_vf r + ((q : ℝ) + 4) * S_vg r := by ring
    rw [hL1, hR1] at h1; rw [hR2] at h2; dsimp only [c, S₁, S₂]; linarith
  exact false_of_mul_add_characteristic_le_isSmallError hf hg hc_pos hS₁ hS₂ hcontr

end Section4MainTheorems

end Papers.arxiv_2111_08917
