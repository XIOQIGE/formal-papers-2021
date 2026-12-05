module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Papers.arxiv_2111_12882.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Concrete Moduli of Continuity, Examples in $\mathscr{F}$, and Double Legendre Transform

Formalizes the concrete families and modulus constructions from `arXiv:2111.12882`
(`main.tex`, Section 1.1, lines 144–181, Corollaries A–B, lines 235–253, and Section 2,
lines 366–439):

* Truncation and derivative-based concavity criteria for `IsConcaveModulus`;
* The `V^2` / `V` illustration (`main.tex:145–148`);
* The Manneville–Pomeau family `mannevilleCoeff s`, the Kloeckner moduli `alphaBetaModulus`,
  their scaling inequality (`main.tex:168`), and verification of the compatibility `liminf`
  condition for `0 < s < α < 1` and `0 ≤ βbar ≤ β`;
* Slowly varying iterated-logarithm coefficients `slowlyVaryingCoeff k A`, concave moduli
  `iterLog2Modulus` and `slowPotModulus`, the calculus limit (`main.tex:178`), and verification
  of the compatibility `liminf` condition;
* The concave double Legendre transform construction `doubleLegendreModulus` (`main.tex:389–423`).
-/

public section

namespace Papers.arxiv_2111_12882

open Filter Set
open scoped Topology

/-! ### 1. Truncation and Calculus Concavity Helpers -/

private lemma continuousWithinAt_Icc_zero_of_tendsto_nhdsGT {g : ℝ → ℝ} {x₀ : ℝ}
    (hzero : g 0 = 0) (hlim : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ContinuousWithinAt g (Set.Icc 0 x₀) 0 := by
  have hsub : Set.Icc (0 : ℝ) x₀ ⊆ {0} ∪ Set.Ioi 0 := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inl h.symm) Or.inr
  rw [ContinuousWithinAt, hzero]
  refine (Tendsto.mono_left ?_ (nhdsWithin_mono 0 hsub))
  rw [nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
  exact ⟨by simpa [hzero] using tendsto_pure_nhds g (0 : ℝ), hlim⟩

/-- Truncating a continuous, non-decreasing, concave function `g` on `[0, x₀]` with `g 0 = 0`
at `x₀ > 0` produces a concave modulus of continuity in $\mathcal{M}$. -/
theorem isConcaveModulus_comp_min {g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcont : ContinuousOn g (Set.Icc 0 x₀)) (hmono : MonotoneOn g (Set.Icc 0 x₀))
    (hzero : g 0 = 0) (hconc : ConcaveOn ℝ (Set.Icc 0 x₀) g) :
    IsConcaveModulus (fun x ↦ g (min x x₀)) := by
  rw [isConcaveModulus_iff]
  have hmaps : MapsTo (fun x : ℝ ↦ min x x₀) (Set.Ici 0) (Set.Icc 0 x₀) := fun x hx ↦
    ⟨le_min hx hx₀.le, min_le_right x x₀⟩
  refine ⟨hcont.comp (continuous_id.min continuous_const).continuousOn hmaps,
    fun x hx y hy hxy ↦ hmono (hmaps hx) (hmaps hy) (min_le_min_right x₀ hxy),
    by simp [min_eq_left hx₀.le, hzero], ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hle : a * min x x₀ + b * min y x₀ ≤ min (a * x + b * y) x₀ :=
    le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
      ((add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans_eq
        (by linear_combination x₀ * hab))
  have hcomb : a * min x x₀ + b * min y x₀ ∈ Set.Icc 0 x₀ :=
    ⟨add_nonneg (mul_nonneg ha (hmaps hx).1) (mul_nonneg hb (hmaps hy).1),
      hle.trans (min_le_right _ _)⟩
  have h1 := hconc.2 (hmaps hx) (hmaps hy) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  exact h1.trans (hmono hcomb (hmaps (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))) hle)

private lemma concaveOn_of_ordered_pair {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → ℝ}
    (haux : ∀ u ∈ s, ∀ v ∈ s, u < v → ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
      p * g u + q * g v ≤ g (p * u + q * v)) :
    ConcaveOn ℝ s g := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact haux x hx y hy hxy a b ha_pos hb_pos hab
  · have h1 : a * x + b * x = x := by linear_combination x * hab
    have h2 : a * g x + b * g x = g x := by linear_combination g x * hab
    rw [h1, h2]
  · have h := haux y hy x hx hyx b a hb_pos ha_pos (by linarith)
    rw [add_comm (b * y) (a * x)] at h
    linarith

/-- A function continuous on `[0, x₀]` (`x₀ > 0`) whose derivative on `(0, x₀)` is antitone
is concave on `[0, x₀]`. -/
theorem concaveOn_Icc_of_antitoneOn_deriv {g g' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcont : ContinuousOn g (Set.Icc 0 x₀))
    (hderiv : ∀ x ∈ Set.Ioo 0 x₀, HasDerivAt g (g' x) x)
    (hanti : AntitoneOn g' (Set.Ioo 0 x₀)) :
    ConcaveOn ℝ (Set.Icc 0 x₀) g := by
  have hopen : ConcaveOn ℝ (Set.Ioo 0 x₀) g :=
    concaveOn_of_ordered_pair (convex_Ioo 0 x₀) fun u hu v hv huv p q hp hq hpq ↦ by
      let z : ℝ := p * u + q * v
      have hzu_eq : z - u = q * (v - u) := by dsimp only [z]; linear_combination u * hpq
      have hvz_eq : v - z = p * (v - u) := by dsimp only [z]; linear_combination -v * hpq
      have huz : u < z := by nlinarith
      have hzv : z < v := by nlinarith
      have hc : ContinuousOn g (Set.Icc u v) := fun w hw ↦
        (hderiv w ⟨hu.1.trans_le hw.1, hw.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g g' huz
        (hc.mono (Set.Icc_subset_Icc_right hzv.le))
        fun w hw ↦ hderiv w ⟨hu.1.trans hw.1, (hw.2.trans hzv).trans hv.2⟩
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g g' hzv
        (hc.mono (Set.Icc_subset_Icc_left huz.le))
        fun w hw ↦ hderiv w ⟨(hu.1.trans huz).trans hw.1, hw.2.trans hv.2⟩
      have hgle : g' c₂ ≤ g' c₁ := hanti ⟨hu.1.trans hc₁.1, (hc₁.2.trans hzv).trans hv.2⟩
        ⟨(hu.1.trans huz).trans hc₂.1, hc₂.2.trans hv.2⟩ (hc₁.2.trans hc₂.1).le
      rw [hs₁, hs₂] at hgle
      have hzu_pos : 0 < z - u := sub_pos.mpr huz
      have hvz_pos : 0 < v - z := sub_pos.mpr hzv
      have hmul : (g v - g z) * (z - u) ≤ (g z - g u) * (v - z) := by
        have := mul_le_mul_of_nonneg_right hgle (mul_pos hvz_pos hzu_pos).le
        field_simp [hvz_pos.ne', hzu_pos.ne'] at this
        linarith
      rw [hzu_eq, hvz_eq] at hmul
      have hlin : (g v - g z) * q ≤ (g z - g u) * p :=
        le_of_mul_le_mul_right (by linarith) (sub_pos.mpr huv)
      linear_combination hlin + g z * hpq
  refine concaveOn_of_ordered_pair (convex_Icc 0 x₀) fun u hu v hv huv p q hp hq hpq ↦ ?_
  let eps : ℕ → ℝ := fun n ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) + 1)
  let un : ℕ → ℝ := fun n ↦ u + eps n * (v - u)
  let vn : ℕ → ℝ := fun n ↦ v - eps n * (v - u)
  have heps : Tendsto eps atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hmem : ∀ n, un n ∈ Set.Ioo 0 x₀ ∧ vn n ∈ Set.Ioo 0 x₀ := fun n ↦ by
    have hpos : 0 < eps n := by positivity
    have hlt : eps n < 1 := by
      dsimp only [eps]; rw [div_lt_one (by positivity)]; push_cast; linarith
    exact ⟨⟨by nlinarith [hu.1], by nlinarith [hv.2]⟩,
      ⟨by nlinarith [hu.1], by nlinarith [hv.2]⟩⟩
  have hun : Tendsto un atTop (𝓝[Set.Icc 0 x₀] u) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.add (heps.mul tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hmem n).1)
  have hvn : Tendsto vn atTop (𝓝[Set.Icc 0 x₀] v) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.sub (heps.mul tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hmem n).2)
  have hcomb : Tendsto (fun n ↦ p * un n + q * vn n) atTop (𝓝[Set.Icc 0 x₀] (p * u + q * v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hun)).add
        (tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hvn)))
      (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self
        (convex_Ioo (0 : ℝ) x₀ (hmem n).1 (hmem n).2 hp.le hq.le hpq))
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul ((hcont u hu).tendsto.comp hun)).add
      (tendsto_const_nhds.mul ((hcont v hv).tendsto.comp hvn)))
    ((hcont _ ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩).tendsto.comp hcomb)
    (Eventually.of_forall fun n ↦ by
      simpa only [smul_eq_mul, Function.comp_apply] using
        hopen.2 (hmem n).1 (hmem n).2 hp.le hq.le hpq)

private lemma isConcaveModulus_of_hasDerivAt_antitone {g g' : ℝ → ℝ} {x₁ : ℝ}
    (hx₁ : 0 < x₁) (hzero : g 0 = 0) (hlim : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ x ∈ Set.Ioc 0 x₁, HasDerivAt g (g' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo 0 x₁, 0 ≤ g' x) (hanti : AntitoneOn g' (Set.Ioo 0 x₁)) :
    IsConcaveModulus (fun x ↦ g (min x x₁)) := by
  have hcont : ContinuousOn g (Set.Icc 0 x₁) := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ continuousWithinAt_Icc_zero_of_tendsto_nhdsGT
        hzero hlim)
      fun hx_pos ↦ (hderiv x ⟨hx_pos, hx.2⟩).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 x₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x₁) hcont
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hx.1, hx.2.le⟩).deriv]
        exact hnonneg x hx)
  exact isConcaveModulus_comp_min hx₁ hcont hmono hzero
    (concaveOn_Icc_of_antitoneOn_deriv hx₁ hcont (fun x hx ↦ hderiv x ⟨hx.1, hx.2.le⟩) hanti)

/-! ### 2. Illustration: `ω = V^2` and `Ω = V` Near the Origin (`main.tex:145–148`) -/

/-- Illustration (`main.tex:145–148`): if `V` defines a map in $\mathscr{F}$ with index `σ > 0`
and `ω = V^2`, `Ω = V` near `0⁺`, then condition `(1)` holds for every `c > 0`. -/
theorem compat_liminf_sq_self {V ω Ω : ℝ → ℝ} {σ c : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hσ : 0 < σ) (hc : 0 < c)
    (hω : ∀ᶠ x in 𝓝[>] (0 : ℝ), ω x = (V x) ^ 2)
    (hΩ : ∀ᶠ x in 𝓝[>] (0 : ℝ), Ω x = V x) :
    (0 : EReal) < Filter.liminf
      (fun x : ℝ ↦ ((V x / ω x * (Ω ((1 + c) * x) - Ω x) : ℝ) : EReal)) (𝓝[>] 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ (1 + c) * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_mul (1 + c)).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun x hx ↦ mul_pos (by linarith) hx⟩
  have hlim : Tendsto (fun x : ℝ ↦ V x / ω x * (Ω ((1 + c) * x) - Ω x))
      (𝓝[>] 0) (𝓝 ((1 + c) ^ σ - 1)) := by
    refine ((hV.isRegularlyVaryingAtZero.tendsto_div (by linarith : 0 < 1 + c)).sub
      tendsto_const_nhds).congr' ?_
    filter_upwards [hV.isRegularlyVaryingAtZero.eventually_pos, hω, hΩ, hmul.eventually hΩ]
      with x hVx hωx hΩx hΩcx
    rw [hωx, hΩx, hΩcx]; field_simp [hVx.ne']
  rw [(EReal.tendsto_coe.mpr hlim).liminf_eq]
  exact EReal.coe_lt_coe_iff.mpr (sub_pos.mpr (Real.one_lt_rpow (by linarith) hσ))

/-! ### 3. Manneville–Pomeau Family `T_s` and Modulus `ω_{α, β}` (`main.tex:150–171`) -/

/-- Coefficient function $V_s(x) = x^s$ (extended by $0$ on $(-\infty, 0)$) for the
Manneville–Pomeau map $T_s(x) = x(1 + x^s) \bmod 1$. -/
noncomputable def mannevilleCoeff (s x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ s else 0

lemma mannevilleCoeff_def (s x : ℝ) :
    mannevilleCoeff s x = if 0 ≤ x then x ^ s else 0 := by
  rw [mannevilleCoeff]

@[simp]
lemma mannevilleCoeff_apply_nonneg {s x : ℝ} (hx : 0 ≤ x) :
    mannevilleCoeff s x = x ^ s := by
  rw [mannevilleCoeff_def, ite_eq_left hx]

lemma mannevilleCoeff_zero {s : ℝ} (hs : 0 < s) : mannevilleCoeff s 0 = 0 := by
  rw [mannevilleCoeff_apply_nonneg le_rfl, Real.zero_rpow hs.ne']

lemma mannevilleCoeff_one (s : ℝ) : mannevilleCoeff s 1 = 1 := by
  rw [mannevilleCoeff_apply_nonneg zero_le_one, Real.one_rpow]

/-- For $s \in (0, 1)$, $V_s(x) = x^s$ satisfies `IsIndifferentExpandingCoeff` with index $s$. -/
theorem isIndifferentExpandingCoeff_mannevilleCoeff {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IsIndifferentExpandingCoeff (mannevilleCoeff s) s := by
  rw [isIndifferentExpandingCoeff_iff]
  refine ⟨hs.1.le, (Real.continuous_rpow_const hs.1.le).continuousOn.congr
      (fun x hx ↦ mannevilleCoeff_apply_nonneg hx),
    fun x hx y hy hxy ↦ by
      rw [mannevilleCoeff_apply_nonneg hx, mannevilleCoeff_apply_nonneg hy]
      exact Real.rpow_le_rpow hx hxy hs.1.le,
    mannevilleCoeff_zero hs.1, ⟨1, le_rfl, by simp⟩, ?_⟩
  rw [Asymptotics.isRegularlyVaryingAtZero_iff]
  refine ⟨eventually_mem_nhdsWithin.mono fun u hu ↦ by
      rw [mannevilleCoeff_apply_nonneg (Set.mem_Ioi.mp hu).le]
      exact Real.rpow_pos_of_pos hu s,
    fun c hc ↦ tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)⟩
  have hu_pos : 0 < u := hu
  dsimp only
  rw [mannevilleCoeff_apply_nonneg (mul_pos hc hu_pos).le,
    mannevilleCoeff_apply_nonneg hu_pos.le, Real.mul_rpow hc.le hu_pos.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hu_pos s).ne']

/-- The Manneville–Pomeau map $T_s$ belongs to $\mathscr{F}$ for every $s \in (0, 1)$. -/
theorem inFamilyF_manneville {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    InFamilyF (circleMapOfCoeff (mannevilleCoeff s)) := by
  rw [inFamilyF_iff]
  exact ⟨mannevilleCoeff s, s, isIndifferentExpandingCoeff_mannevilleCoeff hs, rfl⟩

/-- Explicit formula $T_s(x) = x + x^{s+1} \bmod 1$ for $x \in [0, 1)$ and $s \in (0, 1)$. -/
theorem circleMapOfCoeff_mannevilleCoeff_coe {s x : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleMapOfCoeff (mannevilleCoeff s) (x : UnitAddCircle) =
      ((x + x ^ (s + 1) : ℝ) : UnitAddCircle) := by
  rw [circleMapOfCoeff_coe_of_mem _ hx, mannevilleCoeff_apply_nonneg hx.1]
  congr 1
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [zero_mul, zero_add, Real.zero_rpow (by linarith [hs.1])]
  · rw [mul_add, mul_one, mul_comm x (x ^ s), ← Real.rpow_add_one hx_pos.ne']

/-- Raw expression $x^\alpha (-\log x)^{-\beta}$ (extended by $0$ on $(-\infty, 0]$) for the
Kloeckner modulus $\omega_{\alpha,\beta}$ (`main.tex:152–162`). -/
noncomputable def alphaBetaRaw (α β x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x ^ α * (-Real.log x) ^ (-β)

lemma alphaBetaRaw_def (α β x : ℝ) :
    alphaBetaRaw α β x = if x ≤ 0 then 0 else x ^ α * (-Real.log x) ^ (-β) := by
  rw [alphaBetaRaw]

@[simp]
lemma alphaBetaRaw_of_nonpos {α β x : ℝ} (hx : x ≤ 0) : alphaBetaRaw α β x = 0 := by
  rw [alphaBetaRaw_def, ite_eq_left hx]

lemma alphaBetaRaw_of_pos {α β x : ℝ} (hx : 0 < x) :
    alphaBetaRaw α β x = x ^ α * (-Real.log x) ^ (-β) := by
  rw [alphaBetaRaw_def, ite_eq_right (not_le.mpr hx)]

/-- Truncated Kloeckner modulus $\omega_{\alpha,\beta}(x) = \omega_{\alpha,\beta}^{\mathrm{raw}}
(\min(x, x_0))$ (`main.tex:154–162`). -/
noncomputable def alphaBetaModulus (α β x₀ x : ℝ) : ℝ :=
  alphaBetaRaw α β (min x x₀)

lemma alphaBetaModulus_def (α β x₀ x : ℝ) :
    alphaBetaModulus α β x₀ x = alphaBetaRaw α β (min x x₀) := by
  rw [alphaBetaModulus]

lemma alphaBetaModulus_of_pos_le {α β x₀ x : ℝ} (hx : 0 < x) (hx₀ : x ≤ x₀) :
    alphaBetaModulus α β x₀ x = x ^ α * (-Real.log x) ^ (-β) := by
  rw [alphaBetaModulus_def, min_eq_left hx₀, alphaBetaRaw_of_pos hx]

private lemma tendsto_alphaBetaRaw_nhdsGT_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β) :
    Tendsto (alphaBetaRaw α β) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hlog : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_mem_nhdsWithin.mono fun x _ ↦ by simp [Function.comp_apply, Real.log_inv])
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ (-β)) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (by linarith : 0 < β)).inv_tendsto_atTop).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
          dsimp only [Pi.inv_apply]; rw [Real.rpow_neg hu.le])
    refine (hrpow.comp hlog).congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
    simp [Function.comp_apply, alphaBetaRaw_of_pos (Set.mem_Ioi.mp hx)]
  · have hrpow : Tendsto (fun x : ℝ ↦ x ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const hα_pos.le).continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.zero_rpow hα_pos.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x hx
      have hlu : 1 ≤ -Real.log x := by
        have := Real.log_lt_log hx.1 hx.2; rw [Real.log_exp] at this; linarith
      rw [alphaBetaRaw_of_pos hx.1]
      exact mul_nonneg (Real.rpow_nonneg hx.1.le α) (Real.rpow_nonneg (by linarith) (-β))
    · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x hx
      have hlu : 1 ≤ -Real.log x := by
        have := Real.log_lt_log hx.1 hx.2; rw [Real.log_exp] at this; linarith
      rw [alphaBetaRaw_of_pos hx.1, Real.rpow_neg (by linarith)]
      exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (Real.one_le_rpow hlu hβ))
        (Real.rpow_nonneg hx.1.le α)).trans_eq (mul_one _)

private lemma hasDerivAt_neg_log_rpow {γ x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ (-Real.log t) ^ γ)
      (-γ * (-Real.log x) ^ (γ - 1) * x⁻¹) x := by
  have hu : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx hx1)
  convert ((Real.hasDerivAt_log hx.ne').fun_neg.rpow_const (p := γ) (Or.inl hu.ne')) using 1
  ring

private lemma hasDerivAt_alphaBetaRaw {α β x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (alphaBetaRaw α β)
      (x ^ (α - 1) * (α * (-Real.log x) ^ (-β) + β * (-Real.log x) ^ (-β - 1))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := α) (Or.inl hx.ne')
  have hprod := h1.fun_mul (hasDerivAt_neg_log_rpow (γ := -β) hx hx1)
  have heq : (fun t : ℝ ↦ t ^ α * (-Real.log t) ^ (-β)) =ᶠ[𝓝 x] alphaBetaRaw α β :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ (alphaBetaRaw_of_pos ht).symm
  convert hprod.congr_of_eventuallyEq heq.symm using 1
  have hxa : x ^ α * x⁻¹ = x ^ (α - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  linear_combination -β * (-Real.log x) ^ (-β - 1) * hxa

private lemma hasDerivAt_alphaBetaRaw_deriv {α β x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt
      (fun t : ℝ ↦ t ^ (α - 1) * (α * (-Real.log t) ^ (-β) + β * (-Real.log t) ^ (-β - 1)))
      (x ^ (α - 2) * (-Real.log x) ^ (-β - 2) *
        (α * (α - 1) * (-Real.log x) ^ 2 + β * (2 * α - 1) * (-Real.log x) + β * (β + 1))) x := by
  have hu : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx hx1)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * x ^ (α - 2)) x := by
    have h := (hasDerivAt_id x).rpow_const (p := α - 1) (Or.inl hx.ne')
    rw [show α - 1 - 1 = α - 2 by ring] at h
    simpa using h
  have h2 := ((hasDerivAt_neg_log_rpow (γ := -β) hx hx1).const_mul α).fun_add
    ((hasDerivAt_neg_log_rpow (γ := -β - 1) hx hx1).const_mul β)
  convert h1.fun_mul h2 using 1
  have hx2 : x ^ (α - 1) * x⁻¹ = x ^ (α - 2) := by
    rw [show α - 2 = (α - 1) + (-1) by ring, Real.rpow_add hx, Real.rpow_neg_one]
  have hu1 : (-Real.log x) ^ (-β - 1) = (-Real.log x) ^ (-β - 2) * (-Real.log x) := by
    nth_rw 1 [show -β - 1 = (-β - 2) + 1 by ring]
    rw [Real.rpow_add hu, Real.rpow_one]
  have hu0 : (-Real.log x) ^ (-β) = (-Real.log x) ^ (-β - 2) * (-Real.log x) ^ 2 := by
    nth_rw 1 [show -β = (-β - 2) + 2 by ring]
    rw [Real.rpow_add hu, Real.rpow_two]
  have hu2 : (-Real.log x) ^ (-β - 1 - 1) = (-Real.log x) ^ (-β - 2) := by congr 1; ring
  rw [hu2]
  have hre : x ^ (α - 1) * (α * (- -β * (-Real.log x) ^ (-β - 1) * x⁻¹) +
      β * (-(-β - 1) * (-Real.log x) ^ (-β - 2) * x⁻¹)) =
      (x ^ (α - 1) * x⁻¹) *
        (α * β * (-Real.log x) ^ (-β - 1) + β * (β + 1) * (-Real.log x) ^ (-β - 2)) := by ring
  rw [hre, hx2, hu1, hu0]; ring

/-- For $0 \le \alpha < 1$, $\beta \ge 0$, $\alpha + \beta > 0$, there exists $x_0 \in (0, 1)$
such that `alphaBetaModulus α β x₁` belongs to $\mathcal{M}$ for every $x_1 \in (0, x_0]$. -/
theorem exists_threshold_isConcaveModulus_alphaBeta_forall {α β : ℝ}
    (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β) (hαβ : 0 < α + β) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x₁ ∈ Set.Ioc (0 : ℝ) x₀, IsConcaveModulus (alphaBetaModulus α β x₁) := by
  let U₀ : ℝ :=
    if 0 < α then max 1 ((β * |2 * α - 1| + β * (β + 1)) / (α * (1 - α))) else max 1 (β + 1)
  have hU₀_pos : 0 < U₀ := by
    dsimp only [U₀]; split_ifs <;> exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.exp (-U₀), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hU₀_pos)⟩,
    fun x₁ hx₁ ↦ ?_⟩
  have hx₁_lt1 : x₁ < 1 := hx₁.2.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hU₀_pos))
  let g' : ℝ → ℝ := fun t ↦
    t ^ (α - 1) * (α * (-Real.log t) ^ (-β) + β * (-Real.log t) ^ (-β - 1))
  have hanti : AntitoneOn g' (Set.Ioo 0 x₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 x₁)
      (fun x hx ↦ (hasDerivAt_alphaBetaRaw_deriv hx.1
        (hx.2.trans hx₁_lt1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioo] at hx
        exact (hasDerivAt_alphaBetaRaw_deriv hx.1
          (hx.2.trans hx₁_lt1)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Ioo] at hx
    have hlt1 : x < 1 := hx.2.trans hx₁_lt1
    have hu : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hlt1)
    have hu_ge : U₀ ≤ -Real.log x := by
      have h1 := Real.log_le_log hx.1 (hx.2.le.trans hx₁.2)
      rw [Real.log_exp] at h1
      linarith
    rw [(hasDerivAt_alphaBetaRaw_deriv hx.1 hlt1).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hu.le _)) ?_
    set u := -Real.log x
    by_cases hα_pos : 0 < α
    · have hU₀_eq : U₀ = max 1 ((β * |2 * α - 1| + β * (β + 1)) / (α * (1 - α))) :=
        ite_eq_left hα_pos
      have hu1 : 1 ≤ u := (le_max_left _ _).trans (hU₀_eq ▸ hu_ge)
      have hu2 : (β * |2 * α - 1| + β * (β + 1)) / (α * (1 - α)) ≤ u :=
        (le_max_right _ _).trans (hU₀_eq ▸ hu_ge)
      have hAu : β * |2 * α - 1| + β * (β + 1) ≤ α * (1 - α) * u := by
        linarith [(div_le_iff₀ (mul_pos hα_pos (sub_pos.mpr hα1))).mp hu2]
      have hB : β * (2 * α - 1) * u ≤ β * |2 * α - 1| * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hβ) hu.le
      have hC : β * (β + 1) ≤ β * (β + 1) * u :=
        le_mul_of_one_le_right (mul_nonneg hβ (by linarith)) hu1
      nlinarith
    · have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) hα
      have hU₀_eq : U₀ = max 1 (β + 1) := ite_eq_right hα_pos
      have hu_ge' : β + 1 ≤ u := (le_max_right _ _).trans (hU₀_eq ▸ hu_ge)
      subst hα0; nlinarith
  have hmod := isConcaveModulus_of_hasDerivAt_antitone hx₁.1 (alphaBetaRaw_of_nonpos le_rfl)
    (tendsto_alphaBetaRaw_nhdsGT_zero hα hβ hαβ)
    (fun x hx ↦ hasDerivAt_alphaBetaRaw hx.1 (hx.2.trans_lt hx₁_lt1))
    (fun x hx ↦ mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (add_nonneg (mul_nonneg hα (Real.rpow_nonneg (neg_pos.mpr (Real.log_neg hx.1
        (hx.2.trans hx₁_lt1))).le _))
        (mul_nonneg hβ (Real.rpow_nonneg (neg_pos.mpr (Real.log_neg hx.1
          (hx.2.trans hx₁_lt1))).le _))))
    hanti
  have heq : (fun x ↦ alphaBetaRaw α β (min x x₁)) = alphaBetaModulus α β x₁ :=
    funext fun x ↦ (alphaBetaModulus_def α β x₁ x).symm
  rwa [heq] at hmod

/-- Existence of a concavity threshold $x_0 \in (0, 1)$ for `alphaBetaModulus α β x₀`
(`main.tex:162`). -/
theorem exists_threshold_isConcaveModulus_alphaBeta {α β : ℝ}
    (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β) (hαβ : 0 < α + β) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, IsConcaveModulus (alphaBetaModulus α β x₀) := by
  obtain ⟨x₀, hx₀, h⟩ := exists_threshold_isConcaveModulus_alphaBeta_forall hα hα1 hβ hαβ
  exact ⟨x₀, hx₀, h x₀ ⟨hx₀.1, le_rfl⟩⟩

/-- Scaling inequality (`desigualdadealfabeta`, `main.tex:168`):
$\omega_{\alpha,\beta}((1+c)x) \ge (1+c)^\alpha \omega_{\alpha,\beta}(x)$ for small $x > 0$. -/
theorem alphaBetaModulus_scale_ge {α β x₀ c x : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (hx : 0 < x) (hxc_le : (1 + c) * x ≤ x₀) (hxc_lt : (1 + c) * x < 1) :
    (1 + c) ^ α * alphaBetaModulus α β x₀ x ≤ alphaBetaModulus α β x₀ ((1 + c) * x) := by
  have hx_lt : x < (1 + c) * x := by nlinarith
  have hcx_pos : 0 < (1 + c) * x := mul_pos (by linarith) hx
  rw [alphaBetaModulus_of_pos_le hx (hx_lt.le.trans hxc_le),
    alphaBetaModulus_of_pos_le hcx_pos hxc_le, Real.mul_rpow (by linarith) hx.le, mul_assoc]
  have hlu_cx : 0 < -Real.log ((1 + c) * x) := neg_pos.mpr (Real.log_neg hcx_pos hxc_lt)
  have hlu_le : -Real.log ((1 + c) * x) ≤ -Real.log x := neg_le_neg (Real.log_le_log hx hx_lt.le)
  have hrpow : (-Real.log x) ^ (-β) ≤ (-Real.log ((1 + c) * x)) ^ (-β) := by
    rw [Real.rpow_neg (hlu_cx.trans_le hlu_le).le, Real.rpow_neg hlu_cx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlu_cx β) (Real.rpow_le_rpow hlu_cx.le hlu_le hβ)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hx.le α))
    (Real.rpow_nonneg (by linarith) α)

/-- Verification of condition `(1)` (`main.tex:170–171, 369–370`) for the Manneville–Pomeau map
$T_s$ with $\omega = \omega_{\alpha,\beta}$ and $\Omega = \omega_{\alpha-s,\bar\beta}$ whenever
$s < \alpha$ and $0 \le \bar\beta \le \beta$. -/
theorem alphaBetaModulus_compat_liminf {s α β βbar x₀ y₀ c : ℝ}
    (hsα : s < α) (hβbar : 0 ≤ βbar) (hβ : βbar ≤ β)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hc : 0 < c) :
    (0 : EReal) < Filter.liminf
      (fun x : ℝ ↦ ((mannevilleCoeff s x / alphaBetaModulus α β x₀ x *
        (alphaBetaModulus (α - s) βbar y₀ ((1 + c) * x) -
          alphaBetaModulus (α - s) βbar y₀ x) : ℝ) : EReal)) (𝓝[>] 0) := by
  let δ : ℝ := min (min x₀ (y₀ / (1 + c))) (min (Real.exp (-1)) (1 / (1 + c)))
  have hδ_pos : 0 < δ := lt_min (lt_min hx₀ (div_pos hy₀ (by linarith)))
    (lt_min (Real.exp_pos _) (div_pos zero_lt_one (by linarith)))
  let L : ℝ := (1 + c) ^ (α - s) - 1
  have hL_pos : 0 < L := sub_pos.mpr (Real.one_lt_rpow (by linarith) (sub_pos.mpr hsα))
  refine (EReal.coe_lt_coe_iff.mpr hL_pos).trans_le
    (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x hx
  have hx_x₀ : x ≤ x₀ := hx.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxc_y₀ : (1 + c) * x ≤ y₀ := (le_div_iff₀' (by linarith : (0 : ℝ) < 1 + c)).mp
    (hx.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hxc_lt1 : (1 + c) * x < 1 := (lt_div_iff₀' (by linarith : (0 : ℝ) < 1 + c)).mp
    (hx.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hlu_ge1 : 1 ≤ -Real.log x := by
    have := Real.log_lt_log hx.1 (hx.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.log_exp] at this; linarith
  have hlu_pos : 0 < -Real.log x := zero_lt_one.trans_le hlu_ge1
  have hdiff : L * alphaBetaModulus (α - s) βbar y₀ x ≤
      alphaBetaModulus (α - s) βbar y₀ ((1 + c) * x) - alphaBetaModulus (α - s) βbar y₀ x := by
    have := alphaBetaModulus_scale_ge (α := α - s) hβbar hc hx.1 hxc_y₀ hxc_lt1
    dsimp only [L]; linarith
  have hω_eq := alphaBetaModulus_of_pos_le (α := α) (β := β) hx.1 hx_x₀
  have hΩ_eq := alphaBetaModulus_of_pos_le (α := α - s) (β := βbar) hx.1
    ((by nlinarith [hx.1, hc] : x ≤ (1 + c) * x).trans hxc_y₀)
  have hω_pos : 0 < alphaBetaModulus α β x₀ x := by
    rw [hω_eq]; exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hlu_pos _)
  refine EReal.coe_le_coe_iff.mpr ?_
  calc
    L ≤ L * (-Real.log x) ^ (β - βbar) := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hlu_ge1 (sub_nonneg.mpr hβ)) hL_pos.le
    _ = mannevilleCoeff s x / alphaBetaModulus α β x₀ x *
        (L * alphaBetaModulus (α - s) βbar y₀ x) := by
      rw [mannevilleCoeff_apply_nonneg hx.1.le, hω_eq, hΩ_eq]
      have hxs : x ^ s * x ^ (α - s) = x ^ α := by rw [← Real.rpow_add hx.1]; congr 1; ring
      have hlub :
          (-Real.log x) ^ (β - βbar) * (-Real.log x) ^ (-β) = (-Real.log x) ^ (-βbar) := by
        rw [← Real.rpow_add hlu_pos]; congr 1; ring
      field_simp [(Real.rpow_pos_of_pos hx.1 α).ne', (Real.rpow_pos_of_pos hlu_pos (-β)).ne']
      rw [← hxs, ← hlub]; ring
    _ ≤ mannevilleCoeff s x / alphaBetaModulus α β x₀ x *
        (alphaBetaModulus (α - s) βbar y₀ ((1 + c) * x) - alphaBetaModulus (α - s) βbar y₀ x) :=
      mul_le_mul_of_nonneg_left hdiff (by
        rw [mannevilleCoeff_apply_nonneg hx.1.le]
        exact div_nonneg (Real.rpow_nonneg hx.1.le _) hω_pos.le)

/-! ### 4. Slowly Varying Family `S_k` and Iterated-Log Moduli (`main.tex:173–180, 246–253`) -/

/-- Every iterated logarithm `Real.iteratedLog k` ($k \ge 1$) is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_iteratedLog {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsSlowlyVarying (Real.iteratedLog k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [show Real.iteratedLog 1 = Real.log from funext Real.iteratedLog_one]
      exact Asymptotics.isSlowlyVarying_log
    | succ m =>
      have hL := ih (Nat.succ_le_succ (Nat.zero_le m))
      rw [Asymptotics.isSlowlyVarying_iff]
      refine ⟨(eventually_gt_atTop (Real.iteratedExp (m + 2) 0)).mono fun _ hx ↦
        Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx, fun c hc ↦ ?_⟩
      have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (Real.iteratedLog (m + 1) (c * x) /
          Real.iteratedLog (m + 1) x)) atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (hL.tendsto_div hc)
        simpa only [Function.comp_def, Real.log_one] using h
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_ratio.div_atTop (Real.tendsto_iteratedLog_atTop (m + 2)))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hL.eventually_pos,
        (tendsto_id.const_mul_atTop hc).eventually hL.eventually_pos,
        eventually_gt_atTop (Real.iteratedExp (m + 2) 0)] with x hLx hLcx hx
      dsimp only [id_eq] at hLcx
      have hL2 : 0 < Real.iteratedLog (m + 2) x :=
        Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx
      rw [Real.log_div hLcx.ne' hLx.ne', Real.iteratedLog_succ (m + 1),
        Real.iteratedLog_succ (m + 1)]
      have hne : Real.log (Real.iteratedLog (m + 1) x) ≠ 0 := hL2.ne'
      field_simp [hne]; ring

/-- Concrete witness coefficient $W_k(x)$ for the slowly varying family $S_k \in \mathscr{F}$
(`main.tex:173–175, 246–248`), equal to $A (\log^k (1/x))^{-1}$ near $0^+$ and matched
continuously and monotonically to a positive integer at $x = 1$. -/
noncomputable def slowlyVaryingCoeff (k : ℕ) (A x : ℝ) : ℝ :=
  let δ := (Real.iteratedExp k 1)⁻¹ / 2
  let v₀ := A * (Real.iteratedLog k δ⁻¹)⁻¹
  let N : ℕ := max 1 (Nat.ceil (A + 1))
  if x ≤ 0 then 0
  else if x ≤ δ then A * (Real.iteratedLog k x⁻¹)⁻¹
  else v₀ + ((N : ℝ) - v₀) / (1 - δ) * (x - δ)

lemma slowlyVaryingCoeff_def (k : ℕ) (A x : ℝ) :
    slowlyVaryingCoeff k A x =
      let δ := (Real.iteratedExp k 1)⁻¹ / 2
      let v₀ := A * (Real.iteratedLog k δ⁻¹)⁻¹
      let N : ℕ := max 1 (Nat.ceil (A + 1))
      if x ≤ 0 then 0
      else if x ≤ δ then A * (Real.iteratedLog k x⁻¹)⁻¹
      else v₀ + ((N : ℝ) - v₀) / (1 - δ) * (x - δ) := by
  rw [slowlyVaryingCoeff]

lemma slowlyVaryingCoeff_eventually_eq {k : ℕ} {A : ℝ} :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), slowlyVaryingCoeff k A x = A * (Real.iteratedLog k x⁻¹)⁻¹ := by
  have hδ : 0 < (Real.iteratedExp k 1)⁻¹ / 2 :=
    half_pos (inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_iteratedExp_one k)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  rw [slowlyVaryingCoeff_def, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2.le]

/-- For every $k \ge 1$ and $A > 0$, `slowlyVaryingCoeff k A` satisfies
`IsIndifferentExpandingCoeff` with regular-variation index $\sigma = 0$. -/
theorem isIndifferentExpandingCoeff_slowlyVaryingCoeff {k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : 0 < A) :
    IsIndifferentExpandingCoeff (slowlyVaryingCoeff k A) 0 := by
  set δ := (Real.iteratedExp k 1)⁻¹ / 2
  set v₀ := A * (Real.iteratedLog k δ⁻¹)⁻¹
  set N : ℕ := max 1 (Nat.ceil (A + 1))
  have hδ_pos : 0 < δ :=
    half_pos (inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_iteratedExp_one k)))
  have hδ_lt1 : δ < 1 := by
    have : (Real.iteratedExp k 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_iteratedExp_one k)
    dsimp only [δ]; linarith
  have hδ_inv_ge : Real.iteratedExp k 1 ≤ δ⁻¹ := by
    dsimp only [δ]; rw [inv_div, div_inv_eq_mul]; linarith [Real.one_le_iteratedExp_one k]
  have hlog_ge1 : ∀ x ∈ Set.Ioc (0 : ℝ) δ, 1 ≤ Real.iteratedLog k x⁻¹ := fun x hx ↦
    Real.one_le_iteratedLog le_rfl (hδ_inv_ge.trans (inv_anti₀ hx.1 hx.2))
  have hv₀_le_A : v₀ ≤ A := (mul_le_mul_of_nonneg_left
    (inv_le_one_of_one_le₀ (hlog_ge1 δ ⟨hδ_pos, le_rfl⟩)) hA.le).trans_eq (mul_one A)
  have hA_lt_N : A < (N : ℝ) := by
    have h1 : A + 1 ≤ (Nat.ceil (A + 1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (A + 1) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have hslope_pos : 0 < ((N : ℝ) - v₀) / (1 - δ) := div_pos (by linarith) (sub_pos.mpr hδ_lt1)
  have hW_zero : slowlyVaryingCoeff k A 0 = 0 := by
    rw [slowlyVaryingCoeff_def, ite_eq_left le_rfl]
  have hW_one : slowlyVaryingCoeff k A 1 = (N : ℝ) := by
    rw [slowlyVaryingCoeff_def, ite_eq_right (by norm_num), ite_eq_right (not_le.mpr hδ_lt1)]
    change v₀ + ((N : ℝ) - v₀) / (1 - δ) * (1 - δ) = (N : ℝ)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hδ_lt1).ne']
    ring
  have hW_right : ∀ t ∈ Set.Ici δ,
      slowlyVaryingCoeff k A t = v₀ + ((N : ℝ) - v₀) / (1 - δ) * (t - δ) := fun t ht ↦ by
    rw [slowlyVaryingCoeff_def, ite_eq_right (not_le.mpr (hδ_pos.trans_le ht))]
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [ite_eq_left le_rfl]; simp [v₀]
    · rw [ite_eq_right (not_le.mpr hlt)]
  have hcont_left : ContinuousOn (slowlyVaryingCoeff k A) (Set.Icc 0 δ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hlim0 : Tendsto (fun t : ℝ ↦ A * (Real.iteratedLog k t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((Real.tendsto_iteratedLog_atTop k).comp
          tendsto_inv_nhdsGT_zero).inv_tendsto_atTop).const_mul A
      have hlim : Tendsto (slowlyVaryingCoeff k A) (𝓝[>] 0) (𝓝 0) :=
        hlim0.congr' (slowlyVaryingCoeff_eventually_eq.mono fun _ h ↦ h.symm)
      exact continuousWithinAt_Icc_zero_of_tendsto_nhdsGT hW_zero hlim
    · have hcont_ioc : ContinuousOn (fun t : ℝ ↦ A * (Real.iteratedLog k t⁻¹)⁻¹) (Set.Ioc 0 δ) :=
        continuousOn_const.mul (ContinuousOn.inv₀
          ((Real.contDiffOn_iteratedLog (n := 0) k).continuousOn.comp
            (continuousOn_inv₀.mono fun _ ht ↦ ht.1.ne')
            fun _ ht ↦ (Real.iteratedExp_zero_lt_one k).trans_le
              (hδ_inv_ge.trans (inv_anti₀ ht.1 ht.2)))
          fun t ht ↦ (zero_lt_one.trans_le (hlog_ge1 t ht)).ne')
      exact ((hcont_ioc.congr fun t ht ↦ by
        rw [slowlyVaryingCoeff_def, ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2])
        x ⟨hx_pos, hx.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos))) fun _ ht ↦ ⟨ht.2, ht.1.2⟩)
  have hcont_right : ContinuousOn (slowlyVaryingCoeff k A) (Set.Ici δ) :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr hW_right
  have hcont : ContinuousOn (slowlyVaryingCoeff k A) (Set.Ici 0) := by
    have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 δ ∪ Set.Ici δ := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t δ).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr,
        fun h ↦ h.elim And.left (hδ_pos.le.trans ·)⟩
    rw [hunion]
    intro x hx
    rcases lt_trichotomy x δ with hlt | rfl | hgt
    · exact (hcont_left x ⟨hx.elim And.left (hδ_pos.le.trans ·), hlt.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)))
          fun t ht ↦ ⟨ht.1.elim And.left (hδ_pos.le.trans ·), ht.2.le⟩)
    · exact (hcont_left δ ⟨hδ_pos.le, le_rfl⟩).union (hcont_right δ le_rfl)
    · exact (hcont_right x hgt.le).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)) fun _ ht ↦ ht.le)
  have hmono_left : MonotoneOn (slowlyVaryingCoeff k A) (Set.Icc 0 δ) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · exact le_rfl
      · rw [hW_zero, slowlyVaryingCoeff_def, ite_eq_right (not_le.mpr hy_pos), ite_eq_left hy.2]
        exact mul_nonneg hA.le (inv_nonneg.mpr (zero_le_one.trans (hlog_ge1 y ⟨hy_pos, hy.2⟩)))
    · have hy_pos : 0 < y := hx_pos.trans_le hxy
      rw [slowlyVaryingCoeff_def, ite_eq_right (not_le.mpr hx_pos), ite_eq_left hx.2,
        slowlyVaryingCoeff_def, ite_eq_right (not_le.mpr hy_pos), ite_eq_left hy.2]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (zero_lt_one.trans_le (hlog_ge1 y ⟨hy_pos, hy.2⟩))
        (Real.monotoneOn_iteratedLog k
          ((Real.iteratedExp_zero_lt_one k).trans_le (hδ_inv_ge.trans (inv_anti₀ hy_pos hy.2)))
          ((Real.iteratedExp_zero_lt_one k).trans_le (hδ_inv_ge.trans (inv_anti₀ hx_pos hx.2)))
          (inv_anti₀ hx_pos hxy))) hA.le
  have hmono : MonotoneOn (slowlyVaryingCoeff k A) (Set.Ici 0) := fun x hx y hy hxy ↦ by
    rcases le_total y δ with hyδ | hδy
    · exact hmono_left ⟨hx, hxy.trans hyδ⟩ ⟨hy, hyδ⟩ hxy
    · rcases le_total x δ with hxδ | hδx
      · refine (hmono_left ⟨hx, hxδ⟩ ⟨hδ_pos.le, le_rfl⟩ hxδ).trans ?_
        rw [hW_right δ le_rfl, hW_right y hδy]; nlinarith [hslope_pos]
      · rw [hW_right x hδx, hW_right y hδy]; nlinarith [hslope_pos]
  rw [isIndifferentExpandingCoeff_iff]
  refine ⟨le_rfl, hcont, hmono, hW_zero, ⟨N, le_max_left _ _, hW_one⟩, ?_⟩
  rw [Asymptotics.isRegularlyVaryingAtZero_zero_iff]
  exact (Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
    ((isSlowlyVarying_iteratedLog hk).inv.const_mul hA)).congr
    (slowlyVaryingCoeff_eventually_eq.mono fun _ h ↦ h.symm)

/-- The concrete slowly varying map associated to `slowlyVaryingCoeff k A` belongs to
$\mathscr{F}$ for every $k \ge 1$ and $A > 0$. -/
theorem inFamilyF_slowlyVarying {k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : 0 < A) :
    InFamilyF (circleMapOfCoeff (slowlyVaryingCoeff k A)) := by
  rw [inFamilyF_iff]
  exact ⟨slowlyVaryingCoeff k A, 0, isIndifferentExpandingCoeff_slowlyVaryingCoeff hk hA, rfl⟩

private noncomputable def iterLog2Raw (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (Real.iteratedLog 2 x⁻¹)⁻¹

/-- Truncated modulus $\Omega(x) = (\log^2(1/\min(x, x_0)))^{-1}$ (`main.tex:176, 251`). -/
noncomputable def iterLog2Modulus (x₀ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (Real.iteratedLog 2 (min x x₀)⁻¹)⁻¹

lemma iterLog2Modulus_def (x₀ x : ℝ) :
    iterLog2Modulus x₀ x = if x ≤ 0 then 0 else (Real.iteratedLog 2 (min x x₀)⁻¹)⁻¹ := by
  rw [iterLog2Modulus]

private lemma iterLog2Modulus_eq_comp_min {x₀ : ℝ} (hx₀ : 0 < x₀) (x : ℝ) :
    iterLog2Modulus x₀ x = iterLog2Raw (min x x₀) := by
  rw [iterLog2Modulus_def, iterLog2Raw]
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, min_eq_left (hx.trans hx₀.le), ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right (not_le.mpr (lt_min (not_le.mp hx) hx₀))]

private noncomputable def slowPotRaw (k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else (Real.iteratedLog k x⁻¹)⁻¹ * (Real.log x⁻¹)⁻¹ * ((Real.iteratedLog 2 x⁻¹) ^ 2)⁻¹

/-- Truncated potential modulus
$\omega(x) = (\log^k(1/u))^{-1} (\log(1/u))^{-1} (\log^2(1/u))^{-2}$ with $u = \min(x, x_0)$
(`main.tex:176, 249`). -/
noncomputable def slowPotModulus (k : ℕ) (x₀ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else (Real.iteratedLog k (min x x₀)⁻¹)⁻¹ * (Real.log (min x x₀)⁻¹)⁻¹ *
    ((Real.iteratedLog 2 (min x x₀)⁻¹) ^ 2)⁻¹

lemma slowPotModulus_def (k : ℕ) (x₀ x : ℝ) :
    slowPotModulus k x₀ x =
      if x ≤ 0 then 0
      else (Real.iteratedLog k (min x x₀)⁻¹)⁻¹ * (Real.log (min x x₀)⁻¹)⁻¹ *
        ((Real.iteratedLog 2 (min x x₀)⁻¹) ^ 2)⁻¹ := by
  rw [slowPotModulus]

private lemma slowPotModulus_eq_comp_min {k : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) (x : ℝ) :
    slowPotModulus k x₀ x = slowPotRaw k (min x x₀) := by
  rw [slowPotModulus_def, slowPotRaw]
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, min_eq_left (hx.trans hx₀.le), ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right (not_le.mpr (lt_min (not_le.mp hx) hx₀))]

private lemma hasDerivAt_iteratedLog_inv {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) {x : ℝ}
    (hx : 0 < x) (hr : Real.iteratedExp m 1 ≤ x⁻¹) :
    HasDerivAt (fun t : ℝ ↦ Real.iteratedLog j t⁻¹)
      (-(x * Real.iteratedLogProduct (j - 1) x⁻¹)⁻¹) x := by
  cases j with
  | zero => omega
  | succ i =>
    have him : i ≤ m := by omega
    have hlog := Real.hasDerivAt_iteratedLog_of_iteratedExp_one_le him hr
    rw [Real.prod_range_inv_iteratedLog_eq] at hlog
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.iteratedLog (i + 1) t⁻¹)
        ((x⁻¹ * Real.iteratedLogProduct i x⁻¹)⁻¹ * -(x ^ 2)⁻¹) x :=
      hlog.comp x (hasDerivAt_inv hx.ne')
    convert hcomp using 1
    have hp_ne : Real.iteratedLogProduct i x⁻¹ ≠ 0 :=
      (zero_lt_one.trans_le (Real.one_le_iteratedLogProduct i
        ((Real.iteratedExp_le_of_le him 1).trans hr))).ne'
    change -(x * Real.iteratedLogProduct i x⁻¹)⁻¹ = _
    field_simp [hx.ne', hp_ne]

private lemma log_le_iteratedLogProduct {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) {r : ℝ}
    (hr : Real.iteratedExp m 1 ≤ r) :
    Real.log r ≤ Real.iteratedLogProduct j r := by
  rw [Real.iteratedLogProduct_def, ← Finset.mul_prod_erase (Finset.Icc 1 j) (Real.iteratedLog · r)
    (Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩), Real.iteratedLog_one]
  have hlog_nonneg : 0 ≤ Real.log r := by
    simpa [Real.iteratedLog_one] using (Real.iteratedLog_pos (j := 1) (by omega) hr).le
  refine le_mul_of_one_le_right hlog_nonneg
    (Finset.one_le_prod₀ fun i hi ↦
      Real.one_le_iteratedLog ((Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).2.trans hjm) hr)

private noncomputable def iterLogListProd (js : List ℕ) (x : ℝ) : ℝ :=
  (js.map (fun j ↦ Real.iteratedLog j x⁻¹)).prod

private lemma iterLogListProd_pos {js : List ℕ} {m : ℕ} (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ m)
    {x : ℝ} (hr : Real.iteratedExp m 1 ≤ x⁻¹) :
    0 < iterLogListProd js x := by
  induction js with
  | nil => simp [iterLogListProd]
  | cons j js ih =>
    simpa [iterLogListProd] using mul_pos (Real.iteratedLog_pos (hjs j (by simp)).2 hr)
      (ih fun i hi ↦ hjs i (by simp [hi]))

private lemma exists_hasDerivAt_iterLogListProd {js : List ℕ} {m : ℕ}
    (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ m) {x : ℝ} (hx : 0 < x)
    (hr : Real.iteratedExp m 1 ≤ x⁻¹) :
    ∃ d : ℝ, HasDerivAt (iterLogListProd js) d x ∧
      -(x * d) ≤ ((js.length : ℝ) / Real.log x⁻¹) * iterLogListProd js x := by
  induction js with
  | nil =>
    have hfn : iterLogListProd [] = fun _ ↦ 1 := by ext; simp [iterLogListProd]
    exact ⟨0, hfn ▸ hasDerivAt_const x 1, by simp [iterLogListProd]⟩
  | cons j js ih =>
    have hj := hjs j (by simp)
    have hrest : ∀ i ∈ js, 1 ≤ i ∧ i ≤ m := fun i hi ↦ hjs i (by simp [hi])
    obtain ⟨d, hd, hbound⟩ := ih hrest
    have hfn : iterLogListProd (j :: js) =
        fun t ↦ Real.iteratedLog j t⁻¹ * iterLogListProd js t := by
      ext t; simp [iterLogListProd]
    rw [hfn]
    refine ⟨(-(x * Real.iteratedLogProduct (j - 1) x⁻¹)⁻¹) * iterLogListProd js x +
        Real.iteratedLog j x⁻¹ * d, (hasDerivAt_iteratedLog_inv hj.1 hj.2 hx hr).fun_mul hd, ?_⟩
    have hlog_pos : 0 < Real.log x⁻¹ := by
      simpa [Real.iteratedLog_one] using Real.iteratedLog_pos (j := 1) (by omega) hr
    have hLj_pos : 0 < Real.iteratedLog j x⁻¹ := Real.iteratedLog_pos hj.2 hr
    have hP_pos : 0 < Real.iteratedLogProduct (j - 1) x⁻¹ :=
      zero_lt_one.trans_le (Real.one_le_iteratedLogProduct (j - 1)
        ((Real.iteratedExp_le_of_le (by omega : j - 1 ≤ m) 1).trans hr))
    have hPj_eq : Real.iteratedLogProduct (j - 1) x⁻¹ * Real.iteratedLog j x⁻¹ =
        Real.iteratedLogProduct j x⁻¹ := by
      cases j with | zero => omega | succ i => simp [Real.iteratedLogProduct_succ]
    have h1 : (Real.iteratedLogProduct (j - 1) x⁻¹)⁻¹ ≤
        (1 / Real.log x⁻¹) * Real.iteratedLog j x⁻¹ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog_pos, inv_mul_eq_div, div_le_iff₀ hP_pos]
      linarith [hPj_eq, log_le_iteratedLogProduct hj.1 hj.2 hr]
    have hterm1 : -(x * (-(x * Real.iteratedLogProduct (j - 1) x⁻¹)⁻¹ * iterLogListProd js x)) =
        (Real.iteratedLogProduct (j - 1) x⁻¹)⁻¹ * iterLogListProd js x := by
      field_simp [hx.ne', hP_pos.ne']
    have hstep1 := mul_le_mul_of_nonneg_right h1 (iterLogListProd_pos hrest hr).le
    have hstep2 := mul_le_mul_of_nonneg_left hbound hLj_pos.le
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsum : (1 / Real.log x⁻¹) * (Real.iteratedLog j x⁻¹ * iterLogListProd js x) +
        ((js.length : ℝ) / Real.log x⁻¹) * (Real.iteratedLog j x⁻¹ * iterLogListProd js x) =
        (((js.length : ℝ) + 1) / Real.log x⁻¹) *
          (Real.iteratedLog j x⁻¹ * iterLogListProd js x) := by ring
    linarith [hterm1, hstep1, hstep2, hsum]

private lemma antitoneOn_inv_x_mul_iterLogListProd {js : List ℕ} {m : ℕ} {x₀ : ℝ}
    (hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ m) (hx₀ : 0 < x₀)
    (hr₀ : Real.iteratedExp m 1 ≤ x₀⁻¹) (hlog₀ : (js.length : ℝ) < Real.log x₀⁻¹) :
    AntitoneOn (fun x : ℝ ↦ (x * iterLogListProd js x)⁻¹) (Set.Ioo 0 x₀) := by
  let D : ℝ → ℝ := fun x ↦ x * iterLogListProd js x
  have hD_deriv : ∀ x ∈ Set.Ioo 0 x₀, ∃ dD, HasDerivAt D dD x ∧ 0 < dD := fun x hx ↦ by
    have hr : Real.iteratedExp m 1 ≤ x⁻¹ := hr₀.trans (inv_anti₀ hx.1 hx.2.le)
    obtain ⟨d, hd, hbound⟩ := exists_hasDerivAt_iterLogListProd hjs hx.1 hr
    refine ⟨1 * iterLogListProd js x + x * d, (hasDerivAt_id x).fun_mul hd, ?_⟩
    have hlog_gt : (js.length : ℝ) < Real.log x⁻¹ :=
      hlog₀.trans_le (Real.log_le_log (inv_pos.mpr hx₀) (inv_anti₀ hx.1 hx.2.le))
    have hfrac : (js.length : ℝ) / Real.log x⁻¹ < 1 :=
      (div_lt_one ((Nat.cast_nonneg _).trans_lt hlog_gt)).mpr hlog_gt
    nlinarith [iterLogListProd_pos hjs hr]
  have hD_mono : MonotoneOn D (Set.Ioo 0 x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 x₀)
      (fun x hx ↦ (hD_deriv x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioo] at hx
        exact (hD_deriv x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioo] at hx
        obtain ⟨dD, hdD, hpos⟩ := hD_deriv x hx
        rw [hdD.deriv]; exact hpos.le)
  exact fun x hx y hy hxy ↦ inv_anti₀
    (mul_pos hx.1 (iterLogListProd_pos hjs (hr₀.trans (inv_anti₀ hx.1 hx.2.le))))
    (hD_mono hx hy hxy)

private lemma iterLogListProd_range_eq (n : ℕ) (x : ℝ) :
    iterLogListProd ((List.range n).map (· + 1)) x = Real.iteratedLogProduct n x⁻¹ := by
  induction n with
  | zero => simp [iterLogListProd]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    simp only [iterLogListProd, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton] at ih ⊢
    rw [ih, Real.iteratedLogProduct_succ]

/-- Existence of a concavity threshold $x_0 \in (0, 1)$ for `iterLog2Modulus`
(`main.tex:176, 251`). -/
theorem exists_threshold_isConcaveModulus_iterLog2 :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x₁ ∈ Set.Ioc (0 : ℝ) x₀, IsConcaveModulus (iterLog2Modulus x₁) := by
  let x₀ : ℝ := min (Real.exp (-4)) (Real.iteratedExp 2 1)⁻¹
  refine ⟨x₀, ⟨lt_min (Real.exp_pos _)
      (inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_iteratedExp_one 2))),
      (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩, fun x₁ hx₁ ↦ ?_⟩
  have hr₁ : Real.iteratedExp 2 1 ≤ x₁⁻¹ := by
    have := inv_anti₀ hx₁.1 (hx₁.2.trans (min_le_right _ _)); rwa [inv_inv] at this
  have hlog₁ : (3 : ℝ) < Real.log x₁⁻¹ := by
    have h1 := inv_anti₀ hx₁.1 (hx₁.2.trans (min_le_left _ _))
    rw [Real.exp_neg, inv_inv] at h1
    have h2 := Real.log_le_log (Real.exp_pos 4) h1; rw [Real.log_exp] at h2; linarith
  let js : List ℕ := [1, 2, 2]
  have hjs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ 2 := by intro j hj; simp [js] at hj; omega
  have hmod := isConcaveModulus_of_hasDerivAt_antitone (g := iterLog2Raw) hx₁.1
    (by rw [iterLog2Raw, ite_eq_left le_rfl])
    ((((Real.tendsto_iteratedLog_atTop 2).comp tendsto_inv_nhdsGT_zero).inv_tendsto_atTop).congr'
      (eventually_mem_nhdsWithin.mono fun t ht ↦ by
        dsimp only [Pi.inv_apply, Function.comp_apply]
        rw [iterLog2Raw, ite_eq_right (not_le.mpr ht)]))
    (fun x hx ↦ by
      have hr := hr₁.trans (inv_anti₀ hx.1 hx.2)
      have hL2 := Real.iteratedLog_pos (j := 2) le_rfl hr
      have hd := (hasDerivAt_iteratedLog_inv (m := 2) (by omega) le_rfl hx.1 hr).fun_inv hL2.ne'
      have heq : (fun t ↦ (Real.iteratedLog 2 t⁻¹)⁻¹) =ᶠ[𝓝 x] iterLog2Raw :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx.1) fun _ ht ↦ by
          rw [iterLog2Raw, ite_eq_right (not_le.mpr ht)]
      convert hd.congr_of_eventuallyEq heq.symm using 1
      simp only [iterLogListProd, js, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Nat.reduceSub, Real.iteratedLogProduct_one, Real.iteratedLog_one]
      have hL1 : Real.log x⁻¹ ≠ 0 := by
        simpa [Real.iteratedLog_one] using (Real.iteratedLog_pos (j := 1) (by omega) hr).ne'
      field_simp [hx.1.ne', hL1, hL2.ne'])
    (fun x hx ↦ inv_nonneg.mpr (mul_nonneg hx.1.le
      (iterLogListProd_pos hjs (hr₁.trans (inv_anti₀ hx.1 hx.2.le))).le))
    (antitoneOn_inv_x_mul_iterLogListProd hjs hx₁.1 hr₁ (by
      have : js.length = 3 := rfl
      rw [this]; push_cast; exact hlog₁))
  have heq : (fun x ↦ iterLog2Raw (min x x₁)) = iterLog2Modulus x₁ :=
    funext fun x ↦ (iterLog2Modulus_eq_comp_min hx₁.1 x).symm
  rwa [heq] at hmod

/-- Existence of a concavity threshold $x_0 \in (0, 1)$ for `slowPotModulus k` ($k \ge 1$)
(`main.tex:176, 249`). -/
theorem exists_threshold_isConcaveModulus_slowPot {k : ℕ} (hk : 1 ≤ k) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x₁ ∈ Set.Ioc (0 : ℝ) x₀, IsConcaveModulus (slowPotModulus k x₁) := by
  let m : ℕ := max k 2
  have hkm : k ≤ m := le_max_left k 2
  have h2m : 2 ≤ m := le_max_right k 2
  let x₀ : ℝ := min (Real.exp (-((k : ℝ) + 10))) (Real.iteratedExp m 1)⁻¹
  refine ⟨x₀, ⟨lt_min (Real.exp_pos _)
      (inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_iteratedExp_one m))),
      (min_le_left _ _).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩,
    fun x₁ hx₁ ↦ ?_⟩
  have hr₁ : Real.iteratedExp m 1 ≤ x₁⁻¹ := by
    have := inv_anti₀ hx₁.1 (hx₁.2.trans (min_le_right _ _)); rwa [inv_inv] at this
  have hlog₁ : (k : ℝ) + 10 ≤ Real.log x₁⁻¹ := by
    have h1 := inv_anti₀ hx₁.1 (hx₁.2.trans (min_le_left _ _))
    rw [Real.exp_neg, inv_inv] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  let js₁ : List ℕ := (List.range (k - 1)).map (· + 1) ++ [k, k, 1, 2, 2]
  let js₂ : List ℕ := [k, 1, 1, 2, 2]
  let js₃ : List ℕ := [k, 1, 1, 2, 2, 2]
  have hjs₁ : ∀ j ∈ js₁, 1 ≤ j ∧ j ≤ m := fun j hj ↦ by
    simp only [js₁, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hj
    rcases hj with ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> omega
  have hjs₂ : ∀ j ∈ js₂, 1 ≤ j ∧ j ≤ m := fun j hj ↦ by
    simp only [js₂, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  have hjs₃ : ∀ j ∈ js₃, 1 ≤ j ∧ j ≤ m := fun j hj ↦ by
    simp only [js₃, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let g' : ℝ → ℝ := fun x ↦
    (x * iterLogListProd js₁ x)⁻¹ + (x * iterLogListProd js₂ x)⁻¹ +
      2 * (x * iterLogListProd js₃ x)⁻¹
  have hlim : Tendsto (slowPotRaw k) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.tendsto_iteratedLog_atTop k).comp tendsto_inv_nhdsGT_zero).inv_tendsto_atTop
    have h2 := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).inv_tendsto_atTop
    have h3 := (((Real.tendsto_iteratedLog_atTop 2).comp
      tendsto_inv_nhdsGT_zero).inv_tendsto_atTop).pow 2
    have hp := (h1.mul h2).mul h3
    rw [zero_mul, zero_mul] at hp
    refine hp.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
    rw [slowPotRaw, ite_eq_right (not_le.mpr ht)]
    simp [Pi.inv_apply, Function.comp_apply, inv_pow]
  have hderiv : ∀ x ∈ Set.Ioc 0 x₁, HasDerivAt (slowPotRaw k) (g' x) x := fun x hx ↦ by
    have hr := hr₁.trans (inv_anti₀ hx.1 hx.2)
    have hLk := Real.iteratedLog_pos hkm hr
    have hL1 : 0 < Real.log x⁻¹ := by
      simpa [Real.iteratedLog_one] using Real.iteratedLog_pos (j := 1) (by omega) hr
    have hL2 := Real.iteratedLog_pos h2m hr
    have hd_k := (hasDerivAt_iteratedLog_inv hk hkm hx.1 hr).fun_inv hLk.ne'
    have hd_1 := (hasDerivAt_iteratedLog_inv (j := 1) (m := m) le_rfl (by omega) hx.1 hr).fun_inv
      (by simpa [Real.iteratedLog_one] using hL1.ne')
    have hd_2 := ((hasDerivAt_iteratedLog_inv (j := 2) (m := m) (by omega) h2m hx.1 hr).fun_pow 2)
      |>.fun_inv (pow_ne_zero 2 hL2.ne')
    have hprod := (hd_k.fun_mul hd_1).fun_mul hd_2
    have heq : (fun t : ℝ ↦ (Real.iteratedLog k t⁻¹)⁻¹ * (Real.iteratedLog 1 t⁻¹)⁻¹ *
        ((Real.iteratedLog 2 t⁻¹) ^ 2)⁻¹) =ᶠ[𝓝 x] slowPotRaw k :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx.1) fun t ht ↦ by
        dsimp only
        rw [slowPotRaw, ite_eq_right (not_le.mpr ht), Real.iteratedLog_one]
    convert hprod.congr_of_eventuallyEq heq.symm using 1
    have hPk_ne : Real.iteratedLogProduct (k - 1) x⁻¹ ≠ 0 :=
      (zero_lt_one.trans_le (Real.one_le_iteratedLogProduct (k - 1)
        ((Real.iteratedExp_le_of_le (by omega : k - 1 ≤ m) 1).trans hr))).ne'
    have hjs1_eq : iterLogListProd js₁ x =
        Real.iteratedLogProduct (k - 1) x⁻¹ * Real.iteratedLog k x⁻¹ ^ 2 *
          Real.log x⁻¹ * Real.iteratedLog 2 x⁻¹ ^ 2 := by
      have happ : iterLogListProd js₁ x =
          iterLogListProd ((List.range (k - 1)).map (· + 1)) x *
            iterLogListProd [k, k, 1, 2, 2] x := by simp [js₁, iterLogListProd, List.prod_append]
      rw [happ, iterLogListProd_range_eq]
      simp only [iterLogListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Real.iteratedLog_one]; ring
    dsimp only [g']
    rw [hjs1_eq]
    simp only [iterLogListProd, js₂, js₃, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Nat.sub_self, Nat.reduceSub, Real.iteratedLogProduct_zero,
      Real.iteratedLogProduct_one, Real.iteratedLog_one]
    field_simp [hx.1.ne', hPk_ne, hLk.ne', hL1.ne', hL2.ne']
    ring
  have hlen₁ : (js₁.length : ℝ) < Real.log x₁⁻¹ := by
    have : js₁.length = k - 1 + 5 := by simp [js₁]
    rw [this]; have : ((k - 1 + 5 : ℕ) : ℝ) < (k : ℝ) + 10 := by exact_mod_cast (by omega)
    linarith
  have hlen₂ : (js₂.length : ℝ) < Real.log x₁⁻¹ := by
    have : js₂.length = 5 := rfl
    rw [this]; push_cast; linarith
  have hlen₃ : (js₃.length : ℝ) < Real.log x₁⁻¹ := by
    have : js₃.length = 6 := rfl
    rw [this]; push_cast; linarith
  have ha₁ := antitoneOn_inv_x_mul_iterLogListProd hjs₁ hx₁.1 hr₁ hlen₁
  have ha₂ := antitoneOn_inv_x_mul_iterLogListProd hjs₂ hx₁.1 hr₁ hlen₂
  have ha₃ := antitoneOn_inv_x_mul_iterLogListProd hjs₃ hx₁.1 hr₁ hlen₃
  have hmod := isConcaveModulus_of_hasDerivAt_antitone hx₁.1
    (by rw [slowPotRaw, ite_eq_left le_rfl]) hlim hderiv
    (fun x hx ↦ by
      have hr := hr₁.trans (inv_anti₀ hx.1 hx.2.le)
      have h1 := inv_nonneg.mpr (mul_nonneg hx.1.le (iterLogListProd_pos hjs₁ hr).le)
      have h2 := inv_nonneg.mpr (mul_nonneg hx.1.le (iterLogListProd_pos hjs₂ hr).le)
      have h3 := inv_nonneg.mpr (mul_nonneg hx.1.le (iterLogListProd_pos hjs₃ hr).le)
      dsimp only [g']; linarith)
    (fun x hx y hy hxy ↦ by
      dsimp only [g']
      linarith [ha₁ hx hy hxy, ha₂ hx hy hxy, ha₃ hx hy hxy])
  have heq : (fun x ↦ slowPotRaw k (min x x₁)) = slowPotModulus k x₁ :=
    funext fun x ↦ (slowPotModulus_eq_comp_min hx₁.1 x).symm
  rwa [heq] at hmod

/-- Calculus limit (`main.tex:178`):
$\lim_{x \to 0^+} \log(1/x) \log\big(\frac{\log(1/x)}{\log(1/((1+c)x))}\big) = \log(1+c)$
for every $c > 0$. -/
theorem tendsto_log_mul_log_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun x : ℝ ↦ Real.log x⁻¹ * Real.log (Real.log x⁻¹ / Real.log ((1 + c) * x)⁻¹))
      (𝓝[>] 0) (𝓝 (Real.log (1 + c))) := by
  set a : ℝ := Real.log (1 + c)
  have ha : 0 < a := Real.log_pos (by linarith)
  have ht_tend : Tendsto (fun u : ℝ ↦ a / (u - a)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-a) tendsto_id))
      ((eventually_gt_atTop a).mono fun _ hu ↦ (div_pos ha (sub_pos.mpr hu)).ne')
  have hlog1 : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact hd.congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by
      simp [slope, Real.log_one, div_eq_inv_mul])
  have hratio_u : Tendsto (fun u : ℝ ↦ u / (u - a)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 - a / u)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
        (by norm_num : (1 - (0 : ℝ)) ≠ 0))
    refine h1.congr' ((eventually_gt_atTop (max 0 a)).mono fun u hu ↦ ?_)
    have hu0 : 0 < u := (le_max_left 0 a).trans_lt hu
    have hua : 0 < u - a := sub_pos.mpr ((le_max_right 0 a).trans_lt hu)
    field_simp [hu0.ne', hua.ne']
  have hmain_u : Tendsto (fun u : ℝ ↦ u * Real.log (u / (u - a))) atTop (𝓝 a) := by
    have hprod := (hratio_u.mul (tendsto_const_nhds (x := a))).mul (hlog1.comp ht_tend)
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ((eventually_gt_atTop a).mono fun u hu ↦ ?_)
    have hua : 0 < u - a := sub_pos.mpr hu
    have h1 : 1 + a / (u - a) = u / (u - a) := by field_simp [hua.ne']; ring
    simp only [Function.comp_apply, h1]
    field_simp [ha.ne', hua.ne']
  refine (hmain_u.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).congr'
    (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
  have hx_pos : 0 < x := hx
  simp only [Function.comp_apply]
  rw [show Real.log ((1 + c) * x)⁻¹ = Real.log x⁻¹ - a by
    rw [mul_inv, Real.log_mul (inv_pos.mpr (by linarith)).ne' (inv_pos.mpr hx_pos).ne',
      Real.log_inv]; ring]

/-- Convergence of the compatibility expression (`main.tex:178–180`) to $A_k \log(1 + c)$ for
the slowly varying family $S_k$ with $\omega = \mathrm{slowPotModulus}\, k\, x_0$ and
$\Omega = \mathrm{iterLog2Modulus}\, y_0$. -/
theorem slowPotModulus_compat_tendsto {k : ℕ} {A : ℝ} (hA : 0 < A)
    {W : ℝ → ℝ} (hW : ∀ᶠ x in 𝓝[>] (0 : ℝ), W x = A * (Real.iteratedLog k x⁻¹)⁻¹)
    {x₀ y₀ c : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ W x / slowPotModulus k x₀ x *
        (iterLog2Modulus y₀ ((1 + c) * x) - iterLog2Modulus y₀ x))
      (𝓝[>] 0) (𝓝 (A * Real.log (1 + c))) := by
  have h1c : 0 < 1 + c := by linarith
  have hratio2 : Tendsto
      (fun x : ℝ ↦ Real.iteratedLog 2 x⁻¹ / Real.iteratedLog 2 ((1 + c) * x)⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    have hsv2 := Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
      (isSlowlyVarying_iteratedLog (by omega : 1 ≤ 2))
    simpa [inv_div] using (hsv2.tendsto_div h1c).inv₀ one_ne_zero
  have hprod := ((tendsto_const_nhds (x := A)).mul (tendsto_log_mul_log_div_log hc)).mul hratio2
  rw [mul_one] at hprod
  let m := max k 2
  let δ : ℝ := min (min x₀ (y₀ / (1 + c))) (((1 + c) * Real.iteratedExp m 1)⁻¹)
  have hδ_pos : 0 < δ := lt_min (lt_min hx₀ (div_pos hy₀ h1c))
    (inv_pos.mpr (mul_pos h1c (zero_lt_one.trans_le (Real.one_le_iteratedExp_one m))))
  refine hprod.congr' ?_
  filter_upwards [hW, Ioo_mem_nhdsGT hδ_pos] with x hWx hx
  have hcx_pos : 0 < (1 + c) * x := mul_pos h1c hx.1
  have hx_x₀ : x ≤ x₀ := hx.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcx_y₀ : (1 + c) * x ≤ y₀ := (le_div_iff₀' h1c).mp
    (hx.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrcx : Real.iteratedExp m 1 ≤ ((1 + c) * x)⁻¹ := by
    have h2 : (1 + c) * x ≤ (Real.iteratedExp m 1)⁻¹ := by
      have h3 := mul_le_mul_of_nonneg_left (hx.2.le.trans (min_le_right _ _)) h1c.le
      rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ h1c.ne', one_mul] at h3
    have h4 := inv_anti₀ hcx_pos h2; rwa [inv_inv] at h4
  have hrx : Real.iteratedExp m 1 ≤ x⁻¹ :=
    hrcx.trans (inv_anti₀ hx.1 (by nlinarith [hx.1, hc] : x ≤ (1 + c) * x))
  have hLk_pos := Real.iteratedLog_pos (le_max_left k 2) hrx
  have hL1_pos : 0 < Real.log x⁻¹ := by
    simpa [Real.iteratedLog_one] using Real.iteratedLog_pos (j := 1) (by omega) hrx
  have hL1c_pos : 0 < Real.log ((1 + c) * x)⁻¹ := by
    simpa [Real.iteratedLog_one] using Real.iteratedLog_pos (j := 1) (by omega) hrcx
  have hL2_pos := Real.iteratedLog_pos (le_max_right k 2) hrx
  have hL2c_pos := Real.iteratedLog_pos (le_max_right k 2) hrcx
  rw [hWx, slowPotModulus_def, ite_eq_right (not_le.mpr hx.1), min_eq_left hx_x₀,
    iterLog2Modulus_def, ite_eq_right (not_le.mpr hcx_pos), min_eq_left hcx_y₀,
    iterLog2Modulus_def, ite_eq_right (not_le.mpr hx.1),
    min_eq_left ((by nlinarith [hx.1, hc] : x ≤ (1 + c) * x).trans hcx_y₀),
    show Real.log (Real.log x⁻¹ / Real.log ((1 + c) * x)⁻¹) =
      Real.iteratedLog 2 x⁻¹ - Real.iteratedLog 2 ((1 + c) * x)⁻¹ from by
      rw [Real.log_div hL1_pos.ne' hL1c_pos.ne']; rfl]
  set Lk := Real.iteratedLog k x⁻¹
  set L1 := Real.log x⁻¹
  set L2 := Real.iteratedLog 2 x⁻¹
  set L2c := Real.iteratedLog 2 ((1 + c) * x)⁻¹
  field_simp [hLk_pos.ne', hL1_pos.ne', hL2_pos.ne', hL2c_pos.ne']

/-- Verification of condition `(1)` (`main.tex:178–180`) for the slowly varying family $S_k$. -/
theorem slowPotModulus_compat_liminf {k : ℕ} {A : ℝ} (hA : 0 < A)
    {W : ℝ → ℝ} (hW : ∀ᶠ x in 𝓝[>] (0 : ℝ), W x = A * (Real.iteratedLog k x⁻¹)⁻¹)
    {x₀ y₀ c : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hc : 0 < c) :
    (0 : EReal) < Filter.liminf
      (fun x : ℝ ↦ ((W x / slowPotModulus k x₀ x *
        (iterLog2Modulus y₀ ((1 + c) * x) - iterLog2Modulus y₀ x) : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [(EReal.tendsto_coe.mpr (slowPotModulus_compat_tendsto hA hW hx₀ hy₀ hc)).liminf_eq]
  exact EReal.coe_lt_coe_iff.mpr (mul_pos hA (Real.log_pos (by linarith)))

/-! ### 5. Concave Double Legendre Transform Construction (`main.tex:389–423`) -/

/-- Base quotient function $\vartheta_0(x) = \omega(x)/V(x)$ for $x > 0$ and $\vartheta_0(0) = 0$
(`main.tex:392–399`). -/
noncomputable def legendreBase (V ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else ω x / V x

lemma legendreBase_def (V ω : ℝ → ℝ) (x : ℝ) :
    legendreBase V ω x = if x ≤ 0 then 0 else ω x / V x := by
  rw [legendreBase]

@[simp]
lemma legendreBase_zero (V ω : ℝ → ℝ) : legendreBase V ω 0 = 0 := by
  rw [legendreBase_def, ite_eq_left le_rfl]

/-- Truncated monotone hull $\vartheta_1(x) = \sup_{0 \le y \le \min(x, \tau)} \vartheta_0(y)$
(`main.tex:401–408`). -/
noncomputable def legendreTruncated (V ω : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  sSup (legendreBase V ω '' Set.Icc 0 (min x τ))

lemma legendreTruncated_def (V ω : ℝ → ℝ) (τ x : ℝ) :
    legendreTruncated V ω τ x = sSup (legendreBase V ω '' Set.Icc 0 (min x τ)) := by
  rw [legendreTruncated]

/-- Concave conjugate Legendre transform $f^*(x) = \inf_{y \in [0, \infty)} [x y - f(y)]$
(`main.tex:410–418`). -/
noncomputable def legendreTransformZero (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y : ℝ ↦ x * y - f y) '' Set.Ici (0 : ℝ))

lemma legendreTransformZero_def (f : ℝ → ℝ) (x : ℝ) :
    legendreTransformZero f x = sInf ((fun y : ℝ ↦ x * y - f y) '' Set.Ici (0 : ℝ)) := by
  rw [legendreTransformZero]

/-- Shifted double Legendre modulus $\Omega := \vartheta_1^{**} + \sup_{[0,\infty)} \vartheta_1^*$
(`main.tex:423`). -/
noncomputable def doubleLegendreModulus (V ω : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  legendreTransformZero (legendreTransformZero (legendreTruncated V ω τ)) x +
    sSup (legendreTransformZero (legendreTruncated V ω τ) '' Set.Ici (0 : ℝ))

lemma doubleLegendreModulus_def (V ω : ℝ → ℝ) (τ x : ℝ) :
    doubleLegendreModulus V ω τ x =
      legendreTransformZero (legendreTransformZero (legendreTruncated V ω τ)) x +
        sSup (legendreTransformZero (legendreTruncated V ω τ) '' Set.Ici (0 : ℝ)) := by
  rw [doubleLegendreModulus]

private lemma legendreTransformZero_le {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y ≥ 0, f y ≤ M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    legendreTransformZero f x ≤ x * y - f y := by
  rw [legendreTransformZero_def]
  exact csInf_le ⟨-M, by rintro _ ⟨u, hu, rfl⟩; linarith [mul_nonneg hx hu, hM u hu]⟩ ⟨y, hy, rfl⟩

private lemma le_legendreTransformZero {f : ℝ → ℝ} {x c : ℝ}
    (h : ∀ y ≥ 0, c ≤ x * y - f y) :
    c ≤ legendreTransformZero f x := by
  rw [legendreTransformZero_def]
  exact le_csInf ⟨x * 0 - f 0, 0, le_rfl, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

private lemma legendreTransformZero_monotoneOn {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y ≥ 0, f y ≤ M) :
    MonotoneOn (legendreTransformZero f) (Set.Ici 0) := fun x₁ hx₁ x₂ _ hle ↦
  le_legendreTransformZero fun y hy ↦ (legendreTransformZero_le hM hx₁ hy).trans (by nlinarith)

private lemma legendreTransformZero_concaveOn {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y ≥ 0, f y ≤ M) :
    ConcaveOn ℝ (Set.Ici 0) (legendreTransformZero f) :=
  ⟨convex_Ici 0, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    refine le_legendreTransformZero fun y hy ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (legendreTransformZero_le hM hx₁ hy) ha
    have h2 := mul_le_mul_of_nonneg_left (legendreTransformZero_le hM hx₂ hy) hb
    linarith [show a * (x₁ * y - f y) + b * (x₂ * y - f y) = (a * x₁ + b * x₂) * y - f y by
      linear_combination -(f y) * hab]⟩

private lemma legendreTransformZero_zero_eq {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y ≥ 0, f y ≤ M) :
    legendreTransformZero f 0 = -sSup (f '' Set.Ici (0 : ℝ)) := by
  have hbdd : BddAbove (f '' Set.Ici (0 : ℝ)) := ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y hy⟩
  refine le_antisymm (le_neg.mpr (csSup_le ⟨f 0, 0, le_rfl, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ by
      linarith [legendreTransformZero_le hM le_rfl hy]))
    (le_legendreTransformZero fun y hy ↦ by linarith [le_csSup hbdd ⟨y, hy, rfl⟩])

private lemma legendreTruncated_zero {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    legendreTruncated V ω τ 0 = 0 := by
  rw [legendreTruncated_def, min_eq_left hτ.le, Set.Icc_self, Set.image_singleton,
    csSup_singleton, legendreBase_zero]

private lemma legendreTruncated_le_bound {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (legendreBase V ω) (Set.Icc 0 τ)) {x : ℝ} (hx : 0 ≤ x) :
    legendreTruncated V ω τ x ≤ sSup (legendreBase V ω '' Set.Icc 0 τ) := by
  rw [legendreTruncated_def]
  exact csSup_le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    ⟨legendreBase V ω 0, 0, ⟨le_rfl, le_min hx hτ.le⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right (min_le_right x τ)))

private lemma exists_legendreTransformZero_ge {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (legendreBase V ω) (Set.Icc 0 τ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y > 0, -ε ≤ legendreTransformZero (legendreTruncated V ω τ) Y := by
  set M := sSup (legendreBase V ω '' Set.Icc 0 τ)
  have hM_nonneg : 0 ≤ M := by
    nth_rw 1 [← legendreBase_zero V ω]
    exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨0, ⟨le_rfl, hτ.le⟩, rfl⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 ⟨le_rfl, hτ.le⟩) ε hε
  let δ₁ := min (δ / 2) τ
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) hτ
  let Y := M / δ₁ + 1
  have hY_pos : 0 < Y := by positivity
  refine ⟨Y, hY_pos, le_legendreTransformZero fun t ht ↦ ?_⟩
  by_cases htδ : t ≤ δ₁
  · have hf₁_t : legendreTruncated V ω τ t ≤ ε := by
      rw [legendreTruncated_def]
      refine csSup_le ⟨legendreBase V ω 0, 0, ⟨le_rfl, le_min ht hτ.le⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hd := hδ ⟨hu.1, hu.2.trans (min_le_right _ _)⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        exact (hu.2.trans (min_le_left _ _)).trans_lt
          (htδ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))))
      rw [legendreBase_zero, Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans hd.le
    linarith [mul_nonneg hY_pos.le ht]
  · have h1 : M / δ₁ * δ₁ = M := div_mul_cancel₀ M hδ₁_pos.ne'
    have h2 : M / δ₁ * δ₁ ≤ Y * t :=
      mul_le_mul (by linarith : M / δ₁ ≤ Y) (not_le.mp htδ).le hδ₁_pos.le hY_pos.le
    linarith [legendreTruncated_le_bound hτ hcont ht]

private lemma sSup_legendreTransformZero_eq_zero {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (legendreBase V ω) (Set.Icc 0 τ)) :
    sSup (legendreTransformZero (legendreTruncated V ω τ) '' Set.Ici (0 : ℝ)) = 0 := by
  have hf₁'_le : ∀ y ≥ 0, legendreTransformZero (legendreTruncated V ω τ) y ≤ 0 := fun y hy ↦ by
    simpa [legendreTruncated_zero hτ] using
      legendreTransformZero_le (fun _ hu ↦ legendreTruncated_le_bound hτ hcont hu) hy le_rfl
  have hbdd : BddAbove (legendreTransformZero (legendreTruncated V ω τ) '' Set.Ici (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hf₁'_le y hy⟩
  refine le_antisymm (csSup_le ⟨_, 0, le_rfl, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hf₁'_le y hy))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨Y, hY_pos, hY_ge⟩ := exists_legendreTransformZero_ge hτ hcont hε
  linarith [le_csSup hbdd ⟨Y, hY_pos.le, rfl⟩]

/-- The double Legendre construction `doubleLegendreModulus V ω τ` produces a concave modulus
of continuity in $\mathcal{M}$ (`main.tex:423`). -/
theorem isConcaveModulus_doubleLegendreModulus {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (legendreBase V ω) (Set.Icc 0 τ)) :
    IsConcaveModulus (doubleLegendreModulus V ω τ) := by
  set f₁' := legendreTransformZero (legendreTruncated V ω τ)
  have hf₁'_le : ∀ y ≥ 0, f₁' y ≤ 0 := fun y hy ↦ by
    simpa [f₁', legendreTruncated_zero hτ] using
      legendreTransformZero_le (fun _ hu ↦ legendreTruncated_le_bound hτ hcont hu) hy le_rfl
  have hsSup_eq : sSup (f₁' '' Set.Ici (0 : ℝ)) = 0 := sSup_legendreTransformZero_eq_zero hτ hcont
  have hmono : MonotoneOn (doubleLegendreModulus V ω τ) (Set.Ici 0) := fun x₁ hx₁ x₂ hx₂ hle ↦ by
    rw [doubleLegendreModulus_def, doubleLegendreModulus_def]
    linarith [legendreTransformZero_monotoneOn hf₁'_le hx₁ hx₂ hle]
  have hconc : ConcaveOn ℝ (Set.Ici 0) (doubleLegendreModulus V ω τ) :=
    ⟨convex_Ici 0, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      have h := (legendreTransformZero_concaveOn hf₁'_le).2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul, doubleLegendreModulus_def] at h ⊢
      linear_combination h + (sSup (f₁' '' Set.Ici (0 : ℝ))) * hab⟩
  have hzero : doubleLegendreModulus V ω τ 0 = 0 := by
    rw [doubleLegendreModulus_def, legendreTransformZero_zero_eq hf₁'_le]; ring
  have hcont_all : ContinuousOn (doubleLegendreModulus V ω τ) (Set.Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [ContinuousWithinAt, hzero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨Y, hY_pos, hY_ge⟩ := exists_legendreTransformZero_ge hτ hcont (half_pos hε)
      refine ⟨ε / (2 * Y), div_pos hε (by positivity), fun t ht htd ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at htd
      have hOm_nonneg : 0 ≤ doubleLegendreModulus V ω τ t := by
        rw [← hzero]; exact hmono le_rfl ht ht
      have hOm_le : doubleLegendreModulus V ω τ t ≤ t * Y - f₁' Y := by
        rw [doubleLegendreModulus_def]
        change legendreTransformZero f₁' t + sSup (f₁' '' Set.Ici (0 : ℝ)) ≤ t * Y - f₁' Y
        rw [hsSup_eq, add_zero]
        exact legendreTransformZero_le hf₁'_le ht hY_pos.le
      have htY : t * Y < ε / 2 := by
        have := mul_lt_mul_of_pos_right htd hY_pos; field_simp [hY_pos.ne'] at this; linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hOm_nonneg]; linarith
    · exact ((hconc.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
        x hx_pos).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos))
  rw [isConcaveModulus_iff]
  exact ⟨hcont_all, hmono, hzero, hconc⟩

/-- Pointwise dominance $\vartheta_1(x) \le \Omega(x)$ for all $x \ge 0$ (`main.tex:420–423`). -/
theorem legendreTruncated_le_doubleLegendreModulus {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (legendreBase V ω) (Set.Icc 0 τ)) {x : ℝ} (hx : 0 ≤ x) :
    legendreTruncated V ω τ x ≤ doubleLegendreModulus V ω τ x := by
  rw [doubleLegendreModulus_def, sSup_legendreTransformZero_eq_zero hτ hcont, add_zero]
  refine le_legendreTransformZero fun y hy ↦ ?_
  linarith [legendreTransformZero_le (fun _ hu ↦ legendreTruncated_le_bound hτ hcont hu) hy hx]

/-- Pointwise dominance $\vartheta_0(x) \le \Omega(x)$ for all $x \in [0, \tau]$
(`main.tex:420–423`). -/
theorem legendreBase_le_doubleLegendreModulus {V ω : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (legendreBase V ω) (Set.Icc 0 τ)) {x : ℝ} (hx : x ∈ Set.Icc 0 τ) :
    legendreBase V ω x ≤ doubleLegendreModulus V ω τ x := by
  have h1 : legendreBase V ω x ≤ legendreTruncated V ω τ x := by
    rw [legendreTruncated_def, min_eq_left hx.2]
    exact le_csSup ((isCompact_Icc.image_of_continuousOn hcont).bddAbove.mono
      (Set.image_mono (Set.Icc_subset_Icc_right hx.2))) ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩
  exact h1.trans (legendreTruncated_le_doubleLegendreModulus hτ hcont hx.1)

/-- Continuity of `legendreBase V ω` on `[0, τ]` from `IsIndifferentExpandingCoeff V σ`,
`IsConcaveModulus ω`, and $\omega(x)/V(x) \to 0$ as $x \to 0^+$. -/
theorem continuousOn_legendreBase_of_tendsto {V ω : ℝ → ℝ} {σ τ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hω : IsConcaveModulus ω)
    (hlim : Tendsto (fun x : ℝ ↦ ω x / V x) (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (legendreBase V ω) (Set.Icc 0 τ) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact continuousWithinAt_Icc_zero_of_tendsto_nhdsGT (legendreBase_zero V ω)
      (hlim.congr' (eventually_mem_nhdsWithin.mono fun _ ht ↦ by
        rw [legendreBase_def, ite_eq_right (not_le.mpr ht)]))
  · have hc_div : ContinuousOn (fun t : ℝ ↦ ω t / V t) (Set.Ioi 0) :=
      (hω.continuousOn.mono Set.Ioi_subset_Ici_self).div
        (hV.continuousOn.mono Set.Ioi_subset_Ici_self) fun _ ht ↦ (hV.pos_of_pos ht).ne'
    exact ((hc_div.congr fun _ ht ↦ by
      rw [legendreBase_def, ite_eq_right (not_le.mpr ht)]) x hx_pos).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos))

end Papers.arxiv_2111_12882
