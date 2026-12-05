module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Yahya H. Ezzeldin,
   Christina Fragouli, "On optimal relay placement in directional networks", arXiv:2102.01174
   (v1), https://arxiv.org/abs/2102.01174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_01174.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Category 1 and Category 2 Bounds for the Reduced Symmetric LP P4

Formalizes the strict upper bounds on the reduced symmetric LP P4 in both parameter regimes
(Category 1 and Category 2, including the auxiliary derivative analysis) for two-relay 1-2-1
networks, proving under standard Lean axioms that every interior symmetric relay placement
`0 < β < 1 / 2` achieves strictly smaller approximate capacity than `cStar γ a d` whenever
`3 ^ a < γ / d ^ a`.

## Main definitions
- `gCat1`: auxiliary exponential function bounding the first cut constraint in Category 1.
- `fAux`: natural-logarithm auxiliary function used to separate the two schedule bounds in
  Category 2.

## Main results
- `gCat1_mono`, `category1_rhsP4d_lt_cStar`, `category1_approxCapP4_lt_cStar`: strict P4 upper
  bound for `d / γ ^ (1 / a) < β < 1 / 2`.
- `hasDerivAt_fAux`, `fAux_at_endpoint_neg`, `fAux_neg`: exact derivative and negativity of
  `fAux` on `(0, s ^ (-1 / a)]` when `3 ^ a < s`.
- `lemma3_third_range`, `category2_approxCapP4_lt_cStar`: strict P4 upper bound for
  `0 < β ≤ d / γ ^ (1 / a)`.
- `approxCapP4_lt_cStar`: combined strict P4 upper bound for all `0 < β < 1 / 2`.
-/

public section

namespace Papers.arxiv_2102_01174

/-! ### 1. Shared Algebraic and Feasibility Helpers -/

/-- Nonemptiness of the feasible set of LP P4 for arbitrary link capacities. -/
private lemma exists_isFeasibleP4 (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    {α : ℝ | ∃ lam₁ lam₂ lam₃, IsFeasibleP4 ℓ₁ ℓ₂ ℓ₃ lam₁ lam₂ lam₃ α}.Nonempty := by
  refine ⟨min (rhsP4d ℓ₁ ℓ₂ 0) (min (rhsP4f ℓ₂ ℓ₃ 0) (rhsP4g ℓ₁ 0)), 1, 0, 1, ?_⟩
  rw [isFeasibleP4_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
    min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
    le_trans (min_le_right _ _) (min_le_right _ _)⟩

/-- Rewriting `d / γ ^ (1 / a)` as `(γ / d ^ a) ^ (-1 / a)` for positive parameters. -/
private lemma div_rpow_eq_rpow_neg_div {d a γ : ℝ} (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) :
    d / γ ^ (1 / a) = (γ / d ^ a) ^ (-1 / a) := by
  rw [Real.div_rpow hγ.le (Real.rpow_nonneg hd.le a), ← Real.rpow_mul hd.le]
  have ha_ne : a ≠ 0 := ha.ne'
  have hmul : a * (-1 / a) = -1 := by field_simp
  rw [hmul, Real.rpow_neg_one, div_inv_eq_mul, neg_div, Real.rpow_neg hγ.le, div_eq_mul_inv,
    mul_comm]

/-- For `a > 0` and `3 ^ a < s`, the threshold `s ^ (-1 / a)` lies strictly below `1 / 3`. -/
private lemma rpow_neg_div_lt_one_third {s a : ℝ} (ha : 0 < a) (hsnr : 3 ^ a < s) :
    s ^ (-1 / a) < 1 / 3 := by
  have h3a : (0 : ℝ) < 3 ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hneg : -1 / a < 0 := by
    rw [neg_div]
    exact neg_lt_zero.2 (one_div_pos.2 ha)
  have hlt : s ^ (-1 / a) < (3 ^ a) ^ (-1 / a) :=
    Real.rpow_lt_rpow_of_neg h3a hsnr hneg
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hlt
  have ha_ne : a ≠ 0 := ha.ne'
  have hmul : a * (-1 / a) = -1 := by field_simp
  rw [hmul, Real.rpow_neg_one] at hlt
  simpa [one_div] using hlt

/-- Natural-log expansion of `linkCap γ a (c * d)` relative to `s = γ / d ^ a`. -/
private lemma linkCap_mul_mul_log_two {γ a d c : ℝ}
    (hγ : 0 < γ) (hd : 0 < d) (hc : 0 < c) :
    linkCap γ a (c * d) * Real.log 2 = Real.log (γ / d ^ a) - Real.log (c ^ a) := by
  rw [linkCap_def, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [Real.mul_rpow hc.le hd.le, ← div_div, div_right_comm]
  exact Real.log_div (div_pos hγ (Real.rpow_pos_of_pos hd a)).ne'
    (Real.rpow_pos_of_pos hc a).ne'

/-- Natural-log expansion of `cStar γ a d`. -/
private lemma cStar_mul_log_two (γ a d : ℝ) :
    cStar γ a d * Real.log 2 = 2 * Real.log (γ / d ^ a) := by
  rw [cStar_def, linkCap_def, Real.logb, mul_assoc,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']

/-! ### 2. Category 1 Bounds -/

/-- Auxiliary function `g(λ₂) = γ ^ (1 / a) * β * (1 - β) ^ λ₂ * β ^ (-λ₂)` for Category 1. -/
noncomputable def gCat1 (γ a β lam₂ : ℝ) : ℝ :=
  γ ^ (1 / a) * β * (1 - β) ^ lam₂ * β ^ (-lam₂)

lemma gCat1_def (γ a β lam₂ : ℝ) :
    gCat1 γ a β lam₂ = γ ^ (1 / a) * β * (1 - β) ^ lam₂ * β ^ (-lam₂) := by rfl

/-- In Category 1 with `0 < β ≤ 1 / 2` and `0 ≤ lam₂`, `gCat1` is bounded below by its value at
`lam₂ = 0`. -/
theorem gCat1_mono {γ a β lam₂ : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hβ_half : β ≤ 1 / 2) (hlam : 0 ≤ lam₂) :
    γ ^ (1 / a) * β ≤ gCat1 γ a β lam₂ := by
  rw [gCat1_def]
  have h1β : 0 < 1 - β := by linarith
  have hratio_ge : 1 ≤ (1 - β) / β := by
    rw [one_le_div hβ]
    linarith
  have hpow : 1 ≤ ((1 - β) / β) ^ lam₂ := Real.one_le_rpow hratio_ge hlam
  have heq : (1 - β) ^ lam₂ * β ^ (-lam₂) = ((1 - β) / β) ^ lam₂ := by
    rw [Real.rpow_neg hβ.le, ← div_eq_mul_inv, Real.div_rpow h1β.le hβ.le]
  have hpref : 0 < γ ^ (1 / a) * β := mul_pos (Real.rpow_pos_of_pos hγ _) hβ
  calc γ ^ (1 / a) * β
      = (γ ^ (1 / a) * β) * 1 := (mul_one _).symm
    _ ≤ (γ ^ (1 / a) * β) * ((1 - β) / β) ^ lam₂ :=
        mul_le_mul_of_nonneg_left hpow hpref.le
    _ = (γ ^ (1 / a) * β) * ((1 - β) ^ lam₂ * β ^ (-lam₂)) := by rw [heq]
    _ = γ ^ (1 / a) * β * (1 - β) ^ lam₂ * β ^ (-lam₂) := by ring

/-- In Category 1 (`d / γ ^ (1 / a) < β < 1 / 2`), the first symmetric cut RHS of LP P4 is
strictly smaller than `cStar γ a d` for every `0 ≤ lam₂`. -/
theorem category1_rhsP4d_lt_cStar {d a γ β lam₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hβ_lo : d / γ ^ (1 / a) < β) (hβ_hi : β < 1 / 2)
    (hlam_lo : 0 ≤ lam₂) :
    rhsP4d (symmEll1 γ a d β) (symmEll2 γ a d β) lam₂ < cStar γ a d := by
  have hγ_pow : 0 < γ ^ (1 / a) := Real.rpow_pos_of_pos hγ (1 / a)
  have hβ_pos : 0 < β := lt_trans (div_pos hd hγ_pow) hβ_lo
  have h1β : 0 < 1 - β := by linarith
  by_contra hge
  push Not at hge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : cStar γ a d * Real.log 2 ≤
      rhsP4d (symmEll1 γ a d β) (symmEll2 γ a d β) lam₂ * Real.log 2 :=
    mul_le_mul_of_nonneg_right hge hlog2.le
  rw [cStar_mul_log_two, rhsP4d_def, symmEll1_def, symmEll2_def, add_mul, mul_assoc, mul_assoc,
    linkCap_mul_mul_log_two hγ hd h1β, linkCap_mul_mul_log_two hγ hd hβ_pos] at hmul
  rw [Real.log_rpow h1β, Real.log_rpow hβ_pos,
    Real.log_div hγ.ne' (Real.rpow_pos_of_pos hd a).ne', Real.log_rpow hd] at hmul
  have hlog_g : Real.log (gCat1 γ a β lam₂) =
      (1 / a) * Real.log γ + Real.log β + lam₂ * Real.log (1 - β) - lam₂ * Real.log β := by
    rw [gCat1_def,
      Real.log_mul (mul_pos (mul_pos hγ_pow hβ_pos) (Real.rpow_pos_of_pos h1β _)).ne'
        (Real.rpow_pos_of_pos hβ_pos _).ne',
      Real.log_mul (mul_pos hγ_pow hβ_pos).ne' (Real.rpow_pos_of_pos h1β _).ne',
      Real.log_mul hγ_pow.ne' hβ_pos.ne',
      Real.log_rpow hγ, Real.log_rpow h1β, Real.log_rpow hβ_pos]
    ring
  have hlog_le : a * Real.log (gCat1 γ a β lam₂) ≤ a * Real.log d := by
    rw [hlog_g]
    have ha_ne : a ≠ 0 := ha.ne'
    have hcancel : a * (1 / a * Real.log γ) = Real.log γ := by field_simp
    nlinarith
  have hlog_le' : Real.log (gCat1 γ a β lam₂) ≤ Real.log d :=
    le_of_mul_le_mul_left hlog_le ha
  have hg_pos : 0 < gCat1 γ a β lam₂ := by
    rw [gCat1_def]
    positivity
  have hg_le_d : gCat1 γ a β lam₂ ≤ d := (Real.log_le_log_iff hg_pos hd).1 hlog_le'
  have hg_mono : γ ^ (1 / a) * β ≤ gCat1 γ a β lam₂ :=
    gCat1_mono hγ hβ_pos hβ_hi.le hlam_lo
  have hd_lt : d < β * γ ^ (1 / a) := (div_lt_iff₀ hγ_pow).1 hβ_lo
  linarith [mul_comm β (γ ^ (1 / a))]

/-- Uniform Category 1 strict upper bound: for `d / γ ^ (1 / a) < β < 1 / 2`, the optimal value
of LP P4 is strictly less than `cStar γ a d`. -/
theorem category1_approxCapP4_lt_cStar {d a γ β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hβ_lo : d / γ ^ (1 / a) < β) (hβ_hi : β < 1 / 2) :
    approxCapP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β) < cStar γ a d := by
  have hγ_pow : 0 < γ ^ (1 / a) := Real.rpow_pos_of_pos hγ (1 / a)
  have hβ_pos : 0 < β := lt_trans (div_pos hd hγ_pow) hβ_lo
  have hell_le : symmEll2 γ a d β ≤ symmEll1 γ a d β := by
    rw [symmEll1_def, symmEll2_def]
    exact linkCap_antitone hγ ha (mul_pos hβ_pos hd) (by nlinarith)
  have hbound : approxCapP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β) ≤
      symmEll1 γ a d β := by
    rw [approxCapP4_def]
    apply csSup_le (exists_isFeasibleP4 _ _ _)
    rintro α ⟨lam₁, lam₂, lam₃, hfeas⟩
    rw [isFeasibleP4_iff] at hfeas
    rcases hfeas with ⟨hsum1, -, hlam1, hlam2, -, hαd, -, -⟩
    rw [rhsP4d_def] at hαd
    have hmul : lam₂ * symmEll2 γ a d β ≤ lam₂ * symmEll1 γ a d β :=
      mul_le_mul_of_nonneg_left hell_le hlam2
    linarith
  have hlt : symmEll1 γ a d β < cStar γ a d := by
    have h0 := category1_rhsP4d_lt_cStar hd ha hγ hβ_lo hβ_hi le_rfl
    simpa [rhsP4d_def] using h0
  exact lt_of_le_of_lt hbound hlt

/-! ### 3. Category 2 Auxiliary Function and Derivative Analysis -/

/-- Natural-logarithm auxiliary function `fAux s a β` used to prove impossibility of
simultaneously attaining `cStar` on cuts `(P4d)` and `(P4f)`. -/
noncomputable def fAux (s a β : ℝ) : ℝ :=
  Real.log ((1 - β) ^ (2 * a)) * Real.log (s * β ^ a) -
    Real.log (s * (1 - 2 * β) ^ a) * Real.log (s * (1 - β) ^ a)

lemma fAux_def (s a β : ℝ) :
    fAux s a β =
      Real.log ((1 - β) ^ (2 * a)) * Real.log (s * β ^ a) -
        Real.log (s * (1 - 2 * β) ^ a) * Real.log (s * (1 - β) ^ a) := by rfl

/-- Expanded form of `fAux s a t` on the open interval `(0, 1 / 2)` for `s > 0`. -/
private lemma fAux_eq_expanded {s a t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    fAux s a t =
      (2 * a * Real.log (1 - t)) * (Real.log s + a * Real.log t) -
        (Real.log s + a * Real.log (1 - 2 * t)) * (Real.log s + a * Real.log (1 - t)) := by
  have h1t : 0 < 1 - t := by linarith
  have h12t : 0 < 1 - 2 * t := by linarith
  rw [fAux_def,
    Real.log_rpow h1t,
    Real.log_mul hs.ne' (Real.rpow_pos_of_pos ht0 a).ne', Real.log_rpow ht0,
    Real.log_mul hs.ne' (Real.rpow_pos_of_pos h12t a).ne', Real.log_rpow h12t,
    Real.log_mul hs.ne' (Real.rpow_pos_of_pos h1t a).ne', Real.log_rpow h1t]

/-- Exact derivative of `fAux s a` at any `β ∈ (0, 1 / 2)` for `s > 0`, `a > 0`. -/
theorem hasDerivAt_fAux {s a β : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hβ_pos : 0 < β) (hβ_half : β < 1 / 2) :
    HasDerivAt (fAux s a)
      (a * (-2 / (1 - β) * Real.log (s * β ^ a) +
        2 / β * Real.log ((1 - β) ^ a) +
        2 / (1 - 2 * β) * Real.log (s * (1 - β) ^ a) +
        1 / (1 - β) * Real.log (s * (1 - 2 * β) ^ a))) β := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  let g : ℝ → ℝ := fun t =>
    (2 * a * Real.log (1 - t)) * (Real.log s + a * Real.log t) -
      (Real.log s + a * Real.log (1 - 2 * t)) * (Real.log s + a * Real.log (1 - t))
  have hlog_t : HasDerivAt Real.log β⁻¹ β := Real.hasDerivAt_log hβ_pos.ne'
  have h1sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) β := by
    simpa only [zero_sub] using (hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id' β)
  have hlog_1sub : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - β)⁻¹ * (-1)) β :=
    (Real.hasDerivAt_log h1β.ne').comp β h1sub
  have h1sub2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) β := by
    have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 β := by
      simpa only [mul_one] using (hasDerivAt_id' β).const_mul (2 : ℝ)
    simpa only [zero_sub] using (hasDerivAt_const β (1 : ℝ)).fun_sub h2t
  have hlog_1sub2 : HasDerivAt (fun t : ℝ => Real.log (1 - 2 * t)) (-2 / (1 - 2 * β)) β :=
    h1sub2.log h12β.ne'
  have hu : HasDerivAt (fun t : ℝ => 2 * a * Real.log (1 - t))
      (2 * a * ((1 - β)⁻¹ * (-1))) β := hlog_1sub.const_mul (2 * a)
  have hv : HasDerivAt (fun t : ℝ => Real.log s + a * Real.log t) (a * β⁻¹) β :=
    (hlog_t.const_mul a).const_add (Real.log s)
  have hw : HasDerivAt (fun t : ℝ => Real.log s + a * Real.log (1 - 2 * t))
      (a * (-2 / (1 - 2 * β))) β :=
    (hlog_1sub2.const_mul a).const_add (Real.log s)
  have hz : HasDerivAt (fun t : ℝ => Real.log s + a * Real.log (1 - t))
      (a * ((1 - β)⁻¹ * (-1))) β :=
    (hlog_1sub.const_mul a).const_add (Real.log s)
  have hg : HasDerivAt g
      ((2 * a * ((1 - β)⁻¹ * (-1))) * (Real.log s + a * Real.log β) +
        (2 * a * Real.log (1 - β)) * (a * β⁻¹) -
        ((a * (-2 / (1 - 2 * β))) * (Real.log s + a * Real.log (1 - β)) +
          (Real.log s + a * Real.log (1 - 2 * β)) * (a * ((1 - β)⁻¹ * (-1))))) β :=
    (hu.mul hv).sub (hw.mul hz)
  have hEq : fAux s a =ᶠ[nhds β] g := by
    filter_upwards [isOpen_Ioo.mem_nhds (show β ∈ Set.Ioo (0 : ℝ) (1 / 2) from ⟨hβ_pos, hβ_half⟩)]
      with t ht
    exact fAux_eq_expanded hs ht.1 ht.2
  have hderiv_eq :
      (2 * a * ((1 - β)⁻¹ * (-1))) * (Real.log s + a * Real.log β) +
        (2 * a * Real.log (1 - β)) * (a * β⁻¹) -
        ((a * (-2 / (1 - 2 * β))) * (Real.log s + a * Real.log (1 - β)) +
          (Real.log s + a * Real.log (1 - 2 * β)) * (a * ((1 - β)⁻¹ * (-1)))) =
      a * (-2 / (1 - β) * Real.log (s * β ^ a) +
        2 / β * Real.log ((1 - β) ^ a) +
        2 / (1 - 2 * β) * Real.log (s * (1 - β) ^ a) +
        1 / (1 - β) * Real.log (s * (1 - 2 * β) ^ a)) := by
    rw [Real.log_mul hs.ne' (Real.rpow_pos_of_pos hβ_pos a).ne', Real.log_rpow hβ_pos,
      Real.log_rpow h1β,
      Real.log_mul hs.ne' (Real.rpow_pos_of_pos h1β a).ne', Real.log_rpow h1β,
      Real.log_mul hs.ne' (Real.rpow_pos_of_pos h12β a).ne', Real.log_rpow h12β]
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    have h1β_ne : 1 - β ≠ 0 := h1β.ne'
    have h12β_ne : 1 - 2 * β ≠ 0 := h12β.ne'
    field_simp
    ring
  rw [← hderiv_eq]
  exact hg.congr_of_eventuallyEq hEq

/-- Elementary inequality `(1 - β) * (-Real.log (1 - β)) ≤ β` for `β ∈ (0, 1)`. -/
private lemma one_sub_mul_neg_log_le {β : ℝ} (hβ_lt : β < 1) :
    (1 - β) * (-Real.log (1 - β)) ≤ β := by
  have h1β : 0 < 1 - β := by linarith
  have hinv_pos : 0 < (1 - β)⁻¹ := inv_pos.2 h1β
  have hlog : Real.log ((1 - β)⁻¹) ≤ (1 - β)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h1β.le
  have h1β_ne : 1 - β ≠ 0 := h1β.ne'
  have hrhs : (1 - β) * ((1 - β)⁻¹ - 1) = β := by
    field_simp
    ring
  linarith

/-- Since `e < 3`, we have `a < Real.log s` whenever `0 < a` and `3 ^ a < s`. -/
private lemma lt_log_of_three_rpow_lt {s a : ℝ} (ha : 0 < a) (hsnr : 3 ^ a < s) :
    a < Real.log s := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1_lt : 1 < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have h3a_pos : (0 : ℝ) < 3 ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hlog_lt : Real.log (3 ^ a) < Real.log s := Real.log_lt_log h3a_pos hsnr
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog_lt
  nlinarith

/-- For `a > 0`, `3 ^ a < s`, and `0 < β < 1 / 3`, we have `1 < s * (1 - 2 * β) ^ a`. -/
private lemma one_lt_mul_one_sub_two_rpow {s a β : ℝ}
    (ha : 0 < a) (hsnr : 3 ^ a < s) (hβ_lt : β < 1 / 3) :
    1 < s * (1 - 2 * β) ^ a := by
  have h13 : (1 / 3 : ℝ) < 1 - 2 * β := by linarith
  have hpow : (1 / 3 : ℝ) ^ a < (1 - 2 * β) ^ a :=
    Real.rpow_lt_rpow (by norm_num) h13 ha
  have h3a_pos : (0 : ℝ) < 3 ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hprod_eq : (3 : ℝ) ^ a * (1 / 3 : ℝ) ^ a = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hmul : (3 : ℝ) ^ a * (1 / 3 : ℝ) ^ a < s * (1 - 2 * β) ^ a :=
    mul_lt_mul'' hsnr hpow h3a_pos.le (Real.rpow_nonneg (by norm_num) a)
  linarith

/-- Strict positivity of the derivative of `fAux s a` on `(0, s ^ (-1 / a)]` when `3 ^ a < s`. -/
private lemma deriv_fAux_pos {s a β : ℝ} (ha : 0 < a) (hsnr : 3 ^ a < s)
    (hβ_pos : 0 < β) (hβ_le : β ≤ s ^ (-1 / a)) :
    0 < deriv (fAux s a) β := by
  have hs : 0 < s := lt_trans (Real.rpow_pos_of_pos (by norm_num) a) hsnr
  have hβ_lt_third : β < 1 / 3 := lt_of_le_of_lt hβ_le (rpow_neg_div_lt_one_third ha hsnr)
  have hβ_half : β < 1 / 2 := by linarith
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  rw [(hasDerivAt_fAux hs ha hβ_pos hβ_half).deriv]
  apply mul_pos ha
  -- Term 1: `-2 / (1 - β) * Real.log (s * β ^ a) ≥ 0`
  have hterm1 : 0 ≤ -2 / (1 - β) * Real.log (s * β ^ a) := by
    have hβ_pow : β ^ a ≤ (s ^ (-1 / a)) ^ a := Real.rpow_le_rpow hβ_pos.le hβ_le ha.le
    rw [← Real.rpow_mul hs.le] at hβ_pow
    have ha_ne : a ≠ 0 := ha.ne'
    have hmul : -1 / a * a = -1 := by field_simp
    rw [hmul, Real.rpow_neg_one] at hβ_pow
    have hsβ_le : s * β ^ a ≤ 1 := by
      calc s * β ^ a ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left hβ_pow hs.le
        _ = 1 := mul_inv_cancel₀ hs.ne'
    have hlog_nonpos : Real.log (s * β ^ a) ≤ 0 :=
      Real.log_nonpos (mul_pos hs (Real.rpow_pos_of_pos hβ_pos a)).le hsβ_le
    have hcoeff_nonpos : -2 / (1 - β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) h1β.le
    exact mul_nonneg_of_nonpos_of_nonpos hcoeff_nonpos hlog_nonpos
  -- Terms 2 + 3: `2 / β * log((1 - β) ^ a) + 2 / (1 - 2 * β) * log(s * (1 - β) ^ a) > 0`
  have hterm23 :
      0 < 2 / β * Real.log ((1 - β) ^ a) + 2 / (1 - 2 * β) * Real.log (s * (1 - β) ^ a) := by
    rw [Real.log_rpow h1β, Real.log_mul hs.ne' (Real.rpow_pos_of_pos h1β a).ne', Real.log_rpow h1β]
    have ha_lt_logs : a < Real.log s := lt_log_of_three_rpow_lt ha hsnr
    have hineq : (1 - β) * (-Real.log (1 - β)) ≤ β := one_sub_mul_neg_log_le (by linarith)
    have hscaled : a * ((1 - β) * (-Real.log (1 - β))) ≤ a * β :=
      mul_le_mul_of_nonneg_left hineq ha.le
    have hnum : 0 < 2 * β * Real.log s + 2 * (1 - β) * (a * Real.log (1 - β)) := by
      have h1 : 2 * β * a < 2 * β * Real.log s :=
        mul_lt_mul_of_pos_left ha_lt_logs (by linarith)
      linarith
    have hden : 0 < β * (1 - 2 * β) := mul_pos hβ_pos h12β
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    have h12β_ne : 1 - 2 * β ≠ 0 := h12β.ne'
    have hrewrite :
        2 / β * (a * Real.log (1 - β)) + 2 / (1 - 2 * β) * (Real.log s + a * Real.log (1 - β)) =
          (2 * β * Real.log s + 2 * (1 - β) * (a * Real.log (1 - β))) / (β * (1 - 2 * β)) := by
      field_simp
      ring
    rw [hrewrite]
    exact div_pos hnum hden
  -- Term 4: `1 / (1 - β) * Real.log (s * (1 - 2 * β) ^ a) > 0`
  have hterm4 : 0 < 1 / (1 - β) * Real.log (s * (1 - 2 * β) ^ a) :=
    mul_pos (one_div_pos.2 h1β) (Real.log_pos (one_lt_mul_one_sub_two_rpow ha hsnr hβ_lt_third))
  linarith

/-- At the Category 2 upper endpoint `β₀ = s ^ (-1 / a)`, `fAux s a β₀ < 0`. -/
theorem fAux_at_endpoint_neg {s a : ℝ} (ha : 0 < a) (hsnr : 3 ^ a < s) :
    fAux s a (s ^ (-1 / a)) < 0 := by
  have hs : 0 < s := lt_trans (Real.rpow_pos_of_pos (by norm_num) a) hsnr
  set β₀ := s ^ (-1 / a)
  have hβ₀_pos : 0 < β₀ := Real.rpow_pos_of_pos hs (-1 / a)
  have hβ₀_third : β₀ < 1 / 3 := rpow_neg_div_lt_one_third ha hsnr
  have hsβ₀ : s * β₀ ^ a = 1 := by
    rw [show β₀ ^ a = s ^ ((-1 / a) * a) from (Real.rpow_mul hs.le (-1 / a) a).symm]
    have ha_ne : a ≠ 0 := ha.ne'
    have hmul : -1 / a * a = -1 := by field_simp
    rw [hmul, Real.rpow_neg_one, mul_inv_cancel₀ hs.ne']
  have h1 : 1 < s * (1 - 2 * β₀) ^ a := one_lt_mul_one_sub_two_rpow ha hsnr hβ₀_third
  have h2 : 1 < s * (1 - β₀) ^ a := by
    have h12_lt : 1 - 2 * β₀ < 1 - β₀ := by linarith
    have hpow : (1 - 2 * β₀) ^ a < (1 - β₀) ^ a :=
      Real.rpow_lt_rpow (by linarith) h12_lt ha
    exact lt_trans h1 (mul_lt_mul_of_pos_left hpow hs)
  rw [fAux_def, hsβ₀, Real.log_one, mul_zero, zero_sub, neg_lt_zero]
  exact mul_pos (Real.log_pos h1) (Real.log_pos h2)

/-- Strict negativity of `fAux s a β` throughout `(0, s ^ (-1 / a)]` whenever `a > 0` and
`3 ^ a < s`. -/
theorem fAux_neg {s a β : ℝ} (ha : 0 < a) (hsnr : 3 ^ a < s)
    (hβ_pos : 0 < β) (hβ_le : β ≤ s ^ (-1 / a)) :
    fAux s a β < 0 := by
  have hs : 0 < s := lt_trans (Real.rpow_pos_of_pos (by norm_num) a) hsnr
  set β₀ := s ^ (-1 / a)
  have hend : fAux s a β₀ < 0 := fAux_at_endpoint_neg ha hsnr
  rcases hβ_le.eq_or_lt with rfl | hβ_lt
  · exact hend
  · have hcont : ContinuousOn (fAux s a) (Set.Icc β β₀) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hβ_pos hx.1
      have hx_half : x < 1 / 2 :=
        lt_trans (lt_of_le_of_lt hx.2 (rpow_neg_div_lt_one_third ha hsnr)) (by norm_num)
      exact (hasDerivAt_fAux hs ha hx_pos hx_half).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ interior (Set.Icc β β₀), 0 < deriv (fAux s a) x := by
      intro x hx
      rw [interior_Icc] at hx
      exact deriv_fAux_pos ha hsnr (lt_trans hβ_pos hx.1) hx.2.le
    have hmono : StrictMonoOn (fAux s a) (Set.Icc β β₀) :=
      strictMonoOn_of_deriv_pos (convex_Icc β β₀) hcont hderiv
    exact lt_trans (hmono ⟨le_rfl, hβ_lt.le⟩ ⟨hβ_lt.le, le_rfl⟩ hβ_lt) hend

/-! ### 4. Category 2 Bounds and Combined P4 Strict Upper Bound -/

/-- For `3 ^ a < γ / d ^ a` and `0 < β ≤ d / γ ^ (1 / a)`, no real schedule parameter `lam₂`
(in particular no `lam₂ ∈ [0, 1]`) can simultaneously keep both `rhsP4d` and `rhsP4f` at or above
`cStar γ a d`. -/
theorem lemma3_third_range {d a γ β : ℝ} (lam₂ : ℝ)
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hsnr : 3 ^ a < γ / d ^ a)
    (hβ_pos : 0 < β) (hβ_le : β ≤ d / γ ^ (1 / a)) :
    min (rhsP4d (symmEll1 γ a d β) (symmEll2 γ a d β) lam₂)
      (rhsP4f (symmEll2 γ a d β) (symmEll3 γ a d β) lam₂) < cStar γ a d := by
  set s := γ / d ^ a
  have hs : 0 < s := lt_trans (Real.rpow_pos_of_pos (by norm_num) a) hsnr
  have hβ_le_s : β ≤ s ^ (-1 / a) := by
    rwa [← div_rpow_eq_rpow_neg_div hd ha hγ]
  have hβ_third : β < 1 / 3 := lt_of_le_of_lt hβ_le_s (rpow_neg_div_lt_one_third ha hsnr)
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  by_contra hge
  push Not at hge
  have hle_d : cStar γ a d ≤ rhsP4d (symmEll1 γ a d β) (symmEll2 γ a d β) lam₂ :=
    le_trans hge (min_le_left _ _)
  have hle_f : cStar γ a d ≤ rhsP4f (symmEll2 γ a d β) (symmEll3 γ a d β) lam₂ :=
    le_trans hge (min_le_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_log : cStar γ a d * Real.log 2 ≤
      rhsP4d (symmEll1 γ a d β) (symmEll2 γ a d β) lam₂ * Real.log 2 :=
    mul_le_mul_of_nonneg_right hle_d hlog2.le
  have hf_log : cStar γ a d * Real.log 2 ≤
      rhsP4f (symmEll2 γ a d β) (symmEll3 γ a d β) lam₂ * Real.log 2 :=
    mul_le_mul_of_nonneg_right hle_f hlog2.le
  rw [cStar_mul_log_two, rhsP4d_def, symmEll1_def, symmEll2_def, add_mul, mul_assoc, mul_assoc,
    linkCap_mul_mul_log_two hγ hd h1β, linkCap_mul_mul_log_two hγ hd hβ_pos] at hd_log
  rw [cStar_mul_log_two, rhsP4f_def, symmEll2_def, symmEll3_def, add_mul, mul_assoc, mul_assoc,
    linkCap_mul_mul_log_two hγ hd h12β, linkCap_mul_mul_log_two hγ hd h1β] at hf_log
  set Ls := Real.log s
  set Lb := Real.log (β ^ a)
  set L1 := Real.log ((1 - β) ^ a)
  set L2 := Real.log ((1 - 2 * β) ^ a)
  set D1 := L1 - Lb
  set D2 := Ls - 2 * L1 + L2
  have hD1_pos : 0 < D1 := by
    have hlt : β ^ a < (1 - β) ^ a := Real.rpow_lt_rpow hβ_pos.le (by linarith) ha
    have hlog : Lb < L1 := Real.log_lt_log (Real.rpow_pos_of_pos hβ_pos a) hlt
    linarith
  have hD2_pos : 0 < D2 := by
    have hpos1 : 0 < Real.log (s * (1 - 2 * β) ^ a) :=
      Real.log_pos (one_lt_mul_one_sub_two_rpow ha hsnr hβ_third)
    rw [Real.log_mul hs.ne' (Real.rpow_pos_of_pos h12β a).ne'] at hpos1
    have hneg1 : L1 < 0 :=
      Real.log_neg (Real.rpow_pos_of_pos h1β a) (Real.rpow_lt_one h1β.le (by linarith) ha)
    linarith
  have hA : lam₂ * D1 ≤ -(Ls + Lb) := by linarith
  have hB : Ls + L2 ≤ lam₂ * D2 := by linarith
  have hcross1 : D1 * (Ls + L2) ≤ D1 * (lam₂ * D2) :=
    mul_le_mul_of_nonneg_left hB hD1_pos.le
  have hcross2 : (lam₂ * D1) * D2 ≤ -(Ls + Lb) * D2 :=
    mul_le_mul_of_nonneg_right hA hD2_pos.le
  have hf_eq : fAux s a β = -(Ls + Lb) * D2 - D1 * (Ls + L2) := by
    rw [fAux_def,
      Real.log_mul hs.ne' (Real.rpow_pos_of_pos hβ_pos a).ne',
      Real.log_mul hs.ne' (Real.rpow_pos_of_pos h12β a).ne',
      Real.log_mul hs.ne' (Real.rpow_pos_of_pos h1β a).ne',
      Real.log_rpow h1β]
    dsimp only [D1, D2, Ls, Lb, L1, L2]
    rw [Real.log_rpow h1β]
    ring
  have hf_nonneg : 0 ≤ fAux s a β := by
    rw [hf_eq]
    nlinarith
  have hf_neg : fAux s a β < 0 := fAux_neg ha hsnr hβ_pos hβ_le_s
  linarith

/-- Uniform Category 2 strict upper bound: for `3 ^ a < γ / d ^ a` and `0 < β ≤ d / γ ^ (1 / a)`,
the optimal value of LP P4 is strictly less than `cStar γ a d`. -/
theorem category2_approxCapP4_lt_cStar {d a γ β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hsnr : 3 ^ a < γ / d ^ a)
    (hβ_pos : 0 < β) (hβ_le : β ≤ d / γ ^ (1 / a)) :
    approxCapP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β) < cStar γ a d := by
  let ℓ₁ := symmEll1 γ a d β
  let ℓ₂ := symmEll2 γ a d β
  let ℓ₃ := symmEll3 γ a d β
  let h : ℝ → ℝ := fun lam₂ => min (rhsP4d ℓ₁ ℓ₂ lam₂) (rhsP4f ℓ₂ ℓ₃ lam₂)
  have hcont : Continuous h := by
    simp only [h, rhsP4d_def, rhsP4f_def]
    fun_prop
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨lamStar, hlamStar, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hbound : approxCapP4 ℓ₁ ℓ₂ ℓ₃ ≤ h lamStar := by
    rw [approxCapP4_def]
    apply csSup_le (exists_isFeasibleP4 ℓ₁ ℓ₂ ℓ₃)
    rintro α ⟨lam₁, lam₂, lam₃, hfeas⟩
    rw [isFeasibleP4_iff] at hfeas
    rcases hfeas with ⟨hsum1, -, hlam1, hlam2, -, hαd, hαf, -⟩
    have hmem : lam₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam2, by linarith⟩
    exact le_trans (le_min hαd hαf) (hmax hmem)
  have hlt : h lamStar < cStar γ a d :=
    lemma3_third_range lamStar hd ha hγ hsnr hβ_pos hβ_le
  exact lt_of_le_of_lt hbound hlt

/-- Combined strict upper bound for LP P4 across all interior symmetric placements
`0 < β < 1 / 2` under `3 ^ a < γ / d ^ a`. -/
theorem approxCapP4_lt_cStar {d a γ β : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hsnr : 3 ^ a < γ / d ^ a)
    (hβ_pos : 0 < β) (hβ_hi : β < 1 / 2) :
    approxCapP4 (symmEll1 γ a d β) (symmEll2 γ a d β) (symmEll3 γ a d β) < cStar γ a d := by
  by_cases h : β ≤ d / γ ^ (1 / a)
  · exact category2_approxCapP4_lt_cStar hd ha hγ hsnr hβ_pos h
  · exact category1_approxCapP4_lt_cStar hd ha hγ (lt_of_not_ge h) hβ_hi

end Papers.arxiv_2102_01174
