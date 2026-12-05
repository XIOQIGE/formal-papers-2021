module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagnachew Jenber, Mollalign Haile, "Type of
   Leibniz Rule on Riemann-Liouville Variable-Order Fractional Integral and Derivative
   Operator", arXiv:2101.07644 (v1), https://arxiv.org/abs/2101.07644. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07644.Definitions

/-!
# Sound Variable-Order Chebyshev, Polarization, and Squared Mean-Difference Identities

Formalizes the three mathematically sound integral identities from Section 3 of
Jenber and Haile (`arXiv:2101.07644v1`):
1. The bivariate Chebyshev covariance identity (Theorem 1, Eq. (3)).
2. The polarization identity for the Chebyshev covariance double integral (Theorem 4, Eq. (20)).
3. The squared mean-difference scalar identity (Corollary 8, Eq. (24)), proved directly via
   linearity of the variable-order Riemann–Liouville integral rather than the source's invalid
   invocation of Eq. (9).

## Main declarations

- `Papers.arxiv_2101_07644.theorem1_chebyshev_identity`,
  `Papers.arxiv_2101_07644.theorem1_chebyshev_identity_of_continuousOn`: bivariate Chebyshev
  covariance identity for variable-order Riemann–Liouville integrals.
- `Papers.arxiv_2101_07644.theorem4_polarization_identity`,
  `Papers.arxiv_2101_07644.theorem4_polarization_identity_of_continuousOn`: polarization
  expansion of the Chebyshev double integral.
- `Papers.arxiv_2101_07644.corollary8_squared_mean_diff_identity`,
  `Papers.arxiv_2101_07644.corollary8_squared_mean_diff_identity_of_continuousOn`: unconditional
  squared mean-difference identity.

## Source correspondence

* `main.tex` (`arXiv:2101.07644v1`):
  - Theorem 1 (Eq. (3), `main.tex:309-388`):
    `Papers.arxiv_2101_07644.theorem1_chebyshev_identity`,
    `Papers.arxiv_2101_07644.theorem1_chebyshev_identity_of_continuousOn`.
  - Theorem 4 (Eq. (20), `main.tex:704-771`):
    `Papers.arxiv_2101_07644.theorem4_polarization_identity`,
    `Papers.arxiv_2101_07644.theorem4_polarization_identity_of_continuousOn`.
  - Corollary 8 (Eq. (24), `main.tex:773-788`):
    `Papers.arxiv_2101_07644.corollary8_squared_mean_diff_identity`,
    `Papers.arxiv_2101_07644.corollary8_squared_mean_diff_identity_of_continuousOn`.

## Formalization notes

In Eqs. (3) (`main.tex:317`), (20) (`main.tex:711`), and (24)
(`main.tex:778`), the source writes `(f(t)-f(s))(g(t)-g(s))` inside the iterated integral, where
the inner `t` and outer `s` denote the dummy integration variables `(x, y)` (as made explicit in
`main.tex:333,354`). Corollary 8 (Eq. (24)) is stated identically and holds unconditionally
by linearity and field algebra, though its proof in `main.tex:787` invokes the refuted Product
Rule Type-IV (Eq. (9)). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2101_07644

private lemma inner_chebyshev_eval {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → ℝ}
    (h1 : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
    (hf : VariableOrderRLIntegrable α a f t) (hg : VariableOrderRLIntegrable α a g t)
    (hfg : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t) (y : ℝ) :
    variableOrderRLIntegral α a (fun x ↦ (f x - f y) * (g x - g y)) t =
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t -
        f y * variableOrderRLIntegral α a g t -
        g y * variableOrderRLIntegral α a f t +
        (f y * g y) * variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t := by
  have heq : (fun x ↦ (f x - f y) * (g x - g y)) =
      (fun x ↦ f x * g x) - (fun x ↦ f y * g x) - (fun x ↦ g y * f x) +
        fun _ ↦ f y * g y := by
    ext x
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hfy : VariableOrderRLIntegrable α a (fun x ↦ f y * g x) t := by
    simpa [smul_eq_mul] using hg.smul (f y)
  have hgy : VariableOrderRLIntegrable α a (fun x ↦ g y * f x) t := by
    simpa [smul_eq_mul] using hf.smul (g y)
  have hfgy : VariableOrderRLIntegrable α a (fun _ ↦ f y * g y) t := by
    simpa [smul_eq_mul] using h1.smul (f y * g y)
  rw [heq, variableOrderRLIntegral_add ((hfg.sub hfy).sub hgy) hfgy,
    variableOrderRLIntegral_sub (hfg.sub hfy) hgy, variableOrderRLIntegral_sub hfg hfy,
    variableOrderRLIntegral_const_mul, variableOrderRLIntegral_const_mul]
  have hconst : variableOrderRLIntegral α a (fun _ ↦ f y * g y) t =
      (f y * g y) * variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t := by
    simpa [mul_one] using variableOrderRLIntegral_const_mul α a (f y * g y) (fun _ ↦ (1 : ℝ)) t
  rw [hconst]

/-! ### 1. Theorem 1 (`\label{4.4}`, Equation `\label{4.3}`): Chebyshev Covariance Identity -/

/-- Bivariate Chebyshev covariance identity for left-sided variable-order Riemann–Liouville
fractional integrals (`\label{4.4}`, equation `\label{4.3}`):
$${}_a^{RL} I_t^\alpha (fg)(t)\,{}_c^{RL} I_s^\beta(1)
  + {}_a^{RL} I_t^\alpha(1)\,{}_c^{RL} I_s^\beta (fg)(s)
= {}_c^{RL} I_s^\beta \bigl({}_a^{RL} I_t^\alpha ((f(\cdot)-f(\cdot'))(g(\cdot)-g(\cdot')))(t)\bigr)
  + {}_a^{RL} I_t^\alpha g(t)\,{}_c^{RL} I_s^\beta f(s)
  + {}_a^{RL} I_t^\alpha f(t)\,{}_c^{RL} I_s^\beta g(s).$$ -/
theorem theorem1_chebyshev_identity {α β : ℝ → ℝ → ℝ} {a c t s : ℝ} {f g : ℝ → ℝ}
    (h1α : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
    (hfα : VariableOrderRLIntegrable α a f t) (hgα : VariableOrderRLIntegrable α a g t)
    (hfgα : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t)
    (h1β : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) s)
    (hfβ : VariableOrderRLIntegrable β c f s) (hgβ : VariableOrderRLIntegrable β c g s)
    (hfgβ : VariableOrderRLIntegrable β c (fun y ↦ f y * g y) s) :
    variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
        variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
      variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
        variableOrderRLIntegral β c (fun y ↦ f y * g y) s =
      variableOrderRLIntegral β c
        (fun y ↦ variableOrderRLIntegral α a (fun x ↦ (f x - f y) * (g x - g y)) t) s +
      variableOrderRLIntegral α a g t * variableOrderRLIntegral β c f s +
      variableOrderRLIntegral α a f t * variableOrderRLIntegral β c g s := by
  set I1 := variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t
  set If := variableOrderRLIntegral α a f t
  set Ig := variableOrderRLIntegral α a g t
  set Ifg := variableOrderRLIntegral α a (fun x ↦ f x * g x) t
  have hcongr : variableOrderRLIntegral β c
      (fun y ↦ variableOrderRLIntegral α a (fun x ↦ (f x - f y) * (g x - g y)) t) s =
      variableOrderRLIntegral β c
        ((fun _ ↦ Ifg) - (fun y ↦ Ig * f y) - (fun y ↦ If * g y) +
          fun y ↦ I1 * (f y * g y)) s := by
    refine variableOrderRLIntegral_congr fun y _ ↦ ?_
    rw [inner_chebyshev_eval h1α hfα hgα hfgα y]
    dsimp only [Pi.add_apply, Pi.sub_apply, I1, If, Ig, Ifg]
    ring
  have hc1 : VariableOrderRLIntegrable β c (fun _ ↦ Ifg) s := by
    simpa [smul_eq_mul] using h1β.smul Ifg
  have hcf : VariableOrderRLIntegrable β c (fun y ↦ Ig * f y) s := by
    simpa [smul_eq_mul] using hfβ.smul Ig
  have hcg : VariableOrderRLIntegrable β c (fun y ↦ If * g y) s := by
    simpa [smul_eq_mul] using hgβ.smul If
  have hcfg : VariableOrderRLIntegrable β c (fun y ↦ I1 * (f y * g y)) s := by
    simpa [smul_eq_mul] using hfgβ.smul I1
  rw [hcongr, variableOrderRLIntegral_add ((hc1.sub hcf).sub hcg) hcfg,
    variableOrderRLIntegral_sub (hc1.sub hcf) hcg, variableOrderRLIntegral_sub hc1 hcf,
    variableOrderRLIntegral_const_mul, variableOrderRLIntegral_const_mul,
    variableOrderRLIntegral_const_mul]
  have hcIfg : variableOrderRLIntegral β c (fun _ ↦ Ifg) s =
      Ifg * variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s := by
    simpa [mul_one, mul_comm] using
      variableOrderRLIntegral_const_mul β c Ifg (fun _ ↦ (1 : ℝ)) s
  rw [hcIfg]
  ring

/-- Continuity-hypothesis version of `theorem1_chebyshev_identity`. -/
theorem theorem1_chebyshev_identity_of_continuousOn {α β : ℝ → ℝ → ℝ} {a c t s : ℝ} {f g : ℝ → ℝ}
    (hα_cont : ContinuousOn (fun x ↦ α t x) (Icc a t))
    (hα_pos : ∀ x ∈ Icc a t, 0 < α t x)
    (hβ_cont : ContinuousOn (fun y ↦ β s y) (Icc c s))
    (hβ_pos : ∀ y ∈ Icc c s, 0 < β s y)
    (hf_at : ContinuousOn f (Icc a t)) (hg_at : ContinuousOn g (Icc a t))
    (hf_cs : ContinuousOn f (Icc c s)) (hg_cs : ContinuousOn g (Icc c s)) :
    variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
        variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
      variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
        variableOrderRLIntegral β c (fun y ↦ f y * g y) s =
      variableOrderRLIntegral β c
        (fun y ↦ variableOrderRLIntegral α a (fun x ↦ (f x - f y) * (g x - g y)) t) s +
      variableOrderRLIntegral α a g t * variableOrderRLIntegral β c f s +
      variableOrderRLIntegral α a f t * variableOrderRLIntegral β c g s :=
  theorem1_chebyshev_identity
    (ContinuousOn.variableOrderRLIntegrable continuousOn_const hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable hf_at hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable hg_at hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable (hf_at.mul hg_at) hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable continuousOn_const hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable hf_cs hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable hg_cs hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable (hf_cs.mul hg_cs) hβ_cont hβ_pos)

/-! ### 2. Theorem 4 (`\label{4.19}`, Equation `\label{4.23}`): Polarization Identity -/

/-- Polarization identity for the bivariate Chebyshev double integral (`\label{4.19}`, equation
`\label{4.23}`):
$${}_c^{RL} I_s^\beta \bigl({}_a^{RL} I_t^\alpha ((f(\cdot)-f(\cdot'))(g(\cdot)-g(\cdot')))(t)\bigr)
= {}_a^{RL} I_t^\alpha (fg)(t)\,{}_c^{RL} I_s^\beta(1)
  + {}_a^{RL} I_t^\alpha(1)\,{}_c^{RL} I_s^\beta (fg)(s)
  + \frac{1}{2}\Bigl[{}_a^{RL} I_t^\alpha(f - g)(t)\,{}_c^{RL} I_s^\beta(f - g)(s)
    - {}_a^{RL} I_t^\alpha(f + g)(t)\,{}_c^{RL} I_s^\beta(f + g)(s)\Bigr].$$ -/
theorem theorem4_polarization_identity {α β : ℝ → ℝ → ℝ} {a c t s : ℝ} {f g : ℝ → ℝ}
    (h1α : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
    (hfα : VariableOrderRLIntegrable α a f t) (hgα : VariableOrderRLIntegrable α a g t)
    (hfgα : VariableOrderRLIntegrable α a (fun x ↦ f x * g x) t)
    (h1β : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) s)
    (hfβ : VariableOrderRLIntegrable β c f s) (hgβ : VariableOrderRLIntegrable β c g s)
    (hfgβ : VariableOrderRLIntegrable β c (fun y ↦ f y * g y) s) :
    variableOrderRLIntegral β c
        (fun y ↦ variableOrderRLIntegral α a (fun x ↦ (f x - f y) * (g x - g y)) t) s =
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β c (fun y ↦ f y * g y) s +
        (1 / 2 : ℝ) *
          (variableOrderRLIntegral α a (f - g) t * variableOrderRLIntegral β c (f - g) s -
            variableOrderRLIntegral α a (f + g) t * variableOrderRLIntegral β c (f + g) s) := by
  have h1 := theorem1_chebyshev_identity h1α hfα hgα hfgα h1β hfβ hgβ hfgβ
  rw [variableOrderRLIntegral_sub hfα hgα, variableOrderRLIntegral_sub hfβ hgβ,
    variableOrderRLIntegral_add hfα hgα, variableOrderRLIntegral_add hfβ hgβ]
  linarith

/-- Continuity-hypothesis version of `theorem4_polarization_identity`. -/
theorem theorem4_polarization_identity_of_continuousOn {α β : ℝ → ℝ → ℝ} {a c t s : ℝ}
    {f g : ℝ → ℝ}
    (hα_cont : ContinuousOn (fun x ↦ α t x) (Icc a t))
    (hα_pos : ∀ x ∈ Icc a t, 0 < α t x)
    (hβ_cont : ContinuousOn (fun y ↦ β s y) (Icc c s))
    (hβ_pos : ∀ y ∈ Icc c s, 0 < β s y)
    (hf_at : ContinuousOn f (Icc a t)) (hg_at : ContinuousOn g (Icc a t))
    (hf_cs : ContinuousOn f (Icc c s)) (hg_cs : ContinuousOn g (Icc c s)) :
    variableOrderRLIntegral β c
        (fun y ↦ variableOrderRLIntegral α a (fun x ↦ (f x - f y) * (g x - g y)) t) s =
      variableOrderRLIntegral α a (fun x ↦ f x * g x) t *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          variableOrderRLIntegral β c (fun y ↦ f y * g y) s +
        (1 / 2 : ℝ) *
          (variableOrderRLIntegral α a (f - g) t * variableOrderRLIntegral β c (f - g) s -
            variableOrderRLIntegral α a (f + g) t * variableOrderRLIntegral β c (f + g) s) :=
  theorem4_polarization_identity
    (ContinuousOn.variableOrderRLIntegrable continuousOn_const hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable hf_at hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable hg_at hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable (hf_at.mul hg_at) hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable continuousOn_const hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable hf_cs hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable hg_cs hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable (hf_cs.mul hg_cs) hβ_cont hβ_pos)

/-! ### 3. Corollary 8 (`\label{4.24}`): Squared Mean-Difference Identity -/

/-- Squared mean-difference identity (`\label{4.24}`), proved directly via linearity of the
variable-order fractional integral and elementary field algebra (without using the refuted
Product Rule Type-IV `\label{4.11}` invoked in `main.tex:787`). -/
theorem corollary8_squared_mean_diff_identity {α β : ℝ → ℝ → ℝ} {a c t s : ℝ} {f : ℝ → ℝ}
    (h1α : VariableOrderRLIntegrable α a (fun _ ↦ (1 : ℝ)) t)
    (hfα : VariableOrderRLIntegrable α a f t)
    (h1β : VariableOrderRLIntegrable β c (fun _ ↦ (1 : ℝ)) s)
    (hfβ : VariableOrderRLIntegrable β c f s)
    (hA : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0)
    (hB : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s ≠ 0) :
    (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
        (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ *
        (variableOrderRLIntegral β c
          (fun y ↦ variableOrderRLIntegral α a (fun x ↦ f x - f y) t) s) ^ 2 =
      (variableOrderRLIntegral α a f t) ^ 2 *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          (variableOrderRLIntegral β c f s) ^ 2 *
          (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ -
        2 * variableOrderRLIntegral α a f t * variableOrderRLIntegral β c f s := by
  set I1 := variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t
  set If := variableOrderRLIntegral α a f t
  have hinner (y : ℝ) : variableOrderRLIntegral α a (fun x ↦ f x - f y) t = If - f y * I1 := by
    have hfy : VariableOrderRLIntegrable α a (fun _ ↦ f y) t := by
      simpa [smul_eq_mul] using h1α.smul (f y)
    have hsub : (fun x ↦ f x - f y) = f - fun _ ↦ f y := rfl
    rw [hsub, variableOrderRLIntegral_sub hfα hfy]
    have hc : variableOrderRLIntegral α a (fun _ ↦ f y) t = f y * I1 := by
      simpa [mul_one] using variableOrderRLIntegral_const_mul α a (f y) (fun _ ↦ (1 : ℝ)) t
    rw [hc]
  have houter : variableOrderRLIntegral β c
      (fun y ↦ variableOrderRLIntegral α a (fun x ↦ f x - f y) t) s =
      If * variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s -
        I1 * variableOrderRLIntegral β c f s := by
    have hcongr : variableOrderRLIntegral β c
        (fun y ↦ variableOrderRLIntegral α a (fun x ↦ f x - f y) t) s =
        variableOrderRLIntegral β c ((fun _ ↦ If) - fun y ↦ I1 * f y) s := by
      refine variableOrderRLIntegral_congr fun y _ ↦ ?_
      rw [hinner y]
      dsimp only [Pi.sub_apply]
      ring
    have hcIf : VariableOrderRLIntegrable β c (fun _ ↦ If) s := by
      simpa [smul_eq_mul] using h1β.smul If
    have hcI1 : VariableOrderRLIntegrable β c (fun y ↦ I1 * f y) s := by
      simpa [smul_eq_mul] using hfβ.smul I1
    rw [hcongr, variableOrderRLIntegral_sub hcIf hcI1, variableOrderRLIntegral_const_mul]
    have hc : variableOrderRLIntegral β c (fun _ ↦ If) s =
        If * variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s := by
      simpa [mul_one] using variableOrderRLIntegral_const_mul β c If (fun _ ↦ (1 : ℝ)) s
    rw [hc]
  rw [houter]
  change I1⁻¹ * (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ *
      (If * variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s -
        I1 * variableOrderRLIntegral β c f s) ^ 2 =
    If ^ 2 * I1⁻¹ * variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
      I1 * (variableOrderRLIntegral β c f s) ^ 2 *
        (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ -
      2 * If * variableOrderRLIntegral β c f s
  field_simp [hA, hB]
  ring

/-- Continuity-hypothesis version of `corollary8_squared_mean_diff_identity`, automatically
discharging nonvanishing of the unit integrals from $a < t$, $c < s$, and positivity of
$\alpha, \beta$. -/
theorem corollary8_squared_mean_diff_identity_of_continuousOn {α β : ℝ → ℝ → ℝ} {a c t s : ℝ}
    {f : ℝ → ℝ} (hat : a < t) (hcs : c < s)
    (hα_cont : ContinuousOn (fun x ↦ α t x) (Icc a t))
    (hα_pos : ∀ x ∈ Icc a t, 0 < α t x)
    (hβ_cont : ContinuousOn (fun y ↦ β s y) (Icc c s))
    (hβ_pos : ∀ y ∈ Icc c s, 0 < β s y)
    (hf_at : ContinuousOn f (Icc a t)) (hf_cs : ContinuousOn f (Icc c s)) :
    (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
        (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ *
        (variableOrderRLIntegral β c
          (fun y ↦ variableOrderRLIntegral α a (fun x ↦ f x - f y) t) s) ^ 2 =
      (variableOrderRLIntegral α a f t) ^ 2 *
          (variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t)⁻¹ *
          variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s +
        variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t *
          (variableOrderRLIntegral β c f s) ^ 2 *
          (variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s)⁻¹ -
        2 * variableOrderRLIntegral α a f t * variableOrderRLIntegral β c f s := by
  have hA : variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ≠ 0 :=
    (variableOrderRLIntegral_pos_of_pos hat hα_cont hα_pos continuousOn_const
      fun _ _ ↦ zero_lt_one).ne'
  have hB : variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s ≠ 0 :=
    (variableOrderRLIntegral_pos_of_pos hcs hβ_cont hβ_pos continuousOn_const
      fun _ _ ↦ zero_lt_one).ne'
  exact corollary8_squared_mean_diff_identity
    (ContinuousOn.variableOrderRLIntegrable continuousOn_const hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable hf_at hα_cont hα_pos)
    (ContinuousOn.variableOrderRLIntegrable continuousOn_const hβ_cont hβ_pos)
    (ContinuousOn.variableOrderRLIntegrable hf_cs hβ_cont hβ_pos) hA hB

end Papers.arxiv_2101_07644
