module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_10873.Valuation

/-!
# The Choquet Integral, Change of Variables, and Scott-Continuity

This module formalizes the Choquet-type integral of lower semi-continuous and Scott-continuous
functions taking values in the unit interval $[0, 1]$ against subprobability valuations, as defined
in Section 1 and used throughout Section 2 of Xiaodong Jia, Michael Mislove, and Vladimir
Zamdzhiev, *The Central Valuations Monad* (`arXiv:2111.10873v1`):

$$\int_{x \in X} h(x)\, d\nu \defeq \int_0^1 \nu(h^{-1}(t, 1])\, dt.$$

We prove:
- Basic properties of `choquetIntegral` and `dcpoIntegral`: bounds in $[0, 1]$, monotonicity in both
  the valuation $\nu$ and the integrand $h$, evaluation on the zero function, open-set scaled
  indicator functions, and Dirac/unit valuations ($\int h\, d\delta_x = h(x)$).
- The change-of-variable formula for push-forward valuations (`choquetIntegral_pushforward`,
  `dcpoIntegral_pushforwardToDcpo`, `dcpoIntegral_map`; Section 2, Theorem 4, lines 214–217):
  $$\int_{x \in D} g(x)\, d(f_*(\nu)) = \int_{x \in X} g(f(x))\, d\nu.$$
- Lower and upper Riemann sum approximation of $\int_0^1 \varphi(t)\, dt$ for antitone functions
  $\varphi : \mathbb{R} \to [0, 1]$, establishing Scott-continuity of the Choquet integral in both
  the valuation argument $\nu$ (`scottContinuous_choquetIntegral_left`,
  `scottContinuous_dcpoIntegral_left`) and the integrand argument $h$
  (`isLUB_choquetIntegral_of_directed`, `isLUB_dcpoIntegral_of_directed`,
  `scottContinuous_dcpoIntegral_fst`, `scottContinuous_dcpoIntegral_snd`).

## Main declarations

- `Papers.arxiv_2111_10873.upperLevelOpen`: the open upper level set $h^{-1}(t, 1]$ of
  `h : X → unitInterval` at threshold `t : ℝ`.
- `Papers.arxiv_2111_10873.choquetIntegral`, `Papers.arxiv_2111_10873.dcpoIntegral`: the
  Choquet integral $\int_{x \in X} h(x)\, d\nu \in [0, 1]$ on topological spaces and dcpos.
- `Papers.arxiv_2111_10873.choquetIntegral_dirac`,
  `Papers.arxiv_2111_10873.dcpoIntegral_unit`: $\int h\, d\delta_x = h(x)$.
- `Papers.arxiv_2111_10873.choquetIntegral_pushforward`,
  `Papers.arxiv_2111_10873.dcpoIntegral_pushforwardToDcpo`: change-of-variable formula for
  push-forward valuations.
- `Papers.arxiv_2111_10873.scottContinuous_choquetIntegral_left`,
  `Papers.arxiv_2111_10873.isLUB_choquetIntegral_of_directed`,
  `Papers.arxiv_2111_10873.scottContinuous_dcpoIntegral_fst`,
  `Papers.arxiv_2111_10873.scottContinuous_dcpoIntegral_snd`: Scott-continuity of the Choquet
  integral in the valuation, integrand, and parameter arguments.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 1, lines 123–125: Choquet integral $\int_{x \in X} h\, d\nu = \int_0^1
    \nu(h^{-1}(t, 1])\, dt$ for Scott-continuous and lower semi-continuous functions.
  - Section 2, Theorem 4, lines 211–217: Scott-continuity of parameter-dependent Choquet integrals
    and the change-of-variable formula $\int_{x \in D} g(x)\, d(f_*(\nu)) = \int_{x \in X}
    g(f(x))\, d\nu$.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

/-! ### Open Upper Level Sets $h^{-1}(t, 1]$ -/

section UpperLevelOpen

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The open upper level set $h^{-1}(t, 1]$ of `h : X → unitInterval` at threshold `t : ℝ`,
defined as `⟨interior {x : X | t < (h x : ℝ)}, isOpen_interior⟩` so that it is always an element
of `Opens X` and coincides with `{x : X | t < (h x : ℝ)}` whenever `h` is lower semi-continuous. -/
def upperLevelOpen (h : X → I) (t : ℝ) : Opens X :=
  ⟨interior {x : X | t < (h x : ℝ)}, isOpen_interior⟩

/-- Unfolding equation for the underlying set of `upperLevelOpen h t`. -/
theorem coe_upperLevelOpen (h : X → I) (t : ℝ) :
    (upperLevelOpen h t : Set X) = interior {x : X | t < (h x : ℝ)} :=
  rfl

/-- When `h : X → unitInterval` is lower semi-continuous, `upperLevelOpen h t` has underlying set
`{x : X | t < (h x : ℝ)}`. -/
@[simp]
theorem coe_upperLevelOpen_of_lowerSemicontinuous {h : X → I} (hh : LowerSemicontinuous h)
    (t : ℝ) :
    (upperLevelOpen h t : Set X) = {x : X | t < (h x : ℝ)} :=
  (isOpen_gt_real_of_lowerSemicontinuous hh t).interior_eq

/-- When `h : X → unitInterval` is lower semi-continuous, `x ∈ upperLevelOpen h t ↔ t < (h x : ℝ)`.
-/
@[simp]
theorem mem_upperLevelOpen_iff_of_lowerSemicontinuous {h : X → I} (hh : LowerSemicontinuous h)
    {t : ℝ} {x : X} :
    x ∈ upperLevelOpen h t ↔ t < (h x : ℝ) := by
  change x ∈ (upperLevelOpen h t : Set X) ↔ t < (h x : ℝ)
  rw [coe_upperLevelOpen_of_lowerSemicontinuous hh]
  rfl

/-- `upperLevelOpen h` is antitone in the threshold `t : ℝ`. -/
theorem antitone_upperLevelOpen (h : X → I) : Antitone (upperLevelOpen h) := by
  intro t₁ t₂ ht x hx
  have hsub : {y : X | t₂ < (h y : ℝ)} ⊆ {y : X | t₁ < (h y : ℝ)} :=
    fun _ hy ↦ ht.trans_lt hy
  exact interior_mono hsub hx

/-- `upperLevelOpen` is monotone in the function `h`. -/
theorem upperLevelOpen_mono {h₁ h₂ : X → I} (hle : h₁ ≤ h₂) (t : ℝ) :
    upperLevelOpen h₁ t ≤ upperLevelOpen h₂ t := by
  have hsub : {x : X | t < (h₁ x : ℝ)} ⊆ {x : X | t < (h₂ x : ℝ)} :=
    fun x hx ↦ hx.trans_le (Subtype.coe_le_coe.mpr (hle x))
  exact interior_mono hsub

/-- For `t < 0`, `upperLevelOpen h t = ⊤`. -/
theorem upperLevelOpen_of_lt_zero (h : X → I) {t : ℝ} (ht : t < 0) :
    upperLevelOpen h t = ⊤ := by
  ext x
  simp only [coe_upperLevelOpen, Opens.coe_top, mem_univ, iff_true]
  have huniv : {y : X | t < (h y : ℝ)} = Set.univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ht.trans_le (h y).2.1
  rw [huniv, interior_univ]
  trivial

/-- For `1 ≤ t`, `upperLevelOpen h t = ⊥`. -/
theorem upperLevelOpen_of_one_le (h : X → I) {t : ℝ} (ht : 1 ≤ t) :
    upperLevelOpen h t = ⊥ := by
  ext x
  simp only [coe_upperLevelOpen, Opens.coe_bot, mem_empty_iff_false, iff_false]
  have hempty : {y : X | t < (h y : ℝ)} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (h y).2.2.trans ht
  rw [hempty, interior_empty]
  exact notMem_empty x

/-- For a lower semi-continuous function `h : Y → unitInterval` and a continuous map `f : X → Y`,
`upperLevelOpen (h ∘ f) t = (upperLevelOpen h t).comap ⟨f, hf⟩`. -/
theorem upperLevelOpen_comp_of_lowerSemicontinuous {h : Y → I} (hh : LowerSemicontinuous h)
    {f : X → Y} (hf : Continuous f) (t : ℝ) :
    upperLevelOpen (h ∘ f) t = (upperLevelOpen h t).comap ⟨f, hf⟩ := by
  have hhf : LowerSemicontinuous (h ∘ f) := hh.comp hf
  ext x
  change x ∈ upperLevelOpen (h ∘ f) t ↔ x ∈ (upperLevelOpen h t).comap ⟨f, hf⟩
  rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hhf, Opens.mem_comap,
    mem_upperLevelOpen_iff_of_lowerSemicontinuous hh]
  rfl

end UpperLevelOpen

/-! ### Definition and Basic Properties of the Choquet Integral -/

section ChoquetIntegralBasic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {C D E : Type*} [Preorder C] [Preorder D] [Preorder E]

/-- Two functions agreeing on `Set.Ioo a b` (for `a ≤ b`) have the same interval integral over
`a..b` with respect to Lebesgue measure. -/
private lemma integral_eq_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : Set.EqOn f g (Set.Ioo a b)) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- For any valuation `ν` on `X` and function `h : X → unitInterval`, the survival function
`t ↦ (ν (upperLevelOpen h t) : ℝ)` is antitone on `ℝ`. -/
theorem antitone_survival (ν : Valuation X) (h : X → I) :
    Antitone (fun t : ℝ ↦ (ν (upperLevelOpen h t) : ℝ)) :=
  fun _ _ ht ↦ ν.apply_mono (antitone_upperLevelOpen h ht)

/-- The survival function `t ↦ (ν (upperLevelOpen h t) : ℝ)` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_survival (ν : Valuation X) (h : X → I) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (ν (upperLevelOpen h t) : ℝ)) volume a b :=
  (antitone_survival ν h).intervalIntegrable

/-- Real-valued Choquet integral $\int_0^1 \nu(h^{-1}(t, 1])\, dt$. -/
noncomputable def choquetIntegralReal (ν : Valuation X) (h : X → I) : ℝ :=
  ∫ t in (0 : ℝ)..1, (ν (upperLevelOpen h t) : ℝ)

/-- Non-negativity of `choquetIntegralReal ν h`. -/
theorem choquetIntegralReal_nonneg (ν : Valuation X) (h : X → I) :
    0 ≤ choquetIntegralReal ν h :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ν.apply_nonneg (upperLevelOpen h t)

/-- Upper bound `choquetIntegralReal ν h ≤ 1`. -/
theorem choquetIntegralReal_le_one (ν : Valuation X) (h : X → I) :
    choquetIntegralReal ν h ≤ 1 := by
  unfold choquetIntegralReal
  have hle :
      (∫ t in (0 : ℝ)..1, (ν (upperLevelOpen h t) : ℝ)) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_survival ν h 0 1)
      intervalIntegrable_const fun t _ ↦ ν.apply_le_one (upperLevelOpen h t)
  simpa using hle

/-- The *Choquet integral* $\int_{x \in X} h(x)\, d\nu \in [0, 1]$ of a function
`h : X → unitInterval` against a subprobability valuation `ν` on a topological space `X`, defined
by $\int_0^1 \nu(h^{-1}(t, 1])\, dt$. -/
noncomputable def choquetIntegral (ν : Valuation X) (h : X → I) : I :=
  ⟨choquetIntegralReal ν h, choquetIntegralReal_nonneg ν h, choquetIntegralReal_le_one ν h⟩

/-- Coercion of `choquetIntegral ν h` to `ℝ`. -/
@[simp]
theorem coe_choquetIntegral (ν : Valuation X) (h : X → I) :
    (choquetIntegral ν h : ℝ) = ∫ t in (0 : ℝ)..1, (ν (upperLevelOpen h t) : ℝ) :=
  rfl

/-- The *Choquet integral* $\int_{x \in D} h(x)\, d\nu \in [0, 1]$ of a function
`h : D → unitInterval` on a preorder / dcpo `D` against a valuation `ν : DcpoValuation D`. -/
noncomputable def dcpoIntegral (ν : DcpoValuation D) (h : D → I) : I :=
  choquetIntegral ν (h ∘ Topology.WithScott.ofScott)

/-- Unfolding equation for `dcpoIntegral`. -/
theorem dcpoIntegral_def (ν : DcpoValuation D) (h : D → I) :
    dcpoIntegral ν h = choquetIntegral ν (h ∘ Topology.WithScott.ofScott) :=
  rfl

/-- Coercion of `dcpoIntegral ν h` to `ℝ`. -/
@[simp]
theorem coe_dcpoIntegral (ν : DcpoValuation D) (h : D → I) :
    (dcpoIntegral ν h : ℝ) =
      ∫ t in (0 : ℝ)..1, (ν (upperLevelOpen (h ∘ Topology.WithScott.ofScott) t) : ℝ) :=
  rfl

/-- Integrating against the zero valuation `⊥` gives `0`. -/
@[simp]
theorem choquetIntegral_bot_left (h : X → I) :
    choquetIntegral (⊥ : Valuation X) h = 0 := by
  ext
  simp

/-- Integrating the zero function `0` against any valuation `ν` gives `0`. -/
@[simp]
theorem choquetIntegral_zero (ν : Valuation X) :
    choquetIntegral ν (fun _ ↦ 0) = 0 := by
  ext
  rw [coe_choquetIntegral, Set.Icc.coe_zero]
  have hcongr :
      Set.EqOn (fun t : ℝ ↦ (ν (upperLevelOpen (fun _ : X ↦ (0 : I)) t) : ℝ))
        (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have hbot : upperLevelOpen (fun _ : X ↦ (0 : I)) t = ⊥ := by
      ext x
      change x ∈ upperLevelOpen (fun _ : X ↦ (0 : I)) t ↔ x ∈ (⊥ : Opens X)
      rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous lowerSemicontinuous_const]
      simp [not_lt_of_ge ht.1.le]
    dsimp
    rw [hbot, ν.apply_bot, Set.Icc.coe_zero]
  rw [integral_eq_of_eqOn_Ioo zero_le_one hcongr]
  simp

/-- `choquetIntegral` is monotone in both the valuation `ν` and the integrand `h`. -/
theorem choquetIntegral_mono {ν₁ ν₂ : Valuation X} (hν : ν₁ ≤ ν₂) {h₁ h₂ : X → I}
    (hh : h₁ ≤ h₂) :
    choquetIntegral ν₁ h₁ ≤ choquetIntegral ν₂ h₂ := by
  rw [← Subtype.coe_le_coe, coe_choquetIntegral, coe_choquetIntegral]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_survival ν₁ h₁ 0 1) (intervalIntegrable_survival ν₂ h₂ 0 1) fun t _ ↦ ?_
  exact (Subtype.coe_le_coe.mpr (hν _)).trans (ν₂.apply_mono (upperLevelOpen_mono hh t))

/-- `dcpoIntegral` is monotone in both the valuation `ν` and the integrand `h`. -/
theorem dcpoIntegral_mono {ν₁ ν₂ : DcpoValuation D} (hν : ν₁ ≤ ν₂) {h₁ h₂ : D → I}
    (hh : h₁ ≤ h₂) :
    dcpoIntegral ν₁ h₁ ≤ dcpoIntegral ν₂ h₂ :=
  choquetIntegral_mono hν fun x ↦ hh (Topology.WithScott.ofScott x)

/-- Open-set scaled indicator function $c \cdot \mathbf{1}_U : X \to [0, 1]$ for `c : unitInterval`
and `U : Opens X`. -/
noncomputable def openIndicator (c : I) (U : Opens X) (x : X) : I := by
  classical
  exact if x ∈ U then c else 0

/-- Unfolding equation for `openIndicator`. -/
theorem openIndicator_apply (c : I) (U : Opens X) (x : X) :
    openIndicator c U x = (by classical exact if x ∈ U then c else 0) :=
  rfl

/-- `openIndicator c U x = c` when `x ∈ U`. -/
@[simp]
theorem openIndicator_of_mem (c : I) {U : Opens X} {x : X} (hx : x ∈ U) :
    openIndicator c U x = c := by
  classical
  change (if x ∈ U then c else 0) = c
  simp [hx]

/-- `openIndicator c U x = 0` when `x ∉ U`. -/
@[simp]
theorem openIndicator_of_notMem (c : I) {U : Opens X} {x : X} (hx : x ∉ U) :
    openIndicator c U x = 0 := by
  classical
  change (if x ∈ U then c else 0) = 0
  simp [hx]

/-- Evaluating `openIndicator c ⊤` at any point `x` gives `c`. -/
theorem openIndicator_top (c : I) (x : X) :
    openIndicator c (⊤ : Opens X) x = c :=
  openIndicator_of_mem c trivial

/-- `openIndicator c U` is lower semi-continuous on `X`. -/
theorem lowerSemicontinuous_openIndicator (c : I) (U : Opens X) :
    LowerSemicontinuous (openIndicator c U) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  by_cases htc : t < c
  · have heq : openIndicator c U ⁻¹' Set.Ioi t = (U : Set X) := by
      ext x
      classical
      by_cases hx : x ∈ U <;> simp [openIndicator, hx, htc]
    rw [heq]
    exact U.isOpen
  · have heq : openIndicator c U ⁻¹' Set.Ioi t = ∅ := by
      ext x
      classical
      by_cases hx : x ∈ U <;> simp [openIndicator, hx, htc]
    rw [heq]
    exact isOpen_empty

/-- The Choquet integral of the scaled indicator `openIndicator c U` is `c * ν U`. -/
theorem choquetIntegral_openIndicator (ν : Valuation X) (c : I) (U : Opens X) :
    (choquetIntegral ν (openIndicator c U) : ℝ) = (c : ℝ) * (ν U : ℝ) := by
  rw [coe_choquetIntegral]
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_survival ν (openIndicator c U) 0 (c : ℝ))
      (intervalIntegrable_survival ν (openIndicator c U) (c : ℝ) 1)).symm
  rw [hsplit]
  have h1 :
      (∫ t in (0 : ℝ)..(c : ℝ), (ν (upperLevelOpen (openIndicator c U) t) : ℝ)) =
        (c : ℝ) * (ν U : ℝ) := by
    have hcongr :
        Set.EqOn (fun t : ℝ ↦ (ν (upperLevelOpen (openIndicator c U) t) : ℝ))
          (fun _ : ℝ ↦ (ν U : ℝ)) (Set.Ioo (0 : ℝ) (c : ℝ)) := by
      intro t ht
      have hU : upperLevelOpen (openIndicator c U) t = U := by
        ext x
        change x ∈ upperLevelOpen (openIndicator c U) t ↔ x ∈ U
        rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous (lowerSemicontinuous_openIndicator c U)]
        classical
        by_cases hx : x ∈ U
        · simp [openIndicator, hx, ht.2]
        · simp [openIndicator, hx, not_lt_of_ge ht.1.le]
      dsimp
      rw [hU]
    rw [integral_eq_of_eqOn_Ioo c.2.1 hcongr]
    simp
  have h2 :
      (∫ t in (c : ℝ)..1, (ν (upperLevelOpen (openIndicator c U) t) : ℝ)) = 0 := by
    have hcongr :
        Set.EqOn (fun t : ℝ ↦ (ν (upperLevelOpen (openIndicator c U) t) : ℝ))
          (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioo (c : ℝ) 1) := by
      intro t ht
      have hbot : upperLevelOpen (openIndicator c U) t = ⊥ := by
        ext x
        change x ∈ upperLevelOpen (openIndicator c U) t ↔ x ∈ (⊥ : Opens X)
        rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous (lowerSemicontinuous_openIndicator c U)]
        classical
        by_cases hx : x ∈ U
        · simp [openIndicator, hx, not_lt_of_ge ht.1.le]
        · have ht0 : 0 ≤ t := c.2.1.trans ht.1.le
          simp [openIndicator, hx, not_lt_of_ge ht0]
      dsimp
      rw [hbot, ν.apply_bot, Set.Icc.coe_zero]
    rw [integral_eq_of_eqOn_Ioo c.2.2 hcongr]
    simp
  rw [h1, h2, add_zero]

/-- Integrating any lower semi-continuous function `h : X → unitInterval` against a Dirac valuation
`dirac x` yields `h x`. -/
@[simp]
theorem choquetIntegral_dirac {h : X → I} (hh : LowerSemicontinuous h) (x : X) :
    choquetIntegral (dirac x) h = h x := by
  ext
  rw [coe_choquetIntegral]
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_survival (dirac x) h 0 (h x : ℝ))
      (intervalIntegrable_survival (dirac x) h (h x : ℝ) 1)).symm
  rw [hsplit]
  have h1 :
      (∫ t in (0 : ℝ)..(h x : ℝ), (dirac x (upperLevelOpen h t) : ℝ)) = (h x : ℝ) := by
    have hcongr :
        Set.EqOn (fun t : ℝ ↦ (dirac x (upperLevelOpen h t) : ℝ))
          (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) (h x : ℝ)) := by
      intro t ht
      have hx : x ∈ upperLevelOpen h t :=
        (mem_upperLevelOpen_iff_of_lowerSemicontinuous hh).mpr ht.2
      dsimp
      rw [dirac_apply_of_mem hx, Set.Icc.coe_one]
    rw [integral_eq_of_eqOn_Ioo (h x).2.1 hcongr]
    simp
  have h2 :
      (∫ t in (h x : ℝ)..1, (dirac x (upperLevelOpen h t) : ℝ)) = 0 := by
    have hcongr :
        Set.EqOn (fun t : ℝ ↦ (dirac x (upperLevelOpen h t) : ℝ))
          (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioo (h x : ℝ) 1) := by
      intro t ht
      have hx : x ∉ upperLevelOpen h t := by
        rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hh]
        exact not_lt_of_ge ht.1.le
      dsimp
      rw [dirac_apply_of_notMem hx, Set.Icc.coe_zero]
    rw [integral_eq_of_eqOn_Ioo (h x).2.2 hcongr]
    simp
  rw [h1, h2, add_zero]

/-- Integrating a Scott-continuous function `h : D → unitInterval` against the unit valuation
`unit D x` yields `h x`. -/
@[simp]
theorem dcpoIntegral_unit {h : D → I} (hh : ScottContinuous h) (x : D) :
    dcpoIntegral (unit D x) h = h x :=
  choquetIntegral_dirac (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh)
    (Topology.WithScott.toScott x)

/-- **Change-of-Variable Formula** (`choquetIntegral` form): for a continuous map `f : X → Y`,
a valuation `ν` on `X`, and a lower semi-continuous function `g : Y → unitInterval`,
$$\int_{y \in Y} g(y)\, d(f_*(\nu)) = \int_{x \in X} g(f(x))\, d\nu.$$ -/
theorem choquetIntegral_pushforward {f : X → Y} (hf : Continuous f) (ν : Valuation X)
    {g : Y → I} (hg : LowerSemicontinuous g) :
    choquetIntegral (pushforward f hf ν) g = choquetIntegral ν (g ∘ f) := by
  ext
  simp only [coe_choquetIntegral, pushforward_apply]
  congr 1
  ext t
  rw [upperLevelOpen_comp_of_lowerSemicontinuous hg hf t]

/-- **Change-of-Variable Formula** (`dcpoIntegral` form, Theorem 4, line 214): for a lower
semi-continuous map `f : X → D` into a preorder / dcpo `D`, a valuation `ν` on `X`, and a
Scott-continuous function `g : D → unitInterval`,
$$\int_{x \in D} g(x)\, d(f_*(\nu)) = \int_{x \in X} g(f(x))\, d\nu.$$ -/
theorem dcpoIntegral_pushforwardToDcpo {f : X → D} (hf : IsLowerSemicontinuousToDcpo f)
    (ν : Valuation X) {g : D → I} (hg : ScottContinuous g) :
    dcpoIntegral (pushforwardToDcpo f hf ν) g = choquetIntegral ν (g ∘ f) :=
  choquetIntegral_pushforward hf ν (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hg)

/-- Change-of-variable formula for the functorial action `map g hg` on `DcpoValuation D`. -/
theorem dcpoIntegral_map {g : D → E} (hg : ScottContinuous g) (ν : DcpoValuation D)
    {h : E → I} (hh : ScottContinuous h) :
    dcpoIntegral (map g hg ν) h = dcpoIntegral ν (h ∘ g) :=
  dcpoIntegral_pushforwardToDcpo (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg) ν hh

end ChoquetIntegralBasic

/-! ### Lower Riemann Sum Approximation and Scott-Continuity of the Choquet Integral -/

section LowerRiemannAndScottContinuity

variable {X : Type*} [TopologicalSpace X]
variable {D : Type*} [Preorder D]

/-- If `a ≤ b + 1 / N` holds for every positive natural number `N`, then `a ≤ b`. -/
theorem le_of_forall_nat_le_add_inv {a b : ℝ}
    (h : ∀ N : ℕ, 0 < N → a ≤ b + 1 / (N : ℝ)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  have hle := h (N + 1) (Nat.succ_pos N)
  push_cast at hle
  linarith

/-- Lower Riemann sum $\frac{1}{N} \sum_{k=0}^{N-1} \varphi\left(\frac{k+1}{N}\right)$ of a
function $\varphi : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with $N$ equal subdivisions. -/
noncomputable def lowerRiemannSum (φ : ℝ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, φ (((k : ℝ) + 1) / (N : ℝ))

/-- Upper Riemann sum $\frac{1}{N} \sum_{k=0}^{N-1} \varphi\left(\frac{k}{N}\right)$ of a
function $\varphi : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with $N$ equal subdivisions. -/
noncomputable def upperRiemannSum (φ : ℝ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, φ ((k : ℝ) / (N : ℝ))

/-- For any antitone function $\varphi : \mathbb{R} \to \mathbb{R}$ and $N \ge 1$,
`lowerRiemannSum φ N ≤ ∫ t in (0 : ℝ)..1, φ t`. -/
theorem lowerRiemannSum_le_integral {φ : ℝ → ℝ} (hφ : Antitone φ) {N : ℕ} (hN : 0 < N) :
    lowerRiemannSum φ N ≤ ∫ t in (0 : ℝ)..1, φ t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hsum :=
    (intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (μ := volume)
      (fun k _ ↦ hφ.intervalIntegrable)).symm
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by
    dsimp [a]
    exact div_self hNpos.ne'
  rw [ha0, haN] at hsum
  rw [hsum, lowerRiemannSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : a k ≤ a (k + 1) := by
    dsimp [a]
    rw [div_le_div_iff_of_pos_right hNpos]
    push_cast
    linarith
  have hstep :
      (∫ _ in a k..a (k + 1), φ (((k : ℝ) + 1) / (N : ℝ))) ≤
        ∫ t in a k..a (k + 1), φ t := by
    refine intervalIntegral.integral_mono_on hk_le intervalIntegrable_const hφ.intervalIntegrable
      fun t ht ↦ ?_
    have htle : t ≤ ((k : ℝ) + 1) / (N : ℝ) := by
      simpa [a] using ht.2
    exact hφ htle
  have hconst :
      (∫ _ in a k..a (k + 1), φ (((k : ℝ) + 1) / (N : ℝ))) =
        (1 / (N : ℝ)) * φ (((k : ℝ) + 1) / (N : ℝ)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, a]
    push_cast
    ring
  rwa [hconst] at hstep

/-- For any antitone function $\varphi : \mathbb{R} \to \mathbb{R}$ and $N \ge 1$,
`∫ t in (0 : ℝ)..1, φ t ≤ upperRiemannSum φ N`. -/
theorem integral_le_upperRiemannSum {φ : ℝ → ℝ} (hφ : Antitone φ) {N : ℕ} (hN : 0 < N) :
    (∫ t in (0 : ℝ)..1, φ t) ≤ upperRiemannSum φ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hsum :=
    (intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (μ := volume)
      (fun k _ ↦ hφ.intervalIntegrable)).symm
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by
    dsimp [a]
    exact div_self hNpos.ne'
  rw [ha0, haN] at hsum
  rw [hsum, upperRiemannSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : a k ≤ a (k + 1) := by
    dsimp [a]
    rw [div_le_div_iff_of_pos_right hNpos]
    push_cast
    linarith
  have hstep :
      (∫ t in a k..a (k + 1), φ t) ≤
        ∫ _ in a k..a (k + 1), φ ((k : ℝ) / (N : ℝ)) := by
    refine intervalIntegral.integral_mono_on hk_le hφ.intervalIntegrable intervalIntegrable_const
      fun t ht ↦ hφ ht.1
  have hconst :
      (∫ _ in a k..a (k + 1), φ ((k : ℝ) / (N : ℝ))) =
        (1 / (N : ℝ)) * φ ((k : ℝ) / (N : ℝ)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, a]
    push_cast
    ring
  rwa [hconst] at hstep

/-- Telescoping difference between upper and lower Riemann sums:
`upperRiemannSum φ N - lowerRiemannSum φ N = (φ 0 - φ 1) / N`. -/
theorem upperRiemannSum_sub_lowerRiemannSum (φ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    upperRiemannSum φ N - lowerRiemannSum φ N = (φ 0 - φ 1) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let g : ℕ → ℝ := fun k ↦ φ ((k : ℝ) / (N : ℝ))
  have htel : ∑ k ∈ Finset.range N, (g k - g (k + 1)) = g 0 - g N :=
    Finset.sum_range_sub' g N
  have hg0 : g 0 = φ 0 := by simp [g]
  have hgN : g N = φ 1 := by
    dsimp [g]
    rw [div_self hNpos.ne']
  have hsum :
      (∑ k ∈ Finset.range N, φ ((k : ℝ) / (N : ℝ))) -
        (∑ k ∈ Finset.range N, φ (((k : ℝ) + 1) / (N : ℝ))) = φ 0 - φ 1 := by
    rw [← Finset.sum_sub_distrib, ← hg0, ← hgN, ← htel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]
    push_cast
    rfl
  calc upperRiemannSum φ N - lowerRiemannSum φ N
      = (1 / (N : ℝ)) *
          ((∑ k ∈ Finset.range N, φ ((k : ℝ) / (N : ℝ))) -
            (∑ k ∈ Finset.range N, φ (((k : ℝ) + 1) / (N : ℝ)))) := by
        unfold upperRiemannSum lowerRiemannSum
        ring
    _ = (1 / (N : ℝ)) * (φ 0 - φ 1) := by rw [hsum]
    _ = (φ 0 - φ 1) / (N : ℝ) := by ring

/-- For any antitone function $\varphi : \mathbb{R} \to \mathbb{R}$ with $0 \le \varphi(1)$ and
$\varphi(0) \le 1$, and any $N \ge 1$,
`∫ t in (0 : ℝ)..1, φ t ≤ lowerRiemannSum φ N + 1 / N`. -/
theorem integral_le_lowerRiemannSum_add {φ : ℝ → ℝ} (hφ : Antitone φ) (h0 : φ 0 ≤ 1)
    (h1 : 0 ≤ φ 1) {N : ℕ} (hN : 0 < N) :
    (∫ t in (0 : ℝ)..1, φ t) ≤ lowerRiemannSum φ N + 1 / (N : ℝ) := by
  have hup := integral_le_upperRiemannSum hφ hN
  have hdiff := upperRiemannSum_sub_lowerRiemannSum φ hN
  have hbound : (φ 0 - φ 1) / (N : ℝ) ≤ 1 / (N : ℝ) := by
    have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact div_le_div_of_nonneg_right (by linarith) hNpos
  linarith

/-- Lower Riemann sum approximation of `choquetIntegralReal ν h` at resolution `N`. -/
noncomputable def choquetLowerSum (ν : Valuation X) (h : X → I) (N : ℕ) : ℝ :=
  lowerRiemannSum (fun t : ℝ ↦ (ν (upperLevelOpen h t) : ℝ)) N

/-- Explicit formula for `choquetLowerSum ν h N`. -/
theorem choquetLowerSum_def (ν : Valuation X) (h : X → I) (N : ℕ) :
    choquetLowerSum ν h N =
      (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ) :=
  rfl

/-- Non-negativity of `choquetLowerSum ν h N`. -/
theorem choquetLowerSum_nonneg (ν : Valuation X) (h : X → I) (N : ℕ) :
    0 ≤ choquetLowerSum ν h N :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ν.apply_nonneg _)

/-- For any valuation `ν`, function `h : X → unitInterval`, and $N \ge 1$,
`choquetLowerSum ν h N ≤ choquetIntegralReal ν h`. -/
theorem choquetLowerSum_le_choquetIntegralReal (ν : Valuation X) (h : X → I) {N : ℕ}
    (hN : 0 < N) :
    choquetLowerSum ν h N ≤ choquetIntegralReal ν h :=
  lowerRiemannSum_le_integral (antitone_survival ν h) hN

/-- For any valuation `ν`, function `h : X → unitInterval`, and $N \ge 1$,
`choquetIntegralReal ν h ≤ choquetLowerSum ν h N + 1 / N`. -/
theorem choquetIntegralReal_le_choquetLowerSum_add (ν : Valuation X) (h : X → I) {N : ℕ}
    (hN : 0 < N) :
    choquetIntegralReal ν h ≤ choquetLowerSum ν h N + 1 / (N : ℝ) :=
  integral_le_lowerRiemannSum_add (antitone_survival ν h) (ν.apply_le_one _) (ν.apply_nonneg _) hN

/-- If `S` is a nonempty index set with a relation `r` such that `(S, r)` is directed,
and for each `k ∈ F` (`F : Finset ι`) the family `s ↦ f s k` is monotone with respect to `r` and
has least upper bound `a k`, then `∑ k ∈ F, a k` is the least upper bound of
`{∑ k ∈ F, f s k | s ∈ S}`. -/
theorem isLUB_finset_sum_of_directed {α ι : Type*} {S : Set α} (r : α → α → Prop)
    (hSne : S.Nonempty) (hSdir : DirectedOn r S) (F : Finset ι)
    (f : α → ι → ℝ) (hf_mono : ∀ k ∈ F, ∀ ⦃s₁ s₂ : α⦄, s₁ ∈ S → s₂ ∈ S → r s₁ s₂ → f s₁ k ≤ f s₂ k)
    (a : ι → ℝ) (ha : ∀ k ∈ F, IsLUB ((fun s : α ↦ f s k) '' S) (a k)) :
    IsLUB ((fun s : α ↦ ∑ k ∈ F, f s k) '' S) (∑ k ∈ F, a k) := by
  classical
  induction F using Finset.induction with
  | empty =>
    have himg : ((fun _ : α ↦ (0 : ℝ)) '' S) = {0} := hSne.image_const 0
    simp [himg]
  | insert i F hi ih =>
    have hai : IsLUB ((fun s : α ↦ f s i) '' S) (a i) := ha i (Finset.mem_insert_self i F)
    have haF : IsLUB ((fun s : α ↦ ∑ k ∈ F, f s k) '' S) (∑ k ∈ F, a k) :=
      ih (fun k hk ↦ hf_mono k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨s, hsS, rfl⟩
      dsimp
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact add_le_add (hai.1 ⟨s, hsS, rfl⟩) (haF.1 ⟨s, hsS, rfl⟩)
    · rw [Finset.sum_insert hi]
      have hpair : ∀ s₁ ∈ S, ∀ s₂ ∈ S, f s₁ i + ∑ k ∈ F, f s₂ k ≤ b := by
        intro s₁ hs₁ s₂ hs₂
        obtain ⟨s, hsS, h₁, h₂⟩ := hSdir s₁ hs₁ s₂ hs₂
        have hle1 : f s₁ i ≤ f s i := hf_mono i (Finset.mem_insert_self i F) hs₁ hsS h₁
        have hle2 : ∑ k ∈ F, f s₂ k ≤ ∑ k ∈ F, f s k :=
          Finset.sum_le_sum fun k hk ↦ hf_mono k (Finset.mem_insert_of_mem hk) hs₂ hsS h₂
        have hbs : f s i + ∑ k ∈ F, f s k ≤ b := by
          have hbs' : ∑ k ∈ insert i F, f s k ≤ b := hb ⟨s, hsS, rfl⟩
          rwa [Finset.sum_insert hi] at hbs'
        linarith
      have hai_le : ∀ s₂ ∈ S, a i ≤ b - ∑ k ∈ F, f s₂ k := by
        intro s₂ hs₂
        refine hai.2 ?_
        rintro _ ⟨s₁, hs₁, rfl⟩
        linarith [hpair s₁ hs₁ s₂ hs₂]
      have haF_le : ∑ k ∈ F, a k ≤ b - a i := by
        refine haF.2 ?_
        rintro _ ⟨s₂, hs₂, rfl⟩
        linarith [hai_le s₂ hs₂]
      linarith

/-- The Choquet integral `ν ↦ choquetIntegral ν h` is Scott-continuous in the valuation argument
`ν`. -/
theorem scottContinuous_choquetIntegral_left (h : X → I) :
    ScottContinuous (fun ν : Valuation X ↦ choquetIntegral ν h) := by
  intro S hSne hSdir ν hlub
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨μ, hμS, rfl⟩
    exact choquetIntegral_mono (hlub.1 hμS) le_rfl
  · rw [← Subtype.coe_le_coe]
    refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_lub :
        IsLUB
          ((fun μ : Valuation X ↦
              ∑ k ∈ Finset.range N,
                (μ (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) '' S)
          (∑ k ∈ Finset.range N,
            (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) :=
      isLUB_finset_sum_of_directed (· ≤ ·) hSne hSdir (Finset.range N)
        (fun μ k ↦ (μ (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ))
        (fun k _ _ _ _ _ hle ↦ hle _)
        (fun k ↦ (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ))
        (fun k _ ↦ Valuation.isLUB_real_apply_of_isLUB hSne hSdir hlub _)
    have hsum_le :
        (∑ k ∈ Finset.range N,
          (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) ≤ (N : ℝ) * (b : ℝ) := by
      refine hsum_lub.2 ?_
      rintro _ ⟨μ, hμS, rfl⟩
      have hμ_le : choquetLowerSum μ h N ≤ (b : ℝ) :=
        (choquetLowerSum_le_choquetIntegralReal μ h hN).trans
          (Subtype.coe_le_coe.mpr (hb ⟨μ, hμS, rfl⟩))
      unfold choquetLowerSum lowerRiemannSum at hμ_le
      have hmul := mul_le_mul_of_nonneg_left hμ_le hNpos.le
      have hcancel : (N : ℝ) * ((1 / (N : ℝ)) *
          ∑ k ∈ Finset.range N, (μ (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) =
          ∑ k ∈ Finset.range N, (μ (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    have hlow_le : choquetLowerSum ν h N ≤ (b : ℝ) := by
      unfold choquetLowerSum lowerRiemannSum
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * (b : ℝ)) = (b : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    exact (choquetIntegralReal_le_choquetLowerSum_add ν h hN).trans (by linarith)

/-- `ν ↦ dcpoIntegral ν h` is Scott-continuous in the valuation argument `ν`. -/
theorem scottContinuous_dcpoIntegral_left (h : D → I) :
    ScottContinuous (fun ν : DcpoValuation D ↦ dcpoIntegral ν h) :=
  scottContinuous_choquetIntegral_left (h ∘ Topology.WithScott.ofScott)

/-- If `{h_s | s ∈ S}` is a nonempty directed family of lower semi-continuous functions
`X → unitInterval` with pointwise least upper bound `h` (`∀ x, IsLUB ((fun s ↦ h_s x) '' S) (h x)`),
then `h` is lower semi-continuous and `choquetIntegral ν h` is the least upper bound of
`{choquetIntegral ν h_s | s ∈ S}`. -/
theorem isLUB_choquetIntegral_of_directed {α : Type*} {S : Set α} (r : α → α → Prop)
    (hSne : S.Nonempty) (hSdir : DirectedOn r S)
    (H : α → X → I) (hH_mono : ∀ ⦃s₁ s₂ : α⦄, s₁ ∈ S → s₂ ∈ S → r s₁ s₂ → H s₁ ≤ H s₂)
    (hH_lsc : ∀ s ∈ S, LowerSemicontinuous (H s))
    {h : X → I} (h_lub : ∀ x : X, IsLUB ((fun s : α ↦ H s x) '' S) (h x)) (ν : Valuation X) :
    LowerSemicontinuous h ∧
      IsLUB ((fun s : α ↦ choquetIntegral ν (H s)) '' S) (choquetIntegral ν h) := by
  have hlsc : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    have hpre : h ⁻¹' Set.Ioi t = ⋃ s : S, H s.1 ⁻¹' Set.Ioi t := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_iUnion, Subtype.exists]
      constructor
      · intro htx
        by_contra hno
        push Not at hno
        exact not_le_of_gt htx ((h_lub x).2 (by rintro _ ⟨s, hsS, rfl⟩; exact hno s hsS))
      · rintro ⟨s, hsS, htsx⟩
        exact htsx.trans_le ((h_lub x).1 ⟨s, hsS, rfl⟩)
    rw [hpre]
    exact isOpen_iUnion fun s ↦
      lowerSemicontinuous_iff_isOpen_preimage.mp (hH_lsc s.1 s.2) t
  refine ⟨hlsc, ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨s, hsS, rfl⟩
    exact choquetIntegral_mono le_rfl fun x ↦ (h_lub x).1 ⟨s, hsS, rfl⟩
  · rw [← Subtype.coe_le_coe]
    have hopen_lub :
        ∀ t : ℝ, IsLUB ((fun s : α ↦ (ν (upperLevelOpen (H s) t) : ℝ)) '' S)
          (ν (upperLevelOpen h t) : ℝ) := by
      intro t
      let 𝒰 : Set (Opens X) := (fun s : α ↦ upperLevelOpen (H s) t) '' S
      have h𝒰ne : 𝒰.Nonempty := hSne.image _
      have h𝒰dir : DirectedOn (· ≤ ·) 𝒰 := by
        rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
        obtain ⟨s, hsS, h₁, h₂⟩ := hSdir s₁ hs₁ s₂ hs₂
        exact ⟨upperLevelOpen (H s) t, ⟨s, hsS, rfl⟩,
          upperLevelOpen_mono (hH_mono hs₁ hsS h₁) t,
          upperLevelOpen_mono (hH_mono hs₂ hsS h₂) t⟩
      have hsSup : upperLevelOpen h t = sSup 𝒰 := by
        ext x
        change x ∈ upperLevelOpen h t ↔ x ∈ sSup 𝒰
        rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hlsc, Opens.mem_sSup]
        simp only [𝒰, mem_image, exists_exists_and_eq_and]
        constructor
        · intro htx
          by_cases ht0 : t < 0
          · obtain ⟨s₀, hs₀⟩ := hSne
            refine ⟨s₀, hs₀, ?_⟩
            rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous (hH_lsc s₀ hs₀)]
            exact ht0.trans_le (H s₀ x).2.1
          · push Not at ht0
            have ht1 : t < 1 := htx.trans_le (h x).2.2
            let tI : I := ⟨t, ht0, ht1.le⟩
            have htxI : tI < h x := htx
            by_contra hno
            push Not at hno
            have hle : h x ≤ tI := (h_lub x).2 (by
              rintro _ ⟨s, hsS, rfl⟩
              have hnot := hno s hsS
              rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous (hH_lsc s hsS)] at hnot
              exact not_lt.mp hnot)
            exact not_le_of_gt htxI hle
        · rintro ⟨s, hsS, hx⟩
          rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous (hH_lsc s hsS)] at hx
          exact hx.trans_le (Subtype.coe_le_coe.mpr ((h_lub x).1 ⟨s, hsS, rfl⟩))
      rw [hsSup]
      have hνlub := ν.isLUB_real_image_of_directedOn h𝒰ne h𝒰dir
      simpa [𝒰, Set.image_image] using hνlub
    refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_lub :
        IsLUB
          ((fun s : α ↦
              ∑ k ∈ Finset.range N,
                (ν (upperLevelOpen (H s) (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) '' S)
          (∑ k ∈ Finset.range N,
            (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) :=
      isLUB_finset_sum_of_directed r hSne hSdir (Finset.range N)
        (fun s k ↦ (ν (upperLevelOpen (H s) (((k : ℝ) + 1) / (N : ℝ))) : ℝ))
        (fun k _ _ _ hs₁ hs₂ hrs ↦
          ν.apply_mono (upperLevelOpen_mono (hH_mono hs₁ hs₂ hrs) _))
        (fun k ↦ (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ))
        (fun k _ ↦ hopen_lub _)
    have hsum_le :
        (∑ k ∈ Finset.range N,
          (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) ≤ (N : ℝ) * (b : ℝ) := by
      refine hsum_lub.2 ?_
      rintro _ ⟨s, hsS, rfl⟩
      have hs_le : choquetLowerSum ν (H s) N ≤ (b : ℝ) :=
        (choquetLowerSum_le_choquetIntegralReal ν (H s) hN).trans
          (Subtype.coe_le_coe.mpr (hb ⟨s, hsS, rfl⟩))
      unfold choquetLowerSum lowerRiemannSum at hs_le
      have hmul := mul_le_mul_of_nonneg_left hs_le hNpos.le
      have hcancel : (N : ℝ) * ((1 / (N : ℝ)) *
          ∑ k ∈ Finset.range N, (ν (upperLevelOpen (H s) (((k : ℝ) + 1) / (N : ℝ))) : ℝ)) =
          ∑ k ∈ Finset.range N, (ν (upperLevelOpen (H s) (((k : ℝ) + 1) / (N : ℝ))) : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    have hlow_le : choquetLowerSum ν h N ≤ (b : ℝ) := by
      unfold choquetLowerSum lowerRiemannSum
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * (b : ℝ)) = (b : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    exact (choquetIntegralReal_le_choquetLowerSum_add ν h hN).trans (by linarith)

/-- DCPO specialization of `isLUB_choquetIntegral_of_directed`: if `{H s | s ∈ S}` is a nonempty
directed family of Scott-continuous functions `D → unitInterval` with pointwise least upper bound
`h`, then `h` is Scott-continuous and `dcpoIntegral ν h` is the least upper bound of
`{dcpoIntegral ν (H s) | s ∈ S}`. -/
theorem isLUB_dcpoIntegral_of_directed {α : Type*} {S : Set α} (r : α → α → Prop)
    (hSne : S.Nonempty) (hSdir : DirectedOn r S)
    (H : α → D → I) (hH_mono : ∀ ⦃s₁ s₂ : α⦄, s₁ ∈ S → s₂ ∈ S → r s₁ s₂ → H s₁ ≤ H s₂)
    (hH_sc : ∀ s ∈ S, ScottContinuous (H s))
    {h : D → I} (h_lub : ∀ x : D, IsLUB ((fun s : α ↦ H s x) '' S) (h x))
    (ν : DcpoValuation D) :
    ScottContinuous h ∧
      IsLUB ((fun s : α ↦ dcpoIntegral ν (H s)) '' S) (dcpoIntegral ν h) := by
  have hmain :=
    isLUB_choquetIntegral_of_directed r hSne hSdir
      (fun s ↦ H s ∘ Topology.WithScott.ofScott)
      (fun _ _ hs₁ hs₂ hrs x ↦ hH_mono hs₁ hs₂ hrs (Topology.WithScott.ofScott x))
      (fun s hs ↦ scottContinuous_unitInterval_iff_lowerSemicontinuous.mp (hH_sc s hs))
      (fun x ↦ h_lub (Topology.WithScott.ofScott x)) ν
  exact ⟨scottContinuous_unitInterval_iff_lowerSemicontinuous.mpr hmain.1, hmain.2⟩

/-- Parametric Scott-continuity of the Choquet integral: if `P` is a preorder and `H : P → X → I`
is monotone in `P`, Scott-continuous in `P` at each `x : X`, and lower semi-continuous in `X` at
each `p : P`, then `p ↦ choquetIntegral ν (H p)` is Scott-continuous on `P`. -/
theorem scottContinuous_choquetIntegral_param {P : Type*} [Preorder P] (ν : Valuation X)
    (H : P → X → I) (hP : ∀ x : X, ScottContinuous (fun p : P ↦ H p x))
    (hX : ∀ p : P, LowerSemicontinuous (H p)) :
    ScottContinuous (fun p : P ↦ choquetIntegral ν (H p)) := by
  intro S hSne hSdir p hplub
  exact (isLUB_choquetIntegral_of_directed (· ≤ ·) hSne hSdir H
    (fun _ _ _ _ h₁₂ x ↦ (hP x).monotone h₁₂)
    (fun s _ ↦ hX s)
    (fun x ↦ hP x hSne hSdir hplub) ν).2

/-- Parametric Scott-continuity of `dcpoIntegral`: if `h : C × D → unitInterval` is
Scott-continuous on the product `C × D`, then `x ↦ dcpoIntegral ν (fun y ↦ h (x, y))` is
Scott-continuous on `C` (Section 2, Theorem 4, line 211). -/
theorem scottContinuous_dcpoIntegral_fst {C : Type*} [Preorder C] (ν : DcpoValuation D)
    {h : C × D → I} (hh : ScottContinuous h) :
    ScottContinuous (fun x : C ↦ dcpoIntegral ν (fun y : D ↦ h (x, y))) := by
  have hfst : ∀ y : D, ScottContinuous (fun x : C ↦ h (x, y)) := by
    intro y
    have hinj : ScottContinuous (fun x : C ↦ (x, y)) := by
      intro S hSne hSdir a halub
      refine ⟨?_, fun b hb ↦ ⟨halub.2 fun s hs ↦ (hb ⟨s, hs, rfl⟩).1, ?_⟩⟩
      · rintro _ ⟨s, hsS, rfl⟩
        exact ⟨halub.1 hsS, le_rfl⟩
      · obtain ⟨s₀, hs₀⟩ := hSne
        exact (hb ⟨s₀, hs₀, rfl⟩).2
    exact hinj.comp hh
  have hsnd : ∀ x : C, ScottContinuous (fun y : D ↦ h (x, y)) := by
    intro x
    have hinj : ScottContinuous (fun y : D ↦ (x, y)) := by
      intro S hSne hSdir a halub
      refine ⟨?_, fun b hb ↦ ⟨?_, halub.2 fun s hs ↦ (hb ⟨s, hs, rfl⟩).2⟩⟩
      · rintro _ ⟨s, hsS, rfl⟩
        exact ⟨le_rfl, halub.1 hsS⟩
      · obtain ⟨s₀, hs₀⟩ := hSne
        exact (hb ⟨s₀, hs₀, rfl⟩).1
    exact hinj.comp hh
  exact scottContinuous_choquetIntegral_param ν
    (fun x : C ↦ (fun y : D ↦ h (x, y)) ∘ Topology.WithScott.ofScott)
    (fun y ↦ hfst (Topology.WithScott.ofScott y))
    (fun x ↦ scottContinuous_unitInterval_iff_lowerSemicontinuous.mp (hsnd x))

/-- Symmetry counterpart of `scottContinuous_dcpoIntegral_fst`: if `h : C × D → unitInterval` is
Scott-continuous, then `y ↦ dcpoIntegral μ (fun x ↦ h (x, y))` is Scott-continuous on `D`. -/
theorem scottContinuous_dcpoIntegral_snd {C : Type*} [Preorder C] (μ : DcpoValuation C)
    {h : C × D → I} (hh : ScottContinuous h) :
    ScottContinuous (fun y : D ↦ dcpoIntegral μ (fun x : C ↦ h (x, y))) := by
  have hswap : ScottContinuous (fun p : D × C ↦ h (p.2, p.1)) := by
    have hsw : ScottContinuous (Prod.swap : D × C → C × D) := by
      intro S hSne hSdir a halub
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨s, hsS, rfl⟩
        exact ⟨(halub.1 hsS).2, (halub.1 hsS).1⟩
      · have hub : Prod.swap b ∈ upperBounds S := by
          intro s hsS
          exact ⟨(hb ⟨s, hsS, rfl⟩).2, (hb ⟨s, hsS, rfl⟩).1⟩
        exact ⟨(halub.2 hub).2, (halub.2 hub).1⟩
    exact hsw.comp hh
  exact scottContinuous_dcpoIntegral_fst μ hswap

end LowerRiemannAndScottContinuity

end Papers.arxiv_2111_10873
