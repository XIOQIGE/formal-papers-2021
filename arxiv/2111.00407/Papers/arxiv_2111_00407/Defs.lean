module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StableKernel.Basic
public import PaperLib.Analysis.PositiveDefinite.StableKernel.DecayKernels
public import PaperLib.Analysis.PositiveDefinite.StableKernel.Representer
public import PaperLib.Optimization.Control.PositiveSystem.Defs
public import PaperLib.Optimization.Control.PositiveSystem.Hankel
public import PaperLib.Optimization.Control.PositiveSystem.DominantPole
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shared Problem Definitions for Internally Positive System Identification

Foundational definitions, canonical Hilbert-space and sequence carriers, optimization objectives,
finite-dimensional quadratic program matrices, and iterative identification operators for
M. Khosravi and R. S. Smith, *Regularized Identification with Internal Positivity
Side-Information*, `arXiv:2111.00407v1`, proved under standard Lean axioms.

## Main declarations

- **Extended-real indicator and measurement model**: `indicatorWithTop`, `IdentificationData`,
  `noisyMeasurementOutput`, `IdentificationData.ofNoisySystem`.
- **Positivity sets and dominant geometric modes**: `extPosSet`, `intPosSet`,
  `extPosFiniteRankSet`, `exampleCosineImpulse`, `geomMode`, `geomModeLp`, `simpleDomPoleSet`,
  `unionSimpleDomPoleSet`, `synthesizedImpulse`.
- **Augmented RKHS, empirical loss, and infinite-dimensional objectives**: `AugmentedRKHS`,
  `augPair`, `augFst`, `augSnd`, `empiricalLoss`, `regObjective`, `finiteRankSubspaceSet`,
  `halfSpacePositivitySet`, `stepPositivitySet`, `allPositivitySet`, `truncPositivitySet`,
  `J_F`, `J_inf`, `J_trunc`, `KernelDominated`, `DomPoleExciting`, `VanishesBefore`,
  `FiniteInputPast`, `C0Val`, `m0Bound`.
- **Representer features, QP matrices, and Algorithm 1**: `representerPhi`, `representerPsi`,
  `matO`, `matL`, `matK`, `vecY`, `vecB`, `vecC`, `toeplitzInput`, `truncKernelMatrix`,
  `xData`, `xPos`, `qpPredMatrix`, `qpGramMatrix`, `qpPosMatrix`, `reconstructH`,
  `reconstructSeq`, `reconstructSeqVerbatim`, `qpObjective`, `IsQPFeasible`, `algInitHorizon`,
  `IsPosiIDStopping`, `IsPosiIDStoppingUpTo`, `posiIDStep`, `posiIDIter`, `validationMetric`.

## Source correspondence

Anchored to `arXiv:2111.00407v1`:
- `sec_002_notations.tex` (`\label{sec:notations}`), `sec_003_PosiID.tex`
  (`\label{eqn:output_sys_S}`): `indicatorWithTop`, `IdentificationData`,
  `noisyMeasurementOutput`.
- `sec_004_PosiReal2PosiID.tex` (`\label{def:ex_pos}`, `\label{def:in_pos}`,
  `\label{eqn:P_subset_barP_finite_order}`, `\label{eqn:g_example}`,
  `\label{eqn:Exist_lim_alpha_tg_t}`, `\label{eqn:opt_h_rank}`,
  `\label{ass:kernel_dominated}`): `extPosSet`, `intPosSet`, `extPosFiniteRankSet`,
  `exampleCosineImpulse`, `geomMode`, `simpleDomPoleSet`, `unionSimpleDomPoleSet`,
  `empiricalLoss`, `regObjective`, `KernelDominated`.
- `sec_005_TowardsFiniteDim.tex` (`\label{eqn:J_F}`, `\label{eqn:J}`,
  `\label{ass:dom_pole_exciting}`, `\label{ass:finite_input}`, `\label{eqn:phi_i}`,
  `\label{eqn:Jm}`, `\label{eqn:m_0}`, `\label{eqn:OLK}`, `\label{eqn:vec_y_b}`,
  `\label{eqn:vec_c}`, `\label{eqn:hm_rep}`, `\label{eqn:min_rho_x_finite_dim}`,
  `\label{rem:OLK_at_rest}`): `AugmentedRKHS`, `J_F`, `J_inf`, `J_trunc`, `DomPoleExciting`,
  `FiniteInputPast`, `C0Val`, `m0Bound`, `representerPhi`, `matO`, `matL`, `matK`, `vecY`,
  `vecB`, `vecC`, `toeplitzInput`, `truncKernelMatrix`, `reconstructH`, `reconstructSeq`,
  `reconstructSeqVerbatim`, `qpObjective`, `IsQPFeasible`.
- `sec_006_Algorithm.tex` (`\label{alg:PosiID}`): `algInitHorizon`, `IsPosiIDStopping`,
  `IsPosiIDStoppingUpTo`, `posiIDStep`, `posiIDIter`, `validationMetric`.

## Formalization notes

In Eq. (59) (`sec_005_TowardsFiniteDim.tex`, lines 462--465 and 555), the first
summation upper limit is printed as $n_{\mathscr{D}}$ rather than $n_{\mathscr{D}} - 1$, whereas
the sampling set has indices $0, \dots, n_{\mathscr{D}} - 1$ and the proof expansion
`\label{eqn:hm_sum_phi_i}` (line 541) uses $n_{\mathscr{D}} - 1$. Both the repaired reconstruction
`reconstructSeq` and the verbatim upper-limit formula `reconstructSeqVerbatim` are formalized here;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Extended-Real Indicator Function and Measurement Model -/

/-- Extended-real convex indicator $\delta_C : X \to \mathbb{R} \cup \{+\infty\}$ taking value $0$
on $C$ and $\top$ outside $C$. -/
noncomputable def indicatorWithTop {X : Type*} (C : Set X) (x : X) : WithTop ℝ :=
  @ite _ (x ∈ C) (Classical.propDecidable (x ∈ C)) 0 ⊤

theorem indicatorWithTop_def {X : Type*} (C : Set X) (x : X) :
    indicatorWithTop C x = @ite _ (x ∈ C) (Classical.propDecidable (x ∈ C)) 0 ⊤ := by rfl

@[simp]
lemma indicatorWithTop_of_mem {X : Type*} {C : Set X} {x : X} (hx : x ∈ C) :
    indicatorWithTop C x = 0 := by
  classical
  rw [indicatorWithTop_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp]
lemma indicatorWithTop_of_notMem {X : Type*} {C : Set X} {x : X} (hx : x ∉ C) :
    indicatorWithTop C x = ⊤ := by
  classical
  rw [indicatorWithTop_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Extended-real indicator values are nonnegative everywhere. -/
theorem indicatorWithTop_nonneg {X : Type*} (C : Set X) (x : X) :
    (0 : WithTop ℝ) ≤ indicatorWithTop C x := by
  by_cases hx : x ∈ C
  · simp [hx]
  · simp [hx]

@[simp]
lemma indicatorWithTop_eq_zero_iff {X : Type*} {C : Set X} {x : X} :
    indicatorWithTop C x = 0 ↔ x ∈ C := by
  by_cases hx : x ∈ C <;> simp [hx]

@[simp]
lemma indicatorWithTop_eq_top_iff {X : Type*} {C : Set X} {x : X} :
    indicatorWithTop C x = ⊤ ↔ x ∉ C := by
  by_cases hx : x ∈ C <;> simp [hx]

lemma indicatorWithTop_ne_top_iff {X : Type*} {C : Set X} {x : X} :
    indicatorWithTop C x ≠ ⊤ ↔ x ∈ C := by
  by_cases hx : x ∈ C <;> simp [hx]

@[simp]
lemma indicatorWithTop_lt_top_iff {X : Type*} {C : Set X} {x : X} :
    indicatorWithTop C x < ⊤ ↔ x ∈ C := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- A finite sum of extended-real set indicators equals the indicator of the finite intersection. -/
theorem sum_indicatorWithTop {X ι : Type*} (s : Finset ι) (S : ι → Set X) (x : X) :
    (∑ i ∈ s, indicatorWithTop (S i) x) = indicatorWithTop (⋂ i ∈ s, S i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.set_biInter_insert]
    by_cases hxa : x ∈ S a <;> by_cases hxs : x ∈ ⋂ i ∈ s, S i <;> simp [hxa, hxs]

/-- Input-output identification dataset $\mathscr{D}$ consisting of a discrete-time input signal
$u : \mathbb{Z} \to \mathbb{R}$, $n_{\mathscr{D}}$ sampling instants $t_i \in \mathbb{Z}$, and
measured scalar outputs $y_{t_i} \in \mathbb{R}$. -/
@[ext]
structure IdentificationData (n_D : ℕ) where
  /-- Applied discrete-time input signal $u : \mathbb{Z} \to \mathbb{R}$. -/
  u : ℤ → ℝ
  /-- Sampling instants $t_0, \dots, t_{n_D - 1} \in \mathbb{Z}$. -/
  t : Fin n_D → ℤ
  /-- Measured scalar outputs $y_{t_0}, \dots, y_{t_{n_D - 1}} \in \mathbb{R}$. -/
  y : Fin n_D → ℝ

/-- Noisy causal output measurement $y_t = L_t^u(g) + w_t$ of an impulse response $g$ driven by
input $u$ and additive measurement disturbance $w$ at time $t \in \mathbb{Z}$. -/
noncomputable def noisyMeasurementOutput (g : ℕ → ℝ) (u w : ℤ → ℝ) (t : ℤ) : ℝ :=
  PositiveSystem.causalReadoutSeq u t g + w t

theorem noisyMeasurementOutput_def (g : ℕ → ℝ) (u w : ℤ → ℝ) (t : ℤ) :
    noisyMeasurementOutput g u w t = PositiveSystem.causalReadoutSeq u t g + w t := by rfl

@[simp]
lemma noisyMeasurementOutput_apply (g : ℕ → ℝ) (u w : ℤ → ℝ) (t : ℤ) :
    noisyMeasurementOutput g u w t = PositiveSystem.causalReadoutSeq u t g + w t := by rfl

/-- Dataset generated from impulse response $g$, input $u$, noise $w$, and sampling schedule $t$. -/
noncomputable def IdentificationData.ofNoisySystem {n_D : ℕ} (g : ℕ → ℝ) (u w : ℤ → ℝ)
    (t : Fin n_D → ℤ) : IdentificationData n_D where
  u := u
  t := t
  y i := noisyMeasurementOutput g u w (t i)

@[simp]
lemma IdentificationData.ofNoisySystem_u {n_D : ℕ} (g : ℕ → ℝ) (u w : ℤ → ℝ)
    (t : Fin n_D → ℤ) : (IdentificationData.ofNoisySystem g u w t).u = u := by rfl

@[simp]
lemma IdentificationData.ofNoisySystem_t {n_D : ℕ} (g : ℕ → ℝ) (u w : ℤ → ℝ)
    (t : Fin n_D → ℤ) : (IdentificationData.ofNoisySystem g u w t).t = t := by rfl

@[simp]
lemma IdentificationData.ofNoisySystem_y {n_D : ℕ} (g : ℕ → ℝ) (u w : ℤ → ℝ)
    (t : Fin n_D → ℤ) (i : Fin n_D) :
    (IdentificationData.ofNoisySystem g u w t).y i = noisyMeasurementOutput g u w (t i) := by rfl

/-! ### 2. Positivity Cones and Simple Dominant-Pole Sets -/

/-- Set $\overline{\mathscr{P}}$ of stable ($\ell^1$) externally positive impulse responses. -/
def extPosSet : Set (ℕ → ℝ) :=
  {g | Memℓp g 1 ∧ PositiveSystem.IsExternallyPositive g}

theorem extPosSet_def :
    extPosSet = {g | Memℓp g 1 ∧ PositiveSystem.IsExternallyPositive g} := by rfl

@[simp]
lemma mem_extPosSet_iff {g : ℕ → ℝ} :
    g ∈ extPosSet ↔ Memℓp g 1 ∧ PositiveSystem.IsExternallyPositive g := by rfl

/-- Stable externally positive impulse responses are precisely the entrywise nonnegative $\ell^1$
sequences ($\overline{\mathscr{P}} = \ell^1 \cap \mathbb{R}_+^{\mathbb{Z}_+}$). -/
theorem mem_extPosSet_iff_nonneg {g : ℕ → ℝ} :
    g ∈ extPosSet ↔ Memℓp g 1 ∧ ∀ t : ℕ, 0 ≤ g t := by
  rw [mem_extPosSet_iff]
  constructor
  · rintro ⟨hg1, hpos⟩
    exact ⟨hg1, hpos.nonneg⟩
  · rintro ⟨hg1, hnonneg⟩
    exact ⟨hg1, (PositiveSystem.isExternallyPositive_iff_nonneg ⟨g, hg1⟩).mpr hnonneg⟩

/-- Set $\mathscr{P}$ of internally positive ($\ell^1$) impulse responses. -/
def intPosSet : Set (ℕ → ℝ) :=
  {g | PositiveSystem.IsInternallyPositive g}

theorem intPosSet_def : intPosSet = {g | PositiveSystem.IsInternallyPositive g} := by rfl

@[simp]
lemma mem_intPosSet_iff {g : ℕ → ℝ} :
    g ∈ intPosSet ↔ PositiveSystem.IsInternallyPositive g := by rfl

/-- Set $\underline{\mathscr{P}} = \overline{\mathscr{P}} \cap \{g \in \ell^1 \mid
\mathrm{rank}(\mathrm{Hankel}(g)) < \infty\}$ of stable externally positive finite-Hankel-rank
impulse responses. -/
def extPosFiniteRankSet : Set (ℕ → ℝ) :=
  {g | g ∈ extPosSet ∧ PositiveSystem.HasFiniteHankelRank g}

theorem extPosFiniteRankSet_def :
    extPosFiniteRankSet = {g | g ∈ extPosSet ∧ PositiveSystem.HasFiniteHankelRank g} := by rfl

@[simp]
lemma mem_extPosFiniteRankSet_iff {g : ℕ → ℝ} :
    g ∈ extPosFiniteRankSet ↔ g ∈ extPosSet ∧ PositiveSystem.HasFiniteHankelRank g := by rfl

/-- Every internally positive impulse response is externally positive and has finite Hankel rank
($\mathscr{P} \subseteq \underline{\mathscr{P}}$). -/
theorem intPosSet_subset_extPosFiniteRankSet : intPosSet ⊆ extPosFiniteRankSet := by
  intro g hg
  rw [mem_intPosSet_iff] at hg
  exact ⟨⟨hg.mem_l1, hg.isExternallyPositive⟩, hg.hasFiniteHankelRank⟩

/-- Damped cosine impulse response $g_t = \rho^t (1 + \cos(2\pi \omega t))$ separating external
finite-rank positivity from internal positivity for irrational $\omega$. -/
noncomputable def exampleCosineImpulse (ρ ω : ℝ) (t : ℕ) : ℝ :=
  ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ)))

theorem exampleCosineImpulse_def (ρ ω : ℝ) :
    exampleCosineImpulse ρ ω = fun t : ℕ ↦ ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ))) := by
  rfl

@[simp]
lemma exampleCosineImpulse_apply (ρ ω : ℝ) (t : ℕ) :
    exampleCosineImpulse ρ ω t = ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ))) := by rfl

/-- Dominant geometric mode sequence $f_{\rho, t} = \rho^t$ for $t \in \mathbb{N}$. -/
def geomMode (ρ : ℝ) (t : ℕ) : ℝ := ρ ^ t

theorem geomMode_def (ρ : ℝ) : geomMode ρ = fun t : ℕ ↦ ρ ^ t := by rfl

@[simp]
lemma geomMode_apply (ρ : ℝ) (t : ℕ) : geomMode ρ t = ρ ^ t := by rfl

/-- For $|\rho| < 1$, the geometric mode sequence $(\rho^t)_{t \ge 0}$ belongs to $\ell^1$. -/
theorem memℓp_geomMode {ρ : ℝ} (hρ : |ρ| < 1) : Memℓp (geomMode ρ) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simpa [geomMode_apply, Real.norm_eq_abs, abs_pow] using
    summable_geometric_of_lt_one (abs_nonneg ρ) hρ

/-- Element of $\ell^1(\mathbb{N})$ given by the geometric mode $(\rho^t)_{t \ge 0}$ for
$\rho \in (0, 1)$. -/
noncomputable def geomModeLp (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ⟨geomMode ρ, memℓp_geomMode (by rw [abs_of_pos hρ0]; exact hρ1)⟩

@[simp]
lemma geomModeLp_apply (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℕ) :
    (geomModeLp ρ hρ0 hρ1 : ℕ → ℝ) t = ρ ^ t := by rfl

/-- Simple dominant-pole subset $\mathscr{P}_\rho \subseteq \ell^1$ consisting of nonnegative
finite-Hankel-rank impulse responses $g \in \ell^1$ with $\lim_{t \to \infty} \rho^{-t} g_t = a$
for some $a > 0$. -/
def simpleDomPoleSet (ρ : ℝ) : Set (ℕ → ℝ) :=
  {g | Memℓp g 1 ∧ (∀ t : ℕ, 0 ≤ g t) ∧ PositiveSystem.HasFiniteHankelRank g ∧
    ∃ a : ℝ, 0 < a ∧ Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds a)}

theorem simpleDomPoleSet_def (ρ : ℝ) :
    simpleDomPoleSet ρ =
      {g | Memℓp g 1 ∧ (∀ t : ℕ, 0 ≤ g t) ∧ PositiveSystem.HasFiniteHankelRank g ∧
        ∃ a : ℝ, 0 < a ∧ Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds a)} := by rfl

@[simp]
lemma mem_simpleDomPoleSet_iff {ρ : ℝ} {g : ℕ → ℝ} :
    g ∈ simpleDomPoleSet ρ ↔
      Memℓp g 1 ∧ (∀ t : ℕ, 0 ≤ g t) ∧ PositiveSystem.HasFiniteHankelRank g ∧
        ∃ a : ℝ, 0 < a ∧ Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds a) := by rfl

/-- Characterization of `simpleDomPoleSet ρ` written with negative integer powers
$\rho^{-t} g_t$. -/
theorem mem_simpleDomPoleSet_iff_zpow {ρ : ℝ} {g : ℕ → ℝ} :
    g ∈ simpleDomPoleSet ρ ↔
      Memℓp g 1 ∧ (∀ t : ℕ, 0 ≤ g t) ∧ PositiveSystem.HasFiniteHankelRank g ∧
        ∃ a : ℝ, 0 < a ∧
          Filter.Tendsto (fun t : ℕ ↦ ρ ^ (-(t : ℤ)) * g t) Filter.atTop (nhds a) := by
  have heq : (fun t : ℕ ↦ ρ ^ (-(t : ℤ)) * g t) = fun t : ℕ ↦ g t / ρ ^ t := by
    ext t
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
  rw [heq, mem_simpleDomPoleSet_iff]

/-- Union $\mathscr{P}_{(0,1)} = \bigcup_{\rho \in (0, 1)} \mathscr{P}_\rho$ of simple
dominant-pole impulse response cones over all $\rho \in (0, 1)$. -/
def unionSimpleDomPoleSet : Set (ℕ → ℝ) :=
  ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, simpleDomPoleSet ρ

theorem unionSimpleDomPoleSet_def :
    unionSimpleDomPoleSet = ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, simpleDomPoleSet ρ := by rfl

@[simp]
lemma mem_unionSimpleDomPoleSet_iff {g : ℕ → ℝ} :
    g ∈ unionSimpleDomPoleSet ↔ ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ g ∈ simpleDomPoleSet ρ := by
  rw [unionSimpleDomPoleSet_def, Set.mem_iUnion₂]
  simp only [Set.mem_Ioo, exists_prop]

/-- Total impulse response $g_t = h_t + a \rho^t$ decomposed into dominant mode $a \rho^t$ and
residual sequence $h_t$. -/
def synthesizedImpulse (ρ a : ℝ) (h : ℕ → ℝ) (t : ℕ) : ℝ :=
  h t + a * ρ ^ t

theorem synthesizedImpulse_def (ρ a : ℝ) (h : ℕ → ℝ) :
    synthesizedImpulse ρ a h = fun t : ℕ ↦ h t + a * ρ ^ t := by rfl

@[simp]
lemma synthesizedImpulse_apply (ρ a : ℝ) (h : ℕ → ℝ) (t : ℕ) :
    synthesizedImpulse ρ a h t = h t + a * ρ ^ t := by rfl

/-! ### 3. Augmented RKHS, Empirical Loss, Infinite Objectives, and Standing Assumptions -/

/-- Augmented Hilbert space $\mathcal{V}_{\mathbb{k}} := \mathbb{R} \times H$ equipped with the
$\ell^2$ product inner product $\langle (a_1, h_1), (a_2, h_2) \rangle = a_1 a_2 +
\langle h_1, h_2 \rangle_H$. -/
abbrev AugmentedRKHS (H : Type*) := WithLp 2 (ℝ × H)

/-- Pair constructor $(a, h) \in \mathcal{V}_{\mathbb{k}}$ in the augmented Hilbert space. -/
def augPair {H : Type*} (a : ℝ) (h : H) : AugmentedRKHS H :=
  WithLp.toLp 2 (a, h)

/-- Scalar dominant-mode weight component $a \in \mathbb{R}$ of $v = (a, h) \in
\mathcal{V}_{\mathbb{k}}$. -/
def augFst {H : Type*} (v : AugmentedRKHS H) : ℝ :=
  (WithLp.ofLp v).1

/-- Residual RKHS element component $h \in H$ of $v = (a, h) \in \mathcal{V}_{\mathbb{k}}$. -/
def augSnd {H : Type*} (v : AugmentedRKHS H) : H :=
  (WithLp.ofLp v).2

theorem augPair_def {H : Type*} (a : ℝ) (h : H) :
    augPair a h = WithLp.toLp 2 (a, h) := by rfl

theorem augFst_def {H : Type*} (v : AugmentedRKHS H) :
    augFst v = (WithLp.ofLp v).1 := by rfl

theorem augSnd_def {H : Type*} (v : AugmentedRKHS H) :
    augSnd v = (WithLp.ofLp v).2 := by rfl

@[simp]
lemma augFst_augPair {H : Type*} (a : ℝ) (h : H) : augFst (augPair a h) = a := by rfl

@[simp]
lemma augSnd_augPair {H : Type*} (a : ℝ) (h : H) : augSnd (augPair a h) = h := by rfl

@[simp]
lemma augPair_eta {H : Type*} (v : AugmentedRKHS H) : augPair (augFst v) (augSnd v) = v := by rfl

@[simp]
lemma augPair_eq_iff {H : Type*} {a₁ a₂ : ℝ} {h₁ h₂ : H} :
    augPair a₁ h₁ = augPair a₂ h₂ ↔ a₁ = a₂ ∧ h₁ = h₂ := by
  constructor
  · intro heq
    exact ⟨congrArg augFst heq, congrArg augSnd heq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
lemma augFst_zero {H : Type*} [AddCommGroup H] : augFst (0 : AugmentedRKHS H) = 0 := by rfl

@[simp]
lemma augSnd_zero {H : Type*} [AddCommGroup H] : augSnd (0 : AugmentedRKHS H) = 0 := by rfl

@[simp]
lemma augPair_zero {H : Type*} [AddCommGroup H] : augPair (0 : ℝ) (0 : H) = 0 := by
  simpa only [augFst_zero, augSnd_zero] using augPair_eta (0 : AugmentedRKHS H)

@[simp]
lemma augFst_add {H : Type*} [AddCommGroup H] (v₁ v₂ : AugmentedRKHS H) :
    augFst (v₁ + v₂) = augFst v₁ + augFst v₂ := by rfl

@[simp]
lemma augSnd_add {H : Type*} [AddCommGroup H] (v₁ v₂ : AugmentedRKHS H) :
    augSnd (v₁ + v₂) = augSnd v₁ + augSnd v₂ := by rfl

@[simp]
lemma augFst_sub {H : Type*} [AddCommGroup H] (v₁ v₂ : AugmentedRKHS H) :
    augFst (v₁ - v₂) = augFst v₁ - augFst v₂ := by rfl

@[simp]
lemma augSnd_sub {H : Type*} [AddCommGroup H] (v₁ v₂ : AugmentedRKHS H) :
    augSnd (v₁ - v₂) = augSnd v₁ - augSnd v₂ := by rfl

@[simp]
lemma augFst_smul {H : Type*} [SMul ℝ H] (c : ℝ) (v : AugmentedRKHS H) :
    augFst (c • v) = c * augFst v := by rfl

@[simp]
lemma augSnd_smul {H : Type*} [SMul ℝ H] (c : ℝ) (v : AugmentedRKHS H) :
    augSnd (c • v) = c • augSnd v := by rfl

@[simp]
lemma withLp_fst_augPair {H : Type*} (a : ℝ) (h : H) : WithLp.fst (augPair a h) = a := by rfl

@[simp]
lemma withLp_snd_augPair {H : Type*} (a : ℝ) (h : H) : WithLp.snd (augPair a h) = h := by rfl

/-- Inner product formula $\langle (a_1, h_1), (a_2, h_2) \rangle_{\mathcal{V}_{\mathbb{k}}} =
a_1 a_2 + \langle h_1, h_2 \rangle_H$ on the augmented Hilbert space. -/
theorem inner_augPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a₁ a₂ : ℝ) (h₁ h₂ : H) :
    ⟪augPair a₁ h₁, augPair a₂ h₂⟫_ℝ = a₁ * a₂ + ⟪h₁, h₂⟫_ℝ := by
  simp [augPair_def, WithLp.prod_inner_apply, mul_comm]

/-- Inner product decomposition on `AugmentedRKHS H` in terms of `augFst` and `augSnd`. -/
theorem inner_augmentedRKHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v₁ v₂ : AugmentedRKHS H) :
    ⟪v₁, v₂⟫_ℝ = augFst v₁ * augFst v₂ + ⟪augSnd v₁, augSnd v₂⟫_ℝ := by
  simpa using inner_augPair (augFst v₁) (augFst v₂) (augSnd v₁) (augSnd v₂)

/-- Squared norm identity $\|(a, h)\|_{\mathcal{V}_{\mathbb{k}}}^2 = a^2 + \|h\|_H^2$. -/
@[simp]
theorem norm_sq_augPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (h : H) :
    ‖augPair a h‖ ^ 2 = a ^ 2 + ‖h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_augPair, sq, ← real_inner_self_eq_norm_sq]

/-- Empirical squared-error loss $\mathcal{E}_\rho(a, h) = \sum_{i=0}^{n_{\mathscr{D}} - 1}
(y_{t_i} - a L_{t_i}^u(f_\rho) - L_{t_i}^u(h))^2$. -/
noncomputable def empiricalLoss {n_D : ℕ} (D : IdentificationData n_D) (ρ a : ℝ)
    (h : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n_D,
    (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) -
      PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2

theorem empiricalLoss_def {n_D : ℕ} (D : IdentificationData n_D) (ρ a : ℝ) (h : ℕ → ℝ) :
    empiricalLoss D ρ a h =
      ∑ i : Fin n_D,
        (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2 := by rfl

/-- Empirical loss is always nonnegative. -/
theorem empiricalLoss_nonneg {n_D : ℕ} (D : IdentificationData n_D) (ρ a : ℝ) (h : ℕ → ℝ) :
    0 ≤ empiricalLoss D ρ a h :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For bounded input $u$, $|\rho| < 1$, and $h \in \ell^1$, the empirical loss equals the sum of
squared prediction errors $\sum_{i=0}^{n_{\mathscr{D}} - 1} (y_{t_i} - L_{t_i}^u(h + a f_\rho))^2$
of the synthesized impulse response $g_t = h_t + a \rho^t$. -/
theorem empiricalLoss_eq_sum_sq_synthesized {n_D : ℕ} (D : IdentificationData n_D)
    (hu : PositiveSystem.IsBoundedInput D.u) {ρ : ℝ} (hρ : |ρ| < 1) (a : ℝ)
    {h : ℕ → ℝ} (hh : Memℓp h 1) :
    empiricalLoss D ρ a h =
      ∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (synthesizedImpulse ρ a h)) ^ 2 := by
  rw [empiricalLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_f := PositiveSystem.summable_causalReadout hu (D.t i) (memℓp_geomMode hρ)
  have hsum_h := PositiveSystem.summable_causalReadout hu (D.t i) hh
  have hlin : PositiveSystem.causalReadoutSeq D.u (D.t i) (synthesizedImpulse ρ a h) =
      PositiveSystem.causalReadoutSeq D.u (D.t i) h +
        a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) := by
    rw [PositiveSystem.causalReadoutSeq_def, PositiveSystem.causalReadoutSeq_def,
      PositiveSystem.causalReadoutSeq_def, ← hsum_f.tsum_mul_left]
    have hcongr : (fun s : ℕ ↦ synthesizedImpulse ρ a h s * D.u (D.t i - s)) =
        fun s : ℕ ↦ h s * D.u (D.t i - s) + a * (geomMode ρ s * D.u (D.t i - s)) := by
      ext s
      simp [synthesizedImpulse_apply, geomMode_apply]
      ring
    rw [hcongr, hsum_h.tsum_add (hsum_f.mul_left a)]
  rw [hlin]
  ring

/-- Regularized least-squares cost $\mathcal{E}_\rho(a, h) + \lambda \|h\|_H^2$ on $\mathbb{R}
\times H$. -/
noncomputable def regObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam a : ℝ) (h : H) : ℝ :=
  empiricalLoss D ρ a h + lam * ‖h‖ ^ 2

theorem regObjective_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam a : ℝ) (h : H) :
    regObjective D ρ lam a h = empiricalLoss D ρ a h + lam * ‖h‖ ^ 2 := by rfl

@[simp]
lemma regObjective_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ lam a : ℝ) (h : H) :
    regObjective D ρ lam a h = empiricalLoss D ρ a h + lam * ‖h‖ ^ 2 := by rfl

/-- Subset $\mathscr{F} = \{h \in H \mid \mathrm{rank}(\mathrm{Hankel}(h)) < \infty\}$ of RKHS
impulse responses with finite Hankel rank. -/
def finiteRankSubspaceSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] : Set H :=
  {h : H | PositiveSystem.HasFiniteHankelRank (⇑h)}

theorem finiteRankSubspaceSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] :
    finiteRankSubspaceSet H = {h : H | PositiveSystem.HasFiniteHankelRank (⇑h)} := by rfl

@[simp]
lemma mem_finiteRankSubspaceSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {h : H} :
    h ∈ finiteRankSubspaceSet H ↔ PositiveSystem.HasFiniteHankelRank (⇑h) := by rfl

/-- Closed half-space $\mathcal{Q}_s = \{(a, h) \in \mathcal{V}_{\mathbb{k}} \mid h_s + a \rho^s
\ge 0\}$ enforcing nonnegativity at time step $s \in \mathbb{N}$. -/
def halfSpacePositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (s : ℕ) : Set (AugmentedRKHS H) :=
  {v : AugmentedRKHS H | 0 ≤ augSnd v s + augFst v * ρ ^ s}

theorem halfSpacePositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (s : ℕ) :
    halfSpacePositivitySet (H := H) ρ s =
      {v : AugmentedRKHS H | 0 ≤ augSnd v s + augFst v * ρ ^ s} := by rfl

@[simp]
lemma mem_halfSpacePositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ : ℝ} {s : ℕ} {v : AugmentedRKHS H} :
    v ∈ halfSpacePositivitySet ρ s ↔ 0 ≤ augSnd v s + augFst v * ρ ^ s := by rfl

/-- Single-step constraint set $\mathscr{R}_s = \{(a, h) \in \mathcal{V}_{\mathbb{k}} \mid
h_s + a \rho^s \ge 0 \text{ and } a \ge a_{\min}\}$. -/
def stepPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (s : ℕ) : Set (AugmentedRKHS H) :=
  {v : AugmentedRKHS H | 0 ≤ augSnd v s + augFst v * ρ ^ s ∧ a_min ≤ augFst v}

theorem stepPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (s : ℕ) :
    stepPositivitySet (H := H) ρ a_min s =
      {v : AugmentedRKHS H | 0 ≤ augSnd v s + augFst v * ρ ^ s ∧ a_min ≤ augFst v} := by
  rfl

@[simp]
lemma mem_stepPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ a_min : ℝ} {s : ℕ} {v : AugmentedRKHS H} :
    v ∈ stepPositivitySet ρ a_min s ↔
      0 ≤ augSnd v s + augFst v * ρ ^ s ∧ a_min ≤ augFst v := by rfl

/-- Full infinite-horizon positivity constraint set $\mathscr{R} = \bigcap_{s=0}^\infty
\mathscr{R}_s$. -/
def allPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) : Set (AugmentedRKHS H) :=
  ⋂ s : ℕ, stepPositivitySet ρ a_min s

theorem allPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) :
    allPositivitySet (H := H) ρ a_min = ⋂ s : ℕ, stepPositivitySet ρ a_min s := by rfl

@[simp]
lemma mem_allPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ a_min : ℝ} {v : AugmentedRKHS H} :
    v ∈ allPositivitySet ρ a_min ↔
      (∀ s : ℕ, 0 ≤ augSnd v s + augFst v * ρ ^ s) ∧ a_min ≤ augFst v := by
  rw [allPositivitySet_def, Set.mem_iInter]
  constructor
  · intro h
    exact ⟨fun s ↦ (h s).1, (h 0).2⟩
  · rintro ⟨hpos, ha⟩ s
    exact ⟨hpos s, ha⟩

/-- Truncated finite-horizon positivity constraint set $\mathscr{P}^{(m)} = \bigcap_{s=0}^m
\mathscr{R}_s$. -/
def truncPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (m : ℕ) : Set (AugmentedRKHS H) :=
  ⋂ s ∈ Finset.range (m + 1), stepPositivitySet ρ a_min s

theorem truncPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ a_min : ℝ) (m : ℕ) :
    truncPositivitySet (H := H) ρ a_min m =
      ⋂ s ∈ Finset.range (m + 1), stepPositivitySet ρ a_min s := by rfl

@[simp]
lemma mem_truncPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ a_min : ℝ} {m : ℕ} {v : AugmentedRKHS H} :
    v ∈ truncPositivitySet ρ a_min m ↔
      (∀ s ≤ m, 0 ≤ augSnd v s + augFst v * ρ ^ s) ∧ a_min ≤ augFst v := by
  rw [truncPositivitySet_def, Set.mem_iInter₂]
  constructor
  · intro h
    refine ⟨fun s hs ↦ (h s (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).1, ?_⟩
    exact (h 0 (Finset.mem_range.mpr (Nat.succ_pos m))).2
  · rintro ⟨hpos, ha⟩ s hs
    exact ⟨hpos s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), ha⟩

/-- Exact extended-real finite-Hankel-rank identification objective $\mathcal{J}_{\mathscr{F}}(v)
= \mathcal{E}_\rho(a, h) + \delta_{\mathscr{R}}(v) + \delta_{\mathscr{F}}(h) +
\lambda \|h\|_H^2$. -/
noncomputable def J_F {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ)
    (v : AugmentedRKHS H) : WithTop ℝ :=
  (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
    indicatorWithTop (allPositivitySet ρ a_min) v +
    indicatorWithTop (finiteRankSubspaceSet H) (augSnd v)

theorem J_F_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) (v : AugmentedRKHS H) :
    J_F D ρ a_min lam v =
      (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
        indicatorWithTop (allPositivitySet ρ a_min) v +
        indicatorWithTop (finiteRankSubspaceSet H) (augSnd v) := by rfl

/-- Relaxed infinite-horizon extended-real objective $\mathcal{J}(v) = \mathcal{E}_\rho(a, h) +
\delta_{\mathscr{R}}(v) + \lambda \|h\|_H^2$ dropping the finite-Hankel-rank constraint. -/
noncomputable def J_inf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ)
    (v : AugmentedRKHS H) : WithTop ℝ :=
  (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
    indicatorWithTop (allPositivitySet ρ a_min) v

theorem J_inf_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) (v : AugmentedRKHS H) :
    J_inf D ρ a_min lam v =
      (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
        indicatorWithTop (allPositivitySet ρ a_min) v := by rfl

/-- Identity $\mathcal{J}_{\mathscr{F}}(v) = \mathcal{J}(v) + \delta_{\mathscr{F}}(h)$. -/
theorem J_F_eq_J_inf_add_indicator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ)
    (v : AugmentedRKHS H) :
    J_F D ρ a_min lam v =
      J_inf D ρ a_min lam v + indicatorWithTop (finiteRankSubspaceSet H) (augSnd v) := by rfl

/-- Truncated finite-horizon extended-real objective $\mathcal{J}_m(v) = \mathcal{E}_\rho(a, h) +
\sum_{s=0}^m \delta_{\mathscr{R}_s}(v) + \lambda \|h\|_H^2$. -/
noncomputable def J_trunc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) (m : ℕ)
    (v : AugmentedRKHS H) : WithTop ℝ :=
  (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
    indicatorWithTop (truncPositivitySet ρ a_min m) v

theorem J_trunc_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) (m : ℕ) (v : AugmentedRKHS H) :
    J_trunc D ρ a_min lam m v =
      (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
        indicatorWithTop (truncPositivitySet ρ a_min m) v := by rfl

/-- Equivalence of `J_trunc` with the finite sum of single-step indicators $\sum_{s=0}^m
\delta_{\mathscr{R}_s}(v)$. -/
theorem J_trunc_eq_sum_stepIndicator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) (m : ℕ)
    (v : AugmentedRKHS H) :
    J_trunc D ρ a_min lam m v =
      (regObjective D ρ lam (augFst v) (augSnd v) : WithTop ℝ) +
        ∑ s ∈ Finset.range (m + 1), indicatorWithTop (stepPositivitySet ρ a_min s) v := by
  rw [J_trunc_def, sum_indicatorWithTop, truncPositivitySet_def]

/-- Equivalence between unconstrained minimization of `J_F` and the constrained finite-Hankel-rank
optimization problem over $\{(a, h) \in \mathcal{V}_{\mathbb{k}} \mid h_t + a \rho^t \ge 0,
\mathrm{rank}(\mathrm{Hankel}(h)) < \infty, a \ge a_{\min}\}$. -/
theorem isMinOn_J_F_univ_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ)
    {v : AugmentedRKHS H} (hv_pos : v ∈ allPositivitySet ρ a_min)
    (hv_fhr : augSnd v ∈ finiteRankSubspaceSet H) :
    IsMinOn (J_F D ρ a_min lam) Set.univ v ↔
      IsMinOn (fun w : AugmentedRKHS H ↦ regObjective D ρ lam (augFst w) (augSnd w))
        (allPositivitySet ρ a_min ∩ {w | augSnd w ∈ finiteRankSubspaceSet H}) v := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin w hw
    have hw1 : w ∈ allPositivitySet ρ a_min := hw.1
    have hw2 : augSnd w ∈ finiteRankSubspaceSet H := hw.2
    have hle := hmin w (Set.mem_univ w)
    rw [J_F_def, J_F_def, indicatorWithTop_of_mem hv_pos, indicatorWithTop_of_mem hv_fhr,
      indicatorWithTop_of_mem hw1, indicatorWithTop_of_mem hw2, add_zero, add_zero, add_zero,
      add_zero, WithTop.coe_le_coe] at hle
    exact hle
  · intro hmin w _
    by_cases hw1 : w ∈ allPositivitySet ρ a_min
    · by_cases hw2 : augSnd w ∈ finiteRankSubspaceSet H
      · rw [J_F_def, J_F_def, indicatorWithTop_of_mem hv_pos, indicatorWithTop_of_mem hv_fhr,
          indicatorWithTop_of_mem hw1, indicatorWithTop_of_mem hw2, add_zero, add_zero, add_zero,
          add_zero, WithTop.coe_le_coe]
        exact hmin w ⟨hw1, hw2⟩
      · simp [J_F_def, hw2]
    · simp [J_F_def, hw1]

/-- Exponential diagonal dominance of a sequence kernel by the dominant pole $\rho$: there exist
$C \ge 0$ and $\rho_{\mathrm{d}} \in (0, \rho)$ such that $|K(t, t)| \le C \rho_{\mathrm{d}}^{2t}$
for all $t \in \mathbb{N}$. -/
def KernelDominated (K : ℕ → ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ_d : ℝ, 0 < ρ_d ∧ ρ_d < ρ ∧ ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)

theorem kernelDominated_def (K : ℕ → ℕ → ℝ) (ρ : ℝ) :
    KernelDominated K ρ =
      (∃ C : ℝ, 0 ≤ C ∧ ∃ ρ_d : ℝ, 0 < ρ_d ∧ ρ_d < ρ ∧ ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) := by
  rfl

@[simp]
lemma kernelDominated_iff {K : ℕ → ℕ → ℝ} {ρ : ℝ} :
    KernelDominated K ρ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ_d : ℝ, 0 < ρ_d ∧ ρ_d < ρ ∧ ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t) := by
  rfl

/-- Dominant-pole excitation condition requiring $L_{t_i}^u(f_\rho) \ne 0$ at some sampled time
instant $t_i$. -/
def DomPoleExciting {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) : Prop :=
  ∃ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) ≠ 0

theorem domPoleExciting_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) :
    DomPoleExciting D ρ =
      (∃ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) ≠ 0) := by rfl

@[simp]
lemma domPoleExciting_iff {n_D : ℕ} {D : IdentificationData n_D} {ρ : ℝ} :
    DomPoleExciting D ρ ↔
      ∃ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) ≠ 0 := by rfl

/-- Witness-bearing finite-past input predicate specifying $\underline{t} \le 0$ with $u_t = 0$
for all $t < \underline{t}$. -/
def VanishesBefore (u : ℤ → ℝ) (t_min : ℤ) : Prop :=
  t_min ≤ 0 ∧ ∀ t : ℤ, t < t_min → u t = 0

theorem vanishesBefore_def (u : ℤ → ℝ) (t_min : ℤ) :
    VanishesBefore u t_min = (t_min ≤ 0 ∧ ∀ t : ℤ, t < t_min → u t = 0) := by rfl

@[simp]
lemma vanishesBefore_iff {u : ℤ → ℝ} {t_min : ℤ} :
    VanishesBefore u t_min ↔ t_min ≤ 0 ∧ ∀ t : ℤ, t < t_min → u t = 0 := by rfl

/-- Standing finite-past input assumption: there exists $\underline{t} \le 0$ such that $u_t = 0$
for all $t < \underline{t}$. -/
def FiniteInputPast (u : ℤ → ℝ) : Prop :=
  ∃ t_min : ℤ, VanishesBefore u t_min

theorem finiteInputPast_def (u : ℤ → ℝ) :
    FiniteInputPast u = (∃ t_min : ℤ, VanishesBefore u t_min) := by rfl

@[simp]
lemma finiteInputPast_iff {u : ℤ → ℝ} :
    FiniteInputPast u ↔ ∃ t_min : ℤ, t_min ≤ 0 ∧ ∀ t : ℤ, t < t_min → u t = 0 := by
  simp [finiteInputPast_def]

/-- Baseline zero-residual objective value $C_0 := \inf_{a \ge a_{\min}} \mathcal{E}_\rho(a, 0)$. -/
noncomputable def C0Val {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ) : ℝ :=
  sInf ((fun a : ℝ ↦ empiricalLoss D ρ a 0) '' Set.Ici a_min)

theorem C0Val_def {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ) :
    C0Val D ρ a_min = sInf ((fun a : ℝ ↦ empiricalLoss D ρ a 0) '' Set.Ici a_min) := by rfl

/-- Logarithmic constraint-truncation horizon bound
$m_0 = \max\bigl(0, \lceil \frac{\ln(C_0 C) - \ln(a_{\min}^2 \lambda)}{2(\ln \rho -
\ln \rho_{\mathrm{d}})} \rceil\bigr)$. -/
noncomputable def m0Bound (C_0 C a_min lam ρ ρ_d : ℝ) : ℕ :=
  Nat.ceil ((Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
    (2 * (Real.log ρ - Real.log ρ_d)))

theorem m0Bound_def (C_0 C a_min lam ρ ρ_d : ℝ) :
    m0Bound C_0 C a_min lam ρ ρ_d =
      Nat.ceil ((Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
        (2 * (Real.log ρ - Real.log ρ_d))) := by rfl

/-! ### 4. Representer Features, QP Matrices, Parametric Reconstruction, and Algorithm 1 -/

/-- Representer feature vector $\varphi_i = \sum_{s=0}^{t_i - \underline{t}} u_{t_i - s}
\mathbb{k}_s \in H$ representing causal evaluation $L_{t_i}^u(h) = \langle h, \varphi_i \rangle_H$
under `VanishesBefore D.u t_min`. -/
noncomputable def representerPhi (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (i : Fin n_D) : H :=
  ∑ s ∈ Finset.range (D.t i + 1 - t_min).toNat, D.u (D.t i - s) • RKHS.seqKerFun H s

theorem representerPhi_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (i : Fin n_D) :
    representerPhi H D t_min i =
      ∑ s ∈ Finset.range (D.t i + 1 - t_min).toNat, D.u (D.t i - s) • RKHS.seqKerFun H s := by rfl

/-- Under `VanishesBefore D.u t_min`, the inner product $\langle h, \varphi_i \rangle_H$ equals the
causal readout $L_{t_i}^u(h)$. -/
theorem inner_representerPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (h : H) (i : Fin n_D) :
    ⟪h, representerPhi H D t_min i⟫_ℝ = PositiveSystem.causalReadoutSeq D.u (D.t i) h := by
  rw [representerPhi_def, inner_sum,
    PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu.2 (D.t i) h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_right, RKHS.inner_seqKerFun, mul_comm]

/-- Augmented feature vector $\psi_i = (L_{t_i}^u(f_\rho), \varphi_i) \in
\mathcal{V}_{\mathbb{k}}$. -/
noncomputable def representerPsi (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ)
    (t_min : ℤ) (i : Fin n_D) : AugmentedRKHS H :=
  augPair (PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ))
    (representerPhi H D t_min i)

theorem representerPsi_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ)
    (t_min : ℤ) (i : Fin n_D) :
    representerPsi H D ρ t_min i =
      augPair (PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ))
        (representerPhi H D t_min i) := by rfl

/-- Output kernel matrix $O \in \mathbb{R}^{n_{\mathscr{D}} \times n_{\mathscr{D}}}$ with entries
$O_{i, j} = L_{t_i}^u(s \mapsto L_{t_j}^u(\mathbb{k}_s))$. -/
noncomputable def matO {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ)
    (t : Fin n_D → ℤ) : Matrix (Fin n_D) (Fin n_D) ℝ :=
  Matrix.of fun i j ↦
    PositiveSystem.causalReadoutSeq u (t i)
      (fun s ↦ PositiveSystem.causalReadoutSeq u (t j) (RKHS.kernelSection K s))

theorem matO_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) :
    matO K u t =
      Matrix.of fun i j ↦
        PositiveSystem.causalReadoutSeq u (t i)
          (fun s ↦ PositiveSystem.causalReadoutSeq u (t j) (RKHS.kernelSection K s)) := by rfl

@[simp]
lemma matO_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (i j : Fin n_D) :
    matO K u t i j =
      PositiveSystem.causalReadoutSeq u (t i)
        (fun s ↦ PositiveSystem.causalReadoutSeq u (t j) (RKHS.kernelSection K s)) := by rfl

/-- Under `VanishesBefore u t_min`, `matO` expands to the finite double sum
$\sum_{s_1} \sum_{s_2} u(t_i - s_1) K(s_1, s_2) u(t_j - s_2)$. -/
theorem matO_eq_double_sum {n_D : ℕ} (K : ℕ → ℕ → ℝ) {u : ℤ → ℝ} {t_min : ℤ}
    (hu : VanishesBefore u t_min) (t : Fin n_D → ℤ) (i j : Fin n_D) :
    matO K u t i j =
      ∑ s₁ ∈ Finset.range (t i + 1 - t_min).toNat,
        ∑ s₂ ∈ Finset.range (t j + 1 - t_min).toNat,
          u (t i - s₁) * K s₁ s₂ * u (t j - s₂) := by
  rw [matO_apply, PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu.2 (t i)]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu.2 (t j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [RKHS.kernelSection_apply]
  ring

/-- Symmetry of `matO` for any symmetric kernel (in particular any Mercer kernel) and finite-past
input $u$, reconciling $L_{t_i}^u(L_{t_j}^u(\mathbb{k})) = L_{t_j}^u(L_{t_i}^u(\mathbb{k}))$. -/
theorem matO_symm {n_D : ℕ} {K : ℕ → ℕ → ℝ} (hK : ∀ s₁ s₂, K s₁ s₂ = K s₂ s₁)
    {u : ℤ → ℝ} {t_min : ℤ} (hu : VanishesBefore u t_min) (t : Fin n_D → ℤ)
    (i j : Fin n_D) :
    matO K u t i j = matO K u t j i := by
  rw [matO_eq_double_sum K hu t i j, matO_eq_double_sum K hu t j i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [hK s₁ s₂]
  ring

/-- Under `VanishesBefore D.u t_min` and `RKHS.IsSeqRKHS K H`, `matO K D.u D.t i j` equals the
feature Gram inner product $\langle \varphi_i, \varphi_j \rangle_H$. -/
theorem matO_eq_inner_representerPhi {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (i j : Fin n_D) :
    matO K D.u D.t i j = ⟪representerPhi H D t_min i, representerPhi H D t_min j⟫_ℝ := by
  rw [matO_eq_double_sum K hu D.t i j, representerPhi_def, representerPhi_def, sum_inner]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RKHS.inner_seqKerFun_seqKerFun hKH]
  simp only [conj_trivial]
  ring

/-- Cross-evaluation matrix $L \in \mathbb{R}^{n_{\mathscr{D}} \times (m + 1)}$ with entries
$L_{i, j} = L_{t_i}^u(\mathbb{k}_j)$. -/
noncomputable def matL {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) : Matrix (Fin n_D) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq u (t i) (RKHS.kernelSection K j.1)

theorem matL_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (m : ℕ) :
    matL K u t m =
      Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq u (t i) (RKHS.kernelSection K j.1) := by
  rfl

@[simp]
lemma matL_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (m : ℕ)
    (i : Fin n_D) (j : Fin (m + 1)) :
    matL K u t m i j = PositiveSystem.causalReadoutSeq u (t i) (RKHS.kernelSection K j.1) := by rfl

/-- Truncated kernel Gram matrix $K \in \mathbb{R}^{(m + 1) \times (m + 1)}$ with entries
$K_{i, j} = \mathbb{k}(i, j)$ for $0 \le i, j \le m$. -/
def matK (K : ℕ → ℕ → ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ K i.1 j.1

theorem matK_def (K : ℕ → ℕ → ℝ) (m : ℕ) :
    matK K m = Matrix.of fun i j ↦ K i.1 j.1 := by rfl

@[simp]
lemma matK_apply (K : ℕ → ℕ → ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    matK K m i j = K i.1 j.1 := by rfl

/-- Measured output vector $y = [y_{t_i}]_{i=0}^{n_{\mathscr{D}} - 1} \in
\mathbb{R}^{n_{\mathscr{D}}}$. -/
def vecY {n_D : ℕ} (D : IdentificationData n_D) : Fin n_D → ℝ := D.y

theorem vecY_def {n_D : ℕ} (D : IdentificationData n_D) : vecY D = D.y := by rfl

@[simp]
lemma vecY_apply {n_D : ℕ} (D : IdentificationData n_D) (i : Fin n_D) :
    vecY D i = D.y i := by rfl

/-- Dominant-mode causal readout vector $b = [L_{t_i}^u(f_\rho)]_{i=0}^{n_{\mathscr{D}} - 1} \in
\mathbb{R}^{n_{\mathscr{D}}}$. -/
noncomputable def vecB {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) : Fin n_D → ℝ :=
  fun i ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ)

theorem vecB_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) :
    vecB D ρ = fun i ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) := by rfl

@[simp]
lemma vecB_apply {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (i : Fin n_D) :
    vecB D ρ i = PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) := by rfl

/-- Truncated dominant-mode vector $c = [\rho^j]_{j=0}^m \in \mathbb{R}^{m + 1}$. -/
def vecC (ρ : ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  fun j ↦ ρ ^ j.1

theorem vecC_def (ρ : ℝ) (m : ℕ) : vecC ρ m = fun j ↦ ρ ^ j.1 := by rfl

@[simp]
lemma vecC_apply (ρ : ℝ) (m : ℕ) (j : Fin (m + 1)) : vecC ρ m j = ρ ^ j.1 := by rfl

/-- Lower-triangular/Toeplitz input matrix $T_u \in \mathbb{R}^{n_{\mathscr{D}} \times
n_{\mathscr{D}}}$ with entries $(T_u)_{i, j} = u_{i - j}$. -/
def toeplitzInput (u : ℤ → ℝ) (n_D : ℕ) : Matrix (Fin n_D) (Fin n_D) ℝ :=
  Matrix.of fun i j ↦ u ((i.1 : ℤ) - (j.1 : ℤ))

theorem toeplitzInput_def (u : ℤ → ℝ) (n_D : ℕ) :
    toeplitzInput u n_D = Matrix.of fun i j ↦ u ((i.1 : ℤ) - (j.1 : ℤ)) := by rfl

@[simp]
lemma toeplitzInput_apply (u : ℤ → ℝ) (n_D : ℕ) (i j : Fin n_D) :
    toeplitzInput u n_D i j = u ((i.1 : ℤ) - (j.1 : ℤ)) := by rfl

/-- Rectangular truncated kernel matrix $K_{n_1, n_2} \in \mathbb{R}^{n_1 \times n_2}$ with
entries $(K_{n_1, n_2})_{i, j} = \mathbb{k}(i, j)$. -/
def truncKernelMatrix (K : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦ K i.1 j.1

theorem truncKernelMatrix_def (K : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) :
    truncKernelMatrix K n₁ n₂ = Matrix.of fun i j ↦ K i.1 j.1 := by rfl

@[simp]
lemma truncKernelMatrix_apply (K : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) (i : Fin n₁) (j : Fin n₂) :
    truncKernelMatrix K n₁ n₂ i j = K i.1 j.1 := by rfl

/-- First $n_{\mathscr{D}}$ coordinates $[x_0, \dots, x_{n_{\mathscr{D}} - 1}]^\top$ of a
parameter vector $x \in \mathbb{R}^{n_{\mathscr{D}} + (m + 1)}$. -/
def xData {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) : Fin n_D → ℝ :=
  fun i ↦ x (Fin.castAdd (m + 1) i)

/-- Last $m + 1$ coordinates $[x_{n_{\mathscr{D}}}, \dots, x_{n_{\mathscr{D}} + m}]^\top$ of a
parameter vector $x \in \mathbb{R}^{n_{\mathscr{D}} + (m + 1)}$. -/
def xPos {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) : Fin (m + 1) → ℝ :=
  fun s ↦ x (Fin.natAdd n_D s)

/-- Concatenation of $x_1 \in \mathbb{R}^{n_{\mathscr{D}}}$ and $x_2 \in \mathbb{R}^{m + 1}$ into
a parameter vector in $\mathbb{R}^{n_{\mathscr{D}} + (m + 1)}$. -/
def joinParamVec {n_D m : ℕ} (x₁ : Fin n_D → ℝ) (x₂ : Fin (m + 1) → ℝ) :
    Fin (n_D + (m + 1)) → ℝ :=
  Fin.addCases x₁ x₂

theorem xData_def {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) :
    xData x = fun i ↦ x (Fin.castAdd (m + 1) i) := by rfl

theorem xPos_def {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) :
    xPos x = fun s ↦ x (Fin.natAdd n_D s) := by rfl

theorem joinParamVec_def {n_D m : ℕ} (x₁ : Fin n_D → ℝ) (x₂ : Fin (m + 1) → ℝ) :
    joinParamVec x₁ x₂ = Fin.addCases x₁ x₂ := by rfl

@[simp]
lemma xData_apply {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) (i : Fin n_D) :
    xData x i = x (Fin.castAdd (m + 1) i) := by rfl

@[simp]
lemma xPos_apply {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) (s : Fin (m + 1)) :
    xPos x s = x (Fin.natAdd n_D s) := by rfl

@[simp]
lemma xData_joinParamVec {n_D m : ℕ} (x₁ : Fin n_D → ℝ) (x₂ : Fin (m + 1) → ℝ) :
    xData (joinParamVec x₁ x₂) = x₁ := by
  ext i
  simp [joinParamVec_def]

@[simp]
lemma xPos_joinParamVec {n_D m : ℕ} (x₁ : Fin n_D → ℝ) (x₂ : Fin (m + 1) → ℝ) :
    xPos (joinParamVec x₁ x₂) = x₂ := by
  ext s
  simp [joinParamVec_def]

@[simp]
lemma joinParamVec_xData_xPos {n_D m : ℕ} (x : Fin (n_D + (m + 1)) → ℝ) :
    joinParamVec (xData x) (xPos x) = x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) k <;> simp [joinParamVec_def]

/-- Horizontal block prediction matrix $\begin{bmatrix} O & L \end{bmatrix} \in
\mathbb{R}^{n_{\mathscr{D}} \times (n_{\mathscr{D}} + m + 1)}$. -/
noncomputable def qpPredMatrix {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) : Matrix (Fin n_D) (Fin (n_D + (m + 1))) ℝ :=
  Matrix.of fun i ↦ Fin.addCases (fun j ↦ matO K u t i j) (fun s ↦ matL K u t m i s)

theorem qpPredMatrix_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (m : ℕ) :
    qpPredMatrix K u t m =
      Matrix.of fun i ↦ Fin.addCases (fun j ↦ matO K u t i j) (fun s ↦ matL K u t m i s) := by
  rfl

@[simp]
lemma qpPredMatrix_mulVec {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    qpPredMatrix K u t m *ᵥ x = matO K u t *ᵥ xData x + matL K u t m *ᵥ xPos x := by
  ext i
  simp [qpPredMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_add, xData_apply, xPos_apply]

/-- Horizontal block positivity constraint matrix $\begin{bmatrix} L^\top & K \end{bmatrix} \in
\mathbb{R}^{(m + 1) \times (n_{\mathscr{D}} + m + 1)}$. -/
noncomputable def qpPosMatrix {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) : Matrix (Fin (m + 1)) (Fin (n_D + (m + 1))) ℝ :=
  Matrix.of fun s ↦ Fin.addCases (fun i ↦ (matL K u t m)ᵀ s i) (fun r ↦ matK K m s r)

theorem qpPosMatrix_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (m : ℕ) :
    qpPosMatrix K u t m =
      Matrix.of fun s ↦ Fin.addCases (fun i ↦ (matL K u t m)ᵀ s i) (fun r ↦ matK K m s r) := by
  rfl

@[simp]
lemma qpPosMatrix_mulVec {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    qpPosMatrix K u t m *ᵥ x = (matL K u t m)ᵀ *ᵥ xData x + matK K m *ᵥ xPos x := by
  ext s
  simp [qpPosMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_add, xData_apply, xPos_apply]

/-- Symmetric $2 \times 2$ block regularization Gram matrix
$\begin{bmatrix} O & L \\ L^\top & K \end{bmatrix} \in
\mathbb{R}^{(n_{\mathscr{D}} + m + 1) \times (n_{\mathscr{D}} + m + 1)}$. -/
noncomputable def qpGramMatrix {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) : Matrix (Fin (n_D + (m + 1))) (Fin (n_D + (m + 1))) ℝ :=
  Matrix.of <| Fin.addCases
    (fun i ↦ Fin.addCases (fun j ↦ matO K u t i j) (fun s ↦ matL K u t m i s))
    (fun s ↦ Fin.addCases (fun i ↦ (matL K u t m)ᵀ s i) (fun r ↦ matK K m s r))

theorem qpGramMatrix_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (m : ℕ) :
    qpGramMatrix K u t m =
      Matrix.of (Fin.addCases
        (fun i ↦ Fin.addCases (fun j ↦ matO K u t i j) (fun s ↦ matL K u t m i s))
        (fun s ↦ Fin.addCases (fun i ↦ (matL K u t m)ᵀ s i) (fun r ↦ matK K m s r))) := by rfl

/-- Block quadratic form expansion of $x^\top \begin{bmatrix} O & L \\ L^\top & K \end{bmatrix}
x$ in terms of `xData x` and `xPos x`. -/
theorem qpGramMatrix_quadForm {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    dotProduct x (qpGramMatrix K u t m *ᵥ x) =
      dotProduct (xData x) (matO K u t *ᵥ xData x) +
        dotProduct (xData x) (matL K u t m *ᵥ xPos x) +
        dotProduct (xPos x) ((matL K u t m)ᵀ *ᵥ xData x) +
        dotProduct (xPos x) (matK K m *ᵥ xPos x) := by
  simp only [qpGramMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.of_apply,
    Fin.addCases_left, Fin.addCases_right, xData_apply, xPos_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- RKHS element $\sum_{i=0}^{n_{\mathscr{D}} - 1} x_i \varphi_i + \sum_{s=0}^m x_{n_{\mathscr{D}}
+ s} \mathbb{k}_s \in H$ reconstructed from parameter vector $x \in \mathbb{R}^{n_{\mathscr{D}} +
m + 1}$. -/
noncomputable def reconstructH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) : H :=
  (∑ i : Fin n_D, xData x i • representerPhi H D t_min i) +
    ∑ s : Fin (m + 1), xPos x s • RKHS.seqKerFun H s.1

theorem reconstructH_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    reconstructH H D t_min m x =
      (∑ i : Fin n_D, xData x i • representerPhi H D t_min i) +
        ∑ s : Fin (m + 1), xPos x s • RKHS.seqKerFun H s.1 := by rfl

/-- Parametric impulse response sequence $h_t^{(m)} = \sum_{i=0}^{n_{\mathscr{D}} - 1} x_i
L_{t_i}^u(\mathbb{k}_t) + \sum_{s=0}^m x_{n_{\mathscr{D}} + s} \mathbb{k}_s(t)$ (with repaired
upper summation limit $n_{\mathscr{D}} - 1$). -/
noncomputable def reconstructSeq {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) (t : ℕ) : ℝ :=
  (∑ i : Fin n_D,
      x (Fin.castAdd (m + 1) i) * PositiveSystem.causalReadoutSeq D.u (D.t i)
        (RKHS.kernelSection K t)) +
    ∑ s : Fin (m + 1), x (Fin.natAdd n_D s) * K s.1 t

theorem reconstructSeq_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D) (m : ℕ)
    (x : Fin (n_D + (m + 1)) → ℝ) (t : ℕ) :
    reconstructSeq K D m x t =
      (∑ i : Fin n_D,
          x (Fin.castAdd (m + 1) i) * PositiveSystem.causalReadoutSeq D.u (D.t i)
            (RKHS.kernelSection K t)) +
        ∑ s : Fin (m + 1), x (Fin.natAdd n_D s) * K s.1 t := by rfl

@[simp]
lemma reconstructSeq_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D) (m : ℕ)
    (x : Fin (n_D + (m + 1)) → ℝ) (t : ℕ) :
    reconstructSeq K D m x t =
      (∑ i : Fin n_D,
          x (Fin.castAdd (m + 1) i) * PositiveSystem.causalReadoutSeq D.u (D.t i)
            (RKHS.kernelSection K t)) +
        ∑ s : Fin (m + 1), x (Fin.natAdd n_D s) * K s.1 t := by rfl

/-- Pointwise evaluation of `reconstructH H D t_min m x` at $t \in \mathbb{N}$ equals
`reconstructSeq K D m x t` whenever `RKHS.IsSeqRKHS K H` and `VanishesBefore D.u t_min`. -/
theorem reconstructH_apply {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) (t : ℕ) :
    reconstructH H D t_min m x t = reconstructSeq K D m x t := by
  rw [← RKHS.inner_seqKerFun (reconstructH H D t_min m x) t, reconstructH_def, inner_add_left,
    sum_inner, sum_inner, reconstructSeq_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, real_inner_comm, inner_representerPhi D hu _ i]
    simp only [conj_trivial, xData_apply]
    congr 2
    ext s
    rw [RKHS.seqKerFun_apply hKH t s, RKHS.kernelSection_apply]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_left, RKHS.inner_seqKerFun_seqKerFun hKH]
    simp [xPos_apply]

/-- Verbatim upper-index-$n_{\mathscr{D}}$ summation formula $\sum_{i=0}^{n_{\mathscr{D}}} x_i
L_{t_i}^u(\mathbb{k}_t) + \sum_{s=0}^m x_{n_{\mathscr{D}} + s} \mathbb{k}_s(t)$ on an extended
sampling schedule `tExt : Fin (n_D + 1) → ℤ`, retained for errata analysis. -/
noncomputable def reconstructSeqVerbatim {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ)
    (tExt : Fin (n_D + 1) → ℤ) (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) (t : ℕ) : ℝ :=
  (∑ i : Fin (n_D + 1),
      x (Fin.castLE (by omega) i) * PositiveSystem.causalReadoutSeq u (tExt i)
        (RKHS.kernelSection K t)) +
    ∑ s : Fin (m + 1), x (Fin.natAdd n_D s) * K s.1 t

theorem reconstructSeqVerbatim_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ)
    (tExt : Fin (n_D + 1) → ℤ) (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) (t : ℕ) :
    reconstructSeqVerbatim K u tExt m x t =
      (∑ i : Fin (n_D + 1),
          x (Fin.castLE (by omega) i) * PositiveSystem.causalReadoutSeq u (tExt i)
            (RKHS.kernelSection K t)) +
        ∑ s : Fin (m + 1), x (Fin.natAdd n_D s) * K s.1 t := by rfl

/-- Objective function $\|y - b a - [O\ L] x\|_2^2 + \lambda x^\top \begin{bmatrix} O & L \\
L^\top & K \end{bmatrix} x$ of the finite-dimensional convex quadratic program. -/
noncomputable def qpObjective {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ lam : ℝ) (m : ℕ) (a : ℝ) (x : Fin (n_D + (m + 1)) → ℝ) : ℝ :=
  (∑ i : Fin n_D, (vecY D i - a * vecB D ρ i - (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
    lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x)

theorem qpObjective_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D) (ρ lam : ℝ)
    (m : ℕ) (a : ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    qpObjective K D ρ lam m a x =
      (∑ i : Fin n_D, (vecY D i - a * vecB D ρ i - (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) := by rfl

/-- Feasibility predicate $[L^\top\ K] x + c a \ge 0$ and $a \ge a_{\min}$ of the
finite-dimensional convex quadratic program. -/
def IsQPFeasible {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (ρ a_min : ℝ)
    (m : ℕ) (a : ℝ) (x : Fin (n_D + (m + 1)) → ℝ) : Prop :=
  (∀ s : Fin (m + 1), 0 ≤ (qpPosMatrix K u t m *ᵥ x) s + a * vecC ρ m s) ∧ a_min ≤ a

theorem isQPFeasible_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ)
    (ρ a_min : ℝ) (m : ℕ) (a : ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    IsQPFeasible K u t ρ a_min m a x =
      ((∀ s : Fin (m + 1), 0 ≤ (qpPosMatrix K u t m *ᵥ x) s + a * vecC ρ m s) ∧ a_min ≤ a) := by
  rfl

@[simp]
lemma isQPFeasible_iff {n_D : ℕ} {K : ℕ → ℕ → ℝ} {u : ℤ → ℝ} {t : Fin n_D → ℤ}
    {ρ a_min : ℝ} {m : ℕ} {a : ℝ} {x : Fin (n_D + (m + 1)) → ℝ} :
    IsQPFeasible K u t ρ a_min m a x ↔
      (∀ s : Fin (m + 1), 0 ≤ (qpPosMatrix K u t m *ᵥ x) s + a * vecC ρ m s) ∧ a_min ≤ a := by
  rfl

/-- Initial constraint horizon $t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$ (clamped to
$\mathbb{N}$ and returning $0$ when $n_{\mathscr{D}} = 0$) in the iterative identification
algorithm. -/
def algInitHorizon {n_D : ℕ} (t : Fin n_D → ℤ) (t_min : ℤ) : ℕ :=
  if h : 0 < n_D then (t ⟨n_D - 1, Nat.sub_lt h zero_lt_one⟩ - t_min + 1).toNat else 0

theorem algInitHorizon_def {n_D : ℕ} (t : Fin n_D → ℤ) (t_min : ℤ) :
    algInitHorizon t t_min =
      if h : 0 < n_D then (t ⟨n_D - 1, Nat.sub_lt h zero_lt_one⟩ - t_min + 1).toNat else 0 := by
  rfl

/-- Infinite-horizon stopping condition $\forall s \in \mathbb{N}, g_s^{(m)} \ge 0$ of the
iterative positivity identification scheme. -/
def IsPosiIDStopping (g : ℕ → ℝ) : Prop :=
  ∀ s : ℕ, 0 ≤ g s

theorem isPosiIDStopping_def (g : ℕ → ℝ) :
    IsPosiIDStopping g = (∀ s : ℕ, 0 ≤ g s) := by rfl

@[simp]
lemma isPosiIDStopping_iff {g : ℕ → ℝ} :
    IsPosiIDStopping g ↔ ∀ s : ℕ, 0 ≤ g s := by rfl

/-- Finite-horizon verifiable stopping test $\forall s < m_0, g_s^{(m)} \ge 0$ up to the
logarithmic bound $m_0$. -/
def IsPosiIDStoppingUpTo (m₀ : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ s < m₀, 0 ≤ g s

theorem isPosiIDStoppingUpTo_def (m₀ : ℕ) (g : ℕ → ℝ) :
    IsPosiIDStoppingUpTo m₀ g = (∀ s < m₀, 0 ≤ g s) := by rfl

@[simp]
lemma isPosiIDStoppingUpTo_iff {m₀ : ℕ} {g : ℕ → ℝ} :
    IsPosiIDStoppingUpTo m₀ g ↔ ∀ s < m₀, 0 ≤ g s := by rfl

/-- Single iteration update $m \mapsto m$ if the stopping criterion holds at $m$, else
$m \mapsto m + \Delta_m$. -/
noncomputable def posiIDStep (Δ_m : ℕ) (isStop : ℕ → Prop) (m : ℕ) : ℕ :=
  @ite _ (isStop m) (Classical.propDecidable (isStop m)) m (m + Δ_m)

theorem posiIDStep_def (Δ_m : ℕ) (isStop : ℕ → Prop) (m : ℕ) :
    posiIDStep Δ_m isStop m =
      @ite _ (isStop m) (Classical.propDecidable (isStop m)) m (m + Δ_m) := by rfl

@[simp]
lemma posiIDStep_of_stop {Δ_m : ℕ} {isStop : ℕ → Prop} {m : ℕ} (h : isStop m) :
    posiIDStep Δ_m isStop m = m := by
  classical
  rw [posiIDStep_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

@[simp]
lemma posiIDStep_of_not_stop {Δ_m : ℕ} {isStop : ℕ → Prop} {m : ℕ} (h : ¬ isStop m) :
    posiIDStep Δ_m isStop m = m + Δ_m := by
  classical
  rw [posiIDStep_def, ite_eq_right_iff.mpr fun hs ↦ absurd hs h]

/-- Constraint horizon $m_k$ after $k$ iterations of the iterative positivity identification loop
starting from `m_init`. -/
noncomputable def posiIDIter (Δ_m : ℕ) (isStop : ℕ → Prop) (m_init : ℕ) (k : ℕ) : ℕ :=
  (posiIDStep Δ_m isStop)^[k] m_init

theorem posiIDIter_def (Δ_m : ℕ) (isStop : ℕ → Prop) (m_init : ℕ) (k : ℕ) :
    posiIDIter Δ_m isStop m_init k = (posiIDStep Δ_m isStop)^[k] m_init := by rfl

@[simp]
lemma posiIDIter_zero (Δ_m : ℕ) (isStop : ℕ → Prop) (m_init : ℕ) :
    posiIDIter Δ_m isStop m_init 0 = m_init := by rfl

@[simp]
lemma posiIDIter_succ (Δ_m : ℕ) (isStop : ℕ → Prop) (m_init k : ℕ) :
    posiIDIter Δ_m isStop m_init (k + 1) =
      posiIDStep Δ_m isStop (posiIDIter Δ_m isStop m_init k) :=
  Function.iterate_succ_apply' (posiIDStep Δ_m isStop) k m_init

/-- Cross-validation mean squared prediction error
$v(\theta) = \frac{1}{|\mathcal{I}_{\mathrm{V}}|} \sum_{i \in \mathcal{I}_{\mathrm{V}}}
(y_{t_i} - a L_{t_i}^u(f_\rho) - L_{t_i}^u(h))^2$ on validation index set
$\mathcal{I}_{\mathrm{V}}$. -/
noncomputable def validationMetric {n_D : ℕ} (D : IdentificationData n_D)
    (I_V : Finset (Fin n_D)) (ρ a : ℝ) (h : ℕ → ℝ) : ℝ :=
  ((I_V.card : ℝ))⁻¹ *
    ∑ i ∈ I_V,
      (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) -
        PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2

theorem validationMetric_def {n_D : ℕ} (D : IdentificationData n_D) (I_V : Finset (Fin n_D))
    (ρ a : ℝ) (h : ℕ → ℝ) :
    validationMetric D I_V ρ a h =
      ((I_V.card : ℝ))⁻¹ *
        ∑ i ∈ I_V,
          (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) -
            PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2 := by rfl

end Papers.arxiv_2111_00407
