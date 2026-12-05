module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Czornik, Evgenii Makarov, Michal
   Niezabitowski, Svetlana Popova, Vasilii Zaitsev, "Lyapunov spectra behavior for linear
   discrete-time systems under small perturbations", arXiv:2106.14691 (v1),
   https://arxiv.org/abs/2106.14691, DOI: https://doi.org/10.1109/ACCESS.2022.3189566. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LyapunovSpectrum.Basic
public import PaperLib.Dynamics.LyapunovSpectrum.Perturbation
public import PaperLib.Dynamics.LyapunovSpectrum.Spectrum
public import PaperLib.Dynamics.LyapunovSpectrum.SubspaceAngle
public import Mathlib.Data.PNat.Interval

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Broken-Away Solutions and Splitted Discrete-Time Systems

Formalization under standard Lean axioms of the angular separation and splitness theory for
discrete-time nonautonomous linear systems $x(n + 1) = A(n)\,x(n)$ ($n \in \mathbb{N}^+$) on
$\mathbb{R}^s$ (`EuclideanSpace ℝ (Fin s)`), following Section 4 (``) of Czornik,
Makarov, Niezabitowski, Popova, and Zaitsev (`arXiv:2106.14691v1`).

## Main declarations

- `Papers.arxiv_2106_14691.fssSpanExcept`, `fssAngle`, `angleSet`, `anglePrefixFinset`,
  `anglePrefixCount`, `anglePrefixFreq`, `expAvg`, `IsRealizingSeq`: complementary subspaces
  $V_i(n)$, angles $\varphi_i(n)$, sets $\Gamma_i^\gamma(\sigma)$, counts $N_i^\gamma(k; \sigma)$,
  frequencies $g_i^\gamma(k; \sigma)$, exponential averages $f_i(k; \sigma)$, and realizing
  subsequences.
- `Papers.arxiv_2106_14691.IsSigmaBrokenAway`, `isSigmaBrokenAway_iff_isRealizingSeq`,
  `IsSigmaSplitted`, `isSigmaBrokenAway_of_isSigmaBrokenAway`, `isSigmaSplitted_of_isSigmaSplitted`,
  `IsBrokenAway`, `IsSplittedFSS`, `isSplittedFSS_iff_forall_brokenAway`, `IsSplitted`:
  $\sigma$-broken-away solutions, $\sigma$-splitted FSS, step-size independence, and splitted
  systems.
- `Papers.arxiv_2106_14691.jordanShearSeq`, `isLyapunovSeq_jordanShearSeq`,
  `transitionMatrix_jordanShearSeq`, `not_isSplittedFSS_jordanShearSeq`,
  `not_isSplitted_jordanShearSeq`: unipotent $2 \times 2$ shear non-splitted example.
- `Papers.arxiv_2106_14691.isBrokenAway_lyapTransform`, `isSplittedFSS_lyapTransform`,
  `isSplitted_lyapTransform`, `isNormalFSS_solOfInit_single_of_diag`,
  `fssAngle_solOfInit_single_of_diag`, `isSplitted_of_diag`, `isSplitted_of_lyapTransform_diag`:
  Lyapunov transformation invariance (`Dynamics.lyapTransformSeq`) and diagonal systems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14691v1`), Section 4
(``), lines 655–1098 (Definition `\ref{ras4l}`, Theorem `\ref{Tw1}`, Corollary
`\ref{Cor1}`, Definition 4.4, Example 4.5, Definition 4.6, Theorem 4.7, Corollary 4.8, and Remark
`\ref{R1}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2106_14691

section AngleAndFrequency

/-- The linear span $V_i(n) = \mathrm{span}\{\Phi_j(n) : j \neq i\}$ of all solutions in a family
`Φ` except the `i`-th solution at time `n : ℕ+`. -/
noncomputable def fssSpanExcept {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (n : ℕ+) : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
  Submodule.span ℝ (Set.range fun j : { j : Fin s // j ≠ i } ↦ Φ j.1 n)

/-- Definitional unfolding of `fssSpanExcept`. -/
lemma fssSpanExcept_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (i : Fin s) (n : ℕ+) :
    fssSpanExcept Φ i n =
      Submodule.span ℝ (Set.range fun j : { j : Fin s // j ≠ i } ↦ Φ j.1 n) := rfl

/-- The angle $\varphi_i(n) = \sphericalangle(\Phi_i(n); V_i(n))$ between `Φ i n` and the span
`fssSpanExcept Φ i n` of the remaining solutions at time `n : ℕ+`. -/
noncomputable def fssAngle {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (n : ℕ+) : ℝ :=
  InnerProductGeometry.subspaceAngle (Φ i n) (fssSpanExcept Φ i n)

/-- Definitional unfolding of `fssAngle`. -/
lemma fssAngle_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (i : Fin s) (n : ℕ+) :
    fssAngle Φ i n = InnerProductGeometry.subspaceAngle (Φ i n) (fssSpanExcept Φ i n) := rfl

/-- The set $\Gamma_i^\gamma(\sigma) = \{ j \in \mathbb{N}^+ \mid \varphi_i(j\sigma) \ge \gamma \}$
of step-`σ` indices at which the `i`-th solution has angle at least `γ` from the remaining
solutions. -/
def angleSet {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (σ : ℕ+) : Set ℕ+ := { j : ℕ+ | γ ≤ fssAngle Φ i (j * σ) }

/-- Definitional unfolding of `angleSet`. -/
lemma angleSet_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (i : Fin s) (γ : ℝ)
    (σ : ℕ+) : angleSet Φ i γ σ = { j : ℕ+ | γ ≤ fssAngle Φ i (j * σ) } := rfl

/-- Membership characterization for `angleSet`. -/
@[simp] theorem mem_angleSet_iff {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (σ j : ℕ+) : j ∈ angleSet Φ i γ σ ↔ γ ≤ fssAngle Φ i (j * σ) := Iff.rfl

/-- The finite prefix $\Gamma_i^\gamma(k; \sigma) = \Gamma_i^\gamma(\sigma) \cap \{1, \dots, k\}$
as a `Finset ℕ+`. -/
noncomputable def anglePrefixFinset {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : Finset ℕ+ := by
  classical exact (Finset.Icc (1 : ℕ+) k).filter fun j ↦ j ∈ angleSet Φ i γ σ

/-- Definitional unfolding of `anglePrefixFinset`. -/
lemma anglePrefixFinset_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : anglePrefixFinset Φ i γ k σ =
      @Finset.filter ℕ+ (fun j ↦ j ∈ angleSet Φ i γ σ) (Classical.decPred _)
        (Finset.Icc (1 : ℕ+) k) := rfl

/-- Membership characterization for `anglePrefixFinset`. -/
@[simp] theorem mem_anglePrefixFinset_iff {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ j : ℕ+) :
    j ∈ anglePrefixFinset Φ i γ k σ ↔ j ≤ k ∧ γ ≤ fssAngle Φ i (j * σ) := by
  classical have hj1 : (1 : ℕ+) ≤ j := j.pos; simp [anglePrefixFinset, Finset.mem_Icc, hj1]

/-- The prefix count $N_i^\gamma(k; \sigma) = \#\Gamma_i^\gamma(k; \sigma)$. -/
noncomputable def anglePrefixCount {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : ℕ := (anglePrefixFinset Φ i γ k σ).card

/-- Definitional unfolding of `anglePrefixCount`. -/
lemma anglePrefixCount_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) :
    anglePrefixCount Φ i γ k σ = (anglePrefixFinset Φ i γ k σ).card := rfl

/-- The relative frequency $g_i^\gamma(k; \sigma) = N_i^\gamma(k; \sigma) / k$ of indices up to
`k` where $\varphi_i(j\sigma) \ge \gamma$. -/
noncomputable def anglePrefixFreq {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : ℝ := (anglePrefixCount Φ i γ k σ : ℝ) / (k : ℝ)

/-- Definitional unfolding of `anglePrefixFreq`. -/
lemma anglePrefixFreq_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) :
    anglePrefixFreq Φ i γ k σ = (anglePrefixCount Φ i γ k σ : ℝ) / (k : ℝ) := rfl

/-- The step-`σ` exponential growth average
$f_i(k; \sigma) = \frac{\log \|\Phi_i(k\sigma)\|}{k\sigma}$. -/
noncomputable def expAvg {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (k σ : ℕ+) : ℝ := Real.log ‖Φ i (k * σ)‖ / ((k * σ : ℕ+) : ℝ)

/-- Definitional unfolding of `expAvg`. -/
lemma expAvg_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (i : Fin s) (k σ : ℕ+) :
    expAvg Φ i k σ = Real.log ‖Φ i (k * σ)‖ / ((k * σ : ℕ+) : ℝ) := rfl

/-- Predicate stating that `n : ℕ+ → ℕ+` is a realizing sequence for `x`, i.e., `n` is strictly
increasing and $\frac{\log \|x(n_k)\|}{n_k}$ converges to `Dynamics.lyapExp x`. -/
def IsRealizingSeq {s : ℕ} (x : ℕ+ → EuclideanSpace ℝ (Fin s)) (n : ℕ+ → ℕ+) : Prop :=
  StrictMono n ∧ Filter.Tendsto
    (fun k : ℕ+ ↦ Real.log ‖x (n k)‖ / (n k : ℝ)) Filter.atTop (𝓝 (Dynamics.lyapExp x))

/-- Definitional unfolding of `IsRealizingSeq`. -/
lemma isRealizingSeq_def {s : ℕ} (x : ℕ+ → EuclideanSpace ℝ (Fin s)) (n : ℕ+ → ℕ+) :
    IsRealizingSeq x n ↔ StrictMono n ∧ Filter.Tendsto
      (fun k : ℕ+ ↦ Real.log ‖x (n k)‖ / (n k : ℝ)) Filter.atTop (𝓝 (Dynamics.lyapExp x)) :=
  Iff.rfl

private lemma card_Icc_pnat (m : ℕ+) : (Finset.Icc (1 : ℕ+) m).card = (m : ℕ) := by
  have hnat : (Finset.Icc (1 : ℕ) (m : ℕ)).card = (m : ℕ) := by simp
  rw [← hnat]
  exact Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨j.pos, (Finset.mem_Icc.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, (Finset.mem_Icc.mp hn).1⟩, Finset.mem_Icc.mpr
      ⟨Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).1,
       Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).2⟩, rfl⟩)

private lemma anglePrefixCount_le {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : anglePrefixCount Φ i γ k σ ≤ (k : ℕ) := by
  classical exact (Finset.card_filter_le _ _).trans_eq (card_Icc_pnat k)

private lemma anglePrefixFreq_nonneg {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : 0 ≤ anglePrefixFreq Φ i γ k σ := by
  rw [anglePrefixFreq]; positivity

private lemma anglePrefixFreq_le_one {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) (γ : ℝ) (k σ : ℕ+) : anglePrefixFreq Φ i γ k σ ≤ 1 := by
  rw [anglePrefixFreq, div_le_one (Nat.cast_pos.mpr k.pos)]
  exact_mod_cast anglePrefixCount_le Φ i γ k σ

end AngleAndFrequency

section BrokenAwayAndSplitted

/-- A solution `Φ j` in a fundamental system `Φ` is `σ`-broken away from the remaining solutions
if there exist `γ ∈ (0, π / 2]` and a realizing sequence `(k n * σ)` of `Φ j` along which
`anglePrefixFreq Φ j γ (k n) σ` converges to a strictly positive limit `ρ > 0`. -/
def IsSigmaBrokenAway {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (j : Fin s) (σ : ℕ+) : Prop :=
  ∃ γ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), ∃ k : ℕ+ → ℕ+, StrictMono k ∧
    Filter.Tendsto (fun n : ℕ+ ↦ expAvg Φ j (k n) σ) Filter.atTop
      (𝓝 (Dynamics.lyapExp (Φ j))) ∧
    ∃ ρ > 0, Filter.Tendsto (fun n : ℕ+ ↦ anglePrefixFreq Φ j γ (k n) σ) Filter.atTop (𝓝 ρ)

/-- Definitional unfolding of `IsSigmaBrokenAway`. -/
lemma isSigmaBrokenAway_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (j : Fin s)
    (σ : ℕ+) :
    IsSigmaBrokenAway Φ j σ ↔ ∃ γ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), ∃ k : ℕ+ → ℕ+, StrictMono k ∧
      Filter.Tendsto (fun n : ℕ+ ↦ expAvg Φ j (k n) σ) Filter.atTop
        (𝓝 (Dynamics.lyapExp (Φ j))) ∧
      ∃ ρ > 0, Filter.Tendsto (fun n : ℕ+ ↦ anglePrefixFreq Φ j γ (k n) σ) Filter.atTop (𝓝 ρ) :=
  Iff.rfl

/-- Characterization of `IsSigmaBrokenAway Φ j σ` directly in terms of a realizing sequence
`fun n ↦ k n * σ` (`IsRealizingSeq`). -/
theorem isSigmaBrokenAway_iff_isRealizingSeq {s : ℕ}
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (j : Fin s) (σ : ℕ+) :
    IsSigmaBrokenAway Φ j σ ↔
      ∃ γ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), ∃ k : ℕ+ → ℕ+,
        IsRealizingSeq (Φ j) (fun n ↦ k n * σ) ∧
        ∃ ρ > 0,
          Filter.Tendsto (fun n : ℕ+ ↦ anglePrefixFreq Φ j γ (k n) σ) Filter.atTop (𝓝 ρ) := by
  have hsm : ∀ k : ℕ+ → ℕ+, StrictMono (fun n ↦ k n * σ) ↔ StrictMono k := fun k ↦
    ⟨fun h a b hab ↦ Nat.lt_of_mul_lt_mul_right (show (k a : ℕ) * (σ : ℕ) < (k b : ℕ) * (σ : ℕ)
      from h hab),
     fun hk a b hab ↦ show (k a : ℕ) * (σ : ℕ) < (k b : ℕ) * (σ : ℕ) from
       Nat.mul_lt_mul_of_pos_right (hk hab) σ.pos⟩
  simp only [isSigmaBrokenAway_def, isRealizingSeq_def, expAvg_def, hsm, and_assoc]

/-- A fundamental system of solutions `Φ` is `σ`-splitted if every solution `Φ j` is `σ`-broken
away from the remaining solutions. -/
def IsSigmaSplitted {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (σ : ℕ+) : Prop :=
  ∀ j : Fin s, IsSigmaBrokenAway Φ j σ

/-- Definitional unfolding of `IsSigmaSplitted`. -/
lemma isSigmaSplitted_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (σ : ℕ+) :
    IsSigmaSplitted Φ σ ↔ ∀ j : Fin s, IsSigmaBrokenAway Φ j σ := Iff.rfl

private lemma norm_toEuclideanLin_le {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (v : EuclideanSpace ℝ (Fin s)) : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin s) (n := Fin s)).trans
    LinearMap.toContinuousLinearMap M).le_opNorm v

private lemma tendsto_const_div_pnat_zero (c : ℝ) :
    Tendsto (fun n : ℕ+ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| tendsto_atTop_atTop.mpr fun r ↦
    let ⟨k, hk⟩ := exists_nat_gt r
    ⟨⟨k + 1, Nat.succ_pos k⟩, fun _ hn ↦
      (hk.trans (by exact_mod_cast Nat.lt_succ_self k)).le.trans (Nat.cast_le.mpr hn)⟩

private lemma strictMono_pnat_tendsto_atTop {k : ℕ+ → ℕ+} (hk : StrictMono k) :
    Tendsto k atTop atTop := by
  have hle : ∀ n : ℕ+, (n : ℕ) ≤ (k n : ℕ) := fun n ↦ by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (n : ℕ) = m + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
    induction m generalizing n with
    | zero => rw [hm]; exact (k n).pos
    | succ m ih =>
      let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      have hn' : (n' : ℕ) = m + 1 := rfl
      have hkn : (k n' : ℕ) < (k n : ℕ) := hk (by change (n' : ℕ) < (n : ℕ); omega)
      have ih' := ih n' hn'; omega
  exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (hle n)⟩

private def stepDivSeq (k : ℕ+ → ℕ+) (σ₀ σ : ℕ+) (n : ℕ+) : ℕ+ :=
  ⟨max 1 (((k n : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)), by positivity⟩

private lemma stepDivSeq_spec {k : ℕ+ → ℕ+} (hk : StrictMono k) (σ₀ σ : ℕ+) :
    ∃ N₀ : ℕ+, (∀ n ≥ N₀, (stepDivSeq k σ₀ σ n : ℕ) = ((k n : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)) ∧
      Tendsto (stepDivSeq k σ₀ σ) atTop atTop := by
  have hk_top := strictMono_pnat_tendsto_atTop hk
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hk_top σ
  have hl_eq : ∀ n ≥ N₀, (stepDivSeq k σ₀ σ n : ℕ) = ((k n : ℕ) * (σ₀ : ℕ)) / (σ : ℕ) :=
    fun n hn ↦ by
      have hkn : (σ : ℕ) ≤ (k n : ℕ) := hN₀ n hn
      have hdiv : 1 ≤ ((k n : ℕ) * (σ₀ : ℕ)) / (σ : ℕ) :=
        (Nat.le_div_iff_mul_le σ.pos).mpr (by nlinarith [σ₀.pos])
      simp [stepDivSeq, Nat.max_eq_right hdiv]
  refine ⟨N₀, hl_eq, tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hk_top ⟨(b : ℕ) * (σ : ℕ), mul_pos b.pos σ.pos⟩
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [← PNat.coe_le_coe, hl_eq n (le_trans (le_max_left _ _) hn), Nat.le_div_iff_mul_le σ.pos]
  have hkn : (b : ℕ) * (σ : ℕ) ≤ (k n : ℕ) := hN₁ n (le_trans (le_max_right _ _) hn)
  nlinarith [σ₀.pos]

private lemma exists_strictMono_tendsto_limsup_of_bdd {u : ℕ+ → ℝ} {a b : ℝ}
    (hbound : ∀ n : ℕ+, a ≤ u n ∧ u n ≤ b) {l : ℕ+ → ℕ+} (hl : Tendsto l atTop atTop) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ StrictMono (l ∘ φ) ∧
      Tendsto (fun n : ℕ+ ↦ u (φ n)) atTop (𝓝 (Filter.limsup u atTop)) := by
  classical
  set L : ℝ := Filter.limsup u atTop
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨b, eventually_map.mpr (Eventually.of_forall fun n ↦ (hbound n).2)⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨a, eventually_map.mpr (Eventually.of_forall fun n ↦ (hbound n).1)⟩
  have hstep : ∀ (n : ℕ) (cur : ℕ+),
      ∃ j : ℕ+, cur + 1 ≤ j ∧ l cur < l j ∧ |u j - L| < 1 / ((n : ℝ) + 1) := fun n cur ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    have hfr_abs : ∃ᶠ j in atTop, |u j - L| < 1 / ((n : ℝ) + 1) :=
      ((frequently_lt_of_lt_limsup (u := u) hu_ge.isCoboundedUnder_le
        (sub_lt_self L hε)).and_eventually
        (eventually_lt_of_limsup_lt (u := u) (lt_add_of_pos_right L hε) hu_le)).mono
        fun _ ⟨h1, h2⟩ ↦ abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hev_l : ∀ᶠ j in atTop, l cur < l j :=
      let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hl (l cur + 1)
      eventually_atTop.mpr ⟨N, fun j hj ↦
        lt_of_lt_of_le (by change (l cur : ℕ) < (l cur : ℕ) + 1; omega) (hN j hj)⟩
    exact ((hfr_abs.and_eventually hev_l).and_eventually
      (eventually_ge_atTop (cur + 1))).exists.elim
      fun j ⟨⟨habs, hl_gt⟩, hj_ge⟩ ↦ ⟨j, hj_ge, hl_gt, habs⟩
  let ψ : ℕ → ℕ+ := Nat.rec (Classical.choose (hstep 0 1))
    fun n prev ↦ Classical.choose (hstep (n + 1) prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (by change (ψ n : ℕ) < (ψ n : ℕ) + 1; omega)
      (Classical.choose_spec (hstep (n + 1) (ψ n))).1
  have hlψ_mono : StrictMono (l ∘ ψ) := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hstep (n + 1) (ψ n))).2.1
  let φ : ℕ+ → ℕ+ := fun n ↦ ψ ((n : ℕ) - 1)
  have hsub1 : StrictMono (fun n : ℕ+ ↦ (n : ℕ) - 1) := fun x y hxy ↦ by
    dsimp only; have hx := x.pos; have hxy' : (x : ℕ) < (y : ℕ) := hxy; omega
  refine ⟨φ, hψ_mono.comp hsub1, hlψ_mono.comp hsub1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
  have hn' : N + 1 ≤ (n : ℕ) := hn
  have hdiv_le : 1 / ((((n : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
      (by exact_mod_cast (by omega : N + 1 ≤ (n : ℕ) - 1 + 1))
  have hub : |u (ψ ((n : ℕ) - 1)) - L| < 1 / ((((n : ℕ) - 1 : ℕ) : ℝ) + 1) := by
    cases h : (n : ℕ) - 1 with
    | zero => exact (Classical.choose_spec (hstep 0 1)).2.2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (ψ m))).2.2
  rw [Real.dist_eq]; exact hub.trans (hdiv_le.trans_lt hN)

private lemma natAbs_sub_le {a b c : ℕ} (h1 : a ≤ b + c) (h2 : b ≤ a + c) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ c := by omega

private lemma not_isSigmaBrokenAway_of_eq_one {s : ℕ} (hs : s = 1)
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (i : Fin s) (σ : ℕ+) :
    ¬ IsSigmaBrokenAway Φ i σ := by
  subst hs; rintro ⟨γ, hγ, k, _, _, ρ, hρ, htend⟩
  have hzero : ∀ m : ℕ+, anglePrefixFreq Φ i γ m σ = 0 := fun m ↦ by
    have hempty : anglePrefixFinset Φ i γ m σ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj; rw [mem_anglePrefixFinset_iff] at hj
      have hsub : fssSpanExcept Φ i (j * σ) = ⊥ := by
        rw [fssSpanExcept, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨⟨r, hr⟩, rfl⟩; exact False.elim (hr (Subsingleton.elim r i))
      linarith [hγ.1, hj.2, show fssAngle Φ i (j * σ) = 0 by
        rw [fssAngle, hsub, InnerProductGeometry.subspaceAngle_bot]]
    simp [anglePrefixFreq, anglePrefixCount, hempty]
  exact hρ.ne' (tendsto_nhds_unique htend (by simp_rw [hzero]; exact tendsto_const_nhds))

private lemma fssSpanExcept_finrank_and_notMem {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (i : Fin s) (m : ℕ+) :
    Module.finrank ℝ (fssSpanExcept Φ i m) = s - 1 ∧ Φ i m ∉ fssSpanExcept Φ i m := by
  have hli : LinearIndependent ℝ (fun j : Fin s ↦ Φ j m) :=
    (Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 m).mp hΦ
  have hli_sub : LinearIndependent ℝ (fun j : { j : Fin s // j ≠ i } ↦ Φ j.1 m) :=
    hli.comp Subtype.val Subtype.val_injective
  have hdim : Module.finrank ℝ (fssSpanExcept Φ i m) = s - 1 := by
    rw [fssSpanExcept, finrank_span_eq_card hli_sub, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  refine ⟨hdim, fun hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let d : Fin s → ℝ := fun k ↦ if hk : k = i then -1 else c ⟨k, hk⟩
  have hsum : ∑ k : Fin s, d k • Φ k m = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ d k • Φ k m) (Finset.mem_univ i)]
    have herase : ∑ k ∈ Finset.univ.erase i, d k • Φ k m =
        ∑ j : { j : Fin s // j ≠ i }, c j • Φ j.1 m :=
      Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun k hk ↦ by simp [d, (Finset.mem_erase.mp hk).1])
    rw [herase, hc]; simp [d]
  have hdi := Fintype.linearIndependent_iff.mp hli d hsum i; simp [d] at hdi

private lemma fssAngle_map_ge {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    (i : Fin s) (m : ℕ+) {X : Matrix (Fin s) (Fin s) ℝ} (hX : IsUnit X)
    {B : ℝ} (hXB : Matrix.l2CondNumber X ≤ B) :
    (2 / Real.pi) * (B ^ (s - 1))⁻¹ * fssAngle Φ i m ≤
      fssAngle (fun j n ↦ Matrix.toEuclideanLin X (Φ j n)) i m := by
  have : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨hdim, hp⟩ := fssSpanExcept_finrank_and_notMem hA hΦ i m
  have hang := Matrix.subspaceAngle_map_ge (fssSpanExcept Φ i m) hdim hp hX
  rw [show (fssSpanExcept Φ i m).map (Matrix.toEuclideanLin X) =
      fssSpanExcept (fun j n ↦ Matrix.toEuclideanLin X (Φ j n)) i m by
    rw [fssSpanExcept, Submodule.map_span, ← Set.range_comp]; rfl] at hang
  have hexp : (1 : ℤ) - (s : ℤ) = -((s - 1 : ℕ) : ℤ) := by
    have : 1 ≤ s := Nat.succ_le_of_lt ((Nat.zero_le i.1).trans_lt i.isLt); omega
  have hcond_ge : 1 ≤ Matrix.l2CondNumber X := Matrix.one_le_l2CondNumber hX
  have hzpow : (B ^ (s - 1))⁻¹ ≤ Matrix.l2CondNumber X ^ ((1 : ℤ) - (s : ℤ)) := by
    rw [hexp, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hcond_ge) (s - 1))
      (pow_le_pow_left₀ (zero_le_one.trans hcond_ge) hXB (s - 1))
  calc (2 / Real.pi) * (B ^ (s - 1))⁻¹ * fssAngle Φ i m
      = (2 / Real.pi) * fssAngle Φ i m * (B ^ (s - 1))⁻¹ := by ring
    _ ≤ (2 / Real.pi) * fssAngle Φ i m * Matrix.l2CondNumber X ^ ((1 : ℤ) - (s : ℤ)) :=
        mul_le_mul_of_nonneg_left hzpow
          (mul_nonneg (by positivity) (InnerProductGeometry.subspaceAngle_nonneg _ _))
    _ ≤ fssAngle (fun j n ↦ Matrix.toEuclideanLin X (Φ j n)) i m := hang

private lemma scale_factor_pos_and_le_one (s : ℕ) {B : ℝ} (hB1 : 1 ≤ B) :
    0 < (2 / Real.pi) * (B ^ (s - 1))⁻¹ ∧ (2 / Real.pi) * (B ^ (s - 1))⁻¹ ≤ 1 := by
  have hpow1 : 1 ≤ B ^ (s - 1) := one_le_pow₀ hB1
  have hinv_pos : 0 < (B ^ (s - 1))⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hpow1)
  exact ⟨mul_pos (by positivity) hinv_pos, (mul_le_mul (div_le_one_of_le₀ Real.two_le_pi
    Real.pi_pos.le) (inv_le_one_of_one_le₀ hpow1) hinv_pos.le zero_le_one).trans_eq (one_mul 1)⟩

private lemma expAvg_step_limit {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    {i : Fin s} {σ₀ σ : ℕ+} {k : ℕ+ → ℕ+} (hk : StrictMono k) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ+ ↦ expAvg Φ i (k n) σ₀) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ+ ↦ expAvg Φ i (stepDivSeq k σ₀ σ n) σ) atTop (𝓝 L) := by
  set l := stepDivSeq k σ₀ σ; obtain ⟨N₀, hl_eq, hl_top⟩ := stepDivSeq_spec hk σ₀ σ
  have hb1 : 1 ≤ Dynamics.lyapBound A := Dynamics.one_le_lyapBound hA
  have hb_pos : 0 < Dynamics.lyapBound A := zero_lt_one.trans_le hb1
  have hsol_ne : ∀ m : ℕ+, Φ i m ≠ 0 := fun m hm ↦
    ((Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 m).mp hΦ).ne_zero i hm
  let C : ℝ := (σ : ℝ) * Real.log (Dynamics.lyapBound A)
  let ratio : ℕ+ → ℝ := fun n ↦ (((k n * σ₀ : ℕ+) : ℕ) : ℝ) / (((l n * σ : ℕ+) : ℕ) : ℝ)
  have hdiv_lt : ∀ n ≥ N₀, (k n : ℕ) * (σ₀ : ℕ) < ((l n : ℕ) + 1) * (σ : ℕ) := fun n hn ↦ by
    have hlt : (k n : ℕ) * (σ₀ : ℕ) <
        (((k n : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)) * (σ : ℕ) + (σ : ℕ) := Nat.lt_div_mul_add σ.pos
    rw [← hl_eq n hn] at hlt; linarith
  have hratio_tend : Tendsto ratio atTop (𝓝 1) := by
    have hsub_tend : Tendsto (fun n : ℕ+ ↦ ratio n - 1) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (div_pos hε (Nat.cast_pos.mpr σ.pos))
      obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hl_top ⟨N₁ + 1, Nat.succ_pos N₁⟩
      refine ⟨max N₀ N₂, fun n hn ↦ ?_⟩
      have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hm1 : (l n : ℕ) * (σ : ℕ) ≤ (k n : ℕ) * (σ₀ : ℕ) := by
        rw [hl_eq n hn0]; exact Nat.div_mul_le_self _ _
      have hden_pos : (0 : ℝ) < (((l n * σ : ℕ+) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (mul_pos (l n).pos σ.pos)
      have hdiff_nonneg : 0 ≤ ratio n - 1 := by
        rw [sub_nonneg, le_div_iff₀ hden_pos, one_mul]; exact_mod_cast hm1
      have hdiff_lt : ratio n - 1 < 1 / (l n : ℝ) := by
        rw [div_sub_one hden_pos.ne', div_lt_div_iff₀ hden_pos (Nat.cast_pos.mpr (l n).pos)]
        have hlt_sub : ((k n : ℕ) : ℝ) * (σ₀ : ℝ) - (l n : ℝ) * (σ : ℝ) < (σ : ℝ) := by
          have : ((k n : ℕ) : ℝ) * (σ₀ : ℝ) < ((l n : ℝ) + 1) * (σ : ℝ) := by
            exact_mod_cast hdiv_lt n hn0
          linarith
        have hmul_lt := mul_lt_mul_of_pos_right hlt_sub (Nat.cast_pos.mpr (l n).pos)
        push_cast; linarith
      have hinv_le : (1 : ℝ) / (l n : ℝ) ≤ 1 / ((N₁ : ℝ) + 1) :=
        div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) (by positivity)
          (by exact_mod_cast hN₂ n (le_trans (le_max_right _ _) hn))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nonneg]
      exact (hdiff_lt.trans (hinv_le.trans_lt hN₁)).trans_le
        (div_le_self hε.le (by exact_mod_cast σ.pos))
    simpa using hsub_tend.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog_step : ∀ a b : ℕ+, Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ (σ : ℕ) →
      Real.log ‖Φ i a‖ ≤ C + Real.log ‖Φ i b‖ := fun a b habs ↦ by
    have htr := (Dynamics.norm_transitionMatrix_le hA a b).trans (pow_le_pow_right₀ hb1 habs)
    have hsol_eq : Φ i a = Matrix.toEuclideanLin (Dynamics.transitionMatrix A a b) (Φ i b) :=
      (Dynamics.isLinearDiscreteSol_iff_eq_transitionMatrix hA.1 (Φ i)).mp (hΦ.1 i) a b
    have hnorm : ‖Φ i a‖ ≤ Dynamics.lyapBound A ^ (σ : ℕ) * ‖Φ i b‖ :=
      hsol_eq ▸ (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right htr (norm_nonneg _))
    have hle := Real.log_le_log (norm_pos_iff.mpr (hsol_ne a)) hnorm
    rwa [Real.log_mul (pow_pos hb_pos _).ne' (norm_pos_iff.mpr (hsol_ne b)).ne',
      Real.log_pow] at hle
  have hdiv_zero : Tendsto (fun n : ℕ+ ↦ C / (((l n * σ : ℕ+) : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_pnat_zero C).comp (tendsto_atTop_atTop.mpr fun b ↦
      let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hl_top b
      ⟨N, fun n hn ↦ (hN n hn).trans
        (by change (l n : ℕ) ≤ (l n : ℕ) * (σ : ℕ); nlinarith [σ.pos])⟩)
  have habs_ev : ∀ᶠ n in atTop,
      Int.natAbs (((k n * σ₀ : ℕ+) : ℤ) - ((l n * σ : ℕ+) : ℤ)) ≤ (σ : ℕ) := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have h1 : (l n : ℕ) * (σ : ℕ) ≤ (k n : ℕ) * (σ₀ : ℕ) := by
      rw [hl_eq n hn]; exact Nat.div_mul_le_self _ _
    have hlt_add : (l n : ℕ) * (σ : ℕ) + (σ : ℕ) = ((l n : ℕ) + 1) * (σ : ℕ) := by ring
    exact natAbs_sub_le (a := (k n : ℕ) * (σ₀ : ℕ)) (b := (l n : ℕ) * (σ : ℕ))
      (by linarith [hdiv_lt n hn]) (Nat.le_add_right_of_le h1)
  have hm2_ne : ∀ n : ℕ+, (((k n * σ₀ : ℕ+) : ℕ) : ℝ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (mul_pos (k n).pos σ₀.pos).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hdiv_zero.neg.add (hlim.mul hratio_tend))
    (by simpa using hdiv_zero.add (hlim.mul hratio_tend)) ?_ ?_ <;>
    filter_upwards [habs_ev] with n habs <;> dsimp only [expAvg, ratio]
  · have hlog := hlog_step (k n * σ₀) (l n * σ) habs
    rw [div_mul_div_cancel₀ (hm2_ne n)]; simp only [PNat.mul_coe, Nat.cast_mul]
    rw [← neg_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hlog := hlog_step (l n * σ) (k n * σ₀) (by rw [← Int.natAbs_neg, neg_sub]; exact habs)
    rw [div_mul_div_cancel₀ (hm2_ne n)]; simp only [PNat.mul_coe, Nat.cast_mul]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog (by positivity)

private lemma anglePrefixCount_case_lt {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) {γ c : ℝ} (hc_pos : 0 < c) {σ₀ σ : ℕ+} (hσ : σ < σ₀) {σ₁ : ℕ} (hσ₀₁ : (σ₀ : ℕ) ≤ σ₁)
    (hangle : ∀ m r : ℕ+, Int.natAbs ((r * σ : ℤ) - (m * σ₀ : ℤ)) ≤ σ₁ →
      c * fssAngle Φ i (m * σ₀) ≤ fssAngle Φ i (r * σ))
    {k₀ l₀ : ℕ+} (hl₀ : (l₀ : ℕ) = ((k₀ : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)) :
    let p : ℕ := (σ₀ : ℕ) / (σ : ℕ)
    p * anglePrefixCount Φ i γ k₀ σ₀ ≤ anglePrefixCount Φ i (c * γ) l₀ σ + 2 * p := by
  classical
  intro p
  set S₀ : Finset ℕ+ := anglePrefixFinset Φ i γ k₀ σ₀
  set S₁ : Finset ℕ+ := S₀.filter fun m ↦ (m : ℕ) + 2 ≤ (k₀ : ℕ)
  have hS_sub : S₀.card ≤ S₁.card + 2 := by
    have hdiff : (S₀ \ S₁).card ≤ 2 := by
      have hmem : ∀ m ∈ S₀ \ S₁, (k₀ : ℕ) - (m : ℕ) ∈ Finset.range 2 := fun m hm ↦ by
        have hm0 := (Finset.mem_sdiff.mp hm).1
        have hmk : (m : ℕ) ≤ (k₀ : ℕ) := (mem_anglePrefixFinset_iff _ _ _ _ _ _).mp hm0 |>.1
        have hnot : ¬ ((m : ℕ) + 2 ≤ (k₀ : ℕ)) :=
          fun h2 ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨hm0, h2⟩)
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun m : ℕ+ ↦ (k₀ : ℕ) - (m : ℕ)) (S₀ \ S₁ : Finset ℕ+) :=
        fun m₁ hm₁ m₂ hm₂ heq ↦ by
          have hmk₁ : (m₁ : ℕ) ≤ (k₀ : ℕ) :=
            (mem_anglePrefixFinset_iff _ _ _ _ _ _).mp (Finset.mem_sdiff.mp hm₁).1 |>.1
          have hmk₂ : (m₂ : ℕ) ≤ (k₀ : ℕ) :=
            (mem_anglePrefixFinset_iff _ _ _ _ _ _).mp (Finset.mem_sdiff.mp hm₂).1 |>.1
          have h1 := Nat.sub_add_cancel hmk₁; have h2 := Nat.sub_add_cancel hmk₂
          have hsub : (k₀ : ℕ) - (m₁ : ℕ) = (k₀ : ℕ) - (m₂ : ℕ) := heq
          rw [hsub] at h1; exact Subtype.ext (Nat.add_left_cancel (h1.trans h2.symm))
      exact (Finset.card_le_card_of_injOn _ hmem hinj).trans_eq (Finset.card_range 2)
    have hcard_eq := Finset.card_sdiff_add_card_inter S₀ S₁
    have hinter : S₀ ∩ S₁ = S₁ := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hcard_eq; omega
  let rNat : ℕ+ → Fin p → ℕ := fun m t ↦
    ((2 * (m : ℕ) - 1) * (σ₀ : ℕ) + 2 * (σ : ℕ) - 1) / (2 * (σ : ℕ)) + (t : ℕ)
  have hr_bounds : ∀ (m : ℕ+) (t : Fin p), (2 * (m : ℕ) - 1) * (σ₀ : ℕ) ≤ 2 * rNat m t * (σ : ℕ) ∧
      2 * rNat m t * (σ : ℕ) < (2 * (m : ℕ) + 1) * (σ₀ : ℕ) := fun m t ↦ by
    let a : ℕ := (2 * (m : ℕ) - 1) * (σ₀ : ℕ); let b : ℕ := 2 * (σ : ℕ)
    have hb_pos : 0 < b := mul_pos two_pos σ.pos
    have hdiv := Nat.div_add_mod (a + b - 1) b; have hmod := Nat.mod_lt (a + b - 1) hb_pos
    have ha_pos : 0 < a := mul_pos (by have := m.pos; omega) σ₀.pos
    have hp_mul : p * (σ : ℕ) ≤ (σ₀ : ℕ) := Nat.div_mul_le_self _ _
    have ht_lt : (t : ℕ) < p := t.isLt
    have h2t : 2 * (t : ℕ) * (σ : ℕ) + 2 * (σ : ℕ) ≤ 2 * (σ₀ : ℕ) := by nlinarith
    have hmul_eq : 2 * rNat m t * (σ : ℕ) = b * ((a + b - 1) / b) + 2 * (t : ℕ) * (σ : ℕ) := by
      dsimp [rNat, b]; ring
    have ha_eq : a + 2 * (σ₀ : ℕ) = (2 * (m : ℕ) + 1) * (σ₀ : ℕ) := by
      have hm1 : 1 ≤ 2 * (m : ℕ) := by have := m.pos; omega
      have hsub : (2 * (m : ℕ) - 1) + 2 = 2 * (m : ℕ) + 1 := by omega
      calc a + 2 * (σ₀ : ℕ) = ((2 * (m : ℕ) - 1) + 2) * (σ₀ : ℕ) := by dsimp [a]; ring
        _ = (2 * (m : ℕ) + 1) * (σ₀ : ℕ) := by rw [hsub]
    omega
  have hr_pos : ∀ (m : ℕ+) (t : Fin p), 0 < rNat m t := fun m t ↦ by
    have hlo := (hr_bounds m t).1
    have ha_pos : 0 < (2 * (m : ℕ) - 1) * (σ₀ : ℕ) := mul_pos (by have := m.pos; omega) σ₀.pos
    by_contra h0; have h0' : rNat m t = 0 := by omega
    rw [h0', mul_zero, zero_mul] at hlo; exact absurd hlo ha_pos.not_ge
  let f : ℕ+ × Fin p → ℕ+ := fun mt ↦ ⟨rNat mt.1 mt.2, hr_pos mt.1 mt.2⟩
  have hf_mem : ∀ mt ∈ S₁ ×ˢ (Finset.univ : Finset (Fin p)),
      f mt ∈ anglePrefixFinset Φ i (c * γ) l₀ σ := by
    rintro ⟨m, t⟩ hmt
    have hm1 := (Finset.mem_product.mp hmt).1; have hm0 := (Finset.mem_filter.mp hm1).1
    have hmk2 : (m : ℕ) + 2 ≤ (k₀ : ℕ) := (Finset.mem_filter.mp hm1).2
    have hγm : γ ≤ fssAngle Φ i (m * σ₀) := (mem_anglePrefixFinset_iff _ _ _ _ _ _).mp hm0 |>.2
    obtain ⟨hlo, hhi⟩ := hr_bounds m t
    have hk_lt : (k₀ : ℕ) * (σ₀ : ℕ) < ((l₀ : ℕ) + 1) * (σ : ℕ) := by
      have hlt : (k₀ : ℕ) * (σ₀ : ℕ) <
          (((k₀ : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)) * (σ : ℕ) + (σ : ℕ) := Nat.lt_div_mul_add σ.pos
      rw [← hl₀] at hlt; linarith
    have hle_l₀ : f ⟨m, t⟩ ≤ l₀ := by
      change rNat m t ≤ (l₀ : ℕ)
      have hhi_z : 2 * (rNat m t : ℤ) * (σ : ℤ) < (2 * (m : ℤ) + 1) * (σ₀ : ℤ) := by
        exact_mod_cast hhi
      have hmk2_z : (m : ℤ) + 2 ≤ (k₀ : ℤ) := by exact_mod_cast hmk2
      have h1 : 2 * (rNat m t : ℤ) * (σ : ℤ) < (2 * (k₀ : ℤ) - 3) * (σ₀ : ℤ) :=
        hhi_z.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h2 : (2 * (k₀ : ℤ) - 3) * (σ₀ : ℤ) < 2 * (l₀ : ℤ) * (σ : ℤ) := by
        have hk_z : (k₀ : ℤ) * (σ₀ : ℤ) < ((l₀ : ℤ) + 1) * (σ : ℤ) := by exact_mod_cast hk_lt
        have hσ_z : (σ : ℤ) < (σ₀ : ℤ) := by exact_mod_cast hσ
        linarith
      have hσ_pos : (0 : ℤ) < (σ : ℤ) := by exact_mod_cast σ.pos
      have hr_lt_l : (rNat m t : ℤ) < (l₀ : ℤ) := by nlinarith
      omega
    have habs : Int.natAbs (((f ⟨m, t⟩ * σ : ℕ+) : ℤ) - ((m * σ₀ : ℕ+) : ℤ)) ≤ σ₁ := by
      have hm1 : 1 ≤ 2 * (m : ℕ) := by have := m.pos; omega
      have h2m_z : ((2 * (m : ℕ) - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have h1_z : (2 * (m : ℤ) - 1) * (σ₀ : ℤ) ≤ 2 * (rNat m t : ℤ) * (σ : ℤ) := by
        rw [← h2m_z]; exact_mod_cast hlo
      have h2_z : 2 * (rNat m t : ℤ) * (σ : ℤ) < (2 * (m : ℤ) + 1) * (σ₀ : ℤ) := by
        exact_mod_cast hhi
      have hσ₀_pos : (0 : ℤ) < (σ₀ : ℤ) := by exact_mod_cast σ₀.pos
      exact (natAbs_sub_le (a := rNat m t * (σ : ℕ)) (b := (m : ℕ) * (σ₀ : ℕ))
        (by zify; nlinarith) (by zify; nlinarith)).trans hσ₀₁
    exact (mem_anglePrefixFinset_iff _ _ _ _ _ _).mpr
      ⟨hle_l₀, (mul_le_mul_of_nonneg_left hγm hc_pos.le).trans (hangle m (f ⟨m, t⟩) habs)⟩
  have hf_inj : Set.InjOn f (S₁ ×ˢ (Finset.univ : Finset (Fin p)) : Finset (ℕ+ × Fin p)) := by
    rintro ⟨m₁, t₁⟩ _ ⟨m₂, t₂⟩ _ heq
    have hr_eq : rNat m₁ t₁ = rNat m₂ t₂ := Subtype.ext_iff.mp heq
    obtain ⟨hlo₁, hhi₁⟩ := hr_bounds m₁ t₁; obtain ⟨hlo₂, hhi₂⟩ := hr_bounds m₂ t₂
    have h2r : 2 * rNat m₁ t₁ * (σ : ℕ) = 2 * rNat m₂ t₂ * (σ : ℕ) := by rw [hr_eq]
    have hm₁₂ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlo₁ (h2r ▸ hhi₂))
    have hm₂₁ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlo₂ (h2r.symm ▸ hhi₁))
    have hm_val : (m₁ : ℕ) = (m₂ : ℕ) := by omega
    have hm_eq : m₁ = m₂ := Subtype.ext hm_val
    subst hm_eq; exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hr_eq))
  have hcard_prod := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard_prod
  change S₀.card ≤ S₁.card + 2 at hS_sub
  change S₁.card * p ≤ anglePrefixCount Φ i (c * γ) l₀ σ at hcard_prod
  change p * S₀.card ≤ anglePrefixCount Φ i (c * γ) l₀ σ + 2 * p; nlinarith

private lemma anglePrefixCount_case_ge {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s))
    (i : Fin s) {γ c : ℝ} (hc_pos : 0 < c) {σ₀ σ : ℕ+} {σ₁ : ℕ} (hσ₁ : (σ : ℕ) ≤ σ₁)
    (hangle : ∀ m r : ℕ+, Int.natAbs ((r * σ : ℤ) - (m * σ₀ : ℤ)) ≤ σ₁ →
      c * fssAngle Φ i (m * σ₀) ≤ fssAngle Φ i (r * σ))
    {k₀ l₀ : ℕ+} (hl₀ : (l₀ : ℕ) = ((k₀ : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)) :
    let q : ℕ := (σ : ℕ) / (σ₀ : ℕ)
    anglePrefixCount Φ i γ k₀ σ₀ ≤ (q + 1) * anglePrefixCount Φ i (c * γ) l₀ σ + (q + 1) := by
  classical
  intro q
  set S₀ : Finset ℕ+ := anglePrefixFinset Φ i γ k₀ σ₀
  set T₀ : Finset ℕ+ := anglePrefixFinset Φ i (c * γ) l₀ σ
  set S_in : Finset ℕ+ := S₀.filter fun m ↦ (m : ℕ) * (σ₀ : ℕ) ≤ (l₀ : ℕ) * (σ : ℕ)
  set S_rem : Finset ℕ+ := S₀.filter fun m ↦ (l₀ : ℕ) * (σ : ℕ) < (m : ℕ) * (σ₀ : ℕ)
  have hS_split : S₀.card ≤ S_in.card + S_rem.card := by
    refine (Finset.card_le_card fun m hm ↦ ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hle : (m : ℕ) * (σ₀ : ℕ) ≤ (l₀ : ℕ) * (σ : ℕ)
    · exact Or.inl ⟨hm, hle⟩
    · exact Or.inr ⟨hm, Nat.lt_of_not_ge hle⟩
  have hq_lt : (σ : ℕ) < (q + 1) * (σ₀ : ℕ) := by
    have hlt : (σ : ℕ) < ((σ : ℕ) / (σ₀ : ℕ)) * (σ₀ : ℕ) + (σ₀ : ℕ) := Nat.lt_div_mul_add σ₀.pos
    dsimp [q]; linarith
  have hk_lt : (k₀ : ℕ) * (σ₀ : ℕ) < ((l₀ : ℕ) + 1) * (σ : ℕ) := by
    have hlt : (k₀ : ℕ) * (σ₀ : ℕ) <
        (((k₀ : ℕ) * (σ₀ : ℕ)) / (σ : ℕ)) * (σ : ℕ) + (σ : ℕ) := Nat.lt_div_mul_add σ.pos
    rw [← hl₀] at hlt; linarith
  have hrem_le : S_rem.card ≤ q + 1 := by
    let m₁ : ℕ := ((l₀ : ℕ) * (σ : ℕ)) / (σ₀ : ℕ) + 1
    have hm₁_hi : m₁ * (σ₀ : ℕ) ≤ (l₀ : ℕ) * (σ : ℕ) + (σ₀ : ℕ) := by
      dsimp [m₁]; rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ((l₀ : ℕ) * (σ : ℕ)) (σ₀ : ℕ)) (σ₀ : ℕ)
    have hm₁_lo : (l₀ : ℕ) * (σ : ℕ) < m₁ * (σ₀ : ℕ) := by
      have hlt : (l₀ : ℕ) * (σ : ℕ) <
          (((l₀ : ℕ) * (σ : ℕ)) / (σ₀ : ℕ)) * (σ₀ : ℕ) + (σ₀ : ℕ) := Nat.lt_div_mul_add σ₀.pos
      dsimp [m₁]; linarith
    have hmem : ∀ m ∈ S_rem, (m : ℕ) ∈ Finset.Ico m₁ (m₁ + (q + 1)) := fun m hm ↦ by
      have hm0 := (Finset.mem_filter.mp hm).1
      have hgt : (l₀ : ℕ) * (σ : ℕ) < (m : ℕ) * (σ₀ : ℕ) := (Finset.mem_filter.mp hm).2
      have hmk : (m : ℕ) ≤ (k₀ : ℕ) := (mem_anglePrefixFinset_iff _ _ _ _ _ _).mp hm0 |>.1
      have hlt_ge : m₁ * (σ₀ : ℕ) < ((m : ℕ) + 1) * (σ₀ : ℕ) := by
        have hadd : (m : ℕ) * (σ₀ : ℕ) + (σ₀ : ℕ) = ((m : ℕ) + 1) * (σ₀ : ℕ) := by ring
        linarith
      have hge_m₁ : m₁ ≤ (m : ℕ) := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_ge)
      have hm_le_k : (m : ℕ) * (σ₀ : ℕ) ≤ (k₀ : ℕ) * (σ₀ : ℕ) := Nat.mul_le_mul_right _ hmk
      have hlt_m₁ : (m : ℕ) * (σ₀ : ℕ) < (m₁ + (q + 1)) * (σ₀ : ℕ) := by nlinarith
      exact Finset.mem_Ico.mpr ⟨hge_m₁, Nat.lt_of_mul_lt_mul_right hlt_m₁⟩
    simpa using Finset.card_le_card_of_injOn (fun m : ℕ+ ↦ (m : ℕ)) hmem
      (fun _ _ _ _ h ↦ Subtype.ext h)
  let lNat : ℕ+ → ℕ := fun m ↦ ((m : ℕ) * (σ₀ : ℕ) + (σ : ℕ) - 1) / (σ : ℕ)
  have hl_bounds : ∀ m : ℕ+, (m : ℕ) * (σ₀ : ℕ) ≤ lNat m * (σ : ℕ) ∧
      lNat m * (σ : ℕ) < (m : ℕ) * (σ₀ : ℕ) + (σ : ℕ) := fun m ↦ by
    let a : ℕ := (m : ℕ) * (σ₀ : ℕ); let b : ℕ := (σ : ℕ)
    have hdiv := Nat.div_add_mod (a + b - 1) b; have hmod := Nat.mod_lt (a + b - 1) σ.pos
    have ha_pos : 0 < a := mul_pos m.pos σ₀.pos
    have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := mul_comm _ _
    rw [hcomm] at hdiv
    change a ≤ ((a + b - 1) / b) * b ∧ ((a + b - 1) / b) * b < a + b
    dsimp [a, b] at hdiv hmod ⊢; omega
  have hl_pos : ∀ m : ℕ+, 0 < lNat m := fun m ↦ by
    have hlo := (hl_bounds m).1; have ha_pos : 0 < (m : ℕ) * (σ₀ : ℕ) := mul_pos m.pos σ₀.pos
    by_contra h0; have h0' : lNat m = 0 := by omega
    rw [h0', zero_mul] at hlo; exact absurd hlo ha_pos.not_ge
  let lPnat : ℕ+ → ℕ+ := fun m ↦ ⟨lNat m, hl_pos m⟩
  let m₀ : ℕ+ → ℕ := fun l ↦ (((l : ℕ) - 1) * (σ : ℕ)) / (σ₀ : ℕ) + 1
  have hm₀_bounds : ∀ m : ℕ+,
      m₀ (lPnat m) ≤ (m : ℕ) ∧ (m : ℕ) < m₀ (lPnat m) + (q + 1) := fun m ↦ by
    obtain ⟨hlo, hhi⟩ := hl_bounds m; have hl1 : 1 ≤ lNat m := hl_pos m
    have hsub_mul : (lNat m - 1) * (σ : ℕ) + (σ : ℕ) = lNat m * (σ : ℕ) := by zify [hl1]; ring
    have hlt_left : (lNat m - 1) * (σ : ℕ) < (m : ℕ) * (σ₀ : ℕ) := by omega
    have hm₀_hi : m₀ (lPnat m) * (σ₀ : ℕ) ≤ (lNat m - 1) * (σ : ℕ) + (σ₀ : ℕ) := by
      dsimp [m₀, lPnat]; rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ((lNat m - 1) * (σ : ℕ)) (σ₀ : ℕ)) (σ₀ : ℕ)
    have hm₀_lo : (lNat m - 1) * (σ : ℕ) < m₀ (lPnat m) * (σ₀ : ℕ) := by
      have hlt : (lNat m - 1) * (σ : ℕ) <
          (((lNat m - 1) * (σ : ℕ)) / (σ₀ : ℕ)) * (σ₀ : ℕ) + (σ₀ : ℕ) :=
        Nat.lt_div_mul_add σ₀.pos
      dsimp [m₀, lPnat]; linarith
    have hlt_ge : m₀ (lPnat m) * (σ₀ : ℕ) < ((m : ℕ) + 1) * (σ₀ : ℕ) := by
      have hadd : (m : ℕ) * (σ₀ : ℕ) + (σ₀ : ℕ) = ((m : ℕ) + 1) * (σ₀ : ℕ) := by ring
      linarith
    have hge_m₀ : m₀ (lPnat m) ≤ (m : ℕ) :=
      Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_ge)
    have hlt_right : (m : ℕ) * (σ₀ : ℕ) < (m₀ (lPnat m) + (q + 1)) * (σ₀ : ℕ) := by nlinarith
    exact ⟨hge_m₀, Nat.lt_of_mul_lt_mul_right hlt_right⟩
  let f : ℕ+ → ℕ+ × Fin (q + 1) := fun m ↦
    (lPnat m, ⟨(m : ℕ) - m₀ (lPnat m),
      by have := (hm₀_bounds m).2; have := (hm₀_bounds m).1; omega⟩)
  have hf_mem : ∀ m ∈ S_in, f m ∈ T₀ ×ˢ (Finset.univ : Finset (Fin (q + 1))) := fun m hm ↦ by
    have hm0 := (Finset.mem_filter.mp hm).1
    have hle_in : (m : ℕ) * (σ₀ : ℕ) ≤ (l₀ : ℕ) * (σ : ℕ) := (Finset.mem_filter.mp hm).2
    have hγm : γ ≤ fssAngle Φ i (m * σ₀) := (mem_anglePrefixFinset_iff _ _ _ _ _ _).mp hm0 |>.2
    obtain ⟨hlo, hhi⟩ := hl_bounds m
    have hlt_l : lNat m * (σ : ℕ) < ((l₀ : ℕ) + 1) * (σ : ℕ) := by
      have hadd : (l₀ : ℕ) * (σ : ℕ) + (σ : ℕ) = ((l₀ : ℕ) + 1) * (σ : ℕ) := by ring
      linarith
    have hle_l₀ : lPnat m ≤ l₀ := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_l)
    have habs : Int.natAbs (((lPnat m * σ : ℕ+) : ℤ) - ((m * σ₀ : ℕ+) : ℤ)) ≤ σ₁ :=
      (natAbs_sub_le (a := lNat m * (σ : ℕ)) (b := (m : ℕ) * (σ₀ : ℕ))
        (Nat.le_of_lt hhi) (Nat.le_add_right_of_le hlo)).trans hσ₁
    exact Finset.mem_product.mpr ⟨(mem_anglePrefixFinset_iff _ _ _ _ _ _).mpr
      ⟨hle_l₀, (mul_le_mul_of_nonneg_left hγm hc_pos.le).trans (hangle m (lPnat m) habs)⟩,
      Finset.mem_univ _⟩
  have hf_inj : Set.InjOn f (S_in : Finset ℕ+) := fun a _ b _ heq ↦ by
    have hl_eq : lPnat a = lPnat b := congrArg Prod.fst heq
    have ht_eq : (f a).2.1 = (f b).2.1 := Fin.ext_iff.mp (congrArg Prod.snd heq)
    have ha_eq : (a : ℕ) = m₀ (lPnat a) + (f a).2.1 := (Nat.add_sub_cancel' (hm₀_bounds a).1).symm
    have hb_eq : (b : ℕ) = m₀ (lPnat b) + (f b).2.1 := (Nat.add_sub_cancel' (hm₀_bounds b).1).symm
    exact Subtype.ext (ha_eq.trans (by rw [hl_eq, ht_eq]; exact hb_eq.symm))
  have hin_le := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hin_le
  change S₀.card ≤ S_in.card + S_rem.card at hS_split
  change S_in.card ≤ T₀.card * (q + 1) at hin_le
  change S₀.card ≤ (q + 1) * T₀.card + (q + 1); nlinarith

private lemma limsup_pos_of_freq_lb {f g : ℕ+ → ℝ} {ρ α β : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hf_lim : Tendsto f atTop (𝓝 ρ))
    {l : ℕ+ → ℕ+} (hl_top : Tendsto l atTop atTop)
    (hg_bdd : ∀ n : ℕ+, 0 ≤ g n ∧ g n ≤ 1)
    (hle : ∀ᶠ n in atTop, α * f n - β / (l n : ℝ) ≤ g n) :
    0 < Filter.limsup g atTop := by
  have hg_le : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ (hg_bdd n).2)⟩
  have hlb_tend : Tendsto (fun n : ℕ+ ↦ α * f n - β / (l n : ℝ)) atTop (𝓝 (α * ρ)) := by
    simpa using ((tendsto_const_nhds (x := α)).mul hf_lim).sub
      ((tendsto_const_div_pnat_zero β).comp hl_top)
  exact (mul_pos hα hρ).trans_le
    (hlb_tend.limsup_eq.symm.trans_le (limsup_le_limsup hle hlb_tend.isCoboundedUnder_le hg_le))

/-- **Step-size independence of `σ`-broken-away solutions**: if the `i`-th solution of a
fundamental system `Φ` is `σ₀`-broken away for some `σ₀ : ℕ+`, then it is `σ`-broken away for
every `σ : ℕ+`. -/
theorem isSigmaBrokenAway_of_isSigmaBrokenAway {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    {i : Fin s} {σ₀ : ℕ+} (hbr : IsSigmaBrokenAway Φ i σ₀) (σ : ℕ+) :
    IsSigmaBrokenAway Φ i σ := by
  have : NeZero s := ⟨(Fin.pos i).ne'⟩
  by_cases hs1 : s = 1
  · exact False.elim (not_isSigmaBrokenAway_of_eq_one hs1 Φ i σ₀ hbr)
  obtain ⟨γ, hγ, k, hk, hexp_lim, ρ, hρ, hfreq_lim⟩ := hbr
  set σ₁ : ℕ := max (σ₀ : ℕ) (σ : ℕ)
  have hb1 : 1 ≤ Dynamics.lyapBound A := Dynamics.one_le_lyapBound hA
  have hB1 : 1 ≤ Dynamics.lyapBound A ^ (2 * σ₁) := one_le_pow₀ hb1
  set c : ℝ := (2 / Real.pi) * ((Dynamics.lyapBound A ^ (2 * σ₁)) ^ (s - 1))⁻¹
  obtain ⟨hc_pos, hc_le_one⟩ := scale_factor_pos_and_le_one s hB1
  have hγ'_mem : c * γ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨mul_pos hc_pos hγ.1, (mul_le_mul_of_nonneg_left hγ.2 hc_pos.le).trans
      (mul_le_of_le_one_left (by positivity) hc_le_one)⟩
  have hangle : ∀ m r : ℕ+, Int.natAbs ((r * σ : ℤ) - (m * σ₀ : ℤ)) ≤ σ₁ →
      c * fssAngle Φ i (m * σ₀) ≤ fssAngle Φ i (r * σ) := fun m r habs ↦ by
    have habs' : Int.natAbs ((m * σ₀ : ℤ) - (r * σ : ℤ)) ≤ σ₁ := by
      rw [← Int.natAbs_neg, neg_sub]; exact habs
    have hcond : Matrix.l2CondNumber (Dynamics.transitionMatrix A (r * σ) (m * σ₀)) ≤
        Dynamics.lyapBound A ^ (2 * σ₁) := by
      rw [Matrix.l2CondNumber_def, Dynamics.transitionMatrix_inv hA.1 (r * σ) (m * σ₀),
        show 2 * σ₁ = σ₁ + σ₁ by ring, pow_add]
      exact mul_le_mul
        ((Dynamics.norm_transitionMatrix_le hA (r * σ) (m * σ₀)).trans (pow_le_pow_right₀ hb1 habs))
        ((Dynamics.norm_transitionMatrix_le hA (m * σ₀) (r * σ)).trans
          (pow_le_pow_right₀ hb1 habs'))
        (norm_nonneg _) (pow_nonneg (zero_le_one.trans hb1) _)
    have hmap := fssAngle_map_ge hA hΦ i (m * σ₀)
      (Dynamics.isUnit_transitionMatrix hA.1 (r * σ) (m * σ₀)) hcond
    have hsol_eq : ∀ j, Matrix.toEuclideanLin (Dynamics.transitionMatrix A (r * σ) (m * σ₀))
        (Φ j (m * σ₀)) = Φ j (r * σ) := fun j ↦
      ((Dynamics.isLinearDiscreteSol_iff_eq_transitionMatrix hA.1 (Φ j)).mp (hΦ.1 j)
        (r * σ) (m * σ₀)).symm
    have hangle_eq : fssAngle
        (fun j n ↦ Matrix.toEuclideanLin (Dynamics.transitionMatrix A (r * σ) (m * σ₀)) (Φ j n))
        i (m * σ₀) = fssAngle Φ i (r * σ) := by simp only [fssAngle, fssSpanExcept, hsol_eq]
    exact hmap.trans_eq hangle_eq
  set l := stepDivSeq k σ₀ σ; obtain ⟨N₀, hl_eq, hl_top⟩ := stepDivSeq_spec hk σ₀ σ
  have hexp_l := expAvg_step_limit (σ := σ) hA hΦ hk hexp_lim
  let g : ℕ+ → ℝ := fun n ↦ anglePrefixFreq Φ i (c * γ) (l n) σ
  have hg_bdd : ∀ n : ℕ+, 0 ≤ g n ∧ g n ≤ 1 := fun n ↦
    ⟨anglePrefixFreq_nonneg _ _ _ _ _, anglePrefixFreq_le_one _ _ _ _ _⟩
  obtain ⟨φ, hφ_mono, hlφ_mono, hg_lim⟩ := exists_strictMono_tendsto_limsup_of_bdd hg_bdd hl_top
  have hk_pos : ∀ n : ℕ+, (0 : ℝ) < (k n : ℝ) := fun n ↦ Nat.cast_pos.mpr (k n).pos
  have hl_pos : ∀ n : ℕ+, (0 : ℝ) < (l n : ℝ) := fun n ↦ Nat.cast_pos.mpr (l n).pos
  have hl_mul : ∀ n ≥ N₀, (l n : ℕ) * (σ : ℕ) ≤ (k n : ℕ) * (σ₀ : ℕ) := fun n hn ↦ by
    rw [hl_eq n hn]; exact Nat.div_mul_le_self _ _
  have hlimsup_pos : 0 < Filter.limsup g atTop := by
    rcases lt_or_ge σ σ₀ with hlt | hge
    · set p : ℕ := (σ₀ : ℕ) / (σ : ℕ); have hp_pos : 0 < p := Nat.div_pos hlt.le σ.pos
      have hp_lt : (σ₀ : ℕ) < (p + 1) * (σ : ℕ) := by
        have hlt' : (σ₀ : ℕ) < ((σ₀ : ℕ) / (σ : ℕ)) * (σ : ℕ) + (σ : ℕ) :=
          Nat.lt_div_mul_add σ.pos
        dsimp [p]; linarith
      refine limsup_pos_of_freq_lb (β := 2 * (p : ℝ)) hρ
        (div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_add_one_pos p)) hfreq_lim hl_top hg_bdd ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hcnt_r : (p : ℝ) * (anglePrefixCount Φ i γ (k n) σ₀ : ℝ) ≤
          (anglePrefixCount Φ i (c * γ) (l n) σ : ℝ) + 2 * (p : ℝ) := by
        exact_mod_cast anglePrefixCount_case_lt Φ i hc_pos hlt (le_max_left _ _) hangle (hl_eq n hn)
      have hkl_r : (l n : ℝ) ≤ (k n : ℝ) * ((p : ℝ) + 1) := by
        exact_mod_cast Nat.le_of_mul_le_mul_right (by
          have h1 := hl_mul n hn
          have h2 := Nat.mul_le_mul_left (k n : ℕ) hp_lt.le; nlinarith) σ.pos
      dsimp [g, anglePrefixFreq]
      rw [le_div_iff₀ (hl_pos n), sub_mul, div_mul_cancel₀ _ (hl_pos n).ne']
      have hmul : ((p : ℝ) / ((p : ℝ) + 1)) *
          ((anglePrefixCount Φ i γ (k n) σ₀ : ℝ) / (k n : ℝ)) * (l n : ℝ) =
          ((p : ℝ) * (anglePrefixCount Φ i γ (k n) σ₀ : ℝ)) *
            ((l n : ℝ) / (((p : ℝ) + 1) * (k n : ℝ))) := by field_simp
      have hprod := hmul.trans_le (mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      linarith
    · set q : ℕ := (σ : ℕ) / (σ₀ : ℕ); have hq_pos : 0 < q := Nat.div_pos hge σ₀.pos
      refine limsup_pos_of_freq_lb (β := 1) hρ
        (div_pos (Nat.cast_pos.mpr hq_pos) (Nat.cast_add_one_pos q)) hfreq_lim hl_top hg_bdd ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hcnt_r : (anglePrefixCount Φ i γ (k n) σ₀ : ℝ) ≤
          ((q : ℝ) + 1) * (anglePrefixCount Φ i (c * γ) (l n) σ : ℝ) + ((q : ℝ) + 1) := by
        exact_mod_cast anglePrefixCount_case_ge Φ i hc_pos (le_max_right _ _) hangle (hl_eq n hn)
      have hkl_r : (l n : ℝ) * (q : ℝ) ≤ (k n : ℝ) := by
        exact_mod_cast Nat.le_of_mul_le_mul_right (by
          have h1 := hl_mul n hn
          have h2 : q * (σ₀ : ℕ) ≤ (σ : ℕ) := Nat.div_mul_le_self _ _
          nlinarith) σ₀.pos
      dsimp [g, anglePrefixFreq]
      rw [le_div_iff₀ (hl_pos n), sub_mul, one_div_mul_cancel (hl_pos n).ne']
      have hmul : ((q : ℝ) / ((q : ℝ) + 1)) *
          ((anglePrefixCount Φ i γ (k n) σ₀ : ℝ) / (k n : ℝ)) * (l n : ℝ) =
          ((anglePrefixCount Φ i γ (k n) σ₀ : ℝ) / ((q : ℝ) + 1)) *
            (((l n : ℝ) * (q : ℝ)) / (k n : ℝ)) := by field_simp
      have hprod := hmul.trans_le (mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ hkl_r (hk_pos n).le))
      have hdiv : (anglePrefixCount Φ i γ (k n) σ₀ : ℝ) / ((q : ℝ) + 1) ≤
          (anglePrefixCount Φ i (c * γ) (l n) σ : ℝ) + 1 :=
        (div_le_iff₀ (Nat.cast_add_one_pos q)).mpr (by linarith)
      linarith
  exact ⟨c * γ, hγ'_mem, l ∘ φ, hlφ_mono,
    hexp_l.comp (strictMono_pnat_tendsto_atTop hφ_mono), Filter.limsup g atTop, hlimsup_pos, hg_lim⟩

/-- **Step-size independence of `σ`-splitted fundamental systems**: if `Φ` is `σ₀`-splitted for
some `σ₀ : ℕ+`, then `Φ` is `σ`-splitted for every `σ : ℕ+`. -/
theorem isSigmaSplitted_of_isSigmaSplitted {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ)
    {σ₀ : ℕ+} (hsp : IsSigmaSplitted Φ σ₀) (σ : ℕ+) : IsSigmaSplitted Φ σ :=
  fun j ↦ isSigmaBrokenAway_of_isSigmaBrokenAway hA hΦ (hsp j) σ

/-- A solution `Φ j` in a fundamental system `Φ` is broken away if it is `σ`-broken away for some
`σ : ℕ+`. -/
def IsBrokenAway {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (j : Fin s) : Prop :=
  ∃ σ : ℕ+, IsSigmaBrokenAway Φ j σ

/-- Definitional unfolding of `IsBrokenAway`. -/
lemma isBrokenAway_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) (j : Fin s) :
    IsBrokenAway Φ j ↔ ∃ σ : ℕ+, IsSigmaBrokenAway Φ j σ := Iff.rfl

/-- A fundamental system of solutions `Φ` is splitted if it is `σ`-splitted for some `σ : ℕ+`. -/
def IsSplittedFSS {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) : Prop :=
  ∃ σ : ℕ+, IsSigmaSplitted Φ σ

/-- Definitional unfolding of `IsSplittedFSS`. -/
lemma isSplittedFSS_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) :
    IsSplittedFSS Φ ↔ ∃ σ : ℕ+, IsSigmaSplitted Φ σ := Iff.rfl

/-- A fundamental system of solutions `Φ` is splitted if and only if each of its constituent
solutions `Φ j` is broken away. -/
theorem isSplittedFSS_iff_forall_brokenAway {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : Dynamics.IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : Dynamics.IsFSS A Φ) :
    IsSplittedFSS Φ ↔ ∀ j : Fin s, IsBrokenAway Φ j :=
  ⟨fun ⟨σ, hσ⟩ j ↦ ⟨σ, hσ j⟩,
   fun h ↦ ⟨1, fun j ↦ let ⟨_, hσ⟩ := h j; isSigmaBrokenAway_of_isSigmaBrokenAway hA hΦ hσ 1⟩⟩

/-- A discrete-time linear system $x(n + 1) = A(n)\,x(n)$ is splitted if it admits a normal
fundamental system of solutions that is splitted. -/
def IsSplitted {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∃ Φ, Dynamics.IsFSS A Φ ∧ Dynamics.IsNormalFSS A Φ ∧ IsSplittedFSS Φ

/-- Definitional unfolding of `IsSplitted`. -/
lemma isSplitted_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsSplitted A ↔ ∃ Φ, Dynamics.IsFSS A Φ ∧ Dynamics.IsNormalFSS A Φ ∧ IsSplittedFSS Φ :=
  Iff.rfl

end BrokenAwayAndSplitted

section JordanShearExample

/-- The constant unipotent $2 \times 2$ shear matrix sequence $A(n) = \begin{pmatrix} 1 & 1 \\
0 & 1 \end{pmatrix}$. -/
def jordanShearSeq : ℕ+ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1], ![0, 1]]

/-- Definitional unfolding of `jordanShearSeq`. -/
lemma jordanShearSeq_def :
    jordanShearSeq = fun _ : ℕ+ ↦ Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := rfl

/-- Evaluation of `jordanShearSeq` at any time `n : ℕ+`. -/
@[simp] theorem jordanShearSeq_apply (n : ℕ+) :
    jordanShearSeq n = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := rfl

/-- The constant unipotent shear sequence `jordanShearSeq` is a Lyapunov sequence. -/
theorem isLyapunovSeq_jordanShearSeq : Dynamics.IsLyapunovSeq jordanShearSeq := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hunit : IsUnit M := by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [M]
  refine ⟨fun _ ↦ hunit, ⟨‖M‖, ?_⟩, ⟨‖M⁻¹‖, ?_⟩⟩
  · rintro _ ⟨_, rfl⟩; exact le_rfl
  · rintro _ ⟨_, rfl⟩; exact le_rfl

private lemma forwardProd_jordanShearSeq (m : ℕ+) (k : ℕ) :
    Dynamics.forwardProd jordanShearSeq m k = Matrix.of ![![1, (k : ℝ)], ![0, 1]] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [Dynamics.forwardProd_succ, ih]; dsimp only [jordanShearSeq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma mul_jordanShear_inv {x y : ℝ} (h : y + x = 0) :
    Matrix.of ![![1, x], ![0, 1]] * Matrix.of ![![1, y], ![0, 1]] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h]

/-- Explicit formula for the transition matrix of `jordanShearSeq` between times `m` and `n`. -/
theorem transitionMatrix_jordanShearSeq (n m : ℕ+) :
    Dynamics.transitionMatrix jordanShearSeq n m =
      Matrix.of ![![1, (n : ℝ) - (m : ℝ)], ![0, 1]] := by
  rw [Dynamics.transitionMatrix_def]
  split_ifs with hmn
  · have hmn' : (m : ℕ) ≤ (n : ℕ) := hmn
    rw [forwardProd_jordanShearSeq]; ext i j; fin_cases i <;> fin_cases j
    · rfl
    · change (((n : ℕ) - (m : ℕ) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ); exact Nat.cast_sub hmn'
    · rfl
    · rfl
  · have hnm' : (n : ℕ) ≤ (m : ℕ) := (not_le.mp hmn).le
    rw [forwardProd_jordanShearSeq, Nat.cast_sub hnm']
    exact Matrix.inv_eq_right_inv (mul_jordanShear_inv (by ring))

private lemma sin_fssAngle_two_eq {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (hq : q ≠ 0) :
    Real.sin (InnerProductGeometry.subspaceAngle p (Submodule.span ℝ {q})) =
      |p 0 * q 1 - p 1 * q 0| / (‖p‖ * ‖q‖) := by
  set θ := InnerProductGeometry.subspaceAngle p (Submodule.span ℝ {q})
  have hV : (Submodule.span ℝ ({q} : Set (EuclideanSpace ℝ (Fin 2)))) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨q, Submodule.subset_span (Set.mem_singleton q), hq⟩
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.subspaceAngle_nonneg p _)
      ((InnerProductGeometry.subspaceAngle_le_pi_div_two hV).trans (by linarith [Real.pi_pos]))
  have hp_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hq_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hinner : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hden : ‖p‖ * ‖q‖ ≠ 0 := mul_ne_zero (norm_pos_iff.mpr hp).ne' (norm_pos_iff.mpr hq).ne'
  have hsin_sq : Real.sin θ ^ 2 = (|p 0 * q 1 - p 1 * q 0| / (‖p‖ * ‖q‖)) ^ 2 := by
    rw [Real.sin_sq, InnerProductGeometry.cos_subspaceAngle_span_singleton hp hq,
      div_pow, one_sub_div (pow_ne_zero 2 hden),
      show (‖p‖ * ‖q‖) ^ 2 - |⟪p, q⟫| ^ 2 = |p 0 * q 1 - p 1 * q 0| ^ 2 by
        rw [mul_pow, sq_abs, sq_abs, hp_sq, hq_sq, hinner]; ring,
      div_pow]
  exact (sq_eq_sq₀ hsin_nonneg (by positivity)).mp hsin_sq

private lemma tendsto_fssAngle_jordanShearSeq {Φ : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : Dynamics.IsFSS jordanShearSeq Φ) :
    Tendsto (fun n : ℕ+ ↦ fssAngle Φ 0 n) atTop (𝓝 0) := by
  have hA := isLyapunovSeq_jordanShearSeq
  have hli := (Dynamics.isFSS_iff_linearIndependent_at hA.1 hΦ.1 1).mp hΦ
  have hp0_ne : Φ 0 1 ≠ 0 := hli.ne_zero 0; have hq0_ne : Φ 1 1 ≠ 0 := hli.ne_zero 1
  have hcoord : ∀ (j : Fin 2) (n : ℕ+),
      (Φ j n) 0 = (Φ j 1) 0 + ((n : ℝ) - 1) * (Φ j 1) 1 ∧ (Φ j n) 1 = (Φ j 1) 1 := fun j n ↦ by
    have hsol := (Dynamics.isLinearDiscreteSol_iff_eq_transitionMatrix hA.1 (Φ j)).mp (hΦ.1 j) n 1
    rw [transitionMatrix_jordanShearSeq] at hsol
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsol
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsol
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, zero_add] at h0 h1
    exact ⟨by simpa using h0, h1⟩
  have hsol_ne : ∀ (j : Fin 2) (n : ℕ+), Φ j n ≠ 0 := fun j n h0 ↦ by
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [PiLp.zero_apply] at h0' h1'
    rw [(hcoord j n).1] at h0'; rw [(hcoord j n).2] at h1'; rw [h1', mul_zero, add_zero] at h0'
    exact hli.ne_zero j (by ext k; fin_cases k <;> [exact h0'; exact h1'])
  have hnot_both_zero : (Φ 0 1) 1 ≠ 0 ∨ (Φ 1 1) 1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hsum' : (Φ 1 1) 0 • Φ 0 1 + (-(Φ 0 1) 0) • Φ 1 1 = 0 := by
      ext k; fin_cases k <;> simp [smul_eq_mul, hboth.1, hboth.2]; ring
    let f : Fin 2 → ℝ := fun j ↦ if j = 0 then (Φ 1 1) 0 else -(Φ 0 1) 0
    have hsum'' : ∑ j : Fin 2, f j • Φ j 1 = 0 := by simpa [f, Fin.sum_univ_two] using hsum'
    have hf0 := Fintype.linearIndependent_iff.mp hli f hsum'' 0
    have hf1 := Fintype.linearIndependent_iff.mp hli f hsum'' 1
    simp only [f, ↓reduceIte, Fin.reduceEq, neg_eq_zero] at hf0 hf1
    exact hp0_ne (by ext k; fin_cases k <;> simp [hf1, hboth.1])
  have hnorm_ge_const : ∀ j : Fin 2, Φ j 1 ≠ 0 → ∃ m > 0, ∀ n : ℕ+, m ≤ ‖Φ j n‖ := fun j hj ↦ by
    by_cases hj1 : (Φ j 1) 1 = 0
    · refine ⟨|(Φ j 1) 0|, abs_pos.mpr fun h0 ↦ hj (by ext k; fin_cases k <;> simp [h0, hj1]),
        fun n ↦ ?_⟩
      have hle := PiLp.norm_apply_le (Φ j n) 0
      rwa [Real.norm_eq_abs, (hcoord j n).1, hj1, mul_zero, add_zero] at hle
    · refine ⟨|(Φ j 1) 1|, abs_pos.mpr hj1, fun n ↦ ?_⟩
      have hle := PiLp.norm_apply_le (Φ j n) 1; rwa [Real.norm_eq_abs, (hcoord j n).2] at hle
  have hnorm_tend_of_ne : ∀ j : Fin 2, (Φ j 1) 1 ≠ 0 →
      Tendsto (fun n : ℕ+ ↦ ‖Φ j n‖) atTop atTop := fun j hj1 ↦ by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((b + |(Φ j 1) 0|) / |(Φ j 1) 1| + 1)
    refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
    have hn_r : (b + |(Φ j 1) 0|) / |(Φ j 1) 1| < (n : ℝ) - 1 := by
      have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul_r := (div_lt_iff₀ (abs_pos.mpr hj1)).mp hn_r
    have habs_prod : ((n : ℝ) - 1) * |(Φ j 1) 1| = |((n : ℝ) - 1) * (Φ j 1) 1| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast n.pos))]
    have htri := abs_add_le ((Φ j 1) 0 + ((n : ℝ) - 1) * (Φ j 1) 1) (-(Φ j 1) 0)
    rw [add_neg_cancel_comm, abs_neg] at htri
    have hle := PiLp.norm_apply_le (Φ j n) 0; rw [Real.norm_eq_abs, (hcoord j n).1] at hle; linarith
  have hprod_top : Tendsto (fun n : ℕ+ ↦ ‖Φ 0 n‖ * ‖Φ 1 n‖) atTop atTop := by
    rcases hnot_both_zero with h01 | h11
    · obtain ⟨m, hm, hge⟩ := hnorm_ge_const 1 hq0_ne
      exact tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hnorm_tend_of_ne 0 h01) (b / m)
        ⟨N, fun n hn ↦ ((div_le_iff₀ hm).mp (hN n hn)).trans
          (mul_le_mul_of_nonneg_left (hge n) (norm_nonneg _))⟩
    · obtain ⟨m, hm, hge⟩ := hnorm_ge_const 0 hp0_ne
      exact tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hnorm_tend_of_ne 1 h11) (b / m)
        ⟨N, fun n hn ↦ ((div_le_iff₀ hm).mp (hN n hn)).trans_eq (mul_comm _ _) |>.trans
          (mul_le_mul_of_nonneg_right (hge n) (norm_nonneg _))⟩
  set C : ℝ := |(Φ 0 1) 0 * (Φ 1 1) 1 - (Φ 0 1) 1 * (Φ 1 1) 0|
  have hsin_eq : ∀ n : ℕ+, Real.sin (fssAngle Φ 0 n) = C / (‖Φ 0 n‖ * ‖Φ 1 n‖) := fun n ↦ by
    have hspan : fssSpanExcept Φ 0 n = Submodule.span ℝ {Φ 1 n} := by
      rw [fssSpanExcept]; congr 1; ext x
      simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff]
      refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun hx ↦ ⟨1, by decide, hx.symm⟩⟩
      fin_cases j <;> [exact absurd rfl hj; exact hx.symm]
    have hdet : (Φ 0 n) 0 * (Φ 1 n) 1 - (Φ 0 n) 1 * (Φ 1 n) 0 =
        (Φ 0 1) 0 * (Φ 1 1) 1 - (Φ 0 1) 1 * (Φ 1 1) 0 := by
      rw [(hcoord 0 n).1, (hcoord 0 n).2, (hcoord 1 n).1, (hcoord 1 n).2]; ring
    rw [fssAngle, hspan, sin_fssAngle_two_eq (hsol_ne 0 n) (hsol_ne 1 n), hdet]
  have hupper_tend :
      Tendsto (fun n : ℕ+ ↦ (Real.pi / 2) * Real.sin (fssAngle Φ 0 n)) atTop (𝓝 0) := by
    simp_rw [hsin_eq]; simpa using (tendsto_const_nhds (x := Real.pi / 2)).mul
      (tendsto_const_nhds.div_atTop hprod_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend
    (fun n ↦ InnerProductGeometry.subspaceAngle_nonneg _ _) (fun n ↦ ?_)
  have hV : fssSpanExcept Φ 0 n ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨Φ 1 n, Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩, hsol_ne 1 n⟩
  have hjordan := Real.mul_le_sin (InnerProductGeometry.subspaceAngle_nonneg (Φ 0 n) _)
    (InnerProductGeometry.subspaceAngle_le_pi_div_two hV)
  calc fssAngle Φ 0 n = (Real.pi / 2) * ((2 / Real.pi) * fssAngle Φ 0 n) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp
    _ ≤ (Real.pi / 2) * Real.sin (fssAngle Φ 0 n) :=
        mul_le_mul_of_nonneg_left hjordan (by positivity)

/-- No fundamental system of solutions of `jordanShearSeq` is splitted. -/
theorem not_isSplittedFSS_jordanShearSeq {Φ : Fin 2 → ℕ+ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : Dynamics.IsFSS jordanShearSeq Φ) : ¬ IsSplittedFSS Φ := by
  rintro ⟨σ, hσ⟩; obtain ⟨γ, hγ, k, hk, _, ρ, hρ, hfreq_lim⟩ := hσ 0
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_fssAngle_jordanShearSeq hΦ)) γ hγ.1
  have hcnt_le : ∀ n : ℕ+, anglePrefixCount Φ 0 γ (k n) σ ≤ (M : ℕ) := fun n ↦ by
    classical
    have hsub : anglePrefixFinset Φ 0 γ (k n) σ ⊆ Finset.Icc (1 : ℕ+) M := fun j hj ↦ by
      rw [mem_anglePrefixFinset_iff] at hj; refine Finset.mem_Icc.mpr ⟨j.pos, ?_⟩
      by_contra hlt
      have hMj : M ≤ j * σ := (not_le.mp hlt).le.trans
        (by change (j : ℕ) ≤ (j : ℕ) * (σ : ℕ); nlinarith [σ.pos])
      have hdist := hM (j * σ) hMj; dsimp only [fssAngle] at hdist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (InnerProductGeometry.subspaceAngle_nonneg (Φ 0 (j * σ)) _)] at hdist
      exact absurd hdist (not_lt.mpr hj.2)
    exact (Finset.card_le_card hsub).trans_eq (card_Icc_pnat M)
  have hzero : Tendsto (fun n : ℕ+ ↦ anglePrefixFreq Φ 0 γ (k n) σ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_div_pnat_zero (M : ℝ)).comp (strictMono_pnat_tendsto_atTop hk))
      (fun n ↦ anglePrefixFreq_nonneg _ _ _ _ _)
      (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast hcnt_le n) (Nat.cast_nonneg _))
  exact hρ.ne' (tendsto_nhds_unique hfreq_lim hzero)

/-- The unipotent shear system `jordanShearSeq` is not a splitted system. -/
theorem not_isSplitted_jordanShearSeq : ¬ IsSplitted jordanShearSeq :=
  fun ⟨_, hΦ, _, hsp⟩ ↦ not_isSplittedFSS_jordanShearSeq hΦ hsp

end JordanShearExample

section LyapunovTransformInvariance

private lemma lyapExp_abs_sub_le {s : ℕ} [NeZero s]
    {L : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : Dynamics.IsLyapunovSeq L)
    (x : ℕ+ → EuclideanSpace ℝ (Fin s)) (n : ℕ+) :
    |Real.log ‖Matrix.toEuclideanLin (L n) (x n)‖ / (n : ℝ) - Real.log ‖x n‖ / (n : ℝ)| ≤
      Real.log (Dynamics.lyapBound L) / (n : ℝ) := by
  have hb1 : 1 ≤ Dynamics.lyapBound L := Dynamics.one_le_lyapBound hL
  have hb_pos : 0 < Dynamics.lyapBound L := zero_lt_one.trans_le hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  by_cases hxn : x n = 0
  · simp [hxn, div_nonneg (Real.log_nonneg hb1) hn_pos.le]
  · have hinj : Function.Injective (Matrix.toEuclideanLin (L n)) := fun u v huv ↦
      WithLp.ofLp_injective 2
        ((Matrix.mulVec_injective_iff_isUnit.mpr (hL.1 n)) (congr_arg WithLp.ofLp huv))
    have hyn : Matrix.toEuclideanLin (L n) (x n) ≠ 0 := fun hy ↦ hxn (hinj (by simpa using hy))
    have hinv_eq : x n = Matrix.toEuclideanLin (L n)⁻¹ (Matrix.toEuclideanLin (L n) (x n)) := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hL.1 n))]
    have hnorm1 : ‖Matrix.toEuclideanLin (L n) (x n)‖ ≤ Dynamics.lyapBound L * ‖x n‖ :=
      (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right (Dynamics.norm_le_lyapBound hL n) (norm_nonneg _))
    have hnorm2 : ‖x n‖ ≤ Dynamics.lyapBound L * ‖Matrix.toEuclideanLin (L n) (x n)‖ := by
      conv_lhs => rw [hinv_eq]
      exact (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right (Dynamics.norm_inv_le_lyapBound hL n) (norm_nonneg _))
    have hlog1 := (Real.log_le_log (norm_pos_iff.mpr hyn) hnorm1).trans_eq
      (Real.log_mul hb_pos.ne' (norm_pos_iff.mpr hxn).ne')
    have hlog2 := (Real.log_le_log (norm_pos_iff.mpr hxn) hnorm2).trans_eq
      (Real.log_mul hb_pos.ne' (norm_pos_iff.mpr hyn).ne')
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hn_pos.le

private lemma isSigmaBrokenAway_lyapTransform {s : ℕ} [NeZero s]
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : Dynamics.IsLyapunovSeq L)
    (hA : Dynamics.IsLyapunovSeq A) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hΦ : Dynamics.IsFSS A Φ) {i : Fin s} {σ : ℕ+} (hbr : IsSigmaBrokenAway Φ i σ) :
    IsSigmaBrokenAway (fun j n ↦ Matrix.toEuclideanLin (L n) (Φ j n)) i σ := by
  by_cases hs1 : s = 1
  · exact False.elim (not_isSigmaBrokenAway_of_eq_one hs1 Φ i σ hbr)
  let Ψ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) := fun j n ↦ Matrix.toEuclideanLin (L n) (Φ j n)
  obtain ⟨γ, hγ, k, hk, hexp_lim, ρ, hρ, hfreq_lim⟩ := hbr
  have hb1 : 1 ≤ Dynamics.lyapBound L := Dynamics.one_le_lyapBound hL
  set c : ℝ := (2 / Real.pi) * ((Dynamics.lyapBound L ^ 2) ^ (s - 1))⁻¹
  obtain ⟨hc_pos, hc_le_one⟩ := scale_factor_pos_and_le_one s (one_le_pow₀ hb1)
  have hγ'_mem : c * γ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨mul_pos hc_pos hγ.1, (mul_le_mul_of_nonneg_left hγ.2 hc_pos.le).trans
      (mul_le_of_le_one_left (by positivity) hc_le_one)⟩
  have hangle : ∀ n : ℕ+, c * fssAngle Φ i n ≤ fssAngle Ψ i n := fun n ↦ by
    have hcond : Matrix.l2CondNumber (L n) ≤ Dynamics.lyapBound L ^ 2 := by
      rw [Matrix.l2CondNumber_def, sq]
      exact mul_le_mul (Dynamics.norm_le_lyapBound hL n) (Dynamics.norm_inv_le_lyapBound hL n)
        (norm_nonneg _) (Dynamics.lyapBound_nonneg L)
    exact fssAngle_map_ge hA hΦ i n (hL.1 n) hcond
  have hfreq_le : ∀ n : ℕ+, anglePrefixFreq Φ i γ n σ ≤ anglePrefixFreq Ψ i (c * γ) n σ := by
    classical intro n
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_))
      (Nat.cast_nonneg _)
    rw [mem_anglePrefixFinset_iff] at hj ⊢
    exact ⟨hj.1, (mul_le_mul_of_nonneg_left hj.2 hc_pos.le).trans (hangle (j * σ))⟩
  have hexp_Ψ :
      Tendsto (fun n : ℕ+ ↦ expAvg Ψ i (k n) σ) atTop (𝓝 (Dynamics.lyapExp (Ψ i))) := by
    rw [Dynamics.lyapExp_lyapTransform hL (Φ i)]
    have hdiff : Tendsto (fun n : ℕ+ ↦ expAvg Ψ i (k n) σ - expAvg Φ i (k n) σ) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hkt : Tendsto (fun n : ℕ+ ↦ k n * σ) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, hN⟩ := tendsto_atTop_atTop.mp (strictMono_pnat_tendsto_atTop hk) b
        ⟨N, fun n hn ↦ (hN n hn).trans
          (Subtype.mk_le_mk.mpr (by change (k n : ℕ) ≤ (k n : ℕ) * (σ : ℕ); nlinarith [σ.pos]))⟩
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
        ((tendsto_const_div_pnat_zero (Real.log (Dynamics.lyapBound L))).comp hkt)) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn' := hN n hn; dsimp only [Function.comp_def] at hn'
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (Real.log_nonneg hb1) (Nat.cast_nonneg _))] at hn'
      rw [Real.dist_eq, sub_zero]; exact (lyapExp_abs_sub_le hL (Φ i) (k n * σ)).trans_lt hn'
    simpa using hexp_lim.add hdiff
  let g : ℕ+ → ℝ := fun n ↦ anglePrefixFreq Ψ i (c * γ) (k n) σ
  have hg_bdd : ∀ n : ℕ+, 0 ≤ g n ∧ g n ≤ 1 := fun n ↦
    ⟨anglePrefixFreq_nonneg _ _ _ _ _, anglePrefixFreq_le_one _ _ _ _ _⟩
  obtain ⟨φ, hφ_mono, _, hg_lim⟩ := exists_strictMono_tendsto_limsup_of_bdd hg_bdd tendsto_id
  have hlimsup_pos : 0 < Filter.limsup g atTop := hρ.trans_le
    (hfreq_lim.limsup_eq.symm.trans_le (limsup_le_limsup
      (Eventually.of_forall fun n ↦ hfreq_le (k n)) hfreq_lim.isCoboundedUnder_le
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ (hg_bdd n).2)⟩))
  exact ⟨c * γ, hγ'_mem, k ∘ φ, hk.comp hφ_mono,
    hexp_Ψ.comp (strictMono_pnat_tendsto_atTop hφ_mono), Filter.limsup g atTop, hlimsup_pos, hg_lim⟩

/-- A Lyapunov transformation preserves the property of a solution being broken away. -/
theorem isBrokenAway_lyapTransform {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : Dynamics.IsLyapunovSeq L)
    (hA : Dynamics.IsLyapunovSeq A) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hΦ : Dynamics.IsFSS A Φ) {i : Fin s} (hbr : IsBrokenAway Φ i) :
    IsBrokenAway (fun j n ↦ Matrix.toEuclideanLin (L n) (Φ j n)) i :=
  have : NeZero s := ⟨(Fin.pos i).ne'⟩
  let ⟨σ, hσ⟩ := hbr
  ⟨σ, isSigmaBrokenAway_lyapTransform hL hA hΦ hσ⟩

/-- A Lyapunov transformation maps a splitted fundamental system of solutions to a splitted
fundamental system of solutions. -/
theorem isSplittedFSS_lyapTransform {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : Dynamics.IsLyapunovSeq L)
    (hA : Dynamics.IsLyapunovSeq A) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hΦ : Dynamics.IsFSS A Φ) (hsp : IsSplittedFSS Φ) :
    IsSplittedFSS (fun j n ↦ Matrix.toEuclideanLin (L n) (Φ j n)) :=
  let ⟨σ, hσ⟩ := hsp
  ⟨σ, fun i ↦ have : NeZero s := ⟨(Fin.pos i).ne'⟩; isSigmaBrokenAway_lyapTransform hL hA hΦ (hσ i)⟩

/-- A Lyapunov transformation preserves the splitness property of a linear discrete-time system. -/
theorem isSplitted_lyapTransform {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : Dynamics.IsLyapunovSeq L)
    (hA : Dynamics.IsLyapunovSeq A) (hsp : IsSplitted A) :
    IsSplitted (Dynamics.lyapTransformSeq L A) := by
  obtain ⟨Φ, hΦ_fss, hΦ_norm, hΦ_sp⟩ := hsp
  let Ψ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) := fun j n ↦ Matrix.toEuclideanLin (L n) (Φ j n)
  have hΨ_fss : Dynamics.IsFSS (Dynamics.lyapTransformSeq L A) Ψ :=
    Dynamics.isFSS_lyapTransformSeq hL.1 hΦ_fss
  have hΨ_sp : IsSplittedFSS Ψ := isSplittedFSS_lyapTransform hL hA hΦ_fss hΦ_sp
  by_cases hs0 : s = 0
  · subst hs0
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun u v ↦ by ext j; exact Fin.elim0 j⟩
    refine ⟨Ψ, hΨ_fss, fun α ↦ ?_, hΨ_sp⟩
    have hbot : Dynamics.lyapSubspace (Dynamics.lyapTransformSeq L A) α = ⊥ := Submodule.ext
      fun x ↦ ⟨fun _ ↦ (Submodule.mem_bot ℝ).mpr (Subsingleton.elim x 0),
        fun hx ↦ (Submodule.mem_bot ℝ).mp hx ▸ Submodule.zero_mem _⟩
    rw [hbot, finrank_bot, Finset.card_eq_zero.mpr]
    exact Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.elim0 j
  · have : NeZero s := ⟨hs0⟩
    exact ⟨Ψ, hΨ_fss, (Dynamics.isNormalFSS_lyapTransformSeq hL hA hΦ_fss).mpr hΦ_norm, hΨ_sp⟩

private lemma lyapExp_sum_le_sup' {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : Dynamics.IsLyapunovSeq A) {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (c : ι → ℝ) (v : ι → ℕ+ → EuclideanSpace ℝ (Fin s))
    (hsol : ∀ i ∈ J, Dynamics.IsLinearDiscreteSol A (v i))
    (hc : ∀ i ∈ J, c i ≠ 0) (hsum0 : ∑ i ∈ J, c i • v i ≠ 0) :
    Dynamics.lyapExp (∑ i ∈ J, c i • v i) ≤ J.sup' hJ (fun i ↦ Dynamics.lyapExp (v i)) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => simp [Dynamics.lyapExp_smul_eq (hc a (Finset.mem_singleton_self a))]
  | cons a J' haJ' hJ' ih =>
    have hsub : ∀ i ∈ J', i ∈ Finset.cons a J' haJ' := fun i hi ↦ Finset.mem_cons_of_mem hi
    set S := ∑ i ∈ J', c i • v i; rw [Finset.sum_cons] at hsum0 ⊢
    by_cases hS0 : S = 0
    · rw [show c a • v a + S = c a • v a by simp [hS0],
        Dynamics.lyapExp_smul_eq (hc a (Finset.mem_cons_self a _)), Finset.sup'_cons hJ']
      exact le_sup_left
    have hS_le := ih (fun i hi ↦ hsol i (hsub i hi)) (fun i hi ↦ hc i (hsub i hi)) hS0
    have hadd := Dynamics.lyapExp_add_le hA
      (Dynamics.isLinearDiscreteSol_smul (c a) (hsol a (Finset.mem_cons_self a _)))
      (Dynamics.isLinearDiscreteSol_sum J' fun i hi ↦
        Dynamics.isLinearDiscreteSol_smul (c i) (hsol i (hsub i hi))) hsum0
    rw [Dynamics.lyapExp_smul_eq (hc a (Finset.mem_cons_self a _))] at hadd
    rw [Finset.sup'_cons hJ']; exact hadd.trans (sup_le_sup le_rfl hS_le)

private lemma solOfInit_single_collinear_of_diag {s : ℕ} (d : ℕ+ → Fin s → ℝ)
    (hd : Dynamics.IsLyapunovSeq fun n ↦ Matrix.diagonal (d n)) (i : Fin s) (n : ℕ+) :
    ∃ r : ℝ, r ≠ 0 ∧
      Dynamics.solOfInit (fun k ↦ Matrix.diagonal (d k)) 1 (EuclideanSpace.single i (1 : ℝ)) n =
        r • EuclideanSpace.single i (1 : ℝ) := by
  let D : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun k ↦ Matrix.diagonal (d k)
  let e : Fin s → EuclideanSpace ℝ (Fin s) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hd_ne : ∀ (k : ℕ+) (j : Fin s), d k j ≠ 0 := fun k j ↦
    (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp (hd.1 k)) j).ne_zero
  have hdiag_e : ∀ (k : ℕ+) (j : Fin s),
      Matrix.toEuclideanLin (D k) (e j) = d k j • e j := fun k j ↦ by
    ext m; simp only [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    by_cases hmj : m = j <;> simp [e, EuclideanSpace.single, hmj]
  induction n using PNat.recOn with
  | one => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hn_eq⟩ := ih
    refine ⟨d n i * r, mul_ne_zero (hd_ne n i) hr, ?_⟩
    rw [Dynamics.isLinearDiscreteSol_solOfInit hd.1 1 (e i) n, hn_eq, map_smul, hdiag_e,
      smul_smul, mul_comm r _]

/-- For any diagonal Lyapunov system $D(n) = \mathrm{diag}(d(n))$ in positive dimension, the
solutions with standard basis initial conditions $x_i(1) = e_i$ form a normal fundamental system of
solutions. -/
theorem isNormalFSS_solOfInit_single_of_diag {s : ℕ} [NeZero s] (d : ℕ+ → Fin s → ℝ)
    (hd : Dynamics.IsLyapunovSeq fun n ↦ Matrix.diagonal (d n)) :
    let D := fun n ↦ Matrix.diagonal (d n)
    let Φ := fun i ↦ Dynamics.solOfInit D 1 (EuclideanSpace.single i (1 : ℝ))
    Dynamics.IsFSS D Φ ∧ Dynamics.IsNormalFSS D Φ := by
  intro D Φ
  let e : Fin s → EuclideanSpace ℝ (Fin s) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hΦ_sol : ∀ i, Dynamics.IsLinearDiscreteSol D (Φ i) :=
    fun i ↦ Dynamics.isLinearDiscreteSol_solOfInit hd.1 1 (e i)
  have he_li : LinearIndependent ℝ e := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [e, EuclideanSpace.single, Pi.single_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v i) hc
  have hΦ_fss : Dynamics.IsFSS D Φ :=
    (Dynamics.isFSS_iff_linearIndependent_at hd.1 hΦ_sol 1).mpr (by simpa [Φ] using he_li)
  refine ⟨hΦ_fss, ?_⟩
  rw [Dynamics.isNormalFSS_iff_isIncompressibleFSS hd hΦ_fss]; intro c hc
  set J : Finset (Fin s) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hJ : J.Nonempty := Finset.filter_nonempty_iff.mpr (by simpa using hc)
  let x : ℕ+ → EuclideanSpace ℝ (Fin s) := ∑ i, c i • Φ i
  have hx_sol : Dynamics.IsLinearDiscreteSol D x :=
    Dynamics.isLinearDiscreteSol_sum Finset.univ fun i _ ↦
      Dynamics.isLinearDiscreteSol_smul (c i) (hΦ_sol i)
  have hx_ne : x ≠ 0 := fun hx0 ↦ let ⟨i₀, hi₀⟩ := hc
    hi₀ (Fintype.linearIndependent_iff.mp he_li c (by simpa [x, Φ] using congrFun hx0 1) i₀)
  have hsum_filter : ∑ i ∈ J, c i • Φ i = x :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
  have hle : Dynamics.lyapExp x ≤ J.sup' hJ (fun i ↦ Dynamics.lyapExp (Φ i)) := by
    rw [← hsum_filter]; exact lyapExp_sum_le_sup' hd J hJ c Φ (fun i _ ↦ hΦ_sol i)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) (hsum_filter ▸ hx_ne)
  refine le_antisymm hle (Finset.sup'_le hJ _ fun j hj ↦ ?_)
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2; rw [← Dynamics.lyapExp_smul_eq hcj (Φ j)]
  have hpt : ∀ n : ℕ+, Real.log ‖(c j • Φ j) n‖ / (n : ℝ) ≤ Real.log ‖x n‖ / (n : ℝ) := fun n ↦ by
    obtain ⟨r, hr, hjr⟩ := solOfInit_single_collinear_of_diag d hd j n
    change Φ j n = r • e j at hjr
    have he_norm : ‖e j‖ = 1 := by simp [e]
    have hnorm_j : ‖(c j • Φ j) n‖ = |c j * r| := by
      rw [Pi.smul_apply, hjr, smul_smul, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
    have hnorm_le : ‖(c j • Φ j) n‖ ≤ ‖x n‖ := by
      have hsum_j : x n j = c j * r := by
        have h1 : x n j = ∑ i : Fin s, (c i • Φ i n).ofLp j := by
          simp only [x, Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul]
        rw [h1, Finset.sum_eq_single j (fun i _ hij ↦ by
          obtain ⟨s_i, _, hir⟩ := solOfInit_single_collinear_of_diag d hd i n
          change Φ i n = s_i • e i at hir
          simp [hir, e, EuclideanSpace.single, Ne.symm hij])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp [hjr, e, EuclideanSpace.single]
      rw [hnorm_j, ← hsum_j, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x n) j
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (hnorm_j ▸ abs_pos.mpr (mul_ne_zero hcj hr)) hnorm_le) (Nat.cast_nonneg _)
  have hcj_ne : c j • Φ j ≠ 0 := fun h0 ↦ hcj (by
    have h1 := congrFun h0 1
    simp only [Pi.smul_apply, Pi.zero_apply, Φ, Dynamics.solOfInit_self] at h1
    exact (smul_eq_zero.mp h1).resolve_right (he_li.ne_zero j))
  obtain ⟨m, hm⟩ := Dynamics.bddBelow_expAvg_of_isLinearDiscreteSol hd
    (Dynamics.isLinearDiscreteSol_smul (c j) (hΦ_sol j)) hcj_ne
  obtain ⟨M, hM⟩ := Dynamics.bddAbove_expAvg_of_isLinearDiscreteSol hd hx_sol
  exact Filter.limsup_le_limsup (Eventually.of_forall hpt)
    ⟨m, fun _ hb ↦ let ⟨n, hn⟩ := (eventually_map.mp hb).exists; (hm ⟨n, rfl⟩).trans hn⟩
    ⟨M, eventually_map.mpr (Eventually.of_forall fun n ↦ hM ⟨n, rfl⟩)⟩

/-- For any diagonal Lyapunov system $D(n) = \mathrm{diag}(d(n))$ in dimension `s ≥ 2`, the
standard coordinate solutions $x_i(1) = e_i$ maintain constant pairwise orthogonal angles
`fssAngle Φ i n = π / 2` for all `i` and `n`. -/
theorem fssAngle_solOfInit_single_of_diag {s : ℕ} (hs : 2 ≤ s) (d : ℕ+ → Fin s → ℝ)
    (hd : Dynamics.IsLyapunovSeq fun n ↦ Matrix.diagonal (d n)) (i : Fin s) (n : ℕ+) :
    fssAngle
      (fun j ↦ Dynamics.solOfInit (fun k ↦ Matrix.diagonal (d k)) 1 (EuclideanSpace.single j 1))
      i n = Real.pi / 2 := by
  let Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) :=
    fun j ↦ Dynamics.solOfInit (fun k ↦ Matrix.diagonal (d k)) 1 (EuclideanSpace.single j (1 : ℝ))
  let j₀ : Fin s := if h : i.1 + 1 < s then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ≠ i := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [j₀] at hv
    split_ifs at hv with hlt <;> simp_all; omega
  obtain ⟨_, hrj, hj_eq⟩ := solOfInit_single_collinear_of_diag d hd j₀ n
  have hV : fssSpanExcept Φ i n ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨Φ j₀ n, Submodule.subset_span ⟨⟨j₀, hj₀⟩, rfl⟩, fun h0 ↦ hrj (by
      simpa [Φ, hj_eq, EuclideanSpace.single] using
        congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v j₀) h0)⟩
  have horth : ∀ q ∈ fssSpanExcept Φ i n, ⟪Φ i n, q⟫ = 0 := fun q hq ↦ by
    rw [fssSpanExcept] at hq; induction hq using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨⟨j, hj⟩, rfl⟩ := hy
      obtain ⟨_, _, hi_eq⟩ := solOfInit_single_collinear_of_diag d hd i n
      obtain ⟨_, _, hj_eq'⟩ := solOfInit_single_collinear_of_diag d hd j n
      have hij : ⟪(EuclideanSpace.single i (1 : ℝ)), (EuclideanSpace.single j (1 : ℝ))⟫ = 0 := by
        rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : k = i <;> simp [EuclideanSpace.single, hki, hj]
      dsimp only [Φ]; rw [hi_eq, hj_eq', inner_smul_left, inner_smul_right, hij]; simp
    | zero => exact inner_zero_right _
    | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
  obtain ⟨q₀, hq₀V, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hpi2 : ∀ q ∈ fssSpanExcept Φ i n, InnerProductGeometry.angle (Φ i n) q = Real.pi / 2 :=
    fun q hq ↦ (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (Φ i n) q).mp
      (horth q hq)
  have hset : { θ : ℝ | ∃ q ∈ fssSpanExcept Φ i n, q ≠ 0 ∧
      θ = InnerProductGeometry.angle (Φ i n) q } = {Real.pi / 2} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨q₀, hq₀V, hq₀_ne, (hpi2 q₀ hq₀V).symm⟩, fun θ ⟨q, hqV, _, hθ⟩ ↦ hθ.trans (hpi2 q hqV)⟩
  rw [fssAngle, InnerProductGeometry.subspaceAngle_def, hset, csInf_singleton]

/-- Any diagonal Lyapunov system in dimension `s ≥ 2` (ensuring nontrivial complementary solution
subspaces) is splitted. -/
theorem isSplitted_of_diag {s : ℕ} (hs : 2 ≤ s) (d : ℕ+ → Fin s → ℝ)
    (hd : Dynamics.IsLyapunovSeq fun n ↦ Matrix.diagonal (d n)) :
    IsSplitted (fun n ↦ Matrix.diagonal (d n)) := by
  have : NeZero s := ⟨by omega⟩
  let D : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ Matrix.diagonal (d n)
  let Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) :=
    fun i ↦ Dynamics.solOfInit D 1 (EuclideanSpace.single i (1 : ℝ))
  obtain ⟨hΦ_fss, hΦ_norm⟩ := isNormalFSS_solOfInit_single_of_diag d hd
  refine ⟨Φ, hΦ_fss, hΦ_norm, 1, fun i ↦ ?_⟩
  have hfreq_one : ∀ m : ℕ+, anglePrefixFreq Φ i (Real.pi / 2) m 1 = 1 := fun m ↦ by
    classical
    have hfin : anglePrefixFinset Φ i (Real.pi / 2) m 1 = Finset.Icc (1 : ℕ+) m := by
      ext j
      rw [mem_anglePrefixFinset_iff, Finset.mem_Icc, fssAngle_solOfInit_single_of_diag hs d hd i]
      exact ⟨fun h ↦ ⟨j.pos, h.1⟩, fun h ↦ ⟨h.2, le_rfl⟩⟩
    rw [anglePrefixFreq, anglePrefixCount, hfin, card_Icc_pnat,
      div_self (Nat.cast_ne_zero.mpr (PNat.ne_zero m))]
  obtain ⟨m, hm⟩ :=
    Dynamics.bddBelow_expAvg_of_isLinearDiscreteSol hd (hΦ_fss.1 i) (hΦ_fss.2.ne_zero i)
  obtain ⟨M, hM⟩ := Dynamics.bddAbove_expAvg_of_isLinearDiscreteSol hd (hΦ_fss.1 i)
  obtain ⟨k, hk_mono, _, hk_lim⟩ := exists_strictMono_tendsto_limsup_of_bdd
    (u := fun n : ℕ+ ↦ Real.log ‖Φ i n‖ / (n : ℝ))
    (fun n ↦ ⟨hm ⟨n, rfl⟩, hM ⟨n, rfl⟩⟩) tendsto_id
  exact ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, k, hk_mono,
    by simpa [expAvg, Dynamics.lyapExp_def] using hk_lim, 1, zero_lt_one,
    by simp_rw [hfreq_one]; exact tendsto_const_nhds⟩

/-- Any linear discrete-time system in dimension `s ≥ 2` (ensuring nontrivial complementary solution
subspaces) reducible to diagonal form by a Lyapunov transformation is splitted. -/
theorem isSplitted_of_lyapTransform_diag {s : ℕ} (hs : 2 ≤ s)
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : Dynamics.IsLyapunovSeq L)
    (hA : Dynamics.IsLyapunovSeq A) (d : ℕ+ → Fin s → ℝ)
    (hdiag : ∀ n : ℕ+, Dynamics.lyapTransformSeq L A n = Matrix.diagonal (d n)) :
    IsSplitted A := by
  have hD_eq : Dynamics.lyapTransformSeq L A = fun n ↦ Matrix.diagonal (d n) := funext hdiag
  have hLA : Dynamics.IsLyapunovSeq (Dynamics.lyapTransformSeq L A) :=
    Dynamics.isLyapunovSeq_lyapTransformSeq hL hA
  have hspD : IsSplitted (Dynamics.lyapTransformSeq L A) :=
    hD_eq ▸ isSplitted_of_diag hs d (hD_eq ▸ hLA)
  let Linv : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ (L n)⁻¹
  have hLinv : Dynamics.IsLyapunovSeq Linv :=
    ⟨fun n ↦ Matrix.isUnit_nonsing_inv_iff.mpr (hL.1 n), hL.2.2, ⟨Dynamics.lyapBound L, by
      rintro _ ⟨n, rfl⟩; dsimp only
      rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hL.1 n))]
      exact Dynamics.norm_le_lyapBound hL n⟩⟩
  have hback : Dynamics.lyapTransformSeq Linv (Dynamics.lyapTransformSeq L A) = A := by
    ext n i j
    have hdet1 : IsUnit (L (n + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hL.1 (n + 1))
    have hdet0 : IsUnit (L n).det := (Matrix.isUnit_iff_isUnit_det _).mp (hL.1 n)
    have hmat : Linv (n + 1) * (L (n + 1) * A n * (L n)⁻¹) * (Linv n)⁻¹ = A n := by
      simp only [Linv, Matrix.nonsing_inv_nonsing_inv _ hdet0, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ (L (n + 1)), Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ hdet0, Matrix.mul_one]
    simp only [Dynamics.lyapTransformSeq_def]
    exact congrArg (fun M : Matrix (Fin s) (Fin s) ℝ ↦ M i j) hmat
  exact hback ▸ isSplitted_lyapTransform hLinv hLA hspD

end LyapunovTransformInvariance

end Papers.arxiv_2106_14691
