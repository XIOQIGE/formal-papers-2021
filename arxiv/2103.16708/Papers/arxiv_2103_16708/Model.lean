module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.PSeries

/-!
# Preferential Attachment with Edge Insertion and Bootstrap Percolation Models

Formalizes the definitions, regularity classes, normalizing functions, Markovian multigraph
process $\{G_t(f)\}_{t \ge 1}$ on `Graph ℕ ℕ`, and bootstrap percolation process
$\mathbb{Q}_{G,a,r}$ from Section 1 (`intro_nova.tex`) and
Section 2 (`bound_on_the_degree.tex`) of Alves and Ribeiro (`arXiv:2103.16708v1`).

## Main declarations

- Regularity classes (`intro_nova.tex:38-61`):
  `Papers.arxiv_2103_16708.IsEdgeStepFn`, `Papers.arxiv_2103_16708.DecreasesTo`,
  `Papers.arxiv_2103_16708.SatisfiesVInf`, `Papers.arxiv_2103_16708.SatisfiesCondS`,
  and `Papers.arxiv_2103_16708.InRES`.
- Normalizing functions (`intro_nova.tex:69-72`, `bound_on_the_degree.tex:45-48`):
  `Papers.arxiv_2103_16708.phi`, `Papers.arxiv_2103_16708.xi`, and `phi_eq_mul_xi`.
- Preferential attachment with edge insertion (`intro_nova.tex:20-34`):
  `Papers.arxiv_2103_16708.PAState`, `Papers.arxiv_2103_16708.PAState.toGraph`,
  `Papers.arxiv_2103_16708.paLaw`, `Papers.arxiv_2103_16708.paGraph`,
  `Papers.arxiv_2103_16708.paDegree`, `Papers.arxiv_2103_16708.paVertexCount`,
  `Papers.arxiv_2103_16708.paNeighborCard`, `Papers.arxiv_2103_16708.paBirthTime`,
  `Papers.arxiv_2103_16708.paDegOneSet`, `Papers.arxiv_2103_16708.paDegOneCard`.
- Bootstrap percolation (`intro_nova.tex:92-102, 118-120`):
  `Papers.arxiv_2103_16708.bpStep`, `Papers.arxiv_2103_16708.bpIter`,
  `Papers.arxiv_2103_16708.bpFinal`, `Papers.arxiv_2103_16708.bpOutbreakTime`,
  `Papers.arxiv_2103_16708.bpProb`, `Papers.arxiv_2103_16708.bpLaw`.
- Non-vacuity witness: `Papers.arxiv_2103_16708.exists_inRES_satisfiesCondS`.

## Source correspondence

- `intro_nova.tex:20-34` (PA rule): `PAState`, `PAState.toGraph`, `paLaw`, `paGraph`,
  `paDegree`.
- `intro_nova.tex:38-61` (conditions `(D_p)`, `(S)`, `(RES)`): `IsEdgeStepFn`,
  `DecreasesTo`, `SatisfiesVInf`, `SatisfiesCondS`, `InRES`.
- `intro_nova.tex:69-72` (definition of `φ(t)`) and `bound_on_the_degree.tex:45-48`
  (definition of `ξ(s)`): `phi`, `xi`, `phi_eq_mul_xi`.
- `intro_nova.tex:92-102, 118-120` (bootstrap percolation and `τ_c`): `bpStep`, `bpIter`, `bpFinal`,
  `bpOutbreakTime`, `bpLaw`.

## Formalization notes

In `intro_nova.tex:30`, the Bernoulli parameter at step $t \to t+1$ is written $f(t)$,
whereas the definition of $\phi(t)$, Lemma 2.1, Lemma 3.4, and Lemma 3.5 consistently use $f(t+1)$
at step $t \to t+1$; `paLaw` follows the $f(s+1)$ convention used in all proofs.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Edge-step functions and regularity conditions -/

/-- An edge-step function `f : ℝ → ℝ` takes values in `[0, 1]` on `[1, ∞)`. -/
def IsEdgeStepFn (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → 0 ≤ f t ∧ f t ≤ 1

/-- Characterization of `IsEdgeStepFn f`. -/
@[simp, grind =]
lemma isEdgeStepFn_iff {f : ℝ → ℝ} :
    IsEdgeStepFn f ↔ ∀ t : ℝ, 1 ≤ t → 0 ≤ f t ∧ f t ≤ 1 := Iff.rfl

/-- Definitional unfolding of `IsEdgeStepFn f`. -/
lemma isEdgeStepFn_def (f : ℝ → ℝ) :
    IsEdgeStepFn f = ∀ t : ℝ, 1 ≤ t → 0 ≤ f t ∧ f t ≤ 1 := by
  unfold IsEdgeStepFn; rfl

lemma IsEdgeStepFn.nonneg {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ f t :=
  (hf t ht).1

lemma IsEdgeStepFn.le_one {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {t : ℝ} (ht : 1 ≤ t) : f t ≤ 1 :=
  (hf t ht).2

lemma IsEdgeStepFn.nonneg_nat {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) :
    0 ≤ f ((s : ℝ) + 1) :=
  hf.nonneg (by exact_mod_cast Nat.le_succ_of_le hs)

lemma IsEdgeStepFn.le_one_nat {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) :
    f ((s : ℝ) + 1) ≤ 1 :=
  hf.le_one (by exact_mod_cast Nat.le_succ_of_le hs)

/-- Condition `(D_p)`: `f` decreases monotonically on `[1, ∞)` to `p`. -/
def DecreasesTo (f : ℝ → ℝ) (p : ℝ) : Prop :=
  AntitoneOn f (Set.Ici 1) ∧ Tendsto f atTop (𝓝 p)

/-- Characterization of `DecreasesTo f p`. -/
@[simp, grind =]
lemma decreasesTo_iff {f : ℝ → ℝ} {p : ℝ} :
    DecreasesTo f p ↔ AntitoneOn f (Set.Ici 1) ∧ Tendsto f atTop (𝓝 p) := Iff.rfl

/-- Definitional unfolding of `DecreasesTo f p`. -/
lemma decreasesTo_def (f : ℝ → ℝ) (p : ℝ) :
    DecreasesTo f p = (AntitoneOn f (Set.Ici 1) ∧ Tendsto f atTop (𝓝 p)) := by
  unfold DecreasesTo; rfl

/-- Condition `(V_∞)`: `∑_{s ≥ 1} f(s + 1) = ∞`. -/
def SatisfiesVInf (f : ℝ → ℝ) : Prop :=
  ¬ Summable (fun s : ℕ ↦ f ((s : ℝ) + 1))

/-- Characterization of `SatisfiesVInf f`. -/
@[simp, grind =]
lemma satisfiesVInf_iff {f : ℝ → ℝ} :
    SatisfiesVInf f ↔ ¬ Summable (fun s : ℕ ↦ f ((s : ℝ) + 1)) := Iff.rfl

/-- Definitional unfolding of `SatisfiesVInf f`. -/
lemma satisfiesVInf_def (f : ℝ → ℝ) :
    SatisfiesVInf f = ¬ Summable (fun s : ℕ ↦ f ((s : ℝ) + 1)) := by
  unfold SatisfiesVInf; rfl

/-- Condition `(S)`: `∑_{s ≥ 1} f(s + 1) / (s + 1) < ∞`. -/
def SatisfiesCondS (f : ℝ → ℝ) : Prop :=
  Summable (fun s : ℕ ↦ f ((s : ℝ) + 1) / ((s : ℝ) + 1))

/-- Characterization of `SatisfiesCondS f`. -/
@[simp, grind =]
lemma satisfiesCondS_iff {f : ℝ → ℝ} :
    SatisfiesCondS f ↔ Summable (fun s : ℕ ↦ f ((s : ℝ) + 1) / ((s : ℝ) + 1)) := Iff.rfl

/-- Definitional unfolding of `SatisfiesCondS f`. -/
lemma satisfiesCondS_def (f : ℝ → ℝ) :
    SatisfiesCondS f = Summable (fun s : ℕ ↦ f ((s : ℝ) + 1) / ((s : ℝ) + 1)) := by
  unfold SatisfiesCondS; rfl

/-- The regularity class `RES(-γ)`: edge-step functions satisfying `(D_0)` that are regularly
varying at `+∞` of index `-γ`. -/
def InRES (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  IsEdgeStepFn f ∧ DecreasesTo f 0 ∧ Asymptotics.IsRegularlyVarying f (-γ)

/-- Characterization of `InRES f γ`. -/
@[simp, grind =]
lemma inRES_iff {f : ℝ → ℝ} {γ : ℝ} :
    InRES f γ ↔ IsEdgeStepFn f ∧ DecreasesTo f 0 ∧ Asymptotics.IsRegularlyVarying f (-γ) :=
  Iff.rfl

/-- Definitional unfolding of `InRES f γ`. -/
lemma inRES_def (f : ℝ → ℝ) (γ : ℝ) :
    InRES f γ = (IsEdgeStepFn f ∧ DecreasesTo f 0 ∧ Asymptotics.IsRegularlyVarying f (-γ)) := by
  unfold InRES; rfl

/-- Every `f ∈ RES(-γ)` is strictly positive everywhere on `[1, ∞)`. -/
lemma InRES.pos_of_one_le {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ) {t : ℝ} (ht : 1 ≤ t) :
    0 < f t := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hf.2.2.eventually_pos
  let M : ℝ := max t T
  have hM1 : 1 ≤ M := ht.trans (le_max_left t T)
  have hMT : T ≤ M := le_max_right t T
  have htM : t ≤ M := le_max_left t T
  exact (hT M hMT).trans_le (hf.2.1.1 ht hM1 htM)

/-- Canonical monotone extension of `f` to `ℝ` equal to `f` on `[1, ∞)` and `f 1` on `(-∞, 1)`. -/
def clampOne (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1 ≤ t then f t else f 1

/-- Definitional unfolding of `clampOne`. -/
lemma clampOne_def (f : ℝ → ℝ) (t : ℝ) :
    clampOne f t = if 1 ≤ t then f t else f 1 := by
  unfold clampOne; rfl

@[simp]
lemma clampOne_eq_of_one_le {f : ℝ → ℝ} {t : ℝ} (ht : 1 ≤ t) : clampOne f t = f t := by
  simp [clampOne, ht]

@[simp]
lemma clampOne_eq_of_lt_one {f : ℝ → ℝ} {t : ℝ} (ht : t < 1) : clampOne f t = f 1 := by
  simp [clampOne, not_le.mpr ht]

lemma clampOne_eventuallyEq (f : ℝ → ℝ) : clampOne f =ᶠ[atTop] f := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact clampOne_eq_of_one_le ht

lemma DecreasesTo.antitone_clampOne {f : ℝ → ℝ} {p : ℝ} (hf : DecreasesTo f p) :
    Antitone (clampOne f) := by
  intro a b hab
  dsimp only [clampOne]
  split_ifs with hb ha ha
  · exact hf.1 ha hb hab
  · exact hf.1 le_rfl hb hb
  · exfalso; exact hb (ha.trans hab)
  · exact le_rfl

lemma DecreasesTo.measurable_clampOne {f : ℝ → ℝ} {p : ℝ} (hf : DecreasesTo f p) :
    Measurable (clampOne f) :=
  hf.antitone_clampOne.measurable

lemma InRES.isRegularlyVarying_clampOne {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ) :
    Asymptotics.IsRegularlyVarying (clampOne f) (-γ) :=
  hf.2.2.congr (clampOne_eventuallyEq f).symm

/-- Non-vacuity witness showing `f(t) = t ^ (-1 / 2)` satisfies `IsEdgeStepFn`, `InRES f (1 / 2)`,
`SatisfiesCondS f`, and `SatisfiesVInf f` simultaneously. -/
theorem exists_inRES_satisfiesCondS :
    ∃ f : ℝ → ℝ, InRES f (1 / 2) ∧ SatisfiesCondS f ∧ SatisfiesVInf f := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  refine ⟨f, ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    refine ⟨Real.rpow_nonneg ht_pos.le _, ?_⟩
    dsimp only [f]
    rw [Real.rpow_neg ht_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht (by norm_num))
  · intro a ha b hb hab
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
    dsimp only [f]
    rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_le_rpow ha_pos.le hab (by norm_num))
  · have hlim : Tendsto (fun t : ℝ ↦ (t ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).inv_tendsto_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [f]
    rw [Real.rpow_neg ht.le]
  · simpa [f] using Asymptotics.isRegularlyVarying_rpow (-(1 / 2 : ℝ))
  · rw [satisfiesCondS_iff]
    have hsum : Summable (fun s : ℕ ↦ ((s : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
      have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ)) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      exact ((summable_nat_add_iff 1).mpr h).congr fun s ↦ by push_cast; rfl
    refine hsum.congr fun s ↦ ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    dsimp only [f]
    rw [← Real.rpow_sub_one hs_pos.ne']
    ring_nf
  · rw [satisfiesVInf_iff]
    intro hsum
    have hsum' : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      refine (summable_nat_add_iff 1).mp ?_
      exact hsum.congr fun s ↦ by dsimp only [f]; push_cast; rfl
    have hlt := Real.summable_nat_rpow.mp hsum'
    norm_num at hlt

/-! ### 2. Normalizing functions `φ(t, f)` and `ξ(s, f)` -/

/-- Normalizing product `φ(t, f) = ∏_{s=1}^{t-1} (1 + 1/s - f(s+1)/(2s))`. -/
def phi (f : ℝ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.Ico 1 t, (1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ)))

/-- Definitional unfolding of `phi f t`. -/
lemma phi_def (f : ℝ → ℝ) (t : ℕ) :
    phi f t = ∏ s ∈ Finset.Ico 1 t, (1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ))) := by
  unfold phi; rfl

@[simp]
lemma phi_one (f : ℝ → ℝ) : phi f 1 = 1 := by
  simp [phi]

lemma phi_succ (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    phi f (t + 1) = phi f t * (1 + 1 / (t : ℝ) - f ((t : ℝ) + 1) / (2 * (t : ℝ))) := by
  simp [phi, Finset.prod_Ico_succ_top ht]

/-- Normalized product `ξ(s, f) = φ(s, f) / s = ∏_{r=1}^{s-1} (1 - f(r+1)/(2(r+1)))`. -/
def xi (f : ℝ → ℝ) (s : ℕ) : ℝ :=
  ∏ r ∈ Finset.Ico 1 s, (1 - f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1)))

/-- Definitional unfolding of `xi f s`. -/
lemma xi_def (f : ℝ → ℝ) (s : ℕ) :
    xi f s = ∏ r ∈ Finset.Ico 1 s, (1 - f ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) := by
  unfold xi; rfl

@[simp]
lemma xi_one (f : ℝ → ℝ) : xi f 1 = 1 := by
  simp [xi]

lemma xi_succ (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    xi f (s + 1) = xi f s * (1 - f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1))) := by
  simp [xi, Finset.prod_Ico_succ_top hs]

lemma xi_pos {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) : 0 < xi f s := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [xi_succ f hk]
    refine mul_pos ih ?_
    have hf_le : f ((k : ℝ) + 1) ≤ 1 := hf.le_one_nat hk
    have hdiv : f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith

lemma xi_le_one {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) : xi f s ≤ 1 := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [xi_succ f hk]
    have hfac_nonneg : 0 ≤ 1 - f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) := by
      have hf_le : f ((k : ℝ) + 1) ≤ 1 := hf.le_one_nat hk
      have hdiv : f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        linarith
      linarith
    have hfac_le : 1 - f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      have hnonneg : 0 ≤ f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) :=
        div_nonneg (hf.nonneg_nat hk) (by positivity)
      linarith
    nlinarith [xi_pos hf hk]

lemma xi_antitone {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    xi f t ≤ xi f s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [xi_succ f (hs.trans hk)]
    have hfac_le : 1 - f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      have hnonneg : 0 ≤ f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) :=
        div_nonneg (hf.nonneg_nat (hs.trans hk)) (by positivity)
      linarith
    nlinarith [xi_pos hf (hs.trans hk)]

/-- Identity `φ(s, f) = s * ξ(s, f)` for all `s ≥ 1`. -/
theorem phi_eq_mul_xi (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    phi f s = (s : ℝ) * xi f s := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [phi_succ f hk, ih, xi_succ f hk, Nat.cast_add, Nat.cast_one]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    calc (k : ℝ) * xi f k * (1 + 1 / (k : ℝ) - f ((k : ℝ) + 1) / (2 * (k : ℝ)))
        = xi f k * ((k : ℝ) * (1 + 1 / (k : ℝ) - f ((k : ℝ) + 1) / (2 * (k : ℝ)))) := by ring
      _ = xi f k * (((k : ℝ) + 1) * (1 - f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)))) := by
          congr 1; field_simp
      _ = ((k : ℝ) + 1) * (xi f k * (1 - f ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)))) := by ring

lemma phi_pos {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) : 0 < phi f s := by
  rw [phi_eq_mul_xi f hs]
  exact mul_pos (Nat.cast_pos.mpr hs) (xi_pos hf hs)

lemma phi_strictMono {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s t : ℕ} (hs : 1 ≤ s) (hst : s < t) :
    phi f s < phi f t := by
  induction t, hst using Nat.le_induction with
  | base =>
    rw [phi_succ f hs]
    have hfac : 1 < 1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ)) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hf_le : f ((s : ℝ) + 1) ≤ 1 := hf.le_one_nat hs
      have hdiv : f ((s : ℝ) + 1) / (2 * (s : ℝ)) ≤ 1 / (2 * (s : ℝ)) :=
        div_le_div_of_nonneg_right hf_le (by positivity)
      have hhalf : 1 / (2 * (s : ℝ)) < 1 / (s : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hs_pos]; linarith
      linarith
    exact lt_mul_of_one_lt_right (phi_pos hf hs) hfac
  | succ k hk ih =>
    have h1 : phi f k < phi f (k + 1) := by
      rw [phi_succ f (hs.trans (Nat.le_of_lt hk))]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hf_le : f ((k : ℝ) + 1) ≤ 1 := hf.le_one_nat (hs.trans (Nat.le_of_lt hk))
      have hdiv : f ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hf_le (by positivity)
      have hhalf : 1 / (2 * (k : ℝ)) < 1 / (k : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
      exact lt_mul_of_one_lt_right (phi_pos hf (hs.trans (Nat.le_of_lt hk))) (by linarith)
    exact ih.trans h1

lemma phi_mono {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    phi f s ≤ phi f t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (phi_strictMono hf hs hlt).le

/-! ### 3. Preferential attachment with edge insertion multigraph process -/

/-- Discrete state of the preferential attachment with edge insertion process at step `n`
(corresponding to time `t = n + 1`, with `n + 1` edges and `lastVert + 1` vertices). -/
@[ext]
structure PAState (n : ℕ) where
  /-- Zero-based index of the most recently added vertex (`lastVert.1 + 1` vertices total). -/
  lastVert : Fin (n + 1)
  /-- Endpoints `(u, v)` of each edge `e : Fin (n + 1)` (0-based vertex indices). -/
  edges : Fin (n + 1) → Fin (n + 1) × Fin (n + 1)
  /-- Initial graph `G_1` starts with a single loop on vertex `0`. -/
  init_loop : edges ⟨0, Nat.succ_pos n⟩ = (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩)
  /-- Every edge endpoint belongs to the existing vertex set `{0, ..., lastVert}`. -/
  edge_le_last : ∀ e : Fin (n + 1), (edges e).1 ≤ lastVert ∧ (edges e).2 ≤ lastVert

instance (n : ℕ) : Fintype (PAState n) :=
  Fintype.ofEquiv
    { p : Fin (n + 1) × (Fin (n + 1) → Fin (n + 1) × Fin (n + 1)) //
        p.2 ⟨0, Nat.succ_pos n⟩ = (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩) ∧
          ∀ e : Fin (n + 1), (p.2 e).1 ≤ p.1 ∧ (p.2 e).2 ≤ p.1 }
    { toFun := fun s ↦ ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
      invFun := fun s ↦ ⟨(s.lastVert, s.edges), s.init_loop, s.edge_le_last⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

instance (n : ℕ) : DecidableEq (PAState n) := fun a b ↦
  if h1 : a.lastVert = b.lastVert then
    if h2 : a.edges = b.edges then isTrue (PAState.ext h1 h2)
    else isFalse fun h ↦ h2 (congrArg PAState.edges h)
  else isFalse fun h ↦ h1 (congrArg PAState.lastVert h)

instance (n : ℕ) : MeasurableSpace (PAState n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (PAState n) := ⟨fun _ ↦ trivial⟩

/-- Initial state `G_1`: 1 vertex and 1 self-loop. -/
def PAState.init : PAState 0 where
  lastVert := 0
  edges := fun _ ↦ (0, 0)
  init_loop := rfl
  edge_le_last := fun _ ↦ ⟨le_rfl, le_rfl⟩

@[simp]
lemma PAState.init_lastVert : PAState.init.lastVert = 0 := by
  unfold PAState.init; rfl

@[simp]
lemma PAState.init_edges (e : Fin 1) : PAState.init.edges e = (0, 0) := by
  unfold PAState.init; rfl

instance (n : ℕ) : Nonempty (PAState n) :=
  ⟨{ lastVert := ⟨0, Nat.succ_pos n⟩
     edges := fun _ ↦ (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩)
     init_loop := rfl
     edge_le_last := fun _ ↦ ⟨le_rfl, le_rfl⟩ }⟩

instance : Subsingleton (PAState 0) where
  allEq a b := by
    refine PAState.ext (Fin.ext (by omega)) (funext fun e ↦ ?_)
    fin_cases e
    rw [a.init_loop, b.init_loop]

/-- Number of vertices in `s : PAState n`. -/
def PAState.vertexCount {n : ℕ} (s : PAState n) : ℕ :=
  s.lastVert.1 + 1

/-- Definitional unfolding of `PAState.vertexCount`. -/
lemma PAState.vertexCount_def {n : ℕ} (s : PAState n) :
    s.vertexCount = s.lastVert.1 + 1 := by
  unfold PAState.vertexCount; rfl

lemma PAState.one_le_vertexCount {n : ℕ} (s : PAState n) : 1 ≤ s.vertexCount :=
  Nat.succ_le_succ (Nat.zero_le _)

lemma PAState.vertexCount_le {n : ℕ} (s : PAState n) : s.vertexCount ≤ n + 1 :=
  Nat.succ_le_succ (Nat.lt_succ_iff.mp s.lastVert.2)

/-- Degree of 0-based vertex `v : Fin (n + 1)` in `s : PAState n` (counting loops twice). -/
def PAState.degFin {n : ℕ} (s : PAState n) (v : Fin (n + 1)) : ℕ :=
  #{e : Fin (n + 1) | (s.edges e).1 = v} + #{e : Fin (n + 1) | (s.edges e).2 = v}

/-- Definitional unfolding of `PAState.degFin`. -/
lemma PAState.degFin_def {n : ℕ} (s : PAState n) (v : Fin (n + 1)) :
    s.degFin v =
      #{e : Fin (n + 1) | (s.edges e).1 = v} + #{e : Fin (n + 1) | (s.edges e).2 = v} := by
  unfold PAState.degFin; rfl

lemma PAState.degFin_eq_zero_of_gt {n : ℕ} (s : PAState n) {v : Fin (n + 1)}
    (hv : s.lastVert < v) : s.degFin v = 0 := by
  have h1 : #{e : Fin (n + 1) | (s.edges e).1 = v} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    exact not_le_of_gt hv (he ▸ (s.edge_le_last e).1)
  have h2 : #{e : Fin (n + 1) | (s.edges e).2 = v} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    exact not_le_of_gt hv (he ▸ (s.edge_le_last e).2)
  simp [PAState.degFin, h1, h2]

/-- Total degree across all vertices in `PAState n` equals `2 * (n + 1)`. -/
theorem PAState.sum_degFin {n : ℕ} (s : PAState n) :
    ∑ v : Fin (n + 1), s.degFin v = 2 * (n + 1) := by
  simp only [PAState.degFin, Finset.sum_add_distrib]
  have h1 : ∑ v : Fin (n + 1), #{e : Fin (n + 1) | (s.edges e).1 = v} = n + 1 := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun v : Fin (n + 1) ↦
          Finset.univ.filter (fun e : Fin (n + 1) ↦ (s.edges e).1 = v)) = Finset.univ := by
        ext e; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro u _ w _ huw
      exact Finset.disjoint_filter.mpr fun e _ he1 he2 ↦ huw (he1.symm.trans he2)
  have h2 : ∑ v : Fin (n + 1), #{e : Fin (n + 1) | (s.edges e).2 = v} = n + 1 := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun v : Fin (n + 1) ↦
          Finset.univ.filter (fun e : Fin (n + 1) ↦ (s.edges e).2 = v)) = Finset.univ := by
        ext e; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro u _ w _ huw
      exact Finset.disjoint_filter.mpr fun e _ he1 he2 ↦ huw (he1.symm.trans he2)
  omega

/-- Canonical `Mathlib` multigraph `Graph ℕ ℕ` induced by `s : PAState n` (1-indexed vertices
`1, ..., s.vertexCount` and edges `1, ..., n + 1`). -/
def PAState.toGraph {n : ℕ} (s : PAState n) : Graph ℕ ℕ where
  vertexSet := {v : ℕ | 1 ≤ v ∧ v ≤ s.vertexCount}
  edgeSet := {e : ℕ | 1 ≤ e ∧ e ≤ n + 1}
  IsLink e x y := ∃ (he : e - 1 < n + 1), 1 ≤ e ∧
    ((x = (s.edges ⟨e - 1, he⟩).1.1 + 1 ∧ y = (s.edges ⟨e - 1, he⟩).2.1 + 1) ∨
     (x = (s.edges ⟨e - 1, he⟩).2.1 + 1 ∧ y = (s.edges ⟨e - 1, he⟩).1.1 + 1))
  isLink_symm _ _ := ⟨fun x y ⟨he, he1, h⟩ ↦ ⟨he, he1, h.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w ⟨he, _, h1⟩ ⟨_, _, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨he1, hen⟩
      have he : e - 1 < n + 1 := by omega
      exact ⟨(s.edges ⟨e - 1, he⟩).1.1 + 1, (s.edges ⟨e - 1, he⟩).2.1 + 1,
        he, he1, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨_, _, he, he1, _⟩
      exact ⟨he1, by omega⟩
  left_mem_of_isLink := by
    intro e x y ⟨he, _, h⟩
    have hle := s.edge_le_last ⟨e - 1, he⟩
    simp only [PAState.vertexCount, Set.mem_ofPred_eq]
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hle.1⟩
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hle.2⟩

@[simp]
lemma PAState.toGraph_vertexSet {n : ℕ} (s : PAState n) :
    s.toGraph.vertexSet = {v : ℕ | 1 ≤ v ∧ v ≤ s.vertexCount} := by
  unfold PAState.toGraph; rfl

@[simp]
lemma PAState.toGraph_edgeSet {n : ℕ} (s : PAState n) :
    s.toGraph.edgeSet = {e : ℕ | 1 ≤ e ∧ e ≤ n + 1} := by
  unfold PAState.toGraph; rfl

lemma PAState.toGraph_isLink {n : ℕ} (s : PAState n) (e x y : ℕ) :
    s.toGraph.IsLink e x y ↔ ∃ (he : e - 1 < n + 1), 1 ≤ e ∧
      ((x = (s.edges ⟨e - 1, he⟩).1.1 + 1 ∧ y = (s.edges ⟨e - 1, he⟩).2.1 + 1) ∨
       (x = (s.edges ⟨e - 1, he⟩).2.1 + 1 ∧ y = (s.edges ⟨e - 1, he⟩).1.1 + 1)) :=
  Iff.rfl

/-- Vertex-step transition adding a new vertex connected to `min u s.lastVert`. -/
def PAState.vertexStep {n : ℕ} (s : PAState n) (u : Fin (n + 1)) : PAState (n + 1) where
  lastVert := s.lastVert.succ
  edges := Fin.snoc (fun e ↦ ((s.edges e).1.castSucc, (s.edges e).2.castSucc))
    (s.lastVert.succ, (min u s.lastVert).castSucc)
  init_loop := by
    have h0 : (⟨0, Nat.succ_pos (n + 1)⟩ : Fin (n + 2)) =
        (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, s.init_loop]
  edge_le_last := by
    intro e
    refine Fin.lastCases ?_ ?_ e
    · simp only [Fin.snoc_last]
      exact ⟨le_rfl, (Fin.castSucc_le_castSucc_iff.mpr (min_le_right u s.lastVert)).trans
        (Fin.castSucc_le_succ _)⟩
    · intro e'
      simp only [Fin.snoc_castSucc]
      exact ⟨(Fin.castSucc_le_castSucc_iff.mpr (s.edge_le_last e').1).trans
        (Fin.castSucc_le_succ _),
        (Fin.castSucc_le_castSucc_iff.mpr (s.edge_le_last e').2).trans
        (Fin.castSucc_le_succ _)⟩

@[simp]
lemma PAState.vertexStep_lastVert {n : ℕ} (s : PAState n) (u : Fin (n + 1)) :
    (s.vertexStep u).lastVert = s.lastVert.succ := by
  unfold PAState.vertexStep; rfl

@[simp]
lemma PAState.vertexStep_edges_castSucc {n : ℕ} (s : PAState n) (u e : Fin (n + 1)) :
    (s.vertexStep u).edges e.castSucc = ((s.edges e).1.castSucc, (s.edges e).2.castSucc) := by
  dsimp only [PAState.vertexStep]
  exact Fin.snoc_castSucc _ _ e

@[simp]
lemma PAState.vertexStep_edges_last {n : ℕ} (s : PAState n) (u : Fin (n + 1)) :
    (s.vertexStep u).edges (Fin.last (n + 1)) = (s.lastVert.succ, (min u s.lastVert).castSucc) := by
  dsimp only [PAState.vertexStep]
  exact Fin.snoc_last _ _

lemma PAState.vertexStep_edges {n : ℕ} (s : PAState n) (u : Fin (n + 1)) :
    (s.vertexStep u).edges = Fin.snoc (fun e ↦ ((s.edges e).1.castSucc, (s.edges e).2.castSucc))
      (s.lastVert.succ, (min u s.lastVert).castSucc) := by
  unfold PAState.vertexStep; rfl

/-- Edge-step transition adding a new edge between `min u₁ s.lastVert` and `min u₂ s.lastVert`. -/
def PAState.edgeStep {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1)) : PAState (n + 1) where
  lastVert := s.lastVert.castSucc
  edges := Fin.snoc (fun e ↦ ((s.edges e).1.castSucc, (s.edges e).2.castSucc))
    ((min u₁ s.lastVert).castSucc, (min u₂ s.lastVert).castSucc)
  init_loop := by
    have h0 : (⟨0, Nat.succ_pos (n + 1)⟩ : Fin (n + 2)) =
        (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, s.init_loop]
  edge_le_last := by
    intro e
    refine Fin.lastCases ?_ ?_ e
    · simp only [Fin.snoc_last]
      exact ⟨Fin.castSucc_le_castSucc_iff.mpr (min_le_right u₁ s.lastVert),
        Fin.castSucc_le_castSucc_iff.mpr (min_le_right u₂ s.lastVert)⟩
    · intro e'
      simp only [Fin.snoc_castSucc]
      exact ⟨Fin.castSucc_le_castSucc_iff.mpr (s.edge_le_last e').1,
        Fin.castSucc_le_castSucc_iff.mpr (s.edge_le_last e').2⟩

@[simp]
lemma PAState.edgeStep_lastVert {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).lastVert = s.lastVert.castSucc := by
  unfold PAState.edgeStep; rfl

@[simp]
lemma PAState.edgeStep_edges_castSucc {n : ℕ} (s : PAState n) (u₁ u₂ e : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).edges e.castSucc = ((s.edges e).1.castSucc, (s.edges e).2.castSucc) := by
  dsimp only [PAState.edgeStep]
  exact Fin.snoc_castSucc _ _ e

@[simp]
lemma PAState.edgeStep_edges_last {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).edges (Fin.last (n + 1)) =
      ((min u₁ s.lastVert).castSucc, (min u₂ s.lastVert).castSucc) := by
  dsimp only [PAState.edgeStep]
  exact Fin.snoc_last _ _

lemma PAState.edgeStep_edges {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).edges = Fin.snoc (fun e ↦ ((s.edges e).1.castSucc, (s.edges e).2.castSucc))
      ((min u₁ s.lastVert).castSucc, (min u₂ s.lastVert).castSucc) := by
  unfold PAState.edgeStep; rfl

/-- Clamped Bernoulli parameter `min 1 (max 0 (f (n + 2)))` at step `n` (`t = n + 1 → n + 2`). -/
def paStepProb (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  min 1 (max 0 (f ((n : ℝ) + 2)))

/-- Definitional unfolding of `paStepProb`. -/
lemma paStepProb_def (f : ℝ → ℝ) (n : ℕ) :
    paStepProb f n = min 1 (max 0 (f ((n : ℝ) + 2))) := by
  unfold paStepProb; rfl

lemma paStepProb_nonneg (f : ℝ → ℝ) (n : ℕ) : 0 ≤ paStepProb f n :=
  le_min zero_le_one (le_max_left 0 _)

lemma paStepProb_le_one (f : ℝ → ℝ) (n : ℕ) : paStepProb f n ≤ 1 :=
  min_le_left 1 _

lemma paStepProb_eq_of_isEdgeStepFn {f : ℝ → ℝ} (hf : IsEdgeStepFn f) (n : ℕ) :
    paStepProb f n = f ((n : ℝ) + 2) := by
  dsimp only [paStepProb]
  rw [max_eq_right (hf.nonneg (by linarith)), min_eq_right (hf.le_one (by linarith))]

/-- One-step transition probability mass from `s : PAState n` to `s' : PAState (n + 1)`. -/
def paStepWeight (f : ℝ → ℝ) (n : ℕ) (s : PAState n) (s' : PAState (n + 1)) : ℝ :=
  (paStepProb f n *
      ∑ u : Fin (n + 1), if s.vertexStep u = s' then
        (s.degFin u : ℝ) / (2 * ((n : ℝ) + 1)) else 0) +
    ((1 - paStepProb f n) *
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1), if s.edgeStep u₁ u₂ = s' then
        ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) else 0)

/-- Definitional unfolding of `paStepWeight`. -/
lemma paStepWeight_def (f : ℝ → ℝ) (n : ℕ) (s : PAState n) (s' : PAState (n + 1)) :
    paStepWeight f n s s' =
      (paStepProb f n *
          ∑ u : Fin (n + 1), if s.vertexStep u = s' then
            (s.degFin u : ℝ) / (2 * ((n : ℝ) + 1)) else 0) +
        ((1 - paStepProb f n) *
          ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1), if s.edgeStep u₁ u₂ = s' then
            ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
              ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) else 0) := by
  unfold paStepWeight; rfl

lemma paStepWeight_nonneg (f : ℝ → ℝ) (n : ℕ) (s : PAState n) (s' : PAState (n + 1)) :
    0 ≤ paStepWeight f n s s' := by
  dsimp only [paStepWeight]
  have hf0 : 0 ≤ paStepProb f n := paStepProb_nonneg f n
  have hf1 : 0 ≤ 1 - paStepProb f n := sub_nonneg.mpr (paStepProb_le_one f n)
  refine add_nonneg (mul_nonneg hf0 (Finset.sum_nonneg fun u _ ↦ ?_))
    (mul_nonneg hf1 (Finset.sum_nonneg fun u₁ _ ↦ Finset.sum_nonneg fun u₂ _ ↦ ?_))
  · split_ifs <;> positivity
  · split_ifs <;> positivity

theorem sum_paStepWeight (f : ℝ → ℝ) (n : ℕ) (s : PAState n) :
    ∑ s' : PAState (n + 1), paStepWeight f n s s' = 1 := by
  dsimp only [paStepWeight]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hv : ∑ s' : PAState (n + 1), ∑ u : Fin (n + 1),
      (if s.vertexStep u = s' then (s.degFin u : ℝ) / (2 * ((n : ℝ) + 1)) else 0) = 1 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div]
    have htot : (∑ u : Fin (n + 1), (s.degFin u : ℝ)) = 2 * ((n : ℝ) + 1) := by
      exact_mod_cast s.sum_degFin
    rw [htot, div_self (by positivity)]
  have he : ∑ s' : PAState (n + 1), ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
      (if s.edgeStep u₁ u₂ = s' then
        ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) else 0) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PAState (n + 1))))]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div]
    have htot : (∑ u : Fin (n + 1), (s.degFin u : ℝ)) = 2 * ((n : ℝ) + 1) := by
      exact_mod_cast s.sum_degFin
    rw [htot, div_self (by positivity), one_mul]
  rw [hv, he]
  ring

/-- One-step transition probability measure from `PAState n` to `PAState (n + 1)`. -/
def paStepMeasure (f : ℝ → ℝ) (n : ℕ) (s : PAState n) : Measure (PAState (n + 1)) :=
  ∑ s' : PAState (n + 1), ENNReal.ofReal (paStepWeight f n s s') • Measure.dirac s'

/-- Definitional unfolding of `paStepMeasure`. -/
lemma paStepMeasure_def (f : ℝ → ℝ) (n : ℕ) (s : PAState n) :
    paStepMeasure f n s =
      ∑ s' : PAState (n + 1), ENNReal.ofReal (paStepWeight f n s s') • Measure.dirac s' := by
  unfold paStepMeasure; rfl

instance (f : ℝ → ℝ) (n : ℕ) (s : PAState n) :
    IsProbabilityMeasure (paStepMeasure f n s) where
  measure_univ := by
    simp [paStepMeasure,
      ← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ paStepWeight_nonneg f n s s',
      sum_paStepWeight]

/-- Markov transition kernel from trajectories up to step `n` to step `n + 1`. -/
def paKernel (f : ℝ → ℝ) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, PAState i) (PAState (n + 1)) where
  toFun h := paStepMeasure f n (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  measurable' := Measurable.of_discrete

@[simp]
lemma paKernel_apply (f : ℝ → ℝ) (n : ℕ) (h : Π i : Finset.Iic n, PAState i) :
    paKernel f n h = paStepMeasure f n (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := by
  unfold paKernel; rfl

instance (f : ℝ → ℝ) (n : ℕ) : IsMarkovKernel (paKernel f n) :=
  ⟨fun _ ↦ by dsimp [paKernel]; infer_instance⟩

/-- Canonical trajectory space `Ω_PA := Π n : ℕ, PAState n` of the random graph process. -/
abbrev PAOmega := Π n : ℕ, PAState n

/-- Canonical probability law `ℙ` of `{G_t(f)}_{t ≥ 1}` starting from `G_1`. -/
def paLaw (f : ℝ → ℝ) : Measure PAOmega :=
  Kernel.trajMeasure (Measure.dirac PAState.init) (paKernel f)

/-- Definitional unfolding of `paLaw`. -/
lemma paLaw_def (f : ℝ → ℝ) :
    paLaw f = Kernel.trajMeasure (Measure.dirac PAState.init) (paKernel f) := by
  unfold paLaw; rfl

instance (f : ℝ → ℝ) : IsProbabilityMeasure (paLaw f) := by
  dsimp [paLaw]; infer_instance

/-- Natural filtration `ℱ_t` at time `t ≥ 1` (indexed by `n = t - 1 : ℕ`). -/
def paFiltration : Filtration ℕ (inferInstance : MeasurableSpace PAOmega) :=
  Filtration.piLE

/-- Definitional unfolding of `paFiltration`. -/
lemma paFiltration_def :
    (paFiltration : ℕ → MeasurableSpace PAOmega) = Filtration.piLE := by
  unfold paFiltration; rfl

@[simp]
lemma paFiltration_apply (n : ℕ) :
    paFiltration n = (Filtration.piLE (X := PAState) n) := by
  unfold paFiltration; rfl

/-- Random multigraph `G_t(f)` at time `t ≥ 1` (for `t = 0`, defaults to `G_1`). -/
def paGraph (t : ℕ) (ω : PAOmega) : Graph ℕ ℕ :=
  (ω (t - 1)).toGraph

/-- Definitional unfolding of `paGraph`. -/
lemma paGraph_def (t : ℕ) (ω : PAOmega) : paGraph t ω = (ω (t - 1)).toGraph := by
  unfold paGraph; rfl

@[simp]
lemma paGraph_vertexSet (t : ℕ) (ω : PAOmega) :
    (paGraph t ω).vertexSet = {v : ℕ | 1 ≤ v ∧ v ≤ (ω (t - 1)).vertexCount} := by
  simp [paGraph]

@[simp]
lemma paGraph_edgeSet (t : ℕ) (ω : PAOmega) :
    (paGraph t ω).edgeSet = {e : ℕ | 1 ≤ e ∧ e ≤ (t - 1) + 1} := by
  simp [paGraph]

/-- Number of vertices `V_t(f)` in `G_t(f)` at time `t ≥ 1`. -/
def paVertexCount (t : ℕ) (ω : PAOmega) : ℕ :=
  (ω (t - 1)).vertexCount

/-- Definitional unfolding of `paVertexCount`. -/
lemma paVertexCount_def (t : ℕ) (ω : PAOmega) :
    paVertexCount t ω = (ω (t - 1)).vertexCount := by
  unfold paVertexCount; rfl

/-- Degree `d_t(i)` of the `i`-th vertex (`i ≥ 1`) in `G_t(f)` (`0` if `i` has not arrived yet). -/
def paDegree (t i : ℕ) (ω : PAOmega) : ℕ :=
  if hlt : i - 1 < (t - 1) + 1 then
    if 1 ≤ i ∧ i ≤ (ω (t - 1)).vertexCount then (ω (t - 1)).degFin ⟨i - 1, hlt⟩ else 0
  else 0

/-- Definitional unfolding of `paDegree`. -/
lemma paDegree_def (t i : ℕ) (ω : PAOmega) :
    paDegree t i ω =
      if hlt : i - 1 < (t - 1) + 1 then
        if 1 ≤ i ∧ i ≤ (ω (t - 1)).vertexCount then (ω (t - 1)).degFin ⟨i - 1, hlt⟩ else 0
      else 0 := by
  unfold paDegree; rfl

/-- Number of distinct neighbors `Γ_t(v)` of vertex `v` in `G_t(f)`. -/
def paNeighborCard (t v : ℕ) (ω : PAOmega) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ (paGraph t ω).Adj v u)
    (Classical.decPred _) (Finset.Icc 1 (ω (t - 1)).vertexCount))

/-- Definitional unfolding of `paNeighborCard`. -/
lemma paNeighborCard_def (t v : ℕ) (ω : PAOmega) :
    paNeighborCard t v ω =
      @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ (paGraph t ω).Adj v u)
        (Classical.decPred _) (Finset.Icc 1 (ω (t - 1)).vertexCount)) := by
  unfold paNeighborCard; rfl

/-- Set of vertices of degree exactly `1` in `G_t(f)`. -/
def paDegOneSet (t : ℕ) (ω : PAOmega) : Finset ℕ :=
  (Finset.Icc 1 (paVertexCount t ω)).filter (fun i ↦ paDegree t i ω = 1)

/-- Definitional unfolding of `paDegOneSet`. -/
lemma paDegOneSet_def (t : ℕ) (ω : PAOmega) :
    paDegOneSet t ω = (Finset.Icc 1 (paVertexCount t ω)).filter (fun i ↦ paDegree t i ω = 1) := by
  unfold paDegOneSet; rfl

@[simp]
lemma mem_paDegOneSet (t i : ℕ) (ω : PAOmega) :
    i ∈ paDegOneSet t ω ↔ 1 ≤ i ∧ i ≤ paVertexCount t ω ∧ paDegree t i ω = 1 := by
  simp [paDegOneSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Number `N_t(1)` of vertices of degree `1` in `G_t(f)`. -/
def paDegOneCard (t : ℕ) (ω : PAOmega) : ℕ :=
  #(paDegOneSet t ω)

/-- Definitional unfolding of `paDegOneCard`. -/
lemma paDegOneCard_def (t : ℕ) (ω : PAOmega) :
    paDegOneCard t ω = #(paDegOneSet t ω) := by
  unfold paDegOneCard; rfl

/-- Random arrival time `τ(i)` of the `i`-th vertex (`i ≥ 1`), as an element of `ℕ∞`. -/
def paBirthTime (i : ℕ) (ω : PAOmega) : ℕ∞ :=
  sInf ((↑) '' {t : ℕ | 1 ≤ t ∧ i ≤ paVertexCount t ω} : Set ℕ∞)

/-- Definitional unfolding of `paBirthTime`. -/
lemma paBirthTime_def (i : ℕ) (ω : PAOmega) :
    paBirthTime i ω = sInf ((↑) '' {t : ℕ | 1 ≤ t ∧ i ≤ paVertexCount t ω} : Set ℕ∞) := by
  unfold paBirthTime; rfl

/-! ### 4. Bootstrap percolation process `ℚ_{G, a, r}` -/

/-- Number of edges in `E` connecting vertex `v` to some vertex in `J`. -/
def bpEdgeCount (G : Graph ℕ ℕ) (E : Finset ℕ) (J : Finset ℕ) (v : ℕ) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun e ↦ ∃ u ∈ J, G.IsLink e v u)
    (Classical.decPred _) E)

/-- Definitional unfolding of `bpEdgeCount`. -/
lemma bpEdgeCount_def (G : Graph ℕ ℕ) (E : Finset ℕ) (J : Finset ℕ) (v : ℕ) :
    bpEdgeCount G E J v =
      @Finset.card ℕ (@Finset.filter ℕ (fun e ↦ ∃ u ∈ J, G.IsLink e v u)
        (Classical.decPred _) E) := by
  unfold bpEdgeCount; rfl

lemma bpEdgeCount_eq_card_filter (G : Graph ℕ ℕ) (E : Finset ℕ) (J : Finset ℕ) (v : ℕ)
    [DecidablePred (fun e ↦ ∃ u ∈ J, G.IsLink e v u)] :
    bpEdgeCount G E J v = #(E.filter fun e ↦ ∃ u ∈ J, G.IsLink e v u) := by
  rw [bpEdgeCount_def]
  congr 1
  exact congrArg (fun d ↦ @Finset.filter ℕ _ d E) (Subsingleton.elim _ _)

/-- One round of `r`-neighbor bootstrap percolation on finite vertex set `V` and edge set `E`
of multigraph `G`: a vertex `v ∈ V` becomes infected if it is already in `J` or is incident to at
least `r` edges having an endpoint in `J`. -/
def bpStep (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J ∪ V.filter (fun v ↦ r ≤ bpEdgeCount G E J v)

/-- Definitional unfolding of `bpStep`. -/
lemma bpStep_def (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (J : Finset ℕ) :
    bpStep G V E r J = J ∪ V.filter (fun v ↦ r ≤ bpEdgeCount G E J v) := by
  unfold bpStep; rfl

@[simp]
lemma mem_bpStep {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {J : Finset ℕ} {v : ℕ} :
    v ∈ bpStep G V E r J ↔ v ∈ J ∨ (v ∈ V ∧ r ≤ bpEdgeCount G E J v) := by
  simp [bpStep]

/-- Infected vertex set `ℐ_s` at round `s : ℕ` starting from initial seed `I₀`. -/
def bpIter (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (I₀ : Finset ℕ) :
    ℕ → Finset ℕ
  | 0 => I₀
  | s + 1 => bpStep G V E r (bpIter G V E r I₀ s)

@[simp]
lemma bpIter_zero (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (I₀ : Finset ℕ) :
    bpIter G V E r I₀ 0 = I₀ := by
  unfold bpIter; rfl

@[simp]
lemma bpIter_succ (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (I₀ : Finset ℕ) (s : ℕ) :
    bpIter G V E r I₀ (s + 1) = bpStep G V E r (bpIter G V E r I₀ s) := by
  conv_lhs => unfold bpIter

/-- Final stabilized infected set `ℐ_∞ = ⋃_{s ≥ 0} ℐ_s = ℐ_{|V|}`. -/
def bpFinal (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (I₀ : Finset ℕ) : Finset ℕ :=
  bpIter G V E r I₀ (#V)

/-- Definitional unfolding of `bpFinal`. -/
lemma bpFinal_def (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (I₀ : Finset ℕ) :
    bpFinal G V E r I₀ = bpIter G V E r I₀ (#V) := by
  unfold bpFinal; rfl

/-- Outbreak hitting time `τ_c := inf {s ≥ 0 : |ℐ_s| ≥ c |V|}`. -/
def bpOutbreakTime (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (c : ℝ)
    (I₀ : Finset ℕ) : ℕ∞ :=
  sInf ((↑) '' {s : ℕ | c * (#V : ℝ) ≤ (#(bpIter G V E r I₀ s) : ℝ)} : Set ℕ∞)

/-- Definitional unfolding of `bpOutbreakTime`. -/
lemma bpOutbreakTime_def (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (c : ℝ)
    (I₀ : Finset ℕ) :
    bpOutbreakTime G V E r c I₀ =
      sInf ((↑) '' {s : ℕ | c * (#V : ℝ) ≤ (#(bpIter G V E r I₀ s) : ℝ)} : Set ℕ∞) := by
  unfold bpOutbreakTime; rfl

/-- Initial seed set `ℐ_0(η)` extracted from Bernoulli configuration `η : V → Bool`. -/
def bpSeed {V : Finset ℕ} (η : V → Bool) : Finset ℕ :=
  V.attach.filter (fun v ↦ η v = true) |>.image Subtype.val

/-- Definitional unfolding of `bpSeed`. -/
lemma bpSeed_def {V : Finset ℕ} (η : V → Bool) :
    bpSeed η = (V.attach.filter (fun v ↦ η v = true) |>.image Subtype.val) := by
  unfold bpSeed; rfl

@[simp]
lemma mem_bpSeed {V : Finset ℕ} (η : V → Bool) {v : ℕ} :
    v ∈ bpSeed η ↔ ∃ hv : v ∈ V, η ⟨v, hv⟩ = true := by
  simp only [bpSeed, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨w, hw, hη, rfl⟩
    exact ⟨hw, hη⟩
  · rintro ⟨hv, hη⟩
    exact ⟨v, hv, hη, rfl⟩

/-- Clamped Bernoulli infection parameter `min 1 (max 0 (a / |V|))` (equal to `a / |V|` on
`a ∈ [0, |V|]`, and `0` if `V = ∅`). -/
def bpProb (V : Finset ℕ) (a : ℝ) : unitInterval :=
  if 0 < #V then
    ⟨min 1 (max 0 (a / (#V : ℝ))), le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
  else 0

/-- Definitional unfolding of `bpProb`. -/
lemma bpProb_def (V : Finset ℕ) (a : ℝ) :
    bpProb V a =
      if 0 < #V then
        ⟨min 1 (max 0 (a / (#V : ℝ))), le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
      else 0 := by
  unfold bpProb; rfl

lemma bpProb_coe_eq_div {V : Finset ℕ} {a : ℝ} (hV : 0 < #V) (ha0 : 0 ≤ a)
    (haV : a ≤ (#V : ℝ)) : (bpProb V a : ℝ) = a / (#V : ℝ) := by
  simp only [bpProb, hV, ↓reduceIte]
  rw [max_eq_right (div_nonneg ha0 (Nat.cast_nonneg _)),
    min_eq_right ((div_le_one (Nat.cast_pos.mpr hV)).mpr haV)]

lemma bpProb_mono {V : Finset ℕ} {a a' : ℝ} (haa' : a ≤ a') : bpProb V a ≤ bpProb V a' := by
  change (bpProb V a : ℝ) ≤ (bpProb V a' : ℝ)
  dsimp only [bpProb]
  split_ifs
  · exact min_le_min le_rfl
      (max_le_max le_rfl (div_le_div_of_nonneg_right haa' (Nat.cast_nonneg _)))
  · exact le_rfl

/-- Bootstrap percolation product Bernoulli measure `ℚ_{G, a, r}` on `V → Bool` where each vertex
in `V` is independently infected at round `0` with probability `min 1 (max 0 (a / |V|))` (equal to
`a / |V|` for `0 ≤ a ≤ |V|`). -/
def bpLaw (V : Finset ℕ) (a : ℝ) : Measure (V → Bool) :=
  if 0 < #V then
    Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false (bpProb V a)
  else
    Measure.dirac fun _ ↦ false

/-- Definitional unfolding of `bpLaw`. -/
lemma bpLaw_def (V : Finset ℕ) (a : ℝ) :
    bpLaw V a =
      if 0 < #V then
        Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false (bpProb V a)
      else
        Measure.dirac fun _ ↦ false := by
  unfold bpLaw; rfl

lemma bpLaw_eq_pi {V : Finset ℕ} (hV : 0 < #V) (a : ℝ) :
    bpLaw V a =
      Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false (bpProb V a) := by
  simp [bpLaw, hV]

instance (V : Finset ℕ) (a : ℝ) : IsProbabilityMeasure (bpLaw V a) := by
  dsimp only [bpLaw]
  split_ifs
  · infer_instance
  · infer_instance

end Papers.arxiv_2103_16708
