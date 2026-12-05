module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Shchegolev, "On rate of
   convergence estimates for homogeneous discrete-time nonlinear Markov chains",
   arXiv:2105.09677, https://arxiv.org/abs/2105.09677. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj

import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Nonlinear Homogeneous Discrete-Time Markov Chains: Core Objects

Core definitions and trajectory-law constructions for homogeneous discrete-time nonlinear Markov
chains on a measurable space `(E, ℰ)`. A nonlinear transition kernel `P` assigns a Markov kernel
`P μ : Kernel E E` to each current probability distribution `μ : ProbabilityMeasure E`. Starting
from an initial distribution `μ`, the distribution sequence `chainLaw P μ n` evolves via
`μ_{n+1} = μ_n P_{μ_n}`, and the two-step transition kernel at `μ` is
`Q_μ = P_{μ_1(μ)} ∘ₖ P_μ`. We also construct the canonical path measure
`nonlinearMarkovChainLaw P μ` on `ℕ → E` via Ionescu–Tulcea and prove its time-`n` marginal equals
`chainLaw P μ n`.

## Main declarations

* `Papers.arxiv_2105_09677.NonlinearMarkovKernel`: a law-dependent Markov transition kernel
  `ProbabilityMeasure E → Kernel E E`.
* `Papers.arxiv_2105_09677.oneStepLaw`: one-step distribution evolution `μ ↦ (P μ) ∘ₘ μ`.
* `Papers.arxiv_2105_09677.twoStepKernel`: two-step transition kernel
  `μ ↦ P (oneStepLaw P μ) ∘ₖ P μ`.
* `Papers.arxiv_2105_09677.chainLaw`: sequence of marginal distributions `(μ_n)_{n ≥ 0}`.
* `Papers.arxiv_2105_09677.IsInvariant`: invariance predicate `oneStepLaw P π = π`.
* `Papers.arxiv_2105_09677.nonlinearMarkovChainLaw`: canonical path law on `ℕ → E` via
  `ProbabilityTheory.Kernel.trajMeasure`, with `nonlinearMarkovChainLaw_map_eval` and
  `nonlinearMarkovChainLaw_map_pair`.

## Source correspondence

* `main.tex` (`arXiv:2105.09677`, Section 2, lines 36–74 &
  122–126): process `(X_n^μ)`, `μ_1(μ) = μ P_μ`, two-step kernel `Q_μ`, and invariant measure
  `π = π P_π`.

## Formalization Notes

None in this core-definitions module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

namespace Papers.arxiv_2105_09677

/-- A homogeneous discrete-time nonlinear Markov kernel on `(E, ℰ)`, assigning a Markov
transition kernel `step μ : Kernel E E` to each probability law `μ : ProbabilityMeasure E`. -/
@[ext]
structure NonlinearMarkovKernel (E : Type*) [MeasurableSpace E] where
  /-- The one-step transition kernel when the current law is `μ`. -/
  step : ProbabilityMeasure E → Kernel E E
  /-- Each fibre `step μ` is a Markov kernel. -/
  isMarkov : ∀ μ : ProbabilityMeasure E, IsMarkovKernel (step μ)

section Definitions

variable {E : Type*} [MeasurableSpace E]

/-- Coerce a `NonlinearMarkovKernel E` to its family of Markov kernels. -/
instance : CoeFun (NonlinearMarkovKernel E) (fun _ ↦ ProbabilityMeasure E → Kernel E E) where
  coe P := P.step

/-- Definitional unfolding of `NonlinearMarkovKernel` function application. -/
@[nolint synTaut]
theorem nonlinearMarkovKernel_coe_apply (P : NonlinearMarkovKernel E)
    (μ : ProbabilityMeasure E) : (P : ProbabilityMeasure E → Kernel E E) μ = P.step μ :=
  rfl

/-- Every fibre `P μ` of a `NonlinearMarkovKernel` is a Markov kernel. -/
instance instIsMarkovKernelNonlinear (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    IsMarkovKernel (P μ) :=
  P.isMarkov μ

/-- One-step evolution of a probability distribution `μ` under a nonlinear Markov kernel `P`:
`μ₁(μ) = μ P_μ = (P μ) ∘ₘ μ`. -/
noncomputable def oneStepLaw (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    ProbabilityMeasure E :=
  ⟨(P μ : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩

/-- Definitional unfolding of `oneStepLaw`. -/
theorem oneStepLaw_def (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    oneStepLaw P μ = ⟨(P μ : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩ :=
  rfl

/-- Underlying measure of `oneStepLaw P μ`. -/
@[simp, grind =]
theorem coe_oneStepLaw (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    (oneStepLaw P μ : Measure E) = (P μ : Kernel E E) ∘ₘ (μ : Measure E) :=
  rfl

/-- Setwise evaluation of `oneStepLaw P μ` on a measurable set `A`. -/
theorem oneStepLaw_apply (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E)
    {A : Set E} (hA : MeasurableSet A) :
    (oneStepLaw P μ : Measure E) A = ∫⁻ x, P μ x A ∂(μ : Measure E) :=
  Measure.bind_apply hA (P μ).aemeasurable

/-- Two-step transition kernel `Q_μ(x, dy) = ∫ P_μ(x, dx₁) P_{μ₁(μ)}(x₁, dy)` associated to `P`
at distribution `μ`. -/
noncomputable def twoStepKernel (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    Kernel E E :=
  P (oneStepLaw P μ) ∘ₖ P μ

/-- Definitional unfolding of `twoStepKernel`. -/
theorem twoStepKernel_def (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    twoStepKernel P μ = P (oneStepLaw P μ) ∘ₖ P μ :=
  rfl

/-- The two-step transition kernel `twoStepKernel P μ` is a Markov kernel. -/
instance instIsMarkovKernelTwoStep (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    IsMarkovKernel (twoStepKernel P μ) := by
  rw [twoStepKernel_def]
  infer_instance

/-- Setwise evaluation of `twoStepKernel P μ` on a measurable set `A`. -/
theorem twoStepKernel_apply (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) (x : E)
    {A : Set E} (hA : MeasurableSet A) :
    twoStepKernel P μ x A = ∫⁻ x₁, P (oneStepLaw P μ) x₁ A ∂(P μ x) :=
  Kernel.comp_apply' _ _ _ hA

/-- The sequence of marginal distributions `(μ_n)_{n ∈ ℕ}` of the nonlinear Markov chain `P`
started from initial distribution `μ`, defined by `μ_0 = μ` and `μ_{n+1} = oneStepLaw P μ_n`. -/
noncomputable def chainLaw (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    ℕ → ProbabilityMeasure E
  | 0 => μ
  | n + 1 => oneStepLaw P (chainLaw P μ n)

/-- Base case `chainLaw P μ 0 = μ`. -/
@[simp, grind =]
theorem chainLaw_zero (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    chainLaw P μ 0 = μ :=
  rfl

/-- Recursive step `chainLaw P μ (n + 1) = oneStepLaw P (chainLaw P μ n)`. -/
@[simp, grind =]
theorem chainLaw_succ (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) (n : ℕ) :
    chainLaw P μ (n + 1) = oneStepLaw P (chainLaw P μ n) :=
  rfl

/-- Time-shift property `chainLaw P μ (m + n) = chainLaw P (chainLaw P μ m) n`. -/
theorem chainLaw_add (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) (m n : ℕ) :
    chainLaw P μ (m + n) = chainLaw P (chainLaw P μ m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, chainLaw_succ, ih, chainLaw_succ]

/-- Two steps of `chainLaw` equal pushforward by `twoStepKernel`:
`(chainLaw P μ 2 : Measure E) = twoStepKernel P μ ∘ₘ (μ : Measure E)`. -/
theorem coe_chainLaw_two (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    (chainLaw P μ 2 : Measure E) = twoStepKernel P μ ∘ₘ (μ : Measure E) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, chainLaw_succ, coe_oneStepLaw, chainLaw_succ,
    chainLaw_zero, coe_oneStepLaw, twoStepKernel_def, Measure.comp_assoc]

/-- Two-step shift of `chainLaw`:
`(chainLaw P μ (n + 2) : Measure E) = twoStepKernel P (chainLaw P μ n) ∘ₘ (chainLaw P μ n)`. -/
theorem coe_chainLaw_add_two (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) (n : ℕ) :
    (chainLaw P μ (n + 2) : Measure E) =
      twoStepKernel P (chainLaw P μ n) ∘ₘ (chainLaw P μ n : Measure E) := by
  rw [chainLaw_add, coe_chainLaw_two]

/-- A probability measure `π` is invariant for the nonlinear Markov kernel `P` if `π P_π = π`,
i.e., `oneStepLaw P π = π`. -/
def IsInvariant (P : NonlinearMarkovKernel E) (π : ProbabilityMeasure E) : Prop :=
  oneStepLaw P π = π

/-- Definitional unfolding of `IsInvariant`. -/
theorem isInvariant_def (P : NonlinearMarkovKernel E) (π : ProbabilityMeasure E) :
    IsInvariant P π ↔ oneStepLaw P π = π :=
  Iff.rfl

/-- Characterization of an invariant probability measure for `P`. -/
@[simp, grind =]
theorem isInvariant_iff {P : NonlinearMarkovKernel E} {π : ProbabilityMeasure E} :
    IsInvariant P π ↔ oneStepLaw P π = π :=
  Iff.rfl

/-- An invariant distribution `π` has constant trajectory `chainLaw P π n = π` for all `n`. -/
theorem IsInvariant.chainLaw_eq {P : NonlinearMarkovKernel E} {π : ProbabilityMeasure E}
    (hπ : IsInvariant P π) (n : ℕ) : chainLaw P π n = π := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chainLaw_succ, ih, hπ]

/-- An invariant distribution `π` is also invariant under the two-step kernel:
`twoStepKernel P π ∘ₘ π = π`. -/
theorem IsInvariant.twoStepKernel_comp {P : NonlinearMarkovKernel E} {π : ProbabilityMeasure E}
    (hπ : IsInvariant P π) : twoStepKernel P π ∘ₘ (π : Measure E) = (π : Measure E) := by
  rw [← coe_chainLaw_two, hπ.chainLaw_eq 2]

/-- Time-indexed family of history kernels on path prefixes `Π i : Iic n, E` projecting onto the
coordinate at time `n` and applying `P (chainLaw P μ n)`. -/
noncomputable def stepHistoryKernel (P : NonlinearMarkovKernel E)
    (μ : ProbabilityMeasure E) (n : ℕ) :
    Kernel ((_ : ↥(Finset.Iic n)) → E) E :=
  (P (chainLaw P μ n)).comap
    (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

/-- Definitional unfolding of `stepHistoryKernel`. -/
theorem stepHistoryKernel_def (P : NonlinearMarkovKernel E)
    (μ : ProbabilityMeasure E) (n : ℕ) :
    stepHistoryKernel P μ n =
      (P (chainLaw P μ n)).comap
        (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _) :=
  rfl

/-- Each history kernel `stepHistoryKernel P μ n` is a Markov kernel. -/
instance instIsMarkovKernelStepHistory (P : NonlinearMarkovKernel E)
    (μ : ProbabilityMeasure E) (n : ℕ) :
    IsMarkovKernel (stepHistoryKernel P μ n) := by
  rw [stepHistoryKernel]
  infer_instance

/-- Canonical path-space probability measure on `ℕ → E` of the nonlinear Markov chain with kernel
`P` and initial distribution `μ`, constructed via Ionescu–Tulcea (`Kernel.trajMeasure`). -/
noncomputable def nonlinearMarkovChainLaw (P : NonlinearMarkovKernel E)
    (μ : ProbabilityMeasure E) : ProbabilityMeasure (ℕ → E) :=
  ⟨Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E) (stepHistoryKernel P μ), inferInstance⟩

/-- Definitional unfolding of `nonlinearMarkovChainLaw`. -/
theorem nonlinearMarkovChainLaw_def (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    nonlinearMarkovChainLaw P μ =
      ⟨Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E) (stepHistoryKernel P μ),
        inferInstance⟩ :=
  rfl

/-- Underlying measure of `nonlinearMarkovChainLaw P μ`. -/
@[simp, grind =]
theorem coe_nonlinearMarkovChainLaw (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E) :
    (nonlinearMarkovChainLaw P μ : Measure (ℕ → E)) =
      Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E) (stepHistoryKernel P μ) :=
  rfl

/-- The time-`n` marginal law of the canonical path measure `nonlinearMarkovChainLaw P μ` equals
`chainLaw P μ n`. -/
theorem nonlinearMarkovChainLaw_map_eval (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E)
    (n : ℕ) :
    (nonlinearMarkovChainLaw P μ : Measure (ℕ → E)).map (fun ω ↦ ω n) =
      (chainLaw P μ n : Measure E) := by
  induction n with
  | zero =>
    rw [coe_nonlinearMarkovChainLaw, chainLaw_zero]
    have hcomp : (fun ω : ℕ → E ↦ ω 0) =
        (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → E) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          frestrictLe 0 := rfl
    have hid : (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → E) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ E).symm = id := by
      funext a
      simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
    have hfz : (Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
        (stepHistoryKernel P μ)).map (frestrictLe 0) =
        (μ : Measure E).map (MeasurableEquiv.piUnique _).symm := by
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    calc
      (Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
          (stepHistoryKernel P μ)).map (fun ω ↦ ω 0)
        = ((Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
            (stepHistoryKernel P μ)).map (frestrictLe 0)).map
            (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → E) ↦
              u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) := by
            rw [Measure.map_map
              (μ := Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
                (stepHistoryKernel P μ))
              (f := frestrictLe 0)
              (g := fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → E) ↦
                u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
              (by fun_prop) (measurable_frestrictLe 0), hcomp]
      _ = (μ : Measure E) := by
            rw [hfz, Measure.map_map
              (μ := (μ : Measure E))
              (f := ⇑(MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ E).symm)
              (g := fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → E) ↦
                u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
              (by fun_prop) (MeasurableEquiv.measurable _), hid,
              Measure.map_id]
  | succ n ih =>
    rw [chainLaw_succ, coe_oneStepLaw, ← ih, coe_nonlinearMarkovChainLaw]
    have hm1 : Measurable (fun ω : ℕ → E ↦ (frestrictLe n ω, ω (n + 1))) :=
      Measurable.prodMk (measurable_frestrictLe n) (measurable_pi_apply (n + 1))
    have hmap : (Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
        (stepHistoryKernel P μ)).map (fun ω ↦ ω (n + 1)) =
        ((Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
          (stepHistoryKernel P μ)).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd hm1]; rfl
    have hcomp_comap :
        ((P (chainLaw P μ n)).comap
          (fun x : ((_ : ↥(Finset.Iic n)) → E) ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply _)) ∘ₘ
          ((Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
            (stepHistoryKernel P μ)).map (frestrictLe n)) =
          P (chainLaw P μ n) ∘ₘ
            (((Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
              (stepHistoryKernel P μ)).map (frestrictLe n)).map
              (fun x : ((_ : ↥(Finset.Iic n)) → E) ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) := by
      ext A hA
      change ((Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
          (stepHistoryKernel P μ)).map (frestrictLe n)).bind _ A =
        (((Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
          (stepHistoryKernel P μ)).map (frestrictLe n)).map _).bind _ A
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hA) (measurable_pi_apply _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Kernel.comap_apply]
    have hlast :
        (fun x : ((_ : ↥(Finset.Iic n)) → E) ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ∘
          frestrictLe n = fun ω : ℕ → E ↦ ω n :=
      rfl
    rw [hmap, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.snd_compProd, stepHistoryKernel, hcomp_comap,
      Measure.map_map
        (μ := Kernel.trajMeasure (X := fun _ ↦ E) (μ : Measure E)
          (stepHistoryKernel P μ))
        (f := frestrictLe n)
        (g := fun x : ((_ : ↥(Finset.Iic n)) → E) ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (by fun_prop) (measurable_frestrictLe n),
      hlast]

/-- Joint law of consecutive states `(ω n, ω (n + 1))` under the canonical path measure
`nonlinearMarkovChainLaw P μ`, showing that `P (chainLaw P μ n)` is the one-step transition
kernel at time `n`. -/
theorem nonlinearMarkovChainLaw_map_pair (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E)
    (n : ℕ) :
    (nonlinearMarkovChainLaw P μ : Measure (ℕ → E)).map (fun ω ↦ (ω n, ω (n + 1))) =
      (chainLaw P μ n : Measure E) ⊗ₘ P (chainLaw P μ n) := by
  let proj : ((_ : ↥(Finset.Iic n)) → E) → E := fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hproj : Measurable proj := measurable_pi_apply _
  have hm1 : Measurable (fun ω : ℕ → E ↦ (frestrictLe n ω, ω (n + 1))) :=
    Measurable.prodMk (measurable_frestrictLe n) (measurable_pi_apply (n + 1))
  have hcomp : (fun ω : ℕ → E ↦ (ω n, ω (n + 1))) =
      Prod.map proj id ∘ (fun ω : ℕ → E ↦ (frestrictLe n ω, ω (n + 1))) :=
    rfl
  rw [coe_nonlinearMarkovChainLaw, hcomp,
    ← Measure.map_map (hproj.prodMap measurable_id) hm1,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    stepHistoryKernel_def, Measure.map_prodMap_compProd_comap _ _ hproj,
    Measure.map_map hproj (measurable_frestrictLe n),
    show proj ∘ frestrictLe n = fun ω : ℕ → E ↦ ω n from rfl,
    ← coe_nonlinearMarkovChainLaw, nonlinearMarkovChainLaw_map_eval]

end Definitions

end Papers.arxiv_2105_09677
