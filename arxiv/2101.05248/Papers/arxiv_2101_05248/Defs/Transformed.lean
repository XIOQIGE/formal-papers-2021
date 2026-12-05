module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2101_05248.Defs.Reparam

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Transformed Operator-Space GDA System, Reparametrization Theorem, and Safety

Induced autonomous operator-space ODE (Theorem 1), its `C¹`
regularity on the open product domain `G.transformedDomain`, the main
reparametrization theorems (`theorem_reparametrization_on`,
`theorem_reparametrization`, `theorem_reparametrization_Ico`), and the
initialization safety predicate (`IsSafeInit`).

## Main declarations

* `HiddenGame.transformedMinVec`,
  `HiddenGame.transformedMaxVec`,
  `HiddenGame.transformedVec`,
  `HiddenGame.transformedDomain`,
  `HiddenGame.isOpen_transformedDomain`,
  `HiddenGame.contDiffOn_transformedVec`.
* `theorem_reparametrization_on`,
  `theorem_reparametrization`,
  `theorem_reparametrization_Ico`.
* `IsSafeInit`, `IsSafeInit.mem_transformedDomain`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* Theorem 1 (`contents/theorems/th_reparam.tex`):
  `HiddenGame.transformedVec`,
  `theorem_reparametrization`.
* Safety conditions (`contents/preliminaries.tex`):
  `IsSafeInit`.

## Formalization notes

See `Papers/arxiv-2101.05248/README.md` (`## Formalization Notes`) for the omitted
gradient-flow completeness (`HasCompleteGradFlow`) hypothesis in Lemma 1
(`contents/theorems/lemma_reparam.tex`) and Theorem 1
(`contents/theorems/th_reparam.tex`), together with the machine-checked finite-time blowup
counterexamples in `Papers/arxiv-2101.05248/BlowupCounterexample.lean`
(`blowup_gda_hidden_bilinear_incomplete`).
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2101_05248

section ReparamTheoremAndSafety

namespace HiddenGame

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ} (G : HiddenGame N M n₁ m₁)

/-- Minimizing component of the induced operator-space vector field
(Theorem 1). -/
noncomputable def transformedMinVec (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (θ₀ : MinParam n₁) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦
    -(‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (x i))‖ ^ 2) *
      partialMin G.L x y i)

/-- Defining equality for `HiddenGame.transformedMinVec`. -/
theorem transformedMinVec_def (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (θ₀ : MinParam n₁) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    G.transformedMinVec hf θ₀ x y = WithLp.toLp 2 (fun i ↦
      -(‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (x i))‖ ^ 2) *
        partialMin G.L x y i) :=
  rfl

@[simp, grind =]
theorem transformedMinVec_apply (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (θ₀ : MinParam n₁) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    G.transformedMinVec hf θ₀ x y i =
      -(‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (x i))‖ ^ 2) *
        partialMin G.L x y i :=
  rfl

/-- Maximizing component of the induced operator-space vector field
(Theorem 1). -/
noncomputable def transformedMaxVec (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (φ₀ : MaxParam m₁) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j ↦
    ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (y j))‖ ^ 2 *
      partialMax G.L x y j)

/-- Defining equality for `HiddenGame.transformedMaxVec`. -/
theorem transformedMaxVec_def (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (φ₀ : MaxParam m₁) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    G.transformedMaxVec hg φ₀ x y = WithLp.toLp 2 (fun j ↦
      ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (y j))‖ ^ 2 *
        partialMax G.L x y j) :=
  rfl

@[simp, grind =]
theorem transformedMaxVec_apply (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (φ₀ : MaxParam m₁) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    G.transformedMaxVec hg φ₀ x y j =
      ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (y j))‖ ^ 2 *
        partialMax G.L x y j :=
  rfl

/-- Joint induced operator-space vector field `(T)` (Theorem 1). -/
noncomputable def transformedVec (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) :=
  (G.transformedMinVec hf θ₀ p.1 p.2, G.transformedMaxVec hg φ₀ p.1 p.2)

/-- Defining equality for `HiddenGame.transformedVec`. -/
theorem transformedVec_def (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    G.transformedVec hf hg θ₀ φ₀ p =
      (G.transformedMinVec hf θ₀ p.1 p.2, G.transformedMaxVec hg φ₀ p.1 p.2) :=
  rfl

@[simp, grind =]
theorem transformedVec_apply (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    G.transformedVec hf hg θ₀ φ₀ p =
      (G.transformedMinVec hf θ₀ p.1 p.2, G.transformedMaxVec hg φ₀ p.1 p.2) :=
  rfl

/-- Product domain `D = Πᵢ range(fᵢ, θᵢ(0)) × Πⱼ range(gⱼ, φⱼ(0))` of the transformed system. -/
def transformedDomain (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
  {p | (∀ i, p.1 i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)) ∧
    (∀ j, p.2 j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j))}

/-- Defining equality for `HiddenGame.transformedDomain`. -/
theorem transformedDomain_def (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁) :
    G.transformedDomain hf hg θ₀ φ₀ =
      {p | (∀ i, p.1 i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)) ∧
        (∀ j, p.2 j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j))} :=
  rfl

@[simp, grind =]
theorem mem_transformedDomain_iff (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)} :
    p ∈ G.transformedDomain hf hg θ₀ φ₀ ↔
      (∀ i, p.1 i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)) ∧
        (∀ j, p.2 j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j)) :=
  Iff.rfl

/-- When all initial coordinates are non-stationary, `G.transformedDomain` is open. -/
theorem isOpen_transformedDomain (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    (hne_f : ∀ i, gradient (G.f i) (θ₀ i) ≠ 0)
    (hne_g : ∀ j, gradient (G.g j) (φ₀ j) ≠ 0) :
    IsOpen (G.transformedDomain hf hg θ₀ φ₀) := by
  have heq : G.transformedDomain hf hg θ₀ φ₀ =
      (⋂ i : Fin N, (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ p.1 i) ⁻¹'
        gradFlowRange (G.f i) (hf i) (θ₀ i)) ∩
      (⋂ j : Fin M, (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ p.2 j) ⁻¹'
        gradFlowRange (G.g j) (hg j) (φ₀ j)) := by
    ext p
    simp [Set.mem_iInter]
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_iInter_of_finite fun j ↦ ?_)
  · exact (isOpen_gradFlowRange (G.fContDiff i) (hf i) (hne_f i)).preimage
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp continuous_fst)
  · exact (isOpen_gradFlowRange (G.gContDiff j) (hg j) (hne_g j)).preimage
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).continuous.comp continuous_snd)

/-- On `G.transformedDomain`, `G.transformedVec` is `C¹`. -/
theorem contDiffOn_transformedVec (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j)) {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁} :
    ContDiffOn ℝ 1 (G.transformedVec hf hg θ₀ φ₀) (G.transformedDomain hf hg θ₀ φ₀) := by
  let D := G.transformedDomain hf hg θ₀ φ₀
  have hmin : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        G.transformedMinVec hf θ₀ p.1 p.2) D := by
    have heq : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          G.transformedMinVec hf θ₀ p.1 p.2) =
        fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ ∑ i : Fin N,
          (-(‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (p.1 i))‖ ^ 2) *
            partialMin G.L p.1 p.2 i) • EuclideanSpace.single i (1 : ℝ) := by
      ext p k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hcoord : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ p.1 i) D :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).contDiff.comp contDiff_fst).contDiffOn
    have hrep : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          reparamMap (G.f i) (hf i) (θ₀ i) (p.1 i)) D :=
      (contDiffOn_reparamMap (G.fContDiff i) (hf i) (θ₀ i)).comp hcoord
        fun p hp ↦ hp.1 i
    have hnorm : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (p.1 i))‖ ^ 2) D :=
      (contDiff_norm_sq (𝕜 := ℝ)).comp_contDiffOn
        (((G.fContDiff i).gradient_right (m := 1) le_rfl).comp_contDiffOn hrep)
    have hpart := (contDiff_partialMin G.LContDiff i).contDiffOn.mono (subset_univ D)
    exact (hnorm.neg.mul hpart).smul contDiffOn_const
  have hmax : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        G.transformedMaxVec hg φ₀ p.1 p.2) D := by
    have heq : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          G.transformedMaxVec hg φ₀ p.1 p.2) =
        fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ ∑ j : Fin M,
          (‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (p.2 j))‖ ^ 2 *
            partialMax G.L p.1 p.2 j) • EuclideanSpace.single j (1 : ℝ) := by
      ext p k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hcoord : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ p.2 j) D :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).contDiff.comp contDiff_snd).contDiffOn
    have hrep : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          reparamMap (G.g j) (hg j) (φ₀ j) (p.2 j)) D :=
      (contDiffOn_reparamMap (G.gContDiff j) (hg j) (φ₀ j)).comp hcoord
        fun p hp ↦ hp.2 j
    have hnorm : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (p.2 j))‖ ^ 2) D :=
      (contDiff_norm_sq (𝕜 := ℝ)).comp_contDiffOn
        (((G.gContDiff j).gradient_right (m := 1) le_rfl).comp_contDiffOn hrep)
    have hpart := (contDiff_partialMax G.LContDiff j).contDiffOn.mono (subset_univ D)
    exact (hnorm.mul hpart).smul contDiffOn_const
  exact hmin.prodMk hmax

end HiddenGame

/-- **Reparametrization Theorem on arbitrary intervals `J ∋ 0`**: along any GDA trajectory `(θ, φ)`
on an order-connected interval `J ∋ 0`, each operator output remains in `gradFlowRange`, each
parameter block is recovered via `reparamMap`, and the operator outputs solve the transformed
autonomous system `(T)` (Theorem 1). -/
theorem theorem_reparametrization_on {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁} {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    {J : Set ℝ} (hJ : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hθ0 : θ 0 = θ₀) (hφ0 : φ 0 = φ₀)
    (hsol : ∀ t ∈ J, HasDerivWithinAt (fun u ↦ (θ u, φ u)) (G.gdaVec (θ t, φ t)) J t) :
    (∀ t ∈ J, (G.evalMin (θ t), G.evalMax (φ t)) ∈ G.transformedDomain hf hg θ₀ φ₀) ∧
    (∀ t ∈ J, ∀ i, reparamMap (G.f i) (hf i) (θ₀ i) (G.f i (θ t i)) = θ t i) ∧
    (∀ t ∈ J, ∀ j, reparamMap (G.g j) (hg j) (φ₀ j) (G.g j (φ t j)) = φ t j) ∧
    (∀ t ∈ J, HasDerivWithinAt (fun u ↦ (G.evalMin (θ u), G.evalMax (φ u)))
      (G.transformedVec hf hg θ₀ φ₀ (G.evalMin (θ t), G.evalMax (φ t))) J t) := by
  have hcont_pair : ContinuousOn (fun u ↦ (θ u, φ u)) J := fun t ht ↦
    (hsol t ht).continuousWithinAt
  have hcont_ev : ContinuousOn
      (fun u ↦ (G.evalMin (θ u), G.evalMax (φ u))) J :=
    (G.contDiff_evalMin.continuous.prodMap
      G.contDiff_evalMax.continuous).comp_continuousOn hcont_pair
  have hmin_eq : ∀ i : Fin N, ∃ h : ℝ → ℝ, ContinuousOn h J ∧
      ∀ t ∈ J, θ t i = gradFlow (G.f i) (hf i) (θ₀ i) (∫ s in (0 : ℝ)..t, h s) := by
    intro i
    let h : ℝ → ℝ := fun s ↦ -(partialMin G.L (G.evalMin (θ s)) (G.evalMax (φ s)) i)
    have hh_cont : ContinuousOn h J :=
      (contDiff_partialMin G.LContDiff i).continuous.neg.comp_continuousOn hcont_ev
    refine ⟨h, hh_cont, fun t ht ↦ ?_⟩
    obtain ⟨-, -, huniq⟩ := lemma_reparametrization_local (G.fContDiff i) hJ h0J hh_cont
      (gradFlow_zero (G.f i) (hf i) (θ₀ i)) (fun u _ ↦ hasDerivAt_gradFlow _ _ _ u)
      (fun _ _ ↦ mem_univ _)
    have hw0 : (fun u ↦ θ u i) 0 = θ₀ i := by simp [hθ0]
    have hwd : ∀ s ∈ J,
        HasDerivWithinAt (fun u ↦ θ u i) (h s • gradient (G.f i) (θ s i)) J s :=
      fun s hs ↦ (G.hasDerivWithinAt_gdaVec_iff.mp (hsol s hs)).1 i
    exact huniq (fun u ↦ θ u i) hw0 hwd ht
  have hmax_eq : ∀ j : Fin M, ∃ h : ℝ → ℝ, ContinuousOn h J ∧
      ∀ t ∈ J, φ t j = gradFlow (G.g j) (hg j) (φ₀ j) (∫ s in (0 : ℝ)..t, h s) := by
    intro j
    let h : ℝ → ℝ := fun s ↦ partialMax G.L (G.evalMin (θ s)) (G.evalMax (φ s)) j
    have hh_cont : ContinuousOn h J :=
      (contDiff_partialMax G.LContDiff j).continuous.comp_continuousOn hcont_ev
    refine ⟨h, hh_cont, fun t ht ↦ ?_⟩
    obtain ⟨-, -, huniq⟩ := lemma_reparametrization_local (G.gContDiff j) hJ h0J hh_cont
      (gradFlow_zero (G.g j) (hg j) (φ₀ j)) (fun u _ ↦ hasDerivAt_gradFlow _ _ _ u)
      (fun _ _ ↦ mem_univ _)
    have hw0 : (fun u ↦ φ u j) 0 = φ₀ j := by simp [hφ0]
    have hwd : ∀ s ∈ J,
        HasDerivWithinAt (fun u ↦ φ u j) (h s • gradient (G.g j) (φ s j)) J s :=
      fun s hs ↦ (G.hasDerivWithinAt_gdaVec_iff.mp (hsol s hs)).2 j
    exact huniq (fun u ↦ φ u j) hw0 hwd ht
  have hmem : ∀ t ∈ J, (G.evalMin (θ t), G.evalMax (φ t)) ∈ G.transformedDomain hf hg θ₀ φ₀ := by
    refine fun t ht ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨h, -, heq⟩ := hmin_eq i
      exact ⟨∫ s in (0 : ℝ)..t, h s, by simp [heq t ht]⟩
    · obtain ⟨h, -, heq⟩ := hmax_eq j
      exact ⟨∫ s in (0 : ℝ)..t, h s, by simp [heq t ht]⟩
  have hrec_f : ∀ t ∈ J, ∀ i, reparamMap (G.f i) (hf i) (θ₀ i) (G.f i (θ t i)) = θ t i := by
    intro t ht i
    obtain ⟨h, -, heq⟩ := hmin_eq i
    rw [heq t ht, reparamMap_apply_eval (G.fContDiff i) (hf i) (θ₀ i)]
  have hrec_g : ∀ t ∈ J, ∀ j, reparamMap (G.g j) (hg j) (φ₀ j) (G.g j (φ t j)) = φ t j := by
    intro t ht j
    obtain ⟨h, -, heq⟩ := hmax_eq j
    rw [heq t ht, reparamMap_apply_eval (G.gContDiff j) (hg j) (φ₀ j)]
  refine ⟨hmem, hrec_f, hrec_g, fun t ht ↦ ?_⟩
  refine HasDerivWithinAt.prodMk ?_ ?_
  · rw [hasDerivWithinAt_piLp_iff]
    intro i
    have hd_θ := (G.hasDerivWithinAt_gdaVec_iff.mp (hsol t ht)).1 i
    have hf_diff : DifferentiableAt ℝ (G.f i) (θ t i) :=
      (G.fContDiff i).differentiable (by decide) (θ t i)
    have hcomp := hf_diff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hd_θ
    refine hcomp.congr_deriv ?_
    dsimp only
    rw [HiddenGame.transformedMinVec_apply, HiddenGame.evalMin_apply, hrec_f t ht i,
      HiddenGame.gdaMinVec_apply, InnerProductSpace.toDual_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, partialMin_apply]
    ring
  · rw [hasDerivWithinAt_piLp_iff]
    intro j
    have hd_φ := (G.hasDerivWithinAt_gdaVec_iff.mp (hsol t ht)).2 j
    have hg_diff : DifferentiableAt ℝ (G.g j) (φ t j) :=
      (G.gContDiff j).differentiable (by decide) (φ t j)
    have hcomp := hg_diff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hd_φ
    refine hcomp.congr_deriv ?_
    dsimp only
    rw [HiddenGame.transformedMaxVec_apply, HiddenGame.evalMax_apply, hrec_g t ht j,
      HiddenGame.gdaMaxVec_apply, InnerProductSpace.toDual_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, partialMax_apply]
    ring

/-- **Reparametrization Theorem (Theorem 1)**: global forward `[0, ∞)`
GDA trajectories induce solutions to the transformed autonomous ODE `(T)`
in `G.transformedDomain`. -/
theorem theorem_reparametrization {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁} {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    (hsol : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) (fun t ↦ (θ t, φ t))) :
    (∀ t ∈ Set.Ici (0 : ℝ),
      (G.evalMin (θ t), G.evalMax (φ t)) ∈ G.transformedDomain hf hg θ₀ φ₀) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, reparamMap (G.f i) (hf i) (θ₀ i) (G.f i (θ t i)) = θ t i) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ j, reparamMap (G.g j) (hg j) (φ₀ j) (G.g j (φ t j)) = φ t j) ∧
    ODE.IsGlobalForwardODESol (G.transformedVec hf hg θ₀ φ₀)
      (G.transformedDomain hf hg θ₀ φ₀) (G.evalMin θ₀, G.evalMax φ₀)
      (fun t ↦ (G.evalMin (θ t), G.evalMax (φ t))) := by
  have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hsol.apply_zero
  have hφ0 : φ 0 = φ₀ := congrArg Prod.snd hsol.apply_zero
  obtain ⟨hmem, hrec_f, hrec_g, hd⟩ := theorem_reparametrization_on G hf hg ordConnected_Ici
    le_rfl hθ0 hφ0 fun t ht ↦ hsol.hasDerivWithinAt ht
  exact ⟨hmem, hrec_f, hrec_g, ⟨by simp [hθ0, hφ0], hmem, hd⟩⟩

/-- **Reparametrization Theorem on `[0, T)`**: half-open forward `[0, T)` GDA trajectories induce
solutions to the transformed autonomous ODE `(T)` on `[0, T)`. -/
theorem theorem_reparametrization_Ico {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁} {T : ℝ} {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    (hsol : ODE.IsForwardODESolIco G.gdaVec Set.univ (θ₀, φ₀) T (fun t ↦ (θ t, φ t))) :
    (∀ t ∈ Set.Ico 0 T,
      (G.evalMin (θ t), G.evalMax (φ t)) ∈ G.transformedDomain hf hg θ₀ φ₀) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ i, reparamMap (G.f i) (hf i) (θ₀ i) (G.f i (θ t i)) = θ t i) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ j, reparamMap (G.g j) (hg j) (φ₀ j) (G.g j (φ t j)) = φ t j) ∧
    ODE.IsForwardODESolIco (G.transformedVec hf hg θ₀ φ₀)
      (G.transformedDomain hf hg θ₀ φ₀) (G.evalMin θ₀, G.evalMax φ₀) T
      (fun t ↦ (G.evalMin (θ t), G.evalMax (φ t))) := by
  have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hsol.apply_zero
  have hφ0 : φ 0 = φ₀ := congrArg Prod.snd hsol.apply_zero
  obtain ⟨hmem, hrec_f, hrec_g, hd⟩ := theorem_reparametrization_on G hf hg ordConnected_Ico
    ⟨le_rfl, hsol.pos⟩ hθ0 hφ0 fun t ht ↦ hsol.hasDerivWithinAt ht
  exact ⟨hmem, hrec_f, hrec_g, ⟨hsol.pos, by simp [hθ0, hφ0], hmem, hd⟩⟩

/-- **Safety condition** (`contents/preliminaries.tex`): initialization `(θ₀, φ₀)` is safe
for target `(p, q)` if every initial block `θ₀ i`, `φ₀ j` is non-stationary for `G.f i`, `G.g j`
and `p i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)`, `q j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j)`. -/
def IsSafeInit {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ i, gradient (G.f i) (θ₀ i) ≠ 0) ∧
  (∀ j, gradient (G.g j) (φ₀ j) ≠ 0) ∧
  (∀ i, p i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)) ∧
  (∀ j, q j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j))

/-- Defining equality for `IsSafeInit`. -/
theorem isSafeInit_def {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M)) :
    IsSafeInit G hf hg θ₀ φ₀ p q =
      ((∀ i, gradient (G.f i) (θ₀ i) ≠ 0) ∧
        (∀ j, gradient (G.g j) (φ₀ j) ≠ 0) ∧
        (∀ i, p i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)) ∧
        (∀ j, q j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j))) :=
  rfl

@[simp, grind =]
theorem isSafeInit_iff {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)} :
    IsSafeInit G hf hg θ₀ φ₀ p q ↔
      (∀ i, gradient (G.f i) (θ₀ i) ≠ 0) ∧
        (∀ j, gradient (G.g j) (φ₀ j) ≠ 0) ∧
        (∀ i, p i ∈ gradFlowRange (G.f i) (hf i) (θ₀ i)) ∧
        (∀ j, q j ∈ gradFlowRange (G.g j) (hg j) (φ₀ j)) :=
  Iff.rfl

/-- Any safe target `(p, q)` belongs to the open transformed domain `G.transformedDomain`. -/
theorem IsSafeInit.mem_transformedDomain {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q) :
    (p, q) ∈ G.transformedDomain hf hg θ₀ φ₀ :=
  ⟨hsafe.2.2.1, hsafe.2.2.2⟩

end ReparamTheoremAndSafety

end Papers.arxiv_2101_05248
