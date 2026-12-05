module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07916.SolitonODESystem
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.PlanarSeparatrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Saddle Equilibria, Separatrices, and Phase Analysis on `S`

Analyzes solutions of `\eqref{s1}` (`solitonODE`) on `S` (`invariantS`), formalizing Section 3
of `arXiv:2101.07916v2` (Lemmas `ld1`–`ld7` and `et`, `soliton_v2.tex` L602–L829): equilibria &
eigenvalues (`ld1`), separatrices `W^{u/s}(±p) \ {±p}` (`PlanarSeparatrix`), `α`-criticality &
monotonicity (`ld2`), `|α|` divergence (`ld4`, repaired), `τ`-criticality (`ld2a`, repaired +
finiteness), `τ`-boundedness (`ld6`), `η` divergence (`et`, repaired), and global existence `I = ℝ`
(`ld7`). Counterexamples live in `erratum_lemma_*_counterexample` (`README.md#formalization-notes`).
-/

open Filter Function Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2101_07916

public noncomputable section

/-! ### 1. Interval Endpoint Filters and Symmetry Helpers -/

private lemma IsMaximalSolitonODESol.sol {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) : IsSolitonODESol a ψ I :=
  ((isMaximalSolitonODESol_def a ψ I).mp hψ).1

private lemma IsMaximalSolitonODESol.maximal {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) {J : Set ℝ} {φ : ℝ → ℝ × ℝ × ℝ}
    (hφ : IsSolitonODESol a φ J) (h0 : φ 0 = ψ 0) : J ⊆ I ∧ EqOn φ ψ J :=
  ((isMaximalSolitonODESol_def a ψ I).mp hψ).2 J φ hφ h0

private lemma isSolitonODESol_mk {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hd : ∀ s ∈ I, HasDerivAt ψ (solitonODE a (ψ s)) s) :
    IsSolitonODESol a ψ I := (isSolitonODESol_def a ψ I).mpr ⟨hIo, hIc, h0, hd⟩

private lemma open_right_step {I : Set ℝ} (hIo : IsOpen I) {r : ℝ} (hr : r ∈ I) : ∃ t ∈ I, r < t :=
  let ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hIo r hr
  ⟨r + ε / 2, hb (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left,
    abs_of_pos (half_pos hε)]; linarith), by linarith⟩

/-- Left-endpoint filter of `I ⊆ ℝ`: `𝓝[>] (sInf I)` if bounded below, else `atBot`. -/
def spacelikeLeftFilter (I : Set ℝ) : Filter ℝ :=
  @ite _ (BddBelow I) (Classical.propDecidable _) (𝓝[>] (sInf I)) atBot

/-- Right-endpoint filter of `I ⊆ ℝ`: `𝓝[<] (sSup I)` if bounded above, else `atTop`. -/
def spacelikeRightFilter (I : Set ℝ) : Filter ℝ :=
  @ite _ (BddAbove I) (Classical.propDecidable _) (𝓝[<] (sSup I)) atTop

lemma spacelikeLeftFilter_def (I : Set ℝ) : spacelikeLeftFilter I =
    @ite _ (BddBelow I) (Classical.propDecidable _) (𝓝[>] (sInf I)) atBot := by rfl

lemma spacelikeRightFilter_def (I : Set ℝ) : spacelikeRightFilter I =
    @ite _ (BddAbove I) (Classical.propDecidable _) (𝓝[<] (sSup I)) atTop := by rfl

/-- When `I` is bounded below, `spacelikeLeftFilter I` equals `𝓝[>] (sInf I)`. -/
theorem spacelikeLeftFilter_of_bddBelow {I : Set ℝ} (h : BddBelow I) :
    spacelikeLeftFilter I = 𝓝[>] (sInf I) := @ite_eq_left_of_eq_true _ _ _ _ _ (eq_true h)

/-- When `I` is unbounded below, `spacelikeLeftFilter I` equals `atBot`. -/
theorem spacelikeLeftFilter_of_not_bddBelow {I : Set ℝ} (h : ¬ BddBelow I) :
    spacelikeLeftFilter I = atBot := @ite_eq_right_of_eq_false _ _ _ _ _ (eq_false h)

/-- When `I` is bounded above, `spacelikeRightFilter I` equals `𝓝[<] (sSup I)`. -/
theorem spacelikeRightFilter_of_bddAbove {I : Set ℝ} (h : BddAbove I) :
    spacelikeRightFilter I = 𝓝[<] (sSup I) := @ite_eq_left_of_eq_true _ _ _ _ _ (eq_true h)

/-- When `I` is unbounded above, `spacelikeRightFilter I` equals `atTop`. -/
theorem spacelikeRightFilter_of_not_bddAbove {I : Set ℝ} (h : ¬ BddAbove I) :
    spacelikeRightFilter I = atTop := @ite_eq_right_of_eq_false _ _ _ _ _ (eq_false h)

/-- The left-endpoint filter `spacelikeLeftFilter I` is always nontrivial. -/
instance instNeBotSpacelikeLeftFilter (I : Set ℝ) : (spacelikeLeftFilter I).NeBot := by
  by_cases h : BddBelow I <;> [rw [spacelikeLeftFilter_of_bddBelow h];
    rw [spacelikeLeftFilter_of_not_bddBelow h]] <;> infer_instance

/-- The right-endpoint filter `spacelikeRightFilter I` is always nontrivial. -/
instance instNeBotSpacelikeRightFilter (I : Set ℝ) : (spacelikeRightFilter I).NeBot := by
  by_cases h : BddAbove I <;> [rw [spacelikeRightFilter_of_bddAbove h];
    rw [spacelikeRightFilter_of_not_bddAbove h]] <;> infer_instance

@[simp] theorem spacelikeLeftFilter_univ : spacelikeLeftFilter univ = atBot :=
  spacelikeLeftFilter_of_not_bddBelow not_bddBelow_univ

@[simp] theorem spacelikeRightFilter_univ : spacelikeRightFilter univ = atTop :=
  spacelikeRightFilter_of_not_bddAbove not_bddAbove_univ

private lemma inter_Ici_mem_spacelikeRightFilter {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₁ : ℝ} (hs₁ : s₁ ∈ I) :
    I ∩ Ici s₁ ∈ spacelikeRightFilter I := by
  by_cases hbdd : BddAbove I
  · obtain ⟨_, htI, hlt⟩ := open_right_step hψ.isOpen hs₁
    exact (spacelikeRightFilter_of_bddAbove hbdd).symm ▸ Filter.mem_of_superset
      (Ioo_mem_nhdsLT (hlt.trans_le (le_csSup hbdd htI))) fun u hu ↦
        ⟨(exists_lt_of_lt_csSup ⟨s₁, hs₁⟩ hu.2).elim fun _ h ↦
          hψ.ordConnected.out hs₁ h.1 ⟨hu.1.le, h.2.le⟩, hu.1.le⟩
  · exact (spacelikeRightFilter_of_not_bddAbove hbdd).symm ▸ Filter.mem_of_superset
      (Ioi_mem_atTop s₁) fun u hu ↦ ⟨((not_bddAbove_iff.mp hbdd) u).elim fun _ h ↦
        hψ.ordConnected.out hs₁ h.1 ⟨hu.le, h.2.le⟩, hu.le⟩

private lemma tendsto_neg_spacelikeLeft_spacelikeRight (I : Set ℝ) :
    Tendsto (fun s : ℝ ↦ -s) (spacelikeLeftFilter I)
      (spacelikeRightFilter ((Neg.neg) ⁻¹' I)) := by
  have hiff : BddAbove ((Neg.neg) ⁻¹' I) ↔ BddBelow I :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨-M, fun x hx ↦ by linarith [hM (show - -x ∈ I by simpa using hx)]⟩,
      fun ⟨m, hm⟩ ↦ ⟨-m, fun x hx ↦ by linarith [hm (show -x ∈ I from hx)]⟩⟩
  by_cases h : BddBelow I
  · rw [spacelikeLeftFilter_of_bddBelow h, spacelikeRightFilter_of_bddAbove (hiff.mpr h),
      show sSup ((Neg.neg) ⁻¹' I) = -sInf I from Real.sSup_neg I]
    exact tendsto_nhdsWithin_iff.mpr ⟨(tendsto_neg (sInf I)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ neg_lt_neg hs⟩
  · rw [spacelikeLeftFilter_of_not_bddBelow h, spacelikeRightFilter_of_not_bddAbove (mt hiff.mp h)]
    exact tendsto_neg_atBot_atTop

private lemma isTrivialSolitonODESol_timeRev_iff {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTrivialSolitonODESol (solitonTimeRev ψ) ((Neg.neg) ⁻¹' I) ↔ IsTrivialSolitonODESol ψ I := by
  simp only [isTrivialSolitonODESol_def]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨-b, fun s hs ↦ by
      have h := hb (-s) (by simpa using hs); simp at h; linarith⟩,
    fun ⟨b, hb⟩ ↦ ⟨-b, fun s hs ↦ by simp [hb (-s) hs]⟩⟩

private lemma isTrivialSolitonODESol_reflect_iff {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTrivialSolitonODESol (fun s ↦ solitonReflect (ψ s)) I ↔ IsTrivialSolitonODESol ψ I := by
  simp only [isTrivialSolitonODESol_def]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨-b, fun s hs ↦ by have h := hb s hs; simp at h; linarith⟩,
    fun ⟨b, hb⟩ ↦ ⟨-b, fun s hs ↦ by simp [hb s hs]⟩⟩

/-! ### 2. Saddle Equilibria and Eigenvalues on `S` (Lemma `ld1`) -/

/-- Upper saddle equilibrium `p = (0, 0, 1)` of `solitonODE a` on `invariantS`. -/
def saddlePos : ℝ × ℝ × ℝ := (0, 0, 1)

/-- Lower saddle equilibrium `-p = (0, 0, -1)` of `solitonODE a` on `invariantS`. -/
def saddleNeg : ℝ × ℝ × ℝ := (0, 0, -1)

lemma saddlePos_def : saddlePos = (0, 0, 1) := by rfl
lemma saddleNeg_def : saddleNeg = (0, 0, -1) := by rfl
@[simp] theorem saddlePos_fst : saddlePos.1 = 0 := by rfl
@[simp] theorem saddlePos_snd_fst : saddlePos.2.1 = 0 := by rfl
@[simp] theorem saddlePos_snd_snd : saddlePos.2.2 = 1 := by rfl
@[simp] theorem saddleNeg_fst : saddleNeg.1 = 0 := by rfl
@[simp] theorem saddleNeg_snd_fst : saddleNeg.2.1 = 0 := by rfl
@[simp] theorem saddleNeg_snd_snd : saddleNeg.2.2 = -1 := by rfl

/-- The upper equilibrium `saddlePos = (0, 0, 1)` belongs to `invariantS`. -/
theorem saddlePos_mem_invariantS : saddlePos ∈ invariantS := by simp [mem_invariantS_iff]

/-- The lower equilibrium `saddleNeg = (0, 0, -1)` belongs to `invariantS`. -/
theorem saddleNeg_mem_invariantS : saddleNeg ∈ invariantS := by simp [mem_invariantS_iff]

/-- The two saddle equilibria `saddlePos` and `saddleNeg` are distinct. -/
theorem saddlePos_ne_saddleNeg : saddlePos ≠ saddleNeg :=
  fun h ↦ by have := congrArg (·.2.2) h; norm_num at this

theorem solitonReflect_saddlePos : solitonReflect saddlePos = saddlePos := by ext <;> simp
theorem solitonReflect_saddleNeg : solitonReflect saddleNeg = saddleNeg := by ext <;> simp

/-- Equilibria of `solitonODE a` on `invariantS`: `solitonODE a q = 0 ↔ q = ±p`. -/
theorem lemma_ld1_equilibria (a : ℝ) {q : ℝ × ℝ × ℝ} (hq : q ∈ invariantS) :
    solitonODE a q = 0 ↔ q = saddlePos ∨ q = saddleNeg := by
  refine ⟨fun h0 ↦ ?_,
    by rintro (rfl | rfl) <;> simp [solitonODE_def, saddlePos_def, saddleNeg_def]⟩
  have hτ : q.2.1 = 0 := by simpa [solitonODE_def] using congrArg Prod.fst h0
  have hα : q.1 = 0 := by
    have h2 := congrArg (·.2.1) h0; rw [solitonODE_def] at h2; dsimp at h2; rw [hτ] at h2; linarith
  rw [mem_invariantS_iff, hα, hτ] at hq
  exact (sq_eq_one_iff.mp (by linarith : q.2.2 ^ 2 = 1)).imp
    (fun h ↦ Prod.ext hα (Prod.ext hτ h)) fun h ↦ Prod.ext hα (Prod.ext hτ h)

private lemma saddle_quad_roots_iff (c μ : ℝ) : μ ^ 2 - c * μ - 1 = 0 ↔
    μ = (c + Real.sqrt (c ^ 2 + 4)) / 2 ∨ μ = (c - Real.sqrt (c ^ 2 + 4)) / 2 := by
  have hsq : (2 * μ - c) ^ 2 = Real.sqrt (c ^ 2 + 4) ^ 2 ↔ μ ^ 2 - c * μ - 1 = 0 := by
    rw [Real.sq_sqrt (by positivity)]; constructor <;> intro h <;> linarith
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inl (by subst h; ring)) (fun h ↦ Or.inr (by subst h; ring))⟩

private lemma saddle_root_signs (c : ℝ) :
    (c - Real.sqrt (c ^ 2 + 4)) / 2 < 0 ∧ 0 < (c + Real.sqrt (c ^ 2 + 4)) / 2 :=
  let ⟨h1, h2⟩ := abs_lt.mp (Real.sqrt_sq_eq_abs c ▸
    Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith) : |c| < Real.sqrt (c ^ 2 + 4))
  ⟨by linarith, by linarith⟩

private lemma fderiv_saddle_eigs (a sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let q : ℝ × ℝ × ℝ := (0, 0, sgn); let c : ℝ := a * sgn
    DifferentiableAt ℝ (solitonODE a) q ∧
      (c - Real.sqrt (a ^ 2 + 4)) / 2 < 0 ∧ 0 < (c + Real.sqrt (a ^ 2 + 4)) / 2 ∧
      (∀ μ : ℝ, (∃ w : ℝ × ℝ × ℝ, w.2.2 = 0 ∧ w ≠ 0 ∧ fderiv ℝ (solitonODE a) q w = μ • w) ↔
        μ = (c + Real.sqrt (a ^ 2 + 4)) / 2 ∨ μ = (c - Real.sqrt (a ^ 2 + 4)) / 2) ∧
      (∀ μ : ℝ, (μ = (c + Real.sqrt (a ^ 2 + 4)) / 2 ∨ μ = (c - Real.sqrt (a ^ 2 + 4)) / 2) →
        ((1 : ℝ), μ, (0 : ℝ)) ≠ 0 ∧
          fderiv ℝ (solitonODE a) q (1, μ, 0) = μ • ((1 : ℝ), μ, (0 : ℝ))) := by
  intro q c; have hcsq : c ^ 2 = a ^ 2 := by rcases hsgn with rfl | rfl <;> simp [c]
  let l1 := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let l2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let l3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : HasFDerivAt (solitonODE a) (l2.prod ((c • l2 + l1).prod 0)) q := by
    rw [show solitonODE a = fun p : ℝ × ℝ × ℝ ↦ (p.2.1, a * p.2.1 * p.2.2 + p.1, -a * p.2.1 ^ 2)
      from funext (solitonODE_def a)]
    exact l2.hasFDerivAt.prodMk ((((hasFDerivAt_const a q).mul l2.hasFDerivAt).mul
      l3.hasFDerivAt |>.add l1.hasFDerivAt).prodMk ((hasFDerivAt_const (-a) q).mul
      (l2.hasFDerivAt.pow 2)) |>.congr_fderiv (by ext <;> simp [q, c, l1, l2, l3, mul_comm]))
  have hfd : ∀ w : ℝ × ℝ × ℝ, fderiv ℝ (solitonODE a) q w = (w.2.1, c * w.2.1 + w.1, 0) :=
    fun w ↦ by rw [hf.fderiv]; ext <;> simp [l1, l2]
  obtain ⟨hs_neg, hs_pos⟩ := saddle_root_signs c; rw [hcsq] at hs_neg hs_pos
  have heig : ∀ μ : ℝ, (μ = (c + Real.sqrt (a ^ 2 + 4)) / 2 ∨
      μ = (c - Real.sqrt (a ^ 2 + 4)) / 2) → ((1 : ℝ), μ, (0 : ℝ)) ≠ 0 ∧
      fderiv ℝ (solitonODE a) q (1, μ, 0) = μ • ((1 : ℝ), μ, (0 : ℝ)) := fun μ hμ ↦ by
    have hquad := (saddle_quad_roots_iff c μ).mpr (by simpa [hcsq] using hμ)
    exact ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by rw [hfd]; ext <;> simp; linarith⟩
  refine ⟨hf.differentiableAt, hs_neg, hs_pos,
    fun μ ↦ ⟨?_, fun hμ ↦ ⟨(1, μ, 0), rfl, heig μ hμ⟩⟩, heig⟩
  rintro ⟨w, hw3, hw_ne, hw_eq⟩; rw [hfd] at hw_eq
  have h1 : w.2.1 = μ * w.1 := by simpa [smul_eq_mul] using congrArg Prod.fst hw_eq
  have h2 : c * w.2.1 + w.1 = μ * w.2.1 := by simpa [smul_eq_mul] using congrArg (·.2.1) hw_eq
  have hw1 : w.1 ≠ 0 := fun h ↦ hw_ne (Prod.ext h (Prod.ext (by simp [h1, h]) hw3))
  simpa [hcsq] using (saddle_quad_roots_iff c μ).mp ((mul_eq_zero.mp
    (show w.1 * (μ ^ 2 - c * μ - 1) = 0 by rw [h1] at h2; nlinarith)).resolve_left hw1)

/-- Linearization and saddle eigenvalues of `solitonODE a` at `saddlePos` and `saddleNeg` on the
tangent plane `{w | w.2.2 = 0}` (`\eqref{eigen}`). -/
theorem lemma_ld1_eigenvalues (a : ℝ) :
    DifferentiableAt ℝ (solitonODE a) saddlePos ∧ DifferentiableAt ℝ (solitonODE a) saddleNeg ∧
    (a - Real.sqrt (a ^ 2 + 4)) / 2 < 0 ∧ 0 < (a + Real.sqrt (a ^ 2 + 4)) / 2 ∧
    (-a - Real.sqrt (a ^ 2 + 4)) / 2 < 0 ∧ 0 < (-a + Real.sqrt (a ^ 2 + 4)) / 2 ∧
    (∀ μ : ℝ, (∃ w : ℝ × ℝ × ℝ, w.2.2 = 0 ∧ w ≠ 0 ∧
        fderiv ℝ (solitonODE a) saddlePos w = μ • w) ↔
      μ = (a + Real.sqrt (a ^ 2 + 4)) / 2 ∨ μ = (a - Real.sqrt (a ^ 2 + 4)) / 2) ∧
    (∀ μ : ℝ, (∃ w : ℝ × ℝ × ℝ, w.2.2 = 0 ∧ w ≠ 0 ∧
        fderiv ℝ (solitonODE a) saddleNeg w = μ • w) ↔
      μ = (-a + Real.sqrt (a ^ 2 + 4)) / 2 ∨ μ = (-a - Real.sqrt (a ^ 2 + 4)) / 2) ∧
    (∀ μ : ℝ, (μ = (a + Real.sqrt (a ^ 2 + 4)) / 2 ∨ μ = (a - Real.sqrt (a ^ 2 + 4)) / 2) →
      ((1 : ℝ), μ, (0 : ℝ)) ≠ 0 ∧
        fderiv ℝ (solitonODE a) saddlePos (1, μ, 0) = μ • ((1 : ℝ), μ, (0 : ℝ))) ∧
    (∀ μ : ℝ, (μ = (-a + Real.sqrt (a ^ 2 + 4)) / 2 ∨ μ = (-a - Real.sqrt (a ^ 2 + 4)) / 2) →
      ((1 : ℝ), μ, (0 : ℝ)) ≠ 0 ∧
        fderiv ℝ (solitonODE a) saddleNeg (1, μ, 0) = μ • ((1 : ℝ), μ, (0 : ℝ))) := by
  obtain ⟨hdP, hPn, hPp, hPiff, hPeig⟩ := fderiv_saddle_eigs a 1 (Or.inl rfl)
  obtain ⟨hdN, hNn, hNp, hNiff, hNeig⟩ := fderiv_saddle_eigs a (-1) (Or.inr rfl)
  simp only [mul_one, mul_neg_one] at hdP hPn hPp hPiff hPeig hdN hNn hNp hNiff hNeig
  exact ⟨hdP, hdN, hPn, hPp, hNn, hNp, hPiff, hNiff, hPeig, hNeig⟩

/-! ### 3. Unstable and Stable Sets and Constructive Separatrix Nonemptiness -/

/-- Unstable set `W^u(p₀)` on `invariantS`: `q ∈ S` with `(-∞, 0] ⊆ I` and `ψ(s) → p₀` (`-∞`). -/
def unstableSet (a : ℝ) (p₀ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q ∈ invariantS | ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀)}

/-- Stable set `W^s(p₀)` on `invariantS`: `q ∈ S` with `[0, +∞) ⊆ I` and `ψ(s) → p₀` (`+∞`). -/
def stableSet (a : ℝ) (p₀ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q ∈ invariantS | ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀)}

lemma unstableSet_def (a : ℝ) (p₀ : ℝ × ℝ × ℝ) : unstableSet a p₀ =
    {q ∈ invariantS | ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀)} := by rfl

lemma stableSet_def (a : ℝ) (p₀ : ℝ × ℝ × ℝ) : stableSet a p₀ =
    {q ∈ invariantS | ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀)} := by rfl

@[simp] theorem mem_unstableSet_iff {a : ℝ} {p₀ q : ℝ × ℝ × ℝ} : q ∈ unstableSet a p₀ ↔
    q ∈ invariantS ∧ ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀) := by rfl

@[simp] theorem mem_stableSet_iff {a : ℝ} {p₀ q : ℝ × ℝ × ℝ} : q ∈ stableSet a p₀ ↔
    q ∈ invariantS ∧ ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀) := by rfl

/-- Along a maximal solution `(I, ψ)` with `ψ 0 ∈ S`, `ψ 0 ∈ W^u(p₀)` iff `Iic 0 ⊆ I` and
`ψ → p₀` at `atBot`. -/
theorem IsMaximalSolitonODESol.mem_unstableSet_iff {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ × ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS) :
    ψ 0 ∈ unstableSet a p₀ ↔ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀) :=
  ⟨fun ⟨_, _, _, hφ, hφ0, hJ, ht⟩ ↦ let ⟨hEq, heq⟩ := hψ.domain_eq_and_eqOn hφ hφ0
    ⟨hEq ▸ hJ, ht.congr' (eventually_atBot.mpr ⟨0, fun _ hs ↦ heq (hEq ▸ hJ hs)⟩)⟩,
    fun ⟨hI, ht⟩ ↦ ⟨h0, I, ψ, hψ, rfl, hI, ht⟩⟩

/-- Along a maximal solution `(I, ψ)` with `ψ 0 ∈ S`, `ψ 0 ∈ W^s(p₀)` iff `Ici 0 ⊆ I` and
`ψ → p₀` at `atTop`. -/
theorem IsMaximalSolitonODESol.mem_stableSet_iff {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ × ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS) :
    ψ 0 ∈ stableSet a p₀ ↔ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀) :=
  ⟨fun ⟨_, _, _, hφ, hφ0, hJ, ht⟩ ↦ let ⟨hEq, heq⟩ := hψ.domain_eq_and_eqOn hφ hφ0
    ⟨hEq ▸ hJ, ht.congr' (eventually_atTop.mpr ⟨0, fun _ hs ↦ heq (hEq ▸ hJ hs)⟩)⟩,
    fun ⟨hI, ht⟩ ↦ ⟨h0, I, ψ, hψ, rfl, hI, ht⟩⟩

/-- `saddlePos` belongs to its own unstable set. -/
theorem saddlePos_mem_unstableSet (a : ℝ) : saddlePos ∈ unstableSet a saddlePos :=
  ⟨saddlePos_mem_invariantS, univ, _, isMaximalSolitonODESol_const_eta a 1,
    rfl, subset_univ _, tendsto_const_nhds⟩

/-- `saddlePos` belongs to its own stable set. -/
theorem saddlePos_mem_stableSet (a : ℝ) : saddlePos ∈ stableSet a saddlePos :=
  ⟨saddlePos_mem_invariantS, univ, _, isMaximalSolitonODESol_const_eta a 1,
    rfl, subset_univ _, tendsto_const_nhds⟩

/-- `saddleNeg` belongs to its own unstable set. -/
theorem saddleNeg_mem_unstableSet (a : ℝ) : saddleNeg ∈ unstableSet a saddleNeg :=
  ⟨saddleNeg_mem_invariantS, univ, _, isMaximalSolitonODESol_const_eta a (-1),
    rfl, subset_univ _, tendsto_const_nhds⟩

/-- `saddleNeg` belongs to its own stable set. -/
theorem saddleNeg_mem_stableSet (a : ℝ) : saddleNeg ∈ stableSet a saddleNeg :=
  ⟨saddleNeg_mem_invariantS, univ, _, isMaximalSolitonODESol_const_eta a (-1),
    rfl, subset_univ _, tendsto_const_nhds⟩

/-- Time-reversal duality between `unstableSet` and `stableSet`: `(α, τ, η) ↦ (α, -τ, -η)`. -/
theorem mem_unstableSet_iff_mem_stableSet_timeRev {a : ℝ} {p₀ q : ℝ × ℝ × ℝ} :
    q ∈ unstableSet a p₀ ↔ (q.1, -q.2.1, -q.2.2) ∈ stableSet a (p₀.1, -p₀.2.1, -p₀.2.2) := by
  let rev : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, -p.2.1, -p.2.2)
  have hrc : Continuous rev := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd).neg)
  have htrev : ∀ φ : ℝ → ℝ × ℝ × ℝ, solitonTimeRev φ = fun s ↦ rev (φ (-s)) :=
    fun _ ↦ funext fun _ ↦ by simp [rev]
  refine ⟨fun ⟨hqS, I, ψ, hψ, h0, hI, ht⟩ ↦ ⟨by simpa [rev, mem_invariantS_iff] using hqS,
      (Neg.neg) ⁻¹' I, solitonTimeRev ψ, hψ.timeRev, by simp [h0],
      fun _ hs ↦ hI (neg_nonpos.mpr hs),
      htrev ψ ▸ (hrc.continuousAt.tendsto.comp ht).comp tendsto_neg_atTop_atBot⟩,
    fun ⟨hqS, I, ψ, hψ, h0, hI, ht⟩ ↦ ⟨by simpa [rev, mem_invariantS_iff] using hqS,
      (Neg.neg) ⁻¹' I, solitonTimeRev ψ, hψ.timeRev, by simpa [rev] using congrArg rev h0,
      fun _ hs ↦ hI (neg_nonneg.mpr hs), by
        rw [htrev ψ, show p₀ = rev (p₀.1, -p₀.2.1, -p₀.2.2) from by simp [rev]]
        exact (hrc.continuousAt.tendsto.comp ht).comp tendsto_neg_atBot_atTop⟩⟩

private lemma solitonReflect_mem_set_iff {a : ℝ} {K : Set ℝ} {F : Filter ℝ} {p₀ q : ℝ × ℝ × ℝ} :
    (solitonReflect q ∈ invariantS ∧ ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol a ψ I ∧ ψ 0 = solitonReflect q ∧ K ⊆ I ∧
        Tendsto ψ F (𝓝 (solitonReflect p₀))) ↔
    (q ∈ invariantS ∧ ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol a ψ I ∧ ψ 0 = q ∧ K ⊆ I ∧ Tendsto ψ F (𝓝 p₀)) := by
  have hc : Continuous solitonReflect := (show solitonReflect = fun p : ℝ × ℝ × ℝ ↦
    (-p.1, -p.2.1, p.2.2) from funext solitonReflect_def) ▸ continuous_fst.neg.prodMk
      ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd))
  refine ⟨fun ⟨hqS, I, ψ, hψ, h0, hI, ht⟩ ↦ ⟨solitonReflect_mem_invariantS.mp hqS, I,
      fun s ↦ solitonReflect (ψ s), hψ.reflect, by simpa using congrArg solitonReflect h0, hI,
      solitonReflect_involutive p₀ ▸ hc.continuousAt.tendsto.comp ht⟩,
    fun ⟨hqS, I, ψ, hψ, h0, hI, ht⟩ ↦ ⟨solitonReflect_mem_invariantS.mpr hqS, I,
      fun s ↦ solitonReflect (ψ s), hψ.reflect, by simp [h0], hI, hc.continuousAt.tendsto.comp ht⟩⟩

/-- Spatial reflection invariance of `unstableSet` under `solitonReflect`. -/
theorem solitonReflect_mem_unstableSet_iff {a : ℝ} {p₀ q : ℝ × ℝ × ℝ} :
    solitonReflect q ∈ unstableSet a (solitonReflect p₀) ↔ q ∈ unstableSet a p₀ :=
  solitonReflect_mem_set_iff

/-- Spatial reflection invariance of `stableSet` under `solitonReflect`. -/
theorem solitonReflect_mem_stableSet_iff {a : ℝ} {p₀ q : ℝ × ℝ × ℝ} :
    solitonReflect q ∈ stableSet a (solitonReflect p₀) ↔ q ∈ stableSet a p₀ :=
  solitonReflect_mem_set_iff

/-! #### Stereographic Saddle Separatrix Construction -/

private def stereoDen (z : ℝ × ℝ) : ℝ := 1 - z.1 ^ 2 + z.2 ^ 2
private def stereoG (a : ℝ) (z : ℝ × ℝ) : ℝ := z.2 * (1 - z.1 ^ 2 + z.2 ^ 2 + 2 * a * z.1 * z.2)
private def stereoF (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * (1 - z.1 ^ 2 + z.2 ^ 2) + a * z.2 * (1 + z.1 ^ 2 + z.2 ^ 2)
private def stereoMap (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * z.1 / stereoDen z, 2 * z.2 / stereoDen z, (1 + z.1 ^ 2 - z.2 ^ 2) / stereoDen z)

private lemma hasDerivAt_stereoMap_solitonODE {a : ℝ} {u v : ℝ → ℝ} {s : ℝ}
    (hD : stereoDen (u s, v s) ≠ 0)
    (hu : HasDerivAt u (stereoG a (u s, v s) / stereoDen (u s, v s)) s)
    (hv : HasDerivAt v (stereoF a (u s, v s) / stereoDen (u s, v s)) s) :
    HasDerivAt (fun r ↦ stereoMap (u r, v r)) (solitonODE a (stereoMap (u s, v s))) s := by
  dsimp [stereoDen] at hD
  have hden : HasDerivAt (fun r ↦ stereoDen (u r, v r)) (2 * a * v s ^ 2) s :=
    (((hasDerivAt_const s (1 : ℝ)).fun_sub (hu.fun_pow 2)).fun_add (hv.fun_pow 2)).congr_deriv
      (by dsimp [stereoG, stereoF, stereoDen] at *; simp only [pow_one]; field_simp [hD]; ring)
  rw [hasDerivAt_prod3_iff]
  refine ⟨((hu.const_mul 2).div hden hD).congr_deriv (by
      simp only [solitonODE_fst, stereoMap, stereoDen, stereoG]; field_simp [hD]; ring),
    ((hv.const_mul 2).div hden hD).congr_deriv (by
      simp only [solitonODE_snd_fst, stereoMap, stereoDen, stereoF]; field_simp [hD]; ring),
    ((((hasDerivAt_const s (1 : ℝ)).fun_add (hu.fun_pow 2)).fun_sub (hv.fun_pow 2)).fun_div hden
      hD).congr_deriv (by
      simp only [solitonODE_snd_snd, stereoMap, stereoDen, stereoG, stereoF, zero_add]
      field_simp [hD]; ring)⟩

/-- Constructive nonemptiness of `W^s(p) \ {p}`: for every `a : ℝ`, there exists `q ∈ S \ {p}`
whose maximal trajectory exists on `[0, +∞)` and converges to `saddlePos` as `s → +∞`. -/
theorem stableSet_saddlePos_diff_nonempty (a : ℝ) :
    (stableSet a saddlePos \ {saddlePos}).Nonempty := by
  let m : ℝ := (a - Real.sqrt (a ^ 2 + 4)) / 2
  obtain ⟨hm_neg, hm_pos⟩ := saddle_root_signs a
  have hanF : AnalyticAt ℝ (stereoF a) (0, 0) :=
    (analyticAt_fst.mul ((analyticAt_const.sub (analyticAt_fst.pow 2)).add
      (analyticAt_snd.pow 2))).add ((analyticAt_const.mul analyticAt_snd).mul
      ((analyticAt_const.add (analyticAt_fst.pow 2)).add (analyticAt_snd.pow 2)))
  have hanG : AnalyticAt ℝ (stereoG a) (0, 0) := analyticAt_snd.mul (((analyticAt_const.sub
    (analyticAt_fst.pow 2)).add (analyticAt_snd.pow 2)).add
    ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd))
  let l1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  let l2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hG0 : HasFDerivAt (stereoG a)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) :=
    (l2.mul ((((hasFDerivAt_const 1 _).sub (l1.pow 2)).add (l2.pow 2)).add
      (((hasFDerivAt_const (2 * a) _).mul l1).mul l2))).congr_fderiv (by ext <;> simp)
  have hF0 : HasFDerivAt (stereoF a)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    ((l1.mul (((hasFDerivAt_const 1 _).sub (l1.pow 2)).add (l2.pow 2))).add
      (((hasFDerivAt_const a _).mul l2).mul
        (((hasFDerivAt_const 1 _).add (l1.pow 2)).add (l2.pow 2)))).congr_fderiv (by ext <;> simp)
  obtain ⟨y, hy, _⟩ := ODE.exists_unique_analyticAt_planarSaddle_separatrix (m := m) hanF hanG
    (by simp [stereoF]) (by simp [stereoG]) hG0 hF0
    (by have := (saddle_quad_roots_iff a m).mpr (Or.inr rfl); linarith)
    (by rw [zero_add, one_mul]; exact hm_neg.ne)
    (by rw [show a - 1 * m = (a + Real.sqrt (a ^ 2 + 4)) / 2 by dsimp [m]; ring, zero_add, one_mul]
        exact div_neg_of_pos_of_neg hm_pos hm_neg)
  let g : ℝ → ℝ := fun x ↦ stereoG a (x, y x) / stereoDen (x, y x)
  have hg0 : g 0 = 0 := by simp [g, stereoG, hy.eval]
  have hg_fd0 : HasFDerivAt g (m • ContinuousLinearMap.id ℝ ℝ) 0 := by
    have hy_d := hy.analyticAt.differentiableAt
    have hd_d : DifferentiableAt ℝ (fun x ↦ stereoDen (x, y x)) 0 :=
      ((differentiableAt_const _).sub (differentiableAt_id.pow 2)).add (hy_d.pow 2)
    have hk_d : DifferentiableAt ℝ (fun x ↦ 1 - x ^ 2 + y x ^ 2 + 2 * a * x * y x) 0 :=
      hd_d.add (((differentiableAt_const _).mul differentiableAt_id).mul hy_d)
    exact ((((hy_d.hasDerivAt.congr_deriv hy.deriv).mul
      (hk_d.div hd_d (by simp [stereoDen, hy.eval])).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp [g, stereoG, stereoDen, Pi.mul_apply, Pi.div_apply]; ring)).congr_deriv
      (by simp [stereoDen, hy.eval] : _ = m)).hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
  have hden_ev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < stereoDen (x, y x) :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).add (hy.analyticAt.continuousAt.pow 2)
      ).tendsto.eventually (lt_mem_nhds (by norm_num [stereoDen, hy.eval]))
  have hlip_ev : ∀ᶠ x in 𝓝 (0 : ℝ), |g x| ≤ 2 * (-m) * |x| :=
    (Asymptotics.isLittleO_iff.mp hg_fd0.isLittleO (neg_pos.mpr hm_neg)).mono fun x hx ↦ by
      simp only [hg0, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs] at hx
      have := abs_add_le (g x - m * x) (m * x)
      rw [sub_add_cancel, abs_mul, abs_of_neg hm_neg] at this; dsimp [m] at hx this ⊢; linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hy.analyticAt.eventually_analyticAt.and (hy.eventually_eq.and (hden_ev.and hlip_ev)))
  let hy_cd : ContDiffOn ℝ 1 y (ball 0 r) :=
    fun x hx ↦ ((hball x hx).1.contDiffAt (n := 1)).contDiffWithinAt
  have hg_cd : ContDiffOn ℝ 1 g (ball 0 r) :=
    (hy_cd.mul (((contDiffOn_const.sub (contDiffOn_id.pow 2)).add (hy_cd.pow 2)).add
      ((contDiffOn_const.mul contDiffOn_id).mul hy_cd))).div
      ((contDiffOn_const.sub (contDiffOn_id.pow 2)).add (hy_cd.pow 2))
      fun x hx ↦ ((hball x hx).2.2.1).ne'
  obtain ⟨δ, hδ, hexp⟩ := ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef
    isOpen_ball hg_cd (mem_ball_self hr) hg0 hg_fd0 (V := ⊤) isClosed_univ
    (fun _ _ ↦ Submodule.mem_top) (neg_pos.mpr hm_neg) (fun h _ ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs]; dsimp [m]; linarith [sq_nonneg h])
  let x₀ : ℝ := min (δ / 2) (r / 2); have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (half_pos hr)
  obtain ⟨γ_fwd, hγ0, hγ, _⟩ := hexp x₀ Submodule.mem_top (by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have hγ1_ne : γ_fwd 1 ≠ 0 := fun h01 ↦ by
    have hW_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ γ_fwd t ^ 2 * Real.exp (4 * (-m) * t))
        ((2 * γ_fwd t * g (γ_fwd t) + 4 * (-m) * γ_fwd t ^ 2) * Real.exp (4 * (-m) * t)) t :=
      fun t ht ↦ ((((hγ t ht.1).2.2.1.pow 2).mul
        ((hasDerivAt_id' t).const_mul (4 * (-m))).exp).congr_deriv (by norm_num; ring))
    have hW01 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hW_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hW_hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have htI := interior_subset ht; rw [(hW_hd t htI).deriv]
        have : |γ_fwd t * g (γ_fwd t)| ≤ 2 * (-m) * γ_fwd t ^ 2 := by
          rw [abs_mul, ← sq_abs (γ_fwd t)]
          nlinarith [abs_nonneg (γ_fwd t), (hball _ (hγ t htI.1).1).2.2.2]
        exact mul_nonneg (by linarith [neg_abs_le (γ_fwd t * g (γ_fwd t))]) (Real.exp_nonneg _))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only at hW01; simp [hγ0, h01] at hW01; nlinarith [hx₀_pos]
  let u : ℝ → ℝ := fun s ↦ γ_fwd (s + 1); let φ : ℝ → ℝ × ℝ × ℝ := fun s ↦ stereoMap (u s, y (u s))
  have hφ_sol : IsSolitonODESol a φ (Ioi (-1 : ℝ)) :=
    isSolitonODESol_mk isOpen_Ioi (convex_Ioi (-1)) (by norm_num) (fun s hs ↦ by
      have hs1 : s + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith [mem_Ioi.mp hs])
      obtain ⟨hy_an_s, hode_s, hden_s, _⟩ := hball (u s) (hγ (s + 1) hs1).1
      have hu_hd : HasDerivAt u (g (u s)) s := by
        simpa [u, Function.comp_def] using HasDerivAt.comp (h := fun x ↦ x + 1) s
          (hγ (s + 1) hs1).2.2.1 ((hasDerivAt_id' s).add_const 1)
      exact hasDerivAt_stereoMap_solitonODE hden_s.ne' hu_hd
        ((HasDerivAt.comp s hy_an_s.differentiableAt.hasDerivAt hu_hd).congr_deriv
          (by dsimp [g]; rw [mul_div_assoc', mul_comm, hode_s])))
  have hden0 := (hball (γ_fwd 1) (hγ 1 zero_le_one).1).2.2.1
  have hqS : φ 0 ∈ invariantS := by
    rw [mem_invariantS_iff]; dsimp [φ, u, stereoMap, stereoDen] at *
    rw [zero_add]; field_simp [hden0.ne']; ring
  obtain ⟨I, ψ, hψ0, hψ_max, _⟩ := exists_isMaximalSolitonODESol a (φ 0)
  obtain ⟨hJ_sub, hφψ⟩ := hψ_max.maximal hφ_sol hψ0.symm
  have hu_tend : Tendsto u atTop (𝓝 0) := squeeze_zero_norm'
    (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs; simpa [u, sub_zero,
      abs_of_pos hx₀_pos] using (hγ (s + 1) (mem_Ici.mpr (by linarith [mem_Ici.mp hs]))).2.2.2)
    (by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos (half_pos (neg_pos.mpr hm_neg))))
      ).const_mul x₀)
  have hφ_tend : Tendsto φ atTop (𝓝 saddlePos) := by
    have hv_tend : Tendsto (fun s ↦ y (u s)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hy.eval] using hy.analyticAt.continuousAt.tendsto.comp hu_tend
    have hd_tend : Tendsto (fun s ↦ stereoDen (u s, y (u s))) atTop (𝓝 1) := by
      simpa [stereoDen] using (tendsto_const_nhds.sub (hu_tend.pow 2)).add (hv_tend.pow 2)
    simpa [φ, stereoMap, saddlePos_def] using ((hu_tend.const_mul 2).div hd_tend one_ne_zero
      ).prodMk_nhds (((hv_tend.const_mul 2).div hd_tend one_ne_zero).prodMk_nhds
      (((tendsto_const_nhds (x := (1 : ℝ)).add (hu_tend.pow 2)).sub (hv_tend.pow 2)).div
        hd_tend one_ne_zero))
  refine ⟨φ 0, ⟨hqS, I, ψ, hψ_max, hψ0,
    fun _ hs ↦ hJ_sub (mem_Ioi.mpr (by linarith [mem_Ici.mp hs])),
    hφ_tend.congr' (eventually_atTop.mpr ⟨0, fun _ hs ↦ hφψ (mem_Ioi.mpr (by linarith))⟩)⟩,
    fun h ↦ hγ1_ne <| by
      have h1 := congrArg Prod.fst h; dsimp [φ, u] at h1; rw [zero_add, saddlePos_fst] at h1
      linarith [(div_eq_zero_iff.mp h1).resolve_right hden0.ne']⟩

private def negParamTimeRev (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((ψ (-s)).1, -(ψ (-s)).2.1, (ψ (-s)).2.2)

private lemma isMaximalSolitonODESol_negParamTimeRev {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol (-a) ψ I) :
    IsMaximalSolitonODESol a (negParamTimeRev ψ) ((Neg.neg) ⁻¹' I) := by
  have toSol : ∀ {b : ℝ} {φ : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ},
      IsSolitonODESol (-b) φ J → IsSolitonODESol b (negParamTimeRev φ) ((Neg.neg) ⁻¹' J) :=
    fun hφ ↦ isSolitonODESol_mk (hφ.isOpen.preimage continuous_neg) hφ.convex.neg
      (by simpa using hφ.zero_mem) fun s hs ↦ by
        have hneg := hasDerivAt_neg s; rw [hasDerivAt_prod3_iff]
        exact ⟨((hφ.hasDerivAt_alpha hs).comp s hneg).congr_deriv (by simp [negParamTimeRev]),
          (((hφ.hasDerivAt_tau hs).comp s hneg).neg).congr_deriv (by simp [negParamTimeRev]),
          ((hφ.hasDerivAt_eta hs).comp s hneg).congr_deriv (by simp [negParamTimeRev])⟩
  refine (isMaximalSolitonODESol_def _ _ _).mpr ⟨toSol hψ.sol, fun J φ hφ hφ0 ↦ ?_⟩
  let flip : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, -p.2.1, p.2.2)
  obtain ⟨hsub, heq⟩ := hψ.maximal (by simpa using toSol (b := -a) (by simpa using hφ))
    (by simpa [negParamTimeRev, flip] using congrArg flip hφ0)
  exact ⟨fun _ hs ↦ hsub (show - -_ ∈ J by simpa using hs), fun _ hs ↦ by
    simpa [negParamTimeRev, flip] using congrArg flip (heq (show - -_ ∈ J by simpa using hs))⟩

/-- Constructive nonemptiness of `W^u(p) \ {p}`. -/
theorem unstableSet_saddlePos_diff_nonempty (a : ℝ) :
    (unstableSet a saddlePos \ {saddlePos}).Nonempty := by
  obtain ⟨q', ⟨hq'S, I, φ, hφ, rfl, hI, htend⟩, hq'_ne⟩ := stableSet_saddlePos_diff_nonempty (-a)
  let flip : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, -p.2.1, p.2.2)
  have hc : Continuous flip := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd))
  exact ⟨flip (φ 0), ⟨by simpa [flip, mem_invariantS_iff] using hq'S, (Neg.neg) ⁻¹' I,
    negParamTimeRev φ, isMaximalSolitonODESol_negParamTimeRev hφ, by simp [negParamTimeRev, flip],
    fun _ hs ↦ hI (neg_nonneg.mpr hs),
    ((hc.continuousAt.tendsto.comp htend).comp tendsto_neg_atBot_atTop).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.mono_right (by simp [flip, saddlePos_def])⟩,
    fun h ↦ hq'_ne (by simpa [flip, saddlePos_def] using congrArg flip h)⟩

private lemma saddle_timeRev_diff_nonempty {S T : Set (ℝ × ℝ × ℝ)}
    (hiff : ∀ q, q ∈ S ↔ (q.1, -q.2.1, -q.2.2) ∈ T)
    (hne : (S \ {saddlePos}).Nonempty) : (T \ {saddleNeg}).Nonempty :=
  let ⟨q, hqS, hqne⟩ := hne
  ⟨(q.1, -q.2.1, -q.2.2), (hiff q).mp hqS, fun h ↦ hqne <| by
    have h' := mem_singleton_iff.mp h; simp only [saddleNeg_def, Prod.mk.injEq] at h'
    rw [saddlePos_def]; exact Prod.ext h'.1 (Prod.ext (by linarith) (by linarith))⟩

/-- Constructive nonemptiness of `W^s(-p) \ {-p}`. -/
theorem stableSet_saddleNeg_diff_nonempty (a : ℝ) :
    (stableSet a saddleNeg \ {saddleNeg}).Nonempty := saddle_timeRev_diff_nonempty (fun _ ↦ by
    rw [mem_unstableSet_iff_mem_stableSet_timeRev]; simp [saddlePos_def, saddleNeg_def])
    (unstableSet_saddlePos_diff_nonempty a)

/-- Constructive nonemptiness of `W^u(-p) \ {-p}`. -/
theorem unstableSet_saddleNeg_diff_nonempty (a : ℝ) :
    (unstableSet a saddleNeg \ {saddleNeg}).Nonempty := saddle_timeRev_diff_nonempty (fun _ ↦ by
    rw [mem_unstableSet_iff_mem_stableSet_timeRev]; simp [saddlePos_def, saddleNeg_def])
    (stableSet_saddlePos_diff_nonempty a)

/-! ### 4. Scalar Zero-Uniqueness and Lemma `ld2` -/

private lemma exists_radius_pos_sign_of_hasDerivAt_pos {f : ℝ → ℝ} {s₀ d : ℝ}
    (hf0 : f s₀ = 0) (hd : HasDerivAt f d s₀) (hd_pos : 0 < d) :
    ∃ r > 0, (∀ s ∈ Ioo (s₀ - r) s₀, f s < 0) ∧ (∀ s ∈ Ioo s₀ (s₀ + r), 0 < f s) := by
  obtain ⟨hL, hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  obtain ⟨rL, hrL, hmemL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hL (Ioi_mem_nhds hd_pos))
  obtain ⟨rR, hrR, hmemR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hR (Ioi_mem_nhds hd_pos))
  refine ⟨min (s₀ - rL) (rR - s₀), lt_min (sub_pos.mpr hrL) (sub_pos.mpr hrR),
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h1 : 0 < f s / (s - s₀) := by
      simpa [slope_def_field, hf0] using
        hmemL ⟨by linarith [hs.1, min_le_left (s₀ - rL) (rR - s₀)], hs.2⟩
    simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hs.2.ne)] using
      mul_neg_of_pos_of_neg h1 (sub_neg.mpr hs.2)
  · have h1 : 0 < f s / (s - s₀) := by
      simpa [slope_def_field, hf0] using
        hmemR ⟨hs.1, by linarith [hs.2, min_le_right (s₀ - rL) (rR - s₀)]⟩
    simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hs.1.ne')] using mul_pos h1 (sub_pos.mpr hs.1)

private lemma not_left_neg_of_pos_Ico {f : ℝ → ℝ} {t₀ sstar r : ℝ} (ht : t₀ < sstar)
    (hr : 0 < r) (hp : ∀ u ∈ Ico t₀ sstar, 0 < f u)
    (hn : ∀ u ∈ Ioo (sstar - r) sstar, f u < 0) : False := by
  let d : ℝ := min (r / 2) ((sstar - t₀) / 2); have : 0 < d := lt_min (half_pos hr) (by linarith)
  linarith [hp (sstar - d) ⟨by linarith [min_le_right (r / 2) ((sstar - t₀) / 2)], by linarith⟩,
    hn (sstar - d) ⟨by linarith [min_le_left (r / 2) ((sstar - t₀) / 2)], by linarith⟩]

private lemma first_nonpos_from_zero_hasDerivAt_pos {J : Set ℝ} (hJc : Convex ℝ J)
    {f : ℝ → ℝ} {s₀ s₂ d : ℝ} (hs₀ : s₀ ∈ J) (hs₂ : s₂ ∈ J) (hlt : s₀ < s₂) (hf0 : f s₀ = 0)
    (hd : HasDerivAt f d s₀) (hd_pos : 0 < d) (hft₂ : f s₂ ≤ 0)
    (hcont : ∀ u ∈ J, ContinuousAt f u) :
    ∃ t₀ sstar, s₀ < t₀ ∧ t₀ < sstar ∧ sstar ≤ s₂ ∧ Icc s₀ sstar ⊆ J ∧
      (∀ u ∈ Ioo s₀ sstar, 0 < f u) ∧ f sstar = 0 ∧ (∀ u ∈ Ico t₀ sstar, 0 < f u) := by
  obtain ⟨r₀, hr₀, _, hpos₀⟩ := exists_radius_pos_sign_of_hasDerivAt_pos hf0 hd hd_pos
  let t₀ : ℝ := s₀ + min (r₀ / 2) ((s₂ - s₀) / 2)
  have ht₀_gt : s₀ < t₀ := lt_add_of_pos_right s₀ (lt_min (half_pos hr₀) (by linarith))
  have ht₀_lt : t₀ < s₂ := by dsimp [t₀]; linarith [min_le_right (r₀ / 2) ((s₂ - s₀) / 2)]
  have ht₀_r : t₀ < s₀ + r₀ := by
    dsimp [t₀]; linarith [min_le_left (r₀ / 2) ((s₂ - s₀) / 2), half_lt_self hr₀]
  have hsub : Icc t₀ s₂ ⊆ J :=
    hJc.ordConnected.out (hJc.ordConnected.out hs₀ hs₂ ⟨ht₀_gt.le, ht₀_lt.le⟩) hs₂
  let sstar : ℝ := sInf {u ∈ Icc t₀ s₂ | f u ≤ 0}
  have hs_m : sstar ∈ {u ∈ Icc t₀ s₂ | f u ≤ 0} :=
    (ContinuousOn.preimage_isClosed_of_isClosed (fun u hu ↦ (hcont u (hsub hu)).continuousWithinAt)
      isClosed_Icc isClosed_Iic).csInf_mem ⟨s₂, ⟨ht₀_lt.le, le_rfl⟩, hft₂⟩ ⟨t₀, fun _ h ↦ h.1.1⟩
  have ht₀_s : t₀ < sstar :=
    lt_of_le_of_ne hs_m.1.1 fun h ↦ by linarith [hs_m.2, h ▸ hpos₀ t₀ ⟨ht₀_gt, ht₀_r⟩]
  have hpos_t : ∀ u ∈ Ico t₀ sstar, 0 < f u := fun u hu ↦ by_contra fun hle ↦ (not_le_of_gt hu.2)
    (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hs_m.1.2⟩, not_lt.mp hle⟩)
  have hfs : f sstar = 0 := le_antisymm hs_m.2 <| by_contra fun hneg ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hcont sstar (hsub hs_m.1)).eventually (gt_mem_nhds (not_le.mp hneg)))
    exact not_left_neg_of_pos_Ico ht₀_s hδ hpos_t fun w hw ↦
      hb w (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith [hw.2])]; linarith [hw.1])
  exact ⟨t₀, sstar, ht₀_gt, ht₀_s, hs_m.1.2, hJc.ordConnected.out hs₀ (hsub hs_m.1),
    fun u hu ↦ (lt_or_ge u t₀).elim (fun h ↦ hpos₀ u ⟨hu.1, h.trans ht₀_r⟩)
      (fun h ↦ hpos_t u ⟨h, hu.2⟩), hfs, hpos_t⟩

private lemma subsingleton_zeros_of_hasDerivAt_pos {J : Set ℝ} (hJ_conv : Convex ℝ J)
    {f f' : ℝ → ℝ} (hf : ∀ s ∈ J, HasDerivAt f (f' s) s) (hpos : ∀ s ∈ J, f s = 0 → 0 < f' s) :
    {s ∈ J | f s = 0}.Subsingleton := by
  have hlt : ∀ {s₁ s₂ : ℝ}, s₁ ∈ J → f s₁ = 0 → s₂ ∈ J → f s₂ = 0 → s₁ < s₂ → False :=
    fun {s₁ s₂} hs₁ hf₁ hs₂ hf₂ h12 ↦ by
      obtain ⟨_, sstar, hs₁_lt, ht₀_lt, _, hsub, _, hfsstar, hpos_t⟩ :=
        first_nonpos_from_zero_hasDerivAt_pos hJ_conv hs₁ hs₂ h12 hf₁ (hf _ hs₁) (hpos _ hs₁ hf₁)
          hf₂.le fun u hu ↦ (hf u hu).continuousAt
      have hsJ : sstar ∈ J := hsub ⟨(hs₁_lt.trans ht₀_lt).le, le_rfl⟩
      obtain ⟨r₂, hr₂, hneg₂, _⟩ :=
        exists_radius_pos_sign_of_hasDerivAt_pos hfsstar (hf sstar hsJ) (hpos sstar hsJ hfsstar)
      exact not_left_neg_of_pos_Ico ht₀_lt hr₂ hpos_t hneg₂
  intro s₁ hs₁ s₂ hs₂; rcases lt_trichotomy s₁ s₂ with h | rfl | h <;>
    [exact (hlt hs₁.1 hs₁.2 hs₂.1 hs₂.2 h).elim; rfl; exact (hlt hs₂.1 hs₂.2 hs₁.1 hs₁.2 h).elim]

private lemma subsingleton_zeros_of_hasDerivAt_neg {J : Set ℝ} (hJ_conv : Convex ℝ J)
    {f f' : ℝ → ℝ} (hf : ∀ s ∈ J, HasDerivAt f (f' s) s) (hneg : ∀ s ∈ J, f s = 0 → f' s < 0) :
    {s ∈ J | f s = 0}.Subsingleton :=
  let h := subsingleton_zeros_of_hasDerivAt_pos hJ_conv (fun s hs ↦ (hf s hs).neg)
    fun s hs h0 ↦ neg_pos.mpr (hneg s hs (neg_eq_zero.mp h0))
  fun _ hs₁ _ hs₂ ↦ h ⟨hs₁.1, neg_eq_zero.mpr hs₁.2⟩ ⟨hs₂.1, neg_eq_zero.mpr hs₂.2⟩

private lemma nonvanishing_sign_split_on_convex {J : Set ℝ} (hJ_conv : Convex ℝ J) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f J) (hne : ∀ s ∈ J, f s ≠ 0) :
    (∀ s ∈ J, 0 < f s) ∨ (∀ s ∈ J, f s < 0) := by
  by_contra hnot; push Not at hnot; obtain ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩ := hnot
  obtain ⟨c, hcJ, hfc⟩ := hJ_conv.isPreconnected.intermediate_value hs₁ hs₂ hf_cont
    ⟨(lt_of_le_of_ne h1 (hne s₁ hs₁)).le, (lt_of_le_of_ne h2 (hne s₂ hs₂).symm).le⟩
  exact hne c hcJ hfc

private lemma alpha_ne_zero_of_tau_eq_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0) :
    (ψ s₀).1 ≠ 0 := fun hα0 ↦ by
  have hshift := hψ.shift hs₀
  have heq := (isSolitonODESol_const_eta a (ψ s₀).2.2 hshift.isOpen hshift.convex
    hshift.zero_mem).eqOn_of_eq_zero hshift
    (by rw [zero_add]; exact Prod.ext hα0 (Prod.ext hτ0 rfl))
  exact hnt ((isTrivialSolitonODESol_def ψ I).mpr ⟨0, fun s hs ↦ by
    simpa using congrArg (·.2.1) (heq (show (s - s₀) + s₀ ∈ I by simpa using hs))⟩)

private lemma tau_pos_right_of_tau_zero_alpha_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hτ0 : (ψ s₀).2.1 = 0) (hα_pos : 0 < (ψ s₀).1) {s : ℝ} (hs : s ∈ I) (hs_gt : s₀ < s) :
    0 < (ψ s).2.1 := by
  by_contra hle; push Not at hle
  obtain ⟨_, sstar, hs₀_lt, ht₀_lt, _, hsub_star, hpos_Ioo, hτ_star, hpos_t⟩ :=
    first_nonpos_from_zero_hasDerivAt_pos hψ.convex hs₀ hs hs_gt hτ0
      (by simpa [hτ0] using hψ.hasDerivAt_tau hs₀) hα_pos hle
      fun u hu ↦ (hψ.hasDerivAt_tau hu).continuousAt
  have hsle : s₀ ≤ sstar := (hs₀_lt.trans ht₀_lt).le
  have hα_mono := monotoneOn_of_deriv_nonneg (convex_Icc s₀ sstar)
    (fun u hu ↦ (hψ.hasDerivAt_alpha (hsub_star hu)).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hψ.hasDerivAt_alpha
      (hsub_star (interior_subset hu))).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ((hψ.hasDerivAt_alpha (hsub_star (interior_subset hu))).deriv).symm ▸
      (hpos_Ioo u ((interior_Icc (a := s₀) (b := sstar)) ▸ hu)).le
  obtain ⟨r₁, hr₁, hneg₁, _⟩ := exists_radius_pos_sign_of_hasDerivAt_pos hτ_star
    (by simpa [hτ_star] using hψ.hasDerivAt_tau (hsub_star ⟨hsle, le_rfl⟩))
    (lt_of_lt_of_le hα_pos (hα_mono ⟨le_rfl, hsle⟩ ⟨hsle, le_rfl⟩ hsle))
  exact not_left_neg_of_pos_Ico ht₀_lt hr₁ hpos_t hneg₁

private lemma tau_sign_of_tau_zero_alpha_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hτ0 : (ψ s₀).2.1 = 0) (hα_pos : 0 < (ψ s₀).1) :
    (∀ s ∈ I, s < s₀ → (ψ s).2.1 < 0) ∧ (∀ s ∈ I, s₀ < s → 0 < (ψ s).2.1) :=
  ⟨fun s hs hlt ↦ by
    have h := tau_pos_right_of_tau_zero_alpha_pos hψ.timeRev (s₀ := -s₀) (by simpa using hs₀)
      (by simp [hτ0]) (by simpa using hα_pos) (s := -s) (by simpa using hs) (neg_lt_neg hlt)
    simp only [solitonTimeRev_apply, neg_neg] at h; linarith,
    fun s hs hgt ↦ tau_pos_right_of_tau_zero_alpha_pos hψ hs₀ hτ0 hα_pos hs hgt⟩

private lemma alpha_strictMonoOn_inter {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I K : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hKc : Convex ℝ K)
    (h : ∀ s ∈ I ∩ interior K, 0 < (ψ s).2.1) : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ K) :=
  strictMonoOn_of_deriv_pos (hψ.convex.inter hKc)
    (fun s hs ↦ (hψ.hasDerivAt_alpha hs.1).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_inter, hψ.isOpen.interior_eq] at hs
      exact (hψ.hasDerivAt_alpha hs.1).deriv.symm ▸ h s hs

private lemma alpha_strictAntiOn_inter {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I K : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hKc : Convex ℝ K)
    (h : ∀ s ∈ I ∩ interior K, (ψ s).2.1 < 0) : StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ K) :=
  strictAntiOn_of_deriv_neg (hψ.convex.inter hKc)
    (fun s hs ↦ (hψ.hasDerivAt_alpha hs.1).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_inter, hψ.isOpen.interior_eq] at hs
      exact (hψ.hasDerivAt_alpha hs.1).deriv.symm ▸ h s hs

private lemma strict_min_of_tau_zero_alpha_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : (ψ s₀).2.1 = 0)
    (hα_pos : 0 < (ψ s₀).1) : ∀ s ∈ I, s ≠ s₀ → (ψ s₀).1 < (ψ s).1 := by
  obtain ⟨hL, hR⟩ := tau_sign_of_tau_zero_alpha_pos hψ hs₀ hcrit hα_pos
  intro s hs hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (alpha_strictAntiOn_inter hψ (convex_Iic s₀) fun u ⟨h1, h2⟩ ↦
      hL u h1 (by rwa [interior_Iic] at h2)) ⟨hs, hlt.le⟩ ⟨hs₀, le_rfl⟩ hlt
  · exact (alpha_strictMonoOn_inter hψ (convex_Ici s₀) fun u ⟨h1, h2⟩ ↦
      hR u h1 (by rwa [interior_Ici] at h2)) ⟨hs₀, le_rfl⟩ ⟨hs, hgt.le⟩ hgt

/-- Global extremum characterization at a critical point of `α(s)` (Lemma `ld2`). -/
theorem lemma_ld2_alpha_crit {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : (ψ s₀).2.1 = 0) :
    (ψ s₀).1 ≠ 0 ∧
      (((∀ s ∈ I, (ψ s₀).1 ≤ (ψ s).1) ↔ 0 < (ψ s₀).1) ∧
        (0 < (ψ s₀).1 → ∀ s ∈ I, s ≠ s₀ → (ψ s₀).1 < (ψ s).1)) ∧
      (((∀ s ∈ I, (ψ s).1 ≤ (ψ s₀).1) ↔ (ψ s₀).1 < 0) ∧
        ((ψ s₀).1 < 0 → ∀ s ∈ I, s ≠ s₀ → (ψ s).1 < (ψ s₀).1)) := by
  have hα_ne := alpha_ne_zero_of_tau_eq_zero hψ.sol hnt hs₀ hcrit
  have hsmin := strict_min_of_tau_zero_alpha_pos hψ.sol hs₀ hcrit
  have hsmax : (ψ s₀).1 < 0 → ∀ s ∈ I, s ≠ s₀ → (ψ s).1 < (ψ s₀).1 := fun hn s hs hne ↦ by
    simpa [solitonReflect_apply] using
      strict_min_of_tau_zero_alpha_pos hψ.sol.reflect hs₀ (by simp [hcrit]) (by simp [hn]) s hs hne
  obtain ⟨s₁, hs₁, hs₁_gt⟩ := open_right_step hψ.sol.isOpen hs₀
  refine ⟨hα_ne, ⟨⟨fun hmin ↦ (lt_or_gt_of_ne hα_ne).elim
      (fun hn ↦ by linarith [hmin s₁ hs₁, hsmax hn s₁ hs₁ hs₁_gt.ne']) id,
    fun hp s hs ↦ (eq_or_ne s s₀).elim (· ▸ le_rfl) fun h ↦ (hsmin hp s hs h).le⟩, hsmin⟩,
    ⟨⟨fun hmax ↦ (lt_or_gt_of_ne hα_ne).elim id
      (fun hp ↦ by linarith [hmax s₁ hs₁, hsmin hp s₁ hs₁ hs₁_gt.ne']),
    fun hn s hs ↦ (eq_or_ne s s₀).elim (· ▸ le_rfl) fun h ↦ (hsmax hn s hs h).le⟩, hsmax⟩⟩

private lemma alpha_split_pair {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (sbar : ℝ)
    (hL : (∀ s ∈ I ∩ Iio sbar, 0 < (ψ s).2.1) ∨ (∀ s ∈ I ∩ Iio sbar, (ψ s).2.1 < 0))
    (hR : (∀ s ∈ I ∩ Ioi sbar, 0 < (ψ s).2.1) ∨ (∀ s ∈ I ∩ Ioi sbar, (ψ s).2.1 < 0)) :
    (((∀ s ∈ I ∩ Iio sbar, 0 < (ψ s).2.1) ∧ StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Iic sbar)) ∨
      ((∀ s ∈ I ∩ Iio sbar, (ψ s).2.1 < 0) ∧ StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Iic sbar))) ∧
    (((∀ s ∈ I ∩ Ioi sbar, 0 < (ψ s).2.1) ∧ StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar)) ∨
      ((∀ s ∈ I ∩ Ioi sbar, (ψ s).2.1 < 0) ∧ StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar))) :=
  let cL := convex_Iic sbar; let cR := convex_Ici sbar
  ⟨hL.imp (fun h ↦ ⟨h, alpha_strictMonoOn_inter hψ cL fun _ u ↦ h _ ⟨u.1, by simpa using u.2⟩⟩)
    (fun h ↦ ⟨h, alpha_strictAntiOn_inter hψ cL fun _ u ↦ h _ ⟨u.1, by simpa using u.2⟩⟩),
   hR.imp (fun h ↦ ⟨h, alpha_strictMonoOn_inter hψ cR fun _ u ↦ h _ ⟨u.1, by simpa using u.2⟩⟩)
    (fun h ↦ ⟨h, alpha_strictAntiOn_inter hψ cR fun _ u ↦ h _ ⟨u.1, by simpa using u.2⟩⟩)⟩

/-- Monotonicity decomposition of `α(s)` on `I` (Lemma `ld2`). -/
theorem lemma_ld2_monotone_split {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) :
    ∃ sbar ∈ I,
      (((∀ s ∈ I ∩ Iio sbar, 0 < (ψ s).2.1) ∧ StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Iic sbar)) ∨
        ((∀ s ∈ I ∩ Iio sbar, (ψ s).2.1 < 0) ∧ StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Iic sbar))) ∧
      (((∀ s ∈ I ∩ Ioi sbar, 0 < (ψ s).2.1) ∧ StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar)) ∨
        ((∀ s ∈ I ∩ Ioi sbar, (ψ s).2.1 < 0) ∧ StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar))) := by
  by_cases hex : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0
  · obtain ⟨s₀, hs₀, hcrit⟩ := hex
    rcases lt_or_gt_of_ne (alpha_ne_zero_of_tau_eq_zero hψ.sol hnt hs₀ hcrit) with hneg | hpos
    · obtain ⟨hL, hR⟩ :=
        tau_sign_of_tau_zero_alpha_pos hψ.sol.reflect hs₀ (by simp [hcrit]) (by simp [hneg])
      exact ⟨s₀, hs₀, alpha_split_pair hψ.sol s₀
        (Or.inl fun s h ↦ by simpa [solitonReflect_apply] using hL s h.1 h.2)
        (Or.inr fun s h ↦ by simpa [solitonReflect_apply] using hR s h.1 h.2)⟩
    · obtain ⟨hL, hR⟩ := tau_sign_of_tau_zero_alpha_pos hψ.sol hs₀ hcrit hpos
      exact ⟨s₀, hs₀, alpha_split_pair hψ.sol s₀
        (Or.inr fun s h ↦ hL s h.1 h.2) (Or.inl fun s h ↦ hR s h.1 h.2)⟩
  · push Not at hex; exact (nonvanishing_sign_split_on_convex hψ.sol.convex
      (fun s hs ↦ (hψ.sol.hasDerivAt_tau hs).continuousAt.continuousWithinAt) hex).elim
      (fun hp ↦ ⟨0, hψ.sol.zero_mem,
        alpha_split_pair hψ.sol 0 (Or.inl fun _ h ↦ hp _ h.1) (Or.inl fun _ h ↦ hp _ h.1)⟩)
      fun hn ↦ ⟨0, hψ.sol.zero_mem,
        alpha_split_pair hψ.sol 0 (Or.inr fun _ h ↦ hn _ h.1) (Or.inr fun _ h ↦ hn _ h.1)⟩

private lemma not_isTrivial_of_tendsto_saddle_atTop {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS) {p₀ : ℝ × ℝ × ℝ}
    (hp₀ : p₀ = saddlePos ∨ p₀ = saddleNeg) (hne : ψ 0 ≠ p₀)
    (htend : Tendsto ψ atTop (𝓝 p₀)) : ¬ IsTrivialSolitonODESol ψ I := fun htriv ↦ by
  obtain ⟨b, hb⟩ := (isTrivialSolitonODESol_def ψ I).mp htriv
  obtain ⟨_, _, (⟨rfl, hpos | hneg⟩ | ⟨hb_pm, _, hlin⟩)⟩ :=
    (lemma_l1_trivial_iff ha hψ (Or.inr h0)).mp hb
  · rcases hp₀ with rfl | rfl <;> [exact hne (hpos 0); exact saddlePos_ne_saddleNeg
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun s ↦ (hpos s).symm) htend)]
  · rcases hp₀ with rfl | rfl <;> [exact saddlePos_ne_saddleNeg.symm (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun s ↦ (hneg s).symm) htend); exact hne (hneg 0)]
  · have hτ1 : Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) := by
      rcases hp₀ with rfl | rfl <;> simpa [Function.comp_def] using
        ((continuous_fst.comp continuous_snd).tendsto _).comp htend
    have hb0 := tendsto_nhds_unique ((tendsto_const_nhds (x := b)).congr fun s ↦
      (congrArg (·.2.1) (hlin s)).symm) hτ1
    rcases hb_pm with rfl | rfl <;> norm_num at hb0

private lemma no_tau_zero_of_stable {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ = saddlePos ∨ p₀ = saddleNeg)
    (hs : ψ 0 ∈ stableSet a p₀) (hne : ψ 0 ≠ p₀) : ∀ s ∈ I, (ψ s).2.1 ≠ 0 := fun s₀ hs₀ hτ0 ↦ by
  obtain ⟨hI, htend⟩ := (hψ.mem_stableSet_iff hs.1).mp hs
  have hnt := not_isTrivial_of_tendsto_saddle_atTop ha hψ hs.1 hp₀ hne htend
  obtain ⟨hα_ne, ⟨hmin, _⟩, ⟨hmax, _⟩⟩ := lemma_ld2_alpha_crit hψ hnt hs₀ hτ0
  have h0p : p₀.1 = 0 := by rcases hp₀ with rfl | rfl <;> rfl
  have hα_lim := h0p ▸ (continuous_fst.tendsto p₀).comp htend
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · linarith [le_of_tendsto hα_lim (eventually_atTop.mpr ⟨0, fun _ h ↦ hmax.mpr hneg _ (hI h)⟩)]
  · linarith [ge_of_tendsto hα_lim (eventually_atTop.mpr ⟨0, fun _ h ↦ hmin.mpr hpos _ (hI h)⟩)]

/-- Along any maximal trajectory starting on `(W^u(±p) ∪ W^s(±p)) \ {±p}` with `a > 0`, neither
`α(s)` nor `η(s)` has any critical point on `I`. -/
theorem alpha_eta_no_crit_of_mem_separatrix {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (hsep : (ψ 0 ∈ (unstableSet a saddlePos ∪ stableSet a saddlePos) \ {saddlePos}) ∨
      (ψ 0 ∈ (unstableSet a saddleNeg ∪ stableSet a saddleNeg) \ {saddleNeg})) :
    ∀ s ∈ I, deriv (fun r ↦ (ψ r).1) s ≠ 0 ∧ deriv (fun r ↦ (ψ r).2.2) s ≠ 0 := by
  let rev : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, -p.2.1, -p.2.2)
  have tau_ne : ∀ {p₀ : ℝ × ℝ × ℝ}, (p₀ = saddlePos ∨ p₀ = saddleNeg) →
      ψ 0 ∈ unstableSet a p₀ ∪ stableSet a p₀ → ψ 0 ≠ p₀ → ∀ s ∈ I, (ψ s).2.1 ≠ 0 :=
    fun {p₀} hp₀ hmem hne s hs ↦ hmem.elim (fun hu ↦ by
      have hp' : rev p₀ = saddlePos ∨ rev p₀ = saddleNeg := by
        rcases hp₀ with rfl | rfl <;> [right; left] <;> simp [rev, saddlePos_def, saddleNeg_def]
      simpa [solitonTimeRev_apply] using no_tau_zero_of_stable ha hψ.timeRev hp'
        (by simpa [rev, solitonTimeRev_apply] using mem_unstableSet_iff_mem_stableSet_timeRev.mp hu)
        (fun h ↦ hne <| by simpa [rev, solitonTimeRev_apply] using congrArg rev h)
        (-s) (by simpa using hs)) (no_tau_zero_of_stable ha hψ hp₀ · hne s hs)
  have hτ_ne := hsep.elim
    (fun h ↦ tau_ne (Or.inl rfl) h.1 h.2) (fun h ↦ tau_ne (Or.inr rfl) h.1 h.2)
  intro s₀ hs₀; exact ⟨(hψ.sol.hasDerivAt_alpha hs₀).deriv.symm ▸ hτ_ne s₀ hs₀,
    (hψ.sol.hasDerivAt_eta hs₀).deriv.symm ▸
      mul_ne_zero (neg_ne_zero.mpr ha.ne') (pow_ne_zero 2 (hτ_ne s₀ hs₀))⟩

/-! ### 5. Divergence of `|α|` Away from Saddle Separatrices (Lemma `ld4` & Erratum) -/

private lemma memS_eq {p : ℝ × ℝ × ℝ} (h : p ∈ invariantS) :
    -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := by rw [mem_invariantS_iff] at h; exact h

private lemma exists_tendsto_atTop_of_mono_bdd {f : ℝ → ℝ} {T₀ M : ℝ}
    (hmono : MonotoneOn f (Ici T₀)) (hbd : ∀ t ≥ T₀, f t ≤ M) : ∃ L : ℝ, Tendsto f atTop (𝓝 L) :=
  ⟨_, (tendsto_atTop_ciSup (fun _ _ hxy ↦ hmono (le_max_right _ _) (le_max_right _ _)
      (max_le_max_right T₀ hxy)) ⟨M, by rintro _ ⟨t, rfl⟩; exact hbd _ (le_max_right t T₀)⟩).congr'
    ((eventually_ge_atTop T₀).mono fun _ ht ↦ by rw [max_eq_left ht])⟩

private lemma exists_tendsto_atTop_of_anti_bdd {f : ℝ → ℝ} {T₀ M : ℝ}
    (hanti : AntitoneOn f (Ici T₀)) (hbd : ∀ t ≥ T₀, M ≤ f t) : ∃ L : ℝ, Tendsto f atTop (𝓝 L) :=
  let ⟨L, hL⟩ := exists_tendsto_atTop_of_mono_bdd (f := fun x ↦ -f x) (T₀ := T₀) (M := -M)
    (fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy)) (fun t ht ↦ neg_le_neg (hbd t ht))
  ⟨-L, by simpa using hL.neg⟩

private lemma norm_le_of_mem_invariantS_alpha_le {p : ℝ × ℝ × ℝ} (hp : p ∈ invariantS)
    {M : ℝ} (hM : 0 ≤ M) (hα : |p.1| ≤ M) : ‖p‖ ≤ max M (Real.sqrt (1 + M ^ 2)) := by
  have hpS := memS_eq hp
  have hαsq : p.1 ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hα)
  have hb : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 + p.1 ^ 2 → |x| ≤ Real.sqrt (1 + M ^ 2) := fun x y _ ↦
    Real.sqrt_sq_eq_abs x ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  rw [Prod.norm_def, Prod.norm_def]; simp only [Real.norm_eq_abs]
  exact max_le (hα.trans (le_max_left _ _)) (max_le ((hb p.2.1 p.2.2 (by linarith)).trans
    (le_max_right _ _)) ((hb p.2.2 p.2.1 (by linarith)).trans (le_max_right _ _)))

private lemma tendsto_abs_alpha_right_of_unbdd_mono {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hmono : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar))
    (hunb : ∀ B : ℝ, ∃ s ∈ I ∩ Ici sbar, B < |(ψ s).1|) :
    Tendsto (fun s ↦ |(ψ s).1|) (spacelikeRightFilter I) atTop := by
  rw [Filter.tendsto_atTop]; intro C; obtain ⟨s₁, hs₁, hgt⟩ := hunb (max C |(ψ sbar).1|)
  have hα_pos : max C |(ψ sbar).1| < (ψ s₁).1 := by
    have := hmono.monotoneOn ⟨hsbar, le_rfl⟩ hs₁ hs₁.2
    rcases le_or_gt 0 (ψ s₁).1 with h01 | h01
    · rwa [abs_of_nonneg h01] at hgt
    · rw [abs_of_neg h01] at hgt; linarith [neg_abs_le (ψ sbar).1, le_max_right C |(ψ sbar).1|]
  filter_upwards [inter_Ici_mem_spacelikeRightFilter hψ hs₁.1] with s hs
  exact (le_max_left C _).trans (hα_pos.le.trans
    ((hmono.monotoneOn hs₁ ⟨hs.1, hs₁.2.trans hs.2⟩ hs.2).trans (le_abs_self _)))

/-- Repaired right-endpoint divergence of `|α(s)|` (Lemma `ld4`). -/
theorem lemma_ld4_alpha_right {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (h0 : ψ 0 ∈ invariantS \ (stableSet a saddlePos ∪ stableSet a saddleNeg))
    (hnt : ¬ IsTrivialSolitonODESol ψ I) :
    Tendsto (fun s ↦ |(ψ s).1|) (spacelikeRightFilter I) atTop := by
  obtain ⟨sbar, hsbar, _, hright⟩ := lemma_ld2_monotone_split hψ hnt
  by_cases hbd_tail : ∃ B : ℝ, ∀ s ∈ I ∩ Ici sbar, |(ψ s).1| ≤ B
  · exfalso; obtain ⟨B, hB⟩ := hbd_tail
    obtain ⟨sm, _, hsm⟩ := isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩
      (continuous_abs.comp_continuousOn (continuous_fst.comp_continuousOn
        (hψ.sol.continuousOn.mono (hψ.sol.ordConnected.uIcc_subset hψ.sol.zero_mem hsbar))))
    let M : ℝ := max (max B |(ψ sm).1|) 0; let R : ℝ := max M (Real.sqrt (1 + M ^ 2))
    have hα_bd : ∀ s ∈ I, 0 ≤ s → |(ψ s).1| ≤ M := fun s hs hs0 ↦ (le_or_gt s sbar).elim
      (fun hle ↦ (hsm (mem_uIcc_of_le hs0 hle)).trans ((le_max_right _ _).trans (le_max_left _ 0)))
      fun hgt ↦ (hB s ⟨hs, hgt.le⟩).trans ((le_max_left _ _).trans (le_max_left _ 0))
    have hnorm_bd : ∀ s ∈ I, 0 ≤ s → ‖ψ s‖ ≤ R := fun s hs hs0 ↦
      norm_le_of_mem_invariantS_alpha_le (hψ.sol.mem_invariantS_of_zero h0.1 hs)
        (le_max_right _ _) (hα_bd s hs hs0)
    have hIci :=
      hψ.sol.Ici_zero_subset_of_not_bddAbove (hψ.not_bddAbove_of_bounded_Ici ⟨R, hnorm_bd⟩)
    let T₀ : ℝ := max sbar 0
    have hT₀0 : 0 ≤ T₀ := le_max_right _ _; have hT₀s : sbar ≤ T₀ := le_max_left _ _
    have hsub : ∀ {t : ℝ}, T₀ ≤ t → t ∈ I ∩ Ici sbar :=
      fun ht ↦ ⟨hIci (hT₀0.trans ht), hT₀s.trans ht⟩
    obtain ⟨α_lim, hα_lim⟩ := hright.elim
      (fun ⟨_, hm⟩ ↦ exists_tendsto_atTop_of_mono_bdd
        (fun _ hx _ hy hxy ↦ hm.monotoneOn (hsub hx) (hsub hy) hxy)
        fun t ht ↦ (le_abs_self _).trans (hα_bd t (hsub ht).1 (hT₀0.trans ht)))
      fun ⟨_, ha_⟩ ↦ exists_tendsto_atTop_of_anti_bdd (M := -M)
        (fun _ hx _ hy hxy ↦ ha_.antitoneOn (hsub hx) (hsub hy) hxy)
        fun t ht ↦ by linarith [neg_abs_le (ψ t).1, hα_bd t (hsub ht).1 (hT₀0.trans ht)]
    obtain ⟨η_lim, hη_lim⟩ := exists_tendsto_atTop_of_anti_bdd (M := -R)
      (fun _ hx _ hy hxy ↦ (hψ.sol.eta_antitoneOn ha.le) (hIci hx) (hIci hy) hxy) fun t ht ↦ by
        have hn := hnorm_bd t (hIci ht) ht
        rw [Prod.norm_def, Prod.norm_def] at hn; simp only [Real.norm_eq_abs] at hn
        linarith [neg_abs_le (ψ t).2.2,
          (le_max_right |(ψ t).2.1| |(ψ t).2.2|).trans ((le_max_right |(ψ t).1| _).trans hn)]
    have hτ_rt := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ)).add (hα_lim.pow 2)).sub (hη_lim.pow 2))
    have hτsq : ∀ s > T₀, 1 + (ψ s).1 ^ 2 - (ψ s).2.2 ^ 2 = (ψ s).2.1 ^ 2 := fun s hs ↦ by
      have := memS_eq (hψ.sol.mem_invariantS_of_zero h0.1 (hsub hs.le).1); linarith
    obtain ⟨τ_lim, hτ_lim⟩ : ∃ τ_lim : ℝ, Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 τ_lim) :=
      hright.elim
        (fun ⟨hτp, _⟩ ↦ ⟨_, hτ_rt.congr' ((eventually_gt_atTop T₀).mono fun s hs ↦ by
          rw [Function.comp_apply, hτsq s hs,
            Real.sqrt_sq (hτp s ⟨(hsub hs.le).1, hT₀s.trans_lt hs⟩).le])⟩)
        fun ⟨hτn, _⟩ ↦ ⟨_, hτ_rt.neg.congr' ((eventually_gt_atTop T₀).mono fun s hs ↦ by
          rw [Function.comp_apply, hτsq s hs, Real.sqrt_sq_eq_abs,
            abs_of_neg (hτn s ⟨(hsub hs.le).1, hT₀s.trans_lt hs⟩), neg_neg])⟩
    have hψ_lim := hα_lim.prodMk_nhds (hτ_lim.prodMk_nhds hη_lim)
    have hq_S : (α_lim, τ_lim, η_lim) ∈ invariantS := (mem_invariantS_iff _).mpr <|
      tendsto_nhds_unique (((hα_lim.pow 2).neg.add (hτ_lim.pow 2)).add (hη_lim.pow 2))
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun s hs ↦
          (memS_eq (hψ.sol.mem_invariantS_of_zero h0.1 (hIci hs))).symm⟩))
    exact ((lemma_ld1_equilibria a hq_S).mp
      (hψ.sol.solitonODE_eq_zero_of_tendsto_atTop hIci hψ_lim)).elim
      (fun hp ↦ h0.2 (Or.inl ((hψ.mem_stableSet_iff h0.1).mpr ⟨hIci, hp ▸ hψ_lim⟩)))
      fun hn ↦ h0.2 (Or.inr ((hψ.mem_stableSet_iff h0.1).mpr ⟨hIci, hn ▸ hψ_lim⟩))
  · push Not at hbd_tail; rcases hright with ⟨_, hmono⟩ | ⟨_, hanti⟩
    · exact tendsto_abs_alpha_right_of_unbdd_mono hψ.sol hsbar hmono hbd_tail
    · simpa [solitonReflect_apply, abs_neg] using tendsto_abs_alpha_right_of_unbdd_mono
        hψ.sol.reflect hsbar (fun _ hx _ hy hxy ↦ by
          simp only [solitonReflect_apply]; exact neg_lt_neg (hanti hx hy hxy))
        (by simpa [solitonReflect_apply, abs_neg] using hbd_tail)

private lemma notMem_stable_both_timeRev {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    (h0 : ψ 0 ∈ invariantS \ (unstableSet a saddlePos ∪ unstableSet a saddleNeg)) :
    solitonTimeRev ψ 0 ∈ invariantS \ (stableSet a saddlePos ∪ stableSet a saddleNeg) :=
  ⟨by simpa [mem_invariantS_iff] using h0.1, fun h ↦ h0.2 <| h.elim
    (fun hp ↦ Or.inr (mem_unstableSet_iff_mem_stableSet_timeRev.mpr
      (by simpa [saddlePos_def, saddleNeg_def] using hp)))
    fun hn ↦ Or.inl (mem_unstableSet_iff_mem_stableSet_timeRev.mpr
      (by simpa [saddlePos_def, saddleNeg_def] using hn))⟩

/-- Repaired left-endpoint divergence of `|α(s)|` (Lemma `ld4`). -/
theorem lemma_ld4_alpha_left {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (h0 : ψ 0 ∈ invariantS \ (unstableSet a saddlePos ∪ unstableSet a saddleNeg))
    (hnt : ¬ IsTrivialSolitonODESol ψ I) :
    Tendsto (fun s ↦ |(ψ s).1|) (spacelikeLeftFilter I) atTop := by
  simpa [Function.comp_def, solitonTimeRev_apply] using (lemma_ld4_alpha_right ha hψ.timeRev
    (notMem_stable_both_timeRev h0) (mt isTrivialSolitonODESol_timeRev_iff.mp hnt)).comp
    (tendsto_neg_spacelikeLeft_spacelikeRight I)

private lemma erratum_saddleNeg_counterexample_data :
    ∃ (q : ℝ × ℝ × ℝ) (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      q ∈ invariantS \ stableSet 1 saddlePos ∧ IsMaximalSolitonODESol 1 ψ I ∧ ψ 0 = q ∧
      ¬ IsTrivialSolitonODESol ψ I ∧ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 saddleNeg) := by
  obtain ⟨q, ⟨hqS, I, ψ, hψ, hψ0, hIci, htend⟩, hq_ne⟩ := stableSet_saddleNeg_diff_nonempty 1
  refine ⟨q, I, ψ, ⟨hqS, fun hq_pos ↦ ?_⟩, hψ, hψ0, not_isTrivial_of_tendsto_saddle_atTop
    zero_lt_one hψ (hψ0 ▸ hqS) (Or.inr rfl) (hψ0.symm ▸ hq_ne) htend, hIci, htend⟩
  rw [← hψ0, hψ.mem_stableSet_iff (hψ0 ▸ hqS)] at hq_pos
  exact saddlePos_ne_saddleNeg (tendsto_nhds_unique hq_pos.2 htend)

private lemma spacelikeRightFilter_of_Ici {I : Set ℝ} (hIci : Ici 0 ⊆ I) :
    spacelikeRightFilter I = atTop :=
  spacelikeRightFilter_of_not_bddAbove fun h ↦ (not_bddAbove_Ici (a := (0 : ℝ))) (h.mono hIci)

/-- Counterexample to the literal exclusion `S \ W^s(p)` in Lemma `ld4`: on `W^s(-p) \ {-p}`,
`|α(s)| → 0` as `s → +∞`. -/
theorem erratum_lemma_ld4_counterexample : ∃ (q : ℝ × ℝ × ℝ) (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    q ∈ invariantS \ stableSet 1 saddlePos ∧
    IsMaximalSolitonODESol 1 ψ I ∧ ψ 0 = q ∧ ¬ IsTrivialSolitonODESol ψ I ∧
    Ici 0 ⊆ I ∧ Tendsto (fun s ↦ |(ψ s).1|) atTop (𝓝 0) ∧
    ¬ Tendsto (fun s ↦ |(ψ s).1|) (spacelikeRightFilter I) atTop := by
  obtain ⟨q, I, ψ, hq, hψ, hψ0, hnt, hIci, htend⟩ := erratum_saddleNeg_counterexample_data
  have hα0 : Tendsto (fun s ↦ |(ψ s).1|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      continuous_abs.continuousAt.tendsto.comp ((continuous_fst.tendsto saddleNeg).comp htend)
  refine ⟨q, I, ψ, hq, hψ, hψ0, hnt, hIci, hα0, fun htop ↦ ?_⟩
  obtain ⟨_, h1, h2⟩ := ((hα0.eventually (gt_mem_nhds one_pos)).and
    ((spacelikeRightFilter_of_Ici hIci ▸ htop).eventually_ge_atTop 2)).exists; linarith

/-! ### 6. Critical Points of `τ` and Finiteness (Lemma `ld2a` & Errata) -/

private lemma hasDerivAt_tau_prime {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ a * (ψ r).2.1 * (ψ r).2.2 + (ψ r).1)
      (a * (a * (ψ s).2.1 * (ψ s).2.2 + (ψ s).1) * (ψ s).2.2 +
        (ψ s).2.1 * (1 - a ^ 2 * (ψ s).2.1 ^ 2)) s :=
  ((((hψ.hasDerivAt_tau hs).const_mul a).mul (hψ.hasDerivAt_eta hs)).add
    (hψ.hasDerivAt_alpha hs)).congr_deriv (by ring)

private lemma not_triv_of_linear_match {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol 1 ψ I) (hnt : ¬ IsTrivialSolitonODESol ψ I)
    {s : ℝ} (hs : s ∈ I) {b : ℝ} (hb : b = 1 ∨ b = -1)
    (hτ : (ψ s).2.1 = b) (hη : (ψ s).2.2 = -b * (ψ s).1) : False := by
  have hs' := hψ.sol.shift hs
  have heq := hs'.eqOn_of_eq_zero (isSolitonODESol_mk hs'.isOpen hs'.convex hs'.zero_mem fun r _ ↦
    ((isMaximalSolitonODESol_linear hb ((ψ s).1 - b * s)).sol.shift (mem_univ s)).hasDerivAt
      (mem_univ r)) (by rw [zero_add]; exact Prod.ext (by ring) (Prod.ext hτ.symm
    (by rw [hη]; rcases hb with rfl | rfl <;> ring)))
  exact hnt ((isTrivialSolitonODESol_def ψ I).mpr ⟨b, fun t ht ↦ by
    simpa using (congrArg (·.2.1) (heq (show (t - s) + s ∈ I by simpa using ht))).symm⟩)

/-- Repaired classification of critical points of `τ(s)` (Lemma `ld2a` i)). -/
theorem lemma_ld2a_crit {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hcrit : deriv (fun s ↦ (ψ s).2.1) s₀ = 0) : (ψ s₀).2.1 ≠ 0 ∧ a ^ 2 * (ψ s₀).2.1 ^ 2 ≠ 1 ∧
      (((ψ s₀).2.2 ≠ 0 ∨ a = 1) → (ψ s₀).2.1 ^ 2 ≠ 1) ∧
      deriv (deriv (fun s ↦ (ψ s).2.1)) s₀ = (ψ s₀).2.1 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2) ∧
      (0 < (ψ s₀).2.1 → ((IsLocalMin (fun s ↦ (ψ s).2.1) s₀ ↔ a * (ψ s₀).2.1 < 1) ∧
        (IsLocalMax (fun s ↦ (ψ s).2.1) s₀ ↔ 1 < a * (ψ s₀).2.1))) ∧
      ((ψ s₀).2.1 < 0 → ((IsLocalMin (fun s ↦ (ψ s).2.1) s₀ ↔ a * (ψ s₀).2.1 < -1) ∧
        (IsLocalMax (fun s ↦ (ψ s).2.1) s₀ ↔ -1 < a * (ψ s₀).2.1))) := by
  have hcrit_eq : a * (ψ s₀).2.1 * (ψ s₀).2.2 + (ψ s₀).1 = 0 := by
    rwa [(hψ.sol.hasDerivAt_tau hs₀).deriv] at hcrit
  have hαeq : (ψ s₀).1 = -a * (ψ s₀).2.1 * (ψ s₀).2.2 := by linarith
  have hτ_ne : (ψ s₀).2.1 ≠ 0 := fun hτ0 ↦
    alpha_ne_zero_of_tau_eq_zero hψ.sol hnt hs₀ hτ0 (by rw [hτ0] at hcrit_eq; linarith)
  have hS0 := memS_eq (hψ.sol.mem_invariantS_of_zero h0 hs₀)
  have haτ_ne : a ^ 2 * (ψ s₀).2.1 ^ 2 ≠ 1 := fun haτ1 ↦ by
    have ha1 : a = 1 := by
      have : (ψ s₀).1 ^ 2 = (ψ s₀).2.2 ^ 2 := by rw [hαeq]; linear_combination (ψ s₀).2.2 ^ 2 * haτ1
      nlinarith [ha]
    subst ha1; have hb : (ψ s₀).2.1 = 1 ∨ (ψ s₀).2.1 = -1 := sq_eq_one_iff.mp (by linarith)
    exact not_triv_of_linear_match hψ hnt hs₀ hb rfl (by rcases hb with h | h <;> nlinarith)
  have hτ_sq_ne : ((ψ s₀).2.2 ≠ 0 ∨ a = 1) → (ψ s₀).2.1 ^ 2 ≠ 1 := fun hc h1 ↦ hc.elim
    (fun hη ↦ haτ_ne (mul_right_cancel₀ (pow_ne_zero 2 hη) <| by rw [hαeq] at hS0; nlinarith))
    fun ha1 ↦ haτ_ne (by rw [ha1, one_pow, one_mul]; exact h1)
  have hd2_eq : deriv (deriv fun s ↦ (ψ s).2.1) s₀ = (ψ s₀).2.1 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2) :=
    (((hasDerivAt_tau_prime hψ.sol hs₀).congr_deriv (by rw [hcrit_eq]; ring)).congr_of_eventuallyEq
      (eventually_of_mem (hψ.sol.isOpen.mem_nhds hs₀)
        fun s hs ↦ (hψ.sol.hasDerivAt_tau hs).deriv)).deriv
  have hcont_τ := (hψ.sol.hasDerivAt_tau hs₀).continuousAt
  have extr : ∀ (P Q : Prop) (_ : P ∨ Q) (_ : P → 0 < (ψ s₀).2.1 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2))
      (_ : Q → (ψ s₀).2.1 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2) < 0),
      (IsLocalMin (fun s ↦ (ψ s).2.1) s₀ ↔ P) ∧ (IsLocalMax (fun s ↦ (ψ s).2.1) s₀ ↔ Q) :=
    fun P Q hPQ hP hQ ↦ ⟨⟨fun hm ↦ hPQ.resolve_right fun hq ↦ by
        linarith [TauCeti.deriv_deriv_nonneg_of_isLocalMin hcont_τ hm, hQ hq, hd2_eq],
      fun hp ↦ isLocalMin_of_deriv_deriv_pos (hd2_eq ▸ hP hp) hcrit hcont_τ⟩,
      ⟨fun hm ↦ hPQ.resolve_left fun hp ↦ by
        linarith [TauCeti.deriv_deriv_nonpos_of_isLocalMax hcont_τ hm, hP hp, hd2_eq],
      fun hq ↦ isLocalMax_of_deriv_deriv_neg (hd2_eq ▸ hQ hq) hcrit hcont_τ⟩⟩
  refine ⟨hτ_ne, haτ_ne, hτ_sq_ne, hd2_eq,
    fun h ↦ extr _ _ (lt_or_gt_of_ne fun e ↦ haτ_ne (by nlinarith))
      (fun _ ↦ mul_pos h (by nlinarith [mul_pos ha h]))
      (fun _ ↦ mul_neg_of_pos_of_neg h (by nlinarith)),
    fun h ↦ extr _ _ (lt_or_gt_of_ne fun e ↦ haτ_ne (by nlinarith))
      (fun _ ↦ mul_pos_of_neg_of_neg h (by nlinarith))
      (fun _ ↦ mul_neg_of_neg_of_pos h (by nlinarith [mul_neg_of_pos_of_neg ha h]))⟩

private lemma not_triv_of_tau_zero {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS) (hτ0 : (ψ 0).2.1 ≠ 0)
    (hne : a ≠ 1 ∨ ((ψ 0).2.1 ≠ 1 ∧ (ψ 0).2.1 ≠ -1)) : ¬ IsTrivialSolitonODESol ψ I := fun h ↦ by
  obtain ⟨b, hb⟩ := (isTrivialSolitonODESol_def ψ I).mp h
  rcases (lemma_l1_trivial_iff ha hψ (Or.inr h0)).mp hb with
    ⟨_, _, ⟨rfl, hp | hn⟩ | ⟨hb_pm, ha1, hlin⟩⟩
  · exact hτ0 (by simp [hp 0])
  · exact hτ0 (by simp [hn 0])
  · have hτ : (ψ 0).2.1 = b := by simpa using congrArg (·.2.1) (hlin 0)
    exact hne.elim (fun h ↦ h ha1) fun ⟨h1, hm1⟩ ↦ by rcases hb_pm with rfl | rfl <;> tauto

/-- Counterexample to `τ²(s₀) ≠ 1` in Lemma `ld2a` i) (`a = 2`, `ψ(0) = (0, 1, 0)`). -/
theorem erratum_lemma_ld2a_tau_sq_one_counterexample : ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    IsMaximalSolitonODESol 2 ψ I ∧ ψ 0 = (0, 1, 0) ∧ ψ 0 ∈ invariantS ∧
    ¬ IsTrivialSolitonODESol ψ I ∧ (0 : ℝ) ∈ I ∧
    deriv (fun s ↦ (ψ s).2.1) 0 = 0 ∧ (ψ 0).2.1 ^ 2 = 1 := by
  obtain ⟨I, ψ, hψ0, hψ_max, _⟩ := exists_isMaximalSolitonODESol 2 (0, 1, 0)
  have h0S : ψ 0 ∈ invariantS := by simp [hψ0, mem_invariantS_iff]
  exact ⟨I, ψ, hψ_max, hψ0, h0S, not_triv_of_tau_zero zero_lt_two hψ_max h0S
    (by rw [hψ0]; norm_num) (Or.inl (by norm_num)), hψ_max.sol.zero_mem,
    by rw [(hψ_max.sol.hasDerivAt_tau hψ_max.sol.zero_mem).deriv, hψ0]; norm_num,
    by rw [hψ0]; norm_num⟩

/-- Counterexample to the swapped local min/max inequalities in Lemma `ld2a` i)
(`a = 1`, `ψ(0) = (-2, 2, 1)`). -/
theorem erratum_lemma_ld2a_minmax_swap_counterexample : ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    IsMaximalSolitonODESol 1 ψ I ∧ ψ 0 = (-2, 2, 1) ∧ ψ 0 ∈ invariantS ∧
    ¬ IsTrivialSolitonODESol ψ I ∧ (0 : ℝ) ∈ I ∧
    deriv (fun s ↦ (ψ s).2.1) 0 = 0 ∧ 1 < (ψ 0).2.1 ∧
    IsLocalMax (fun s ↦ (ψ s).2.1) 0 ∧ ¬ IsLocalMin (fun s ↦ (ψ s).2.1) 0 := by
  obtain ⟨I, ψ, hψ0, hψ_max, _⟩ := exists_isMaximalSolitonODESol 1 (-2, 2, 1)
  have h0S : ψ 0 ∈ invariantS := by simp [hψ0, mem_invariantS_iff]
  have hnt := not_triv_of_tau_zero zero_lt_one hψ_max h0S (by rw [hψ0]; norm_num)
    (Or.inr ⟨by rw [hψ0]; norm_num, by rw [hψ0]; norm_num⟩)
  have hcrit0 : deriv (fun s ↦ (ψ s).2.1) 0 = 0 := by
    rw [(hψ_max.sol.hasDerivAt_tau hψ_max.sol.zero_mem).deriv, hψ0]; norm_num
  obtain ⟨hmin_iff, hmax_iff⟩ := (lemma_ld2a_crit zero_lt_one hψ_max h0S hnt
    hψ_max.sol.zero_mem hcrit0).2.2.2.2.1 (by rw [hψ0]; norm_num)
  exact ⟨I, ψ, hψ_max, hψ0, h0S, hnt, hψ_max.sol.zero_mem, hcrit0, by rw [hψ0]; norm_num,
    hmax_iff.mpr (by rw [hψ0]; norm_num), mt hmin_iff.mp (by rw [hψ0]; norm_num)⟩

private lemma finite_tau_crit_on_uIcc {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    {s ∈ uIcc s₁ s₂ | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := by
  by_contra hinf
  obtain ⟨sa, hsa, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_uIcc fun _ hs ↦ hs.1
  have hsI : sa ∈ I := hψ.sol.ordConnected.uIcc_subset hs₁ hs₂ hsa
  let g : ℝ → ℝ := fun s ↦ a * (ψ s).2.1 * (ψ s).2.2 + (ψ s).1
  have hg_ev : ∀ᶠ s in 𝓝 sa, deriv (fun r ↦ (ψ r).2.1) s = g s :=
    eventually_of_mem (hψ.sol.isOpen.mem_nhds hsI) fun s hs ↦ (hψ.sol.hasDerivAt_tau hs).deriv
  have hfreq : ∃ᶠ s in 𝓝[≠] sa, s ∈ {s ∈ uIcc s₁ s₂ | deriv (fun r ↦ (ψ r).2.1) s = 0} :=
    frequently_nhdsWithin_iff.mpr ((accPt_iff_frequently.mp hacc).mono fun _ ⟨hne, hm⟩ ↦ ⟨hm, hne⟩)
  have hg_cont : ContinuousAt g sa := (hasDerivAt_tau_prime hψ.sol hsI).continuousAt
  have hg_zero : g sa = 0 := by_contra fun hne ↦ hfreq <| by
    filter_upwards [(hg_cont.eventually_ne hne).filter_mono nhdsWithin_le_nhds,
      hg_ev.filter_mono nhdsWithin_le_nhds] with s h1 h2 hsZ; exact h1 (h2 ▸ hsZ.2)
  obtain ⟨hτ_ne, haτ_ne, _⟩ :=
    lemma_ld2a_crit ha hψ h0 hnt hsI ((EventuallyEq.eq_of_nhds hg_ev).trans hg_zero)
  have hg_hd : HasDerivAt g ((ψ sa).2.1 * (1 - a ^ 2 * (ψ sa).2.1 ^ 2)) sa :=
    (hasDerivAt_tau_prime hψ.sol hsI).congr_deriv (by dsimp [g] at hg_zero; rw [hg_zero]; ring)
  exact hfreq <| by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hg_hd).eventually_ne
        (mul_ne_zero hτ_ne (sub_ne_zero.mpr haτ_ne.symm)), hg_ev.filter_mono nhdsWithin_le_nhds]
      with s hsl hds hsZ
    exact hsl (by rw [slope_def_field, hg_zero, sub_zero, ← hds, hsZ.2, zero_div])

private lemma stableSet_tau_tendsto {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (h : ψ 0 ∈ stableSet a saddlePos ∪ stableSet a saddleNeg) :
    Ici 0 ⊆ I ∧ Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) := by
  rcases h with h | h <;> obtain ⟨hI, ht⟩ := (hψ.mem_stableSet_iff h0).mp h <;>
    exact ⟨hI, by simpa [Function.comp_def] using
      ((continuous_fst.comp continuous_snd).tendsto _).comp ht⟩

private lemma exists_alpha_pos_tail {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {sbar s₀ : ℝ} (hsbar : sbar ∈ I) (hs₀ : s₀ ∈ I)
    (hs₀_gt : sbar < s₀) (hmono : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar))
    (hdiv : Tendsto (fun s ↦ |(ψ s).1|) (spacelikeRightFilter I) atTop) :
    ∃ s₁ ∈ I, s₀ ≤ s₁ ∧ 0 < (ψ s₁).1 := by
  obtain ⟨s₁, hα, hs₁I, hs₁_ge⟩ := ((tendsto_atTop.mp hdiv (|(ψ sbar).1| + 1)).and
    (inter_Ici_mem_spacelikeRightFilter hψ hs₀)).exists
  refine ⟨s₁, hs₁I, hs₁_ge, (lt_or_ge 0 (ψ s₁).1).resolve_right fun hn ↦ ?_⟩
  rw [abs_of_nonpos hn] at hα; linarith [neg_abs_le (ψ sbar).1, hmono.monotoneOn ⟨hsbar, le_rfl⟩
    ⟨hs₁I, (hs₀_gt.trans_le hs₁_ge).le⟩ (hs₀_gt.trans_le hs₁_ge).le]

private lemma finite_tau_crit_tail_right_pos {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hτ_pos : ∀ s ∈ I ∩ Ioi sbar, 0 < (ψ s).2.1)
    (hmono : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar)) :
    ∃ s₁ ∈ I ∩ Ioi sbar, {s ∈ I ∩ Ioi s₁ | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := by
  have fin_nz : ∀ {K : Set ℝ}, Convex ℝ K → K ⊆ I ∩ Ioi sbar →
      (∀ s ∈ K, 1 - a ^ 2 * (ψ s).2.1 ^ 2 ≠ 0) →
      {s ∈ K | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := fun {K} hKc hKI hne ↦
    (nonvanishing_sign_split_on_convex hKc (fun s hs ↦ (continuousAt_const.sub
      (continuousAt_const.mul ((hψ.sol.hasDerivAt_tau (hKI hs).1).continuousAt.pow
        2))).continuousWithinAt) hne).elim
      (fun hp ↦ (subsingleton_zeros_of_hasDerivAt_pos hKc
        (fun s hs ↦ hasDerivAt_tau_prime hψ.sol (hKI hs).1) fun s hs hg ↦ by
          simpa [hg] using mul_pos (hτ_pos s (hKI hs)) (hp s hs)).finite.subset
        fun s hs ↦ ⟨hs.1, (hψ.sol.hasDerivAt_tau (hKI hs.1).1).deriv ▸ hs.2⟩)
      fun hn ↦ (subsingleton_zeros_of_hasDerivAt_neg hKc
        (fun s hs ↦ hasDerivAt_tau_prime hψ.sol (hKI hs).1) fun s hs hg ↦ by
          simpa [hg] using mul_neg_of_pos_of_neg (hτ_pos s (hKI hs)) (hn s hs)).finite.subset
        fun s hs ↦ ⟨hs.1, (hψ.sol.hasDerivAt_tau (hKI hs.1).1).deriv ▸ hs.2⟩
  by_cases hstable : ψ 0 ∈ stableSet a saddlePos ∪ stableSet a saddleNeg
  · obtain ⟨hIci, hlim_τ⟩ := stableSet_tau_tendsto hψ h0 hstable
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim_τ (1 / (2 * a)) (by positivity)
    let s₁ : ℝ := max (sbar + 1) (max T 0)
    have hs₁_gt : sbar < s₁ := by dsimp [s₁]; linarith [le_max_left (sbar + 1) (max T 0)]
    refine ⟨s₁, ⟨hIci ((le_max_right T 0).trans (le_max_right _ _)), hs₁_gt⟩,
      fin_nz (hψ.sol.convex.inter (convex_Ioi s₁)) (fun s hs ↦ ⟨hs.1, hs₁_gt.trans hs.2⟩)
        fun s hs ↦ ne_of_gt ?_⟩
    have hd : |(ψ s).2.1| < 1 / (2 * a) := by
      simpa [Real.dist_eq] using
        hT s (((le_max_left T 0).trans (le_max_right (sbar + 1) _)).trans hs.2.le)
    have := abs_lt.mp <| show |a * (ψ s).2.1| < 1 / 2 by
      rw [abs_mul, abs_of_pos ha]; exact (mul_lt_mul_of_pos_left hd ha).trans_eq (by field_simp)
    nlinarith
  · obtain ⟨s₀, hs₀I, hs₀_gt⟩ := open_right_step hψ.sol.isOpen hsbar
    obtain ⟨s₁_pre, hs₁I_pre, hs₁_ge, hα_pos_s1⟩ := exists_alpha_pos_tail hψ.sol hsbar hs₀I hs₀_gt
      hmono (lemma_ld4_alpha_right ha hψ ⟨h0, hstable⟩ hnt)
    have hs₁_gt : sbar < s₁_pre := hs₀_gt.trans_le hs₁_ge
    by_cases hη_nn : ∀ s ∈ I ∩ Ioi s₁_pre, 0 ≤ (ψ s).2.2
    · refine ⟨s₁_pre, ⟨hs₁I_pre, hs₁_gt⟩, finite_empty.subset fun s ⟨hs, hc⟩ ↦ ?_⟩
      have := lt_of_lt_of_le hα_pos_s1 (hmono.monotoneOn ⟨hs₁I_pre, hs₁_gt.le⟩
        ⟨hs.1, (hs₁_gt.trans hs.2).le⟩ hs.2.le)
      rw [(hψ.sol.hasDerivAt_tau hs.1).deriv] at hc
      nlinarith [mul_nonneg (mul_pos ha (hτ_pos s ⟨hs.1, hs₁_gt.trans hs.2⟩)).le (hη_nn s hs)]
    · push Not at hη_nn; obtain ⟨s₁, hs₁, hη1⟩ := hη_nn
      have hs₁_gt' : sbar < s₁ := hs₁_gt.trans hs₁.2
      have hτ₁ : ∀ s ∈ I ∩ Ioi s₁, 0 < (ψ s).2.1 := fun s hs ↦ hτ_pos s ⟨hs.1, hs₁_gt'.trans hs.2⟩
      have hη_neg : ∀ s ∈ I ∩ Ioi s₁, (ψ s).2.2 < 0 := fun s hs ↦
        lt_of_le_of_lt ((hψ.sol.eta_antitoneOn ha.le) hs₁.1 hs.1 hs.2.le) hη1
      have hα_pos : ∀ s ∈ I ∩ Ioi s₁, 0 < (ψ s).1 := fun s hs ↦ lt_of_lt_of_le hα_pos_s1
        (hmono.monotoneOn ⟨hs₁I_pre, hs₁_gt.le⟩ ⟨hs.1, (hs₁_gt'.trans hs.2).le⟩
          (hs₁.2.trans hs.2).le)
      have hsub_cross : {s ∈ I ∩ Ioi s₁ | a ^ 2 * (ψ s).2.1 ^ 2 = 1}.Subsingleton := by
        have to1 : ∀ {u}, u ∈ I ∩ Ioi s₁ → a ^ 2 * (ψ u).2.1 ^ 2 = 1 → a * (ψ u).2.1 - 1 = 0 :=
          fun hu h ↦ sub_eq_zero.mpr ((sq_eq_one_iff.mp (by rwa [mul_pow])).resolve_right
            (by linarith [mul_pos ha (hτ₁ _ hu)]))
        have hsub1 : {s ∈ I ∩ Ioi s₁ | a * (ψ s).2.1 - 1 = 0}.Subsingleton := by
          have hd : ∀ s ∈ I ∩ Ioi s₁, a * (ψ s).2.1 = 1 →
              a ^ 2 * (((ψ s).2.2 + (ψ s).1) * ((ψ s).1 - (ψ s).2.2)) = 1 - a ^ 2 ∧
                0 < (ψ s).1 - (ψ s).2.2 := fun s hs h1 ↦ by
            have hS := memS_eq (hψ.sol.mem_invariantS_of_zero h0 hs.1)
            exact ⟨by nlinarith [show a ^ 2 * (ψ s).2.1 ^ 2 = 1 by rw [← mul_pow, h1, one_pow]],
              sub_pos.mpr ((hη_neg s hs).trans (hα_pos s hs))⟩
          rcases lt_trichotomy a 1 with hlt | rfl | hgt
          · exact subsingleton_zeros_of_hasDerivAt_pos (hψ.sol.convex.inter (convex_Ioi s₁))
              (fun s hs ↦ ((hψ.sol.hasDerivAt_tau hs.1).const_mul a).sub_const 1) fun s hs h0' ↦
              let ⟨hdiff, hm⟩ := hd s hs (sub_eq_zero.mp h0')
              mul_pos ha (by
                rw [sub_eq_zero.mp h0', one_mul]
                exact pos_of_mul_pos_left (pos_of_mul_pos_right (a := a ^ 2)
                  (by rw [hdiff]; nlinarith) (sq_nonneg a)) hm.le)
          · intro s hs _; have hS := memS_eq (hψ.sol.mem_invariantS_of_zero h0 hs.1.1)
            exact (not_triv_of_linear_match hψ hnt hs.1.1 (Or.inl rfl) (by linarith [hs.2])
              ((sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith [hs.2] : (ψ s).2.2 ^ 2 = (ψ s).1 ^ 2)
                ).elim (fun h ↦ by linarith [hα_pos s hs.1, hη_neg s hs.1])
                fun h ↦ by linarith)).elim
          · exact subsingleton_zeros_of_hasDerivAt_neg (hψ.sol.convex.inter (convex_Ioi s₁))
              (fun s hs ↦ ((hψ.sol.hasDerivAt_tau hs.1).const_mul a).sub_const 1) fun s hs h0' ↦
              let ⟨hdiff, hm⟩ := hd s hs (sub_eq_zero.mp h0')
              mul_neg_of_pos_of_neg ha (by
                rw [sub_eq_zero.mp h0', one_mul]
                exact neg_of_mul_neg_left (neg_of_mul_neg_right (a := a ^ 2)
                  (by rw [hdiff]; nlinarith) (sq_nonneg a)) hm.le)
        exact fun s hs t ht ↦ hsub1 ⟨hs.1, to1 hs.1 hs.2⟩ ⟨ht.1, to1 ht.1 ht.2⟩
      refine ⟨s₁, ⟨hs₁.1, hs₁_gt'⟩, ?_⟩
      by_cases hex_c : ∃ sc ∈ I ∩ Ioi s₁, a ^ 2 * (ψ sc).2.1 ^ 2 = 1
      · obtain ⟨sc, hsc, hc_eq⟩ := hex_c
        have hfin₁ := fin_nz ((hψ.sol.convex.inter (convex_Ioi s₁)).inter (convex_Iio sc))
          (fun s hs ↦ ⟨hs.1.1, hs₁_gt'.trans hs.1.2⟩) fun s hs _ ↦
            (mem_Iio.mp hs.2).ne (hsub_cross ⟨hs.1, by linarith⟩ ⟨hsc, hc_eq⟩)
        have hfin₂ := fin_nz (hψ.sol.convex.inter (convex_Ioi sc))
          (fun s hs ↦ ⟨hs.1, (hs₁_gt'.trans hsc.2).trans hs.2⟩) fun s hs _ ↦
            (mem_Ioi.mp hs.2).ne' (hsub_cross ⟨⟨hs.1, hsc.2.trans hs.2⟩, by linarith⟩ ⟨hsc, hc_eq⟩)
        refine (hfin₁.union ((finite_singleton sc).union hfin₂)).subset fun s ⟨hs, hc⟩ ↦ ?_
        rcases lt_trichotomy s sc with hlt | rfl | hgt <;>
          [exact Or.inl ⟨⟨hs, hlt⟩, hc⟩; exact Or.inr (Or.inl rfl);
            exact Or.inr (Or.inr ⟨⟨hs.1, hgt⟩, hc⟩)]
      · exact fin_nz (hψ.sol.convex.inter (convex_Ioi s₁))
          (fun s hs ↦ ⟨hs.1, hs₁_gt'.trans hs.2⟩) fun s hs _ ↦ hex_c ⟨s, hs, by linarith⟩

private lemma finite_tau_crit_tail_right {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hright : ((∀ s ∈ I ∩ Ioi sbar, 0 < (ψ s).2.1) ∧ StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar))
      ∨ ((∀ s ∈ I ∩ Ioi sbar, (ψ s).2.1 < 0) ∧ StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar))) :
    ∃ s₁ ∈ I ∩ Ioi sbar, {s ∈ I ∩ Ioi s₁ | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := by
  rcases hright with ⟨hτp, hmono⟩ | ⟨hτn, hanti⟩
  · exact finite_tau_crit_tail_right_pos ha hψ h0 hnt hsbar hτp hmono
  · obtain ⟨s₁, hs₁, hfin_r⟩ := finite_tau_crit_tail_right_pos ha hψ.reflect
      (solitonReflect_mem_invariantS.mpr h0) (mt isTrivialSolitonODESol_reflect_iff.mp hnt)
      hsbar (fun s hs ↦ by simp only [solitonReflect_apply]; linarith [hτn s hs])
      (fun _ hx _ hy hxy ↦ by simp only [solitonReflect_apply]; exact neg_lt_neg (hanti hx hy hxy))
    refine ⟨s₁, hs₁, hfin_r.subset fun s ⟨hs, hc⟩ ↦ ⟨hs, ?_⟩⟩
    have h0' := (hψ.sol.hasDerivAt_tau hs.1).deriv; rw [hc] at h0'
    rw [(hψ.reflect.sol.hasDerivAt_tau hs.1).deriv]; simp only [solitonReflect_apply]; linarith

/-- Finiteness of critical points of `τ(s)` on `I` (Lemma `ld2a` ii)). -/
theorem lemma_ld2a_crit_finite {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) : {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := by
  obtain ⟨sbar, hsbar, _, hright⟩ := lemma_ld2_monotone_split hψ hnt
  obtain ⟨sR, ⟨hsRI, _⟩, hfinR⟩ := finite_tau_crit_tail_right ha hψ h0 hnt hsbar hright
  have h0_rev : solitonTimeRev ψ 0 ∈ invariantS := by simpa [mem_invariantS_iff] using h0
  have hnt_rev := mt isTrivialSolitonODESol_timeRev_iff.mp hnt
  obtain ⟨sbar', hsbar', _, hright'⟩ := lemma_ld2_monotone_split hψ.timeRev hnt_rev
  obtain ⟨sL', ⟨hsLI', _⟩, hfinL'⟩ :=
    finite_tau_crit_tail_right ha hψ.timeRev h0_rev hnt_rev hsbar' hright'
  have hfinL : {s ∈ I ∩ Iio (-sL') | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite :=
    (hfinL'.image (fun s : ℝ ↦ -s)).subset fun s ⟨⟨hsI, hlt⟩, hc⟩ ↦ ⟨-s, ⟨⟨by simpa using hsI,
      mem_Ioi.mpr (by linarith [mem_Iio.mp hlt])⟩, by
        have h0' := (hψ.sol.hasDerivAt_tau hsI).deriv; rw [hc] at h0'
        rw [(hψ.timeRev.sol.hasDerivAt_tau (by simpa using hsI)).deriv]
        simp [solitonTimeRev_apply, h0']⟩, neg_neg s⟩
  refine ((hfinL.union (finite_tau_crit_on_uIcc ha hψ h0 hnt hsLI' hsRI)).union hfinR).subset
    fun s ⟨hsI, hc⟩ ↦ ?_
  rcases lt_or_ge s (-sL') with hlt | hge
  · exact Or.inl (Or.inl ⟨⟨hsI, hlt⟩, hc⟩)
  · exact (le_or_gt s sR).elim (fun hle ↦ Or.inl (Or.inr ⟨mem_uIcc_of_le hge hle, hc⟩))
      fun hgt ↦ Or.inr ⟨⟨hsI, hgt⟩, hc⟩

/-! ### 7. Boundedness of `τ`, Divergence of `η`, and Global Existence (`ld6`, `et`, `ld7`) -/

private lemma tau_bounded_tail_right_pos {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I)
    (hstable : ψ 0 ∉ stableSet a saddlePos ∪ stableSet a saddleNeg)
    {sbar : ℝ} (hsbar : sbar ∈ I) (hτ_pos : ∀ s ∈ I ∩ Ioi sbar, 0 < (ψ s).2.1)
    (hmono : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sbar)) :
    ∃ s₀ ∈ I, ∃ M : ℝ, ∀ s ∈ I ∩ Ici s₀, |(ψ s).2.1| ≤ M := by
  have hα_div := lemma_ld4_alpha_right ha hψ ⟨h0, hstable⟩ hnt
  let Ccrit : Set ℝ := insert sbar {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0}
  obtain ⟨Tmax, hTmax_m, hTmax⟩ := ((lemma_ld2a_crit_finite ha hψ h0 hnt).insert
    sbar).exists_maximalFor id Ccrit ⟨sbar, mem_insert sbar _⟩
  have hTmax_le : ∀ x ∈ Ccrit, x ≤ Tmax := fun x hx ↦
    le_of_not_gt fun hgt ↦ not_lt_of_ge (hTmax hx hgt.le) hgt
  obtain ⟨T₀, hT₀I, hT₀_lt⟩ := open_right_step hψ.sol.isOpen
    ((mem_insert_iff.mp hTmax_m).elim (· ▸ hsbar) (·.1))
  have hT₀_gt : sbar < T₀ := (hTmax_le sbar (mem_insert sbar _)).trans_lt hT₀_lt
  have hI := hψ.sol.convex.inter (convex_Ici T₀)
  have hτ_ma : StrictMonoOn (fun s ↦ (ψ s).2.1) (I ∩ Ici T₀) ∨
      StrictAntiOn (fun s ↦ (ψ s).2.1) (I ∩ Ici T₀) := (nonvanishing_sign_split_on_convex hI
      (fun s hs ↦ (hasDerivAt_tau_prime hψ.sol hs.1).continuousAt.continuousWithinAt)
      fun s hs hc ↦ not_lt_of_ge (hTmax_le s (mem_insert_of_mem sbar ⟨hs.1,
        (hψ.sol.hasDerivAt_tau hs.1).deriv.trans hc⟩)) (hT₀_lt.trans_le hs.2)).imp
      (fun hp ↦ strictMonoOn_of_deriv_pos hI (fun s hs ↦
        (hψ.sol.hasDerivAt_tau hs.1).continuousAt.continuousWithinAt) fun s hs ↦
        (hψ.sol.hasDerivAt_tau (interior_subset hs).1).deriv.symm ▸ hp s (interior_subset hs))
      fun hn ↦ strictAntiOn_of_deriv_neg hI (fun s hs ↦
        (hψ.sol.hasDerivAt_tau hs.1).continuousAt.continuousWithinAt) fun s hs ↦
        (hψ.sol.hasDerivAt_tau (interior_subset hs).1).deriv.symm ▸ hn s (interior_subset hs)
  rcases hτ_ma with hm | ha_t
  · by_cases hbdd_τ : ∃ B : ℝ, ∀ s ∈ I ∩ Ici T₀, |(ψ s).2.1| ≤ B
    · exact ⟨T₀, hT₀I, hbdd_τ⟩
    · exfalso; push Not at hbdd_τ; obtain ⟨s₁_pre, hs₁_pre, hτ_large⟩ := hbdd_τ (max 1 (2 / a))
      obtain ⟨s₁, hs₁I, hs₁_ge, hα_pos_s1⟩ := exists_alpha_pos_tail hψ.sol hsbar hs₁_pre.1
        (hT₀_gt.trans_le hs₁_pre.2) hmono hα_div
      have hs₁T := hs₁_pre.2.trans hs₁_ge; have hs₁g := hT₀_gt.trans_le hs₁T
      have hτ1 : max 1 (2 / a) < (ψ s₁_pre).2.1 := by
        rwa [abs_of_pos (hτ_pos s₁_pre ⟨hs₁_pre.1, hT₀_gt.trans_le hs₁_pre.2⟩)] at hτ_large
      have h_tau_gt : ∀ s ∈ I ∩ Ici s₁, 1 < (ψ s).2.1 ∧ 2 < a * (ψ s).2.1 := fun s hs ↦
        let hC := hτ1.trans_le (hm.monotoneOn hs₁_pre ⟨hs.1, hs₁T.trans hs.2⟩ (hs₁_ge.trans hs.2))
        ⟨(le_max_left 1 (2 / a)).trans_lt hC,
          by simpa [mul_comm] using (div_lt_iff₀ ha).mp ((le_max_right 1 (2 / a)).trans_lt hC)⟩
      have hF_anti : AntitoneOn (fun s ↦ 2 * (ψ s).1 + (ψ s).2.2) (I ∩ Ici s₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (hψ.sol.convex.inter (convex_Ici s₁))
          (fun s hs ↦ (((hψ.sol.hasDerivAt_alpha hs.1).const_mul 2).add
            (hψ.sol.hasDerivAt_eta hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (((hψ.sol.hasDerivAt_alpha (interior_subset hs).1).const_mul 2).add
            (hψ.sol.hasDerivAt_eta (interior_subset hs).1)).hasDerivWithinAt) fun s hs ↦ by
          have hs' := interior_subset hs
          nlinarith [mul_neg_of_pos_of_neg (hτ_pos s ⟨hs'.1, hs₁g.trans_le hs'.2⟩)
            (by linarith [(h_tau_gt s hs').2] : 2 - a * (ψ s).2.1 < 0)]
      obtain ⟨s_big, hbig, hs_big⟩ := ((tendsto_atTop.mp hα_div (2 * (ψ s₁).1 + (ψ s₁).2.2 + 1)).and
        (inter_Ici_mem_spacelikeRightFilter hψ.sol hs₁I)).exists
      have hS := memS_eq (hψ.sol.mem_invariantS_of_zero h0 hs_big.1)
      have hαp := lt_of_lt_of_le hα_pos_s1
        (hmono.monotoneOn ⟨hs₁I, hs₁g.le⟩ ⟨hs_big.1, hs₁g.le.trans hs_big.2⟩ hs_big.2)
      have habs := sq_lt_sq.mp (show (ψ s_big).2.2 ^ 2 < (ψ s_big).1 ^ 2 by
        nlinarith [(h_tau_gt s_big hs_big).1])
      rw [abs_of_pos hαp] at habs hbig
      linarith [(abs_lt.mp habs).1, hF_anti ⟨hs₁I, le_rfl⟩ hs_big hs_big.2]
  · exact ⟨T₀, hT₀I, |(ψ T₀).2.1|, fun s hs ↦ by
      rw [abs_of_pos (hτ_pos s ⟨hs.1, hT₀_gt.trans_le hs.2⟩), abs_of_pos (hτ_pos T₀ ⟨hT₀I, hT₀_gt⟩)]
      exact ha_t.antitoneOn ⟨hT₀I, le_rfl⟩ hs hs.2⟩

private lemma tau_bounded_tail_right {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) :
    ∃ s₀ ∈ I, ∃ M : ℝ, ∀ s ∈ I ∩ Ici s₀, |(ψ s).2.1| ≤ M := by
  by_cases hstable : ψ 0 ∈ stableSet a saddlePos ∪ stableSet a saddleNeg
  · obtain ⟨hIci, hlim_τ⟩ := stableSet_tau_tendsto hψ h0 hstable
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim_τ 1 zero_lt_one
    exact ⟨max T 0, hIci (le_max_right T 0), 1, fun s hs ↦ by
      simpa [Real.dist_eq] using (hT s ((le_max_left T 0).trans hs.2)).le⟩
  · obtain ⟨sbar, hsbar, _, hright⟩ := lemma_ld2_monotone_split hψ hnt
    rcases hright with ⟨hτp, hmono⟩ | ⟨hτn, hanti⟩
    · exact tau_bounded_tail_right_pos ha hψ h0 hnt hstable hsbar hτp hmono
    · obtain ⟨s₀, hs₀, M, hM⟩ := tau_bounded_tail_right_pos ha hψ.reflect
        (solitonReflect_mem_invariantS.mpr h0) (mt isTrivialSolitonODESol_reflect_iff.mp hnt)
        (fun h ↦ hstable <| h.imp
          (fun hp ↦ solitonReflect_mem_stableSet_iff.mp (solitonReflect_saddlePos.symm ▸ hp))
          fun hn ↦ solitonReflect_mem_stableSet_iff.mp (solitonReflect_saddleNeg.symm ▸ hn))
        hsbar (fun s hs ↦ by simp only [solitonReflect_apply]; linarith [hτn s hs])
        fun _ hx _ hy hxy ↦ by simp only [solitonReflect_apply]; exact neg_lt_neg (hanti hx hy hxy)
      exact ⟨s₀, hs₀, M, fun s hs ↦ by simpa [solitonReflect_apply, abs_neg] using hM s hs⟩

/-- Boundedness of `τ(s)` on `I` (Lemma `ld6`). -/
theorem lemma_ld6_tau_bounded {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hnt : ¬ IsTrivialSolitonODESol ψ I) : ∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M := by
  obtain ⟨sR, hsRI, MR, hMR⟩ := tau_bounded_tail_right ha hψ h0 hnt
  obtain ⟨sL', hsLI', ML, hML⟩ := tau_bounded_tail_right ha hψ.timeRev
    (by simpa [mem_invariantS_iff] using h0) (mt isTrivialSolitonODESol_timeRev_iff.mp hnt)
  obtain ⟨sm, _, hsm⟩ := isCompact_uIcc.exists_isMaxOn ⟨-sL', left_mem_uIcc⟩
    (continuous_abs.comp_continuousOn ((continuous_fst.comp continuous_snd).comp_continuousOn
      (hψ.sol.continuousOn.mono (hψ.sol.ordConnected.uIcc_subset hsLI' hsRI))))
  refine ⟨max (max ML MR) |(ψ sm).2.1|, fun s hs ↦ ?_⟩; rcases le_total s (-sL') with hleL | hgeL
  · simpa [solitonTimeRev_apply, neg_neg, abs_neg] using
      (hML (-s) ⟨by simpa using hs, by change sL' ≤ -s; linarith⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_or_gt s sR).elim
      (fun hleR ↦ (hsm (mem_uIcc_of_le hgeL hleR)).trans (le_max_right _ _))
      fun hgtR ↦ (hMR s ⟨hs, hgtR.le⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Repaired right-endpoint divergence of `η(s)` (Lemma `et`). -/
theorem lemma_et_eta_right {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (h0 : ψ 0 ∈ invariantS \ (stableSet a saddlePos ∪ stableSet a saddleNeg))
    (hnt : ¬ IsTrivialSolitonODESol ψ I) :
    Tendsto (fun s ↦ (ψ s).2.2) (spacelikeRightFilter I) atBot := by
  obtain ⟨M, hM⟩ := lemma_ld6_tau_bounded ha hψ h0.1 hnt
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 hψ.sol.zero_mem); rw [tendsto_atBot]; intro C
  let K : ℝ := max (-C) |(ψ 0).2.2|; let B : ℝ := K + M + 1
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (le_max_right _ _)
  filter_upwards [tendsto_atTop.mp (lemma_ld4_alpha_right ha hψ h0 hnt) B,
    inter_Ici_mem_spacelikeRightFilter hψ.sol hψ.sol.zero_mem] with s hαB ⟨hsI, hs0⟩
  have hS := memS_eq (hψ.sol.mem_invariantS_of_zero h0.1 hsI)
  have hτsq : (ψ s).2.1 ^ 2 ≤ M ^ 2 :=
    sq_abs (ψ s).2.1 ▸ pow_le_pow_left₀ (abs_nonneg _) (hM s hsI) 2
  have hαsq : B ^ 2 ≤ (ψ s).1 ^ 2 := sq_abs (ψ s).1 ▸ pow_le_pow_left₀ (by positivity) hαB 2
  have habs : K < |(ψ s).2.2| :=
    abs_of_nonneg hK_nn ▸ sq_lt_sq.mp (by dsimp [B] at hαsq; nlinarith)
  rcases le_or_gt (ψ s).2.2 0 with hle | hgt
  · rw [abs_of_nonpos hle] at habs; linarith [le_max_left (-C) |(ψ 0).2.2|]
  · rw [abs_of_pos hgt] at habs; linarith [(hψ.sol.eta_antitoneOn ha.le) hψ.sol.zero_mem hsI hs0,
      le_max_right (-C) |(ψ 0).2.2|, le_abs_self (ψ 0).2.2]

/-- Repaired left-endpoint divergence of `η(s)` (Lemma `et`). -/
theorem lemma_et_eta_left {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (h0 : ψ 0 ∈ invariantS \ (unstableSet a saddlePos ∪ unstableSet a saddleNeg))
    (hnt : ¬ IsTrivialSolitonODESol ψ I) :
    Tendsto (fun s ↦ (ψ s).2.2) (spacelikeLeftFilter I) atTop := by
  simpa [Function.comp_def, solitonTimeRev_apply] using tendsto_neg_atBot_atTop.comp
    ((lemma_et_eta_right ha hψ.timeRev (notMem_stable_both_timeRev h0)
      (mt isTrivialSolitonODESol_timeRev_iff.mp hnt)).comp
      (tendsto_neg_spacelikeLeft_spacelikeRight I))

/-- Counterexample to the literal exclusion `S \ W^s(p)` in Lemma `et`: on `W^s(-p) \ {-p}`,
`η(s) → -1` as `s → +∞`. -/
theorem erratum_lemma_et_counterexample : ∃ (q : ℝ × ℝ × ℝ) (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    q ∈ invariantS \ stableSet 1 saddlePos ∧
    IsMaximalSolitonODESol 1 ψ I ∧ ψ 0 = q ∧ ¬ IsTrivialSolitonODESol ψ I ∧
    Ici 0 ⊆ I ∧ Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 (-1)) ∧
    ¬ Tendsto (fun s ↦ (ψ s).2.2) (spacelikeRightFilter I) atBot := by
  obtain ⟨q, I, ψ, hq, hψ, hψ0, hnt, hIci, htend⟩ := erratum_saddleNeg_counterexample_data
  have hη_lim : Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 (-1)) := by
    simpa [Function.comp_def] using ((continuous_snd.comp continuous_snd).tendsto _).comp htend
  refine ⟨q, I, ψ, hq, hψ, hψ0, hnt, hIci, hη_lim, fun hbot ↦ ?_⟩
  obtain ⟨_, h1, h2⟩ := ((hη_lim.eventually (lt_mem_nhds (by norm_num : (-2 : ℝ) < -1))).and
    ((spacelikeRightFilter_of_Ici hIci ▸ hbot).eventually_le_atBot (-3))).exists; linarith

private lemma not_bddAbove_of_tau_bounded {a M : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS)
    (hM : ∀ s ∈ I, |(ψ s).2.1| ≤ M) : ¬ BddAbove I := fun hbdd ↦ by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 hψ.sol.zero_mem)
  let Bα : ℝ := |(ψ 0).1| + M * sSup I
  have hBα_nn : 0 ≤ Bα := by have := le_csSup hbdd hψ.sol.zero_mem; positivity
  refine hψ.not_bddAbove_of_bounded_Ici ⟨max Bα (Real.sqrt (1 + Bα ^ 2)), fun s hs hs0 ↦ ?_⟩ hbdd
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ (ψ r).1) (f' := fun r ↦ (ψ r).2.1) (s := I ∩ Ici 0)
    (fun r hr ↦ (hψ.sol.hasDerivAt_alpha hr.1).hasDerivWithinAt)
    (fun r hr ↦ by simpa [Real.norm_eq_abs] using hM r hr.1)
    (hψ.sol.convex.inter (convex_Ici 0)) ⟨hψ.sol.zero_mem, le_rfl⟩ ⟨hs, hs0⟩
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at hmvt
  exact norm_le_of_mem_invariantS_alpha_le (hψ.sol.mem_invariantS_of_zero h0 hs) hBα_nn
    (by have := abs_add_le ((ψ s).1 - (ψ 0).1) (ψ 0).1; rw [sub_add_cancel] at this
        linarith [mul_le_mul_of_nonneg_left (le_csSup hbdd hs) hM_nn])

/-- Global existence on `I = ℝ` (`univ`) for every maximal solution starting in `invariantS`
(Lemma `ld7`). -/
theorem lemma_ld7_global {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS) : I = univ := by
  by_cases htriv : IsTrivialSolitonODESol ψ I
  · exact ((lemma_l1_trivial_iff ha hψ (Or.inr h0)).mp
      ((isTrivialSolitonODESol_def ψ I).mp htriv).choose_spec).1
  · obtain ⟨M, hM⟩ := lemma_ld6_tau_bounded ha hψ h0 htriv
    have h0_rev : solitonTimeRev ψ 0 ∈ invariantS := by simpa [mem_invariantS_iff] using h0
    obtain ⟨M', hM'⟩ := lemma_ld6_tau_bounded ha hψ.timeRev h0_rev
      (mt isTrivialSolitonODESol_timeRev_iff.mp htriv)
    have hnb : ¬ BddBelow I := fun ⟨m, hm⟩ ↦ not_bddAbove_of_tau_bounded hψ.timeRev h0_rev hM'
      ⟨-m, fun s hs ↦ by linarith [hm (show -s ∈ I from hs)]⟩
    exact eq_univ_iff_forall.mpr fun s ↦ (le_or_gt 0 s).elim
      (fun hs0 ↦ hψ.sol.Ici_zero_subset_of_not_bddAbove (not_bddAbove_of_tau_bounded hψ h0 hM) hs0)
      fun hs0 ↦ hψ.sol.Iic_zero_subset_of_not_bddBelow hnb hs0.le

end

end Papers.arxiv_2101_07916
