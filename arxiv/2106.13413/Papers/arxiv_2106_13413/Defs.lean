module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Vladimir Uspenskij, "Is
   the free locally convex space $L(X)$ nuclear?", arXiv:2106.13413,
   https://arxiv.org/abs/2106.13413. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.HilbertEllipsoid
public import PaperLib.Analysis.LocallyConvex.DavisFigiel
public import PaperLib.Analysis.LocallyConvex.FreeLcs.Basic
public import PaperLib.Analysis.LocallyConvex.FreeLcs.Completeness
public import PaperLib.Analysis.LocallyConvex.FreeLcs.Embedding
public import PaperLib.Analysis.LocallyConvex.FreeLcs.Pseudometric
public import PaperLib.Analysis.LocallyConvex.MultiClass
public import PaperLib.Topology.Algebra.Group.Schwartz.Basic
public import PaperLib.Topology.Compactness.ParacompactDecomp
public import PaperLib.Topology.Compactness.ParacompactFan

/-!
# Definitions and Canonical Bridges for `arXiv:2106.13413`

This module defines the topological and locally convex predicates introduced in
Leiderman--Uspenskij (`arXiv:2106.13413`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`FreeLocallyConvexSpace`, `FreeAbelianTopologicalGroup`, `IsNuclearSpace`,
`IsSchwartzSpace`, `IsMultiHilbert`, `IsMultiReflexive`, `IsStronglyNuclearSpace`,
`IsSchwartzGroup`, `IsNuclearGroup`) and establishes equivalences with the paper's explicit
definitions (Definitions 1.2, 1.3, and 4.1).
-/

public section

namespace Papers.arxiv_2106_13413

universe u

open Filter Topology Pointwise Function
open scoped NNReal

/-! ### Topological predicates from Sections 2 and 4 -/

/-- A topological space `S` is a **non-trivial countable convergent sequence** if `S` consists
of an injective sequence `x : ℕ → S` converging to a distinct limit point `x₀ : S`.
Source correspondence: `main.tex`, Section 2, Fact 2.5. -/
def NonTrivialConvergentSeq (S : Type*) [TopologicalSpace S] : Prop :=
  ∃ (x : ℕ → S) (x₀ : S), Function.Injective x ∧ (∀ n : ℕ, x n ≠ x₀) ∧
    Tendsto x atTop (nhds x₀) ∧ ∀ s : S, s = x₀ ∨ s ∈ Set.range x

@[simp]
theorem nonTrivialConvergentSeq_def (S : Type*) [TopologicalSpace S] :
    NonTrivialConvergentSeq S =
      (∃ (x : ℕ → S) (x₀ : S), Function.Injective x ∧ (∀ n : ℕ, x n ≠ x₀) ∧
        Tendsto x atTop (nhds x₀) ∧ ∀ s : S, s = x₀ ∨ s ∈ Set.range x) := by
  unfold NonTrivialConvergentSeq
  rfl

/-- A Tychonoff space `X` is **projectively countable** if every metrizable image of `X` under a
continuous map is countable.
Source correspondence: `main.tex`, Section 2, Definition before Theorem 2.8. -/
def IsProjectivelyCountable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] (f : C(X, M)),
    (Set.range f).Countable

@[simp]
theorem isProjectivelyCountable_def (X : Type u) [TopologicalSpace X] :
    IsProjectivelyCountable X =
      (∀ (M : Type u) [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] (f : C(X, M)),
        (Set.range f).Countable) := by
  unfold IsProjectivelyCountable
  rfl

/-- A topological space `X` is a **$P$-space** if every countable intersection of open sets in `X`
is open.
Source correspondence: `main.tex`, Section 2, Definition before Theorem 2.8. -/
def IsPSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n : ℕ, IsOpen (U n)) → IsOpen (⋂ n : ℕ, U n)

@[simp]
theorem isPSpace_def (X : Type*) [TopologicalSpace X] :
    IsPSpace X = (∀ U : ℕ → Set X, (∀ n : ℕ, IsOpen (U n)) → IsOpen (⋂ n : ℕ, U n)) := by
  unfold IsPSpace
  rfl

/-- A Tychonoff space `X` is **cellular-Lindelöf** if for every pairwise disjoint family of
nonempty open subsets of `X`, there exists a Lindelöf subspace `L ⊆ X` meeting every member of
the family.
Source correspondence: `main.tex`, Section 2, Definition before Proposition 2.9. -/
def IsCellularLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X),
    (∀ i : ι, IsOpen (U i)) → (∀ i : ι, (U i).Nonempty) → Pairwise (Disjoint on U) →
    ∃ L : Set X, IsLindelof L ∧ ∀ i : ι, (L ∩ U i).Nonempty

@[simp]
theorem isCellularLindelof_def (X : Type u) [TopologicalSpace X] :
    IsCellularLindelof X =
      (∀ (ι : Type u) (U : ι → Set X),
        (∀ i : ι, IsOpen (U i)) → (∀ i : ι, (U i).Nonempty) → Pairwise (Disjoint on U) →
        ∃ L : Set X, IsLindelof L ∧ ∀ i : ι, (L ∩ U i).Nonempty) := by
  unfold IsCellularLindelof
  rfl

/-- A Tychonoff space `X` is **$QS$-pseudocompact** if there exists a countable sequence `(X_n)`
of Tychonoff pseudocompact spaces such that `X` is a continuous quotient of `Σ n : ℕ, X_n`.
Source correspondence: `main.tex`, Section 4, Definition before Theorem 4.7. -/
def IsQSPseudocompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : ℕ → Type u) (_ : ∀ n : ℕ, TopologicalSpace (Y n)),
    (∀ n : ℕ, T35Space (Y n) ∧ TopologicalSpace.IsPseudocompact (Y n)) ∧
    ∃ q : (Σ n : ℕ, Y n) → X, IsQuotientMap q

@[simp]
theorem isQSPseudocompact_def (X : Type u) [TopologicalSpace X] :
    IsQSPseudocompact X =
      (∃ (Y : ℕ → Type u) (_ : ∀ n : ℕ, TopologicalSpace (Y n)),
        (∀ n : ℕ, T35Space (Y n) ∧ TopologicalSpace.IsPseudocompact (Y n)) ∧
        ∃ q : (Σ n : ℕ, Y n) → X, IsQuotientMap q) := by
  unfold IsQSPseudocompact
  rfl

/-! ### Explicit Paper Definitions (Definitions 1.2, 1.3, 4.1) and Canonical Bridges -/

/-- Explicit series definition of a **nuclear linear operator** `u : E →L[ℝ] B` from a locally
convex space `E` to a Banach space `B`.
Source correspondence: `main.tex`, Section 1, Definition 1.2. -/
def IsNuclearMap {E B : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (u : E →L[ℝ] B) : Prop :=
  ∃ (lam : ℕ → ℝ) (f : ℕ → StrongDual ℝ E) (y : ℕ → B),
    Summable (fun n : ℕ ↦ |lam n|) ∧
    (∃ U ∈ nhds (0 : E), ∀ n : ℕ, ∀ x ∈ U, |f n x| ≤ 1) ∧
    Bornology.IsBounded (Set.range y) ∧
    ∀ x : E, HasSum (fun n : ℕ ↦ lam n • f n x • y n) (u x)

/-- Definition 1.2: on normed spaces, `IsNuclearMap u` coincides with
membership in `TauCeti.nuclearOperators ℝ E B`. -/
theorem isNuclearMap_iff_mem_nuclearOperators {E B : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (u : E →L[ℝ] B) :
    IsNuclearMap u ↔ u ∈ TauCeti.nuclearOperators ℝ E B := by
  constructor
  · rintro ⟨lam, f, y, hlam, ⟨U, hU, hfU⟩, hy_bdd, hsum⟩
    rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨R, hR⟩ := hy_bdd.subset_closedBall (0 : B)
    have hR' : ∀ n : ℕ, ‖y n‖ ≤ max R 1 := fun n ↦ by
      have hn : y n ∈ Metric.closedBall (0 : B) R := hR ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hn
      exact hn.trans (le_max_left R 1)
    have hRpos : (0 : ℝ) < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 2 / δ := fun n ↦ by
      refine ContinuousLinearMap.opNorm_le_bound (f n) (by positivity) fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let c : ℝ := (δ / 2) * ‖x‖⁻¹
        have hc_pos : 0 < c := by positivity
        have hcx_mem : c • x ∈ U := by
          apply hδU
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
          simp only [c, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
          linarith
        have h1 := hfU n (c • x) hcx_mem
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc_pos, ← Real.norm_eq_abs] at h1
        have hc_inv : c⁻¹ = (2 / δ) * ‖x‖ := by
          simp only [c, mul_inv, inv_inv, div_eq_mul_inv]
          ring
        rw [← hc_inv, ← mul_le_mul_iff_of_pos_left hc_pos, mul_inv_cancel₀ hc_pos.ne']
        exact h1
    refine ⟨fun n ↦ lam n • f n, y, ?_, fun x ↦ ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (hlam.mul_left ((2 / δ) * max R 1))
      dsimp only
      rw [norm_smul, Real.norm_eq_abs]
      calc |lam n| * ‖f n‖ * ‖y n‖ ≤ |lam n| * (2 / δ) * max R 1 := by
            gcongr
            · exact hf_norm n
            · exact hR' n
        _ = ((2 / δ) * max R 1) * |lam n| := by ring
    · simpa [smul_smul] using hsum x
  · rw [TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum]
    rintro ⟨a, f, y, ha, hf, hy, hsum⟩
    refine ⟨a, f, y, by simpa [Real.norm_eq_abs] using ha, ?_, ?_, hsum⟩
    · refine ⟨Metric.ball (0 : E) 1, Metric.ball_mem_nhds 0 zero_lt_one, fun n x hx ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hx
      calc |f n x| = ‖f n x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul (hf n) hx.le (norm_nonneg x) zero_le_one
        _ = 1 := mul_one 1
    · rw [isBounded_iff_forall_norm_le]
      exact ⟨1, by rintro _ ⟨n, rfl⟩; exact hy n⟩

/-- Explicit definition of a **nuclear locally convex space** `E` (Definition 1.2). -/
def IsNuclearLCS (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (u : E →L[ℝ] B),
    IsNuclearMap u

private theorem equicontSupSeminorm_bddAbove {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    (f : ℕ → StrongDual ℝ E) (U : Set E) (hU : U ∈ nhds (0 : E))
    (hfU : ∀ n : ℕ, ∀ x ∈ U, |f n x| ≤ 1) (x : E) :
    BddAbove (Set.range fun n : ℕ ↦ |f n x|) := by
  have hcont : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
  have h0 : (fun t : ℝ ↦ t • x) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp h0
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ_pos
  have hcxU : c • x ∈ U := hδ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    linarith)
  refine ⟨c⁻¹, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 := hfU n (c • x) hcxU
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc_pos] at h1
  rw [← mul_le_mul_iff_of_pos_left hc_pos, mul_inv_cancel₀ hc_pos.ne']
  exact h1

private noncomputable def equicontSupSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    (f : ℕ → StrongDual ℝ E) (U : Set E) (hU : U ∈ nhds (0 : E))
    (hfU : ∀ n : ℕ, ∀ x ∈ U, |f n x| ≤ 1) : Seminorm ℝ E :=
  Seminorm.of (fun x : E ↦ ⨆ n : ℕ, |f n x|)
    (fun x y ↦ by
      refine ciSup_le fun n ↦ ?_
      calc |f n (x + y)| = |f n x + f n y| := by rw [map_add]
        _ ≤ |f n x| + |f n y| := abs_add_le _ _
        _ ≤ (⨆ m : ℕ, |f m x|) + (⨆ m : ℕ, |f m y|) :=
            add_le_add (le_ciSup (equicontSupSeminorm_bddAbove f U hU hfU x) n)
              (le_ciSup (equicontSupSeminorm_bddAbove f U hU hfU y) n))
    (fun r x ↦ by
      rw [Real.norm_eq_abs]
      have heq : (fun n : ℕ ↦ |f n (r • x)|) = fun n : ℕ ↦ |r| * |f n x| := by
        ext n; rw [map_smul, smul_eq_mul, abs_mul]
      rw [heq, ← Real.mul_iSup_of_nonneg (abs_nonneg r)])

private theorem continuous_equicontSupSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (f : ℕ → StrongDual ℝ E) (U : Set E) (hU : U ∈ nhds (0 : E))
    (hfU : ∀ n : ℕ, ∀ x ∈ U, |f n x| ≤ 1) :
    Continuous (equicontSupSeminorm f U hU hfU) := by
  refine Seminorm.continuous' (r := 1) ?_
  filter_upwards [hU] with x hx
  rw [Seminorm.mem_closedBall_zero]
  exact ciSup_le fun n ↦ hfU n x hx

/-- Definition 1.2: `IsNuclearLCS E` is equivalent to
`IsNuclearSpace ℝ E`. -/
theorem isNuclearLCS_iff_isNuclearSpace (E : Type u) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    IsNuclearLCS E ↔ IsNuclearSpace ℝ E := by
  constructor
  · intro h
    rw [isNuclearSpace_iff_exists_smul]
    intro p hp
    let u₀ : E →L[ℝ] p.LocalCompletion := ⟨p.toLocalCompletion, p.continuous_toLocalCompletion hp⟩
    obtain ⟨lam, f, y, hlam, ⟨U, hU, hfU⟩, hy_bdd, hsum⟩ := h p.LocalCompletion u₀
    let q₀ : Seminorm ℝ E := equicontSupSeminorm f U hU hfU
    have hq₀_cont : Continuous q₀ := continuous_equicontSupSeminorm f U hU hfU
    let q : Seminorm ℝ E := p ⊔ q₀
    have hq_cont : Continuous q := hp.sup hq₀_cont
    have hpq : p ≤ (1 : ℝ≥0) • q := by
      intro x; simp [q, le_sup_left]
    have hfn_le : ∀ n : ℕ, ∀ x : E, ‖f n x‖ ≤ 1 * q x := fun n x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have h1 : |f n x| ≤ q₀ x := le_ciSup (equicontSupSeminorm_bddAbove f U hU hfU x) n
      exact h1.trans le_sup_right
    let f' : ℕ → StrongDual ℝ q.LocalCompletion :=
      fun n ↦ q.localCompletionLift (f n).toLinearMap 1 (hfn_le n)
    have hf'_eval : ∀ n : ℕ, ∀ x : E, f' n (q.toLocalCompletion x) = f n x :=
      fun n x ↦ q.localCompletionLift_apply_toLocalCompletion (f n).toLinearMap 1 (hfn_le n) x
    obtain ⟨R, hR⟩ := hy_bdd.subset_closedBall (0 : p.LocalCompletion)
    have hy_norm : ∀ n : ℕ, ‖y n‖ ≤ max R 1 := fun n ↦ by
      have hn : y n ∈ Metric.closedBall (0 : p.LocalCompletion) R := hR ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hn
      exact hn.trans (le_max_left R 1)
    have hterm_norm : ∀ (n : ℕ) (w : q.LocalCompletion),
        ‖lam n • f' n w • y n‖ ≤ |lam n| * ‖w‖ * max R 1 := fun n w ↦ by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hf'_w : |f' n w| ≤ 1 * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact q.norm_localCompletionLift_apply_le (f n).toLinearMap 1 (hfn_le n) w
      rw [one_mul] at hf'_w
      calc |lam n| * (|f' n w| * ‖y n‖) ≤ |lam n| * (‖w‖ * max R 1) := by
            gcongr
            exact hy_norm n
        _ = |lam n| * ‖w‖ * max R 1 := by ring
    have hsumm_w : ∀ w : q.LocalCompletion, Summable (fun n : ℕ ↦ lam n • f' n w • y n) := by
      intro w
      refine Summable.of_norm_bounded (g := fun n ↦ |lam n| * (‖w‖ * max R 1))
        (hlam.mul_right (‖w‖ * max R 1)) fun n ↦ ?_
      linarith [hterm_norm n w]
    let S : q.LocalCompletion → p.LocalCompletion := fun w ↦ ∑' n : ℕ, lam n • f' n w • y n
    have hS_cont : Continuous S := by
      rw [continuous_iff_continuousAt]
      intro z₀
      refine ContinuousOn.continuousAt ?_ (Metric.ball_mem_nhds z₀ zero_lt_one)
      refine continuousOn_tsum (u := fun n : ℕ ↦ |lam n| * ((‖z₀‖ + 1) * max R 1))
        (fun n ↦ ((f' n).continuous.smul continuous_const).const_smul (lam n) |>.continuousOn)
        (hlam.mul_right ((‖z₀‖ + 1) * max R 1)) fun n w hw ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_le : ‖w‖ ≤ ‖z₀‖ + 1 := by
        calc ‖w‖ = ‖(w - z₀) + z₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := add_comm 1 ‖z₀‖
      have hpos_R : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right R 1)
      calc ‖lam n • f' n w • y n‖ ≤ |lam n| * ‖w‖ * max R 1 := hterm_norm n w
        _ ≤ |lam n| * (‖z₀‖ + 1) * max R 1 := by gcongr
        _ = |lam n| * ((‖z₀‖ + 1) * max R 1) := by ring
    have hS_eq : ∀ z : q.LocalCompletion, S z = Seminorm.localLinking hpq z := by
      intro z
      refine Seminorm.localCompletionInduction z
        (isClosed_eq hS_cont (Seminorm.localLinking hpq).continuous) fun x ↦ ?_
      simp only [S, hf'_eval, Seminorm.localLinking_apply_toLocalCompletion]
      exact (hsum x).tsum_eq
    have hmap : IsNuclearMap (Seminorm.localLinking hpq) := by
      refine ⟨lam, f', y, hlam, ?_, hy_bdd, fun z ↦ ?_⟩
      · refine ⟨Metric.closedBall (0 : q.LocalCompletion) 1,
          Metric.closedBall_mem_nhds 0 zero_lt_one, fun n z hz ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [← Real.norm_eq_abs]
        calc ‖f' n z‖ ≤ 1 * ‖z‖ :=
              q.norm_localCompletionLift_apply_le (f n).toLinearMap 1 (hfn_le n) z
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := mul_one 1
      · rw [← hS_eq z]
        exact (hsumm_w z).hasSum
    exact ⟨q, hq_cont, 1, hpq, (isNuclearMap_iff_mem_nuclearOperators _).mp hmap⟩
  · intro h B _ _ _ u
    rw [isNuclearSpace_iff_exists_smul] at h
    let p : Seminorm ℝ E := (normSeminorm ℝ B).comp u.toLinearMap
    have hp : Continuous p := continuous_norm.comp u.continuous
    obtain ⟨q, hq_cont, C, hpq, hlink⟩ := h p hp
    have hu_le : ∀ x : E, ‖u x‖ ≤ 1 * p x := fun x ↦ by
      simp [p, Seminorm.comp_apply, coe_normSeminorm]
    let u_lift : p.LocalCompletion →L[ℝ] B := p.localCompletionLift u.toLinearMap 1 hu_le
    let Φ : q.LocalCompletion →L[ℝ] B := u_lift.comp (Seminorm.localLinking hpq)
    have hΦ_nuc : Φ ∈ TauCeti.nuclearOperators ℝ q.LocalCompletion B :=
      TauCeti.comp_left_mem_nuclearOperators u_lift hlink
    obtain ⟨a, f', y, ha, hf', hy, hsum⟩ :=
      (TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum).mp hΦ_nuc
    let ιq : E →L[ℝ] q.LocalCompletion :=
      ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq_cont⟩
    refine ⟨a, fun n ↦ (f' n).comp ιq, y, by simpa [Real.norm_eq_abs] using ha, ?_, ?_, fun x ↦ ?_⟩
    · refine ⟨ιq ⁻¹' Metric.ball (0 : q.LocalCompletion) 1,
        ιq.continuous.continuousAt.preimage_mem_nhds
          (by simpa using Metric.ball_mem_nhds 0 zero_lt_one),
        fun n x hx ↦ ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
      simp only [ContinuousLinearMap.comp_apply]
      calc |f' n (ιq x)| = ‖f' n (ιq x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f' n‖ * ‖ιq x‖ := (f' n).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul (hf' n) hx.le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    · rw [isBounded_iff_forall_norm_le]
      exact ⟨1, by rintro _ ⟨n, rfl⟩; exact hy n⟩
    · have hu_x : u x = Φ (ιq x) := by
        simp only [Φ, u_lift, ιq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
          Seminorm.localLinking_apply_toLocalCompletion,
          Seminorm.localCompletionLift_apply_toLocalCompletion, ContinuousLinearMap.coe_coe]
      rw [hu_x]
      simpa [ιq] using hsum (ιq x)

/-- Explicit definition of a **Schwartz locally convex space** `E` via conditions (a) and (b) of
Definition 1.3. -/
def IsSchwartzLCS (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  (∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (u : E →L[ℝ] B),
    IsCompactOperator u) ∧
  (∀ U ∈ nhds (0 : E), ∃ V ∈ nhds (0 : E), ∀ r : ℝ, 0 < r →
    ∃ F : Finset E, V ⊆ (F : Set E) + r • U)

/-- Definition 1.3: Conditions (a) and (b) are each equivalent to
`IsSchwartzSpace ℝ E`. -/
theorem isSchwartzLCS_iff_isSchwartzSpace (E : Type u) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] :
    IsSchwartzLCS E ↔ IsSchwartzSpace ℝ E := by
  constructor
  · rintro ⟨ha, _⟩
    exact (isSchwartzSpace_iff_forall_clm_isCompactOperator).mpr ha
  · intro h
    exact ⟨fun B _ _ _ u ↦ h.isCompactOperator_of_clm u,
      (isSchwartzSpace_iff_precompact_nhds).mp h⟩

/-- Explicit definition of a **Schwartz abelian topological group** `G` (Definition 4.1). -/
def IsSchwartzAbelianGroup (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ nhds (0 : G), ∃ V ∈ nhds (0 : G), ∃ F : ℕ → Finset G,
    ∀ n : ℕ, V ⊆ (F n : Set G) + AddCommGroup.nsmulShrink U n

/-- Definition 4.1: `IsSchwartzAbelianGroup G` is equivalent to
`IsSchwartzGroup G`. -/
theorem isSchwartzAbelianGroup_iff_isSchwartzGroup (G : Type*) [AddCommGroup G]
    [TopologicalSpace G] :
    IsSchwartzAbelianGroup G ↔ IsSchwartzGroup G := by
  rw [isSchwartzGroup_iff_pos]
  constructor
  · intro h U hU
    obtain ⟨V, hV, F, hVF⟩ := h U hU
    exact ⟨V, hV, fun n _ ↦ ⟨F n, hVF n⟩⟩
  · intro h U hU
    obtain ⟨V, hV, hVF⟩ := h U hU
    classical
    refine ⟨V, hV, fun n ↦ if hn : 1 ≤ n then Classical.choose (hVF n hn) else {0}, fun n ↦ ?_⟩
    dsimp only
    split_ifs with hn
    · exact Classical.choose_spec (hVF n hn)
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [AddCommGroup.nsmulShrink_zero]
      intro x _
      exact ⟨0, by simp, x, Set.mem_univ x, zero_add x⟩

end Papers.arxiv_2106_13413
