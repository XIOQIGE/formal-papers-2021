module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Hu, Thomas Machon, "Stability of
   highly-twisted Skyrmions from contact topology", arXiv:2102.13126 (v1),
   https://arxiv.org/abs/2102.13126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13126.NodalIsotopy
public import Papers.arxiv_2102_13126.SkyrmionWitnesses

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The $\mathbb{N}$ Twist Invariant, Exact Nodal Component Counts, and Joint Non-Vacuity Witnesses

This module completes the formalization of Yichen Hu and Thomas Machon, *"Stability of
highly-twisted Skyrmions from contact topology"* (`arXiv:2102.13126v1`, `main.tex:155, 240-253`,
``, ``), under standard Lean axioms:

1. **The $\mathbb{N}$ nodal-curve topological invariant (`main.tex:155, 245`)**:
   `nodalCurveCount S v := Nat.card (ConnectedComponents (nodalZeroSet S v))` is invariant under
   any chirality-preserving isolated Skyrmion deformation (`nodalCurveCount_invariant`),
   obstructing any transition between configurations with distinct nodal counts—including
   same-charge transitions $n \to n \pm 2m$
   (`no_chirality_preserving_transition_of_nodalCurveCount_ne`).
2. **Exact component counts on concentric nodal spheres and canonical witnesses**:
   `nodalCurveCount_concentricSpheres` evaluates `nodalCurveCount` on any nested family of $n$
   concentric equatorial circles, yielding `nodalCurveCount_isolatedPiSkyrmion` ($n = 1$) and
   `nodalCurveCount_smoothSkyrmionium` ($n = 2$), together with
   `smoothSkyrmionium_separated_from_vacuum` showing explicitly that the zero-charge
   $2\pi$-Skyrmionium cannot deform smoothly to the uniform vacuum without a zero of $V_z$ and
   the Bloch helicity.
3. **Unconditional non-degenerate joint-hypothesis witnesses**:
   `nonvacuity_structural_stability_nodal_isotopy` and `nonvacuity_exists_cylindrical_gray_isotopy`
   exhibit a genuinely time-varying smooth isolated chiral Skyrmion family (`V 1 ≠ V 0`)
   satisfying all hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2102_13126.nodalCurveCount`
- `Papers.arxiv_2102_13126.nodalCurveCount_invariant`
- `Papers.arxiv_2102_13126.no_chirality_preserving_transition_of_nodalCurveCount_ne`
- `Papers.arxiv_2102_13126.nodalCurveCount_concentricSpheres`
- `Papers.arxiv_2102_13126.nodalCurveCount_isolatedPiSkyrmion`
- `Papers.arxiv_2102_13126.nodalCurveCount_smoothSkyrmionium`
- `Papers.arxiv_2102_13126.smoothSkyrmionium_separated_from_vacuum`
- `Papers.arxiv_2102_13126.nonvacuity_structural_stability_nodal_isotopy`
- `Papers.arxiv_2102_13126.nonvacuity_exists_cylindrical_gray_isotopy`

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:155, 240-245`, ``, ``: `nodalCurveCount`,
  `nodalCurveCount_invariant`, `no_chirality_preserving_transition_of_nodalCurveCount_ne`,
  `nodalCurveCount_concentricSpheres`, `nodalCurveCount_isolatedPiSkyrmion`,
  `nodalCurveCount_smoothSkyrmionium`, `smoothSkyrmionium_separated_from_vacuum`.
- `main.tex:213-220, 240-241`: `nonvacuity_structural_stability_nodal_isotopy`,
  `nonvacuity_exists_cylindrical_gray_isotopy`.

## Formalization notes

None in this module; see `Papers/arxiv_2102_13126/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open Filter Function Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. The $\mathbb{N}$ nodal-curve topological invariant -/

/-- The $\mathbb{N}$-valued topological invariant counting connected components of the interior
equatorial nodal locus `nodalZeroSet S v = {p ∈ S | v p 2 = 0}`. -/
def nodalCurveCount (S : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℕ :=
  Nat.card (ConnectedComponents (nodalZeroSet S v))

/-- Definitional unfolding of `nodalCurveCount`. -/
theorem nodalCurveCount_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    nodalCurveCount S v = Nat.card (ConnectedComponents (nodalZeroSet S v)) := by rfl

/-- **Invariance of the $\mathbb{N}$ twist invariant (`main.tex:155, 245`)**: under any smooth
chirality-preserving deformation of an isolated chiral Skyrmion on `t ∈ [0, 1]`,
`nodalCurveCount (S t) (v t)` remains constant. -/
theorem nodalCurveCount_invariant
    (M S₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (S : ℝ → Opens (EuclideanSpace ℝ (Fin 2))) (hS0 : S 0 = S₀) (σ : ℝ)
    (f : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
    (hf_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ f q.1 q.2))
    (hf0 : f 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞)
    (hfS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M, (f t p).1 ∈ S t ↔ p.1 ∈ S₀)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hv_smooth : ContDiffOn ℝ ∞ (Function.uncurry v)
      (Set.univ ×ˢ (M : Set (EuclideanSpace ℝ (Fin 2)))))
    (hiso : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsIsolatedChiralSkyrmionPole M (S t) σ (v t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, nodalCurveCount (S t) (v t) = nodalCurveCount S₀ (v 0) := by
  obtain ⟨_, _, _, _, hcomp⟩ := structural_stability_nodal_isotopy M S₀ S hS0 σ f
    hf_smooth hf0 hfS v hv_smooth hiso
  intro t ht
  obtain ⟨e⟩ := (hcomp.2 t ht).2.2.2.2.1
  exact Nat.card_congr e.symm

/-- **Obstruction to changing twist number under chirality-preserving deformations
(`main.tex:245`)**: if two isolated chiral Skyrmion configurations have distinct nodal component
counts (including same-charge pairs with $n_1 \equiv n_2 \pmod 2$), no smooth homotopy preserving
isolatedness and non-vanishing Bloch helicity can deform one into the other. -/
theorem no_chirality_preserving_transition_of_nodalCurveCount_ne
    (M S₀ S₁ : Opens (EuclideanSpace ℝ (Fin 2)))
    (S : ℝ → Opens (EuclideanSpace ℝ (Fin 2))) (hS0 : S 0 = S₀) (hS1 : S 1 = S₁) (σ : ℝ)
    (v₀ v₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hne : nodalCurveCount S₀ v₀ ≠ nodalCurveCount S₁ v₁) :
    ¬ ∃ (f : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
        (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ f q.1 q.2) ∧
        f 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M, (f t p).1 ∈ S t ↔ p.1 ∈ S₀) ∧
        ContDiffOn ℝ ∞ (Function.uncurry v)
          (Set.univ ×ˢ (M : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        v 0 = v₀ ∧ v 1 = v₁ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, IsIsolatedChiralSkyrmionPole M (S t) σ (v t)) := by
  rintro ⟨f, v, hf_sm, hf0, hfS, hv_sm, hv0, hv1, hiso⟩
  have heq := nodalCurveCount_invariant M S₀ S hS0 σ f hf_sm hf0 hfS v hv_sm hiso 1
    ⟨zero_le_one, le_rfl⟩
  rw [hS1, hv0, hv1] at heq
  exact hne heq.symm

/-! ### 2. Exact component counts for concentric equatorial nodal circles -/

private lemma real_norm_sq_euc2' (p : Euc2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma pos_of_strictMono_nat'' {r : ℕ → ℝ} {n : ℕ} (hr1 : 0 < r 1)
    (hr_mono : ∀ j, 1 ≤ j → j < n → r j < r (j + 1)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < r j := by
  induction j, hj1 using Nat.le_induction with
  | base => exact hr1
  | succ m hm ih => exact (ih (by omega)).trans (hr_mono m hm hjn)

private lemma le_of_strictMono_nat'' {r : ℕ → ℝ} {n : ℕ}
    (hr_mono : ∀ j, 1 ≤ j → j < n → r j < r (j + 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) : r a ≤ r b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (hr_mono m (ha.trans hm) hbn).le

/-- When `nodalZeroSet S v` consists of `n` disjoint concentric circles of strictly increasing
radii `0 < r 1 < ... < r n`, `nodalCurveCount S v = n`. -/
theorem nodalCurveCount_concentricSpheres
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {r : ℕ → ℝ}
    (hr1 : 0 < r 1)
    (hr_mono : ∀ j, 1 ≤ j → j < n → r j < r (j + 1))
    (hset : nodalZeroSet S v =
      ⋃ j ∈ Finset.Icc 1 n, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r j)) :
    nodalCurveCount S v = n := by
  rw [nodalCurveCount_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h_empty : nodalZeroSet S v = ∅ := by
      rw [hset]; simp
    have : IsEmpty (nodalZeroSet S v) := by rw [h_empty]; infer_instance
    have : IsEmpty (ConnectedComponents (nodalZeroSet S v)) :=
      ⟨fun c ↦ Quotient.inductionOn' c fun x ↦ isEmptyElim x⟩
    simp
  · let pt : Fin n → Euc2 := fun j ↦ toLp 2 ![r (j.1 + 1), 0]
    have hpt_norm (j : Fin n) : ‖pt j‖ = r (j.1 + 1) := by
      have hrj := pos_of_strictMono_nat'' hr1 hr_mono (by omega) j.isLt
      rw [← sq_eq_sq₀ (norm_nonneg _) hrj.le, real_norm_sq_euc2']
      simp [pt]
    have hpt_mem (j : Fin n) : pt j ∈ nodalZeroSet S v := by
      rw [hset, Set.mem_iUnion₂]
      refine ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, ?_⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hpt_norm j
    let φ : Fin n → ConnectedComponents (nodalZeroSet S v) :=
      fun j ↦ ConnectedComponents.mk ⟨pt j, hpt_mem j⟩
    have hsep : ∀ j₁ j₂ : Fin n, j₁.1 < j₂.1 → φ j₁ ≠ φ j₂ := by
      intro j₁ j₂ hlt hφ
      have hlt_n : j₁.1 + 1 < n := by omega
      have hr_lt := hr_mono (j₁.1 + 1) (by omega) hlt_n
      let m : ℝ := (r (j₁.1 + 1) + r (j₁.1 + 2)) / 2
      have hm_lo : r (j₁.1 + 1) < m := by dsimp only [m]; linarith
      have hm_hi : m < r (j₁.1 + 2) := by dsimp only [m]; linarith
      let U : Set (nodalZeroSet S v) := {x | ‖x.1‖ < m}
      have hU_eq : U = {x : nodalZeroSet S v | ‖x.1‖ ≤ m} := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        refine ⟨fun hx ↦ hx.le, fun hx ↦ ?_⟩
        have hx_mem : x.1 ∈ ⋃ j ∈ Finset.Icc 1 n, Metric.sphere (0 : Euc2) (r j) := by
          simpa [hset] using x.2
        rw [Set.mem_iUnion₂] at hx_mem
        obtain ⟨k, hk, hxk⟩ := hx_mem
        rw [Finset.mem_Icc] at hk
        have hxk_norm : ‖x.1‖ = r k := by simpa [Metric.mem_sphere, dist_zero_right] using hxk
        rcases le_or_gt k (j₁.1 + 1) with hk_le | hk_gt
        · have hrk := le_of_strictMono_nat'' hr_mono hk.1 hk_le (by omega)
          rw [hxk_norm]; exact hrk.trans_lt hm_lo
        · have hk_ge : j₁.1 + 2 ≤ k := by omega
          have hrk := le_of_strictMono_nat'' hr_mono (by omega) hk_ge hk.2
          exfalso; linarith [hxk_norm ▸ hx, hm_hi.trans_le hrk]
      have hU_clopen : IsClopen U := by
        refine ⟨?_, isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const⟩
        rw [hU_eq]
        exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
      have h1_mem : (⟨pt j₁, hpt_mem j₁⟩ : nodalZeroSet S v) ∈ U := by
        change ‖pt j₁‖ < m; rw [hpt_norm j₁]; exact hm_lo
      have hcc_eq :
          connectedComponent (⟨pt j₁, hpt_mem j₁⟩ : nodalZeroSet S v) =
            connectedComponent (⟨pt j₂, hpt_mem j₂⟩ : nodalZeroSet S v) :=
        Quotient.exact hφ
      have h2_cc : (⟨pt j₂, hpt_mem j₂⟩ : nodalZeroSet S v) ∈
          connectedComponent (⟨pt j₁, hpt_mem j₁⟩ : nodalZeroSet S v) :=
        hcc_eq ▸ mem_connectedComponent
      have h2_mem : (⟨pt j₂, hpt_mem j₂⟩ : nodalZeroSet S v) ∈ U :=
        hU_clopen.connectedComponent_subset h1_mem h2_cc
      change ‖pt j₂‖ < m at h2_mem
      rw [hpt_norm j₂] at h2_mem
      have hle := le_of_strictMono_nat'' hr_mono (by omega) (by omega : j₁.1 + 2 ≤ j₂.1 + 1)
        j₂.isLt
      linarith
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro j₁ j₂ hφ
        rcases lt_trichotomy j₁.1 j₂.1 with h | h | h
        · exact absurd hφ (hsep j₁ j₂ h)
        · exact Fin.ext h
        · exact absurd hφ.symm (hsep j₂ j₁ h)
      · intro c
        refine Quotient.inductionOn' c fun x ↦ ?_
        have hx_mem : x.1 ∈ ⋃ j ∈ Finset.Icc 1 n, Metric.sphere (0 : Euc2) (r j) := by
          simpa [hset] using x.2
        rw [Set.mem_iUnion₂] at hx_mem
        obtain ⟨k, hk, hxk⟩ := hx_mem
        rw [Finset.mem_Icc] at hk
        let j : Fin n := ⟨k - 1, by omega⟩
        have hj_eq : j.1 + 1 = k := Nat.sub_add_cancel hk.1
        have hrank : 1 < Module.rank ℝ Euc2 := by
          have hb : Module.rank ℝ Euc2 = (2 : ℕ) := by
            simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_rank ℝ Euc2).symm
          rw [hb]
          norm_num
        have hconn :=
          isConnected_sphere hrank (0 : Euc2) (pos_of_strictMono_nat'' hr1 hr_mono hk.1 hk.2).le
        let T : Set (nodalZeroSet S v) :=
          (Subtype.val : nodalZeroSet S v → Euc2) ⁻¹' Metric.sphere (0 : Euc2) (r k)
        have hT_img : Subtype.val '' T = Metric.sphere (0 : Euc2) (r k) := by
          ext y
          refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ?_⟩
          have hy_nod : y ∈ nodalZeroSet S v := by
            rw [hset, Set.mem_iUnion₂]
            exact ⟨k, Finset.mem_Icc.mpr hk, hy⟩
          exact ⟨⟨y, hy_nod⟩, hy, rfl⟩
        have hT_pre : IsPreconnected T :=
          Topology.IsInducing.subtypeVal.isPreconnected_image.mp
            (by rw [hT_img]; exact hconn.isPreconnected)
        have hxT : x ∈ T := hxk
        have hptT : (⟨pt j, hpt_mem j⟩ : nodalZeroSet S v) ∈ T := by
          change pt j ∈ Metric.sphere (0 : Euc2) (r k)
          rw [Metric.mem_sphere, dist_zero_right, hpt_norm j, hj_eq]
        have hcc : (⟨pt j, hpt_mem j⟩ : nodalZeroSet S v) ∈ connectedComponent x :=
          hT_pre.subset_connectedComponent hxT hptT
        exact ⟨j, Quotient.sound (connectedComponent_eq hcc).symm⟩
    simpa [Nat.card_fin] using Nat.card_congr (Equiv.ofBijective φ hbij).symm

/-! ### 3. Exact nodal counts for `isolatedPiSkyrmion` and `smoothSkyrmionium` -/

private lemma strictMonoOn_expNegInvGlue : StrictMonoOn expNegInvGlue (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    (expNegInvGlue.contDiff (n := 1)).continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(expNegInvGlue.hasDerivAt x).deriv]
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr hx)) (expNegInvGlue.pos_of_pos hx)

private lemma strictMonoOn_piSkyrmion_profile :
    StrictMonoOn (fun s : ℝ ↦ s - expNegInvGlue (1 - s) ^ 2) (Set.Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hb_lt : expNegInvGlue (1 - s₂) < expNegInvGlue (1 - s₁) :=
    strictMonoOn_expNegInvGlue (sub_nonneg.mpr hs₂.2) (sub_nonneg.mpr hs₁.2) (by linarith)
  have hsq : expNegInvGlue (1 - s₂) ^ 2 < expNegInvGlue (1 - s₁) ^ 2 :=
    sq_lt_sq' (by linarith [expNegInvGlue.nonneg (1 - s₂), expNegInvGlue.nonneg (1 - s₁)]) hb_lt
  linarith

/-- **Exact nodal component count of `isolatedPiSkyrmion` ($n = 1$)**: `isolatedPiSkyrmion` has a
unique equatorial nodal circle inside `Metric.ball 0 1`, so
`nodalCurveCount (Metric.ball 0 1) isolatedPiSkyrmion = 1`. -/
theorem nodalCurveCount_isolatedPiSkyrmion :
    nodalCurveCount (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) isolatedPiSkyrmion = 1 := by
  let g : ℝ → ℝ := fun s ↦ s - expNegInvGlue (1 - s) ^ 2
  have hg_cont : Continuous g :=
    continuous_id.sub
      (((expNegInvGlue.contDiff (n :=
        1)).continuous.comp (continuous_const.sub continuous_id)).pow 2)
  have hg0 : g 0 < 0 := by
    simp only [g, sub_zero, zero_sub]
    exact neg_lt_zero.mpr (sq_pos_of_pos (expNegInvGlue.pos_of_pos zero_lt_one))
  have hg1 : 0 < g 1 := by simp [g, expNegInvGlue.zero_of_nonpos le_rfl]
  obtain ⟨s₀, hs₀_mem, hs₀⟩ :=
    intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1.le⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h ↦ hg0.ne (h ▸ hs₀)
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_mem.2 fun h ↦ hg1.ne' (h ▸ hs₀)
  let r : ℕ → ℝ := fun _ ↦ Real.sqrt s₀
  have hr1 : 0 < r 1 := Real.sqrt_pos.mpr hs₀_pos
  have hset : nodalZeroSet (Metric.ball (0 : Euc2) 1) isolatedPiSkyrmion =
      ⋃ j ∈ Finset.Icc 1 1, Metric.sphere (0 : Euc2) (r j) := by
    ext p
    simp only [Finset.Icc_self, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
      mem_nodalZeroSet_iff, Metric.mem_ball, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨hp1, hpz⟩
      have hs_lt : p 0 ^ 2 + p 1 ^ 2 < 1 := by
        rw [← real_norm_sq_euc2']; nlinarith [norm_nonneg p]
      have hden_pos : 0 < p 0 ^ 2 + p 1 ^ 2 + expNegInvGlue (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 :=
        add_pos_of_nonneg_of_pos (by positivity)
          (sq_pos_of_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hs_lt)))
      rw [isolatedPiSkyrmion_def, stereographicBlochField_apply_two, div_eq_zero_iff] at hpz
      have hg_p : g (p 0 ^ 2 + p 1 ^ 2) = 0 := hpz.resolve_right hden_pos.ne'
      have hs_eq : p 0 ^ 2 + p 1 ^ 2 = s₀ :=
        strictMonoOn_piSkyrmion_profile.injOn ⟨by positivity,
          hs_lt.le⟩ hs₀_mem (hg_p.trans hs₀.symm)
      rw [← sq_eq_sq₀ (norm_nonneg p) hr1.le, real_norm_sq_euc2', Real.sq_sqrt hs₀_pos.le, hs_eq]
    · intro hp
      have hs_eq : p 0 ^ 2 + p 1 ^ 2 = s₀ := by
        rw [← real_norm_sq_euc2', hp, Real.sq_sqrt hs₀_pos.le]
      refine ⟨?_, ?_⟩
      · rw [hp, ← sq_lt_sq₀ hr1.le zero_le_one, Real.sq_sqrt hs₀_pos.le, one_pow]; exact hs₀_lt1
      · rw [isolatedPiSkyrmion_def, stereographicBlochField_apply_two, hs_eq]
        change g s₀ / _ = 0
        rw [hs₀, zero_div]
  exact nodalCurveCount_concentricSpheres hr1 (fun _ _ hj ↦ by omega) hset

private lemma steepTransition_at_half {M : ℝ} (hM : 0 < M) :
    expNegInvGlue ((1 / 2 : ℝ) / M) /
        (expNegInvGlue ((1 / 2 : ℝ) / M) + expNegInvGlue ((1 - 1 / 2 : ℝ) / M)) =
      1 / 2 := by
  have h1 : (1 - (1 / 2 : ℝ)) / M = (1 / 2 : ℝ) / M := by ring
  have hp := expNegInvGlue.pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hM)
  rw [h1]
  field_simp [hp.ne']
  ring

private lemma strictMonoOn_steepTransition_raw {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (fun s ↦ expNegInvGlue (s / M) /
      (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M))) (Set.Icc 0 1) := by
  let u : ℝ → ℝ := fun s ↦
    expNegInvGlue (s / M) / (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M))
  have hden (s : ℝ) : 0 < expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M) := by
    by_cases hs : 0 < s
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (div_pos hs hM))
        (expNegInvGlue.nonneg _)
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
        (expNegInvGlue.pos_of_pos (div_pos (by linarith) hM))
  have hcont : ContinuousOn u (Set.Icc 0 1) :=
    (((expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.div_const M)).div
      (((expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.div_const M)).add
        ((expNegInvGlue.contDiff (n := 1)).continuous.comp
          ((continuous_const.sub continuous_id).div_const M)))
      (fun s ↦ (hden s).ne')).continuousOn
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro s hs
  rw [interior_Icc] at hs
  have ha_pos : 0 < expNegInvGlue (s / M) := expNegInvGlue.pos_of_pos (div_pos hs.1 hM)
  have hb_pos : 0 < expNegInvGlue ((1 - s) / M) :=
    expNegInvGlue.pos_of_pos (div_pos (sub_pos.mpr hs.2) hM)
  have ha_d : HasDerivAt (fun t ↦ expNegInvGlue (t / M))
      ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹) s := by
    have h1 : HasDerivAt (fun t ↦ t / M) M⁻¹ s := by
      simpa [one_div] using (hasDerivAt_id s).div_const M
    exact (expNegInvGlue.hasDerivAt (s / M)).comp s h1
  have hb_d : HasDerivAt (fun t ↦ expNegInvGlue ((1 - t) / M))
      (((1 - s) / M)⁻¹ ^ 2 * expNegInvGlue ((1 - s) / M) * (-M⁻¹)) s := by
    have h1 : HasDerivAt (fun t ↦ (1 - t) / M) (-M⁻¹) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const M).congr_deriv (by ring)
    exact (expNegInvGlue.hasDerivAt ((1 - s) / M)).comp s h1
  have hu_d : HasDerivAt u
      (((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹ *
          (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M)) -
        expNegInvGlue (s / M) *
          ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹ +
            ((1 - s) / M)⁻¹ ^ 2 * expNegInvGlue ((1 - s) / M) * -M⁻¹)) /
        (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M)) ^ 2) s :=
    ha_d.div (ha_d.add hb_d) (hden s).ne'
  rw [hu_d.deriv]
  have hnum_pos : 0 <
      ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹) *
          (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M)) -
        expNegInvGlue (s / M) *
          ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹ +
            ((1 - s) / M)⁻¹ ^ 2 * expNegInvGlue ((1 - s) / M) * -M⁻¹) := by
    have hsimp :
        ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹) *
            (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M)) -
          expNegInvGlue (s / M) *
            ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * M⁻¹ +
              ((1 - s) / M)⁻¹ ^ 2 * expNegInvGlue ((1 - s) / M) * -M⁻¹) =
          expNegInvGlue (s / M) * expNegInvGlue ((1 - s) / M) * M⁻¹ *
            ((s / M)⁻¹ ^ 2 + ((1 - s) / M)⁻¹ ^ 2) := by ring
    rw [hsimp]
    exact mul_pos (mul_pos (mul_pos ha_pos hb_pos) (inv_pos.mpr hM))
      (add_pos (sq_pos_of_pos (inv_pos.mpr (div_pos hs.1 hM)))
        (sq_pos_of_pos (inv_pos.mpr (div_pos (sub_pos.mpr hs.2) hM))))
  exact div_pos hnum_pos (sq_pos_of_pos (hden s))

private lemma smoothSkyrmionium_nodal_iff (p : Euc2) :
    smoothSkyrmionium p 2 = 0 ↔
      let u : ℝ → ℝ := fun s ↦
        expNegInvGlue (s / 64) / (expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64))
      let s := p 0 ^ 2 + p 1 ^ 2
      Real.cos (Real.pi / 4 + 3 * Real.pi / 4 * u s) ^ 2 = s / (1 + s) := by
  let u : ℝ → ℝ := fun s ↦
    expNegInvGlue (s / 64) / (expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64))
  let s := p 0 ^ 2 + p 1 ^ 2
  let θ := Real.pi / 4 + 3 * Real.pi / 4 * u s
  have hs0 : 0 ≤ s := by positivity
  have hden_pos : 0 < Real.cos θ ^ 2 + s * Real.sin θ ^ 2 := by
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · have hu0 : u s = 0 := by
        simp [u, ← hs_zero, expNegInvGlue.zero_of_nonpos le_rfl]
      have hθ0 : θ = Real.pi / 4 := by dsimp only [θ]; rw [hu0]; ring
      rw [hθ0, Real.cos_pi_div_four]
      positivity
    · by_cases hc : Real.cos θ = 0
      · have hsc := Real.sin_sq_add_cos_sq θ
        rw [hc, zero_pow two_ne_zero, add_zero] at hsc
        rw [hc, zero_pow two_ne_zero, hsc, zero_add, mul_one]
        exact hs_pos
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (mul_nonneg hs0 (sq_nonneg _))
  have hs1 : (1 + s) ≠ 0 := by linarith
  have hcos_eq : Real.cos θ ^ 2 - s * Real.sin θ ^ 2 =
      (1 + s) * (Real.cos θ ^ 2 - s / (1 + s)) := by
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hs1]
    linear_combination -s * hsc
  rw [smoothSkyrmionium_def, rationalPairField_apply_two]
  change (Real.cos θ ^ 2 - s * Real.sin θ ^ 2) / (Real.cos θ ^ 2 + s * Real.sin θ ^ 2) = 0 ↔
    Real.cos θ ^ 2 = s / (1 + s)
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne', hcos_eq, mul_eq_zero, or_iff_right hs1,
    sub_eq_zero]

private def skyrmioniumU (s : ℝ) : ℝ :=
  expNegInvGlue (s / 64) / (expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64))

private def skyrmioniumθ (s : ℝ) : ℝ :=
  Real.pi / 4 + 3 * Real.pi / 4 * skyrmioniumU s

private def skyrmioniumF (s : ℝ) : ℝ :=
  Real.cos (skyrmioniumθ s) ^ 2 - s / (1 + s)

private lemma skyrmioniumU_den_pos (s : ℝ) :
    0 < expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64) := by
  have hM : (0 : ℝ) < 64 := by norm_num
  by_cases hs : 0 < s
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (div_pos hs hM))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (div_pos (by linarith) hM))

private lemma skyrmioniumU_continuous : Continuous skyrmioniumU :=
  ((expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.div_const 64)).div
    (((expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.div_const 64)).add
      ((expNegInvGlue.contDiff (n := 1)).continuous.comp
        ((continuous_const.sub continuous_id).div_const 64)))
    fun s ↦ (skyrmioniumU_den_pos s).ne'

private lemma skyrmioniumU_strictMonoOn : StrictMonoOn skyrmioniumU (Set.Icc 0 1) :=
  strictMonoOn_steepTransition_raw (by norm_num)

private lemma skyrmioniumU_zero : skyrmioniumU 0 = 0 := by
  simp [skyrmioniumU, expNegInvGlue.zero_of_nonpos le_rfl]

private lemma skyrmioniumU_one : skyrmioniumU 1 = 1 := by
  have hp : 0 < expNegInvGlue ((1 : ℝ) / 64) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [show skyrmioniumU 1 = expNegInvGlue ((1 : ℝ) / 64) /
      (expNegInvGlue ((1 : ℝ) / 64) + expNegInvGlue ((1 - 1 : ℝ) / 64)) from rfl,
    show (1 - 1 : ℝ) / 64 = 0 by norm_num, expNegInvGlue.zero_of_nonpos le_rfl,
    add_zero, div_self hp.ne']

private lemma skyrmioniumU_half : skyrmioniumU (1 / 2) = 1 / 2 :=
  steepTransition_at_half (by norm_num)

private lemma skyrmioniumU_quarter_lt : skyrmioniumU (1 / 4) < 1 / 3 := by
  have ha_pos : 0 < expNegInvGlue ((1 / 4 : ℝ) / 64) :=
    expNegInvGlue.pos_of_pos (by norm_num)
  have hb_pos : 0 < expNegInvGlue ((1 - 1 / 4 : ℝ) / 64) :=
    expNegInvGlue.pos_of_pos (by norm_num)
  have hA : expNegInvGlue ((1 / 4 : ℝ) / 64) = Real.exp (-256) := by
    rw [expNegInvGlue, ite_eq_right_iff.mpr fun hle ↦ by linarith]
    norm_num
  have hB : expNegInvGlue ((1 - 1 / 4 : ℝ) / 64) = Real.exp (-256 / 3) := by
    rw [expNegInvGlue, ite_eq_right_iff.mpr fun hle ↦ by linarith]
    norm_num
  have hexp2 : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlt_exp : 2 * Real.exp (-256) < Real.exp (-256 / 3) := by
    calc
      2 * Real.exp (-256) < Real.exp 2 * Real.exp (-256) :=
        mul_lt_mul_of_pos_right hexp2 (Real.exp_pos (-256))
      _ = Real.exp (-254) := by rw [← Real.exp_add]; norm_num
      _ < Real.exp (-256 / 3) := Real.exp_lt_exp.mpr (by norm_num)
  change expNegInvGlue ((1 / 4 : ℝ) / 64) /
      (expNegInvGlue ((1 / 4 : ℝ) / 64) + expNegInvGlue ((1 - 1 / 4 : ℝ) / 64)) < 1 / 3
  rw [div_lt_div_iff₀ (add_pos ha_pos hb_pos) (by norm_num)]
  linarith [hA, hB, hlt_exp]

private lemma hasDerivAt_skyrmioniumU {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt skyrmioniumU
      (64 * ((s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * skyrmioniumU s * (1 - skyrmioniumU s))) s := by
  have ha_d : HasDerivAt (fun t ↦ expNegInvGlue (t / 64))
      ((s / 64)⁻¹ ^ 2 * expNegInvGlue (s / 64) * (1 / 64)) s := by
    simpa [Function.comp_def] using
      (expNegInvGlue.hasDerivAt (s / 64)).comp (x := s) ((hasDerivAt_id s).div_const 64)
  have hb_d : HasDerivAt (fun t ↦ expNegInvGlue ((1 - t) / 64))
      (((1 - s) / 64)⁻¹ ^ 2 * expNegInvGlue ((1 - s) / 64) * ((0 - 1) / 64)) s := by
    simpa [Function.comp_def] using
      (expNegInvGlue.hasDerivAt ((1 - s) / 64)).comp (x := s)
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const 64)
  have hq := ha_d.div (ha_d.add hb_d) (skyrmioniumU_den_pos s).ne'
  dsimp only [Pi.add_apply, Pi.div_apply] at hq
  change HasDerivAt skyrmioniumU _ s at hq
  convert hq using 1
  have hs_ne : s ≠ 0 := hs0.ne'
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have hden_ne : expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64) ≠ 0 :=
    (skyrmioniumU_den_pos s).ne'
  unfold skyrmioniumU
  field_simp; ring

private lemma skyrmioniumF_continuousOn : ContinuousOn skyrmioniumF (Set.Icc 0 1) := by
  have hθ_cont : Continuous skyrmioniumθ :=
    continuous_const.add (continuous_const.mul skyrmioniumU_continuous)
  refine ((Real.continuous_cos.comp hθ_cont).pow 2).continuousOn.sub ?_
  exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
    fun s hs ↦ by linarith [hs.1]

private lemma skyrmioniumF_strictAntiOn {t₁ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (ht₁u : skyrmioniumU t₁ = 1 / 3) :
    StrictAntiOn skyrmioniumF (Set.Icc 0 t₁) := by
  intro a ha b hb hab
  have hpi34 : 0 < 3 * Real.pi / 4 := by positivity
  have hu_ab : skyrmioniumU a < skyrmioniumU b :=
    skyrmioniumU_strictMonoOn ⟨ha.1, ha.2.trans ht₁1⟩ ⟨hb.1, hb.2.trans ht₁1⟩ hab
  have hua0 : 0 ≤ skyrmioniumU a :=
    skyrmioniumU_zero ▸ skyrmioniumU_strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩
      ⟨ha.1, ha.2.trans ht₁1⟩ ha.1
  have hub_le : skyrmioniumU b ≤ 1 / 3 :=
    ht₁u ▸ skyrmioniumU_strictMonoOn.monotoneOn ⟨hb.1, hb.2.trans ht₁1⟩ ⟨ht₁0, ht₁1⟩ hb.2
  have hθa_nn : 0 ≤ skyrmioniumθ a := by
    have h := mul_nonneg hpi34.le hua0
    dsimp only [skyrmioniumθ]; linarith only [Real.pi_pos, h]
  have hθb_le : skyrmioniumθ b ≤ Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_left hub_le hpi34.le
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθ_lt : skyrmioniumθ a < skyrmioniumθ b := by
    have h := mul_lt_mul_of_pos_left hu_ab hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθa_pi : skyrmioniumθ a ≤ Real.pi := by linarith only [Real.pi_pos, hθb_le, hθ_lt]
  have hθb_pi : skyrmioniumθ b ≤ Real.pi := by linarith only [Real.pi_pos, hθb_le]
  have hcos_lt : Real.cos (skyrmioniumθ b) < Real.cos (skyrmioniumθ a) :=
    Real.strictAntiOn_cos ⟨hθa_nn, hθa_pi⟩ ⟨by linarith only [hθa_nn, hθ_lt], hθb_pi⟩ hθ_lt
  have hcos_b_nn : 0 ≤ Real.cos (skyrmioniumθ b) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos, hθa_nn, hθ_lt], hθb_le⟩
  have hsq_lt : Real.cos (skyrmioniumθ b) ^ 2 < Real.cos (skyrmioniumθ a) ^ 2 :=
    sq_lt_sq' (by linarith only [hcos_b_nn, hcos_lt]) hcos_lt
  have hrat_lt : a / (1 + a) < b / (1 + b) := by
    rw [div_lt_div_iff₀ (by linarith only [ha.1]) (by linarith only [hb.1])]
    nlinarith only [ha.1, hb.1, hab]
  dsimp only [skyrmioniumF]; linarith only [hsq_lt, hrat_lt]

private lemma skyrmioniumF_neg_on_t1_half {t₁ : ℝ} (ht₁_gt : 1 / 4 < t₁) (ht₁1 : t₁ ≤ 1)
    (ht₁u : skyrmioniumU t₁ = 1 / 3) :
    ∀ s ∈ Set.Icc t₁ (1 / 2), skyrmioniumF s < 0 := by
  intro s hs
  have hpi34 : 0 ≤ 3 * Real.pi / 4 := by positivity
  have ht₁0 : 0 ≤ t₁ := by linarith only [ht₁_gt]
  have hu_ge : 1 / 3 ≤ skyrmioniumU s :=
    ht₁u ▸ skyrmioniumU_strictMonoOn.monotoneOn ⟨ht₁0, ht₁1⟩
      ⟨by linarith only [ht₁0, hs.1], by linarith only [hs.2]⟩ hs.1
  have hu_le : skyrmioniumU s ≤ 1 / 2 :=
    skyrmioniumU_half ▸ skyrmioniumU_strictMonoOn.monotoneOn
      ⟨by linarith only [ht₁0, hs.1], by linarith only [hs.2]⟩ ⟨by norm_num, by norm_num⟩ hs.2
  have hθ_ge : Real.pi / 2 ≤ skyrmioniumθ s := by
    have h := mul_le_mul_of_nonneg_left hu_ge hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθ_le : skyrmioniumθ s ≤ 5 * Real.pi / 8 := by
    have h := mul_le_mul_of_nonneg_left hu_le hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθ_pi : skyrmioniumθ s ≤ Real.pi := by linarith only [Real.pi_pos, hθ_le]
  set cx : ℝ := Real.cos (skyrmioniumθ s)
  have hcos_le0 : cx ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ_ge (by linarith only [Real.pi_pos, hθ_pi])
  have hcos_ge : Real.cos (5 * Real.pi / 8) ≤ cx :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith only [Real.pi_pos, hθ_ge], hθ_pi⟩
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hθ_le
  have hcos58_sq : Real.cos (5 * Real.pi / 8) ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by
    have h2 := Real.cos_two_mul (5 * Real.pi / 8)
    have h54 : 2 * (5 * Real.pi / 8) = Real.pi / 4 + Real.pi := by ring
    rw [h54, Real.cos_add_pi, Real.cos_pi_div_four] at h2
    linarith only [h2]
  have hsqrt2_gt : 7 / 5 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcos58_lt : Real.cos (5 * Real.pi / 8) ^ 2 < 1 / 5 := by linarith only [hcos58_sq, hsqrt2_gt]
  have hcos_sq : cx ^ 2 < 1 / 5 := by
    have hsq_le : cx ^ 2 ≤ Real.cos (5 * Real.pi / 8) ^ 2 := by
      nlinarith only [hcos_le0, hcos_ge]
    linarith only [hsq_le, hcos58_lt]
  have hs_gt_q : 1 / 4 < s := ht₁_gt.trans_le hs.1
  have hrat : 1 / 5 < s / (1 + s) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hs_gt_q])]; linarith only [hs_gt_q]
  dsimp only [skyrmioniumF]; change cx ^ 2 - s / (1 + s) < 0; linarith only [hcos_sq, hrat]

private lemma skyrmioniumF_neg_on_half_lo {s_lo : ℝ} (hs_lo_gt : 1 / 2 < s_lo) (hs_lo_lt : s_lo < 1)
    (hs_lo_u : skyrmioniumU s_lo = 5 / 9) :
    ∀ s ∈ Set.Icc (1 / 2) s_lo, skyrmioniumF s < 0 := by
  intro s hs
  have hpi34 : 0 ≤ 3 * Real.pi / 4 := by positivity
  have hu_ge : 1 / 2 ≤ skyrmioniumU s :=
    skyrmioniumU_half ▸ skyrmioniumU_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith only [hs.1], by linarith only [hs.2, hs_lo_lt]⟩ hs.1
  have hu_le : skyrmioniumU s ≤ 5 / 9 :=
    hs_lo_u ▸ skyrmioniumU_strictMonoOn.monotoneOn
      ⟨by linarith only [hs.1], by linarith only [hs.2, hs_lo_lt]⟩
      ⟨by linarith only [hs_lo_gt], hs_lo_lt.le⟩ hs.2
  have hθ_ge : Real.pi / 2 ≤ skyrmioniumθ s := by
    have h := mul_le_mul_of_nonneg_left hu_ge hpi34
    dsimp only [skyrmioniumθ]; linarith only [Real.pi_pos, h]
  have hθ_le : skyrmioniumθ s ≤ 2 * Real.pi / 3 := by
    have h := mul_le_mul_of_nonneg_left hu_le hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθ_pi : skyrmioniumθ s ≤ Real.pi := by linarith only [Real.pi_pos, hθ_le]
  have hcos_two_thirds : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  set cx : ℝ := Real.cos (skyrmioniumθ s)
  have hcos_le0 : cx ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ_ge (by linarith only [Real.pi_pos, hθ_pi])
  have hcos_ge : -1 / 2 ≤ cx := by
    dsimp only [cx]; rw [← hcos_two_thirds]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith only [Real.pi_pos, hθ_ge], hθ_pi⟩
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hθ_le
  have hcos_sq : cx ^ 2 ≤ 1 / 4 := by nlinarith only [hcos_le0, hcos_ge]
  have hrat : 1 / 3 ≤ s / (1 + s) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hs.1])]; linarith only [hs.1]
  dsimp only [skyrmioniumF]; change cx ^ 2 - s / (1 + s) < 0; linarith only [hcos_sq, hrat]

private lemma skyrmioniumF_strictMonoOn_mid {s_lo s_hi : ℝ}
    (hs_lo_gt : 1 / 2 < s_lo) (hs_lo_hi : s_lo ≤ s_hi) (hs_hi_lt : s_hi < 1)
    (hs_lo_u : skyrmioniumU s_lo = 5 / 9) (hs_hi_u : skyrmioniumU s_hi = 2 / 3) :
    StrictMonoOn skyrmioniumF (Set.Icc s_lo s_hi) := by
  have hcos_two_thirds : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  apply strictMonoOn_of_deriv_pos (convex_Icc s_lo s_hi)
    (skyrmioniumF_continuousOn.mono (Set.Icc_subset_Icc (by linarith only [hs_lo_gt]) hs_hi_lt.le))
  intro s hs
  rw [interior_Icc] at hs
  have hs0 : 0 < s := by linarith only [hs.1, hs_lo_gt]
  have hs1 : s < 1 := by linarith only [hs.2, hs_hi_lt]
  have hu_gt : 5 / 9 < skyrmioniumU s :=
    hs_lo_u ▸ skyrmioniumU_strictMonoOn
      ⟨by linarith only [hs_lo_gt], hs_lo_hi.trans hs_hi_lt.le⟩ ⟨hs0.le, hs1.le⟩ hs.1
  have hu_lt : skyrmioniumU s < 2 / 3 :=
    hs_hi_u ▸ skyrmioniumU_strictMonoOn ⟨hs0.le, hs1.le⟩
      ⟨by linarith only [hs_lo_gt, hs_lo_hi], hs_hi_lt.le⟩ hs.2
  have hu_hasDeriv := hasDerivAt_skyrmioniumU hs0 hs1
  have hcos_hasDeriv : HasDerivAt (fun t ↦ Real.cos (skyrmioniumθ t) ^ 2)
      (2 * Real.cos (skyrmioniumθ s) *
        (-Real.sin (skyrmioniumθ s) * (3 * Real.pi / 4 * deriv skyrmioniumU s))) s := by
    have hu' : HasDerivAt skyrmioniumU (deriv skyrmioniumU s) s :=
      hu_hasDeriv.deriv ▸ hu_hasDeriv
    have hθ' : HasDerivAt skyrmioniumθ (3 * Real.pi / 4 * deriv skyrmioniumU s) s :=
      (hu'.const_mul (3 * Real.pi / 4)).const_add (Real.pi / 4)
    refine (((Real.hasDerivAt_cos (skyrmioniumθ s)).comp s hθ').pow 2).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hrat_hasDeriv : HasDerivAt (fun t : ℝ ↦ t / (1 + t))
      ((1 * (1 + s) - s * (0 + 1)) / (1 + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s))
      (by linarith only [hs0])
  have hf_eq : skyrmioniumF =
      (fun t ↦ Real.cos (skyrmioniumθ t) ^ 2) - fun t : ℝ ↦ t / (1 + t) := rfl
  rw [hf_eq, (hcos_hasDeriv.sub hrat_hasDeriv).deriv]
  have hpi34 : 0 < 3 * Real.pi / 4 := by positivity
  have hθ_gt : 2 * Real.pi / 3 < skyrmioniumθ s := by
    have h := mul_lt_mul_of_pos_left hu_gt hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθ_lt : skyrmioniumθ s < 3 * Real.pi / 4 := by
    have h := mul_lt_mul_of_pos_left hu_lt hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hcos_le : Real.cos (skyrmioniumθ s) < -1 / 2 := by
    rw [← hcos_two_thirds]
    exact Real.strictAntiOn_cos
      ⟨by positivity, by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [Real.pi_pos, hθ_gt], by linarith only [Real.pi_pos, hθ_lt]⟩ hθ_gt
  have hsin_gt : 1 / 2 < Real.sin (skyrmioniumθ s) := by
    have harg1 : Real.pi / 4 ≤ Real.pi - skyrmioniumθ s := by linarith only [hθ_lt]
    have harg2 : Real.pi - skyrmioniumθ s ≤ Real.pi / 2 := by linarith only [Real.pi_pos, hθ_gt]
    have hsin_eq : Real.sin (skyrmioniumθ s) = Real.sin (Real.pi - skyrmioniumθ s) := by
      rw [Real.sin_pi_sub]
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi - skyrmioniumθ s) := by
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
        ⟨by linarith only [Real.pi_pos, harg1], harg2⟩ harg1
    have hrt : 1 / 2 < Real.sqrt 2 / 2 := by
      rw [div_lt_div_iff_of_pos_right zero_lt_two]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith only [hsin_eq, hsin_ge, hrt]
  have hinv_ge : 5 ≤ s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2 := by
    have hs_inv : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr hs1.le
    have h1s_inv : 2 ≤ (1 - s)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (sub_pos.mpr hs1)]
      linarith only [hs.1, hs_lo_gt]
    nlinarith only [hs_inv, h1s_inv]
  have hu_prod : 5 / 27 ≤ skyrmioniumU s * (1 - skyrmioniumU s) := by
    calc
      (5 / 27 : ℝ) = (5 / 9) * (1 - 2 / 3) := by norm_num
      _ ≤ skyrmioniumU s * (1 - skyrmioniumU s) :=
        mul_le_mul hu_gt.le (by linarith only [hu_lt]) (by norm_num) (by linarith only [hu_gt])
  have hdu_ge : 50 ≤ deriv skyrmioniumU s := by
    rw [hu_hasDeriv.deriv]
    calc
      (50 : ℝ) ≤ 64 * (5 * (5 / 27)) := by norm_num
      _ ≤ 64 * ((s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * (skyrmioniumU s * (1 - skyrmioniumU s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinv_ge hu_prod (by norm_num) (by positivity))
          (by norm_num)
      _ = 64 * ((s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * skyrmioniumU s * (1 - skyrmioniumU s)) := by ring
  have hprod_pos : 25 ≤ (-2 * Real.cos (skyrmioniumθ s) * Real.sin (skyrmioniumθ s)) *
      (3 * Real.pi / 4 * deriv skyrmioniumU s) := by
    have hc_neg : 1 / 2 < -Real.cos (skyrmioniumθ s) := by linarith only [hcos_le]
    have hpi_du : 75 ≤ 3 * Real.pi / 4 * deriv skyrmioniumU s := by
      have hpi2 : (3 / 2 : ℝ) ≤ 3 * Real.pi / 4 := by linarith only [Real.two_le_pi]
      calc
        (75 : ℝ) = (3 / 2) * 50 := by norm_num
        _ ≤ (3 * Real.pi / 4) * deriv skyrmioniumU s :=
          mul_le_mul hpi2 hdu_ge (by norm_num) (by positivity)
    have htrig2 : 1 / 2 ≤ -2 * Real.cos (skyrmioniumθ s) * Real.sin (skyrmioniumθ s) := by
      calc
        (1 / 2 : ℝ) = 2 * ((1 / 2) * (1 / 2)) := by norm_num
        _ ≤ 2 * ((-Real.cos (skyrmioniumθ s)) * Real.sin (skyrmioniumθ s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hc_neg.le hsin_gt.le (by norm_num) (by linarith only [hc_neg]))
            (by norm_num)
        _ = -2 * Real.cos (skyrmioniumθ s) * Real.sin (skyrmioniumθ s) := by ring
    calc
      (25 : ℝ) ≤ (1 / 2) * 75 := by norm_num
      _ ≤ (-2 * Real.cos (skyrmioniumθ s) * Real.sin (skyrmioniumθ s)) *
            (3 * Real.pi / 4 * deriv skyrmioniumU s) :=
        mul_le_mul htrig2 hpi_du (by norm_num) (by linarith only [htrig2])
  have hrat_le : (1 * (1 + s) - s * (0 + 1)) / (1 + s) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos (by linarith only [hs0]))]
    nlinarith only [hs0]
  have hrewrite :
      2 * Real.cos (skyrmioniumθ s) *
          (-Real.sin (skyrmioniumθ s) * (3 * Real.pi / 4 * deriv skyrmioniumU s)) =
        (-2 * Real.cos (skyrmioniumθ s) * Real.sin (skyrmioniumθ s)) *
          (3 * Real.pi / 4 * deriv skyrmioniumU s) := by
    ring
  linarith only [hrewrite, hprod_pos, hrat_le]

private lemma skyrmioniumF_pos_on_hi_one {s_hi : ℝ} (hs_hi0 : 0 ≤ s_hi) (hs_hi_lt : s_hi < 1)
    (hs_hi_u : skyrmioniumU s_hi = 2 / 3) :
    ∀ s ∈ Set.Ico s_hi 1, 0 < skyrmioniumF s := by
  intro s hs
  have hpi34 : 0 ≤ 3 * Real.pi / 4 := by positivity
  have hu_ge : 2 / 3 ≤ skyrmioniumU s :=
    hs_hi_u ▸ skyrmioniumU_strictMonoOn.monotoneOn ⟨hs_hi0, hs_hi_lt.le⟩
      ⟨hs_hi0.trans hs.1, hs.2.le⟩ hs.1
  have hu_le : skyrmioniumU s < 1 :=
    skyrmioniumU_one ▸ skyrmioniumU_strictMonoOn ⟨hs_hi0.trans hs.1, hs.2.le⟩
      ⟨zero_le_one, le_rfl⟩ hs.2
  have hθ_ge : 3 * Real.pi / 4 ≤ skyrmioniumθ s := by
    have h := mul_le_mul_of_nonneg_left hu_ge hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hθ_le : skyrmioniumθ s ≤ Real.pi := by
    have h := mul_le_mul_of_nonneg_left hu_le.le hpi34
    dsimp only [skyrmioniumθ]; linarith only [h]
  have hcos_three_quarters : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  set cx : ℝ := Real.cos (skyrmioniumθ s)
  have hcos_le : cx ≤ -Real.sqrt 2 / 2 := by
    dsimp only [cx]; rw [← hcos_three_quarters]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [Real.pi_pos, hθ_ge], hθ_le⟩ hθ_ge
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_sq : 1 / 2 ≤ cx ^ 2 := by
    have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, hsq2]; norm_num
    nlinarith only [hcos_le, h1, Real.sqrt_nonneg 2]
  have hrat : s / (1 + s) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith only [hs_hi0, hs.1]) (by norm_num)]
    linarith only [hs.2]
  dsimp only [skyrmioniumF]; change 0 < cx ^ 2 - s / (1 + s); linarith only [hcos_sq, hrat]

/-- **Exact nodal component count of `smoothSkyrmionium` ($n = 2$)**: `smoothSkyrmionium` has
exact nodal count `2` in the unpunctured unit disc `Metric.ball 0 1`, distinguishing it from the
uniform vacuum ($n = 0$) even though both have Skyrmion charge `0`. -/
theorem nodalCurveCount_smoothSkyrmionium :
    nodalCurveCount (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) smoothSkyrmionium = 2 := by
  have h13_mem : (1 / 3 : ℝ) ∈ Set.Icc (skyrmioniumU (1 / 4)) (skyrmioniumU (1 / 2)) :=
    ⟨skyrmioniumU_quarter_lt.le, by rw [skyrmioniumU_half]; norm_num⟩
  obtain ⟨t₁, ht₁_mem, ht₁⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    skyrmioniumU_continuous.continuousOn h13_mem
  have ht₁_gt : 1 / 4 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦ by
    have := h ▸ ht₁; linarith [skyrmioniumU_quarter_lt]
  have ht₁_lt : t₁ < 1 / 2 := lt_of_le_of_ne ht₁_mem.2 fun h ↦ by
    have := h ▸ ht₁; rw [skyrmioniumU_half] at this; norm_num at this
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₁_lt1 : t₁ < 1 := by linarith
  have hf_0 : skyrmioniumF 0 = 1 / 2 := by
    have hθ0 : skyrmioniumθ 0 = Real.pi / 4 := by
      dsimp only [skyrmioniumθ]; rw [skyrmioniumU_zero]; ring
    dsimp only [skyrmioniumF]
    rw [hθ0, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hf_t1 : skyrmioniumF t₁ < 0 := by
    have hθ1 : skyrmioniumθ t₁ = Real.pi / 2 := by
      dsimp only [skyrmioniumθ]; rw [ht₁]; ring
    dsimp only [skyrmioniumF]
    rw [hθ1, Real.cos_pi_div_two, zero_pow two_ne_zero, zero_sub]
    exact neg_lt_zero.mpr (div_pos ht₁_pos (by linarith))
  have hf_anti1 := skyrmioniumF_strictAntiOn ht₁_pos.le ht₁_lt1.le ht₁
  have h0_mem1 : (0 : ℝ) ∈ Set.Icc (skyrmioniumF t₁) (skyrmioniumF 0) :=
    ⟨hf_t1.le, by rw [hf_0]; norm_num⟩
  obtain ⟨s₁, hs₁_mem, hs₁⟩ := intermediate_value_Icc' ht₁_pos.le
    (skyrmioniumF_continuousOn.mono (Set.Icc_subset_Icc_right ht₁_lt1.le)) h0_mem1
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1 fun h ↦ by
    rw [← h, hf_0] at hs₁; norm_num at hs₁
  have hs₁_lt_t1 : s₁ < t₁ := lt_of_le_of_ne hs₁_mem.2 fun h ↦ by
    linarith [hf_t1, h ▸ hs₁]
  have hs₁_lt_half : s₁ < 1 / 2 := hs₁_lt_t1.trans ht₁_lt
  have hno_t1_half := skyrmioniumF_neg_on_t1_half ht₁_gt ht₁_lt1.le ht₁
  have h59_mem : (5 / 9 : ℝ) ∈ Set.Icc (skyrmioniumU (1 / 2)) (skyrmioniumU 1) :=
    ⟨by rw [skyrmioniumU_half]; norm_num, by rw [skyrmioniumU_one]; norm_num⟩
  obtain ⟨s_lo, hs_lo_mem, hs_lo⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    skyrmioniumU_continuous.continuousOn h59_mem
  have hs_lo_gt : 1 / 2 < s_lo := lt_of_le_of_ne hs_lo_mem.1 fun h ↦ by
    have := h ▸ hs_lo; rw [skyrmioniumU_half] at this; norm_num at this
  have hs_lo_lt : s_lo < 1 := lt_of_le_of_ne hs_lo_mem.2 fun h ↦ by
    have := h ▸ hs_lo; rw [skyrmioniumU_one] at this; norm_num at this
  have h23_mem : (2 / 3 : ℝ) ∈ Set.Icc (skyrmioniumU s_lo) (skyrmioniumU 1) :=
    ⟨by rw [hs_lo]; norm_num, by rw [skyrmioniumU_one]; norm_num⟩
  obtain ⟨s_hi, hs_hi_mem, hs_hi⟩ := intermediate_value_Icc hs_lo_lt.le
    skyrmioniumU_continuous.continuousOn h23_mem
  have hs_hi_gt : s_lo < s_hi := lt_of_le_of_ne hs_hi_mem.1 fun h ↦ by
    have := h ▸ hs_hi; rw [hs_lo] at this; norm_num at this
  have hs_hi_lt : s_hi < 1 := lt_of_le_of_ne hs_hi_mem.2 fun h ↦ by
    have := h ▸ hs_hi; rw [skyrmioniumU_one] at this; norm_num at this
  have hcos_two_thirds : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hcos_three_quarters : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hf_strictMono_mid :=
    skyrmioniumF_strictMonoOn_mid hs_lo_gt hs_hi_gt.le hs_hi_lt hs_lo hs_hi
  have hf_slo : skyrmioniumF s_lo < 0 := by
    have hθ_lo : skyrmioniumθ s_lo = 2 * Real.pi / 3 := by
      dsimp only [skyrmioniumθ]; rw [hs_lo]; ring
    dsimp only [skyrmioniumF]; rw [hθ_lo, hcos_two_thirds]
    have hrat : 1 / 3 < s_lo / (1 + s_lo) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hs_lo_gt])]; linarith only [hs_lo_gt]
    linarith only [hrat]
  have hf_shi : 0 < skyrmioniumF s_hi := by
    have hθ_hi : skyrmioniumθ s_hi = 3 * Real.pi / 4 := by
      dsimp only [skyrmioniumθ]; rw [hs_hi]; ring
    dsimp only [skyrmioniumF]; rw [hθ_hi, hcos_three_quarters]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcos_sq : (-Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, neg_sq, hsq2]; norm_num
    have hrat : s_hi / (1 + s_hi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h0_mem2 : (0 : ℝ) ∈ Set.Icc (skyrmioniumF s_lo) (skyrmioniumF s_hi) :=
    ⟨hf_slo.le, hf_shi.le⟩
  obtain ⟨s₂, hs₂_mem, hs₂⟩ := intermediate_value_Icc hs_hi_gt.le
    (skyrmioniumF_continuousOn.mono (Set.Icc_subset_Icc (by linarith) hs_hi_lt.le)) h0_mem2
  have hs₂_gt : s_lo < s₂ := lt_of_le_of_ne hs₂_mem.1 fun h ↦ by linarith [hf_slo, h ▸ hs₂]
  have hs₂_lt : s₂ < s_hi := lt_of_le_of_ne hs₂_mem.2 fun h ↦ by linarith [hf_shi, h ▸ hs₂]
  have hs₁_lt_s₂ : s₁ < s₂ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  have hs₂_lt1 : s₂ < 1 := by linarith
  have hno_lo := skyrmioniumF_neg_on_half_lo hs_lo_gt hs_lo_lt hs_lo
  have hno_hi := skyrmioniumF_pos_on_hi_one (by linarith only [hs_lo_gt, hs_hi_gt]) hs_hi_lt hs_hi
  let r : ℕ → ℝ := fun j ↦ if j = 1 then Real.sqrt s₁ else Real.sqrt s₂
  have hr1 : 0 < r 1 := Real.sqrt_pos.mpr hs₁_pos
  have hr_mono : ∀ j, 1 ≤ j → j < 2 → r j < r (j + 1) := by
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    simp only [r, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_one]
    exact Real.sqrt_lt_sqrt hs₁_pos.le hs₁_lt_s₂
  have hset : nodalZeroSet (Metric.ball (0 : Euc2) 1) smoothSkyrmionium =
      ⋃ j ∈ Finset.Icc 1 2, Metric.sphere (0 : Euc2) (r j) := by
    ext p
    have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    simp only [mem_nodalZeroSet_iff, Metric.mem_ball, dist_zero_right, hIcc, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_iUnion, Metric.mem_sphere]
    constructor
    · rintro ⟨hp1, hpz⟩
      rw [smoothSkyrmionium_nodal_iff p] at hpz
      set s := p 0 ^ 2 + p 1 ^ 2
      have hs_nn : 0 ≤ s := by positivity
      have hs_lt1 : s < 1 := by
        rw [show s = ‖p‖ ^ 2 from (real_norm_sq_euc2' p).symm]; nlinarith [norm_nonneg p]
      have hfs : skyrmioniumF s = 0 := by
        dsimp only at hpz
        exact sub_eq_zero.mpr hpz
      by_cases hs_t1 : s ≤ t₁
      · have hs_eq : s = s₁ :=
          hf_anti1.injOn ⟨hs_nn, hs_t1⟩ hs₁_mem (hfs.trans hs₁.symm)
        refine ⟨1, Or.inl rfl, ?_⟩
        rw [← sq_eq_sq₀ (norm_nonneg p) hr1.le, real_norm_sq_euc2',
          show r 1 = Real.sqrt s₁ by simp [r], Real.sq_sqrt hs₁_pos.le]
        exact hs_eq
      · push Not at hs_t1
        have hs_not_half : ¬ s ≤ 1 / 2 := fun hle ↦ (hno_t1_half s ⟨hs_t1.le, hle⟩).ne hfs
        push Not at hs_not_half
        have hs_not_lo : ¬ s ≤ s_lo := fun hle ↦ (hno_lo s ⟨hs_not_half.le, hle⟩).ne hfs
        have hs_not_hi : ¬ s_hi ≤ s := fun hle ↦ (hno_hi s ⟨hle, hs_lt1⟩).ne' hfs
        push Not at hs_not_lo hs_not_hi
        have hs_eq : s = s₂ :=
          hf_strictMono_mid.injOn ⟨hs_not_lo.le, hs_not_hi.le⟩ hs₂_mem (hfs.trans hs₂.symm)
        refine ⟨2, Or.inr rfl, ?_⟩
        have hr2_pos : 0 < r 2 := by
          dsimp only [r]; rw [ite_eq_right_iff.mpr (by norm_num)]; exact Real.sqrt_pos.mpr hs₂_pos
        rw [← sq_eq_sq₀ (norm_nonneg p) hr2_pos.le, real_norm_sq_euc2',
          show r 2 = Real.sqrt s₂ by simp [r], Real.sq_sqrt hs₂_pos.le]
        exact hs_eq
    · rintro ⟨j, hj | hj, hp⟩
      · subst hj
        have hnorm : ‖p‖ = Real.sqrt s₁ := by simpa [r] using hp
        have hp1 : ‖p‖ < 1 := by
          rw [hnorm, ← sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one, Real.sq_sqrt hs₁_pos.le, one_pow]
          exact hs₁_lt_half.trans (by norm_num)
        have hs_eq : p 0 ^ 2 + p 1 ^ 2 = s₁ := by
          rw [← real_norm_sq_euc2', hnorm, Real.sq_sqrt hs₁_pos.le]
        refine ⟨hp1, ?_⟩
        rw [smoothSkyrmionium_nodal_iff p]
        dsimp only; rw [hs_eq]; exact sub_eq_zero.mp hs₁
      · subst hj
        have hnorm : ‖p‖ = Real.sqrt s₂ := by simpa [r] using hp
        have hp1 : ‖p‖ < 1 := by
          rw [hnorm, ← sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one, Real.sq_sqrt hs₂_pos.le, one_pow]
          exact hs₂_lt1
        have hs_eq : p 0 ^ 2 + p 1 ^ 2 = s₂ := by
          rw [← real_norm_sq_euc2', hnorm, Real.sq_sqrt hs₂_pos.le]
        refine ⟨hp1, ?_⟩
        rw [smoothSkyrmionium_nodal_iff p]
        dsimp only; rw [hs_eq]; exact sub_eq_zero.mp hs₂
  exact nodalCurveCount_concentricSpheres hr1 hr_mono hset

/-! ### 4. Vacuum separation for $2\pi$-Skyrmionium and joint non-vacuity witnesses -/

/-- **Topological separation of the zero-charge $2\pi$-Skyrmionium from the uniform vacuum
(`main.tex:242-243`)**: even though `smoothSkyrmionium` has total Skyrmion charge `0`, any smooth
homotopy `V : ℝ × ℝ² → ℝ³` on `Metric.ball 0 2` starting at `smoothSkyrmionium`, equal to
`unitVertical` outside `Metric.closedBall 0 1` on `t ∈ [0, 1]`, and ending at the uniform
`unitVertical` vacuum must pass through a point `(tStar, pStar) ∈ [0, 1] × closedBall 0 1`
where both $V_z(t_*, p_*) = 0$ and the Bloch helicity vanishes. -/
theorem smoothSkyrmionium_separated_from_vacuum
    (V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hV_smooth : ContDiff ℝ ∞ V)
    (hstart : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
      V (0, p) = smoothSkyrmionium p)
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
      p ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → V (t, p) = unitVertical)
    (hvac : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, V (1, p) = unitVertical) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) 1, ∃ pStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      V (tStar, pStar) 2 = 0 ∧
        EuclideanSpace.blochHelicity (fun q ↦ V (tStar, q)) pStar = 0 := by
  obtain ⟨r₁, _, hr₁_pos, hr₁_r₂, hr₂_lt, hr₁_eq, _, _, _, _, _⟩ :=
    skyrmionCharge_smoothSkyrmionium_regions
  let p₀ : Euc2 := toLp 2 ![r₁, 0]
  have hp₀_norm : ‖p₀‖ = r₁ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₁_pos.le, real_norm_sq_euc2']
    simp [p₀]
  have hp₀_ball2 : p₀ ∈ Metric.ball (0 : Euc2) 2 := by
    rw [Metric.mem_ball, dist_zero_right, hp₀_norm]; linarith
  have hp₀_sph : p₀ ∈ Metric.sphere (0 : Euc2) r₁ := by
    rw [Metric.mem_sphere, dist_zero_right, hp₀_norm]
  have hinit : ∃ q₀ ∈ Metric.ball (0 : Euc2) 2, V (0, q₀) 2 ≤ 0 :=
    ⟨p₀, hp₀_ball2, by rw [hstart p₀ hp₀_ball2, hr₁_eq p₀ hp₀_sph]⟩
  exact vacuum_separation_obstruction_unitVertical
    (Opens.mk (Metric.ball 0 2) Metric.isOpen_ball) V hV_smooth
    (isCompact_closedBall 0 1) (Metric.closedBall_subset_ball (by norm_num)) hout hinit hvac

private def bumpSkyrmionProfile (t s : ℝ) : ℝ :=
  expNegInvGlue (1 - s) + Real.smoothTransition t * expNegInvGlue (1 / 2 - s)

private lemma bumpSkyrmionProfile_pos_of_lt_one (t : ℝ) {s : ℝ} (hs : s < 1) :
    0 < bumpSkyrmionProfile t s := by
  have h1 : 0 < expNegInvGlue (1 - s) := expNegInvGlue.pos_of_pos (sub_pos.mpr hs)
  have h2 : 0 ≤ Real.smoothTransition t * expNegInvGlue (1 / 2 - s) :=
    mul_nonneg (Real.smoothTransition.nonneg t) (expNegInvGlue.nonneg _)
  dsimp only [bumpSkyrmionProfile]; linarith

private lemma bumpSkyrmionProfile_zero_of_one_le (t : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    bumpSkyrmionProfile t s = 0 := by
  rw [bumpSkyrmionProfile, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs),
    expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, add_zero]

private lemma hasDerivAt_bumpSkyrmionProfile (t s : ℝ) :
    HasDerivAt (bumpSkyrmionProfile t)
      (-((1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s)) -
        Real.smoothTransition t * ((1 / 2 - s)⁻¹ ^ 2 * expNegInvGlue (1 / 2 - s))) s := by
  have h1 : HasDerivAt (fun x ↦ expNegInvGlue (1 - x))
      (-((1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s))) s :=
    ((expNegInvGlue.hasDerivAt (1 - s)).comp s
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ expNegInvGlue (1 / 2 - x))
      (-((1 / 2 - s)⁻¹ ^ 2 * expNegInvGlue (1 / 2 - s))) s :=
    ((expNegInvGlue.hasDerivAt (1 / 2 - s)).comp s
      ((hasDerivAt_const s (1 / 2 : ℝ)).sub (hasDerivAt_id s))).congr_deriv (by ring)
  exact (h1.add (h2.const_mul (Real.smoothTransition t))).congr_deriv (by ring)

private lemma contDiff_uncurry_bumpSkyrmion :
    ContDiff ℝ ∞ (Function.uncurry fun t : ℝ ↦ stereographicBlochField (bumpSkyrmionProfile t))
      := by
  let sq2 : ℝ × Euc2 → ℝ := fun q ↦ q.2 0 ^ 2 + q.2 1 ^ 2
  have h0 : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ q.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ q.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_snd
  have hsq : ContDiff ℝ ∞ sq2 := (h0.pow 2).add (h1.pow 2)
  have hτ : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ bumpSkyrmionProfile q.1 (sq2 q)) :=
    (expNegInvGlue.contDiff.comp ((contDiff_const (c := (1 : ℝ))).sub hsq)).add
      (hτ.mul (expNegInvGlue.contDiff.comp ((contDiff_const (c := (1 / 2 : ℝ))).sub hsq)))
  have hd : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ sq2 q + bumpSkyrmionProfile q.1 (sq2 q) ^ 2) :=
    hsq.add (hb.pow 2)
  have hd_ne : ∀ q : ℝ × Euc2, sq2 q + bumpSkyrmionProfile q.1 (sq2 q) ^ 2 ≠ 0 := fun q ↦ by
    rcases lt_or_ge (sq2 q) 1 with hs | hs
    · have := bumpSkyrmionProfile_pos_of_lt_one q.1 hs
      nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
    · have : 0 < sq2 q := by linarith
      nlinarith [sq_nonneg (bumpSkyrmionProfile q.1 (sq2 q))]
  have hc0 := (((contDiff_const (c := (2 : ℝ))).mul hb).mul h1).div hd hd_ne
  have hc1 := ((((contDiff_const (c := (2 : ℝ))).mul hb).mul h0).neg).div hd hd_ne
  have hc2 := (hsq.sub (hb.pow 2)).div hd hd_ne
  have hfn : (Function.uncurry fun t : ℝ ↦ stereographicBlochField (bumpSkyrmionProfile t)) =
      fun q : ℝ × Euc2 ↦
        (2 * bumpSkyrmionProfile q.1 (sq2 q) * q.2 1 /
            (sq2 q + bumpSkyrmionProfile q.1 (sq2 q) ^ 2)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (-(2 * bumpSkyrmionProfile q.1 (sq2 q) * q.2 0) /
            (sq2 q + bumpSkyrmionProfile q.1 (sq2 q) ^ 2)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        ((sq2 q - bumpSkyrmionProfile q.1 (sq2 q) ^ 2) /
            (sq2 q + bumpSkyrmionProfile q.1 (sq2 q) ^ 2)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    funext ⟨t, p⟩; ext j; fin_cases j <;> simp [Function.uncurry, stereographicBlochField_def, sq2]
  rw [hfn]
  exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add (hc2.smul contDiff_const)

private lemma bumpSkyrmion_isIsolated (t : ℝ) :
    IsIsolatedChiralSkyrmionPole
      (Opens.mk (Metric.ball 0 2) Metric.isOpen_ball)
      (Opens.mk (Metric.ball 0 1) Metric.isOpen_ball)
      1 (stereographicBlochField (bumpSkyrmionProfile t)) := by
  rw [← isIsolatedChiralSkyrmion_def]
  refine isIsolatedChiralSkyrmion_stereographicBlochField ?_ ?_ ?_
  · exact (expNegInvGlue.contDiff.comp ((contDiff_const (c := (1 : ℝ))).sub contDiff_id)).add
      (contDiff_const.mul
        (expNegInvGlue.contDiff.comp ((contDiff_const (c := (1 / 2 : ℝ))).sub contDiff_id)))
  · intro s hs
    refine ⟨bumpSkyrmionProfile_pos_of_lt_one t hs, ?_⟩
    rw [(hasDerivAt_bumpSkyrmionProfile t s).deriv]
    have h1 : 0 ≤ (1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s) :=
      mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
    have h2 : 0 ≤ Real.smoothTransition t * ((1 / 2 - s)⁻¹ ^ 2 * expNegInvGlue (1 / 2 - s)) :=
      mul_nonneg (Real.smoothTransition.nonneg t)
        (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
    linarith
  · exact fun s hs ↦ bumpSkyrmionProfile_zero_of_one_le t hs

private lemma bumpSkyrmion_ne :
    stereographicBlochField (bumpSkyrmionProfile 1) ≠
      stereographicBlochField (bumpSkyrmionProfile 0) := by
  intro heq
  let p : Euc2 := toLp 2 ![1 / 2, 0]
  have hs : p 0 ^ 2 + p 1 ^ 2 = 1 / 4 := by simp [p]; norm_num
  have hv := congrArg (fun f : Euc2 → Euc3 ↦ f p 2) heq
  rw [stereographicBlochField_apply_two, stereographicBlochField_apply_two, hs] at hv
  let a := expNegInvGlue (1 - 1 / 4)
  let b := expNegInvGlue (1 / 2 - 1 / 4)
  have ha : 0 < a := expNegInvGlue.pos_of_pos (by norm_num)
  have hb : 0 < b := expNegInvGlue.pos_of_pos (by norm_num)
  have h0 : bumpSkyrmionProfile 0 (1 / 4) = a := by
    simp [bumpSkyrmionProfile, Real.smoothTransition.zero, a]
  have h1 : bumpSkyrmionProfile 1 (1 / 4) = a + b := by
    simp [bumpSkyrmionProfile, Real.smoothTransition.one, a, b]
  change (1 / 4 - bumpSkyrmionProfile 1 (1 / 4) ^ 2) /
      (1 / 4 + bumpSkyrmionProfile 1 (1 / 4) ^ 2) =
    (1 / 4 - bumpSkyrmionProfile 0 (1 / 4) ^ 2) /
      (1 / 4 + bumpSkyrmionProfile 0 (1 / 4) ^ 2) at hv
  rw [h0, h1] at hv
  have hd1 : 0 < 1 / 4 + (a + b) ^ 2 := by positivity
  have hd0 : 0 < 1 / 4 + a ^ 2 := by positivity
  rw [div_eq_div_iff hd1.ne' hd0.ne'] at hv
  have hdiff : ((1 / 4 - (a + b) ^ 2) * (1 / 4 + a ^ 2) -
      (1 / 4 - a ^ 2) * (1 / 4 + (a + b) ^ 2)) = -(1 / 2) * b * (2 * a + b) := by ring
  nlinarith [mul_pos hb (by linarith : 0 < 2 * a + b)]

/-- **Unconditional non-degenerate joint-hypothesis witness for
`structural_stability_nodal_isotopy`**: exhibits a genuinely time-varying smooth isolated chiral
Skyrmion family (`v 1 ≠ v 0`) on `S = ball 0 1 ⊂ M = ball 0 2` satisfying all hypotheses of
`structural_stability_nodal_isotopy` simultaneously. -/
theorem nonvacuity_structural_stability_nodal_isotopy :
    let M : Opens (EuclideanSpace ℝ (Fin 2)) := Opens.mk (Metric.ball 0 2) Metric.isOpen_ball
    let S₀ : Opens (EuclideanSpace ℝ (Fin 2)) := Opens.mk (Metric.ball 0 1) Metric.isOpen_ball
    ∃ (S : ℝ → Opens (EuclideanSpace ℝ (Fin 2)))
      (f : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      S 0 = S₀ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ f q.1 q.2) ∧
      f 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M, (f t p).1 ∈ S t ↔ p.1 ∈ S₀) ∧
      ContDiffOn ℝ ∞ (Function.uncurry v)
        (Set.univ ×ˢ (M : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsIsolatedChiralSkyrmionPole M (S t) 1 (v t)) ∧
      v 1 ≠ v 0 := by
  intro M S₀
  let f : ℝ → M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M :=
    fun _ ↦ Diffeomorph.refl 𝓘(ℝ, Euc2) M ∞
  let v : ℝ → Euc2 → Euc3 := fun t ↦ stereographicBlochField (bumpSkyrmionProfile t)
  refine ⟨fun _ ↦ S₀, f, v, rfl, contMDiff_snd, rfl, fun _ _ _ ↦ Iff.rfl,
    contDiff_uncurry_bumpSkyrmion.contDiffOn, fun t _ ↦ bumpSkyrmion_isIsolated t,
    bumpSkyrmion_ne⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for
`exists_cylindrical_gray_isotopy`**: exhibits a genuinely time-varying smooth isolated chiral
Skyrmion family (`v 1 ≠ v 0`) supported inside `K₀ = closedBall 0 (3 / 4) ⊆ ball 0 1 = S₀`
satisfying all hypotheses of `exists_cylindrical_gray_isotopy` (including boundary-collar
stationarity `hcollar`) simultaneously. -/
theorem nonvacuity_exists_cylindrical_gray_isotopy :
    let M : Opens (EuclideanSpace ℝ (Fin 2)) := Opens.mk (Metric.ball 0 2) Metric.isOpen_ball
    let S₀ : Opens (EuclideanSpace ℝ (Fin 2)) := Opens.mk (Metric.ball 0 1) Metric.isOpen_ball
    let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (3 / 4)
    ∃ (S : ℝ → Opens (EuclideanSpace ℝ (Fin 2)))
      (f : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder M)),
      closure (S₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ f q.1 q.2) ∧
      f 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞ ∧
      (∀ (t : ℝ) (p : M), (f t p).1 ∈ S t ↔ p.1 ∈ S₀) ∧
      ContDiffOn ℝ ∞ (Function.uncurry v)
        (Set.univ ×ˢ (M : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ t : ℝ, IsIsolatedChiralSkyrmionPole M (S t) 1 (v t)) ∧
      IsCompact K₀ ∧ K₀ ⊆ S₀ ∧
      (∀ (t : ℝ) (x : openCylinder M), x.1 ∈ openCylinder S₀ →
        toLp 2 ![x.1 0, x.1 1] ∉ K₀ →
        (TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph (f t))
          (planarLiftDiffeomorph (f t)).contMDiff
          (EuclideanSpace.metricDualOneFormOn (openCylinder M)
            (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x) ∧
      v 1 ≠ v 0 := by
  intro M S₀ K₀
  let f : ℝ → M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M :=
    fun _ ↦ Diffeomorph.refl 𝓘(ℝ, Euc2) M ∞
  let v : ℝ → Euc2 → Euc3 := fun t ↦ stereographicBlochField (bumpSkyrmionProfile t)
  have hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder M) :=
    fun t ↦ EuclideanSpace.contDiffOn_cylindricalLift
      (fun x hx ↦ (mem_openCylinder_iff M x).mp hx)
      ((contDiff_uncurry_bumpSkyrmion.comp (contDiff_const.prodMk contDiff_id)).contDiffOn)
  have hstat : ∀ (t : ℝ) (p : M), p.1 ∈ S₀ → p.1 ∉ K₀ → f t p = p ∧ v t p.1 = v 0 p.1 := by
    intro t p _ hpK
    refine ⟨rfl, ?_⟩
    have hp_norm : 3 / 4 < ‖p.1‖ := by
      simpa [K₀, Metric.mem_closedBall, dist_zero_right, not_le] using hpK
    have hs_ge : 1 / 2 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 := by
      rw [← real_norm_sq_euc2']; nlinarith
    have hzero : expNegInvGlue (1 / 2 - (p.1 0 ^ 2 + p.1 1 ^ 2)) = 0 :=
      expNegInvGlue.zero_of_nonpos (by linarith)
    have hbp :
        bumpSkyrmionProfile t (p.1 0 ^ 2 + p.1 1 ^ 2) =
          bumpSkyrmionProfile 0 (p.1 0 ^ 2 + p.1 1 ^ 2) := by
      rw [bumpSkyrmionProfile, bumpSkyrmionProfile, hzero, mul_zero, mul_zero]
    ext i; fin_cases i <;> simp [v, stereographicBlochField_def, hbp]
  refine ⟨fun _ ↦ S₀, f, v, hlift,
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)),
    contMDiff_snd, rfl, fun _ _ ↦ Iff.rfl, contDiff_uncurry_bumpSkyrmion.contDiffOn,
    bumpSkyrmion_isIsolated, isCompact_closedBall 0 (3 / 4),
    Metric.closedBall_subset_ball (by norm_num),
    fun t x hxS₀ hxK₀ ↦ collar_pullback_eq_of_stationary hlift (isCompact_closedBall 0 (3 / 4))
      hstat t x hxS₀ hxK₀,
    bumpSkyrmion_ne⟩

end Papers.arxiv_2102_13126

end
