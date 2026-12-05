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

public import Mathlib.Topology.Connected.Clopen
public import Papers.arxiv_2102_13126.StructuralStability

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Unconditional Planar Structural Stability of Nodal Curves and Vacuum Separation

This module formalizes Section 4 of the structural stability analysis of Yichen Hu and Thomas
Machon, *"Stability of highly-twisted Skyrmions from contact topology"* (`arXiv:2102.13126v1`,
lines 240–243, `\ref{fig:anatomy}`), under standard Lean axioms:

- **Unconditional planar structural stability of $\Gamma_t$** (`main.tex:240-241`):
  `structural_stability_nodal_isotopy` constructs a jointly smooth planar isotopy preserving
  $S_t$, $\partial S_t$, `nodalZeroSet`, `skyrmionCurveSet` ($\Gamma_t$), and the signs of $v_z$,
  inducing homeomorphisms and `ConnectedComponents` bijections on all nodal curves and sign domains
  without any boundary-collar stationarity assumption.
- **Topological separation from the uniform vacuum** (`main.tex:242-243`):
  `vacuum_separation_obstruction` and `vacuum_separation_obstruction_unitVertical` show that any
  smooth homotopy taking an isolated Skyrmion (or Skyrmionium) to the uniform vertical vacuum must
  pass through a point where $V_z = 0$ and the Bloch helicity vanishes simultaneously.

## Main declarations

- `Papers.arxiv_2102_13126.structural_stability_nodal_isotopy`
- `Papers.arxiv_2102_13126.vacuum_separation_obstruction`
- `Papers.arxiv_2102_13126.vacuum_separation_obstruction_unitVertical`

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:240-243`, ``: `structural_stability_nodal_isotopy`,
  `vacuum_separation_obstruction`, `vacuum_separation_obstruction_unitVertical`.

## Formalization notes

Unlike the global 3D cylindrical Gray extension in `main.tex:213-219` (see
`Papers/arxiv_2102_13126/README.md`, `## Formalization Notes`), the planar structural stability of
$\Gamma_t$ and the vacuum separation obstruction (`main.tex:240-243`) hold unconditionally on the
plane without boundary-collar stationarity.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open Filter Function Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ### 4. Unconditional planar structural stability of $\Gamma_t$ and vacuum separation -/

private def homeomorphSubdomainOfIff {M : Opens Euc2} (Φ : M ≃ₜ M) {A B : Set Euc2}
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hiff : ∀ p : M, (Φ p).1 ∈ B ↔ p.1 ∈ A) : A ≃ₜ B where
  toFun a := ⟨(Φ ⟨a.1, hAM a.2⟩).1, (hiff ⟨a.1, hAM a.2⟩).mpr a.2⟩
  invFun b := ⟨(Φ.symm ⟨b.1, hBM b.2⟩).1, by
    have hb := b.2
    have heq : (Φ (Φ.symm ⟨b.1, hBM b.2⟩)).1 = b.1 := congrArg Subtype.val (Φ.apply_symm_apply _)
    exact (hiff (Φ.symm ⟨b.1, hBM b.2⟩)).mp (heq.symm ▸ hb)⟩
  left_inv a := by
    apply Subtype.ext
    change (Φ.symm (Φ ⟨a.1, hAM a.2⟩)).1 = a.1
    exact congrArg Subtype.val (Φ.symm_apply_apply ⟨a.1, hAM a.2⟩)
  right_inv b := by
    apply Subtype.ext
    change (Φ (Φ.symm ⟨b.1, hBM b.2⟩)).1 = b.1
    exact congrArg Subtype.val (Φ.apply_symm_apply ⟨b.1, hBM b.2⟩)
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp
      (Φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp
      (Φ.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _

private def equivConnectedComponents {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := Quotient.inductionOn' c fun x ↦ by
    change e.symm.continuous.connectedComponentsMap
      (e.continuous.connectedComponentsMap (.mk x)) = .mk x
    simp [Continuous.connectedComponentsMap_mk]
  right_inv c := Quotient.inductionOn' c fun y ↦ by
    change e.continuous.connectedComponentsMap
      (e.symm.continuous.connectedComponentsMap (.mk y)) = .mk y
    simp [Continuous.connectedComponentsMap_mk]

private lemma mem_frontier_open_iff_preimage {M U : Opens Euc2} (hUM : closure (U : Set Euc2) ⊆ M)
    (p : M) :
    p.1 ∈ frontier (U : Set Euc2) ↔ p ∈ frontier ((Subtype.val : M → Euc2) ⁻¹' (U : Set Euc2)) := by
  let U_M : Set M := (Subtype.val : M → Euc2) ⁻¹' (U : Set Euc2)
  have hopen_UM : IsOpen U_M := U.isOpen.preimage continuous_subtype_val
  have hcl : p ∈ closure U_M ↔ p.1 ∈ closure (U : Set Euc2) := by
    simp only [Metric.mem_closure_iff, Subtype.dist_eq, U_M, Set.mem_preimage]
    refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨q, hqU, hqd⟩ := h ε hε
      exact ⟨q.1, hqU, hqd⟩
    · obtain ⟨y, hyU, hyd⟩ := h ε hε
      exact ⟨⟨y, hUM (subset_closure hyU)⟩, hyU, hyd⟩
  rw [frontier, frontier, U.isOpen.interior_eq, hopen_UM.interior_eq]
  change p.1 ∈ closure (U : Set Euc2) \ (U : Set Euc2) ↔ p ∈ closure U_M \ U_M
  rw [Set.mem_sdiff, Set.mem_sdiff, hcl]
  rfl

/-- **Unconditional planar structural stability of Skyrmion nodal curves $\Gamma_t$**
(`main.tex:240-241`, `\ref{fig:anatomy}`): **without any boundary-collar stationarity assumption**,
for any smooth isolated chiral Skyrmion family `v_t` on `M` with `S_t = f_t(S₀)` (`S 0 = S₀`) on
`t ∈ [0, 1]`, there exists a jointly smooth planar isotopy `Ψ : ℝ → M ≃ₘ M` (`Ψ 0 = refl`) that
simultaneously preserves $S_t$, $\partial S_t$, `nodalZeroSet`, `skyrmionCurveSet` ($\Gamma_t$),
and the signs of $v_z$, inducing homeomorphisms and `ConnectedComponents` bijections on all nodal
curves and sign domains. -/
theorem structural_stability_nodal_isotopy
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
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M,
      (Ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ Ψ q.1 q.2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M,
        ((Ψ t p).1 ∈ S t ↔ p.1 ∈ S₀) ∧
        ((Ψ t p).1 ∈ frontier (S t : Set (EuclideanSpace ℝ (Fin 2))) ↔
          p.1 ∈ frontier (S₀ : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M,
        ((Ψ t p).1 ∈ nodalZeroSet (S t) (v t) ↔ p.1 ∈ nodalZeroSet S₀ (v 0)) ∧
        ((Ψ t p).1 ∈ skyrmionCurveSet (S t) (v t) ↔ p.1 ∈ skyrmionCurveSet S₀ (v 0))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M,
        (v t (Ψ t p).1 2 = 0 ↔ v 0 p.1 2 = 0) ∧
        (0 < v t (Ψ t p).1 2 ↔ 0 < v 0 p.1 2) ∧
        (v t (Ψ t p).1 2 < 0 ↔ v 0 p.1 2 < 0)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Nonempty (nodalZeroSet S₀ (v 0) ≃ₜ nodalZeroSet (S t) (v t)) ∧
        Nonempty (skyrmionCurveSet S₀ (v 0) ≃ₜ skyrmionCurveSet (S t) (v t)) ∧
        Nonempty ({q ∈ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) | 0 < v 0 q 2} ≃ₜ
          {q ∈ (S t : Set (EuclideanSpace ℝ (Fin 2))) | 0 < v t q 2}) ∧
        Nonempty ({q ∈ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) | v 0 q 2 < 0} ≃ₜ
          {q ∈ (S t : Set (EuclideanSpace ℝ (Fin 2))) | v t q 2 < 0}) ∧
        Nonempty (ConnectedComponents (nodalZeroSet S₀ (v 0)) ≃
          ConnectedComponents (nodalZeroSet (S t) (v t))) ∧
        Nonempty (ConnectedComponents (skyrmionCurveSet S₀ (v 0)) ≃
          ConnectedComponents (skyrmionCurveSet (S t) (v t))) ∧
        Nonempty (ConnectedComponents {q ∈ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) | 0 < v 0 q 2} ≃
          ConnectedComponents {q ∈ (S t : Set (EuclideanSpace ℝ (Fin 2))) | 0 < v t q 2}) ∧
        Nonempty (ConnectedComponents {q ∈ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) | v 0 q 2 < 0} ≃
          ConnectedComponents {q ∈ (S t : Set (EuclideanSpace ℝ (Fin 2))) | v t q 2 < 0}) := by
  classical
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hiso0 : IsIsolatedChiralSkyrmionPole M S₀ σ (v 0) := hS0 ▸ hiso 0 h0I
  rcases (isIsolatedChiralSkyrmionPole_iff M S₀ σ (v 0)).mp hiso0 with
    ⟨hσ_sq, hS₀M, hS₀_comp, _, _, _, _⟩
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ_sq; exact zero_ne_one hσ_sq
  have hball : ∀ y : closure (S₀ : Set Euc2), ∃ r : ℝ, 0 < r ∧ closedBall y.1 r ⊆ M :=
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (M.isOpen.mem_nhds (hS₀M hy))
      exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hsub⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨s_fin, hs_cov⟩ := hS₀_comp.elim_finite_subcover
    (fun y : closure (S₀ : Set Euc2) ↦ ball y.1 (r y / 2)) (fun _ ↦ isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩)
  let B₁ : Set Euc2 := ⋃ y ∈ s_fin, closedBall y.1 (r y / 2)
  let O₂ : Set Euc2 := ⋃ y ∈ s_fin, ball y.1 (r y)
  let B : Set Euc2 := ⋃ y ∈ s_fin, closedBall y.1 (r y)
  have hB₁O₂ : B₁ ⊆ O₂ :=
    Set.iUnion₂_mono fun y _ ↦ closedBall_subset_ball (half_lt_self (hr_pos y))
  have hO₂B : O₂ ⊆ B := Set.iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hBM : B ⊆ M := Set.iUnion₂_subset fun y _ ↦ hr_sub y
  have hB_closed : IsClosed B := s_fin.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, Euc2)
    (isOpen_biUnion fun _ _ ↦ isOpen_ball).isClosed_compl
    (s_fin.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
    (Set.disjoint_compl_left_iff_subset.mpr hB₁O₂)
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have hχ_S₀ : ∀ x ∈ closure (S₀ : Set Euc2), χ x = 1 := fun x hx ↦
    hχ1 ((Set.iUnion₂_mono fun _ _ ↦ ball_subset_closedBall) (hs_cov hx))
  let w_raw : ℝ × M → ℝ := fun q ↦ v q.1 (f q.1 q.2).1 2
  have hw_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞ w_raw := by
    have hv_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, Euc3) ∞
        (fun q : ℝ × M ↦ v q.1 (f q.1 q.2).1) := fun q₀ ↦ by
      have hmem : (q₀.1, (f q₀.1 q₀.2).1) ∈ Set.univ ×ˢ (M : Set Euc2) :=
        ⟨trivial, (f q₀.1 q₀.2).2⟩
      have hcd := hv_smooth.contDiffAt ((isOpen_univ.prod M.isOpen).mem_nhds hmem)
      have hmd_v : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, Euc3) ∞ (Function.uncurry v)
          (q₀.1, (f q₀.1 q₀.2).1) :=
        contMDiffAt_prod_modelWithCornersSelf_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hcd)
      exact (hmd_v.comp q₀ (contMDiff_fst.prodMk
        (contMDiff_subtype_val.comp hf_smooth)).contMDiffAt).congr_of_eventuallyEq .rfl
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contMDiff.comp hv_md
  let g_M : ℝ × M → ℝ := fun q ↦ χ q.2.1 * w_raw q + (1 - χ q.2.1) * σ
  have hgM_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞ g_M := by
    have hχM : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ χ q.2.1) :=
      hχ_cd.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
    have hmul_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
      contMDiff_prod_modelWithCornersSelf_iff.mpr (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff
    have hadd_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
      contMDiff_prod_modelWithCornersSelf_iff.mpr (contDiff_fst.add contDiff_snd).contMDiff
    have hsub_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 - p.2) :=
      contMDiff_prod_modelWithCornersSelf_iff.mpr (contDiff_fst.sub contDiff_snd).contMDiff
    have ht1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ χ q.2.1 * w_raw q) :=
      hmul_md.comp (hχM.prodMk hw_sm)
    have ht2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M ↦ (1 - χ q.2.1) * σ) :=
      hmul_md.comp ((hsub_md.comp (contMDiff_const.prodMk hχM)).prodMk contMDiff_const)
    exact hadd_md.comp (ht1.prodMk ht2)
  let topToEuc : ℝ × Euc2 → ℝ × (⊤ : Opens Euc2) := fun q ↦ (q.1, ⟨q.2, trivial⟩)
  have htop_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) ∞ topToEuc :=
    contMDiff_fst.prodMk ((TauCeti.ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_snd)
  have hM_top : M ≤ (⊤ : Opens Euc2) := fun _ _ ↦ trivial
  let g : ℝ × Euc2 → ℝ := fun q ↦ if hx : q.2 ∈ M then g_M (q.1, ⟨q.2, hx⟩) else σ
  have hg_cd : ContDiff ℝ ∞ g := by
    have hg_top := contMDiff_extendFromOpenProd hM_top hB_closed hBM hgM_sm
      (contMDiff_const (c := σ)) (fun t y hyB ↦ by
        have h0 : χ y.1 = 0 := hχ0 fun hO ↦ hyB (hO₂B hO)
        simp [g_M, h0])
    have hg_md : ContMDiff 𝓘(ℝ, ℝ × Euc2) 𝓘(ℝ, ℝ) ∞ g :=
      contMDiff_prod_modelWithCornersSelf_iff.mp ((hg_top.comp htop_sm).congr fun q ↦ rfl)
    exact contMDiff_iff_contDiff.mp hg_md
  have hg_eq_M : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M, g (t, p.1) = v t (f t p).1 2 := by
    intro t ht p
    change (if hx : p.1 ∈ M then g_M (t, ⟨p.1, hx⟩) else σ) = _
    rw [dite_eq_left_of_eq_true (eq_true p.2)]; dsimp only [g_M, w_raw]
    by_cases hpS : p.1 ∈ S₀
    · rw [hχ_S₀ p.1 (subset_closure hpS)]; ring
    · have hnotSt : (f t p).1 ∉ S t := mt (hfS t ht p).mp hpS
      have hv_pole := ((isIsolatedChiralSkyrmionPole_iff _ _ _ _).mp (hiso t ht)).2.2.2.2.2.2
        (f t p).1 (f t p).2 hnotSt
      rw [hv_pole, verticalPole_apply_two]; ring
  have hzero_out : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, x ∉ S₀ → g (t, x) ≠ 0 := by
    intro t ht x hxM hxS₀
    rw [hg_eq_M t ht ⟨x, hxM⟩]
    have hv_pole := ((isIsolatedChiralSkyrmionPole_iff _ _ _ _).mp (hiso t ht)).2.2.2.2.2.2
      (f t ⟨x, hxM⟩).1 (f t ⟨x, hxM⟩).2 (mt (hfS t ht ⟨x, hxM⟩).mp hxS₀)
    rw [hv_pole, verticalPole_apply_two]; exact hσ_ne
  have hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ S₀, g (t, x) = 0 →
      fderiv ℝ (fun y ↦ g (t, y)) x ≠ 0 := by
    intro t ht x hxS₀ hgx0
    have hxM : x ∈ M := hS₀M (subset_closure hxS₀)
    let p₀ : M := ⟨x, hxM⟩
    let y₀ : Euc2 := (f t p₀).1
    have hy₀_St : y₀ ∈ S t := (hfS t ht p₀).mpr hxS₀
    rcases (isIsolatedChiralSkyrmionPole_iff _ _ _ _).mp (hiso t ht) with
      ⟨_, _, _, hvt_sm, _, hvt_hel, _⟩
    have hvt_d : DifferentiableAt ℝ (v t) y₀ :=
      (hvt_sm.differentiableOn (by simp) y₀ (f t p₀).2).differentiableAt
        (M.isOpen.mem_nhds (f t p₀).2)
    have hy₀_z : v t y₀ 2 = 0 := (hg_eq_M t ht p₀).symm.trans hgx0
    have hhel_y₀ := hvt_hel y₀ hy₀_St
    rw [EuclideanSpace.blochHelicity_apply] at hhel_y₀
    have hfd_vz := (EuclideanSpace.fderiv_z_ne_zero_of_blochHelicity_ne_zero hvt_d hy₀_z
      hhel_y₀).1
    let f_ext : Euc2 → Euc2 := Subtype.val.extend (Subtype.val ∘ f t) id
    let finv_ext : Euc2 → Euc2 := Subtype.val.extend (Subtype.val ∘ (f t).symm) id
    have hf_eq : ∀ q : M, f_ext q.1 = (f t q).1 :=
      fun q ↦ Subtype.val_injective.extend_apply (Subtype.val ∘ f t) id q
    have hfinv_eq : ∀ q : M, finv_ext q.1 = ((f t).symm q).1 :=
      fun q ↦ Subtype.val_injective.extend_apply (Subtype.val ∘ (f t).symm) id q
    have hf_d : DifferentiableAt ℝ f_ext x :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiff_subtype_val.comp (f t).contMDiff).contMDiffAt
        (x := p₀)).extend_subtypeVal id)).differentiableAt (by simp)
    have hfinv_d : DifferentiableAt ℝ finv_ext y₀ :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiff_subtype_val.comp (f t).symm.contMDiff).contMDiffAt
          (x := f t p₀)).extend_subtypeVal id)).differentiableAt (by simp)
    have hright_ev : f_ext ∘ finv_ext =ᶠ[𝓝 y₀] id := by
      filter_upwards [M.isOpen.mem_nhds (f t p₀).2] with z hz
      change f_ext (finv_ext z) = z
      rw [hfinv_eq ⟨z, hz⟩, hf_eq ((f t).symm ⟨z, hz⟩), (f t).apply_symm_apply]
    have hcomp_id : (fderiv ℝ f_ext x).comp (fderiv ℝ finv_ext y₀) =
        ContinuousLinearMap.id ℝ Euc2 := by
      have hx_eq : finv_ext y₀ = x := by rw [hfinv_eq (f t p₀), (f t).symm_apply_apply]
      have hc := ((hx_eq.symm ▸ hf_d.hasFDerivAt).comp y₀ hfinv_d.hasFDerivAt).fderiv
      rw [hx_eq] at hc
      rw [← hc, hright_ev.fderiv_eq, (hasFDerivAt_id y₀).fderiv]
    have hg_ev : (fun y ↦ g (t, y)) =ᶠ[𝓝 x] (fun z ↦ v t z 2) ∘ f_ext := by
      filter_upwards [M.isOpen.mem_nhds hxM] with y hy
      change g (t, y) = v t (f_ext y) 2
      rw [hf_eq ⟨y, hy⟩, hg_eq_M t ht ⟨y, hy⟩]
    have hg_fd : fderiv ℝ (fun y ↦ g (t, y)) x =
        (fderiv ℝ (fun z ↦ v t z 2) y₀).comp (fderiv ℝ f_ext x) := by
      have hvz_d : DifferentiableAt ℝ (fun z ↦ v t z 2) y₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).differentiableAt.comp y₀ hvt_d
      have hfx : f_ext x = y₀ := hf_eq p₀
      have hc := ((hfx.symm ▸ hvz_d.hasFDerivAt).comp x hf_d.hasFDerivAt).fderiv
      rw [hfx] at hc
      rw [hg_ev.fderiv_eq, hc]
    intro h0
    apply hfd_vz
    simpa [ContinuousLinearMap.comp_assoc, hcomp_id] using
      congrArg (fun L : Euc2 →L[ℝ] ℝ ↦ L.comp (fderiv ℝ finv_ext y₀)) (hg_fd.symm.trans h0)
  obtain ⟨ψ, hψ_sm, hψ0, hψ_out, hψ_lvl⟩ :=
    EuclideanSpace.exists_levelSetPreserving_isotopy M g hg_cd S₀ hS₀M hS₀_comp hzero_out hreg
  let Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M := fun t ↦ (ψ t).trans (f t)
  have hψ_S₀ : ∀ (t : ℝ) (p : M), (ψ t p).1 ∈ S₀ ↔ p.1 ∈ S₀ := fun t p ↦
    ⟨fun hp' ↦ by_contra fun hp ↦ hp (by rwa [hψ_out t p hp] at hp'),
     fun hp ↦ by_contra fun hnot ↦ hnot (((ψ t).injective (hψ_out t (ψ t p) hnot)).symm ▸ hp)⟩
  have hΨ_S : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M, (Ψ t p).1 ∈ S t ↔ p.1 ∈ S₀ :=
    fun t ht p ↦ (hfS t ht (ψ t p)).trans (hψ_S₀ t p)
  have hΨ_front : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M,
      (Ψ t p).1 ∈ frontier (S t : Set Euc2) ↔ p.1 ∈ frontier (S₀ : Set Euc2) := fun t ht p ↦ by
    have hStM : closure (S t : Set Euc2) ⊆ M :=
      ((isIsolatedChiralSkyrmionPole_iff _ _ _ _).mp (hiso t ht)).2.1
    rw [mem_frontier_open_iff_preimage hStM (Ψ t p), mem_frontier_open_iff_preimage hS₀M p]
    let S₀_M : Set M := (Subtype.val : M → Euc2) ⁻¹' (S₀ : Set Euc2)
    let St_M : Set M := (Subtype.val : M → Euc2) ⁻¹' (S t : Set Euc2)
    have himg : (Ψ t).toHomeomorph '' S₀_M = St_M := by
      ext q; simp only [Set.mem_image]
      exact ⟨fun ⟨r, hr, hrq⟩ ↦ hrq ▸ (hΨ_S t ht r).mpr hr,
        fun hq ↦ ⟨(Ψ t).symm q, (hΨ_S t ht ((Ψ t).symm q)).mp (by simpa [St_M] using hq), by simp⟩⟩
    change Ψ t p ∈ frontier St_M ↔ p ∈ frontier S₀_M
    rw [← himg, ← (Ψ t).toHomeomorph.image_frontier]
    exact ⟨fun ⟨r, hr, hrp⟩ ↦ ((Ψ t).injective hrp) ▸ hr, fun hp ↦ ⟨p, hp, rfl⟩⟩
  have hΨ_vz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M,
      (v t (Ψ t p).1 2 = 0 ↔ v 0 p.1 2 = 0) ∧
      (0 < v t (Ψ t p).1 2 ↔ 0 < v 0 p.1 2) ∧
      (v t (Ψ t p).1 2 < 0 ↔ v 0 p.1 2 < 0) := fun t ht p ↦ by
    have h1 : g (t, (ψ t p).1) = v t (Ψ t p).1 2 := hg_eq_M t ht (ψ t p)
    have h0 : g (0, p.1) = v 0 p.1 2 := by simpa [hf0] using hg_eq_M 0 h0I p
    simpa only [h1, h0] using hψ_lvl t ht p
  have hΨ_nodal : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M,
      ((Ψ t p).1 ∈ nodalZeroSet (S t) (v t) ↔ p.1 ∈ nodalZeroSet S₀ (v 0)) ∧
      ((Ψ t p).1 ∈ skyrmionCurveSet (S t) (v t) ↔ p.1 ∈ skyrmionCurveSet S₀ (v 0)) :=
    fun t ht p ↦ ⟨by simp [mem_nodalZeroSet_iff, hΨ_S t ht p, (hΨ_vz t ht p).1],
      by simp [mem_skyrmionCurveSet_iff, hΨ_S t ht p, (hΨ_vz t ht p).1, hΨ_front t ht p]⟩
  refine ⟨Ψ, ⟨by simp [Ψ, hψ0, hf0], hf_smooth.comp (contMDiff_fst.prodMk hψ_sm)⟩,
    fun t ht p ↦ ⟨hΨ_S t ht p, hΨ_front t ht p⟩, hΨ_nodal, hΨ_vz, fun t ht ↦ ?_⟩
  have hStM : closure (S t : Set Euc2) ⊆ M :=
    ((isIsolatedChiralSkyrmionPole_iff _ _ _ _).mp (hiso t ht)).2.1
  have hS0_sub : (S₀ : Set Euc2) ⊆ M := subset_closure.trans hS₀M
  have hSt_sub : (S t : Set Euc2) ⊆ M := subset_closure.trans hStM
  let e_nod := homeomorphSubdomainOfIff (Ψ t).toHomeomorph
    (fun _ hq ↦ hS0_sub ((mem_nodalZeroSet_iff _ _ _).mp hq).1)
    (fun _ hq ↦ hSt_sub ((mem_nodalZeroSet_iff _ _ _).mp hq).1) (fun p ↦ (hΨ_nodal t ht p).1)
  let e_sky := homeomorphSubdomainOfIff (Ψ t).toHomeomorph
    (fun _ hq ↦ (mem_skyrmionCurveSet_iff _ _ _).mp hq |>.elim
      (fun h ↦ hS0_sub h.1) (fun h ↦ hS₀M h.1))
    (fun _ hq ↦ (mem_skyrmionCurveSet_iff _ _ _).mp hq |>.elim
      (fun h ↦ hSt_sub h.1) (fun h ↦ hStM h.1)) (fun p ↦ (hΨ_nodal t ht p).2)
  let e_pos := homeomorphSubdomainOfIff (Ψ t).toHomeomorph
    (A := {q ∈ (S₀ : Set Euc2) | 0 < v 0 q 2}) (B := {q ∈ (S t : Set Euc2) | 0 < v t q 2})
    (fun _ hq ↦ hS0_sub hq.1) (fun _ hq ↦ hSt_sub hq.1)
    (fun p ↦ and_congr (hΨ_S t ht p) (hΨ_vz t ht p).2.1)
  let e_neg := homeomorphSubdomainOfIff (Ψ t).toHomeomorph
    (A := {q ∈ (S₀ : Set Euc2) | v 0 q 2 < 0}) (B := {q ∈ (S t : Set Euc2) | v t q 2 < 0})
    (fun _ hq ↦ hS0_sub hq.1) (fun _ hq ↦ hSt_sub hq.1)
    (fun p ↦ and_congr (hΨ_S t ht p) (hΨ_vz t ht p).2.2)
  exact ⟨⟨e_nod⟩, ⟨e_sky⟩, ⟨e_pos⟩, ⟨e_neg⟩, ⟨equivConnectedComponents e_nod⟩,
    ⟨equivConnectedComponents e_sky⟩, ⟨equivConnectedComponents e_pos⟩,
    ⟨equivConnectedComponents e_neg⟩⟩

/-- **Topological separation of Skyrmions and Skyrmioniums from the uniform vacuum**
(`main.tex:242-243`): if a smooth spin homotopy `V : ℝ × ℝ² → ℝ³` has $V_z > 0$ outside a compact
subset `K ⊆ M` on $t \in [0, 1]$, satisfies $V(0, p_0)_2 \le 0$ at some $p_0 \in M$ (as holds for
every $n\pi$-Skyrmion with $n \ge 1$, including $2\pi$-Skyrmionium), and reaches $V(1, p)_2 > 0$
everywhere on `M` at $t = 1$, then there exists $(t_*, p_*) \in [0, 1] \times K$ where both
$V(t_*, p_*)_2 = 0$ and `blochHelicity (fun q ↦ V (t_*, q)) p_* = 0`. -/
theorem vacuum_separation_obstruction
    (M : Opens (EuclideanSpace ℝ (Fin 2)))
    (V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hV_smooth : ContDiff ℝ ∞ V)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hKM : K ⊆ M)
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ M, p ∉ K → 0 < V (t, p) 2)
    (hinit : ∃ p₀ ∈ M, V (0, p₀) 2 ≤ 0)
    (hvac : ∀ p ∈ M, 0 < V (1, p) 2) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) 1, ∃ pStar ∈ K,
      V (tStar, pStar) 2 = 0 ∧ EuclideanSpace.blochHelicity (fun q ↦ V (tStar, q)) pStar = 0 := by
  by_contra hno; push Not at hno
  have hball : ∀ y : K, ∃ r : ℝ, 0 < r ∧ closedBall y.1 r ⊆ M := fun ⟨y, hy⟩ ↦ by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (M.isOpen.mem_nhds (hKM hy))
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hsub⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨s_fin, hs_cov⟩ := hK_comp.elim_finite_subcover
    (fun y : K ↦ ball y.1 (r y / 2)) (fun _ ↦ isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩)
  let U : Opens Euc2 := ⟨⋃ y ∈ s_fin, ball y.1 (r y / 2), isOpen_biUnion fun _ _ ↦ isOpen_ball⟩
  let B : Set Euc2 := ⋃ y ∈ s_fin, closedBall y.1 (r y)
  have hUB : (U : Set Euc2) ⊆ B := Set.iUnion₂_mono fun y _ ↦
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self (hr_pos y).le))
  have hB_closed : IsClosed B := s_fin.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have hclU_B : closure (U : Set Euc2) ⊆ B := closure_minimal hUB hB_closed
  have hUM : closure (U : Set Euc2) ⊆ M := hclU_B.trans (Set.iUnion₂_subset fun y _ ↦ hr_sub y)
  have hU_comp : IsCompact (closure (U : Set Euc2)) :=
    (s_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure hclU_B
  let fz : ℝ × Euc2 → ℝ := fun q ↦ V q 2
  have hfz : ContDiff ℝ ∞ fz :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp hV_smooth
  have hzero_out : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, x ∉ U → fz (t, x) ≠ 0 :=
    fun t ht x hxM hxU ↦ (hout t ht x hxM fun hxK ↦ hxU (hs_cov hxK)).ne'
  have hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, fz (t, x) = 0 →
      fderiv ℝ (fun y ↦ fz (t, y)) x ≠ 0 := by
    intro t ht x hxU hfx0
    have hxM : x ∈ M := hUM (subset_closure hxU)
    have hxK : x ∈ K := by_contra fun hxnotK ↦ (hout t ht x hxM hxnotK).ne' hfx0
    have hhel := hno t ht x hxK hfx0
    have hVt_d : DifferentiableAt ℝ (fun q ↦ V (t, q)) x :=
      (hV_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    rw [EuclideanSpace.blochHelicity_apply] at hhel
    exact (EuclideanSpace.fderiv_z_ne_zero_of_blochHelicity_ne_zero hVt_d hfx0 hhel).1
  obtain ⟨ψ, _, _, _, hψ_lvl⟩ :=
    EuclideanSpace.exists_levelSetPreserving_isotopy M fz hfz U hUM hU_comp hzero_out hreg
  obtain ⟨p₀, hp₀M, hp₀_le⟩ := hinit
  have hpos0 : 0 < V (0, p₀) 2 := (hψ_lvl 1 ⟨zero_le_one, le_rfl⟩ ⟨p₀, hp₀M⟩).2.1.mp
    (hvac _ (ψ 1 ⟨p₀, hp₀M⟩).2)
  exact not_lt_of_ge hp₀_le hpos0

/-- Specialization of `vacuum_separation_obstruction` to homotopies equal to `unitVertical` outside
`K` and ending at the uniform `unitVertical` vacuum on `M`. -/
theorem vacuum_separation_obstruction_unitVertical
    (M : Opens (EuclideanSpace ℝ (Fin 2)))
    (V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hV_smooth : ContDiff ℝ ∞ V)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hKM : K ⊆ M)
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ M, p ∉ K → V (t, p) = unitVertical)
    (hinit : ∃ p₀ ∈ M, V (0, p₀) 2 ≤ 0)
    (hvac : ∀ p ∈ M, V (1, p) = unitVertical) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) 1, ∃ pStar ∈ K,
      V (tStar, pStar) 2 = 0 ∧ EuclideanSpace.blochHelicity (fun q ↦ V (tStar, q)) pStar = 0 :=
  vacuum_separation_obstruction M V hV_smooth hK_comp hKM
    (fun t ht p hpM hpK ↦ by rw [hout t ht p hpM hpK, unitVertical_apply_two]; exact zero_lt_one)
    hinit (fun p hpM ↦ by rw [hvac p hpM, unitVertical_apply_two]; exact zero_lt_one)

end Papers.arxiv_2102_13126

end
