module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, "Shadowing as a
   Structural Property of the Space of Dynamical Systems", arXiv:2106.01957v2,
   https://arxiv.org/abs/2106.01957, DOI: https://doi.org/10.3934/dcds.2021197. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.HorvathExtension
public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2106_01957.Defs

import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Separation.Regular

/-!
# Perturbable Spaces and Nonautonomous Shadowing in `C(X, X)`

Sufficient conditions for perturbability of compact metric spaces (via Horvath $mc$-spaces and
total disconnectedness), concrete perturbability witnesses on the unit interval `[0, 1]` and the
Cantor space `ℕ → Bool`, nonautonomous shadowing characterization on weakly perturbable spaces,
and finite-orbit continuous approximation on perturbable maps and spaces.

## Main declarations

- `Papers.arxiv_2106_01957.isPerturbableSpace_of_isMCSpace`: every compact metric $mc$-space is
  perturbable.
- `Papers.arxiv_2106_01957.isPerturbableSpace_of_totallyDisconnectedSpace`: every compact
  totally disconnected metric space is perturbable.
- `Papers.arxiv_2106_01957.isPerturbableSpace_of_totallyDisconnected_or_isMCSpace`: combined
  perturbability criterion for compact metric spaces.
- `Papers.arxiv_2106_01957.isPerturbableSpace_unitInterval`: perturbability of `[0, 1]`.
- `Papers.arxiv_2106_01957.isPerturbableSpace_cantor`: perturbability of `ℕ → Bool`.
- `Papers.arxiv_2106_01957.exists_continuousSeq_orbit_of_isDeltaPseudoOrbitSeq`: realization of a
  nonautonomous `δ`-pseudo-orbit as an orbit of a nearby sequence in `C(X, X)`.
- `Papers.arxiv_2106_01957.hasShadowingSeqC_iff`: characterization of nonautonomous shadowing in
  `ℕ →ᵤ C(X, X)` on weakly perturbable compact metric spaces.
- `Papers.arxiv_2106_01957.hasShadowing_iff_seqC`: characterization of autonomous shadowing in
  `ℕ →ᵤ C(X, X)` on weakly perturbable compact metric spaces.
- `Papers.arxiv_2106_01957.exists_continuousMap_approx_orbit_of_isPerturbableMap`,
  `Papers.arxiv_2106_01957.exists_continuousMap_approx_orbit`: finite-prefix realization of
  consistent pseudo-orbits by nearby continuous self-maps.

## Source correspondence

Corresponds to `CGPOTP.tex`, Section 4:
- Proposition 11: `isPerturbableSpace_of_isMCSpace`,
  `isPerturbableSpace_of_totallyDisconnectedSpace`,
  `isPerturbableSpace_of_totallyDisconnected_or_isMCSpace`,
  `isPerturbableSpace_unitInterval`, `isPerturbableSpace_cantor`.
- Lemma 13: `exists_continuousSeq_orbit_of_isDeltaPseudoOrbitSeq`.
- Theorem 14: `hasShadowingSeqC_iff`.
- Corollary 15: `hasShadowing_iff_seqC`.
- Lemma 16: `exists_continuousMap_approx_orbit_of_isPerturbableMap`,
  `exists_continuousMap_approx_orbit`.
-/

public section

namespace Papers.arxiv_2106_01957

open Filter Set Topology
open scoped UniformConvergence

/-! ### Helper lemmas for separation and finite closed pasting -/

section Helpers

private lemma exists_sep_finset {X : Type*} [MetricSpace X] (F : Finset X) :
    ∃ η > 0, ∀ p q : F, p ≠ q → η < dist (p : X) q := by
  classical
  by_cases hpairs : F.offDiag.Nonempty
  · let η₀ : ℝ := F.offDiag.inf' hpairs (fun pq ↦ dist pq.1 pq.2)
    have hη₀ : 0 < η₀ := by
      rw [Finset.lt_inf'_iff]
      intro pq hpq
      exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2
    refine ⟨η₀ / 2, half_pos hη₀, fun p q hpq ↦ ?_⟩
    have hpq_off : ((p : X), (q : X)) ∈ F.offDiag :=
      Finset.mem_offDiag.mpr ⟨p.2, q.2, Subtype.coe_ne_coe.mpr hpq⟩
    have hle : η₀ ≤ dist (p : X) q := Finset.inf'_le (fun uv ↦ dist uv.1 uv.2) hpq_off
    linarith
  · refine ⟨1, zero_lt_one, fun p q hpq ↦ ?_⟩
    exfalso
    apply hpairs
    exact ⟨((p : X), (q : X)), Finset.mem_offDiag.mpr ⟨p.2, q.2, Subtype.coe_ne_coe.mpr hpq⟩⟩

private lemma continuousOn_biUnion_finset_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} (s : Finset ι) {A : ι → Set X} {g : X → Y}
    (hclosed : ∀ i ∈ s, IsClosed (A i)) (hcont : ∀ i ∈ s, ContinuousOn g (A i)) :
    ContinuousOn g (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t _ ih =>
    have hunion : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by
      ext x
      simp
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      (hcont a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)))
      (hclosed a (Finset.mem_insert_self a t))
      (isClosed_biUnion_finset fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))

private lemma continuous_of_finset_isClosed_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} (s : Finset ι) {A : ι → Set X} {B : Set X} {g : X → Y}
    (hA_closed : ∀ i ∈ s, IsClosed (A i)) (hB_closed : IsClosed B)
    (hcover : (⋃ i ∈ s, A i) ∪ B = Set.univ)
    (hA_cont : ∀ i ∈ s, ContinuousOn g (A i)) (hB_cont : ContinuousOn g B) :
    Continuous g := by
  rw [← continuousOn_univ, ← hcover]
  exact ContinuousOn.union_of_isClosed
    (continuousOn_biUnion_finset_isClosed s hA_closed hA_cont)
    hB_cont
    (isClosed_biUnion_finset hA_closed)
    hB_closed

private lemma exists_fset_lebesgue_radius {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {F : Topology.CStructure X} (hF : F.IsMCSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : X → Set X) (δ : ℝ),
      0 < δ ∧ δ ≤ ε / 4 ∧
      (∀ x : X, F.IsFSet (E x)) ∧
      (∀ x : X, E x ⊆ Metric.ball x (ε / 4)) ∧
      (∀ y : X, ∃ x : X, Metric.ball y δ ⊆ E x) := by
  choose E hEnhds hEF hEball using
    fun x : X ↦ hF.exists_isFSet_mem_nhds x (Metric.ball_mem_nhds x (by linarith : 0 < ε / 4))
  choose r hr_pos hr_sub using fun x : X ↦ Metric.mem_nhds_iff.mp (hEnhds x)
  have hcover : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (r x / 2) := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos (hr_pos y))⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨y⟩ := ‹Nonempty X›
    have hy := ht (Set.mem_univ y)
    simp [hemp] at hy
  let δ : ℝ := min (ε / 4) (t.inf' ht_ne (fun x ↦ r x / 2))
  have hδ_pos : 0 < δ := by
    refine lt_min (by linarith) ?_
    rw [Finset.lt_inf'_iff]
    exact fun x _ ↦ half_pos (hr_pos x)
  refine ⟨E, δ, hδ_pos, min_le_left _ _, hEF, hEball, fun y ↦ ?_⟩
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  refine ⟨x, fun z hz ↦ hr_sub x ?_⟩
  rw [Metric.mem_ball] at hz hyx ⊢
  have hδ_le : δ ≤ r x / 2 := (min_le_right _ _).trans (Finset.inf'_le (fun u ↦ r u / 2) hxt)
  linarith [dist_triangle z y x]

end Helpers

/-! ### Proposition 11: Perturbability of compact metric spaces -/

section PerturbabilityCriteria

/-- Every compact metric $mc$-space is perturbable. -/
theorem isPerturbableSpace_of_isMCSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : Topology.CStructure X} (hF : F.IsMCSpace) : IsPerturbableSpace X := by
  classical
  rw [isPerturbableSpace_iff]
  intro ε hε
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨1, zero_lt_one, fun f P g₀ _ ↦ ⟨f, ?_, fun p ↦ IsEmpty.elim hX p.1⟩⟩
    simpa only [dist_self] using hε
  · obtain ⟨E, δ, hδ_pos, hδ_le, hEF, hEball, hleb⟩ := exists_fset_lebesgue_radius hF hε
    refine ⟨δ, hδ_pos, fun f P g₀ hg₀ ↦ ?_⟩
    rcases P.eq_empty_or_nonempty with rfl | _
    · exact ⟨f, by simpa only [dist_self] using hε, fun p ↦ absurd p.2 (Finset.notMem_empty _)⟩
    · obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
        Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
          δ hδ_pos
      obtain ⟨η₂, hη₂_pos, hη₂⟩ := exists_sep_finset P
      let η : ℝ := min η₁ η₂
      have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
      let Xp : P → Set X := fun p ↦ Metric.closedBall (p : X) (η / 2)
      let Cp : P → Set X := fun p ↦ frontier (Xp p) ∪ {(p : X)}
      have hXp_closed : ∀ p : P, IsClosed (Xp p) := fun _ ↦ Metric.isClosed_closedBall
      have hp_mem_Xp : ∀ p : P, (p : X) ∈ Xp p := fun p ↦
        Metric.mem_closedBall_self (half_pos hη_pos).le
      have hCp_closed : ∀ p : P, IsClosed (Cp p) := fun _ ↦
        isClosed_frontier.union isClosed_singleton
      have hCp_sub_Xp : ∀ p : P, Cp p ⊆ Xp p := fun p ↦
        Set.union_subset (frontier_subset_iff_isClosed.mpr (hXp_closed p))
          (Set.singleton_subset_iff.mpr (hp_mem_Xp p))
      have hp_notMem_fr : ∀ p : P, (p : X) ∉ frontier (Xp p) := fun p hp ↦
        hp.2 (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (half_pos hη_pos)))
      have hXp_disj : ∀ p q : P, p ≠ q → Disjoint (Xp p) (Xp q) := by
        intro p q hpq
        rw [Set.disjoint_left]
        intro x hxp hxq
        rw [Metric.mem_closedBall] at hxp hxq
        have hlt : η < dist (p : X) q := (min_le_right _ _).trans_lt (hη₂ p q hpq)
        have htri : dist (p : X) q ≤ dist (p : X) x + dist x (q : X) := dist_triangle _ _ _
        rw [dist_comm (p : X) x] at htri
        linarith
      choose c hc using fun p : P ↦ hleb (f p)
      have hex_ext : ∀ p : P, ∃ gp : C(Xp p, X),
          gp ⟨(p : X), hp_mem_Xp p⟩ = g₀ p ∧
          (∀ y (hy : y ∈ frontier (Xp p)),
            gp ⟨y, frontier_subset_iff_isClosed.mpr (hXp_closed p) hy⟩ = f y) ∧
          Set.range gp ⊆ E (c p) := by
        intro p
        let A : Set (Xp p) := ((↑) : Xp p → X) ⁻¹' Cp p
        have hA_closed : IsClosed A := (hCp_closed p).preimage continuous_subtype_val
        have hA_ne : A.Nonempty := ⟨⟨(p : X), hp_mem_Xp p⟩, Or.inr rfl⟩
        let hp_sub : A → X := fun a ↦ if (a.1 : X) = (p : X) then g₀ p else f a.1
        have hp_cont : Continuous hp_sub := by
          let S : Set A := {a : A | (a.1 : X) = (p : X)}
          have hS_eq : S = {a : A | (a.1 : X) ∈ frontier (Xp p)}ᶜ := by
            ext a
            simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff]
            rcases a.2 with ha_fr | ha_eq
            · exact ⟨fun h ↦ absurd (h ▸ ha_fr) (hp_notMem_fr p), fun h ↦ absurd ha_fr h⟩
            · rw [Set.mem_singleton_iff] at ha_eq
              exact ⟨fun _ ↦ ha_eq ▸ hp_notMem_fr p, fun _ ↦ ha_eq⟩
          have hS_clopen : IsClopen S :=
            ⟨isClosed_singleton.preimage (continuous_subtype_val.comp continuous_subtype_val),
              hS_eq ▸ (isClosed_frontier.preimage
                (continuous_subtype_val.comp continuous_subtype_val)).isOpen_compl⟩
          refine Continuous.if (fun a ha ↦ ?_) continuous_const
            (f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
          rw [hS_clopen.frontier_eq] at ha
          exact False.elim ha
        have hp_range : Set.range hp_sub ⊆ E (c p) := by
          rintro _ ⟨a, rfl⟩
          refine hc p ?_
          rw [Metric.mem_ball]
          dsimp only [hp_sub]
          split_ifs with hap
          · exact hg₀ p
          · apply hη₁
            have ha_xp : (a.1 : X) ∈ Xp p := hCp_sub_Xp p a.2
            rw [Metric.mem_closedBall] at ha_xp
            exact lt_of_le_of_lt ha_xp ((half_lt_self hη_pos).trans_le (min_le_left _ _))
        obtain ⟨gp, hgp_eq, hgp_range⟩ :=
          Topology.CStructure.exists_continuous_extension_of_isMCSpace
            hA_closed hA_ne F hF hp_cont
        refine ⟨gp, ?_, ?_, hgp_range (E (c p)) (hEF (c p)) hp_range⟩
        · have hp_mem_A : ⟨(p : X), hp_mem_Xp p⟩ ∈ A := Or.inr rfl
          simpa [hp_sub] using hgp_eq ⟨⟨(p : X), hp_mem_Xp p⟩, hp_mem_A⟩
        · intro y hy
          have hy_mem_A : ⟨y, frontier_subset_iff_isClosed.mpr (hXp_closed p) hy⟩ ∈ A :=
            Or.inl hy
          have hyp : y ≠ (p : X) := fun h ↦ hp_notMem_fr p (h ▸ hy)
          simpa [hp_sub, hyp] using
            hgp_eq ⟨⟨y, frontier_subset_iff_isClosed.mpr (hXp_closed p) hy⟩, hy_mem_A⟩
      choose gp hgp_val hgp_fr hgp_range using hex_ext
      let g_fun : X → X := fun x ↦
        if h : ∃ p : P, x ∈ Xp p then gp (Classical.choose h) ⟨x, Classical.choose_spec h⟩ else f x
      have hg_on_Xp : ∀ (p : P) (x : X) (hx : x ∈ Xp p), g_fun x = gp p ⟨x, hx⟩ := by
        intro p x hx
        have h : ∃ q : P, x ∈ Xp q := ⟨p, hx⟩
        dsimp only [g_fun]
        split_ifs
        have hq_eq : Classical.choose h = p := by
          by_contra hne
          exact Set.disjoint_left.mp (hXp_disj _ _ hne) (Classical.choose_spec h) hx
        subst hq_eq
        rfl
      let B : Set X := (⋃ p : P, interior (Xp p))ᶜ
      have hB_closed : IsClosed B :=
        (isOpen_iUnion fun _ ↦ isOpen_interior).isClosed_compl
      have hg_on_B : ∀ x ∈ B, g_fun x = f x := by
        intro x hxB
        by_cases hex : ∃ p : P, x ∈ Xp p
        · obtain ⟨p, hxp⟩ := hex
          have hx_not_int : x ∉ interior (Xp p) := fun hint ↦
            hxB (Set.mem_iUnion.mpr ⟨p, hint⟩)
          have hx_fr : x ∈ frontier (Xp p) :=
            ⟨(closure_eq_iff_isClosed.mpr (hXp_closed p)).symm ▸ hxp, hx_not_int⟩
          rw [hg_on_Xp p x hxp, hgp_fr p x hx_fr]
        · dsimp only [g_fun]
          split_ifs
          rfl
      have hcover_XB : (⋃ p ∈ (Finset.univ : Finset P), Xp p) ∪ B = Set.univ := by
        refine Set.eq_univ_of_forall fun x ↦ ?_
        simp only [B, Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
          Set.mem_compl_iff, not_exists]
        by_cases hex : ∃ p : P, x ∈ Xp p
        · exact Or.inl hex
        · exact Or.inr fun p hint ↦ hex ⟨p, interior_subset hint⟩
      have hg_cont : Continuous g_fun := by
        refine continuous_of_finset_isClosed_cover (Finset.univ : Finset P)
          (fun p _ ↦ hXp_closed p) hB_closed hcover_XB (fun p _ ↦ ?_) ?_
        · rw [continuousOn_iff_continuous_domRestrict]
          convert (gp p).continuous using 1
          ext ⟨x, hx⟩
          exact hg_on_Xp p x hx
        · exact f.continuous.continuousOn.congr hg_on_B
      refine ⟨⟨g_fun, hg_cont⟩, ?_, fun p ↦ ?_⟩
      · refine lt_of_le_of_lt ((UniformFun.dist_le (by positivity)).mpr fun x ↦ ?_)
          (by linarith : 3 * ε / 4 < ε)
        by_cases hex : ∃ p : P, x ∈ Xp p
        · obtain ⟨p, hxp⟩ := hex
          have hgx : g_fun x = gp p ⟨x, hxp⟩ := hg_on_Xp p x hxp
          have hgx_ball : dist (g_fun x) (c p) < ε / 4 := by
            rw [hgx, ← Metric.mem_ball]
            exact hEball (c p) (hgp_range p ⟨⟨x, hxp⟩, rfl⟩)
          have hfp_ball : dist (f p) (c p) < ε / 4 := by
            rw [← Metric.mem_ball]
            exact hEball (c p) (hc p (Metric.mem_ball_self hδ_pos))
          have hfx_fp : dist (f x) (f p) < ε / 4 := by
            refine lt_of_lt_of_le (hη₁ ?_) hδ_le
            have hxp' : dist x (p : X) ≤ η / 2 := Metric.mem_closedBall.mp hxp
            exact lt_of_le_of_lt hxp' ((half_lt_self hη_pos).trans_le (min_le_left _ _))
          have h1 : dist (f x) (g_fun x) ≤
              dist (f x) (f p) + dist (f p) (c p) + dist (c p) (g_fun x) := by
            linarith [dist_triangle (f x) (f p) (g_fun x), dist_triangle (f p) (c p) (g_fun x)]
          rw [dist_comm (c p) (g_fun x)] at h1
          simp only [UniformFun.toFun_ofFun, ContinuousMap.coe_mk]
          linarith
        · have hgx : g_fun x = f x := by
            dsimp only [g_fun]
            split_ifs
            rfl
          simp only [UniformFun.toFun_ofFun, ContinuousMap.coe_mk, hgx, dist_self]
          linarith
      · change g_fun p = g₀ p
        rw [hg_on_Xp p p (hp_mem_Xp p), hgp_val p]

/-- Every compact totally disconnected metric space is perturbable. -/
theorem isPerturbableSpace_of_totallyDisconnectedSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [TotallyDisconnectedSpace X] : IsPerturbableSpace X := by
  classical
  rw [isPerturbableSpace_iff]
  intro ε hε
  refine ⟨ε / 4, by linarith, fun f P g₀ hg₀ ↦ ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | _
  · exact ⟨f, by simpa only [dist_self] using hε, fun p ↦ absurd p.2 (Finset.notMem_empty _)⟩
  · obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
        (ε / 2) (half_pos hε)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := exists_sep_finset P
    let η : ℝ := min η₁ η₂
    have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
    choose U hU_clopen hp_mem_U hU_ball using fun p : P ↦
      exists_isClopen_mem_of_isOpen (U := Metric.ball (p : X) (η / 2))
        Metric.isOpen_ball (Metric.mem_ball_self (half_pos hη_pos))
    let Xp : P → Set X := fun p ↦ U p \ ⋃ q ∈ (Finset.univ : Finset P).erase p, U q
    have hXp_clopen : ∀ p : P, IsClopen (Xp p) := fun p ↦
      (hU_clopen p).diff (isClopen_biUnion_finset fun q _ ↦ hU_clopen q)
    have hp_mem_Xp : ∀ p : P, (p : X) ∈ Xp p := by
      intro p
      refine ⟨hp_mem_U p, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
      intro q hqp hpU
      have hlt : η < dist (p : X) q := (min_le_right _ _).trans_lt (hη₂ p q hqp.symm)
      have hball : dist (p : X) q < η / 2 := Metric.mem_ball.mp (hU_ball q hpU)
      linarith
    have hXp_disj : ∀ p q : P, p ≠ q → Disjoint (Xp p) (Xp q) := by
      intro p q hpq
      rw [Set.disjoint_left]
      intro x hxp hxq
      apply hxp.2
      exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩, hxq.1⟩
    let g_fun : X → X := fun x ↦
      if h : ∃ p : P, x ∈ Xp p then g₀ (Classical.choose h) else f x
    have hg_on_Xp : ∀ (p : P) (x : X), x ∈ Xp p → g_fun x = g₀ p := by
      intro p x hx
      have h : ∃ q : P, x ∈ Xp q := ⟨p, hx⟩
      dsimp only [g_fun]
      split_ifs
      have hq_eq : Classical.choose h = p := by
        by_contra hne
        exact Set.disjoint_left.mp (hXp_disj _ _ hne) (Classical.choose_spec h) hx
      rw [hq_eq]
    let B : Set X := (⋃ p ∈ (Finset.univ : Finset P), Xp p)ᶜ
    have hB_closed : IsClosed B :=
      (isClopen_biUnion_finset fun p _ ↦ hXp_clopen p).compl.isClosed
    have hg_on_B : ∀ x ∈ B, g_fun x = f x := by
      intro x hxB
      have hex : ¬ ∃ p : P, x ∈ Xp p := fun ⟨p, hxp⟩ ↦
        hxB (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, hxp⟩)
      dsimp only [g_fun]
      split_ifs
      rfl
    have hg_cont : Continuous g_fun :=
      continuous_of_finset_isClosed_cover (Finset.univ : Finset P)
        (fun p _ ↦ (hXp_clopen p).isClosed) hB_closed (Set.union_compl_self _)
        (fun p _ ↦ continuousOn_const.congr fun x hx ↦ hg_on_Xp p x hx)
        (f.continuous.continuousOn.congr hg_on_B)
    refine ⟨⟨g_fun, hg_cont⟩, ?_, fun p ↦ ?_⟩
    · refine lt_of_le_of_lt ((UniformFun.dist_le (by positivity)).mpr fun x ↦ ?_)
        (by linarith : 3 * ε / 4 < ε)
      by_cases hex : ∃ p : P, x ∈ Xp p
      · obtain ⟨p, hxp⟩ := hex
        have hgx : g_fun x = g₀ p := hg_on_Xp p x hxp
        have hfx_fp : dist (f x) (f p) < ε / 2 := by
          apply hη₁
          have hxp' : dist x (p : X) < η / 2 := Metric.mem_ball.mp (hU_ball p hxp.1)
          exact hxp'.trans ((half_lt_self hη_pos).trans_le (min_le_left _ _))
        have hg₀_fp : dist (g₀ p) (f p) < ε / 4 := hg₀ p
        simp only [UniformFun.toFun_ofFun, ContinuousMap.coe_mk, hgx]
        have htri : dist (f x) (g₀ p) ≤ dist (f x) (f p) + dist (f p) (g₀ p) := dist_triangle _ _ _
        rw [dist_comm (f p) (g₀ p)] at htri
        linarith
      · have hgx : g_fun x = f x := by
          dsimp only [g_fun]
          split_ifs
          rfl
        simp only [UniformFun.toFun_ofFun, ContinuousMap.coe_mk, hgx, dist_self]
        linarith
    · change g_fun p = g₀ p
      exact hg_on_Xp p p (hp_mem_Xp p)

/-- A compact metric space is perturbable if it is totally disconnected or admits an $mc$-space
$c$-structure. -/
theorem isPerturbableSpace_of_totallyDisconnected_or_isMCSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] (hX : TotallyDisconnectedSpace X ∨ ∃ F : Topology.CStructure X, F.IsMCSpace) :
    IsPerturbableSpace X := by
  rcases hX with _ | ⟨_, hF⟩
  · exact isPerturbableSpace_of_totallyDisconnectedSpace
  · exact isPerturbableSpace_of_isMCSpace hF

/-! ### Concrete perturbable space witnesses -/

section Witnesses

private noncomputable def unitIntervalCStructure :
    Topology.CStructure (Set.Icc (0 : ℝ) 1) where
  toFun A :=
    ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      _root_.convexHull ℝ ((A.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) : Finset ℝ) : Set ℝ)
  nonempty {A} hA := by
    have hAne :
        ((A.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) : Finset ℝ) : Set ℝ).Nonempty :=
      Finset.coe_nonempty.mpr (hA.image _)
    obtain ⟨y, hy⟩ := hAne.convexHull (𝕜 := ℝ)
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact a.2) (convex_Icc (0 : ℝ) 1) hy
    exact ⟨⟨y, hyI⟩, hy⟩
  mono _ hAB :=
    Set.preimage_mono (convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image hAB)))
  contractible {A} hA := by
    have hAne :
        ((A.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) : Finset ℝ) : Set ℝ).Nonempty :=
      Finset.coe_nonempty.mpr (hA.image _)
    let S : Set ℝ :=
      _root_.convexHull ℝ ((A.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) : Finset ℝ) : Set ℝ)
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact a.2) (convex_Icc (0 : ℝ) 1)
    have hS_contr : ContractibleSpace S :=
      Convex.contractibleSpace (E := ℝ)
        (convex_convexHull ℝ
          ((A.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) : Finset ℝ) : Set ℝ))
        (hAne.convexHull (𝕜 := ℝ))
    let e : (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' S) ≃ₜ S :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hS_sub y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.contractibleSpace

private theorem isMCSpace_unitIntervalCStructure : unitIntervalCStructure.IsMCSpace := by
  rw [Topology.CStructure.isMCSpace_iff]
  intro x U hU
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr_pos, ?_, hrU⟩
  rw [Topology.CStructure.isFSet_iff]
  refine ⟨Metric.nonempty_ball.mpr hr_pos, fun {A} _ hAE ↦ ?_⟩
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) r) :=
    (convex_Icc (0 : ℝ) 1).inter (convex_ball (x : ℝ) r)
  have hsub : ((A.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) : Finset ℝ) : Set ℝ) ⊆
      Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) r := by
    intro y hy
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨a.2, hAE haA⟩
  intro y hy
  exact (convexHull_min hsub hconv hy).2

/-- The closed unit interval `Set.Icc (0 : ℝ) 1` is a perturbable compact metric space. -/
theorem isPerturbableSpace_unitInterval : IsPerturbableSpace (Set.Icc (0 : ℝ) 1) :=
  isPerturbableSpace_of_isMCSpace isMCSpace_unitIntervalCStructure

/-- The Cantor space `ℕ → Bool` (equipped with the standard cylinder ultrametric) is a perturbable
compact metric space. -/
theorem isPerturbableSpace_cantor :
    let m := PiNat.metricSpaceOfDiscreteUniformity
      (E := fun _ : ℕ ↦ Bool) (fun _ ↦ DiscreteUniformity.eq_principal_setRelId Bool)
    @IsPerturbableSpace (ℕ → Bool) m
      (@BoundedSpace.mk (ℕ → Bool) m.toPseudoMetricSpace.toBornology
        ((@Metric.isBounded_iff (ℕ → Bool) m.toPseudoMetricSpace Set.univ).mpr
          ⟨1, fun x _ y _ ↦ PiNat.dist_le_one (E := fun _ : ℕ ↦ Bool) x y⟩)) := by
  let m := PiNat.metricSpaceOfDiscreteUniformity
    (E := fun _ : ℕ ↦ Bool) (fun _ ↦ DiscreteUniformity.eq_principal_setRelId Bool)
  exact @isPerturbableSpace_of_totallyDisconnectedSpace (ℕ → Bool) m inferInstance inferInstance

end Witnesses

end PerturbabilityCriteria

/-! ### Lemma 13, Theorem 14, and Corollary 15: Nonautonomous shadowing in `C(X, X)` -/

section NonautonomousContinuous

variable {X : Type*} [MetricSpace X] [CompactSpace X]

scoped instance instBoundedSpaceContinuousMap : BoundedSpace C(X, X) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact @BoundedSpace.mk C(X, X) _
      (Metric.isBounded_iff.mpr ⟨0, fun f _ g _ ↦ by rw [Subsingleton.elim f g, dist_self]⟩)
  · exact @BoundedSpace.mk C(X, X) _
      ((Metric.isBounded_iff_subset_closedBall
        (ContinuousMap.const X (Classical.arbitrary X))).mpr
        ⟨Metric.diam (Set.univ : Set X), fun f _ ↦ by
          refine (ContinuousMap.dist_le Metric.diam_nonneg).mpr fun x ↦ ?_
          exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _)
            (Set.mem_univ _)⟩)

/-- Every `δ`-pseudo-orbit for a sequence `f : ℕ →ᵤ C(X, X)` on a weakly perturbable compact metric
space is realized as an exact nonautonomous orbit of a sequence `g : ℕ →ᵤ C(X, X)` within uniform
distance `≤ ε` of `f`. -/
theorem exists_continuousSeq_orbit_of_isDeltaPseudoOrbitSeq (hX : IsWeaklyPerturbableSpace X)
    (f : ℕ →ᵤ C(X, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbitSeq (fun i ↦ ⇑(UniformFun.toFun f i)) δ x →
      ∃ g : ℕ →ᵤ C(X, X), dist f g ≤ ε ∧
        ∀ i : ℕ, nonautonomousIterate (fun k ↦ ⇑(UniformFun.toFun g k)) i (x 0) = x i := by
  obtain ⟨δ, hδ, hweak⟩ := (isWeaklyPerturbableSpace_iff.mp hX) ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hstep : ∀ i : ℕ, ∃ gi : C(X, X),
      dist (UniformFun.ofFun (⇑(UniformFun.toFun f i))) (UniformFun.ofFun (⇑gi)) < ε ∧
      gi (x i) = x (i + 1) := by
    intro i
    refine hweak (UniformFun.toFun f i) (x i) (x (i + 1)) ?_
    rw [dist_comm]
    exact (isDeltaPseudoOrbitSeq_iff.mp hx) i
  choose g₀ hg₀_dist hg₀_val using hstep
  refine ⟨UniformFun.ofFun g₀, ?_, ?_⟩
  · refine (UniformFun.dist_le hε.le).mpr fun i ↦ ?_
    simp only [UniformFun.toFun_ofFun]
    refine (ContinuousMap.dist_le hε.le).mpr fun y ↦ ?_
    exact ((UniformFun.dist_le dist_nonneg).mp le_rfl y).trans (hg₀_dist i).le
  · intro i
    induction i with
    | zero => rw [nonautonomousIterate_zero, id_eq]
    | succ i ih =>
      rw [nonautonomousIterate_succ, Function.comp_apply, ih]
      simp only [UniformFun.toFun_ofFun, hg₀_val]

/-- On a weakly perturbable compact metric space `X`, a nonautonomous system `f : ℕ →ᵤ C(X, X)`
has shadowing if and only if for every `ε > 0` there exists `δ > 0` such that every orbit of
every `g : ℕ →ᵤ C(X, X)` with `dist g f < δ` is `ε`-shadowed by an `f`-orbit. -/
theorem hasShadowingSeqC_iff (hX : IsWeaklyPerturbableSpace X) (f : ℕ →ᵤ C(X, X)) :
    HasShadowingSeq (fun i ↦ ⇑(UniformFun.toFun f i)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : ℕ →ᵤ C(X, X), dist g f < δ → ∀ x : X,
        ∃ z : X, EpsilonShadows ε
          (fun i ↦ nonautonomousIterate (fun k ↦ ⇑(UniformFun.toFun f k)) i z)
          (fun i ↦ nonautonomousIterate (fun k ↦ ⇑(UniformFun.toFun g k)) i x) := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hshad⟩ := (hasShadowingSeq_iff.mp hf) ε hε
    refine ⟨δ, hδ, fun g hg x ↦ ?_⟩
    rw [dist_comm] at hg
    refine hshad _ ((isDeltaPseudoOrbitSeq_iff).mpr fun i ↦ ?_)
    rw [nonautonomousIterate_succ, Function.comp_apply]
    set y := nonautonomousIterate (fun k ↦ ⇑(UniformFun.toFun g k)) i x
    have h1 : dist (UniformFun.toFun f i y) (UniformFun.toFun g i y) ≤
        dist (UniformFun.toFun f i) (UniformFun.toFun g i) :=
      ContinuousMap.dist_apply_le_dist y
    have h2 : dist (UniformFun.toFun f i) (UniformFun.toFun g i) ≤ dist f g :=
      (UniformFun.dist_le dist_nonneg).mp le_rfl i
    exact lt_of_le_of_lt (h1.trans h2) hg
  · intro hpert
    rw [hasShadowingSeq_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, h⟩ := hpert ε hε
    have hδ₀_pos : (0 : ℝ) < δ₀ := hδ₀
    obtain ⟨δ, hδ, hreal⟩ :=
      exists_continuousSeq_orbit_of_isDeltaPseudoOrbitSeq hX f (half_pos hδ₀_pos)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨g, hgdist, hgorb⟩ := hreal x hx
    have hgf : dist g f < δ₀ := by
      rw [dist_comm]
      linarith
    obtain ⟨z, hz⟩ := h g hgf (x 0)
    refine ⟨z, ?_⟩
    have horb_eq :
        (fun i ↦ nonautonomousIterate (fun k ↦ ⇑(UniformFun.toFun g k)) i (x 0)) = x :=
      funext hgorb
    rwa [horb_eq] at hz

/-- On a weakly perturbable compact metric space `X`, a continuous map `f : C(X, X)` has
shadowing if and only if for every `ε > 0` there exists `δ > 0` such that every orbit of every
`g : ℕ →ᵤ C(X, X)` within distance `< δ` of the constant sequence `fun _ ↦ f` is `ε`-shadowed
by an `f`-orbit. -/
theorem hasShadowing_iff_seqC (hX : IsWeaklyPerturbableSpace X) (f : C(X, X)) :
    HasShadowing (⇑f) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : ℕ →ᵤ C(X, X), dist g (UniformFun.ofFun (fun _ ↦ f)) < δ →
        ∀ x : X, ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z)
          (fun i ↦ nonautonomousIterate (fun k ↦ ⇑(UniformFun.toFun g k)) i x) := by
  rw [← hasShadowingSeq_const_iff]
  let fseq : ℕ →ᵤ C(X, X) := UniformFun.ofFun (fun _ ↦ f)
  have hfseq_apply : (fun i ↦ ⇑(UniformFun.toFun fseq i)) = fun _ ↦ ⇑f := rfl
  rw [← hfseq_apply, hasShadowingSeqC_iff hX fseq]
  simp only [hfseq_apply, nonautonomousIterate_const]
  exact Iff.rfl

end NonautonomousContinuous

/-! ### Lemma 16: Finite-prefix approximation by nearby continuous maps -/

section FiniteApprox

variable {X : Type*} [MetricSpace X] [BoundedSpace X]

/-- If `f : C(X, X)` is a perturbable map and `x : ℕ → X` is a consistent `γ`-pseudo-orbit for
`f`, then every finite prefix `x 0, ..., x N` is realized as the orbit prefix of `z = x 0` under
some `g : C(X, X)` within uniform distance `< δ` of `f`. -/
theorem exists_continuousMap_approx_orbit_of_isPerturbableMap {f : C(X, X)}
    (hf : IsPerturbableMap f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ x →
      (∀ i j : ℕ, x i = x j → x (i + 1) = x (j + 1)) →
      ∀ N : ℕ, ∃ (g : C(X, X)) (z : X),
        dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < δ ∧
          ∀ i ≤ N, g^[i] z = x i := by
  classical
  obtain ⟨γ, hγ, hpert⟩ := (isPerturbableMap_iff.mp hf) δ hδ
  refine ⟨γ, hγ, fun x hx hcons N ↦ ?_⟩
  let F : Finset X := (Finset.range N).image x
  let g₀ : F → X := fun p ↦ x (Classical.choose (Finset.mem_image.mp p.2) + 1)
  have hg₀_eq : ∀ (i : ℕ) (hi : i < N),
      g₀ ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩ = x (i + 1) := by
    intro i hi
    let hiF : x i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hk : x (Classical.choose (Finset.mem_image.mp hiF)) = x i :=
      (Classical.choose_spec (Finset.mem_image.mp hiF)).2
    exact hcons _ i hk
  obtain ⟨g, hgdist, hgval⟩ := hpert F g₀ fun p ↦ by
    have hk : x (Classical.choose (Finset.mem_image.mp p.2)) = (p : X) :=
      (Classical.choose_spec (Finset.mem_image.mp p.2)).2
    have hstep : dist (f (x (Classical.choose (Finset.mem_image.mp p.2))))
        (x (Classical.choose (Finset.mem_image.mp p.2) + 1)) < γ :=
      (isDeltaPseudoOrbit_iff.mp hx) _
    rwa [hk, dist_comm] at hstep
  refine ⟨g, x 0, hgdist, fun i hiN ↦ ?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hiN)]
    have hi : i < N := Nat.lt_of_succ_le hiN
    let hiF : x i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    exact (hgval ⟨x i, hiF⟩).trans (hg₀_eq i hi)

/-- On a perturbable bounded metric space `X`, every consistent `γ`-pseudo-orbit for `f : C(X, X)`
has every finite prefix realized by an orbit of a continuous map `g : C(X, X)` within uniform
distance `< δ` of `f`. -/
theorem exists_continuousMap_approx_orbit (hX : IsPerturbableSpace X) (f : C(X, X))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ x →
      (∀ i j : ℕ, x i = x j → x (i + 1) = x (j + 1)) →
      ∀ N : ℕ, ∃ (g : C(X, X)) (z : X),
        dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < δ ∧
          ∀ i ≤ N, g^[i] z = x i :=
  exists_continuousMap_approx_orbit_of_isPerturbableMap (hX.isPerturbableMap f) hδ

end FiniteApprox

end Papers.arxiv_2106_01957
