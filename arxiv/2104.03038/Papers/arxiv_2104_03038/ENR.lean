module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.NeighborhoodRetract
public import Papers.arxiv_2104_03038.SymmetricTC
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.TietzeExtension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Euclidean Neighborhood Retracts and Locally Compact Partition Characterizations

This module formalizes the ENR locally compact partition characterizations of higher symmetric
topological complexity in Amit Kumar Paul and Debasis Sen, *Simplicial and combinatorial versions
of higher symmetric topological complexity* (`arXiv:2104.03038`, v1), together with the ENR
property of geometric realizations of finite simplicial complexes.

## Main declarations

- `Papers.arxiv_2104_03038.IsENR`: Euclidean Neighborhood Retract predicate, bridged to
  `Dynamics.EuclideanNeighborhoodRetraction` via `IsENR.of_euclideanNeighborhoodRetraction` and
  `isENR_iff_exists_euclideanNeighborhoodRetraction`.
- `Papers.arxiv_2104_03038.symmetricTC_eq_sInf_locallyCompact_section`: locally compact
  $\Sigma_n$-invariant partition characterization via piecewise continuous $\Sigma_n$-sections.
- `Papers.arxiv_2104_03038.symmetricTC_eq_sInf_locallyCompact_symmetricallyHomotopic`:
  locally compact $\Sigma_n$-invariant partition characterization via symmetric homotopies of
  coordinate projections.
- `Papers.arxiv_2104_03038.topologicalComplexity_eq_sInf_locallyCompact_homotopic`:
  non-symmetric locally compact partition characterization of $\mathsf{TC}_n(X)$ for ENRs.
- `Papers.arxiv_2104_03038.IsENR.of_finite_realization`: geometric realizations of finite
  simplicial complexes are ENRs.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`):
  - Proposition 2.8: `symmetricTC_eq_sInf_locallyCompact_section`.
  - Corollary 2.9: `symmetricTC_eq_sInf_locallyCompact_symmetricallyHomotopic`.
-/

public section

open Set Topology Filter unitInterval
open scoped ENNReal

namespace Papers.arxiv_2104_03038

section ENR

/-- A topological space $X$ is a **Euclidean Neighborhood Retract (ENR)** if it embeds as a retract
of an open subset $W$ of some finite-dimensional Euclidean space $\mathbb{R}^N$. -/
def IsENR (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (N : ℕ) (W : Set (Fin N → ℝ)), IsOpen W ∧
    ∃ (e : X → W) (r : W → X), Continuous e ∧ Continuous r ∧ ∀ x : X, r (e x) = x

theorem isENR_def (X : Type*) [TopologicalSpace X] :
    IsENR X ↔
      ∃ (N : ℕ) (W : Set (Fin N → ℝ)), IsOpen W ∧
        ∃ (e : X → W) (r : W → X), Continuous e ∧ Continuous r ∧ ∀ x : X, r (e x) = x := by
  rfl

/-- Any `Dynamics.EuclideanNeighborhoodRetraction X d` induces `IsENR X`. -/
theorem IsENR.of_euclideanNeighborhoodRetraction {X : Type*} [TopologicalSpace X] {d : ℕ}
    (R : Dynamics.EuclideanNeighborhoodRetraction X d) : IsENR X :=
  ⟨d, R.openSet, R.isOpen_openSet, fun x ↦ ⟨R.toFun x, R.mem_openSet x⟩,
    fun w ↦ R.retract w.1, R.continuous_toFun.subtype_mk _,
    continuousOn_iff_continuous_domRestrict.mp R.continuousOn_retract, fun x ↦ R.retract_toFun x⟩

/-- A nonempty space `X` satisfies `IsENR X` iff it admits a
`Dynamics.EuclideanNeighborhoodRetraction X d` for some `d : ℕ`. -/
theorem isENR_iff_exists_euclideanNeighborhoodRetraction {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    IsENR X ↔ ∃ d : ℕ, Nonempty (Dynamics.EuclideanNeighborhoodRetraction X d) := by
  classical
  refine ⟨fun ⟨N, W, hWopen, e, r, he, hr, hre⟩ ↦ ?_,
    fun ⟨_, ⟨R⟩⟩ ↦ IsENR.of_euclideanNeighborhoodRetraction R⟩
  let x₀ : X := Classical.arbitrary X
  refine ⟨N, ⟨{
    toFun := fun x ↦ (e x).1
    retract := fun v ↦ if hv : v ∈ W then r ⟨v, hv⟩ else x₀
    openSet := W
    isOpen_openSet := hWopen
    continuous_toFun := continuous_subtype_val.comp he
    continuousOn_retract := continuousOn_iff_continuous_domRestrict.mpr
      (hr.congr fun w ↦ by simp [Set.domRestrict, w.2])
    mem_openSet := fun x ↦ (e x).2
    retract_toFun := fun x ↦ by simp [(e x).2, hre x] }⟩⟩

private theorem isInducing_of_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {r : Y → X} (he : Continuous e) (hr : Continuous r)
    (hre : ∀ x, r (e x) = x) : Topology.IsInducing e where
  eq_induced := by
    apply le_antisymm
    · exact he.le_induced
    · intro U hU
      refine ⟨r ⁻¹' U, hr.isOpen_preimage U hU, ?_⟩
      ext x
      simp [hre x]

private theorem isClosed_sub_of_locallyCompactSpace_t2 {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {G : Set Y} (hG : LocallyCompactSpace G) : IsClosed (closure G \ G) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxcl : x ∈ closure G
  · have hxG : x ∈ G := by
      by_contra hnot
      exact hx ⟨hxcl, hnot⟩
    have : LocallyCompactSpace G := hG
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds (⟨x, hxG⟩ : G)
    rw [mem_nhds_induced] at hKnhds
    obtain ⟨u, hu, hVG⟩ := hKnhds
    rw [mem_nhds_iff] at hu
    obtain ⟨V, hVsub, hVopen, hxV⟩ := hu
    have hKimg : IsCompact (Subtype.val '' K) := hKcomp.image continuous_subtype_val
    have hKclosed : IsClosed (Subtype.val '' K) := hKimg.isClosed
    have hsub : V ∩ closure G ⊆ Subtype.val '' K := by
      calc V ∩ closure G ⊆ closure (V ∩ G) := hVopen.inter_closure
        _ ⊆ closure (Subtype.val '' K) := closure_mono (by
            intro y hy
            exact ⟨⟨y, hy.2⟩, hVG (hVsub hy.1), rfl⟩)
        _ = Subtype.val '' K := hKclosed.closure_eq
    filter_upwards [hVopen.mem_nhds hxV] with y hyV hybad
    rcases hybad with ⟨hycl, hynotG⟩
    obtain ⟨z, _, rfl⟩ := hsub ⟨hyV, hycl⟩
    exact hynotG z.2
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy hbad
    exact hy hbad.1

private theorem isClosed_in_open_complement {Y : Type*} [TopologicalSpace Y] (G : Set Y) :
    IsClosed {x : ↑((univ \ (closure G \ G) : Set Y)) | x.1 ∈ G} := by
  have heq : {x : ↑((univ \ (closure G \ G) : Set Y)) | x.1 ∈ G} =
      Subtype.val ⁻¹' closure G := by
    ext ⟨x, hx⟩
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_sdiff, mem_univ, true_and, not_and,
      not_not] at hx ⊢
    exact ⟨fun h ↦ subset_closure h, fun h ↦ hx h⟩
  rw [heq]
  exact isClosed_closure.preimage continuous_subtype_val

private theorem continuous_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : ℝ)))
  | @insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Subgroup-equivariant thickening of a locally compact subset $G_0 \subseteq X^n$ in an ENR $X$:
any continuous $H$-equivariant section over $G_0$ extends to a continuous $H$-equivariant section
over an $H$-invariant open neighborhood $U \supseteq G_0$. -/
private theorem exists_open_subgroup_section_of_locallyCompact
    {X : Type*} [TopologicalSpace X] (hX : IsENR X) {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n)))
    {G₀ : Set (Fin n → X)} (hGlc : LocallyCompactSpace G₀)
    (hGinv : ∀ g ∈ H, ∀ x ∈ G₀, permActTuple g x ∈ G₀)
    (s₀ : C(G₀, C(WedgeIntervals n, X)))
    (hsec : ∀ x : G₀, pathEvalMap X n (s₀ x) = x.1)
    (heq : ∀ (g : Equiv.Perm (Fin n)) (hg : g ∈ H) (x : G₀),
      s₀ ⟨permActTuple g x.1, hGinv g hg x.1 x.2⟩ = permActPath g (s₀ x)) :
    ∃ (U : Set (Fin n → X)) (hUinv : ∀ g ∈ H, ∀ x ∈ U, permActTuple g x ∈ U),
      IsOpen U ∧ G₀ ⊆ U ∧
      ∃ sU : C(U, C(WedgeIntervals n, X)),
        (∀ x : U, pathEvalMap X n (sU x) = x.1) ∧
        (∀ (g : Equiv.Perm (Fin n)) (hg : g ∈ H) (x : U),
          sU ⟨permActTuple g x.1, hUinv g hg x.1 x.2⟩ = permActPath g (sU x)) := by
  classical
  obtain ⟨N, W, hWopen, e, r, he, hr, hre⟩ := hX
  have hindX : Topology.IsInducing e := isInducing_of_leftInverse he hr hre
  have hembX : Topology.IsEmbedding e :=
    Topology.IsEmbedding.mk hindX fun x₁ x₂ h ↦ by simpa [hre] using congrArg r h
  have : T2Space X := hembX.t2Space
  have : SecondCountableTopology X := hindX.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace X := hembX.metrizableSpace
  let Y := Fin n → X
  let F : Set Y := closure G₀ \ G₀
  have hFclosed : IsClosed F := isClosed_sub_of_locallyCompactSpace_t2 hGlc
  let O : Set Y := univ \ F
  have hOopen : IsOpen O := isOpen_univ.sdiff hFclosed
  have hGO : G₀ ⊆ O := fun x hx ↦ ⟨trivial, fun hbad ↦ hbad.2 hx⟩
  have hFinv : ∀ g ∈ H, ∀ x ∈ F, permActTuple g x ∈ F := by
    intro g hg x ⟨hxcl, hxnG⟩
    refine ⟨?_, fun hxG ↦ hxnG ?_⟩
    · let hhomeo : Y ≃ₜ Y :=
        { toFun := permActTuple g
          invFun := permActTuple g⁻¹
          left_inv := fun y ↦ inv_permActTuple_self g y
          right_inv := fun y ↦ permActTuple_inv_self g y
          continuous_toFun := continuous_permActTuple g
          continuous_invFun := continuous_permActTuple g⁻¹ }
      have hmem : permActTuple g x ∈ hhomeo '' closure G₀ := ⟨x, hxcl, rfl⟩
      rw [hhomeo.image_closure] at hmem
      exact closure_mono (by
        rintro _ ⟨y, hyG, rfl⟩
        exact hGinv g hg y hyG) hmem
    · have := hGinv g⁻¹ (H.inv_mem hg) (permActTuple g x) hxG
      simpa using this
  have hOinv : ∀ g ∈ H, ∀ x ∈ O, permActTuple g x ∈ O :=
    fun g hg x hx ↦ ⟨trivial, fun hbad ↦
      hx.2 (by simpa using hFinv g⁻¹ (H.inv_mem hg) _ hbad)⟩
  let GsubO : Set O := {x : O | x.1 ∈ G₀}
  have hGsubO_closed : IsClosed GsubO := isClosed_in_open_complement G₀
  let S : Set (O × WedgeIntervals n) := GsubO ×ˢ univ
  have hSclosed : IsClosed S := hGsubO_closed.prod isClosed_univ
  let g₀ : S → (Fin N → ℝ) := fun p ↦ (e (s₀ ⟨p.1.1.1, p.2.1⟩ p.1.2)).1
  have hg₀_cont : Continuous g₀ := by
    have hmap : Continuous (fun p : G₀ × WedgeIntervals n ↦ s₀ p.1 p.2) :=
      Continuous.comp continuous_eval (s₀.continuous.prodMap continuous_id)
    let φ₁ : S → G₀ := fun p ↦ ⟨p.1.1.1, p.2.1⟩
    let φ₂ : S → WedgeIntervals n := fun p ↦ p.1.2
    have hφ₁ : Continuous φ₁ :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    have hφ₂ : Continuous φ₂ := continuous_snd.comp continuous_subtype_val
    exact continuous_subtype_val.comp (he.comp (hmap.comp (hφ₁.prodMk hφ₂)))
  have hSemb : Topology.IsClosedEmbedding (Subtype.val : S → O × WedgeIntervals n) :=
    Topology.IsClosedEmbedding.subtypeVal hSclosed
  have hexCoord : ∀ c : Fin N, ∃ Hc : C(O × WedgeIntervals n, ℝ),
      ∀ p : S, Hc p.1 = g₀ p c := by
    intro c
    let fn : C(S, ℝ) := ⟨fun p ↦ g₀ p c, (continuous_apply c).comp hg₀_cont⟩
    obtain ⟨Hc, hHc⟩ := fn.exists_extension hSemb
    exact ⟨Hc, fun p ↦ DFunLike.congr_fun hHc p⟩
  choose Htilde hHtilde_ext using hexCoord
  let Hext : O × WedgeIntervals n → (Fin N → ℝ) := fun p c ↦ Htilde c p
  have hHext_cont : Continuous Hext := continuous_pi fun c ↦ (Htilde c).continuous
  have hHext_agree : ∀ (x : Y) (hxG : x ∈ G₀) (hxO : x ∈ O) (w : WedgeIntervals n),
      Hext (⟨x, hxO⟩, w) = (e (s₀ ⟨x, hxG⟩ w)).1 := by
    intro x hxG hxO w
    ext c
    exact hHtilde_ext c ⟨(⟨x, hxO⟩, w), ⟨hxG, trivial⟩⟩
  let cardH : ℝ := (Fintype.card H : ℝ)
  have hcard_pos : 0 < cardH := Nat.cast_pos.mpr Fintype.card_pos
  let Havg : O × WedgeIntervals n → (Fin N → ℝ) := fun p c ↦
    cardH⁻¹ * ∑ g : H,
      Hext (⟨permActTuple g.1 p.1.1, hOinv g.1 g.2 p.1.1 p.1.2⟩, g.1 • p.2) c
  have hHavg_cont : Continuous Havg := by
    apply continuous_pi
    intro c
    apply continuous_const.mul
    refine continuous_sum_finset fun g _ ↦ ?_
    refine ((continuous_apply c).comp hHext_cont).comp ?_
    refine (((continuous_permActTuple g.1).comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk ?_
    exact (continuous_const_smul g.1).comp continuous_snd
  have hHavg_inv : ∀ (h : H) (x : O) (w : WedgeIntervals n),
      Havg (⟨permActTuple h.1 x.1, hOinv h.1 h.2 x.1 x.2⟩, h.1 • w) = Havg (x, w) := by
    intro h x w
    ext c
    dsimp [Havg]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
    have hmul : permActTuple (g : Equiv.Perm (Fin n)) (permActTuple h.1 x.1) =
        permActTuple ((Equiv.mulRight h g : H) : Equiv.Perm (Fin n)) x.1 := by
      change permActTuple g.1 (permActTuple h.1 x.1) = permActTuple (g * h).1 x.1
      rw [Subgroup.coe_mul, mul_permActTuple]
    have hsmul : (g : Equiv.Perm (Fin n)) • ((h : Equiv.Perm (Fin n)) • w) =
        ((Equiv.mulRight h g : H) : Equiv.Perm (Fin n)) • w := by
      change g.1 • (h.1 • w) = (g * h).1 • w
      rw [Subgroup.coe_mul, mul_smul]
    congr 1
    ext1
    · exact Subtype.ext hmul
    · exact hsmul
  have hHavg_agree : ∀ (x : Y) (hxG : x ∈ G₀) (hxO : x ∈ O) (w : WedgeIntervals n),
      Havg (⟨x, hxO⟩, w) = (e (s₀ ⟨x, hxG⟩ w)).1 := by
    intro x hxG hxO w
    ext c
    dsimp [Havg]
    have hterm : ∀ g : H,
        Hext (⟨permActTuple g.1 x, hOinv g.1 g.2 x hxO⟩, g.1 • w) c =
          (e (s₀ ⟨x, hxG⟩ w)).1 c := by
      intro g
      rw [hHext_agree (permActTuple g.1 x) (hGinv g.1 g.2 x hxG) (hOinv g.1 g.2 x hxO) (g.1 • w)]
      simp [heq g.1 g.2 ⟨x, hxG⟩, permActPath_apply, inv_smul_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [cardH]
    field_simp [ne_of_gt hcard_pos]
  let tubeSet1 : Set O := {x : O | ∀ w : WedgeIntervals n, Havg (x, w) ∈ W}
  have htube1_open : IsOpen tubeSet1 := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hsub : {x} ×ˢ (univ : Set (WedgeIntervals n)) ⊆ Havg ⁻¹' W := by
      rintro ⟨y, w⟩ ⟨rfl, _⟩
      exact hx w
    obtain ⟨U₀, V₀, hU₀, _, hxU₀, hV₀univ, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (hWopen.preimage hHavg_cont) hsub
    filter_upwards [hU₀.mem_nhds (hxU₀ rfl)] with y hy w
    exact hUV ⟨hy, hV₀univ trivial⟩
  let V : Set Y := {x : Y | ∃ hxO : x ∈ O, (⟨x, hxO⟩ : O) ∈ tubeSet1}
  have hVopen : IsOpen V := by
    have hVeq : V = Subtype.val '' tubeSet1 := by
      ext x
      simp only [V, mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    rw [hVeq]
    exact hOopen.isOpenMap_subtype_val tubeSet1 htube1_open
  have hGV : G₀ ⊆ V := by
    intro x hxG
    refine ⟨hGO hxG, fun w ↦ ?_⟩
    rw [hHavg_agree x hxG (hGO hxG) w]
    exact (e (s₀ ⟨x, hxG⟩ w)).2
  have hVinv : ∀ g ∈ H, ∀ x ∈ V, permActTuple g x ∈ V := by
    rintro g hg x ⟨hxO, hxV⟩
    refine ⟨hOinv g hg x hxO, fun w ↦ ?_⟩
    have := hxV (g⁻¹ • w)
    rwa [← hHavg_inv ⟨g, hg⟩ ⟨x, hxO⟩ (g⁻¹ • w), smul_inv_smul] at this
  let K : V × WedgeIntervals n → X := fun p ↦
    r ⟨Havg (⟨p.1.1, p.1.2.1⟩, p.2), p.1.2.2 p.2⟩
  have hK_cont : Continuous K := by
    refine hr.comp ((hHavg_cont.comp ?_).subtype_mk _)
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hK_inv : ∀ (g : H) (x : V) (w : WedgeIntervals n),
      K (⟨permActTuple g.1 x.1, hVinv g.1 g.2 x.1 x.2⟩, g.1 • w) = K (x, w) := by
    intro g x w
    dsimp [K]
    congr 1
    ext c
    exact congrFun (hHavg_inv g ⟨x.1, x.2.1⟩ w) c
  have hK_end : ∀ (x : Y) (hxG : x ∈ G₀) (hxV : x ∈ V) (j : Fin n),
      K (⟨x, hxV⟩, wedgeMk n 1 j) = x j := by
    intro x hxG hxV j
    dsimp [K]
    have heq1 : (⟨Havg (⟨x, hxV.1⟩, wedgeMk n 1 j), hxV.2 (wedgeMk n 1 j)⟩ : W) =
        e (s₀ ⟨x, hxG⟩ (wedgeMk n 1 j)) := by
      ext c
      exact congrFun (hHavg_agree x hxG hxV.1 (wedgeMk n 1 j)) c
    rw [heq1, hre, ← pathEvalMap_apply n (s₀ ⟨x, hxG⟩) j]
    exact congrFun (hsec ⟨x, hxG⟩) j
  let seg : V × (unitInterval × Fin n) → (Fin N → ℝ) := fun p ↦
    (1 - (p.2.1 : ℝ)) • (e (K (p.1, wedgeMk n 1 p.2.2))).1 +
      (p.2.1 : ℝ) • (e (p.1.1 p.2.2)).1
  have hseg_cont : Continuous seg := by
    dsimp [seg]
    have hu : Continuous (fun p : V × (unitInterval × Fin n) ↦ (p.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hleft : Continuous (fun p : V × (unitInterval × Fin n) ↦
        (e (K (p.1, wedgeMk n 1 p.2.2))).1) := by
      refine continuous_subtype_val.comp (he.comp (hK_cont.comp ?_))
      refine continuous_fst.prodMk ?_
      exact continuous_quotient_mk'.comp
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))
    have hright : Continuous (fun p : V × (unitInterval × Fin n) ↦ (e (p.1.1 p.2.2)).1) := by
      refine continuous_subtype_val.comp (he.comp ?_)
      have heval : Continuous (fun q : (V × unitInterval) × Fin n ↦ q.1.1.1 q.2) := by
        rw [continuous_prod_of_discrete_right]
        intro j
        exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
      exact heval.comp (Homeomorph.prodAssoc V unitInterval (Fin n)).symm.continuous
    exact ((continuous_const.sub hu).smul hleft).add (hu.smul hright)
  let tubeSet2 : Set V := {x : V | ∀ q : unitInterval × Fin n, seg (x, q) ∈ W}
  have htube2_open : IsOpen tubeSet2 := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hsub : {x} ×ˢ (univ : Set (unitInterval × Fin n)) ⊆ seg ⁻¹' W := by
      rintro ⟨y, q⟩ ⟨rfl, _⟩
      exact hx q
    obtain ⟨U₀, V₀, hU₀, _, hxU₀, hV₀univ, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (hWopen.preimage hseg_cont) hsub
    filter_upwards [hU₀.mem_nhds (hxU₀ rfl)] with y hy q
    exact hUV ⟨hy, hV₀univ trivial⟩
  let U : Set Y := {x : Y | ∃ hxV : x ∈ V, (⟨x, hxV⟩ : V) ∈ tubeSet2}
  have hUopen : IsOpen U := by
    have hUeq : U = Subtype.val '' tubeSet2 := by
      ext x
      simp only [U, mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    rw [hUeq]
    exact hVopen.isOpenMap_subtype_val tubeSet2 htube2_open
  have hGU : G₀ ⊆ U := by
    intro x hxG
    refine ⟨hGV hxG, fun ⟨u, j⟩ ↦ ?_⟩
    dsimp [seg]
    rw [hK_end x hxG (hGV hxG) j]
    have hlin : (1 - (u : ℝ)) • (e (x j)).1 + (u : ℝ) • (e (x j)).1 = (e (x j)).1 := by
      ext c
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    exact (e (x j)).2
  have hUinv : ∀ g ∈ H, ∀ x ∈ U, permActTuple g x ∈ U := by
    rintro g hg x ⟨hxV, hxU⟩
    refine ⟨hVinv g hg x hxV, fun ⟨u, j⟩ ↦ ?_⟩
    have h1 := hxU (u, g⁻¹ j)
    have hseg_eq : seg (⟨permActTuple g x, hVinv g hg x hxV⟩, (u, j)) =
        seg (⟨x, hxV⟩, (u, g⁻¹ j)) := by
      dsimp [seg]
      have hKeq : K (⟨permActTuple g x, hVinv g hg x hxV⟩, wedgeMk n 1 j) =
          K (⟨x, hxV⟩, wedgeMk n 1 (g⁻¹ j)) := by
        have := hK_inv ⟨g, hg⟩ ⟨x, hxV⟩ (wedgeMk n 1 (g⁻¹ j))
        simpa [perm_smul_wedgeMk] using this
      rw [hKeq]
      simp [permActTuple_apply]
    rwa [hseg_eq]
  let clamp01 : ℝ → unitInterval := fun t ↦
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp01 :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let f₁ : Fin n → U × unitInterval → X := fun j p ↦
    K (⟨p.1.1, p.1.2.1⟩, wedgeMk n (clamp01 (2 * (p.2 : ℝ))) j)
  let f₂ : Fin n → U × unitInterval → X := fun j p ↦
    let u : unitInterval := clamp01 (2 * (p.2 : ℝ) - 1)
    r ⟨seg (⟨p.1.1, p.1.2.1⟩, (u, j)), p.1.2.2 (u, j)⟩
  let branchPiece : Fin n → C(U × unitInterval, X) := fun j ↦
    { toFun := fun p ↦ if (p.2 : ℝ) ≤ 1 / 2 then f₁ j p else f₂ j p
      continuous_toFun := by
        have hs₁ : IsClosed {p : U × unitInterval | (p.2 : ℝ) ≤ 1 / 2} :=
          isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
        have hf₁ : Continuous (f₁ j) := by
          refine hK_cont.comp ?_
          refine ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk ?_
          exact (continuous_wedgeMk n j).comp
            (hclamp_cont.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
        have hf₂ : Continuous (f₂ j) := by
          refine hr.comp ((hseg_cont.comp ?_).subtype_mk _)
          refine ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk ?_
          exact (hclamp_cont.comp ((continuous_const.mul
            (continuous_subtype_val.comp continuous_snd)).sub continuous_const)).prodMk
              continuous_const
        refine Continuous.if (fun p hp ↦ ?_) hf₁ hf₂
        have hhalf : (p.2 : ℝ) = 1 / 2 := by
          have hle1 : (p.2 : ℝ) ≤ 1 / 2 := by
            have := hp.1
            rwa [hs₁.closure_eq] at this
          have hge1 : (1 / 2 : ℝ) ≤ (p.2 : ℝ) := by
            by_contra hlt
            push Not at hlt
            have hop : IsOpen {q : U × unitInterval | (q.2 : ℝ) < 1 / 2} :=
              isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
            have hsub : {q : U × unitInterval | (q.2 : ℝ) < 1 / 2} ⊆
                {q : U × unitInterval | (q.2 : ℝ) ≤ 1 / 2} :=
              fun _ (hq : (_ : ℝ) < 1 / 2) ↦ le_of_lt hq
            exact hp.2 (mem_interior.mpr ⟨_, hsub, hop, hlt⟩)
          linarith
        have h1 : f₁ j p = K (⟨p.1.1, p.1.2.1⟩, wedgeMk n 1 j) := by
          dsimp [f₁, clamp01]
          exact congrArg (fun u ↦ K (⟨p.1.1, p.1.2.1⟩, wedgeMk n u j))
            (Subtype.ext (by simp [hhalf]))
        have h2 : f₂ j p = K (⟨p.1.1, p.1.2.1⟩, wedgeMk n 1 j) := by
          dsimp [f₂, clamp01]
          have hu0 : (⟨max 0 (min 1 (2 * (p.2 : ℝ) - 1)),
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) = 0 := by
            apply Subtype.ext
            simp [hhalf]
          have hseg0 : (⟨seg (⟨p.1.1, p.1.2.1⟩, (0, j)), p.1.2.2 (0, j)⟩ : W) =
              e (K (⟨p.1.1, p.1.2.1⟩, wedgeMk n 1 j)) := by
            ext c
            simp [seg]
          simp only [hu0, hseg0, hre]
        rw [h1, h2] }
  have hbranch0 : ∀ (x : U) (j₁ j₂ : Fin n), branchPiece j₁ (x, 0) = branchPiece j₂ (x, 0) := by
    intro x j₁ j₂
    have hc0 : clamp01 (2 * 0) = 0 := Subtype.ext (by simp [clamp01])
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ j₁ (x, 0) else f₂ j₁ (x, 0)) =
      (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ j₂ (x, 0) else f₂ j₂ (x, 0))
    split_ifs
    · dsimp [f₁]
      rw [hc0, wedgeMk_zero n j₁ j₂]
    · norm_num at *
  let Hhom := wedgeParamLift branchPiece hbranch0
  refine ⟨U, hUinv, hUopen, hGU, ContinuousMap.curry Hhom, ?_, ?_⟩
  · intro x
    ext j
    rw [pathEvalMap_apply]
    have hc1 : clamp01 (2 * 1 - 1) = 1 :=
      Subtype.ext (by dsimp [clamp01]; norm_num)
    have hseg1 : (⟨seg (⟨x.1, x.2.1⟩, (1, j)), x.2.2 (1, j)⟩ : W) = e (x.1 j) := by
      ext c
      simp [seg]
    change Hhom (x, wedgeMk n 1 j) = x.1 j
    rw [wedgeParamLift_apply]
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ j (x, 1) else f₂ j (x, 1)) = x.1 j
    split_ifs
    · norm_num at *
    · dsimp [f₂]
      simp only [hc1, hseg1, hre]
  · intro g hg x
    ext w
    rw [permActPath_apply]
    change Hhom (⟨permActTuple g x.1, hUinv g hg x.1 x.2⟩, w) = Hhom (x, g⁻¹ • w)
    suffices hrel : ∀ w' : WedgeIntervals n,
        Hhom (⟨permActTuple g x.1, hUinv g hg x.1 x.2⟩, g • w') = Hhom (x, w') by
      simpa [smul_inv_smul] using hrel (g⁻¹ • w)
    intro w'
    refine Quotient.inductionOn w' fun ⟨t, j⟩ ↦ ?_
    change Hhom (⟨permActTuple g x.1, hUinv g hg x.1 x.2⟩, g • wedgeMk n t j) =
      Hhom (x, wedgeMk n t j)
    rw [perm_smul_wedgeMk, wedgeParamLift_apply, wedgeParamLift_apply]
    dsimp [branchPiece]
    split_ifs with ht
    · dsimp [f₁]
      have := hK_inv ⟨g, hg⟩ ⟨x.1, x.2.1⟩ (wedgeMk n (clamp01 (2 * (t : ℝ))) j)
      simpa [perm_smul_wedgeMk] using this
    · dsimp [f₂]
      congr 1
      ext c
      have hKeq : K (⟨permActTuple g x.1, hVinv g hg x.1 x.2.1⟩, wedgeMk n 1 (g j)) =
          K (⟨x.1, x.2.1⟩, wedgeMk n 1 j) := by
        have := hK_inv ⟨g, hg⟩ ⟨x.1, x.2.1⟩ (wedgeMk n 1 j)
        simpa [perm_smul_wedgeMk] using this
      simp only [seg, hKeq, permActTuple_apply_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem locallyCompactSpace_of_isENR {X : Type*} [TopologicalSpace X] (hX : IsENR X) :
    LocallyCompactSpace X := by
  obtain ⟨N, W, hWopen, e, r, he, hr, hre⟩ := hX
  have hindX : Topology.IsInducing e := isInducing_of_leftInverse he hr hre
  have hembX : Topology.IsEmbedding e :=
    Topology.IsEmbedding.mk hindX fun x₁ x₂ h ↦ by simpa [hre] using congrArg r h
  have : LocallyCompactSpace W := hWopen.locallyCompactSpace
  have hclosedEmb : Topology.IsClosedEmbedding e :=
    Topology.IsClosedEmbedding.mk hembX (by
      have hrange : range e = {w : W | e (r w) = w} := by
        ext w
        simp only [mem_range, mem_ofPred_eq]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, hre], fun hw ↦ ⟨r w, hw⟩⟩
      rw [hrange]
      exact isClosed_eq (he.comp hr) continuous_id)
  exact hclosedEmb.locallyCompactSpace

private def openCoverRefinement {Y : Type*} {m : ℕ} (U : Fin m → Set Y) (i : Fin m) : Set Y :=
  U i \ ⋃ (j : Fin m) (_ : j < i), U j

private theorem openCoverRefinement_props {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {m : ℕ} {U : Fin m → Set Y} (hUopen : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    (∀ i, openCoverRefinement U i ⊆ U i) ∧
    (∀ i, LocallyCompactSpace (openCoverRefinement U i)) ∧
    Pairwise (Function.onFun Disjoint (openCoverRefinement U)) ∧
    (⋃ i, openCoverRefinement U i) = univ := by
  refine ⟨fun _ _ h ↦ h.1, ?_, ?_, ?_⟩
  · intro i
    have : LocallyCompactSpace (U i) := (hUopen i).locallyCompactSpace
    let subG : Set (U i) := {y : U i | y.1 ∉ ⋃ (j : Fin m) (_ : j < i), U j}
    have hsubG_closed : IsClosed subG := by
      have hopen_union : IsOpen (⋃ (j : Fin m) (_ : j < i), U j) :=
        isOpen_iUnion fun j ↦ isOpen_iUnion fun (_ : j < i) ↦ hUopen j
      exact hopen_union.isClosed_compl.preimage continuous_subtype_val
    have heqG : openCoverRefinement U i ≃ₜ subG :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have : LocallyCompactSpace subG := hsubG_closed.locallyCompactSpace
    exact heqG.isClosedEmbedding.locallyCompactSpace
  · intro i₁ i₂ hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact hx₂.2 (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨hlt, hx₁.1⟩⟩)
    · exact hne rfl
    · exact hx₁.2 (mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨hgt, hx₂.1⟩⟩)
  · classical
    apply eq_univ_of_forall
    intro x
    have hx : ∃ i, x ∈ U i := mem_iUnion.mp (hUcov ▸ trivial)
    have hexNat : ∃ r : ℕ, ∃ h : r < m, x ∈ U ⟨r, h⟩ :=
      let ⟨i, hi⟩ := hx; ⟨i.1, i.2, hi⟩
    obtain ⟨hlt, hxU⟩ := Nat.find_spec hexNat
    refine mem_iUnion.mpr ⟨⟨Nat.find hexNat, hlt⟩, hxU, fun hbad ↦ ?_⟩
    simp only [mem_iUnion] at hbad
    obtain ⟨j, hji, hxj⟩ := hbad
    exact Nat.find_min hexNat hji ⟨j.2, hxj⟩

/-- Let $X$ be an ENR. Then $\mathsf{TC}^\Sigma_n(X)$ is the minimal integer $k$ such that there
exist a $\Sigma_n$-equivariant (not necessarily continuous) section $s : X^n \to C(I_n, X)$ of
$e_n$ and a partition $X^n = \bigsqcup_{i < k} G_i$ into pairwise disjoint locally compact
$\Sigma_n$-invariant subsets $G_i$ on each of which $s|_{G_i}$ is continuous. -/
theorem symmetricTC_eq_sInf_locallyCompact_section
    {X : Type*} [TopologicalSpace X] (hX : IsENR X) (n : ℕ) :
    symmetricTC X n =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (G : Fin m → Set (Fin n → X))
        (s : (Fin n → X) → C(WedgeIntervals n, X)),
        (k : ℕ∞) = m ∧
        (∀ i, LocallyCompactSpace (G i)) ∧
        (∀ i, IsActionInvariant (permActTuple (X := X) (n := n)) (G i)) ∧
        Pairwise (Function.onFun Disjoint G) ∧
        (⋃ i, G i) = univ ∧
        (∀ x, pathEvalMap X n (s x) = x) ∧
        (∀ (g : Equiv.Perm (Fin n)) (x : Fin n → X),
          s (permActTuple g x) = permActPath g (s x)) ∧
        (∀ i : Fin m, Continuous (fun x : G i ↦ s x.1))} := by
  have : LocallyCompactSpace X := locallyCompactSpace_of_isENR hX
  rw [symmetricTC_def, equivariantSectionalCategory_def]
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro k ⟨m, G, s, hk, hGlc, hGinv, _, hGcov, hsec, heq, hscont⟩
    have hexU : ∀ i : Fin m, ∃ (U : Set (Fin n → X))
        (hUinv : IsActionInvariant (permActTuple (X := X) (n := n)) U),
        IsOpen U ∧ G i ⊆ U ∧
        ∃ sU : C(U, C(WedgeIntervals n, X)),
          (∀ x : U, pathEvalMap X n (sU x) = x.1) ∧
          (∀ (g : Equiv.Perm (Fin n)) (x : Fin n → X) (hx : x ∈ U),
            sU ⟨permActTuple g x, hUinv g x hx⟩ = permActPath g (sU ⟨x, hx⟩)) := by
      intro i
      obtain ⟨U, hUinvH, hUopen, hGU, sU, hsecU, heqU⟩ :=
        exists_open_subgroup_section_of_locallyCompact hX ⊤ (hGlc i)
          (fun g _ x hx ↦ hGinv i g x hx)
          ⟨fun x : G i ↦ s x.1, hscont i⟩
          (fun x ↦ hsec x.1)
          (fun g _ x ↦ heq g x.1)
      exact ⟨U, fun g x hx ↦ hUinvH g trivial x hx, hUopen, hGU, sU, hsecU,
        fun g x hx ↦ heqU g trivial ⟨x, hx⟩⟩
    choose U hUinv hUopen hGU sU hsecU heqU using hexU
    have hUcov : (⋃ i, U i) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hGcov ▸ trivial : x ∈ ⋃ i, G i)
      exact mem_iUnion.mpr ⟨i, hGU i hi⟩
    exact ⟨m, U, sU, hUinv, hk, hUopen, hUcov, hsecU, heqU⟩
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, s, hUinv, hk, hUopen, hUcov, hsec, heq⟩
    let G := openCoverRefinement U
    obtain ⟨hGU, hGlc, hGdisj, hGcov⟩ := openCoverRefinement_props hUopen hUcov
    have hGinv : ∀ i, IsActionInvariant (permActTuple (X := X) (n := n)) (G i) := by
      intro i g x hx
      refine ⟨hUinv i g x hx.1, fun hbad ↦ hx.2 ?_⟩
      simp only [mem_iUnion] at hbad ⊢
      obtain ⟨j, hji, hxj⟩ := hbad
      exact ⟨j, hji, by simpa using hUinv j g⁻¹ (permActTuple g x) hxj⟩
    have hexG : ∀ x : Fin n → X, ∃ i, x ∈ G i := fun x ↦
      mem_iUnion.mp (by rw [hGcov]; trivial)
    let sGlob : (Fin n → X) → C(WedgeIntervals n, X) := fun x ↦
      s (Classical.choose (hexG x)) ⟨x, hGU _ (Classical.choose_spec (hexG x))⟩
    have hsGlob_mem : ∀ (i : Fin m) (x : Fin n → X) (hx : x ∈ G i),
        sGlob x = s i ⟨x, hGU i hx⟩ := by
      intro i x hx
      dsimp [sGlob]
      have hij : Classical.choose (hexG x) = i := by
        by_contra hne
        exact disjoint_left.mp (hGdisj hne) (Classical.choose_spec (hexG x)) hx
      subst hij
      rfl
    refine ⟨m, G, sGlob, hk, hGlc, hGinv, hGdisj, hGcov, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨i, hi⟩ := hexG x
      rw [hsGlob_mem i x hi]
      exact hsec i ⟨x, hGU i hi⟩
    · intro g x
      obtain ⟨i, hi⟩ := hexG x
      have hgx : permActTuple g x ∈ G i := hGinv i g x hi
      rw [hsGlob_mem i (permActTuple g x) hgx, hsGlob_mem i x hi]
      exact heq i g x (hGU i hi)
    · intro i
      have heq_fn : (fun x : G i ↦ sGlob x.1) =
          fun x : G i ↦ s i ⟨x.1, hGU i x.2⟩ := by
        funext x
        exact hsGlob_mem i x.1 x.2
      rw [heq_fn]
      exact (s i).continuous.comp (continuous_subtype_val.subtype_mk _)

/-- For an ENR $X$, $\mathsf{TC}^\Sigma_n(X)$ is the minimal integer $k$ such that $X^n$
partitions into $k$ pairwise disjoint locally compact $\Sigma_n$-invariant subsets $G_i$ on each
of which the coordinate projections $p_1, \dots, p_n : G_i \to X$ are symmetrically homotopic. -/
theorem symmetricTC_eq_sInf_locallyCompact_symmetricallyHomotopic
    {X : Type*} [TopologicalSpace X] (hX : IsENR X) (n : ℕ) :
    symmetricTC X n =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (G : Fin m → Set (Fin n → X))
        (hinv : ∀ i, IsActionInvariant (permActTuple (X := X) (n := n)) (G i)),
        (k : ℕ∞) = m ∧
        (∀ i, LocallyCompactSpace (G i)) ∧
        Pairwise (Function.onFun Disjoint G) ∧
        (⋃ i, G i) = univ ∧
        (∀ i, SymmetricallyHomotopic (subsetPermAct (hinv i)) (subsetProj (G i)))} := by
  rw [symmetricTC_eq_sInf_locallyCompact_section hX n]
  congr 1
  ext k
  constructor
  · rintro ⟨m, G, s, hk, hGlc, hGinv, hGdisj, hGcov, hsec, heq, hscont⟩
    refine ⟨m, G, hGinv, hk, hGlc, hGdisj, hGcov, fun i ↦ ?_⟩
    rw [symmetricallyHomotopic_proj_iff_exists_equivariantSection (hGinv i)]
    refine ⟨⟨fun x : G i ↦ s x.1, hscont i⟩, fun x ↦ hsec x.1, fun g x ↦ ?_⟩
    change s (subsetPermAct (hGinv i) g x).1 = permActPath g (s x.1)
    rw [subsetPermAct_coe]
    exact heq g x.1
  · rintro ⟨m, G, hGinv, hk, hGlc, hGdisj, hGcov, hsym⟩
    choose s hsec heq using fun i ↦
      (symmetricallyHomotopic_proj_iff_exists_equivariantSection (hGinv i)).mp (hsym i)
    have hexG : ∀ x : Fin n → X, ∃ i, x ∈ G i := fun x ↦
      mem_iUnion.mp (by rw [hGcov]; trivial)
    let sGlob : (Fin n → X) → C(WedgeIntervals n, X) := fun x ↦
      s (Classical.choose (hexG x)) ⟨x, Classical.choose_spec (hexG x)⟩
    have hsGlob_mem : ∀ (i : Fin m) (x : Fin n → X) (hx : x ∈ G i),
        sGlob x = s i ⟨x, hx⟩ := by
      intro i x hx
      dsimp [sGlob]
      have hij : Classical.choose (hexG x) = i := by
        by_contra hne
        exact disjoint_left.mp (hGdisj hne) (Classical.choose_spec (hexG x)) hx
      subst hij
      rfl
    refine ⟨m, G, sGlob, hk, hGlc, hGinv, hGdisj, hGcov, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨i, hi⟩ := hexG x
      rw [hsGlob_mem i x hi]
      exact hsec i ⟨x, hi⟩
    · intro g x
      obtain ⟨i, hi⟩ := hexG x
      have hgx : permActTuple g x ∈ G i := hGinv i g x hi
      rw [hsGlob_mem i (permActTuple g x) hgx, hsGlob_mem i x hi]
      have hsub : (⟨permActTuple g x, hgx⟩ : G i) = subsetPermAct (hGinv i) g ⟨x, hi⟩ :=
        Subtype.ext (subsetPermAct_coe (hGinv i) g ⟨x, hi⟩).symm
      rw [hsub]
      exact heq i g ⟨x, hi⟩
    · intro i
      have heq_fn : (fun x : G i ↦ sGlob x.1) = fun x : G i ↦ s i x := by
        funext x
        exact hsGlob_mem i x.1 x.2
      rw [heq_fn]
      exact (s i).continuous

/-- Non-symmetric ENR characterization: for an ENR $X$, $\mathsf{TC}_n(X)$ is the minimal integer
$k$ such that $X^n$ partitions into $k$ pairwise disjoint locally compact subsets $G_i$ on each of
which the coordinate projections $p_1, \dots, p_n : G_i \to X$ lie in the same homotopy class. -/
theorem topologicalComplexity_eq_sInf_locallyCompact_homotopic
    {X : Type*} [TopologicalSpace X] (hX : IsENR X) (n : ℕ) :
    topologicalComplexity X n =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (G : Fin m → Set (Fin n → X)),
        (k : ℕ∞) = m ∧
        (∀ i, LocallyCompactSpace (G i)) ∧
        Pairwise (Function.onFun Disjoint G) ∧
        (⋃ i, G i) = univ ∧
        (∀ i, HomotopicFamily (subsetProj (G i)))} := by
  have : LocallyCompactSpace X := locallyCompactSpace_of_isENR hX
  rw [topologicalComplexity_def, sectionalCategory_def]
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro k ⟨m, G, hk, hGlc, _, hGcov, hhom⟩
    choose s₀ hsec₀ using fun i ↦ (homotopicFamily_proj_iff_exists_section (G i)).mp (hhom i)
    have hexU : ∀ i : Fin m, ∃ (U : Set (Fin n → X)),
        IsOpen U ∧ G i ⊆ U ∧
        ∃ sU : C(U, C(WedgeIntervals n, X)), ∀ x : U, pathEvalMap X n (sU x) = x.1 := by
      intro i
      obtain ⟨U, _, hUopen, hGU, sU, hsecU, _⟩ :=
        exists_open_subgroup_section_of_locallyCompact hX ⊥ (hGlc i)
          (fun g hg x hx ↦ by rw [Subgroup.mem_bot.mp hg, one_permActTuple]; exact hx)
          (s₀ i) (hsec₀ i)
          (fun g hg x ↦ by
            have hg1 : g = 1 := Subgroup.mem_bot.mp hg
            subst hg1
            simp)
      exact ⟨U, hUopen, hGU, sU, hsecU⟩
    choose U hUopen hGU sU hsecU using hexU
    have hUcov : (⋃ i, U i) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hGcov ▸ trivial : x ∈ ⋃ i, G i)
      exact mem_iUnion.mpr ⟨i, hGU i hi⟩
    exact ⟨m, U, sU, hk, hUopen, hUcov, hsecU⟩
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, s, hk, hUopen, hUcov, hsec⟩
    obtain ⟨hGU, hGlc, hGdisj, hGcov⟩ := openCoverRefinement_props hUopen hUcov
    refine ⟨m, openCoverRefinement U, hk, hGlc, hGdisj, hGcov, fun i ↦ ?_⟩
    rw [homotopicFamily_proj_iff_exists_section]
    exact ⟨⟨fun x ↦ s i ⟨x.1, hGU i x.2⟩,
      (s i).continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
      fun x ↦ hsec i ⟨x.1, hGU i x.2⟩⟩

/-- The geometric realization $|K|$ of any finite abstract simplicial complex $K$ is an ENR. -/
theorem IsENR.of_finite_realization {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) :
    IsENR K.Realization := by
  classical
  obtain ⟨N, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let K' : AbstractSimplicialComplex (Fin N) :=
    (⊤ : AbstractSimplicialComplex (Fin N))
  let P : PreAbstractSimplicialComplex (Fin N) :=
    K.toPreAbstractSimplicialComplex.map eV
  have hPK' : P ≤ K'.toPreAbstractSimplicialComplex := le_top
  let Upos : Set (Fin N → ℝ) := ⋃ i : Fin N, {x | (0 : ℝ) < x i}
  have hUpos_open : IsOpen Upos :=
    isOpen_iUnion fun i ↦
      isOpen_lt (continuous_const : Continuous fun _ : Fin N → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  let posPart : (Fin N → ℝ) → Fin N → ℝ := fun x i ↦ max 0 (x i)
  let denom : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i : Fin N, posPart x i
  have hdenom_pos : ∀ x ∈ Upos, 0 < denom x := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    dsimp [denom, posPart]
    exact Finset.sum_pos' (fun j _ ↦ le_max_left 0 (x j))
      ⟨i, Finset.mem_univ i, lt_max_of_lt_right hi⟩
  let retrTop : Upos → K'.Realization := fun x ↦
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ posPart x.1 i / denom x.1), by
      rw [TauCeti.mem_standardGeometricComplex_space_iff]
      have hsum1 : (Finsupp.equivFunOnFinite.symm
          (fun i ↦ posPart x.1 i / denom x.1)).sum (fun _ r ↦ r) = 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div, div_self (ne_of_gt (hdenom_pos x.1 x.2))]
      refine ⟨fun i ↦ div_nonneg (le_max_left 0 _) (le_of_lt (hdenom_pos x.1 x.2)), hsum1, ?_⟩
      rw [TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.nonempty_iff_ne_empty]
      intro hemp
      have hzero : Finsupp.equivFunOnFinite.symm (fun i ↦ posPart x.1 i / denom x.1) = 0 :=
        Finsupp.support_eq_empty.mp hemp
      simp [hzero] at hsum1⟩
  have hretrTop_cont : Continuous retrTop := by
    have hfinK' : K'.faces.Finite := Set.toFinite K'.faces
    rw [(K'.isClosedEmbedding_realization_coe hfinK').isInducing.continuous_iff]
    apply continuous_pi
    intro i
    change Continuous (fun x : Upos ↦ posPart x.1 i / denom x.1)
    refine Continuous.div ?_ ?_ (fun x ↦ ne_of_gt (hdenom_pos x.1 x.2))
    · exact continuous_const.max ((continuous_apply i).comp continuous_subtype_val)
    · exact continuous_sum_finset fun j _ ↦
        continuous_const.max ((continuous_apply j).comp continuous_subtype_val)
  have hretrTop_fix : ∀ y : K'.Realization,
      ∃ hy : (fun i ↦ y.1 i) ∈ Upos, retrTop ⟨fun i ↦ y.1 i, hy⟩ = y := by
    intro y
    have hsum : ∑ i : Fin N, y.1 i = 1 := by
      simpa [Finsupp.sum_fintype] using AbstractSimplicialComplex.Realization.sum_eq_one K' y
    have hex : (fun i ↦ y.1 i) ∈ Upos := by
      rw [mem_iUnion]
      by_contra hnone
      push Not at hnone
      have hle : ∑ i : Fin N, y.1 i ≤ 0 := Finset.sum_nonpos fun i _ ↦ not_lt.mp (hnone i)
      linarith
    refine ⟨hex, Subtype.ext ?_⟩
    ext i
    have hpos : ∀ j : Fin N, posPart (fun k ↦ y.1 k) j = y.1 j := fun j ↦
      max_eq_right (AbstractSimplicialComplex.Realization.nonneg K' y j)
    have hden : denom (fun k ↦ y.1 k) = 1 := by
      simp [denom, hpos, hsum]
    simp [retrTop, hpos, hden]
  let Nbh : Set K'.Realization := K'.openSimplicialNeighborhood P
  have hNbh_open : IsOpen Nbh := K'.isOpen_openSimplicialNeighborhood P
  let W : Set (Fin N → ℝ) := {x : Fin N → ℝ | ∃ hx : x ∈ Upos, retrTop ⟨x, hx⟩ ∈ Nbh}
  have hWopen : IsOpen W := by
    have hWeq : W = Subtype.val '' (retrTop ⁻¹' Nbh) := by
      ext x
      simp only [W, mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
    rw [hWeq]
    exact hUpos_open.isOpenMap_subtype_val _ (hNbh_open.preimage hretrTop_cont)
  let hHomeo : {y : K'.Realization // y.1.support ∈ P} ≃ₜ K.Realization :=
    (K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (f := eV.toEmbedding) (L := K') rfl rfl hPK').symm
  let embW : K.Realization → W := fun z ↦
    ⟨fun i ↦ (hHomeo.symm z).1.1 i,
      ⟨(hretrTop_fix (hHomeo.symm z).1).1, by
        rw [(hretrTop_fix (hHomeo.symm z).1).2]
        exact K'.setOf_support_mem_subset_openSimplicialNeighborhood P (hHomeo.symm z).2⟩⟩
  let retrW : W → K.Realization := fun w ↦
    hHomeo (K'.openSimplicialNeighborhoodRetraction P ⟨retrTop ⟨w.1, w.2.1⟩, w.2.2⟩)
  refine ⟨N, W, hWopen, embW, retrW, ?_, ?_, ?_⟩
  · refine (continuous_pi fun i ↦ ?_).subtype_mk _
    exact (continuous_apply i).comp ((AbstractSimplicialComplex.continuous_realization_coe K').comp
      (continuous_subtype_val.comp hHomeo.symm.continuous))
  · refine hHomeo.continuous.comp ((K'.openSimplicialNeighborhoodRetraction P).continuous.comp ?_)
    exact (hretrTop_cont.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  · intro z
    dsimp only [retrW, embW]
    have hsub :
        (⟨retrTop ⟨fun i ↦ (hHomeo.symm z).1.1 i, (hretrTop_fix (hHomeo.symm z).1).1⟩,
          (embW z).2.2⟩ : K'.openSimplicialNeighborhood P) =
        Set.inclusion (K'.setOf_support_mem_subset_openSimplicialNeighborhood P)
          (hHomeo.symm z) :=
      Subtype.ext (hretrTop_fix (hHomeo.symm z).1).2
    rw [hsub, K'.openSimplicialNeighborhoodRetraction_inclusion, hHomeo.apply_symm_apply]

end ENR

end Papers.arxiv_2104_03038
