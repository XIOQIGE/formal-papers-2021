module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09716.Grothendieck
public import Papers.arxiv_2109_09716.PreissSimon

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Proposition 1 (``) and Pseudocompact–Countably Compact Extension

Formalizes unconditionally under standard Lean axioms:

1. **Pseudocompact-by-countably-compact closure continuity and extension**: for a pseudocompact
   space $X_1$ and a countably compact space $X_2$, every function in the pointwise closure of
   $\{x_2 \mapsto \Phi(x_1, x_2) \mid x_1 \in X_1\}$ for a separately continuous
   $\Phi : X_1 \times X_2 \to \mathbb{R}$ is continuous on $X_2$
   (`continuous_of_mem_closure_range_of_pseudocompact_countablyCompact`), and $\Phi$ extends to a
   separately continuous function on $\beta X_1 \times \beta X_2$
   (`extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact`).
2. **Full equivalence of Proposition 1 (``, lines 195–207)**: all six conditions
   `(a)`–`(f)` for pseudocompact spaces $X_1, X_2$ and separately continuous
   $\Phi : X_1 \times X_2 \to \mathbb{R}$ are equivalent (`proposition_p1_tfae`).

## Main declarations

- `Papers.arxiv_2109_09716.continuous_of_mem_closure_range_of_pseudocompact_countablyCompact`:
  pointwise closure continuity for pseudocompact $\times$ countably compact spaces.
- `Papers.arxiv_2109_09716.extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact`,
  `Papers.arxiv_2109_09716.extendsSeparatelyContinuous₂_of_countablyCompact_isPseudocompact`:
  binary extension for pseudocompact $\times$ countably compact spaces.
- `Papers.arxiv_2109_09716.extends_both_of_extends_right`,
  `Papers.arxiv_2109_09716.extends_both_of_extends_left`,
  `Papers.arxiv_2109_09716.proposition_p1_tfae`,
  `Papers.arxiv_2109_09716.proposition_p1_isEberleinCompact_iff`: full 6-way equivalence of
  Proposition 1 (in both `EberleinCompactSpace` and `IsEberleinCompact` formulations).

## Source correspondence

- `scfps.tex`:
  - Section 2, Proposition 1 (``, lines 195–207): `proposition_p1_tfae`,
    `proposition_p1_isEberleinCompact_iff`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section ClosureContinuityAndBinaryExtension

private structure PseudoGrothStep {X₁ X₂ : Type*} (Φ : X₁ × X₂ → ℝ) (h : X₂ → ℝ)
    (x₂₀ : X₂) (ε : ℝ) (prev : List (X₁ × X₂)) where
  a : X₁
  b : X₂
  close_prev_b : ∀ p ∈ prev, |Φ (p.1, b) - Φ (p.1, x₂₀)| < ε / 4
  gap_b : ε ≤ |h b - h x₂₀|
  close_a_x₀ : |Φ (a, x₂₀) - h x₂₀| < ε / 4
  close_a_b : |Φ (a, b) - h b| < ε / 4
  close_a_prev : ∀ p ∈ prev, |Φ (a, p.2) - h p.2| < ε / 4

private noncomputable def pseudoGrothStep {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂)))
    {x₂₀ : X₂} {ε : ℝ} (hε : 0 < ε)
    (hdisc : ∀ V ∈ 𝓝 x₂₀, ∃ x₂ ∈ V, ε ≤ |h x₂ - h x₂₀|)
    (prev : List (X₁ × X₂)) : PseudoGrothStep Φ h x₂₀ ε prev := by
  classical
  let V : Set X₂ := ⋂ p ∈ prev.toFinset, {x₂ : X₂ | |Φ (p.1, x₂) - Φ (p.1, x₂₀)| < ε / 4}
  have hV_nhds : V ∈ 𝓝 x₂₀ :=
    (isOpen_biInter_finset (s := prev.toFinset) fun p _ ↦
      isOpen_Iio.preimage (continuous_abs.comp ((hΦ.2 p.1).sub continuous_const))).mem_nhds
      (by simp [show 0 < ε / 4 by positivity])
  have hex_b : ∃ x₂ ∈ V, ε ≤ |h x₂ - h x₂₀| := hdisc V hV_nhds
  let b : X₂ := Classical.choose hex_b
  have hb := Classical.choose_spec hex_b
  let F : Finset X₂ := insert x₂₀ (insert b (prev.map Prod.snd).toFinset)
  let W : Set (X₂ → ℝ) := ⋂ y ∈ F, {g : X₂ → ℝ | |g y - h y| < ε / 4}
  have hWo : IsOpen W := isOpen_biInter_finset fun y _ ↦
    isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply y).sub continuous_const))
  have hhW : h ∈ W := by simp [W, show 0 < ε / 4 by positivity]
  have hcl : (W ∩ Set.range fun x₁ x₂ ↦ Φ (x₁, x₂)).Nonempty :=
    mem_closure_iff.mp hh W hWo hhW
  have hex_a : ∃ a : X₁, (fun x₂ ↦ Φ (a, x₂)) ∈ W := by
    obtain ⟨g, hgW, a, rfl⟩ := hcl
    exact ⟨a, hgW⟩
  let a : X₁ := Classical.choose hex_a
  have haW : (fun x₂ ↦ Φ (a, x₂)) ∈ W := Classical.choose_spec hex_a
  simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at haW
  refine
    { a := a
      b := b
      close_prev_b := fun p hp ↦ by
        have hp' : p ∈ prev.toFinset := List.mem_toFinset.mpr hp
        have hmem : b ∈ V := hb.1
        simp only [V, Set.mem_iInter, Set.mem_ofPred_eq] at hmem
        exact hmem p hp'
      gap_b := hb.2
      close_a_x₀ := haW x₂₀ (Finset.mem_insert_self _ _)
      close_a_b := haW b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      close_a_prev := fun p hp ↦ haW p.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))) }

private noncomputable def pseudoGrothPairList {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂)))
    {x₂₀ : X₂} {ε : ℝ} (hε : 0 < ε)
    (hdisc : ∀ V ∈ 𝓝 x₂₀, ∃ x₂ ∈ V, ε ≤ |h x₂ - h x₂₀|) : ℕ → List (X₁ × X₂)
  | 0 => []
  | n + 1 =>
    let d := pseudoGrothStep hΦ hh hε hdisc (pseudoGrothPairList hΦ hh hε hdisc n)
    (d.a, d.b) :: pseudoGrothPairList hΦ hh hε hdisc n

private lemma mapClusterPt_mem_closed_of_eventually' {Z : Type*} [TopologicalSpace Z]
    {z : ℕ → Z} {z₀ : Z} (hz : MapClusterPt z₀ atTop z)
    {ψ : Z → ℝ} (hψ : Continuous ψ) {S : Set ℝ} (hS : IsClosed S)
    (hev : ∀ᶠ n in atTop, ψ (z n) ∈ S) : ψ z₀ ∈ S := by
  have hmap : MapClusterPt (ψ z₀) atTop (ψ ∘ z) := by
    rw [MapClusterPt, ClusterPt, Filter.inf_neBot_iff] at hz ⊢
    intro U hU V hV
    rw [← Filter.map_map] at hV
    obtain ⟨w, hw1, hw2⟩ :=
      hz (hψ.continuousAt.preimage_mem_nhds hU) (Filter.mem_map.mp hV)
    exact ⟨ψ w, hw1, hw2⟩
  have hS_mem : S ∈ Filter.map (ψ ∘ z) atTop := Filter.mem_map.mpr hev
  rw [MapClusterPt, ClusterPt] at hmap
  have hne : (𝓝 (ψ z₀) ⊓ Filter.principal S).NeBot :=
    hmap.mono (le_inf inf_le_left (inf_le_right.trans (Filter.le_principal_iff.mpr hS_mem)))
  exact hS.closure_eq ▸ mem_closure_iff_clusterPt.mpr hne

/-- If `X₁` is pseudocompact and `X₂` is countably compact, then for any separately continuous
`Φ : X₁ × X₂ → ℝ`, every function in the pointwise closure of `{x₂ ↦ Φ (x₁, x₂) | x₁ : X₁}`
in `X₂ → ℝ` is continuous. -/
theorem continuous_of_mem_closure_range_of_pseudocompact_countablyCompact
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace.IsPseudocompact X₁] [CountablyCompactSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂))) :
    Continuous h := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₂₀
  by_contra hnot
  rw [ContinuousAt, (Metric.nhds_basis_ball (x := h x₂₀)).tendsto_right_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hdisc⟩ := hnot
  have hdisc' : ∀ V ∈ 𝓝 x₂₀, ∃ x₂ ∈ V, ε ≤ |h x₂ - h x₂₀| := fun V hV ↦ by
    obtain ⟨x₂, hx₂V, hdist⟩ := Filter.frequently_iff.mp hdisc hV
    exact ⟨x₂, hx₂V, not_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hdist)⟩
  let seqList := pseudoGrothPairList hΦ hh hε hdisc'
  let st : ∀ n : ℕ, PseudoGrothStep Φ h x₂₀ ε (seqList n) :=
    fun n ↦ pseudoGrothStep hΦ hh hε hdisc' (seqList n)
  let a : ℕ → X₁ := fun n ↦ (st n).a
  let b : ℕ → X₂ := fun n ↦ (st n).b
  have hmem_list : ∀ {k m : ℕ}, k < m → (a k, b k) ∈ seqList m := by
    intro k m hkm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  obtain ⟨bstar, -, hb_cl⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt
      b (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  let S : Set X₂ := insert x₂₀ (insert bstar (Set.range b))
  have hS_cnt : S.Countable := ((Set.countable_range b).insert bstar).insert x₂₀
  have : Countable ↥S := hS_cnt.to_subtype
  have : SecondCountableTopology (↥S → ℝ) := inferInstance
  have : T3Space (↥S → ℝ) := inferInstance
  have : TopologicalSpace.MetrizableSpace (↥S → ℝ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (↥S → ℝ)
  let πS : X₁ → (↥S → ℝ) := fun x₁ s ↦ Φ (x₁, s.1)
  have hπS_cont : Continuous πS := continuous_pi fun s ↦ hΦ.1 s.1
  let K : Set (↥S → ℝ) := Set.range πS
  have hK_ps : TopologicalSpace.IsPseudocompact K :=
    TopologicalSpace.IsPseudocompact.range hπS_cont
  have hK_cpt : CompactSpace K :=
    TopologicalSpace.IsPseudocompact.compactSpace_of_metrizableSpace
  obtain ⟨⟨qstar, hqstar⟩, -, hq_cl⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set K)).isCountablyCompact.seq_clusterPt
      (fun n : ℕ ↦ (⟨πS (a n), Set.mem_range_self (a n)⟩ : K))
      (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  obtain ⟨astar, rfl⟩ := hqstar
  have ha_cl : MapClusterPt (πS astar) atTop (fun n ↦ πS (a n)) := by
    rw [MapClusterPt, ClusterPt, Filter.inf_neBot_iff] at hq_cl ⊢
    intro U hU V hV
    have hV' : V ∈ Filter.map (Subtype.val ∘ fun n : ℕ ↦
        (⟨πS (a n), Set.mem_range_self (a n)⟩ : K)) atTop := hV
    rw [← Filter.map_map] at hV'
    obtain ⟨w, hw1, hw2⟩ :=
      hq_cl (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) (Filter.mem_map.mp hV')
    exact ⟨w.1, hw1, hw2⟩
  have hbm_mem : ∀ m : ℕ, b m ∈ S := fun m ↦
    Set.mem_insert_of_mem x₂₀ (Set.mem_insert_of_mem bstar (Set.mem_range_self m))
  have hbstar_mem : bstar ∈ S :=
    Set.mem_insert_of_mem x₂₀ (Set.mem_insert bstar _)
  have hlower : ∀ m : ℕ, 3 * ε / 4 ≤ |Φ (astar, b m) - h x₂₀| := by
    intro m
    have hev : ∀ᶠ k in atTop,
        πS (a k) ⟨b m, hbm_mem m⟩ ∈ {r : ℝ | 3 * ε / 4 ≤ |r - h x₂₀|} := by
      refine Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩
      change 3 * ε / 4 ≤ |Φ (a k, b m) - h x₂₀|
      have h1 : ε ≤ |h (b m) - h x₂₀| := (st m).gap_b
      have h2 : |Φ (a k, b m) - h (b m)| < ε / 4 := by
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · exact (st m).close_a_b
        · exact (st k).close_a_prev (a m, b m) (hmem_list hlt)
      have htri := abs_sub_le (h (b m)) (Φ (a k, b m)) (h x₂₀)
      rw [abs_sub_comm (h (b m)) (Φ (a k, b m))] at htri
      linarith
    have hclosed : IsClosed {r : ℝ | 3 * ε / 4 ≤ |r - h x₂₀|} :=
      isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually' ha_cl (continuous_apply ⟨b m, hbm_mem m⟩)
      hclosed hev
  have hlower_star : 3 * ε / 4 ≤ |Φ (astar, bstar) - h x₂₀| := by
    have hclosed : IsClosed {r : ℝ | 3 * ε / 4 ≤ |r - h x₂₀|} :=
      isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually' hb_cl (hΦ.2 astar) hclosed
      (Eventually.of_forall hlower)
  have hupper : ∀ k : ℕ, |Φ (a k, bstar) - h x₂₀| ≤ ε / 2 := by
    intro k
    have hev : ∀ᶠ m in atTop, Φ (a k, b m) ∈ {r : ℝ | |r - h x₂₀| ≤ ε / 2} := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun m hkm ↦ ?_⟩
      have h1 : |Φ (a k, x₂₀) - h x₂₀| < ε / 4 := (st k).close_a_x₀
      have h2 : |Φ (a k, b m) - Φ (a k, x₂₀)| < ε / 4 :=
        (st m).close_prev_b (a k, b k) (hmem_list (Nat.lt_of_succ_le hkm))
      have htri := abs_sub_le (Φ (a k, b m)) (Φ (a k, x₂₀)) (h x₂₀)
      change |Φ (a k, b m) - h x₂₀| ≤ ε / 2
      linarith
    have hclosed : IsClosed {r : ℝ | |r - h x₂₀| ≤ ε / 2} :=
      isClosed_Iic.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually' hb_cl (hΦ.2 (a k)) hclosed hev
  have hupper_star : |Φ (astar, bstar) - h x₂₀| ≤ ε / 2 := by
    have hclosed : IsClosed {r : ℝ | |r - h x₂₀| ≤ ε / 2} :=
      isClosed_Iic.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually' ha_cl (continuous_apply ⟨bstar, hbstar_mem⟩)
      hclosed (Eventually.of_forall hupper)
  linarith

/-- If `X₁` is pseudocompact and `X₂` is countably compact, then any separately continuous
function `Φ : X₁ × X₂ → ℝ` extends to a separately continuous function on
`StoneCech X₁ × StoneCech X₂`. -/
theorem extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [hps : TopologicalSpace.IsPseudocompact X₁] [CountablyCompactSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    ExtendsSeparatelyContinuous₂ Φ := by
  let φ : X₁ → (X₂ → ℝ) := fun x₁ x₂ ↦ Φ (x₁, x₂)
  have hφ_cont : Continuous φ := continuous_pi fun x₂ ↦ hΦ.1 x₂
  have hM : ∀ x₂ : X₂, ∃ M : ℝ, 0 ≤ M ∧ ∀ x₁ : X₁, Φ (x₁, x₂) ∈ Set.Icc (-M) M := by
    intro x₂
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (hps.isBounded_range ⟨fun x₁ ↦ Φ (x₁, x₂), hΦ.1 x₂⟩)
    refine ⟨max M 0, le_max_right M 0, fun x₁ ↦ ?_⟩
    have hx : |Φ (x₁, x₂)| ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨x₁, rfl⟩
    exact abs_le.mp (hx.trans (le_max_left M 0))
  choose M _ hMx₂ using hM
  let box : Set (X₂ → ℝ) := Set.univ.pi fun x₂ ↦ Set.Icc (-M x₂) (M x₂)
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_closed : IsClosed box := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hsub_box : Set.range φ ⊆ box := by
    rintro _ ⟨x₁, rfl⟩ x₂ _
    exact hMx₂ x₂ x₁
  let C : Set (X₂ → ℝ) := closure (Set.range φ)
  have hC_cpt : IsCompact C := hbox_cpt.of_isClosed_subset isClosed_closure
    (closure_minimal hsub_box hbox_closed)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
  have : T2Space C := inferInstance
  let φ₀ : X₁ → C := fun x₁ ↦ ⟨φ x₁, subset_closure ⟨x₁, rfl⟩⟩
  have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
  let hat_φ : StoneCech X₁ → C := stoneCechExtend hφ₀_cont
  let g₁ : StoneCech X₁ × X₂ → ℝ := fun p ↦ (hat_φ p.1).1 p.2
  have hg₁_sc : TopologicalSpace.SeparatelyContinuous g₁ := by
    refine ⟨fun x₂ ↦ ?_, fun y₁ ↦ ?_⟩
    · exact ((continuous_apply x₂).comp continuous_subtype_val).comp
        (continuous_stoneCechExtend hφ₀_cont)
    · exact continuous_of_mem_closure_range_of_pseudocompact_countablyCompact hΦ (hat_φ y₁).2
  have hg₁_ext : ∀ (x₁ : X₁) (x₂ : X₂), g₁ (stoneCechUnit x₁, x₂) = Φ (x₁, x₂) := by
    intro x₁ x₂
    have hext : hat_φ (stoneCechUnit x₁) = φ₀ x₁ :=
      stoneCechExtend_stoneCechUnit hφ₀_cont x₁
    change (hat_φ (stoneCechUnit x₁)).1 x₂ = Φ (x₁, x₂)
    rw [hext]
  obtain ⟨g₂, hg₂_sc, hg₂_ext⟩ := extendsSeparatelyContinuous₂_of_countablyCompact hg₁_sc
  refine ⟨fun p ↦ g₂ ((stoneCechStoneCechHomeomorph X₁).symm p.1, p.2), ⟨fun y₂ ↦ ?_, fun y₁ ↦ ?_⟩,
    fun x₁ x₂ ↦ ?_⟩
  · exact (hg₂_sc.1 y₂).comp (stoneCechStoneCechHomeomorph X₁).symm.continuous
  · exact hg₂_sc.2 ((stoneCechStoneCechHomeomorph X₁).symm y₁)
  · simp only [stoneCechStoneCechHomeomorph_symm_apply]
    rw [hg₂_ext (stoneCechUnit x₁) x₂, hg₁_ext x₁ x₂]

/-- Symmetric version of `extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact`:
if `X₁` is countably compact and `X₂` is pseudocompact, then any separately continuous
`Φ : X₁ × X₂ → ℝ` extends to a separately continuous function on
`StoneCech X₁ × StoneCech X₂`. -/
theorem extendsSeparatelyContinuous₂_of_countablyCompact_isPseudocompact
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [CountablyCompactSpace X₁] [TopologicalSpace.IsPseudocompact X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    ExtendsSeparatelyContinuous₂ Φ := by
  let Φ' : X₂ × X₁ → ℝ := fun p ↦ Φ (p.2, p.1)
  have hΦ' : TopologicalSpace.SeparatelyContinuous Φ' := ⟨fun x₁ ↦ hΦ.2 x₁, fun x₂ ↦ hΦ.1 x₂⟩
  obtain ⟨g, hg_sc, hg_ext⟩ :=
    extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact hΦ'
  refine ⟨fun p ↦ g (p.2, p.1), ⟨fun y₂ ↦ hg_sc.2 y₂, fun y₁ ↦ hg_sc.1 y₁⟩, fun x₁ x₂ ↦ ?_⟩
  exact hg_ext x₂ x₁

end ClosureContinuityAndBinaryExtension

section Proposition1Complete

/-- **Proposition 1 `(a) → (c)`** (`scfps.tex`, lines 200, 202): if $X_1$ is pseudocompact and
$\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function on
$X_1 \times \beta X_2$, then $\Phi$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2$. -/
theorem extends_both_of_extends_right {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace.IsPseudocompact X₁] {Φ : X₁ × X₂ → ℝ}
    (ha : ∃ g : X₁ × StoneCech X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (x₁, stoneCechUnit x₂) = Φ (x₁, x₂)) :
    ExtendsSeparatelyContinuous₂ Φ := by
  obtain ⟨g, hg_sc, hg_ext⟩ := ha
  obtain ⟨G, hG_sc, hG_ext⟩ :=
    extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact hg_sc
  refine ⟨fun p ↦ G (p.1, (stoneCechStoneCechHomeomorph X₂).symm p.2),
    ⟨fun y₂ ↦ hG_sc.1 ((stoneCechStoneCechHomeomorph X₂).symm y₂),
     fun y₁ ↦ (hG_sc.2 y₁).comp (stoneCechStoneCechHomeomorph X₂).symm.continuous⟩,
    fun x₁ x₂ ↦ ?_⟩
  simp only [stoneCechStoneCechHomeomorph_symm_apply]
  rw [hG_ext x₁ (stoneCechUnit x₂), hg_ext x₁ x₂]

/-- **Proposition 1 `(b) → (c)`** (`scfps.tex`, lines 201, 202): if $X_2$ is pseudocompact and
$\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function on
$\beta X_1 \times X_2$, then $\Phi$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2$. -/
theorem extends_both_of_extends_left {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace.IsPseudocompact X₂] {Φ : X₁ × X₂ → ℝ}
    (hb : ∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂)) :
    ExtendsSeparatelyContinuous₂ Φ := by
  obtain ⟨g, hg_sc, hg_ext⟩ := hb
  let Φ' : X₂ × X₁ → ℝ := fun p ↦ Φ (p.2, p.1)
  have ha' : ∃ g' : X₂ × StoneCech X₁ → ℝ,
      TopologicalSpace.SeparatelyContinuous g' ∧
        ∀ (x₂ : X₂) (x₁ : X₁), g' (x₂, stoneCechUnit x₁) = Φ' (x₂, x₁) :=
    ⟨fun p ↦ g (p.2, p.1), ⟨fun y₁ ↦ hg_sc.2 y₁, fun x₂ ↦ hg_sc.1 x₂⟩, fun x₂ x₁ ↦ hg_ext x₁ x₂⟩
  obtain ⟨G, hG_sc, hG_ext⟩ := extends_both_of_extends_right ha'
  refine ⟨fun p ↦ G (p.2, p.1), ⟨fun y₂ ↦ hG_sc.2 y₂, fun y₁ ↦ hG_sc.1 y₁⟩, fun x₁ x₂ ↦ ?_⟩
  exact hG_ext x₂ x₁

/-- **Proposition 1 (``, lines 195–207)**: full six-way equivalence for pseudocompact
spaces $X_1, X_2$ and a separately continuous function $\Phi : X_1 \times X_2 \to \mathbb{R}$ with
$\varphi = \Lambda^{\{1\}}_{X_1 \times X_2}(\Phi) : X_1 \to C_p(X_2)$:
1. `(a)`: $\Phi$ extends to a separately continuous function on $X_1 \times \beta X_2$;
2. `(b)`: $\Phi$ extends to a separately continuous function on $\beta X_1 \times X_2$;
3. `(c)`: $\Phi$ extends to a separately continuous function on $\beta X_1 \times \beta X_2$;
4. `(d)`: the closure of $\varphi(X_1)$ in $C_p(X_2)$ is compact;
5. `(e)`: $\varphi(X_1)$ is compact;
6. `(f)`: $\varphi(X_1)$ is an Eberlein compact space. -/
theorem proposition_p1_tfae {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace.IsPseudocompact X₁] [TopologicalSpace.IsPseudocompact X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    List.TFAE
      [∃ g : X₁ × StoneCech X₂ → ℝ,
        TopologicalSpace.SeparatelyContinuous g ∧
          ∀ (x₁ : X₁) (x₂ : X₂), g (x₁, stoneCechUnit x₂) = Φ (x₁, x₂),
       ∃ g : StoneCech X₁ × X₂ → ℝ,
        TopologicalSpace.SeparatelyContinuous g ∧
          ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂),
       ExtendsSeparatelyContinuous₂ Φ,
       IsCompact (closure (Set.range (curryPointwise₂ hΦ))),
       IsCompact (Set.range (curryPointwise₂ hΦ)),
       TopologicalSpace.EberleinCompactSpace (Set.range (curryPointwise₂ hΦ))] := by
  tfae_have 1 → 3 := extends_both_of_extends_right
  tfae_have 3 → 1 := extends_right_of_extends_both
  tfae_have 2 → 3 := extends_both_of_extends_left
  tfae_have 3 → 2 := extends_left_of_extends_both
  tfae_have 2 ↔ 4 := extends_left_iff_isCompact_closure_range hΦ
  tfae_have 3 → 6 := eberleinCompactSpace_range_of_extends_both hΦ
  tfae_have 6 → 5 := fun hf ↦
    @isCompact_of_eberleinCompactSpace _ _ (Set.range (curryPointwise₂ hΦ)) hf
  tfae_have 5 → 4 := isCompact_closure_of_isCompact
  tfae_finish

/-- **Proposition 1 `(c) ↔ (f)` in `IsEberleinCompact` set-predicate form** (`scfps.tex`,
lines 195–207): for pseudocompact spaces $X_1, X_2$ and a separately continuous function
$\Phi : X_1 \times X_2 \to \mathbb{R}$, $\Phi$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2$ if and only if $\varphi(X_1) \subseteq C_p(X_2)$ is Eberlein compact.
-/
theorem proposition_p1_isEberleinCompact_iff {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace.IsPseudocompact X₁]
    [TopologicalSpace.IsPseudocompact X₂] {Φ : X₁ × X₂ → ℝ}
    (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    ExtendsSeparatelyContinuous₂ Φ ↔
      TopologicalSpace.IsEberleinCompact (Set.range (curryPointwise₂ hΦ)) := by
  rw [TopologicalSpace.isEberleinCompact_iff_eberleinCompactSpace]
  exact ⟨eberleinCompactSpace_range_of_extends_both hΦ,
    fun hf ↦ extends_both_of_extends_left
      (@extends_left_of_eberleinCompactSpace_range _ _ _ _ Φ hΦ hf)⟩

end Proposition1Complete

end Papers.arxiv_2109_09716
