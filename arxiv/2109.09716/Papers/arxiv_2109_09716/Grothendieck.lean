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

public import Papers.arxiv_2109_09716.ProductSpaces

/-!
# Binary Grothendieck Extension Theorem for Countably Compact Spaces

Formalizes the binary product formulation of Grothendieck's theorem (Section 1,
`Theorem \ref{ti}(c)` for $n = 2$, `scfps.tex` lines 107–110, 119, 127) unconditionally under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09716.extendsSeparatelyContinuous₂_of_countablyCompact`: every separately
  continuous real-valued function on a product $X_1 \times X_2$ of countably compact spaces extends
  to a separately continuous function on $\beta X_1 \times \beta X_2$.

## Source correspondence

- `scfps.tex`:
  - Section 1 (`Theorem \ref{ti}(c)`, lines 107–110, 119, 127, $n = 2$ case):
    `extendsSeparatelyContinuous₂_of_countablyCompact`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section GrothendieckBinary

private structure GrothStepData {X₁ X₂ : Type*} (Φ : X₁ × X₂ → ℝ) (h : X₂ → ℝ)
    (x₂₀ : X₂) (ε : ℝ) (prev : List (X₁ × X₂)) where
  a : X₁
  b : X₂
  close_prev_b : ∀ p ∈ prev, |Φ (p.1, b) - Φ (p.1, x₂₀)| < ε / 4
  gap_b : ε ≤ |h b - h x₂₀|
  close_a_x₀ : |Φ (a, x₂₀) - h x₂₀| < ε / 4
  close_a_b : |Φ (a, b) - h b| < ε / 4
  close_a_prev : ∀ p ∈ prev, |Φ (a, p.2) - h p.2| < ε / 4

private noncomputable def grothStep {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂)))
    {x₂₀ : X₂} {ε : ℝ} (hε : 0 < ε)
    (hdisc : ∀ V ∈ 𝓝 x₂₀, ∃ x₂ ∈ V, ε ≤ |h x₂ - h x₂₀|)
    (prev : List (X₁ × X₂)) : GrothStepData Φ h x₂₀ ε prev := by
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

private noncomputable def grothPairList {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂)))
    {x₂₀ : X₂} {ε : ℝ} (hε : 0 < ε)
    (hdisc : ∀ V ∈ 𝓝 x₂₀, ∃ x₂ ∈ V, ε ≤ |h x₂ - h x₂₀|) : ℕ → List (X₁ × X₂)
  | 0 => []
  | n + 1 =>
    let d := grothStep hΦ hh hε hdisc (grothPairList hΦ hh hε hdisc n)
    (d.a, d.b) :: grothPairList hΦ hh hε hdisc n

private lemma mapClusterPt_mem_closed_of_eventually {Z : Type*} [TopologicalSpace Z]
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

private lemma continuous_of_mem_closure_range_of_countablyCompact {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [CountablyCompactSpace X₁]
    [CountablyCompactSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂))) : Continuous h := by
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
  let seqList := grothPairList hΦ hh hε hdisc'
  let st : ∀ n : ℕ, GrothStepData Φ h x₂₀ ε (seqList n) :=
    fun n ↦ grothStep hΦ hh hε hdisc' (seqList n)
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
  obtain ⟨astar, -, ha_cl⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt
      a (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  obtain ⟨bstar, -, hb_cl⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt
      b (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  have hlower : ∀ m : ℕ, 3 * ε / 4 ≤ |Φ (astar, b m) - h x₂₀| := by
    intro m
    have hev : ∀ᶠ k in atTop,
        Φ (a k, b m) ∈ {r : ℝ | 3 * ε / 4 ≤ |r - h x₂₀|} := by
      refine Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩
      have h1 : ε ≤ |h (b m) - h x₂₀| := (st m).gap_b
      have h2 : |Φ (a k, b m) - h (b m)| < ε / 4 := by
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · exact (st m).close_a_b
        · exact (st k).close_a_prev (a m, b m) (hmem_list hlt)
      have htri := abs_sub_le (h (b m)) (Φ (a k, b m)) (h x₂₀)
      rw [abs_sub_comm (h (b m)) (Φ (a k, b m))] at htri
      change 3 * ε / 4 ≤ |Φ (a k, b m) - h x₂₀|
      linarith
    have hclosed : IsClosed {r : ℝ | 3 * ε / 4 ≤ |r - h x₂₀|} :=
      isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually ha_cl (hΦ.1 (b m)) hclosed hev
  have hlower_star : 3 * ε / 4 ≤ |Φ (astar, bstar) - h x₂₀| := by
    have hclosed : IsClosed {r : ℝ | 3 * ε / 4 ≤ |r - h x₂₀|} :=
      isClosed_Ici.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually hb_cl (hΦ.2 astar) hclosed
      (Eventually.of_forall hlower)
  have hupper : ∀ k : ℕ, |Φ (a k, bstar) - h x₂₀| ≤ ε / 2 := by
    intro k
    have hev : ∀ᶠ m in atTop,
        Φ (a k, b m) ∈ {r : ℝ | |r - h x₂₀| ≤ ε / 2} := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun m hkm ↦ ?_⟩
      have h1 : |Φ (a k, x₂₀) - h x₂₀| < ε / 4 := (st k).close_a_x₀
      have h2 : |Φ (a k, b m) - Φ (a k, x₂₀)| < ε / 4 :=
        (st m).close_prev_b (a k, b k) (hmem_list (Nat.lt_of_succ_le hkm))
      have htri := abs_sub_le (Φ (a k, b m)) (Φ (a k, x₂₀)) (h x₂₀)
      change |Φ (a k, b m) - h x₂₀| ≤ ε / 2
      linarith
    have hclosed : IsClosed {r : ℝ | |r - h x₂₀| ≤ ε / 2} :=
      isClosed_Iic.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually hb_cl (hΦ.2 (a k)) hclosed hev
  have hupper_star : |Φ (astar, bstar) - h x₂₀| ≤ ε / 2 := by
    have hclosed : IsClosed {r : ℝ | |r - h x₂₀| ≤ ε / 2} :=
      isClosed_Iic.preimage (continuous_abs.comp (continuous_id.sub continuous_const))
    exact mapClusterPt_mem_closed_of_eventually ha_cl (hΦ.1 bstar) hclosed
      (Eventually.of_forall hupper)
  linarith

private lemma bounded_range_of_countablyCompact {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] {f : X → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, f x ∈ Set.Icc (-M) M := by
  have hcc : IsCountablyCompact (Set.range f) := by
    rw [← Set.image_univ]
    exact CountablyCompactSpace.isCountablyCompact_univ.image hf
  have hcpt : IsCompact (Set.range f) := hcc.isCompact
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hcpt.isBounded
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  have hx : |f x| ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨x, rfl⟩
  have hx' : |f x| ≤ max M 0 := hx.trans (le_max_left M 0)
  exact abs_le.mp hx'

private theorem extends_left_of_countablyCompact {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [CountablyCompactSpace A] [CountablyCompactSpace B] {f : A × B → ℝ}
    (hf : TopologicalSpace.SeparatelyContinuous f) :
    ∃ g : StoneCech A × B → ℝ, TopologicalSpace.SeparatelyContinuous g ∧
      ∀ (a : A) (b : B), g (stoneCechUnit a, b) = f (a, b) := by
  let φ : A → (B → ℝ) := fun a b ↦ f (a, b)
  have hφ_cont : Continuous φ := continuous_pi fun b ↦ hf.1 b
  let C : Set (B → ℝ) := closure (Set.range φ)
  have hM : ∀ b : B, ∃ M : ℝ, 0 ≤ M ∧ ∀ a : A, f (a, b) ∈ Set.Icc (-M) M := fun b ↦
    bounded_range_of_countablyCompact (hf.1 b)
  choose M _ hMb using hM
  let box : Set (B → ℝ) := Set.univ.pi fun b ↦ Set.Icc (-M b) (M b)
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_closed : IsClosed box := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hsub_box : Set.range φ ⊆ box := by
    rintro _ ⟨a, rfl⟩ b _
    exact hMb b a
  have hC_cpt : IsCompact C := hbox_cpt.of_isClosed_subset isClosed_closure
    (closure_minimal hsub_box hbox_closed)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
  have : T2Space C := inferInstance
  let φ₀ : A → C := fun a ↦ ⟨φ a, subset_closure ⟨a, rfl⟩⟩
  have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
  let hat_φ : StoneCech A → C := stoneCechExtend hφ₀_cont
  refine ⟨fun p ↦ (hat_φ p.1).1 p.2, ⟨fun b ↦ ?_, fun y ↦ ?_⟩, fun a b ↦ ?_⟩
  · exact ((continuous_apply b).comp continuous_subtype_val).comp
      (continuous_stoneCechExtend hφ₀_cont)
  · exact continuous_of_mem_closure_range_of_countablyCompact hf (hat_φ y).2
  · have hext : hat_φ (stoneCechUnit a) = φ₀ a :=
      stoneCechExtend_stoneCechUnit hφ₀_cont a
    dsimp only
    rw [hext]

/-- **Grothendieck's theorem (binary case, `Theorem \ref{ti}(c)` for $n = 2$)**: if $X_1$ and $X_2$
are countably compact spaces, then every separately continuous function
$\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2$. -/
theorem extendsSeparatelyContinuous₂_of_countablyCompact {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [CountablyCompactSpace X₁]
    [CountablyCompactSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    ExtendsSeparatelyContinuous₂ Φ := by
  obtain ⟨g₁, hg₁_sc, hg₁_ext⟩ := extends_left_of_countablyCompact hΦ
  let g₁' : X₂ × StoneCech X₁ → ℝ := fun p ↦ g₁ (p.2, p.1)
  have hg₁'_sc : TopologicalSpace.SeparatelyContinuous g₁' :=
    ⟨fun y₁ ↦ hg₁_sc.2 y₁, fun x₂ ↦ hg₁_sc.1 x₂⟩
  obtain ⟨g₂, hg₂_sc, hg₂_ext⟩ := extends_left_of_countablyCompact hg₁'_sc
  refine ⟨fun p ↦ g₂ (p.2, p.1), ⟨fun y₂ ↦ hg₂_sc.2 y₂, fun y₁ ↦ hg₂_sc.1 y₁⟩, ?_⟩
  intro x₁ x₂
  dsimp only
  rw [hg₂_ext x₂ (stoneCechUnit x₁)]
  exact hg₁_ext x₁ x₂

end GrothendieckBinary

end Papers.arxiv_2109_09716
