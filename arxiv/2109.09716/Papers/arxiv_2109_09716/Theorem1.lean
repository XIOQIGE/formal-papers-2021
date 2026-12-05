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

public import Papers.arxiv_2109_09716.Corollary1

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Theorem 1(a) (Glicksberg's Theorem) and Theorem 1(c) (Grothendieck's Theorem)

Formalizes parts (a) and (c) of Section 1, Theorem 1 (``, lines 113–128) of Evgenii
Reznichenko, *Functions on products of pseudocompact spaces* (`arXiv:2109.09716`), unconditionally
under standard Lean axioms:

1. **Glicksberg's theorem (`Theorem \ref{ti}(a)`)**: any continuous real-valued function on a
   pseudocompact finite product of Tychonoff spaces $X_1, \dots, X_n$ extends to a jointly
   continuous function on $\prod_{i=1}^n \beta X_i$
   (`extendsContinuously₂_of_isPseudocompact_prod`, `extendsContinuouslyPi_of_isPseudocompact`,
   `theorem_ti_a`).
2. **Grothendieck's theorem (`Theorem \ref{ti}(c)`)**: any separately continuous real-valued
   function on a finite product of countably compact spaces $X_1, \dots, X_n$ extends to a
   separately continuous function on $\prod_{i=1}^n \beta X_i$ (`theorem_ti_c`, wrapping
   `extendsSeparatelyContinuousPi_of_countablyCompact`).

## Main declarations

- `Papers.arxiv_2109_09716.extendsContinuously₂_of_isPseudocompact_prod`: binary Glicksberg
  theorem.
- `Papers.arxiv_2109_09716.extendsContinuouslyPi_of_isPseudocompact`,
  `Papers.arxiv_2109_09716.theorem_ti_a`: finite-product Glicksberg theorem
  (`Theorem \ref{ti}(a)`).
- `Papers.arxiv_2109_09716.theorem_ti_c`: finite-product Grothendieck theorem
  (`Theorem \ref{ti}(c)`).

## Source correspondence

- `scfps.tex`:
  - Section 1, Theorem 1 (``, lines 113–128): parts `(a)` and `(c)` (`theorem_ti_a`,
    `theorem_ti_c`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section Theorem1Helpers

private lemma t35Space_betaFactor {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, T35Space (X α)] (B : Set A) (α : A) : T35Space (betaFactor X B α) := by
  classical
  by_cases h : α ∈ B
  · exact (betaFactorHomeomorphOfMem X h).isEmbedding.t35Space
  · exact (betaFactorHomeomorphOfNotMem X h).isEmbedding.t35Space

end Theorem1Helpers

/-! ### Theorem 1(a): Glicksberg's theorem (``) -/

section Glicksberg

private structure GlickStepState {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (x₀ : X₁) (Φ : X₁ × X₂ → ℝ) (ε' : ℝ) where
  W : Set X₁
  W_open : IsOpen W
  x₀_mem : x₀ ∈ W
  U : Set X₁
  V : Set X₂
  U_open : IsOpen U
  V_open : IsOpen V
  a : X₁
  b : X₂
  a_mem : a ∈ U
  b_mem : b ∈ V
  W_next : Set X₁
  W_next_open : IsOpen W_next
  x₀_next : x₀ ∈ W_next
  W_next_sub : W_next ⊆ W
  U_sub : U ⊆ W
  close_a : ∀ p ∈ U ×ˢ V, |Φ p - Φ (a, b)| < ε' / 4
  close_x₀ : ∀ p ∈ W_next ×ˢ V, |Φ p - Φ (x₀, b)| < ε' / 4
  gap : ε' < |Φ (a, b) - Φ (x₀, b)|

private noncomputable def glickStep {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {x₀ : X₁} {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ) {ε' : ℝ} (hε' : 0 < ε')
    (hfail : ∀ W ∈ 𝓝 x₀, ∃ x₁ ∈ W, ∃ x₂ : X₂, ε' < |Φ (x₁, x₂) - Φ (x₀, x₂)|)
    (W : Set X₁) (hWo : IsOpen W) (hx₀ : x₀ ∈ W) :
    GlickStepState x₀ Φ ε' := by
  classical
  have hex : ∃ x₁ ∈ W, ∃ x₂ : X₂, ε' < |Φ (x₁, x₂) - Φ (x₀, x₂)| := hfail W (hWo.mem_nhds hx₀)
  let a : X₁ := Classical.choose hex
  have haW : a ∈ W := (Classical.choose_spec hex).1
  have hex2 : ∃ x₂ : X₂, ε' < |Φ (a, x₂) - Φ (x₀, x₂)| := (Classical.choose_spec hex).2
  let b : X₂ := Classical.choose hex2
  have hgap : ε' < |Φ (a, b) - Φ (x₀, b)| := Classical.choose_spec hex2
  have hnbhd1 : Φ ⁻¹' Metric.ball (Φ (a, b)) (ε' / 4) ∈ 𝓝 (a, b) :=
    (hΦ.continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnbhd1
  let A₁ : Set X₁ := Classical.choose hnbhd1
  let B₁ : Set X₂ := Classical.choose (Classical.choose_spec hnbhd1).2
  have hA₁ : A₁ ∈ 𝓝 a := (Classical.choose_spec hnbhd1).1
  have hB₁ := Classical.choose_spec (Classical.choose_spec hnbhd1).2
  have hnbhd2 : Φ ⁻¹' Metric.ball (Φ (x₀, b)) (ε' / 4) ∈ 𝓝 (x₀, b) :=
    (hΦ.continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnbhd2
  let A₂ : Set X₁ := Classical.choose hnbhd2
  let B₂ : Set X₂ := Classical.choose (Classical.choose_spec hnbhd2).2
  have hA₂ : A₂ ∈ 𝓝 x₀ := (Classical.choose_spec hnbhd2).1
  have hB₂ := Classical.choose_spec (Classical.choose_spec hnbhd2).2
  let U₀ : Set X₁ := interior A₁ ∩ W
  let V₀ : Set X₂ := interior B₁ ∩ interior B₂
  let W₁ : Set X₁ := interior A₂ ∩ W
  refine
    { W := W
      W_open := hWo
      x₀_mem := hx₀
      U := U₀
      V := V₀
      U_open := isOpen_interior.inter hWo
      V_open := isOpen_interior.inter isOpen_interior
      a := a
      b := b
      a_mem := ⟨mem_interior_iff_mem_nhds.mpr hA₁, haW⟩
      b_mem := ⟨mem_interior_iff_mem_nhds.mpr hB₁.1, mem_interior_iff_mem_nhds.mpr hB₂.1⟩
      W_next := W₁
      W_next_open := isOpen_interior.inter hWo
      x₀_next := ⟨mem_interior_iff_mem_nhds.mpr hA₂, hx₀⟩
      W_next_sub := Set.inter_subset_right
      U_sub := Set.inter_subset_right
      close_a := fun p hp ↦ by
        have hp' : p ∈ A₁ ×ˢ B₁ := ⟨interior_subset hp.1.1, interior_subset hp.2.1⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hB₁.2 hp'
      close_x₀ := fun p hp ↦ by
        have hp' : p ∈ A₂ ×ˢ B₂ := ⟨interior_subset hp.1.1, interior_subset hp.2.2⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hB₂.2 hp'
      gap := hgap }

private lemma continuous_curryBCF_of_isPseudocompact_prod {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [T35Space X₁] [T35Space X₂]
    [TopologicalSpace.IsPseudocompact (X₁ × X₂)] {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ)
    {M : ℝ} (hM : ∀ p : X₁ × X₂, ‖Φ p‖ ≤ M) :
    Continuous (fun x₁ : X₁ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x₂ : X₂ ↦ Φ (x₁, x₂)) (hΦ.comp (continuous_const.prodMk continuous_id))
      M (fun x₂ ↦ hM (x₁, x₂))) := by
  let φ : X₁ → BoundedContinuousFunction X₂ ℝ := fun x₁ ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x₂ ↦ Φ (x₁, x₂)) (hΦ.comp (continuous_const.prodMk continuous_id))
      M (fun x₂ ↦ hM (x₁, x₂))
  rw [continuous_iff_continuousAt]
  intro x₀
  by_contra hnot
  rw [ContinuousAt, (Metric.nhds_basis_ball (x := φ x₀)).tendsto_right_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hε_fail⟩ := hnot
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := by positivity
  have hfail : ∀ W ∈ 𝓝 x₀, ∃ x₁ ∈ W, ∃ x₂ : X₂, ε' < |Φ (x₁, x₂) - Φ (x₀, x₂)| := by
    intro W hW
    obtain ⟨x₁, hx₁W, hdist⟩ := Filter.frequently_iff.mp hε_fail hW
    rw [Metric.mem_ball, not_lt] at hdist
    refine ⟨x₁, hx₁W, ?_⟩
    by_contra! hle
    have hbd : dist (φ x₁) (φ x₀) ≤ ε' :=
      (BoundedContinuousFunction.dist_le hε'.le).mpr fun x₂ ↦ by
        simpa [φ, Real.dist_eq] using hle x₂
    change ε ≤ dist (φ x₁) (φ x₀) at hdist
    dsimp only [ε'] at hbd
    linarith
  let st : ℕ → GlickStepState x₀ Φ ε' :=
    Nat.rec (glickStep hΦ hε' hfail Set.univ isOpen_univ trivial)
      fun _ s ↦ glickStep hΦ hε' hfail s.W_next s.W_next_open s.x₀_next
  have hW_antitone : ∀ {m n : ℕ}, m ≤ n → (st n).W ⊆ (st m).W := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      exact Subset.trans ((st k).W_next_sub) ih
  have hlf : LocallyFinite (fun n : ℕ ↦ (st n).U ×ˢ (st n).V) := fun ⟨x, y⟩ ↦ by
    by_cases hex : ∃ N : ℕ, x ∉ closure (st N).W_next
    · obtain ⟨N, hxN⟩ := hex
      refine ⟨(closure (st N).W_next)ᶜ ×ˢ Set.univ,
        (isClosed_closure.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hxN, trivial⟩,
        (Set.finite_lt_nat (N + 1)).subset fun n hn ↦ ?_⟩
      by_contra hge
      have hge' : N + 1 ≤ n := Nat.le_of_not_lt hge
      obtain ⟨p, hpU, hpG⟩ := hn
      have hp_cl : p.1 ∈ closure (st N).W_next :=
        subset_closure (hW_antitone hge' ((st n).U_sub hpU.1))
      exact hpG.1 hp_cl
    · push Not at hex
      have hnbhd : Φ ⁻¹' Metric.ball (Φ (x, y)) (ε' / 8) ∈ 𝓝 (x, y) :=
        hΦ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnbhd
      obtain ⟨G, hGx, H, hHy, hGH⟩ := hnbhd
      refine ⟨interior G ×ˢ interior H,
        (isOpen_interior.prod isOpen_interior).mem_nhds
          ⟨mem_interior_iff_mem_nhds.mpr hGx, mem_interior_iff_mem_nhds.mpr hHy⟩,
        Set.finite_empty.subset fun n hn ↦ ?_⟩
      obtain ⟨⟨p₁, p₂⟩, ⟨hp₁U, hp₂V⟩, hp₁G, hp₂H⟩ := hn
      have hcl_prod : (x, p₂) ∈ closure ((st n).W_next ×ˢ (st n).V) := by
        rw [closure_prod_eq]
        exact ⟨hex n, subset_closure hp₂V⟩
      have hS_closed : IsClosed (Φ ⁻¹' Metric.closedBall (Φ (x₀, (st n).b)) (ε' / 4)) :=
        Metric.isClosed_closedBall.preimage hΦ
      have hS_sub : (st n).W_next ×ˢ (st n).V ⊆
          Φ ⁻¹' Metric.closedBall (Φ (x₀, (st n).b)) (ε' / 4) := fun q hq ↦ by
        have hlt := (st n).close_x₀ q hq
        simpa [Metric.mem_closedBall, Real.dist_eq] using hlt.le
      have hx₀_close : |Φ (x, p₂) - Φ (x₀, (st n).b)| ≤ ε' / 4 := by
        have hmem := hS_closed.closure_subset_iff.mpr hS_sub hcl_prod
        simpa [Metric.mem_closedBall, Real.dist_eq] using hmem
      have hx_close : |Φ (x, p₂) - Φ (x, y)| < ε' / 8 := by
        have hmem : (x, p₂) ∈ Φ ⁻¹' Metric.ball (Φ (x, y)) (ε' / 8) :=
          hGH ⟨mem_of_mem_nhds hGx, interior_subset hp₂H⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hmem
      have hp_close : |Φ (p₁, p₂) - Φ (x, y)| < ε' / 8 := by
        have hmem := hGH ⟨interior_subset hp₁G, interior_subset hp₂H⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hmem
      have ha_close : |Φ (p₁, p₂) - Φ ((st n).a, (st n).b)| < ε' / 4 :=
        (st n).close_a (p₁, p₂) ⟨hp₁U, hp₂V⟩
      have htri : |Φ ((st n).a, (st n).b) - Φ (x₀, (st n).b)| ≤
          |Φ ((st n).a, (st n).b) - Φ (p₁, p₂)| + |Φ (p₁, p₂) - Φ (x, y)| +
            |Φ (x, y) - Φ (x, p₂)| + |Φ (x, p₂) - Φ (x₀, (st n).b)| := by
        linarith [abs_sub_le (Φ ((st n).a, (st n).b)) (Φ (p₁, p₂)) (Φ (x₀, (st n).b)),
          abs_sub_le (Φ (p₁, p₂)) (Φ (x, y)) (Φ (x₀, (st n).b)),
          abs_sub_le (Φ (x, y)) (Φ (x, p₂)) (Φ (x₀, (st n).b))]
      have h1 : |Φ ((st n).a, (st n).b) - Φ (p₁, p₂)| =
          |Φ (p₁, p₂) - Φ ((st n).a, (st n).b)| := abs_sub_comm _ _
      have h2 : |Φ (x, y) - Φ (x, p₂)| = |Φ (x, p₂) - Φ (x, y)| := abs_sub_comm _ _
      linarith [(st n).gap]
  have hfc : FeeblyCompactSpace (X₁ × X₂) := FeeblyCompactSpace.of_isPseudocompact
  have hfin := hfc.finite_nonempty_of_locallyFinite_nat
    (fun n ↦ (st n).U ×ˢ (st n).V) (fun n ↦ (st n).U_open.prod (st n).V_open) hlf
  exact Set.infinite_univ
    (hfin.subset fun n _ ↦ ⟨((st n).a, (st n).b), (st n).a_mem, (st n).b_mem⟩)

private theorem extends_left_of_isPseudocompact_prod {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [T35Space X₁] [T35Space X₂]
    [TopologicalSpace.IsPseudocompact (X₁ × X₂)] {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ) :
    ∃ g : StoneCech X₁ × X₂ → ℝ, Continuous g ∧
      ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂) := by
  by_cases hne₁ : Nonempty X₁
  · by_cases hne₂ : Nonempty X₂
    · have : Nonempty X₁ := hne₁
      have : Nonempty X₂ := hne₂
      obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
        (TopologicalSpace.IsPseudocompact.isBounded_range ⟨Φ, hΦ⟩)
      have hM' : ∀ p : X₁ × X₂, ‖Φ p‖ ≤ M := fun p ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨p, rfl⟩
      let φ : X₁ → BoundedContinuousFunction X₂ ℝ := fun x₁ ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x₂ ↦ Φ (x₁, x₂)) (hΦ.comp (continuous_const.prodMk continuous_id))
          M (fun x₂ ↦ hM' (x₁, x₂))
      have hφ_cont : Continuous φ := continuous_curryBCF_of_isPseudocompact_prod hΦ hM'
      have hps₁ : TopologicalSpace.IsPseudocompact X₁ :=
        @TopologicalSpace.IsPseudocompact.of_continuous_surjective (X₁ × X₂) X₁ _ _ _
          Prod.fst continuous_fst Prod.fst_surjective
      let K : Set (BoundedContinuousFunction X₂ ℝ) := Set.range φ
      have hK_ps : TopologicalSpace.IsPseudocompact K := hps₁.range hφ_cont
      have hK_cpt : CompactSpace K :=
        TopologicalSpace.IsPseudocompact.compactSpace_of_metrizableSpace
      have hK_t2 : T2Space K := inferInstance
      let φ₀ : X₁ → K := Set.rangeFactorization φ
      have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
      let hat_φ : StoneCech X₁ → K := stoneCechExtend hφ₀_cont
      have hhat_φ_cont : Continuous hat_φ := continuous_stoneCechExtend hφ₀_cont
      refine ⟨fun p ↦ (hat_φ p.1).1 p.2, ?_, fun x₁ x₂ ↦ ?_⟩
      · have heval : Continuous (fun q : BoundedContinuousFunction X₂ ℝ × X₂ ↦ q.1 q.2) :=
          ContinuousEval.continuous_eval
        exact heval.comp (((continuous_subtype_val.comp hhat_φ_cont).comp continuous_fst).prodMk
          continuous_snd)
      · have hext : hat_φ (stoneCechUnit x₁) = φ₀ x₁ :=
          stoneCechExtend_stoneCechUnit hφ₀_cont x₁
        dsimp only
        rw [hext]
        rfl
    · have : IsEmpty X₂ := not_nonempty_iff.mp hne₂
      exact ⟨fun p ↦ isEmptyElim p.2, continuous_iff_continuousAt.mpr fun p ↦ isEmptyElim p.2,
        fun _ x₂ ↦ isEmptyElim x₂⟩
  · have : IsEmpty X₁ := not_nonempty_iff.mp hne₁
    have : IsEmpty (StoneCech X₁) := isEmpty_stoneCech
    exact ⟨fun p ↦ isEmptyElim p.1, continuous_iff_continuousAt.mpr fun p ↦ isEmptyElim p.1,
      fun x₁ _ ↦ isEmptyElim x₁⟩

/-- **Glicksberg's theorem (binary case, `Theorem \ref{ti}(a)` for $n = 2$)**: if $X_1$ and $X_2$
are Tychonoff spaces whose product $X_1 \times X_2$ is pseudocompact, then every continuous
function $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a continuous function on
$\beta X_1 \times \beta X_2$. -/
theorem extendsContinuously₂_of_isPseudocompact_prod {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [T35Space X₁] [T35Space X₂]
    [TopologicalSpace.IsPseudocompact (X₁ × X₂)] {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ) :
    ExtendsContinuously₂ Φ := by
  by_cases hne₁ : Nonempty X₁
  · by_cases hne₂ : Nonempty X₂
    · have : Nonempty X₁ := hne₁
      have : Nonempty X₂ := hne₂
      obtain ⟨g₁, hg₁_cont, hg₁_ext⟩ := extends_left_of_isPseudocompact_prod hΦ
      have hps₂ : TopologicalSpace.IsPseudocompact X₂ :=
        @TopologicalSpace.IsPseudocompact.of_continuous_surjective (X₁ × X₂) X₂ _ _ _
          Prod.snd continuous_snd Prod.snd_surjective
      have hps_prod : TopologicalSpace.IsPseudocompact (X₂ × StoneCech X₁) :=
        isPseudocompact_prod_compact_right
      let g₁' : X₂ × StoneCech X₁ → ℝ := fun p ↦ g₁ (p.2, p.1)
      have hg₁'_cont : Continuous g₁' := hg₁_cont.comp (continuous_snd.prodMk continuous_fst)
      obtain ⟨g₂, hg₂_cont, hg₂_ext⟩ :=
        @extends_left_of_isPseudocompact_prod X₂ (StoneCech X₁) _ _ _ _ hps_prod g₁' hg₁'_cont
      refine ⟨fun p ↦ g₂ (p.2, p.1), hg₂_cont.comp (continuous_snd.prodMk continuous_fst), ?_⟩
      intro x₁ x₂
      dsimp only
      rw [hg₂_ext x₂ (stoneCechUnit x₁)]
      exact hg₁_ext x₁ x₂
    · have : IsEmpty X₂ := not_nonempty_iff.mp hne₂
      have : IsEmpty (StoneCech X₂) := isEmpty_stoneCech
      exact ⟨fun p ↦ isEmptyElim p.2, continuous_iff_continuousAt.mpr fun p ↦ isEmptyElim p.2,
        fun _ x₂ ↦ isEmptyElim x₂⟩
  · have : IsEmpty X₁ := not_nonempty_iff.mp hne₁
    have : IsEmpty (StoneCech X₁) := isEmpty_stoneCech
    exact ⟨fun p ↦ isEmptyElim p.1, continuous_iff_continuousAt.mpr fun p ↦ isEmptyElim p.1,
      fun x₁ _ ↦ isEmptyElim x₁⟩

/-- **Glicksberg's theorem (arbitrary finite index type)**: for any finite family of Tychonoff
spaces $X_i$ ($i \in \iota$) whose product $\prod_{i \in \iota} X_i$ is pseudocompact, every
continuous function $\Phi : \prod_{i \in \iota} X_i \to \mathbb{R}$ extends to a continuous
function $\hat{\Phi} : \prod_{i \in \iota} \beta X_i \to \mathbb{R}$. -/
theorem extendsContinuouslyPi_of_isPseudocompact {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)]
    [hps : TopologicalSpace.IsPseudocompact (∀ i, X i)] {Φ : (∀ i, X i) → ℝ}
    (hΦ : Continuous Φ) :
    ∃ hatΦ : (∀ i, StoneCech (X i)) → ℝ, Continuous hatΦ ∧
      ∀ x : ∀ i, X i, hatΦ (fun i ↦ stoneCechUnit (x i)) = Φ x := by
  classical
  by_cases hne : ∀ i, Nonempty (X i)
  · have : ∀ i, Nonempty (X i) := hne
    have hstep : TopologicalSpace.IsPseudocompact (∀ i, betaFactor X Set.univ i) ∧
        ∃ Ψ : (∀ i, betaFactor X Set.univ i) → ℝ,
          Continuous Ψ ∧ ∀ x : ∀ i, X i, Ψ (fun i ↦ toBetaFactor Set.univ i (x i)) = Φ x := by
      refine Set.Finite.induction_on (Set.univ : Set ι) Set.finite_univ
        (motive := fun B _ ↦ TopologicalSpace.IsPseudocompact (∀ i, betaFactor X B i) ∧
          ∃ Ψ : (∀ i, betaFactor X B i) → ℝ,
            Continuous Ψ ∧ ∀ x : ∀ i, X i, Ψ (fun i ↦ toBetaFactor B i (x i)) = Φ x) ?_ ?_
      · let e : (∀ i, betaFactor X (∅ : Set ι) i) ≃ₜ (∀ i, X i) :=
          Homeomorph.piCongrRight fun i ↦ betaFactorHomeomorphOfNotMem X (Set.notMem_empty i)
        refine ⟨e.symm.isPseudocompact_iff.mp hps, Φ ∘ e, hΦ.comp e.continuous, fun x ↦ ?_⟩
        simp only [Function.comp_apply]
        congr 1
        ext i
        exact betaFactorHomeomorphOfNotMem_toBetaFactor (Set.notMem_empty i) (x i)
      · intro k₀ B hk₀ _ ih
        obtain ⟨hpsB, Ψ, hΨ_cont, hΨ_ext⟩ := ih
        let Y := betaFactor X B
        let sp := splitCoordHomeomorph Y k₀
        have hps_prod : TopologicalSpace.IsPseudocompact
            (Y k₀ × (∀ j : {j : ι // j ≠ k₀}, Y j.1)) :=
          sp.isPseudocompact_iff.mp hpsB
        have : ∀ i, T35Space (Y i) := fun i ↦ t35Space_betaFactor B i
        let Ψ_sp : Y k₀ × (∀ j : {j : ι // j ≠ k₀}, Y j.1) → ℝ := Ψ ∘ sp.symm
        have hΨ_sp_cont : Continuous Ψ_sp := hΨ_cont.comp sp.symm.continuous
        obtain ⟨g, hg_cont, hg_ext⟩ :=
          @extends_left_of_isPseudocompact_prod (Y k₀) (∀ j : {j : ι // j ≠ k₀}, Y j.1)
            _ _ _ _ hps_prod Ψ_sp hΨ_sp_cont
        have hne_k₀ : Nonempty (Y k₀) :=
          ⟨toBetaFactor B k₀ (Classical.arbitrary (X k₀))⟩
        have hps_rest : TopologicalSpace.IsPseudocompact (∀ j : {j : ι // j ≠ k₀}, Y j.1) :=
          @TopologicalSpace.IsPseudocompact.of_continuous_surjective _ _ _ _ hps_prod
            Prod.snd continuous_snd Prod.snd_surjective
        have hps_next_sp : TopologicalSpace.IsPseudocompact
            (StoneCech (Y k₀) × (∀ j : {j : ι // j ≠ k₀}, Y j.1)) :=
          @isPseudocompact_prod_compact_left (StoneCech (Y k₀))
            (∀ j : {j : ι // j ≠ k₀}, Y j.1) _ _ _ _ hps_rest
        let e₁ : (∀ i, betaFactor Y {k₀} i) ≃ₜ
            StoneCech (Y k₀) × (∀ j : {j : ι // j ≠ k₀}, Y j.1) :=
          (splitCoordHomeomorph (betaFactor Y {k₀}) k₀).trans
            ((betaFactorHomeomorphOfMem Y (Set.mem_singleton k₀)).prodCongr
              (Homeomorph.piCongrRight fun j ↦
                betaFactorHomeomorphOfNotMem Y (by simpa using j.2)))
        let e₂ : (∀ i, betaFactor Y {k₀} i) ≃ₜ (∀ i, betaFactor X (insert k₀ B) i) :=
          Homeomorph.piCongrRight fun i ↦ betaFactorInsertHomeomorph X hk₀ i
        have he₂_ps : TopologicalSpace.IsPseudocompact (∀ i, betaFactor X (insert k₀ B) i) :=
          e₂.isPseudocompact_iff.mp (e₁.symm.isPseudocompact_iff.mp hps_next_sp)
        let Ψ' : (∀ i, betaFactor X (insert k₀ B) i) → ℝ := g ∘ e₁ ∘ e₂.symm
        refine ⟨he₂_ps, Ψ', hg_cont.comp (e₁.continuous.comp e₂.symm.continuous), fun x ↦ ?_⟩
        have he₂_eq : e₂.symm (fun i ↦ toBetaFactor (insert k₀ B) i (x i)) =
            fun i ↦ toBetaFactor {k₀} i (toBetaFactor B i (x i)) := by
          apply e₂.injective
          rw [e₂.apply_symm_apply]
          ext i
          exact (betaFactorInsertHomeomorph_toBetaFactor hk₀ i (x i)).symm
        simp only [Ψ', Function.comp_apply, he₂_eq]
        have he₁_eq : e₁ (fun i ↦ toBetaFactor {k₀} i (toBetaFactor B i (x i))) =
            (stoneCechUnit (toBetaFactor B k₀ (x k₀)),
              fun j : {j : ι // j ≠ k₀} ↦ toBetaFactor B j.1 (x j.1)) := by
          ext
          · simp [e₁]
          · simp [e₁]
        rw [he₁_eq, hg_ext]
        simp only [Ψ_sp, Function.comp_apply]
        rw [← hΨ_ext x]
        congr 1
        apply sp.injective
        rw [sp.apply_symm_apply]
        rfl
    obtain ⟨_, Ψ, hΨ_cont, hΨ_ext⟩ := hstep
    let e : (∀ i, betaFactor X Set.univ i) ≃ₜ (∀ i, StoneCech (X i)) :=
      Homeomorph.piCongrRight fun i ↦ betaFactorHomeomorphOfMem X (Set.mem_univ i)
    refine ⟨Ψ ∘ e.symm, hΨ_cont.comp e.symm.continuous, fun x ↦ ?_⟩
    simp only [Function.comp_apply]
    have he_eq : e.symm (fun i ↦ stoneCechUnit (x i)) =
        fun i ↦ toBetaFactor Set.univ i (x i) := by
      apply e.injective
      rw [e.apply_symm_apply]
      ext i
      simp [e]
    rw [he_eq]
    exact hΨ_ext x
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (X i₀) := hi₀
    have : IsEmpty (StoneCech (X i₀)) := isEmpty_stoneCech
    exact ⟨fun z ↦ isEmptyElim (z i₀), continuous_iff_continuousAt.mpr fun z ↦ isEmptyElim (z i₀),
      fun x ↦ isEmptyElim (x i₀)⟩

/-- **Theorem 1(a) (``, lines 117 & 123; Glicksberg's theorem)**: if the product
$X = \prod_{i=1}^n X_i$ of Tychonoff spaces is pseudocompact and $\Phi : X \to \mathbb{R}$ is
continuous, then $\Phi$ extends to a continuous function $\hat{\Phi} : \prod_{i=1}^n \beta X_i \to
\mathbb{R}$. -/
theorem theorem_ti_a {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T35Space (X i)] [TopologicalSpace.IsPseudocompact (∀ i, X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : Continuous Φ) :
    ∃ hatΦ : (∀ i, StoneCech (X i)) → ℝ, Continuous hatΦ ∧
      ∀ x : ∀ i, X i, hatΦ (fun i ↦ stoneCechUnit (x i)) = Φ x :=
  extendsContinuouslyPi_of_isPseudocompact hΦ

end Glicksberg

/-! ### Theorem 1(c): Grothendieck's theorem (``) -/

section Grothendieck

/-- **Theorem 1(c) (``, lines 119 & 127; Grothendieck's theorem)**: if the spaces
$X_1, \dots, X_n$ are countably compact and $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$ is
separately continuous, then $\Phi$ extends to a separately continuous function
$\hat{\Phi} : \prod_{i=1}^n \beta X_i \to \mathbb{R}$. -/
theorem theorem_ti_c {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, CountablyCompactSpace (X i)] {Φ : (∀ i, X i) → ℝ} (hΦ : IsSeparatelyContinuousPi Φ) :
    ExtendsSeparatelyContinuousPi Φ :=
  extendsSeparatelyContinuousPi_of_countablyCompact hΦ

end Grothendieck

end Papers.arxiv_2109_09716
