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
# Preiss–Simon Theorem and Proposition 1 Implications `(c) → (f)`, `(c) → (e)`

Formalizes Corollary 6 of Preiss–Simon (1974) (cited in Section 3 Assertion 1, line 316) and the
resulting unconditional implications `(c) → (f)` and `(c) → (e)` of Section 2 Proposition 1
(``) of Evgenii Reznichenko, *Functions on products of pseudocompact spaces*
(`arXiv:2109.09716`), all proved unconditionally under standard Lean axioms:

1. **Preiss–Simon (1974), Corollary 6**: every pseudocompact subspace of an Eberlein compact
   space is closed (hence compact and Eberlein compact)
   (`isClosed_of_eberleinCompactSpace_isPseudocompact`,
   `isCompact_of_eberleinCompactSpace_isPseudocompact`,
   `isEberleinCompact_of_eberleinCompactSpace_isPseudocompact`).
2. **Proposition 1 (``) implications `(c) → (f)` and `(c) → (e)`**: if $X_1$ is
   pseudocompact and $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous
   function on $\beta X_1 \times \beta X_2$, then $\varphi(X_1) \subseteq C_p(X_2)$ is Eberlein
   compact (`eberleinCompactSpace_range_of_extends_both`) and compact
   (`isCompact_range_of_extends_both`).

## Main declarations

- `Papers.arxiv_2109_09716.isClosed_of_eberleinCompactSpace_isPseudocompact`: every pseudocompact
  subspace of an `EberleinCompactSpace` is closed.
- `Papers.arxiv_2109_09716.isCompact_of_eberleinCompactSpace_isPseudocompact`: every
  pseudocompact subspace of an `EberleinCompactSpace` is compact.
- `Papers.arxiv_2109_09716.isEberleinCompact_of_eberleinCompactSpace_isPseudocompact`: every
  pseudocompact subspace of an `EberleinCompactSpace` is `IsEberleinCompact`.
- `Papers.arxiv_2109_09716.eberleinCompactSpace_range_of_extends_both`: Proposition 1
  `(c) → (f)`.
- `Papers.arxiv_2109_09716.isCompact_range_of_extends_both`: Proposition 1 `(c) → (e)`.

## Source correspondence

- `scfps.tex`:
  - Section 2 Proposition 1 (``, lines 195–207): `(c) → (f)` and `(c) → (e)`
    (`eberleinCompactSpace_range_of_extends_both`, `isCompact_range_of_extends_both`).
  - Section 3 Assertion 1 (``, line 316, citing Preiss–Simon 1974 Corollary 6):
    `isClosed_of_eberleinCompactSpace_isPseudocompact`,
    `isCompact_of_eberleinCompactSpace_isPseudocompact`,
    `isEberleinCompact_of_eberleinCompactSpace_isPseudocompact`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section PreissSimon

private structure FragNode {T : Type*}
    (K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}) (W : Set K) (ε : ℝ) where
  U : Set K
  U_open : IsOpen U
  U_ne : U.Nonempty
  U_sub : U ⊆ W
  prev : List T
  prev_nodup : prev.Nodup
  large_on_closure : ∀ t ∈ prev, ∀ g ∈ closure U, ε / 2 < |g.1.1 t|

private structure FragStepOut {T : Type*}
    {K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}} {W : Set K} {ε : ℝ}
    (s : FragNode K W ε) where
  next : FragNode K W ε
  sub : next.U ⊆ s.U
  len_eq : next.prev.length = s.prev.length + 1

private noncomputable def nextFragNode {T : Type*}
    {K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}} {W : Set K} {ε : ℝ} (hε : 0 < ε)
    (hfail : ∀ U : Set K, IsOpen U → U.Nonempty → U ⊆ W →
      ∀ F : Finset T, ∃ f ∈ U, ∃ t ∉ F, ε ≤ |f.1.1 t|)
    (s : FragNode K W ε) : FragStepOut s := by
  classical
  have hex := hfail s.U s.U_open s.U_ne s.U_sub s.prev.toFinset
  let f : K := Classical.choose hex
  have hfU : f ∈ s.U := (Classical.choose_spec hex).1
  have hex_t : ∃ t ∉ s.prev.toFinset, ε ≤ |f.1.1 t| := (Classical.choose_spec hex).2
  let t : T := Classical.choose hex_t
  have ht_not : t ∉ s.prev.toFinset := (Classical.choose_spec hex_t).1
  have ht_ge : ε ≤ |f.1.1 t| := (Classical.choose_spec hex_t).2
  let O : Set K := s.U ∩ {g : K | ε / 2 < |g.1.1 t|}
  have hOo : IsOpen O := by
    refine s.U_open.inter ?_
    exact isOpen_lt continuous_const
      (continuous_abs.comp ((continuous_apply t).comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  have hfO : f ∈ O := ⟨hfU, by change ε / 2 < |f.1.1 t|; linarith⟩
  have hC : ∃ C : Set K, C ∈ 𝓝 f ∧ IsClosed C ∧ C ⊆ O :=
    exists_mem_nhds_isClosed_subset (hOo.mem_nhds hfO)
  let C : Set K := Classical.choose hC
  have hC_spec : C ∈ 𝓝 f ∧ IsClosed C ∧ C ⊆ O := Classical.choose_spec hC
  let U' : Set K := interior C
  have hU'o : IsOpen U' := isOpen_interior
  have hfU' : f ∈ U' := mem_interior_iff_mem_nhds.mpr hC_spec.1
  have hclU'_sub : closure U' ⊆ O :=
    (hC_spec.2.1.closure_subset_iff.mpr interior_subset).trans hC_spec.2.2
  have hU'_sub_s : U' ⊆ s.U := fun _ hg ↦ (hclU'_sub (subset_closure hg)).1
  refine
    { next :=
        { U := U'
          U_open := hU'o
          U_ne := ⟨f, hfU'⟩
          U_sub := fun _ hg ↦ s.U_sub (hU'_sub_s hg)
          prev := t :: s.prev
          prev_nodup :=
            List.nodup_cons.mpr ⟨fun ht ↦ ht_not (List.mem_toFinset.mpr ht), s.prev_nodup⟩
          large_on_closure := fun s' hs' g hg ↦ by
            rcases List.mem_cons.mp hs' with rfl | hs_prev
            · exact (hclU'_sub hg).2
            · exact s.large_on_closure s' hs_prev g (closure_mono hU'_sub_s hg) }
      sub := hU'_sub_s
      len_eq := List.length_cons }

private lemma exists_frag_open_finset {T : Type*}
    {K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}} (hK : IsCompact K)
    {W : Set K} (hWo : IsOpen W) (hWne : W.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set K, IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧
      ∃ F : Finset T, ∀ f ∈ U, ∀ t ∉ F, |f.1.1 t| < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : T2Space K := inferInstance
  by_contra hnot
  push Not at hnot
  let seq : ℕ → FragNode K W ε :=
    Nat.rec
      { U := W
        U_open := hWo
        U_ne := hWne
        U_sub := Subset.rfl
        prev := []
        prev_nodup := List.nodup_nil
        large_on_closure := fun _ ht ↦ by simp at ht }
      (fun _ s ↦ (nextFragNode hε hnot s).next)
  have hanti : ∀ n : ℕ, closure (seq (n + 1)).U ⊆ closure (seq n).U := fun n ↦
    closure_mono (nextFragNode hε hnot (seq n)).sub
  have hlen : ∀ n : ℕ, (seq n).prev.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (nextFragNode hε hnot (seq n)).len_eq.trans (congrArg (· + 1) ih)
  obtain ⟨gstar, hgstar⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (seq n).U) hanti (fun n ↦ (seq n).U_ne.mono subset_closure)
    isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
  have hfin_bad : {t : T | ε / 2 ≤ |gstar.1.1 t|}.Finite := by
    have hmem : gstar.1.1 ⁻¹' Metric.ball (0 : ℝ) (ε / 2) ∈ cofinite :=
      gstar.1.2 (Metric.ball_mem_nhds 0 (by positivity))
    refine (Filter.mem_cofinite.mp hmem).subset fun t ht ↦ ?_
    simpa [Metric.mem_ball, dist_zero_right, not_lt] using ht
  let N : ℕ := hfin_bad.toFinset.card + 1
  have hsub_bad : (seq N).prev.toFinset ⊆ hfin_bad.toFinset := by
    intro t ht
    rw [hfin_bad.mem_toFinset]
    have ht_prev : t ∈ (seq N).prev := List.mem_toFinset.mp ht
    exact ((seq N).large_on_closure t ht_prev gstar (Set.mem_iInter.mp hgstar N)).le
  have hcard_le := Finset.card_le_card hsub_bad
  rw [List.toFinset_card_of_nodup (seq N).prev_nodup, hlen N] at hcard_le
  omega

private structure ConvStep {T : Type*}
    (K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}) (n : ℕ) (S : Finset T) where
  U : Set K
  U_open : IsOpen U
  U_ne : U.Nonempty
  F : Finset T
  small_on_S : ∀ f ∈ U, ∀ s ∈ S, |f.1.1 s| < 1 / ((n : ℝ) + 1)
  small_off_F : ∀ f ∈ U, ∀ t ∉ F, |f.1.1 t| < 1 / ((n : ℝ) + 1)

private noncomputable def makeConvStep {T : Type*}
    {K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}} (hK : IsCompact K)
    {z₀ : K} (hz₀ : z₀.1.1 = 0) (n : ℕ) (S : Finset T) : ConvStep K n S := by
  classical
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let W : Set K := ⋂ s ∈ S, {f : K | |f.1.1 s| < ε}
  have hWo : IsOpen W := isOpen_biInter_finset fun s _ ↦
    isOpen_lt (continuous_abs.comp ((continuous_apply s).comp
      (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
  have hz₀W : z₀ ∈ W := by
    simp [W, hz₀, hε]
  have hfrag := exists_frag_open_finset hK hWo ⟨z₀, hz₀W⟩ hε
  let U : Set K := Classical.choose hfrag
  have hU_spec := Classical.choose_spec hfrag
  let F : Finset T := Classical.choose hU_spec.2.2.2
  have hF_spec := Classical.choose_spec hU_spec.2.2.2
  refine
    { U := U
      U_open := hU_spec.1
      U_ne := hU_spec.2.1
      F := F
      small_on_S := fun f hfU s hsS ↦ by
        have hfW : f ∈ W := hU_spec.2.2.1 hfU
        simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hfW
        exact hfW s hsS
      small_off_F := hF_spec }

private lemma exists_nhds_finset_abs_lt {T : Type*}
    {K : Set {f : T → ℝ | Tendsto f cofinite (𝓝 0)}}
    {z₀ : K} (hz₀ : z₀.1.1 = 0) {V : Set K} (hV : V ∈ 𝓝 z₀) :
    ∃ (I : Finset T) (δ : ℝ), 0 < δ ∧ ∀ f : K, (∀ t ∈ I, |f.1.1 t| < δ) → f ∈ V := by
  classical
  let ι : K → (T → ℝ) := fun f ↦ f.1.1
  have hι : Topology.IsInducing ι := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  rw [hι.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := hV
  have hV₀_zero : V₀ ∈ 𝓝 (0 : T → ℝ) := by
    have h0 : ι z₀ = 0 := hz₀
    rwa [← h0]
  rw [nhds_pi, Filter.mem_pi'] at hV₀_zero
  obtain ⟨I, tset, ht_nhds, ht_sub⟩ := hV₀_zero
  have hr_ex : ∀ i ∈ I, ∃ δ > 0, Metric.ball (0 : ℝ) δ ⊆ tset i := fun i _ ↦
    Metric.nhds_basis_ball.mem_iff.mp (ht_nhds i)
  let r : T → ℝ := fun i ↦ if hi : i ∈ I then Classical.choose (hr_ex i hi) else 1
  have hr_pos : ∀ i ∈ I, 0 < r i := fun i hi ↦ by
    simp only [r, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hr_ex i hi)).1
  have hr_sub : ∀ i ∈ I, Metric.ball (0 : ℝ) (r i) ⊆ tset i := fun i hi ↦ by
    simp only [r, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hr_ex i hi)).2
  by_cases hIne : I.Nonempty
  · let δ : ℝ := I.inf' hIne r
    obtain ⟨i₀, hi₀, hδ_eq⟩ := Finset.exists_mem_eq_inf' hIne r
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [hδ_eq]
      exact hr_pos i₀ hi₀
    refine ⟨I, δ, hδ_pos, fun f hf ↦ hV₀_sub (ht_sub fun i hi ↦ ?_)⟩
    refine hr_sub i hi ?_
    have hle : δ ≤ r i := Finset.inf'_le r hi
    simpa [Metric.mem_ball, dist_zero_right] using (hf i hi).trans_le hle
  · refine ⟨∅, 1, zero_lt_one, fun f _ ↦ hV₀_sub (ht_sub fun i hi ↦ ?_)⟩
    exact False.elim (hIne ⟨i, hi⟩)

/-- **Preiss–Simon theorem (Corollary 6 of Preiss–Simon 1974, cited in Section 3 line 316)**:
every pseudocompact subspace of an Eberlein compact space is closed. -/
theorem isClosed_of_eberleinCompactSpace_isPseudocompact {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.EberleinCompactSpace E] (P : Set E)
    [hP : TopologicalSpace.IsPseudocompact P] : IsClosed P := by
  classical
  have hE_cpt : CompactSpace E := inferInstance
  have hE_t2 : T2Space E := inferInstance
  obtain ⟨T, φ, hφ_emb⟩ :=
    ((TopologicalSpace.eberleinCompactSpace_tfae E).out 1 3).mp
      (inferInstance : TopologicalSpace.EberleinCompactSpace E)
  by_contra hnot_closed
  have hex_x₀ : ∃ x₀ ∈ closure P, x₀ ∉ P := by
    by_contra hsub
    push Not at hsub
    exact hnot_closed (closure_eq_iff_isClosed.mp (Subset.antisymm hsub subset_closure))
  obtain ⟨x₀, hx₀_cl, hx₀_notP⟩ := hex_x₀
  let Z := {f : T → ℝ | Tendsto f cofinite (𝓝 0)}
  let ψ : E → Z := fun y ↦ ⟨fun t ↦ (φ y).1 t - (φ x₀).1 t, by
    change Tendsto (fun t ↦ (φ y).1 t - (φ x₀).1 t) cofinite (𝓝 0)
    simpa using (φ y).2.sub (φ x₀).2⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk (continuous_pi fun t ↦ ?_) _
    exact ((continuous_apply t).comp (continuous_subtype_val.comp hφ_emb.continuous)).sub
      continuous_const
  have hψ_inj : Function.Injective ψ := by
    intro y₁ y₂ hy
    apply hφ_emb.injective
    ext t
    have ht : (φ y₁).1 t - (φ x₀).1 t = (φ y₂).1 t - (φ x₀).1 t :=
      congrFun (congrArg Subtype.val hy) t
    exact sub_left_inj.mp ht
  have hψ_emb : Topology.IsEmbedding ψ := (hψ_cont.isClosedEmbedding hψ_inj).isEmbedding
  let P' : Set Z := ψ '' P
  let K : Set Z := closure P'
  have hrange_cpt : IsCompact (Set.range ψ) := isCompact_range hψ_cont
  have hK_sub_range : K ⊆ Set.range ψ :=
    closure_minimal (Set.image_subset_range ψ P) hrange_cpt.isClosed
  have hK_cpt : IsCompact K := hrange_cpt.of_isClosed_subset isClosed_closure hK_sub_range
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : T2Space K := inferInstance
  have : NormalSpace K := inferInstance
  have : T35Space K := inferInstance
  let z₀Z : Z := ⟨0, tendsto_const_nhds⟩
  have hψ_x₀ : ψ x₀ = z₀Z := Subtype.ext (funext fun t ↦ sub_self _)
  have hz₀_K : z₀Z ∈ K := hψ_x₀ ▸ mem_closure_image hψ_cont.continuousAt hx₀_cl
  have hz₀_notP' : z₀Z ∉ P' := by
    rintro ⟨x, hxP, hx_eq⟩
    exact hx₀_notP (hψ_inj (hx_eq.trans hψ_x₀.symm) ▸ hxP)
  let z₀ : K := ⟨z₀Z, hz₀_K⟩
  let Sseq : ℕ → Finset T :=
    Nat.rec ∅ fun n S ↦ S ∪ (makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n S).F
  have hS_mono : Monotone Sseq := monotone_nat_of_le_succ fun n ↦ Finset.subset_union_left
  let U : ℕ → Set K := fun n ↦ (makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n (Sseq n)).U
  have hU_open : ∀ n, IsOpen (U n) :=
    fun n ↦ (makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n (Sseq n)).U_open
  have hU_ne : ∀ n, (U n).Nonempty :=
    fun n ↦ (makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n (Sseq n)).U_ne
  have hU_conv : ∀ V ∈ 𝓝 z₀, ∃ N : ℕ, ∀ n ≥ N, U n ⊆ V := by
    intro V hV
    obtain ⟨I, δ, hδ, hI_sub⟩ := exists_nhds_finset_abs_lt (rfl : z₀.1.1 = 0) hV
    let idxOf : T → ℕ := fun t ↦
      @dite ℕ (∃ k : ℕ, t ∈ Sseq k) (Classical.propDecidable _)
        (fun ht ↦ Classical.choose ht) (fun _ ↦ 0)
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ
    let N : ℕ := max (M₀ + 1) (I.sup idxOf)
    refine ⟨N, fun n hn f hfU ↦ hI_sub f fun t htI ↦ ?_⟩
    have hinv_lt : 1 / ((n : ℝ) + 1) < δ := by
      have hle : M₀ + 1 ≤ n := (le_max_left _ _).trans hn
      have hpos : (0 : ℝ) < (M₀ : ℝ) + 1 := by positivity
      have hle' : (M₀ : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hle.trans (Nat.le_succ n)
      exact (one_div_le_one_div_of_le hpos hle').trans_lt hM₀
    rcases Classical.em (∃ k : ℕ, t ∈ Sseq k) with hex | hex
    · have hk_le : idxOf t ≤ n :=
        (Finset.le_sup (f := idxOf) htI).trans ((le_max_right _ _).trans hn)
      have hk_spec : t ∈ Sseq (idxOf t) := by
        simp only [idxOf, hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have htSn : t ∈ Sseq n := hS_mono hk_le hk_spec
      exact ((makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n (Sseq n)).small_on_S f hfU t htSn).trans
        hinv_lt
    · have ht_notF : t ∉ (makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n (Sseq n)).F := by
        intro htF
        exact hex ⟨n + 1, Finset.subset_union_right htF⟩
      exact ((makeConvStep hK_cpt (rfl : z₀.1.1 = 0) n (Sseq n)).small_off_F f hfU t
        ht_notF).trans hinv_lt
  let Q : Set K := Subtype.val ⁻¹' P'
  have hQ_dense : Dense Q := by
    rw [dense_iff_closure_eq]
    ext ⟨z, hzK⟩
    simp only [Set.mem_univ, iff_true, mem_closure_iff]
    intro V hVo hzV
    rw [IsInducing.subtypeVal.isOpen_iff] at hVo
    obtain ⟨V', hV'o, rfl⟩ := hVo
    obtain ⟨w, hwV', hwP'⟩ := mem_closure_iff.mp hzK V' hV'o hzV
    exact ⟨⟨w, subset_closure hwP'⟩, hwV', hwP'⟩
  let ePQ : P ≃ₜ Q :=
    { toFun := fun x ↦ ⟨⟨ψ x.1, subset_closure ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun q ↦ ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
      left_inv := fun x ↦ Subtype.ext (hψ_inj (Classical.choose_spec
        (show ψ x.1 ∈ P' from ⟨x.1, x.2, rfl⟩)).2)
      right_inv := fun q ↦ Subtype.ext (Subtype.ext (Classical.choose_spec q.2).2)
      continuous_toFun := ((hψ_cont.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        rw [hψ_emb.isInducing.continuous_iff]
        have heq : ψ ∘ (fun q : Q ↦ Classical.choose q.2) = fun q : Q ↦ q.1.1 :=
          funext fun q ↦ (Classical.choose_spec q.2).2
        rw [heq]
        exact continuous_subtype_val.comp continuous_subtype_val }
  have hQ_ps : TopologicalSpace.IsPseudocompact Q := ePQ.isPseudocompact_iff.mp hP
  have hQ_t35 : T35Space Q := Topology.IsEmbedding.subtypeVal.t35Space
  have hQ_fc : FeeblyCompactSpace Q := FeeblyCompactSpace.of_isPseudocompact
  let G : ℕ → Set Q := fun n ↦ Subtype.val ⁻¹' U n
  have hG_open : ∀ n, IsOpen (G n) := fun n ↦ (hU_open n).preimage continuous_subtype_val
  have hG_ne : ∀ n, (G n).Nonempty := fun n ↦ by
    obtain ⟨q, hqU, hqQ⟩ := hQ_dense.inter_open_nonempty (U n) (hU_open n) (hU_ne n)
    exact ⟨⟨q, hqQ⟩, hqU⟩
  have hG_lf : LocallyFinite G := fun y ↦ by
    have hne_z₀ : y.1 ≠ z₀ := fun heq ↦ hz₀_notP' (by
      have hyP : y.1.1 ∈ P' := y.2
      rwa [heq] at hyP)
    obtain ⟨A, B, hAo, hBo, hyA, hz₀B, hAB⟩ := t2_separation hne_z₀
    obtain ⟨N, hN⟩ := hU_conv B (hBo.mem_nhds hz₀B)
    refine ⟨Subtype.val ⁻¹' A, (hAo.preimage continuous_subtype_val).mem_nhds hyA,
      (Set.finite_lt_nat N).subset fun n hn ↦ ?_⟩
    by_contra hge
    have hge' : N ≤ n := Nat.le_of_not_lt hge
    obtain ⟨q, hqG, hqA⟩ := hn
    exact hAB.le_bot ⟨hqA, hN n hge' hqG⟩
  have hfin := hQ_fc.finite_nonempty_of_locallyFinite_nat G hG_open hG_lf
  exact Set.infinite_univ (hfin.subset fun n _ ↦ hG_ne n)

/-- **Preiss–Simon theorem (compactness form)**: every pseudocompact subspace of an Eberlein
compact space is compact. -/
theorem isCompact_of_eberleinCompactSpace_isPseudocompact {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.EberleinCompactSpace E] (P : Set E)
    [TopologicalSpace.IsPseudocompact P] : IsCompact P :=
  (isClosed_of_eberleinCompactSpace_isPseudocompact P).isCompact

/-- **Preiss–Simon theorem (`IsEberleinCompact` form)**: every pseudocompact subspace of an
Eberlein compact space is Eberlein compact. -/
theorem isEberleinCompact_of_eberleinCompactSpace_isPseudocompact {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.EberleinCompactSpace E] (P : Set E)
    [TopologicalSpace.IsPseudocompact P] : TopologicalSpace.IsEberleinCompact P :=
  (isClosed_of_eberleinCompactSpace_isPseudocompact P).isEberleinCompact

end PreissSimon

section Proposition1PartCF

/-- **Proposition 1 `(c) → (f)`** (lines 202, 205): if $X_1$ is pseudocompact and
$\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2$, then $\varphi(X_1) \subseteq C_p(X_2)$ is Eberlein compact. -/
theorem eberleinCompactSpace_range_of_extends_both {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace.IsPseudocompact X₁] {Φ : X₁ × X₂ → ℝ}
    (hΦ : TopologicalSpace.SeparatelyContinuous Φ) (hc : ExtendsSeparatelyContinuous₂ Φ) :
    TopologicalSpace.EberleinCompactSpace (Set.range (curryPointwise₂ hΦ)) := by
  obtain ⟨g, hg_sc, hg_ext⟩ := hc
  let hat_φ : StoneCech X₁ → PointwiseContinuousMap (StoneCech X₂) ℝ := fun y₁ ↦
    PointwiseContinuousMap.ofContinuousMap ⟨fun y₂ ↦ g (y₁, y₂), hg_sc.2 y₁⟩
  have hhat_φ_cont : Continuous hat_φ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun y₂ ↦ hg_sc.1 y₂
  let K₀ : Set (PointwiseContinuousMap (StoneCech X₂) ℝ) := Set.range hat_φ
  have hK₀_cpt : IsCompact K₀ := isCompact_range hhat_φ_cont
  have hK₀_eb : TopologicalSpace.EberleinCompactSpace K₀ :=
    eberleinCompactSpace_of_isCompact_stoneCech hK₀_cpt
  let res : PointwiseContinuousMap (StoneCech X₂) ℝ → PointwiseContinuousMap X₂ ℝ := fun f ↦
    PointwiseContinuousMap.ofContinuousMap
      (f.toContinuousMap.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩)
  have hres_cont : Continuous res :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x₂ ↦
      PointwiseContinuousMap.continuous_eval_const (stoneCechUnit x₂)
  have hres_inj : Function.Injective res := by
    intro f₁ f₂ heq
    exact DFunLike.coe_injective (f₁.continuous.ext_on denseRange_stoneCechUnit f₂.continuous
      fun _ ⟨x₂, hx₂⟩ ↦ hx₂ ▸ DFunLike.congr_fun heq x₂)
  let K : Set (PointwiseContinuousMap X₂ ℝ) := res '' K₀
  let toK : K₀ → K := fun f ↦ ⟨res f.1, Set.mem_image_of_mem res f.2⟩
  have htoK_cont : Continuous toK := (hres_cont.comp continuous_subtype_val).subtype_mk _
  have htoK_inj : Function.Injective toK := fun _ _ h ↦
    Subtype.ext (hres_inj (congrArg Subtype.val h))
  have htoK_surj : Function.Surjective toK := by
    rintro ⟨g, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  let e_K : K₀ ≃ₜ K :=
    (htoK_cont.isClosedEmbedding htoK_inj).toHomeomorphOfSurjective htoK_surj
  have hK_eb : TopologicalSpace.EberleinCompactSpace K :=
    (e_K.eberleinCompactSpace_iff).mp hK₀_eb
  let R : Set (PointwiseContinuousMap X₂ ℝ) := Set.range (curryPointwise₂ hΦ)
  have hR_sub : R ⊆ K := by
    rintro _ ⟨x₁, rfl⟩
    refine ⟨hat_φ (stoneCechUnit x₁), Set.mem_range_self _, ?_⟩
    ext x₂
    rw [curryPointwise₂_apply]
    exact hg_ext x₁ x₂
  let Q : Set K := Subtype.val ⁻¹' R
  let e_RQ : R ≃ₜ Q :=
    { toFun := fun r ↦ ⟨⟨r.1, hR_sub r.2⟩, r.2⟩
      invFun := fun q ↦ ⟨q.1.1, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _ }
  have hR_ps : TopologicalSpace.IsPseudocompact R :=
    TopologicalSpace.IsPseudocompact.range (continuous_curryPointwise₂ hΦ)
  have hQ_ps : TopologicalSpace.IsPseudocompact Q := e_RQ.isPseudocompact_iff.mp hR_ps
  have hQ_eb : TopologicalSpace.EberleinCompactSpace Q :=
    TopologicalSpace.isEberleinCompact_iff_eberleinCompactSpace.mp
      (isEberleinCompact_of_eberleinCompactSpace_isPseudocompact Q)
  exact (e_RQ.eberleinCompactSpace_iff).mpr hQ_eb

/-- **Proposition 1 `(c) → (e)`** (lines 202, 204): if $X_1$ is pseudocompact and
$\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2$, then $\varphi(X_1) \subseteq C_p(X_2)$ is compact. -/
theorem isCompact_range_of_extends_both {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace.IsPseudocompact X₁] {Φ : X₁ × X₂ → ℝ}
    (hΦ : TopologicalSpace.SeparatelyContinuous Φ) (hc : ExtendsSeparatelyContinuous₂ Φ) :
    IsCompact (Set.range (curryPointwise₂ hΦ)) :=
  let _ := eberleinCompactSpace_range_of_extends_both hΦ hc
  isCompact_of_eberleinCompactSpace (Set.range (curryPointwise₂ hΦ))

end Proposition1PartCF

end Papers.arxiv_2109_09716
