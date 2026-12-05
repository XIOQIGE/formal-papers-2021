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

public import Papers.arxiv_2106_13413.Defs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Nuclear and Multi-Hilbert Free Locally Convex Spaces (Section 2)

This module formalizes Section 2 (`\section{Nuclear and multi-Hilbert $L(X)$}`, lines 303--520)
of Leiderman--Uspenskij (`arXiv:2106.13413`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Lemma 2.3**: Existence of a Banach space `E` and a null sequence not
  contained in any Hilbert ellipsoid (`exists_banach_nullSequence_not_subset_isHilbertEllipsoid`).
- **Lemma 2.4**: Factorization of continuous linear maps from a
  multi-Hilbert space into a Banach space through a Hilbert space
  (`isMultiHilbert_exists_factor_hilbert`).
- **Fact 2.5**: For a non-trivial countable convergent sequence `S`,
  `FreeLocallyConvexSpace S` is not multi-Hilbert
  (`not_isMultiHilbert_freeLcs_of_nonTrivialConvergentSeq`).
- **Theorem 2.2**: If a Tychonoff space `X` contains an infinite compact
  subset, then `FreeLocallyConvexSpace X` is not multi-Hilbert
  (`not_isMultiHilbert_freeLcs_of_isCompact_infinite`).
- **Proposition 2.1**: If a Tychonoff space `X` contains an infinite
  compact subset, then `FreeLocallyConvexSpace X` is not nuclear
  (`not_isNuclearSpace_freeLcs_of_isCompact_infinite`,
  `not_isNuclearLCS_freeLcs_of_isCompact_infinite`).
- **Corollary 2.6**: For a Tychonoff $k$-space `X`, strong nuclearity,
  nuclearity, and multi-Hilbertness of `FreeLocallyConvexSpace X` are each equivalent to `X`
  being countable and discrete (`tfae_freeLcs_of_compactlyCoherent`).
- **Theorem 2.7**: If `FreeLocallyConvexSpace X` is nuclear, then every
  continuous metrizable image of `X` is separable (`isSeparable_range_of_isNuclearSpace_freeLcs`).
- **Theorem 2.8**: Every Lindelöf $P$-space is projectively countable, and for
  every projectively countable $P$-space `X`, `FreeLocallyConvexSpace X` is strongly nuclear
  (`isProjectivelyCountable_of_lindelof_isPSpace`,
  `isStronglyNuclearSpace_freeLcs_of_isProjectivelyCountable_isPSpace`).
- **Proposition 2.9**: Every cellular-Lindelöf $P$-space is projectively
  countable and has strongly nuclear free locally convex space
  (`isProjectivelyCountable_of_isCellularLindelof_isPSpace`,
  `isStronglyNuclearSpace_freeLcs_of_isCellularLindelof_isPSpace`).
- **Corollary 2.10**: For every cellular-Lindelöf $P$-space `X`,
  `FreeAbelianTopologicalGroup X` is a nuclear topological group
  (`isNuclearGroup_freeAbelianGroup_of_isCellularLindelof_isPSpace`).
-/

public section

namespace Papers.arxiv_2106_13413

universe u

open Filter Topology Pointwise Function
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Lemma 2.3 and Lemma 2.4 -/

/-- **Lemma 2.3**: There exist a real Banach space `E` and an injective sequence
`x : ℕ → E` converging to `0` such that neither `Set.range x` nor `insert 0 (Set.range x)` is
contained in any Hilbert ellipsoid in `E`.
Source correspondence: `main.tex`, Section 2, Lemma 2.3. -/
theorem exists_banach_nullSequence_not_subset_isHilbertEllipsoid :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (x : ℕ → E),
      Function.Injective x ∧ Tendsto x atTop (nhds 0) ∧
        ∀ C : Set E, NormedSpace.IsHilbertEllipsoid C →
          ¬ Set.range x ⊆ C ∧ ¬ insert 0 (Set.range x) ⊆ C :=
  NormedSpace.exists_banach_nullSequence_not_subset_isHilbertEllipsoid

/-- **Lemma 2.4**: Let `L` be a multi-Hilbert locally convex space.
Then every continuous linear map `f : L →L[ℝ] E` to a real Banach space `E` factors as
`f = p.comp g`, where `g : L →L[ℝ] H` and `p : H →L[ℝ] E` are continuous linear maps and `H` is
a real Hilbert space.
Source correspondence: `main.tex`, Section 2, Lemma 2.4. -/
theorem isMultiHilbert_exists_factor_hilbert (L : Type u) [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [IsMultiHilbert L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : L →L[ℝ] E) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (g : L →L[ℝ] H) (p : H →L[ℝ] E), f = p.comp g :=
  IsMultiHilbert.exists_factor_hilbert f

/-! ### Fact 2.5, Theorem 2.2, and Proposition 2.1 -/

private theorem isOpen_singleton_of_nonTrivialConvergentSeq {S : Type*} [TopologicalSpace S]
    [T2Space S] {x : ℕ → S} {x₀ : S} (hx_inj : Function.Injective x)
    (hx_tendsto : Tendsto x atTop (nhds x₀)) (hx_cover : ∀ s : S, s = x₀ ∨ s ∈ Set.range x)
    {n : ℕ} (hx_ne : x n ≠ x₀) : IsOpen ({x n} : Set S) := by
  classical
  obtain ⟨U, V, hU, hV, hxnU, hx₀V, hUV⟩ := t2_separation hx_ne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_tendsto.eventually (hV.mem_nhds hx₀V))
  let F : Set S := insert x₀ (x '' ↑((Finset.range N).erase n))
  have hF_closed : IsClosed F :=
    (((Finset.range N).erase n).finite_toSet.image x |>.insert x₀).isClosed
  have heq : ({x n} : Set S) = U \ F := by
    ext s
    dsimp only [F]
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_range, not_or, not_exists, not_and]
    constructor
    · rintro rfl
      refine ⟨hxnU, hx_ne, fun m ⟨hm_ne, _⟩ hxm ↦ hm_ne (hx_inj hxm)⟩
    · rintro ⟨hsU, hs_ne, hs_not_F⟩
      rcases hx_cover s with rfl | ⟨m, rfl⟩
      · exact absurd rfl hs_ne
      · by_cases hmN : m < N
        · by_cases hmn : m = n
          · subst hmn; rfl
          · exact absurd rfl (hs_not_F m ⟨hmn, hmN⟩)
        · have hm_ge : N ≤ m := Nat.not_lt.1 hmN
          exact absurd (hN m hm_ge) (Set.disjoint_left.1 hUV hsU)
  rw [heq]
  exact hU.sdiff hF_closed

private theorem compactSpace_of_nonTrivialConvergentSeq {S : Type*} [TopologicalSpace S]
    {x : ℕ → S} {x₀ : S} (hx_tendsto : Tendsto x atTop (nhds x₀))
    (hx_cover : ∀ s : S, s = x₀ ∨ s ∈ Set.range x) : CompactSpace S := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set S) = insert x₀ (Set.range x) := by
    ext s
    simp only [Set.mem_univ, Set.mem_insert_iff, true_iff]
    exact hx_cover s
  rw [huniv]
  exact hx_tendsto.isCompact_insert_range

/-- **Fact 2.5**: Let `S` be a Tychonoff (or Hausdorff) non-trivial
countable convergent sequence. Then `FreeLocallyConvexSpace S` is not multi-Hilbert.
Source correspondence: `main.tex`, Section 2, Fact 2.5. -/
theorem not_isMultiHilbert_freeLcs_of_nonTrivialConvergentSeq {S : Type u} [TopologicalSpace S]
    [T2Space S] (hS : NonTrivialConvergentSeq S) :
    ¬ IsMultiHilbert (FreeLocallyConvexSpace S) := by
  intro hMH
  classical
  rw [nonTrivialConvergentSeq_def] at hS
  obtain ⟨x, x₀, hx_inj, hx_ne, hx_tendsto, hx_cover⟩ := hS
  obtain ⟨E, _, _, _, y, _, hy_tendsto, hy_not_ell⟩ :=
    exists_banach_nullSequence_not_subset_isHilbertEllipsoid
  let f : S → E := fun s ↦ if hs : ∃ n : ℕ, x n = s then y (Classical.choose hs) else 0
  have hf_xn : ∀ n : ℕ, f (x n) = y n := fun n ↦ by
    have hex : ∃ m : ℕ, x m = x n := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := hx_inj (Classical.choose_spec hex)
    simp only [f, hex, ↓reduceDIte, hch]
  have hf_x₀ : f x₀ = 0 := by
    have hnot : ¬ ∃ n : ℕ, x n = x₀ := by
      rintro ⟨n, hn⟩
      exact hx_ne n hn
    simp only [f, hnot, ↓reduceDIte]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases hx_cover s with hs₀ | ⟨n, rfl⟩
    · subst s
      rw [ContinuousAt, hf_x₀]
      intro W hW
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hy_tendsto.eventually hW)
      let F : Set S := ((Finset.range N).image x : Set S)
      have hF_closed : IsClosed F := ((Finset.range N).image x).finite_toSet.isClosed
      have hx₀_mem : x₀ ∈ Fᶜ := by
        dsimp only [F]
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_compl_iff, Set.mem_image,
          Set.mem_Iio, not_exists, not_and]
        intro n _ hxn
        exact hx_ne n hxn
      rw [Filter.mem_map]
      refine Filter.mem_of_superset (hF_closed.isOpen_compl.mem_nhds hx₀_mem) ?_
      intro z hz
      dsimp only [F] at hz
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_compl_iff, Set.mem_image,
        Set.mem_Iio, not_exists, not_and] at hz
      rcases hx_cover z with rfl | ⟨m, rfl⟩
      · rw [Set.mem_preimage, hf_x₀]
        exact mem_of_mem_nhds hW
      · have hm_ge : N ≤ m := by
          by_contra hm_lt
          exact hz m (Nat.not_le.1 hm_lt) rfl
        rw [Set.mem_preimage, hf_xn m]
        exact hN m hm_ge
    · have hopen := isOpen_singleton_of_nonTrivialConvergentSeq hx_inj hx_tendsto hx_cover (hx_ne n)
      rw [ContinuousAt]
      intro W hW
      rw [Filter.mem_map]
      refine Filter.mem_of_superset (hopen.mem_nhds (Set.mem_singleton (x n))) ?_
      intro y hy
      rw [Set.mem_preimage, Set.mem_singleton_iff.1 hy]
      exact mem_of_mem_nhds hW
  let fC : C(S, E) := ⟨f, hf_cont⟩
  let fHat : FreeLocallyConvexSpace S →L[ℝ] E := FreeLocallyConvexSpace.lift fC
  obtain ⟨H, _, _, _, gHat, p, hfac⟩ := isMultiHilbert_exists_factor_hilbert _ fHat
  let g : S → H := fun s ↦ gHat (FreeLocallyConvexSpace.of s)
  have hg_cont : Continuous g := gHat.continuous.comp FreeLocallyConvexSpace.continuous_of
  have hpg : ∀ s : S, p (g s) = f s := fun s ↦ by
    have h1 := congrArg (fun T : FreeLocallyConvexSpace S →L[ℝ] E ↦ T (FreeLocallyConvexSpace.of s))
      hfac.symm
    simpa [g, fHat, fC] using h1
  have : CompactSpace S := compactSpace_of_nonTrivialConvergentSeq hx_tendsto hx_cover
  have hg_bdd : Bornology.IsBounded (Set.range g) := (isCompact_range hg_cont).isBounded
  obtain ⟨C₀, hC₀_ell, hC₀_sub⟩ :=
    NormedSpace.exists_isHilbertEllipsoid_superset_of_isBounded_innerProductSpace hg_bdd
  have hC_ell : NormedSpace.IsHilbertEllipsoid (p '' C₀) := hC₀_ell.image p
  have hy_sub : Set.range y ⊆ p '' C₀ := by
    rintro _ ⟨n, rfl⟩
    refine ⟨g (x n), hC₀_sub ⟨x n, rfl⟩, ?_⟩
    rw [hpg (x n), hf_xn n]
  exact (hy_not_ell (p '' C₀) hC_ell).1 hy_sub

private theorem exists_continuous_real_infinite_range_of_compactSpace_infinite {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    ∃ π : C(K, ℝ), (Set.range π).Infinite := by
  classical
  let a : ℕ ↪ K := Infinite.natEmbedding K
  have hsep : ∀ n : ℕ, ∃ g : C(K, ℝ),
      g (a n) = 0 ∧ (∀ k < n, g (a k) = 1) ∧ ∀ x : K, g x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    let F : Set K := ((Finset.range n).image a : Set K)
    have hF_closed : IsClosed F := ((Finset.range n).image a).finite_toSet.isClosed
    have hdisj : Disjoint ({a n} : Set K) F := by
      rw [Set.disjoint_singleton_left]
      dsimp only [F]
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        not_exists, not_and]
      intro k hkn hka
      exact Nat.ne_of_lt hkn (a.injective hka)
    obtain ⟨g, hg0, hg1, hgcc⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
      hF_closed hdisj
    refine ⟨g, hg0 (Set.mem_singleton _), fun k hk ↦ hg1 ?_, hgcc⟩
    dsimp only [F]
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨k, hk, rfl⟩
  choose g hg_self hg_prev _ using hsep
  let Φ : C(K, ℕ → ℝ) := ContinuousMap.pi g
  have hΦ_inj : Function.Injective (fun n : ℕ ↦ Φ (a n)) := by
    intro m n hmn
    by_contra hne
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have h1 := congrFun hmn n
      change g n (a m) = g n (a n) at h1
      rw [hg_prev n m hlt, hg_self n] at h1
      norm_num at h1
    · exact hne rfl
    · have h1 := congrFun hmn m
      change g m (a m) = g m (a n) at h1
      rw [hg_self m, hg_prev m n hgt] at h1
      norm_num at h1
  have hΦ_inf : (Set.range Φ).Infinite :=
    (Set.infinite_range_of_injective hΦ_inj).mono (Set.range_comp_subset_range a Φ)
  let Y := Set.range Φ
  have _ : CompactSpace Y := isCompact_iff_compactSpace.1 (isCompact_range Φ.continuous)
  have _ : Infinite Y := hΦ_inf.to_subtype
  let _ : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric (ℕ → ℝ)
  let z : ℕ ↪ Y := Infinite.natEmbedding Y
  obtain ⟨y₀, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq z
  have hz_inj : Function.Injective (z ∘ φ) := z.injective.comp hφ_mono.injective
  have hex_N : ∃ N : ℕ, ∀ n ≥ N, (z ∘ φ) n ≠ y₀ := by
    by_cases hhit : ∃ k : ℕ, (z ∘ φ) k = y₀
    · obtain ⟨k, hk⟩ := hhit
      refine ⟨k + 1, fun n hn hyn ↦ ?_⟩
      have hnk : n = k := hz_inj (hyn.trans hk.symm)
      omega
    · push Not at hhit
      exact ⟨0, fun n _ ↦ hhit n⟩
  obtain ⟨N, hN⟩ := hex_N
  let y : ℕ → Y := fun n ↦ (z ∘ φ) (n + N)
  have hy_ne : ∀ n : ℕ, y n ≠ y₀ := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hy_tendsto : Tendsto y atTop (nhds y₀) :=
    hφ_tendsto.comp (tendsto_add_atTop_nat N)
  let ψ : Y → ℝ := fun u ↦ dist u y₀
  have hψ_cont : Continuous ψ := continuous_id.dist continuous_const
  have hψ_pos : ∀ n : ℕ, 0 < ψ (y n) := fun n ↦ dist_pos.2 (hy_ne n)
  have hψ_tendsto : Tendsto (ψ ∘ y) atTop (nhds 0) := by
    have h0 : ψ y₀ = 0 := dist_self y₀
    rw [← h0]
    exact hψ_cont.continuousAt.tendsto.comp hy_tendsto
  have hψ_inf : (Set.range (ψ ∘ y)).Infinite := by
    intro hfin
    let S := hfin.toFinset
    have hSne : S.Nonempty := by
      simpa [S] using Set.range_nonempty (ψ ∘ y)
    let δ : ℝ := S.min' hSne
    have hδ_mem : δ ∈ S := Finset.min'_mem S hSne
    rw [Set.Finite.mem_toFinset] at hδ_mem
    obtain ⟨k₀, hk₀⟩ := hδ_mem
    have hδ_pos : 0 < δ := hk₀ ▸ hψ_pos k₀
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (hψ_tendsto.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    have hlt : ψ (y M) < δ := by
      have h1 := hM M le_rfl
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hψ_pos M)] at h1
      exact h1
    have hle : δ ≤ ψ (y M) :=
      Finset.min'_le S _ ((Set.Finite.mem_toFinset hfin).2 ⟨M, rfl⟩)
    linarith
  let π : C(K, ℝ) :=
    ⟨ψ ∘ Set.rangeFactorization Φ, hψ_cont.comp Φ.continuous.rangeFactorization⟩
  refine ⟨π, hψ_inf.mono ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨x, hx⟩ := (y n).2
  refine ⟨x, ?_⟩
  simp only [π, ContinuousMap.coe_mk, Function.comp_apply, ψ]
  congr 1
  exact Subtype.ext hx

private theorem exists_closed_nonTrivialConvergentSeq_of_compact_infinite {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [FirstCountableTopology M] [Infinite M] :
    ∃ S : Set M, IsClosed S ∧ NonTrivialConvergentSeq S := by
  let z : ℕ ↪ M := Infinite.natEmbedding M
  obtain ⟨x₀, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq z
  have hcomp_inj : Function.Injective (z ∘ φ) := z.injective.comp hφ_mono.injective
  have hex_N : ∃ N : ℕ, ∀ n ≥ N, (z ∘ φ) n ≠ x₀ := by
    by_cases hhit : ∃ k : ℕ, (z ∘ φ) k = x₀
    · obtain ⟨k, hk⟩ := hhit
      refine ⟨k + 1, fun n hn hxn ↦ ?_⟩
      have hnk : n = k := hcomp_inj (hxn.trans hk.symm)
      omega
    · push Not at hhit
      exact ⟨0, fun n _ ↦ hhit n⟩
  obtain ⟨N, hN⟩ := hex_N
  let x : ℕ → M := fun n ↦ (z ∘ φ) (n + N)
  have hx_inj : Function.Injective x := fun m n hmn ↦ by
    have h1 := hcomp_inj hmn
    omega
  have hx_ne : ∀ n : ℕ, x n ≠ x₀ := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hx_tendsto : Tendsto x atTop (nhds x₀) :=
    hφ_tendsto.comp (tendsto_add_atTop_nat N)
  let S : Set M := insert x₀ (Set.range x)
  have hS_comp : IsCompact S := hx_tendsto.isCompact_insert_range
  have hS_closed : IsClosed S := hS_comp.isClosed
  let y : ℕ → S := fun n ↦ ⟨x n, Set.mem_insert_of_mem x₀ ⟨n, rfl⟩⟩
  let y₀ : S := ⟨x₀, Set.mem_insert x₀ _⟩
  refine ⟨S, hS_closed, ?_⟩
  rw [nonTrivialConvergentSeq_def]
  refine ⟨y, y₀, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact hx_inj (congrArg Subtype.val hmn)
  · intro n hyn
    exact hx_ne n (congrArg Subtype.val hyn)
  · rw [tendsto_subtype_rng]
    exact hx_tendsto
  · rintro ⟨s, hs⟩
    rcases Set.mem_insert_iff.1 hs with rfl | ⟨n, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩

/-- **Theorem 2.2**: If a Tychonoff space `X` contains an infinite compact
subset, then `FreeLocallyConvexSpace X` is not multi-Hilbert.
Source correspondence: `main.tex`, Section 2, Theorem 2.2. -/
theorem not_isMultiHilbert_freeLcs_of_isCompact_infinite {X : Type u} [TopologicalSpace X]
    [T35Space X] {K : Set X} (hK_comp : IsCompact K) (hK_inf : K.Infinite) :
    ¬ IsMultiHilbert (FreeLocallyConvexSpace X) := by
  intro hMH
  have hLK_mh : IsMultiHilbert (FreeLocallyConvexSpace K) :=
    IsMultiHilbert.of_isEmbedding
      (FreeLocallyConvexSpace.map ⟨Subtype.val, continuous_subtype_val⟩)
      (FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isCompact hK_comp)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  have : Infinite K := hK_inf.to_subtype
  obtain ⟨π₀, hπ₀_inf⟩ := exists_continuous_real_infinite_range_of_compactSpace_infinite (K := K)
  let M : Type := Set.range π₀
  have : CompactSpace M := isCompact_iff_compactSpace.1 (isCompact_range π₀.continuous)
  have : Infinite M := hπ₀_inf.to_subtype
  let π : C(K, M) := ⟨Set.rangeFactorization π₀, π₀.continuous.rangeFactorization⟩
  have hπ_surj : Function.Surjective π := fun y ↦
    ⟨Classical.choose y.2, Subtype.ext (Classical.choose_spec y.2)⟩
  have hπ_quot : IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous hπ_surj
  have hLM_mh : IsMultiHilbert (FreeLocallyConvexSpace M) :=
    IsMultiHilbert.of_isOpenMap_surjective (FreeLocallyConvexSpace.map π)
      (FreeLocallyConvexSpace.map_surjective_of_surjective hπ_surj)
      (FreeLocallyConvexSpace.isOpenMap_map hπ_quot)
  obtain ⟨S, hS_closed, hS_seq⟩ :=
    exists_closed_nonTrivialConvergentSeq_of_compact_infinite (M := M)
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hLS_mh : IsMultiHilbert (FreeLocallyConvexSpace S) :=
    IsMultiHilbert.of_isEmbedding
      (FreeLocallyConvexSpace.map ⟨Subtype.val, continuous_subtype_val⟩)
      (FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isCompact hS_comp)
  exact not_isMultiHilbert_freeLcs_of_nonTrivialConvergentSeq hS_seq hLS_mh

/-- **Proposition 2.1**: If a Tychonoff space `X` contains an infinite
compact subset, then `FreeLocallyConvexSpace X` is not nuclear (`IsNuclearSpace ℝ`).
Source correspondence: `main.tex`, Section 2, Proposition 2.1. -/
theorem not_isNuclearSpace_freeLcs_of_isCompact_infinite {X : Type u} [TopologicalSpace X]
    [T35Space X] {K : Set X} (hK_comp : IsCompact K) (hK_inf : K.Infinite) :
    ¬ IsNuclearSpace ℝ (FreeLocallyConvexSpace X) := fun hNuc ↦
  not_isMultiHilbert_freeLcs_of_isCompact_infinite hK_comp hK_inf hNuc.toIsMultiHilbert

/-- **Proposition 2.1** (`\label{p: observ}`, explicit Definition 1.2 form): If a Tychonoff space
`X` contains an infinite compact subset, then `FreeLocallyConvexSpace X` is not nuclear in the
sense of `IsNuclearLCS`.
Source correspondence: `main.tex`, Section 2, Proposition 2.1. -/
theorem not_isNuclearLCS_freeLcs_of_isCompact_infinite {X : Type u} [TopologicalSpace X]
    [T35Space X] {K : Set X} (hK_comp : IsCompact K) (hK_inf : K.Infinite) :
    ¬ IsNuclearLCS (FreeLocallyConvexSpace X) := fun hNuc ↦
  not_isNuclearSpace_freeLcs_of_isCompact_infinite hK_comp hK_inf
    ((isNuclearLCS_iff_isNuclearSpace (FreeLocallyConvexSpace X)).1 hNuc)

/-! ### Corollary 2.6 -/

private theorem not_isMultiReflexive_freeLcs_of_discrete_uncountable {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] (hX : ¬ Countable X) :
    ¬ IsMultiReflexive (FreeLocallyConvexSpace X) := by
  intro hMR
  classical
  let E := lp (fun _ : X ↦ ℝ) 1
  let f : C(X, E) := ⟨fun x ↦ lp.single (E := fun _ : X ↦ ℝ) 1 x 1, continuous_of_discreteTopology⟩
  let fHat : FreeLocallyConvexSpace X →L[ℝ] E := FreeLocallyConvexSpace.lift f
  obtain ⟨F, _, _, _, hF_refl, g, p, hfac⟩ := IsMultiReflexive.exists_factor_reflexive fHat
  have hunion : (Set.univ : Set X) ⊆ ⋃ n : ℕ, {x : X | ‖g (FreeLocallyConvexSpace.of x)‖ ≤ n} := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_ge ‖g (FreeLocallyConvexSpace.of x)‖
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  have hex_inf : ∃ n : ℕ, {x : X | ‖g (FreeLocallyConvexSpace.of x)‖ ≤ n}.Infinite := by
    by_contra hfin
    push Not at hfin
    have hcount_univ : (Set.univ : Set X).Countable :=
      (Set.countable_iUnion fun n ↦ (hfin n).countable).mono hunion
    exact hX (Set.countable_univ_iff.1 hcount_univ)
  obtain ⟨n, hn_inf⟩ := hex_inf
  let S_n : Set X := {x : X | ‖g (FreeLocallyConvexSpace.of x)‖ ≤ n}
  have : Infinite S_n := hn_inf.to_subtype
  let emb_n : ℕ ↪ S_n := Infinite.natEmbedding S_n
  let x : ℕ ↪ X := emb_n.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hx_norm : ∀ k : ℕ, ‖g (FreeLocallyConvexSpace.of (x k))‖ ≤ n := fun k ↦ (emb_n k).2
  let K_w : Set (WeakSpace ℝ F) := closure (toWeakSpace ℝ F '' Metric.closedBall (0 : F) n)
  have hK_w_comp : IsCompact K_w :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hF_refl Metric.isBounded_closedBall
  let u_w : ℕ → WeakSpace ℝ F := fun k ↦ toWeakSpace ℝ F (g (FreeLocallyConvexSpace.of (x k)))
  have hu_w_mem : ∀ k : ℕ, u_w k ∈ K_w := fun k ↦ subset_closure (Set.mem_image_of_mem _ (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx_norm k))
  obtain ⟨z_w, _, hz_w_cl⟩ := hK_w_comp.exists_clusterPt (f := Filter.map u_w atTop)
    (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hu_w_mem))
  let z : F := (toWeakSpace ℝ F).symm z_w
  have hpg_of : ∀ k : ℕ, p (g (FreeLocallyConvexSpace.of (x k))) =
      lp.single (E := fun _ : X ↦ ℝ) 1 (x k) 1 := fun k ↦ by
    have h1 := congrArg
      (fun T : FreeLocallyConvexSpace X →L[ℝ] E ↦ T (FreeLocallyConvexSpace.of (x k))) hfac.symm
    simpa [fHat, f] using h1
  have hpz_coord : ∀ m : ℕ, (p z) (x m) = 0 := by
    intro m
    let π_m_lin : E →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v (x m)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let π_m : StrongDual ℝ E := π_m_lin.mkContinuous 1 fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by norm_num) v (x m)
    let ψ_m : WeakSpace ℝ F → ℝ := fun y_w ↦ (π_m.comp p) ((toWeakSpace ℝ F).symm y_w)
    have hψ_m_cont : Continuous ψ_m :=
      WeakBilin.eval_continuous (topDualPairing ℝ F).flip (π_m.comp p)
    have hcl_val : ClusterPt (ψ_m z_w) (map (ψ_m ∘ u_w) atTop) :=
      hz_w_cl.map hψ_m_cont.continuousAt (tendsto_map' le_rfl)
    have hev_zero : ∀ᶠ k in atTop, (ψ_m ∘ u_w) k = 0 := by
      rw [eventually_atTop]
      refine ⟨m + 1, fun k hk ↦ ?_⟩
      have hkm : x k ≠ x m := fun h ↦ by
        have := x.injective h
        omega
      simp only [ψ_m, u_w, Function.comp_apply, LinearEquiv.symm_apply_apply,
        ContinuousLinearMap.comp_apply, hpg_of k, π_m, LinearMap.mkContinuous_apply]
      change (lp.single (E := fun _ : X ↦ ℝ) 1 (x k) 1) (x m) = 0
      simp [lp.single_apply, hkm]
    have ht_zero : Tendsto (ψ_m ∘ u_w) atTop (nhds 0) :=
      tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
    have hval0 : ψ_m z_w = 0 := eq_of_nhds_neBot (hcl_val.neBot.mono (inf_le_inf_left _ ht_zero))
    exact hval0
  let Φ_lin : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑' k : ℕ, v (x k)
      map_add' := fun u v ↦ by
        have hu : Summable fun k : ℕ ↦ u (x k) := by
          have h1 : Summable fun i : X ↦ ‖u i‖ := by
            simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
          exact h1.of_norm.comp_injective x.injective
        have hv : Summable fun k : ℕ ↦ v (x k) := by
          have h1 : Summable fun i : X ↦ ‖v i‖ := by
            simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
          exact h1.of_norm.comp_injective x.injective
        exact hu.tsum_add hv
      map_smul' := fun c u ↦ by
        simp only [smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
  let Φ : StrongDual ℝ E := Φ_lin.mkContinuous 1 fun v ↦ by
    rw [one_mul]
    have hv_summ : Summable fun i : X ↦ ‖v i‖ := by
      simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hcomp_summ : Summable fun k : ℕ ↦ ‖v (x k)‖ := hv_summ.comp_injective x.injective
    calc ‖Φ_lin v‖ = |∑' k : ℕ, v (x k)| := Real.norm_eq_abs _
      _ ≤ ∑' k : ℕ, ‖v (x k)‖ := norm_tsum_le_tsum_norm hcomp_summ
      _ ≤ ∑' i : X, ‖v i‖ := hcomp_summ.tsum_le_tsum_of_inj x x.injective
          (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hv_summ
      _ = ‖v‖ := by
          rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp
  let ψ : WeakSpace ℝ F → ℝ := fun y_w ↦ (Φ.comp p) ((toWeakSpace ℝ F).symm y_w)
  have hψ_cont : Continuous ψ :=
    WeakBilin.eval_continuous (topDualPairing ℝ F).flip (Φ.comp p)
  have hcl_one : ClusterPt (ψ z_w) (map (ψ ∘ u_w) atTop) :=
    hz_w_cl.map hψ_cont.continuousAt (tendsto_map' le_rfl)
  have heq_one : ∀ k : ℕ, (ψ ∘ u_w) k = 1 := fun k ↦ by
    simp only [ψ, u_w, Function.comp_apply, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.comp_apply, hpg_of k]
    change ∑' m : ℕ, (lp.single (E := fun _ : X ↦ ℝ) 1 (x k) 1) (x m) = 1
    rw [tsum_eq_single k]
    · simp [lp.single_apply]
    · intro m hmk
      have hxm : x m ≠ x k := fun h ↦ hmk (x.injective h)
      simp [lp.single_apply, hxm]
  have ht_one : Tendsto (ψ ∘ u_w) atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ (heq_one k).symm)
  have hval1 : ψ z_w = 1 := eq_of_nhds_neBot (hcl_one.neBot.mono (inf_le_inf_left _ ht_one))
  have hval0 : ψ z_w = 0 := by
    change ∑' m : ℕ, (p z) (x m) = 0
    simp [hpz_coord]
  linarith

/-- For any countable discrete space `X`, `FreeLocallyConvexSpace X` is strongly nuclear.
Source correspondence: `main.tex`, Section 1 (line 202) and Section 2, Corollary 2.6. -/
theorem isStronglyNuclearSpace_freeLcs_of_discrete_countable {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [Countable X] :
    IsStronglyNuclearSpace (FreeLocallyConvexSpace X) := by
  let b : Module.Basis X ℝ (FreeLocallyConvexSpace X) :=
    Module.Basis.mk FreeLocallyConvexSpace.linearIndependent_of
      FreeLocallyConvexSpace.span_range_of.ge
  exact isStronglyNuclearSpace_of_countable_basis b
    FreeLocallyConvexSpace.continuous_seminorm_of_discreteTopology

/-- **Corollary 2.6**: For a Tychonoff $k$-space `X` (`[T35Space X]
[CompactlyCoherentSpace X]`), the following conditions are equivalent:
1. `FreeLocallyConvexSpace X` is strongly nuclear;
2. `FreeLocallyConvexSpace X` is nuclear;
3. `FreeLocallyConvexSpace X` is multi-Hilbert;
4. `X` is a countable discrete space.
Source correspondence: `main.tex`, Section 2, Corollary 2.6. -/
theorem tfae_freeLcs_of_compactlyCoherent {X : Type u} [TopologicalSpace X] [T35Space X]
    [CompactlyCoherentSpace X] :
    [ IsStronglyNuclearSpace (FreeLocallyConvexSpace X),
      IsNuclearSpace ℝ (FreeLocallyConvexSpace X),
      IsMultiHilbert (FreeLocallyConvexSpace X),
      DiscreteTopology X ∧ Countable X ].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.toIsNuclearSpace
  tfae_have 2 → 3 := fun h ↦ h.toIsMultiHilbert
  tfae_have 3 → 4 := by
    intro hMH
    have hfin : ∀ K : Set X, IsCompact K → K.Finite := fun K hK ↦ by
      by_contra hinf
      exact not_isMultiHilbert_freeLcs_of_isCompact_infinite hK hinf hMH
    have hdisc : DiscreteTopology X :=
      TopologicalSpace.discreteTopology_of_compactlyGeneratedSpace_of_finite_compact hfin
    refine ⟨hdisc, ?_⟩
    by_contra hncount
    exact not_isMultiReflexive_freeLcs_of_discrete_uncountable hncount hMH.toIsMultiReflexive
  tfae_have 4 → 1 := by
    rintro ⟨hdisc, hcount⟩
    exact isStronglyNuclearSpace_freeLcs_of_discrete_countable
  tfae_finish

/-! ### Theorem 2.7 -/

/-- **Theorem 2.7**: If `FreeLocallyConvexSpace X` is nuclear, then every
metrizable image of `X` under a continuous map is separable.
Source correspondence: `main.tex`, Section 2, Theorem 2.7. -/
theorem isSeparable_range_of_isNuclearSpace_freeLcs {X : Type u} [TopologicalSpace X]
    (hNuc : IsNuclearSpace ℝ (FreeLocallyConvexSpace X))
    {M : Type*} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
    (f : C(X, M)) :
    TopologicalSpace.IsSeparable (Set.range f) := by
  by_cases hM : IsEmpty M
  · have hemp : Set.range f = ∅ :=
      Set.eq_empty_of_forall_notMem (by rintro _ ⟨x, rfl⟩; exact hM.false (f x))
    rw [hemp]
    exact Set.countable_empty.isSeparable
  rw [not_isEmpty_iff] at hM
  obtain ⟨a⟩ := hM
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let Φ : M → (M →ᵇ ℝ) := fun x ↦
    { toFun := fun y ↦ dist x y - dist a y
      continuous_toFun := (continuous_const.dist continuous_id).sub
        (continuous_const.dist continuous_id)
      map_bounded' := by
        refine ⟨2 * dist x a, fun y₁ y₂ ↦ ?_⟩
        have h1 : |dist x y₁ - dist a y₁| ≤ dist x a := abs_dist_sub_le x a y₁
        have h2 : |dist x y₂ - dist a y₂| ≤ dist x a := abs_dist_sub_le x a y₂
        rw [Real.dist_eq]
        have habs : |(dist x y₁ - dist a y₁) - (dist x y₂ - dist a y₂)| ≤
            |dist x y₁ - dist a y₁| + |dist x y₂ - dist a y₂| := abs_sub _ _
        linarith }
  have hΦ_isom : Isometry Φ := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    rw [dist_eq_norm]
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le dist_nonneg]
      intro y
      simp only [Φ, FunLike.coe_sub, BoundedContinuousFunction.coe_mk, Pi.sub_apply]
      have heq : dist x₁ y - dist a y - (dist x₂ y - dist a y) = dist x₁ y - dist x₂ y := by ring
      rw [heq, Real.norm_eq_abs]
      exact abs_dist_sub_le x₁ x₂ y
    · have hle := BoundedContinuousFunction.norm_coe_le_norm (Φ x₁ - Φ x₂) x₂
      simp only [Φ, FunLike.coe_sub, BoundedContinuousFunction.coe_mk, Pi.sub_apply, dist_self,
        Real.norm_eq_abs] at hle
      have heq : |dist x₁ x₂ - dist a x₂ - (0 - dist a x₂)| = dist x₁ x₂ := by
        have h1 : dist x₁ x₂ - dist a x₂ - (0 - dist a x₂) = dist x₁ x₂ := by ring
        rw [h1, abs_of_nonneg dist_nonneg]
      rwa [heq] at hle
  let g : C(X, M →ᵇ ℝ) := ⟨Φ ∘ f, hΦ_isom.continuous.comp f.continuous⟩
  let gHat : FreeLocallyConvexSpace X →L[ℝ] (M →ᵇ ℝ) := FreeLocallyConvexSpace.lift g
  have hB_sep : TopologicalSpace.IsSeparable (Set.range gHat) :=
    IsNuclearSpace.isSeparable_range_clm gHat
  have _ : TopologicalSpace.SeparableSpace (Set.range gHat) := hB_sep.separableSpace
  have _ : SecondCountableTopology (Set.range gHat) :=
    UniformSpace.secondCountable_of_separable (Set.range gHat)
  let T : Set (Set.range gHat) := Subtype.val ⁻¹' (Φ '' Set.range f)
  have hT_sep : TopologicalSpace.IsSeparable T :=
    TopologicalSpace.IsSeparable.of_separableSpace T
  have _ : TopologicalSpace.SeparableSpace T := hT_sep.separableSpace
  have hsub_range : Φ '' Set.range f ⊆ Set.range gHat := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨FreeLocallyConvexSpace.of x, by simp [gHat, g]⟩
  let invF : T → Set.range f := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
  let e : Set.range f ≃ₜ T :=
    { toFun := fun y ↦ ⟨⟨Φ y.1, hsub_range ⟨y.1, y.2, rfl⟩⟩, ⟨y.1, y.2, rfl⟩⟩
      invFun := invF
      left_inv := fun y ↦ Subtype.ext (by
        have hspec := (Classical.choose_spec (⟨y.1, y.2, rfl⟩ : Φ y.1 ∈ Φ '' Set.range f)).2
        exact hΦ_isom.injective hspec)
      right_inv := fun z ↦ Subtype.ext (Subtype.ext (Classical.choose_spec z.2).2)
      continuous_toFun :=
        (hΦ_isom.continuous.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
      continuous_invFun := by
        rw [continuous_induced_rng]
        rw [hΦ_isom.isUniformInducing.isInducing.continuous_iff]
        have h_eq : Φ ∘ (Subtype.val ∘ invF) =
            (Subtype.val : Set.range gHat → (M →ᵇ ℝ)) ∘ (Subtype.val : T → Set.range gHat) :=
          funext fun z ↦ (Classical.choose_spec z.2).2
        rw [h_eq]
        exact continuous_subtype_val.comp continuous_subtype_val }
  have huniv_T : TopologicalSpace.IsSeparable (Set.univ : Set T) :=
    TopologicalSpace.isSeparable_univ_iff.2 inferInstance
  have huniv_rf : TopologicalSpace.IsSeparable (Set.univ : Set (Set.range f)) := by
    simpa [Set.image_univ_of_surjective e.symm.surjective] using huniv_T.image e.symm.continuous
  have _ : TopologicalSpace.SeparableSpace (Set.range f) :=
    TopologicalSpace.isSeparable_univ_iff.1 huniv_rf
  exact TopologicalSpace.IsSeparable.of_subtype (Set.range f)

/-! ### Theorem 2.8, Proposition 2.9, and Corollary 2.10 -/

private theorem isOpen_preimage_singleton_of_metrizable_isPSpace {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
    (hP : IsPSpace X) (f : C(X, M)) (m : M) :
    IsOpen (f ⁻¹' ({m} : Set M)) := by
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hsing : ({m} : Set M) = ⋂ n : ℕ, Metric.ball m (1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Metric.mem_ball]
    constructor
    · rintro rfl n
      rw [dist_self]
      positivity
    · intro hball
      by_contra hym
      have hpos : 0 < dist y m := dist_pos.2 hym
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y m)⁻¹
      have hlt : 1 / ((n : ℝ) + 1) < dist y m := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (dist y m)⁻¹ < (n : ℝ) + 1 := by linarith
        calc (1 : ℝ) = dist y m * (dist y m)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
          _ < dist y m * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hpos
      linarith [hball n]
  have hpre : f ⁻¹' ({m} : Set M) = ⋂ n : ℕ, f ⁻¹' Metric.ball m (1 / ((n : ℝ) + 1)) := by
    rw [hsing, Set.preimage_iInter]
  rw [hpre]
  exact Eq.mp (isPSpace_def X) hP _ fun n ↦ Metric.isOpen_ball.preimage f.continuous

/-- **Theorem 2.8 (part 1)**: Every Lindelöf $P$-space is projectively
countable.
Source correspondence: `main.tex`, Section 2, Theorem 2.8. -/
theorem isProjectivelyCountable_of_lindelof_isPSpace {X : Type u} [TopologicalSpace X]
    [LindelofSpace X] (hP : IsPSpace X) :
    IsProjectivelyCountable X := by
  rw [isProjectivelyCountable_def]
  intro M _ _ f
  let ι : Type u := Set.range f
  let U : ι → Set X := fun y ↦ f ⁻¹' ({(y : M)} : Set M)
  have hU_open : ∀ y : ι, IsOpen (U y) := fun y ↦
    isOpen_preimage_singleton_of_metrizable_isPSpace hP f y.1
  have huniv : (Set.univ : Set X) ⊆ ⋃ y : ι, U y := by
    intro x _
    exact Set.mem_iUnion.2 ⟨⟨f x, ⟨x, rfl⟩⟩, rfl⟩
  obtain ⟨r, hr_count, hr_cov⟩ := isLindelof_univ.elim_countable_subcover U hU_open huniv
  have hrange_sub : Set.range f ⊆ Subtype.val '' r := by
    rintro _ ⟨x, rfl⟩
    have hx := hr_cov (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨y, hyr, hxy⟩ := hx
    have hfy : y.1 = f x := hxy.symm
    exact ⟨y, hyr, hfy⟩
  exact (hr_count.image Subtype.val).mono hrange_sub

private theorem arensEellsSeminorm_le_of_map_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(X, Y)) (hg_surj : Function.Surjective g)
    {dX : X → X → ℝ} (hdX : FreeLocallyConvexSpace.IsPseudoMetric dX)
    {dY : Y → Y → ℝ} (hdY : FreeLocallyConvexSpace.IsPseudoMetric dY)
    (hd_le : ∀ x₁ x₂ : X, dX x₁ x₂ ≤ dY (g x₁) (g x₂))
    (v : FreeLocallyConvexSpace.zeroSubspace X)
    (vY : FreeLocallyConvexSpace.zeroSubspace Y)
    (hvY : (vY : FreeLocallyConvexSpace Y) = FreeLocallyConvexSpace.map g v.1) :
    FreeLocallyConvexSpace.arensEellsSeminorm dX hdX v ≤
      FreeLocallyConvexSpace.arensEellsSeminorm dY hdY vY := by
  classical
  rw [FreeLocallyConvexSpace.arensEellsSeminorm_eq_sSup_lipschitz hdX v,
    FreeLocallyConvexSpace.arensEellsSeminorm_eq_sSup_lipschitz hdY vY]
  refine csSup_le ?_ ?_
  · exact ⟨0, fun _ ↦ 0, fun _ _ ↦ by simpa using hdX.nonneg _ _,
      by simp [FreeLocallyConvexSpace.evalFun_eq_sum]⟩
  · rintro r ⟨fX, hfX_lip, rfl⟩
    let fY : Y → ℝ := fun y ↦ fX (Function.surjInv hg_surj y)
    have hfY_comp : ∀ x : X, fY (g x) = fX x := fun x ↦ by
      have hgx : g (Function.surjInv hg_surj (g x)) = g x := Function.surjInv_eq hg_surj (g x)
      have h0 : dX (Function.surjInv hg_surj (g x)) x ≤ 0 := by
        calc dX (Function.surjInv hg_surj (g x)) x
            ≤ dY (g (Function.surjInv hg_surj (g x))) (g x) := hd_le _ _
          _ = dY (g x) (g x) := by rw [hgx]
          _ = 0 := hdY.self (g x)
      have habs : |fY (g x) - fX x| ≤ 0 := (hfX_lip _ _).trans h0
      exact sub_eq_zero.1 (abs_nonpos_iff.1 habs)
    have hfY_lip : ∀ y₁ y₂ : Y, |fY y₁ - fY y₂| ≤ dY y₁ y₂ := fun y₁ y₂ ↦ by
      obtain ⟨x₁, rfl⟩ := hg_surj y₁
      obtain ⟨x₂, rfl⟩ := hg_surj y₂
      rw [hfY_comp x₁, hfY_comp x₂]
      exact (hfX_lip x₁ x₂).trans (hd_le x₁ x₂)
    have heval_eq : FreeLocallyConvexSpace.evalFun fY (vY : FreeLocallyConvexSpace Y) =
        FreeLocallyConvexSpace.evalFun fX (v : FreeLocallyConvexSpace X) := by
      rw [hvY]
      have hcomm : (FreeLocallyConvexSpace.evalFun fY).comp
          (FreeLocallyConvexSpace.map g).toLinearMap =
          FreeLocallyConvexSpace.evalFun fX := by
        refine LinearMap.ext fun w ↦ ?_
        rw [FreeLocallyConvexSpace.eq_sum_of w]
        simp [map_sum, FreeLocallyConvexSpace.map_of, FreeLocallyConvexSpace.evalFun_of, hfY_comp]
      exact DFunLike.congr_fun hcomm v.1
    refine le_csSup ?_ ⟨fY, hfY_lip, congrArg abs heval_eq⟩
    exact ⟨FreeLocallyConvexSpace.arensEellsSeminorm dY hdY vY, by
      rintro _ ⟨h, hh, rfl⟩
      exact FreeLocallyConvexSpace.abs_evalFun_le_arensEellsSeminorm hdY hh vY⟩

private theorem exists_metric_quotient_of_pseudoMetric {X : Type u} (tX : TopologicalSpace X)
    {d : X → X → ℝ} (hd : @FreeLocallyConvexSpace.IsContinuousPseudoMetric X tX d) :
    ∃ (M : Type u) (tM : TopologicalSpace M) (_ : @TopologicalSpace.MetrizableSpace M tM)
      (dM : M → M → ℝ) (q : @ContinuousMap X M tX tM),
      FreeLocallyConvexSpace.IsPseudoMetric dM ∧ Function.Surjective q ∧
      ∀ x₁ x₂ : X, d x₁ x₂ ≤ dM (q x₁) (q x₂) := by
  have hd_cont : ∀ x₀ : X, @Continuous X ℝ tX _ (fun x : X ↦ d x₀ x) := fun x₀ ↦ by
    let _ : TopologicalSpace X := tX
    exact hd.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨instPM, hPM_dist⟩ : ∃ pm : PseudoMetricSpace X, @dist X pm.toDist = d :=
    ⟨{ dist := d
       dist_self := hd.self
       dist_comm := hd.symm
       dist_triangle := hd.triangle }, rfl⟩
  let M : Type u := @SeparationQuotient X instPM.toUniformSpace.toTopologicalSpace
  let _ : MetricSpace M := @SeparationQuotient.instMetricSpace X instPM
  have hid_cont : @Continuous X X tX instPM.toUniformSpace.toTopologicalSpace id := by
    rw [@continuous_iff_continuousAt X X tX instPM.toUniformSpace.toTopologicalSpace]
    intro x₀
    change Filter.Tendsto id (@nhds X tX x₀) (@nhds X instPM.toUniformSpace.toTopologicalSpace x₀)
    have hbasis : (@nhds X instPM.toUniformSpace.toTopologicalSpace x₀).HasBasis
        (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ @Metric.ball X instPM x₀ ε) :=
      @Metric.nhds_basis_ball X instPM x₀
    rw [hbasis.tendsto_right_iff]
    intro ε hε
    have hpre : (fun x : X ↦ d x₀ x) ⁻¹' Metric.ball (0 : ℝ) ε ∈ @nhds X tX x₀ :=
      (@Continuous.continuousAt X ℝ tX _ _ x₀ (hd_cont x₀)).preimage_mem_nhds (by
        rw [hd.self]
        exact Metric.ball_mem_nhds 0 hε)
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (hd.nonneg x₀ x)] at hx
    change @dist X instPM.toDist x x₀ < ε
    rw [hPM_dist, hd.symm]
    exact hx
  have hmk_cont : @Continuous X M tX inferInstance
      (@SeparationQuotient.mk X instPM.toUniformSpace.toTopologicalSpace) :=
    @Continuous.comp X X M tX instPM.toUniformSpace.toTopologicalSpace inferInstance
      id (@SeparationQuotient.mk X instPM.toUniformSpace.toTopologicalSpace)
      (@SeparationQuotient.continuous_mk X instPM.toUniformSpace.toTopologicalSpace) hid_cont
  let q : @ContinuousMap X M tX inferInstance :=
    ⟨@SeparationQuotient.mk X instPM.toUniformSpace.toTopologicalSpace, hmk_cont⟩
  refine ⟨M, inferInstance, inferInstance, dist, q,
    ⟨fun _ _ ↦ dist_nonneg, dist_self, dist_comm, dist_triangle⟩,
    @SeparationQuotient.surjective_mk X instPM.toUniformSpace.toTopologicalSpace, fun x₁ x₂ ↦ ?_⟩
  have hle := (@SeparationQuotient.dist_mk X instPM x₁ x₂).ge
  rwa [hPM_dist] at hle

private theorem continuous_factor_countable_discrete_of_pseudoMetric {X : Type u}
    [TopologicalSpace X] (hPC : IsProjectivelyCountable X) (hP : IsPSpace X)
    (d : PaperLib.TopologicalSpace.ContinuousPseudometric X) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : DiscreteTopology Y) (_ : Countable Y)
      (g : C(X, Y)) (dY : PaperLib.TopologicalSpace.ContinuousPseudometric Y),
      Function.Surjective g ∧ ∀ x₁ x₂ : X, d.dist x₁ x₂ ≤ dY.dist (g x₁) (g x₂) := by
  obtain ⟨M, tM, hM_metr, dM, q, hdM, hq_surj, hd_le⟩ :=
    exists_metric_quotient_of_pseudoMetric ‹TopologicalSpace X› d.isContinuousPseudoMetric
  have hM_count : Countable M := by
    let _ : TopologicalSpace M := tM
    have _ : TopologicalSpace.MetrizableSpace M := hM_metr
    have hrange : Set.range q = Set.univ := Set.range_eq_univ.2 hq_surj
    have hPC' : ∀ (N : Type u) [TopologicalSpace N] [TopologicalSpace.MetrizableSpace N]
        (f : C(X, N)), (Set.range f).Countable :=
      Eq.mp (@isProjectivelyCountable_def X ‹TopologicalSpace X›) hPC
    have hrc : (Set.range q).Countable := hPC' M q
    rw [hrange, Set.countable_univ_iff] at hrc
    exact hrc
  let instTopY : TopologicalSpace M := ⊥
  have instDiscY : @DiscreteTopology M instTopY := ⟨rfl⟩
  have hg_cont : @Continuous X M ‹TopologicalSpace X› instTopY q := by
    let _ : TopologicalSpace M := instTopY
    have _ : DiscreteTopology M := instDiscY
    refine continuous_discrete_rng.2 fun m ↦ ?_
    exact @isOpen_preimage_singleton_of_metrizable_isPSpace X M ‹TopologicalSpace X› tM
      hM_metr hP q m
  let g : @ContinuousMap X M ‹TopologicalSpace X› instTopY := ⟨q, hg_cont⟩
  let dY : @PaperLib.TopologicalSpace.ContinuousPseudometric M instTopY :=
    { dist := dM
      dist_self := hdM.self
      dist_comm := hdM.symm
      dist_triangle := hdM.triangle
      continuous_dist := by
        let _ : TopologicalSpace M := instTopY
        have _ : DiscreteTopology M := instDiscY
        exact continuous_of_discreteTopology }
  exact ⟨M, instTopY, instDiscY, hM_count, g, dY, hq_surj, hd_le⟩

/-- **Theorem 2.8 (part 2)**: If `X` is a projectively countable $P$-space,
then `FreeLocallyConvexSpace X` is strongly nuclear.
Source correspondence: `main.tex`, Section 2, Theorem 2.8. -/
theorem isStronglyNuclearSpace_freeLcs_of_isProjectivelyCountable_isPSpace {X : Type u}
    [TopologicalSpace X] (hPC : IsProjectivelyCountable X) (hP : IsPSpace X) :
    IsStronglyNuclearSpace (FreeLocallyConvexSpace X) := by
  by_cases hX : IsEmpty X
  · have _ : IsEmpty X := hX
    have : Subsingleton (FreeLocallyConvexSpace X) := inferInstance
    refine ⟨fun q _ ↦ ⟨0, 0, 0, fun _ ↦ by simp [summable_zero], continuous_zero,
      fun _ _ ↦ by simp, fun x ↦ by
        have hx0 : x = 0 := Subsingleton.elim x 0
        simp [hx0]⟩⟩
  rw [not_isEmpty_iff] at hX
  obtain ⟨x₀⟩ := hX
  let ι := PaperLib.TopologicalSpace.ContinuousPseudometric X
  choose Y instTopY instDiscY instCountY g dY hg_surj hd_le using
    fun d : ι ↦ continuous_factor_countable_discrete_of_pseudoMetric hPC hP d
  let _ : ∀ d : ι, TopologicalSpace (Y d) := instTopY
  let _ : ∀ d : ι, DiscreteTopology (Y d) := instDiscY
  let _ : ∀ d : ι, Countable (Y d) := instCountY
  let F := ∀ d : ι, FreeLocallyConvexSpace (Y d)
  have hF_sn : IsStronglyNuclearSpace F :=
    IsStronglyNuclearSpace.pi (hE := fun d ↦ isStronglyNuclearSpace_freeLcs_of_discrete_countable)
  let Φ : FreeLocallyConvexSpace X →L[ℝ] F :=
    ContinuousLinearMap.pi fun d ↦ FreeLocallyConvexSpace.map (g d)
  have haug_map : ∀ (d : ι) (w : FreeLocallyConvexSpace X),
      FreeLocallyConvexSpace.augmentation (Y d) (FreeLocallyConvexSpace.map (g d) w) =
        FreeLocallyConvexSpace.augmentation X w := fun d w ↦ by
    have hcomm : (FreeLocallyConvexSpace.augmentation (Y d)).comp
        (FreeLocallyConvexSpace.map (g d)) = FreeLocallyConvexSpace.augmentation X := by
      refine FreeLocallyConvexSpace.hom_ext fun x ↦ ?_
      simp [FreeLocallyConvexSpace.map_of, FreeLocallyConvexSpace.augmentation_of]
    exact DFunLike.congr_fun hcomm w
  have hΦ_ind : Topology.IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro w₀
    refine le_antisymm Φ.continuous.continuousAt.tendsto.le_comap ?_
    intro U hU
    let eX := FreeLocallyConvexSpace.equivZeroSubspaceProdReal x₀
    have hpre_eX : eX.symm ⁻¹' U ∈ nhds (eX w₀) :=
      eX.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_eX
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hpre_eX
    have hw_ae := FreeLocallyConvexSpace.withSeminorms_arensEellsSeminorm (X := X)
    obtain ⟨s, r, hr0, hV₁⟩ := (hw_ae.mem_nhds_iff (eX w₀).1 U₁).1 hU₁
    obtain ⟨δ, hδ, hV₂⟩ := Metric.mem_nhds_iff.1 hU₂
    let d₀ : ι :=
      { dist := fun _ _ ↦ 0
        dist_self := fun _ ↦ rfl
        dist_comm := fun _ _ ↦ rfl
        dist_triangle := fun _ _ _ ↦ by norm_num
        continuous_dist := continuous_const }
    let W : Set F := {z : F | ‖FreeLocallyConvexSpace.augmentation (Y d₀) (z d₀) -
      FreeLocallyConvexSpace.augmentation X w₀‖ < δ} ∩
      ⋂ d ∈ s, {z : F |
        FreeLocallyConvexSpace.arensEellsSeminorm (dY d).dist
          (dY d).isContinuousPseudoMetric.toIsPseudoMetric
          (FreeLocallyConvexSpace.projZeroSubspace (g d x₀) (z d - Φ w₀ d)) < r}
    have hW_open : IsOpen W := by
      refine IsOpen.inter ?_ (isOpen_biInter_finset fun d _ ↦ ?_)
      · exact isOpen_lt ((continuous_norm.comp
          (((FreeLocallyConvexSpace.augmentation (Y d₀)).continuous.comp
            (continuous_apply d₀)).sub continuous_const))) continuous_const
      · have hcont_d : Continuous fun z : F ↦
            FreeLocallyConvexSpace.arensEellsSeminorm (dY d).dist
              (dY d).isContinuousPseudoMetric.toIsPseudoMetric
              (FreeLocallyConvexSpace.projZeroSubspace (g d x₀) (z d - Φ w₀ d)) :=
          (FreeLocallyConvexSpace.continuous_arensEellsSeminorm
            (dY d).isContinuousPseudoMetric).comp
            ((FreeLocallyConvexSpace.projZeroSubspace (g d x₀)).continuous.comp
              ((continuous_apply d).sub continuous_const))
        exact isOpen_lt hcont_d continuous_const
    have hΦw₀ : Φ w₀ ∈ W := by
      dsimp only [W, Φ]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter₂]
      refine ⟨?_, fun d _ ↦ ?_⟩
      · rw [ContinuousLinearMap.pi_apply, haug_map, sub_self, norm_zero]
        exact hδ
      · rw [ContinuousLinearMap.pi_apply, sub_self, map_zero, map_zero]
        exact hr0
    refine Filter.mem_comap.2 ⟨W, hW_open.mem_nhds hΦw₀, fun w hw ↦ ?_⟩
    dsimp only [W, Φ] at hw
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter₂] at hw
    have hw₁ : (eX w).1 ∈ U₁ := by
      refine hV₁ ?_
      rw [Seminorm.mem_ball]
      refine Seminorm.finset_sup_apply_lt hr0 fun d hd ↦ ?_
      have hvY_eq : (FreeLocallyConvexSpace.projZeroSubspace (g d x₀)
          (FreeLocallyConvexSpace.map (g d) w - FreeLocallyConvexSpace.map (g d) w₀) :
          FreeLocallyConvexSpace (Y d)) =
          FreeLocallyConvexSpace.map (g d) ((eX w).1 - (eX w₀).1).1 := by
        rw [FreeLocallyConvexSpace.projZeroSubspace_apply, map_sub, haug_map, haug_map]
        have he1 : (((eX w).1 - (eX w₀).1 : FreeLocallyConvexSpace.zeroSubspace X) :
            FreeLocallyConvexSpace X) =
            (w - FreeLocallyConvexSpace.augmentation X w • FreeLocallyConvexSpace.of x₀) -
            (w₀ - FreeLocallyConvexSpace.augmentation X w₀ • FreeLocallyConvexSpace.of x₀) := by
          change ((eX w).1 : FreeLocallyConvexSpace X) - ((eX w₀).1 : FreeLocallyConvexSpace X) = _
          simp only [eX, FreeLocallyConvexSpace.equivZeroSubspaceProdReal_apply,
            FreeLocallyConvexSpace.projZeroSubspace_apply]
        rw [he1, map_sub, map_sub, map_sub, map_smul, map_smul, FreeLocallyConvexSpace.map_of,
          sub_smul]
        abel
      have hle := arensEellsSeminorm_le_of_map_le (g d) (hg_surj d)
        (d.isContinuousPseudoMetric.toIsPseudoMetric)
        ((dY d).isContinuousPseudoMetric.toIsPseudoMetric) (hd_le d)
        ((eX w).1 - (eX w₀).1)
        (FreeLocallyConvexSpace.projZeroSubspace (g d x₀)
          (FreeLocallyConvexSpace.map (g d) w - FreeLocallyConvexSpace.map (g d) w₀))
        hvY_eq
      have hwd := hw.2 d hd
      rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply] at hwd
      exact hle.trans_lt hwd
    have hw₂ : (eX w).2 ∈ U₂ := by
      refine hV₂ ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have hw1 := hw.1
      rw [ContinuousLinearMap.pi_apply, haug_map] at hw1
      exact hw1
    have hpair := hU₁₂ (Set.mk_mem_prod hw₁ hw₂)
    exact eX.symm_apply_apply w ▸ hpair
  exact IsStronglyNuclearSpace.of_isInducing Φ hΦ_ind

/-- **Theorem 2.8 (Lindelöf specialization)**: If `X` is a Lindelöf $P$-space,
then `FreeLocallyConvexSpace X` is strongly nuclear.
Source correspondence: `main.tex`, Section 2, Theorem 2.8. -/
theorem isStronglyNuclearSpace_freeLcs_of_lindelof_isPSpace {X : Type u} [TopologicalSpace X]
    [LindelofSpace X] (hP : IsPSpace X) :
    IsStronglyNuclearSpace (FreeLocallyConvexSpace X) :=
  isStronglyNuclearSpace_freeLcs_of_isProjectivelyCountable_isPSpace
    (isProjectivelyCountable_of_lindelof_isPSpace hP) hP

/-- **Proposition 2.9 (part 1)**: Every cellular-Lindelöf $P$-space is
projectively countable.
Source correspondence: `main.tex`, Section 2, Proposition 2.9. -/
theorem isProjectivelyCountable_of_isCellularLindelof_isPSpace {X : Type u} [TopologicalSpace X]
    (hCL : IsCellularLindelof X) (hP : IsPSpace X) :
    IsProjectivelyCountable X := by
  rw [isProjectivelyCountable_def]
  intro M _ _ f
  let ι : Type u := Set.range f
  let U : ι → Set X := fun y ↦ f ⁻¹' ({(y : M)} : Set M)
  have hU_open : ∀ y : ι, IsOpen (U y) := fun y ↦
    isOpen_preimage_singleton_of_metrizable_isPSpace hP f y.1
  have hU_ne : ∀ y : ι, (U y).Nonempty := fun y ↦ by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, hx⟩
  have hU_disj : Pairwise (Disjoint on U) := by
    intro y₁ y₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hy : (y₁ : M) = (y₂ : M) := hx₁.symm.trans hx₂
    exact hne (Subtype.ext hy)
  obtain ⟨L, hL_lind, hL_meets⟩ :=
    Eq.mp (isCellularLindelof_def X) hCL ι U hU_open hU_ne hU_disj
  have hL_cov : L ⊆ ⋃ y : ι, U y := fun x _ ↦
    Set.mem_iUnion.2 ⟨⟨f x, ⟨x, rfl⟩⟩, rfl⟩
  obtain ⟨r, hr_count, hr_cov⟩ := hL_lind.elim_countable_subcover U hU_open hL_cov
  have hr_univ : (Set.univ : Set ι) ⊆ r := by
    intro y _
    obtain ⟨x, hxL, hxU⟩ := hL_meets y
    have hxr := hr_cov hxL
    simp only [Set.mem_iUnion, exists_prop] at hxr
    obtain ⟨z, hzr, hxz⟩ := hxr
    have hyz : y = z := Subtype.ext (hxU.symm.trans hxz)
    rwa [hyz]
  have hcount_sub : Countable ι := Set.countable_univ_iff.1 (hr_count.mono hr_univ)
  exact Set.countable_coe_iff.1 hcount_sub

/-- **Proposition 2.9 (part 2)**: If `X` is a cellular-Lindelöf $P$-space,
then `FreeLocallyConvexSpace X` is strongly nuclear.
Source correspondence: `main.tex`, Section 2, Proposition 2.9. -/
theorem isStronglyNuclearSpace_freeLcs_of_isCellularLindelof_isPSpace {X : Type u}
    [TopologicalSpace X] (hCL : IsCellularLindelof X) (hP : IsPSpace X) :
    IsStronglyNuclearSpace (FreeLocallyConvexSpace X) :=
  isStronglyNuclearSpace_freeLcs_of_isProjectivelyCountable_isPSpace
    (isProjectivelyCountable_of_isCellularLindelof_isPSpace hCL hP) hP

/-- **Corollary 2.10**: If `X` is a cellular-Lindelöf $P$-space, then the free
abelian topological group `FreeAbelianTopologicalGroup X` is a nuclear topological group.
Source correspondence: `main.tex`, Section 2, Corollary 2.10. -/
theorem isNuclearGroup_freeAbelianGroup_of_isCellularLindelof_isPSpace {X : Type u}
    [TopologicalSpace X] (hCL : IsCellularLindelof X) (hP : IsPSpace X) :
    IsNuclearGroup (FreeAbelianTopologicalGroup X) := by
  have hSN : IsStronglyNuclearSpace (FreeLocallyConvexSpace X) :=
    isStronglyNuclearSpace_freeLcs_of_isCellularLindelof_isPSpace hCL hP
  have hNuc : IsNuclearSpace ℝ (FreeLocallyConvexSpace X) := hSN.toIsNuclearSpace
  have hNucGrp : IsNuclearGroup (FreeLocallyConvexSpace X) := hNuc.toIsNuclearGroup
  exact IsNuclearGroup.of_isInducing (FreeLocallyConvexSpace.toFreeLcs X)
    (FreeLocallyConvexSpace.isEmbedding_toFreeLcs X).isInducing

end Papers.arxiv_2106_13413
