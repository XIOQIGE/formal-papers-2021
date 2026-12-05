module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.JumpLifting
public import Papers.arxiv_2112_14943.SimplexKKT

import Papers.arxiv_2112_14943.RationalSubgraph

/-!
# Preliminaries, Non-Jump `12 / 25`, and Uniformity Lifting (`arXiv:2112.14943v1`)

Turán-spectrum inclusions and jump spectral-gap characterization, Lagrangian variational and
blow-up preliminaries, the general Frankl–Rödl altered-host non-jump engine, the rational
`3`-uniform non-jump `12 / 25`, and higher-uniformity lifting to `54 * r! / (25 * r ^ r)` for
`r ≥ 3` for Zilong Yan and Yuejian Peng, *"Non-jumping Turán densities of hypergraphs"*
(`arXiv:2112.14943v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2112_14943.turanSpectrum_chain`, `isJump_iff_disjoint_spectrum`,
  `isJump_of_mem_Ico_factorial_div_pow`, `lagrangian_le_of_edges_subset`, `lagrangian_le_of_embeds`,
  `gradCoord_lagrangianPoly_eq_of_isOptimalWeight`, `lagrangianPoly_pairAvg_ge`,
  `eq_of_lagrangianPoly_pairAvg_eq_fin`, `exists_edgeDensity_div_factorial_sub_le_lagrangian`,
  `exists_edgeDensity_partBlowup_ceil_ge`, `exists_edgeDensity_partBlowup_floor_ge`,
  `lagrangian_uniformBlowup_eq`, `isJump_iff_exists_forbidden_family`, `exists_sparse_hypergraph`.
- `Papers.arxiv_2112_14943.not_isJump_of_host_construction`,
  `isNonJump_of_host_construction`.
- `Papers.arxiv_2112_14943.isNonJump_twelve_div_twentyFive`,
  `not_isJump_twelve_div_twentyFive`, `isNonJump_mul_factorial_div_pow`,
  `isNonJump_fiftyFour_div_twentyFive`, `not_isJump_fiftyFour_div_twentyFive`,
  `fiftyFour_div_twentyFive_lt_five_div_two`,
  `factorial_div_pow_lt_fiftyFour_div_twentyFive`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

- Section 1, Turán density spectra, Definition 1.1, Frankl–Rödl spectral gap & Erdős lower interval
  (lines 98–112): `turanSpectrum_chain`, `isJump_iff_disjoint_spectrum`,
  `isJump_of_mem_Ico_factorial_div_pow`.
-  (Section 1, lines 114–116 & Section 3 , lines 239–291):
  `isNonJump_twelve_div_twentyFive`, `not_isJump_twelve_div_twentyFive`.
-  (Section 1, lines 121–129): `isNonJump_mul_factorial_div_pow`,
  `isNonJump_fiftyFour_div_twentyFive`, `not_isJump_fiftyFour_div_twentyFive`,
  `fiftyFour_div_twentyFive_lt_five_div_two`,
  `factorial_div_pow_lt_fiftyFour_div_twentyFive`.
-  (Section 2.2, lines 174–176): `lagrangian_le_of_edges_subset`,
  `lagrangian_le_of_embeds`.
-  (Section 2.2, lines 178–182): `gradCoord_lagrangianPoly_eq_of_isOptimalWeight`.
-  (Section 2.2, lines 186–189): `lagrangianPoly_pairAvg_ge`,
  `eq_of_lagrangianPoly_pairAvg_eq_fin`.
- Section 2.2 uniform-weight lower bound (lines 196–197):
  `exists_edgeDensity_div_factorial_sub_le_lagrangian`.
-  (Section 2.2, lines 203–208): `exists_edgeDensity_partBlowup_ceil_ge`,
  `exists_edgeDensity_partBlowup_floor_ge`.
-  (Section 2.2, lines 212–214): `lagrangian_uniformBlowup_eq`.
-  (Section 2.2, lines 218–224): `isJump_iff_exists_forbidden_family`.
- Section 2.3 Step 1 & Step 2 non-jump scheme (lines 227–237):
  `not_isJump_of_host_construction`, `isNonJump_of_host_construction`.
-  (Section 3, lines 259–266): `exists_sparse_hypergraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### 1. Turán density spectra, hypergraph Lagrangians, and blow-up preliminaries -/

/-- Nested inclusion chain `Π_1^r ⊆ Π_2^r ⊆ ⋯ ⊆ Π_fin^r ⊆ Π_∞^r` among bounded-family,
finite-family, and arbitrary-family `r`-uniform hypergraph Turán density spectra. -/
theorem turanSpectrum_chain (r : ℕ) :
    turanSpectrumBounded r 1 ⊆ turanSpectrumBounded r 2 ∧
      (∀ t₁ t₂, t₁ ≤ t₂ → turanSpectrumBounded r t₁ ⊆ turanSpectrumBounded r t₂) ∧
      (∀ t, turanSpectrumBounded r t ⊆ turanSpectrumFin r) ∧
      turanSpectrumFin r ⊆ turanSpectrumInf r :=
  ⟨turanSpectrumBounded_mono (by norm_num), fun _ _ h ↦ turanSpectrumBounded_mono h,
    turanSpectrumBounded_subset_turanSpectrumFin r,
    turanSpectrumFin_subset_turanSpectrumInf r⟩

/-- Frankl–Rödl Turán-spectrum gap characterization of jumps: for `2 ≤ r` and `α ∈ [0, 1)`, `α` is
a jump for `r` if and only if there exists `c > 0` such that `Π_∞^r ∩ (α, α + c) = ∅`. -/
theorem isJump_iff_disjoint_spectrum {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsJump r α ↔ ∃ c > 0, Disjoint (turanSpectrumInf r) (Set.Ioo α (α + c)) :=
  isJump_iff_disjoint_turanSpectrumInf hr hα0 hα1

/-- Erdős's jump theorem below `r! / r ^ r`: for `2 ≤ r`, every `α ∈ [0, r! / r ^ r)` is a jump
for `r`. -/
theorem isJump_of_mem_Ico_factorial_div_pow {r : ℕ} {α : ℝ} (hr : 2 ≤ r)
    (hα : α ∈ Set.Ico 0 ((r.factorial : ℝ) / (r : ℝ) ^ r)) :
    IsJump r α :=
  isJump_of_lt_factorial_div_pow hr hα.1 hα.2

/-- Monotonicity of the hypergraph Lagrangian under hyperedge-set inclusion on a common finite
vertex set. -/
theorem lagrangian_le_of_edges_subset {r : ℕ} {V : Type*} [Fintype V]
    {G₁ G₂ : UniformHypergraph r V} (hsub : G₁.edges ⊆ G₂.edges) :
    G₁.lagrangian ≤ G₂.lagrangian :=
  lagrangian_mono_subset hsub

/-- Monotonicity of the hypergraph Lagrangian under injective hypergraph embeddings. -/
theorem lagrangian_le_of_embeds {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {G₁ : UniformHypergraph r U} {G₂ : UniformHypergraph r V} (hemb : G₁.Embeds G₂) :
    G₁.lagrangian ≤ G₂.lagrangian :=
  lagrangian_mono_of_embeds hemb

/-- At any optimal weight vector `x` of an `r`-uniform hypergraph `G` on `Fin n`, every strictly
positive coordinate `x i > 0` has partial derivative `∂λ(G, x) / ∂x_i = r * λ(G)`. -/
theorem gradCoord_lagrangianPoly_eq_of_isOptimalWeight {r n : ℕ}
    (G : UniformHypergraph r (Fin n)) {x : Fin n → ℝ} (hx : G.IsOptimalWeight x)
    {i : Fin n} (hxi : 0 < x i) :
    gradCoord G.lagrangianPoly x i = (r : ℝ) * G.lagrangian := by
  rw [gradCoord_apply, (G.hasDerivAt_lagrangianPoly_update x i).deriv]
  exact hx.lagrangianPartial_eq_of_pos hxi

/-- Pairwise weight averaging across distinct symmetric vertices `i ≠ j` with empty shift-links
`L_G(i \ j) = L_G(j \ i) = ∅` does not decrease `G.lagrangianPoly` on the standard simplex. -/
theorem lagrangianPoly_pairAvg_ge {r n : ℕ} (G : UniformHypergraph r (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ simplexSet (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (h1 : G.shiftLink i j = ∅) (h2 : G.shiftLink j i = ∅) :
    G.lagrangianPoly x ≤ G.lagrangianPoly (pairAvg x i j) :=
  G.lagrangianPoly_le_pairAvg (mem_simplexSet_iff.mp hx).1 hij h1 h2

/-- If `{i, j}` is contained in a hyperedge of `G`, all vertex weights of `x` are strictly
positive, `L_G(i \ j) = L_G(j \ i) = ∅`, and pairwise averaging preserves `G.lagrangianPoly`,
then `x i = x j`. -/
theorem eq_of_lagrangianPoly_pairAvg_eq_fin {r n : ℕ} (G : UniformHypergraph r (Fin n))
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) {i j : Fin n} (hij : i ≠ j)
    (h1 : G.shiftLink i j = ∅) (h2 : G.shiftLink j i = ∅)
    {e₀ : Finset (Fin n)} (he₀ : e₀ ∈ G.edges) (hsub : {i, j} ⊆ e₀)
    (hEq : G.lagrangianPoly (pairAvg x i j) = G.lagrangianPoly x) :
    x i = x j :=
  G.eq_of_lagrangianPoly_pairAvg_eq hx hij h1 h2 he₀ hsub hEq

/-- Uniform vertex weights `(1 / n, …, 1 / n)` yield `d(G) / r! - ε ≤ λ(G)` for every `r`-uniform
hypergraph `G` on `Fin n` once `n` is sufficiently large. -/
theorem exists_edgeDensity_div_factorial_sub_le_lagrangian {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n' : ℕ, ∀ n ≥ n', ∀ G : UniformHypergraph r (Fin n),
      (G.edgeDensity : ℝ) / (r.factorial : ℝ) - ε ≤ G.lagrangian := by
  have hlim := tendsto_factorial_mul_choose_div_pow r
  rcases (hlim.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).exists_forall_of_atTop with
    ⟨N, hN⟩
  refine ⟨max r N, fun n hn G ↦ ?_⟩
  have hrn : r ≤ n := (le_max_left r N).trans hn
  have hNn : N ≤ n := (le_max_right r N).trans hn
  have hn1 : 1 ≤ n := hr.trans hrn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  let q : ℝ := (r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r
  have hq_gt : 1 - ε < q := hN n hNn
  have hq_le : q ≤ 1 := by
    have hdesc : r.factorial * n.choose r ≤ n ^ r :=
      Nat.descFactorial_eq_factorial_mul_choose n r ▸ n.descFactorial_le_pow r
    exact (div_le_one hpow_pos).mpr (by exact_mod_cast hdesc)
  let a : ℝ := (G.edgeDensity : ℝ) / (r.factorial : ℝ)
  have ha_le_one : a ≤ 1 := by
    have hd_le : (G.edgeDensity : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one
    have hfac_ge : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    exact (div_le_one hfac_pos).mpr (hd_le.trans hfac_ge)
  have haq_eq : a * q = (#G.edges : ℝ) / (n : ℝ) ^ r := by
    dsimp [a, q]
    rw [edgeDensity_def, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    field_simp [hfac_pos.ne', hch_pos.ne', hpow_pos.ne']
  have hdiff : a - a * q ≤ ε := by
    calc a - a * q = a * (1 - q) := by ring
      _ ≤ 1 * (1 - q) := mul_le_mul_of_nonneg_right ha_le_one (by linarith)
      _ ≤ ε := by linarith
  have hunif : (#G.edges : ℝ) / (n : ℝ) ^ r ≤ G.lagrangian := by
    simpa [Fintype.card_fin] using G.card_edges_div_pow_le_lagrangian
  linarith [haq_eq ▸ hunif]

/-- For an `r`-uniform hypergraph `G` on `Fin t` (`1 ≤ r`) and an optimal weight `y`, sufficiently
large ceiling part blow-ups `(⌈n y_1⌉, …, ⌈n y_t⌉) ⊗ G` achieve density at least
`r! * λ(G) - ε`. -/
theorem exists_edgeDensity_partBlowup_ceil_ge {r t : ℕ} {G : UniformHypergraph r (Fin t)}
    (hr : 1 ≤ r) {y : Fin t → ℝ} (hy : G.IsOptimalWeight y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, (r.factorial : ℝ) * G.lagrangian - ε ≤
      ((G.partBlowup (fun i ↦ ⌈(n : ℝ) * y i⌉₊)).edgeDensity : ℝ) :=
  exists_nat_le_edgeDensity_partBlowup_ceil hr hy hε

/-- Floor blow-up counterpart of `exists_edgeDensity_partBlowup_ceil_ge`: sufficiently large floor
part blow-ups `(⌊n y_1⌋, …, ⌊n y_t⌋) ⊗ G` achieve density at least `r! * λ(G) - ε`. -/
theorem exists_edgeDensity_partBlowup_floor_ge {r t : ℕ} {G : UniformHypergraph r (Fin t)}
    (hr : 1 ≤ r) {y : Fin t → ℝ} (hy : G.IsOptimalWeight y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, (r.factorial : ℝ) * G.lagrangian - ε ≤
      ((G.partBlowup (fun i ↦ ⌊(n : ℝ) * y i⌋₊)).edgeDensity : ℝ) :=
  exists_nat_le_edgeDensity_partBlowup_floor hr hy hε

/-- Balanced uniform blow-up invariance of the hypergraph Lagrangian: `λ((n, …, n) ⊗ G) = λ(G)`
for every positive integer `n ≥ 1`. -/
theorem lagrangian_uniformBlowup_eq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) {n : ℕ} (hn : 1 ≤ n) :
    (G.uniformBlowup n).lagrangian = G.lagrangian :=
  G.lagrangian_uniformBlowup hn

/-- Frankl–Rödl forbidden-family characterization of jumps: for `2 ≤ r` and `α < 1`, `α` is a jump
for `r` if and only if there exists a finite family `ℱ` of `r`-uniform hypergraphs with
`π(ℱ) ≤ α` and `λ(F) > α / r!` for every `F ∈ ℱ`. -/
theorem isJump_iff_exists_forbidden_family {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα1 : α < 1) :
    IsJump r α ↔
      ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
        turanDensity r (ℱ : Set _) ≤ α ∧
          ∀ F ∈ ℱ, α / (r.factorial : ℝ) < F.2.lagrangian :=
  isJump_iff_exists_finset_lagrangian hr hα1

/-- Frankl–Rödl locally sparse hypergraph existence: for `1 ≤ r ≤ s` and `0 ≤ c`, all sufficiently
large vertex orders `t ≥ t₀` admit an `r`-uniform hypergraph `A` on `Fin t` with at least
`c * t ^ (r - 1)` hyperedges such that every subset `V₀` with `r ≤ #V₀ ≤ s` induces at most
`#V₀ - r + 1` hyperedges. -/
theorem exists_sparse_hypergraph {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ A : UniformHypergraph r (Fin t),
      c * (t : ℝ) ^ (r - 1) ≤ (#A.edges : ℝ) ∧ A.IsLocallySparse s :=
  exists_locallySparse_edges_ge hr hrs hc

/-! ### 2. General Frankl–Rödl altered-host non-jump engine -/

private lemma mapEquiv_induceFinset_embeds {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (U : Finset V) (φ : ↥U ≃ Fin #U) :
    ((G.induceFinset U).mapEquiv φ).Embeds G := by
  refine embeds_iff.mpr ⟨fun i ↦ (φ.symm i).1, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp φ.symm.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [mem_mapEquiv_edges_iff, mem_edges_induceFinset_iff] at he
  have himg : e.image (fun i ↦ (φ.symm i).1) =
      (e.map φ.symm.toEmbedding).map (Function.Embedding.subtype _) := by
    rw [Finset.map_map]
    exact (Finset.map_eq_image (φ.symm.toEmbedding.trans (Function.Embedding.subtype _)) e).symm
  rwa [himg]

/-- General Frankl–Rödl two-step non-jump criterion: if `2 ≤ r`, `α < 1`, and for every vertex
bound `s ≥ r` there exist a nonempty finite host `r`-graph `GStar` and `ε > 0` satisfying
`α / r! + ε ≤ λ(GStar)` while every `r`-graph `M` on `m ≤ s` vertices embedding into `GStar` has
`λ(M) ≤ α / r!`, then `α` is not a jump for `r`. -/
theorem not_isJump_of_host_construction {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα1 : α < 1)
    (hHost : ∀ s ≥ r, ∃ (V : Type*) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (GStar : UniformHypergraph r V) (ε : ℝ),
        0 < ε ∧ α / (r.factorial : ℝ) + ε ≤ GStar.lagrangian ∧
          ∀ ⦃m : ℕ⦄, m ≤ s → ∀ M : UniformHypergraph r (Fin m),
            M.Embeds GStar → M.lagrangian ≤ α / (r.factorial : ℝ)) :
    ¬ IsJump r α := by
  classical
  intro hJump
  rcases (isJump_iff_exists_finset_lagrangian hr hα1).mp hJump with ⟨ℱ, hπ, hℱ_lam⟩
  let s : ℕ := max r (ℱ.sup Sigma.fst)
  have hrs : r ≤ s := le_max_left r _
  have hr1 : 1 ≤ r := by omega
  rcases hHost s hrs with ⟨V, _, _, _, GStar, ε, hε, hG_lam, hG_sub⟩
  rcases GStar.exists_isOptimalWeight with ⟨y, hy⟩
  rcases mem_simplexSet_iff.mp (isOptimalWeight_iff.mp hy).1 with ⟨_, hySum⟩
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  let δ : ℝ := (r.factorial : ℝ) * ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hα_δ_le : α + δ ≤ (r.factorial : ℝ) * GStar.lagrangian - δ := by
    have hmul := mul_le_mul_of_nonneg_left hG_lam hfac_pos.le
    have hsimp : (r.factorial : ℝ) * (α / (r.factorial : ℝ) + ε) = α + 2 * δ := by
      dsimp [δ]; field_simp [hfac_pos.ne']
    linarith
  rcases exists_nat_le_edgeDensity_partBlowup_floor hr1 hy hδ with ⟨N₁, hN₁⟩
  rcases ((tendsto_turanNumber_div_choose_turanDensity r (ℱ : Set _)).eventually
    (Iio_mem_nhds (by linarith : turanDensity r (ℱ : Set _) < α + δ))).exists_forall_of_atTop with
    ⟨K₀, hK₀⟩
  let n : ℕ := max N₁ (max K₀ r + Fintype.card V)
  let w : V → ℕ := fun v ↦ ⌊(n : ℝ) * y v⌋₊
  let S : UniformHypergraph r (Σ v : V, Fin (w v)) := GStar.partBlowup w
  let K : ℕ := Fintype.card (Σ v : V, Fin (w v))
  have hK_ge : (n : ℝ) - (Fintype.card V : ℝ) ≤ (K : ℝ) := by
    dsimp [K, w]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Nat.cast_sum]
    have hfloor : ∀ v : V, (n : ℝ) * y v - 1 ≤ (⌊(n : ℝ) * y v⌋₊ : ℝ) := fun v ↦
      (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one ((n : ℝ) * y v))).le
    calc (n : ℝ) - (Fintype.card V : ℝ)
        = (∑ v : V, (n : ℝ) * y v) - ∑ _v : V, (1 : ℝ) := by
            rw [← mul_sum, hySum, mul_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ = ∑ v : V, ((n : ℝ) * y v - 1) := by rw [sum_sub_distrib]
      _ ≤ ∑ v : V, (⌊(n : ℝ) * y v⌋₊ : ℝ) := sum_le_sum fun v _ ↦ hfloor v
  have hmax_le_K : max K₀ r ≤ K := by
    have hn_ge : max K₀ r + Fintype.card V ≤ n := le_max_right N₁ _
    have hn_real : (max K₀ r : ℝ) + (Fintype.card V : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    exact_mod_cast (by linarith : (max K₀ r : ℝ) ≤ (K : ℝ))
  have hK₀_le : K₀ ≤ K := (le_max_left K₀ r).trans hmax_le_K
  have hr_le_K : r ≤ K := (le_max_right K₀ r).trans hmax_le_K
  have hch_pos : (0 : ℝ) < (K.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr_le_K
  have hS_dens : α + δ ≤ (S.edgeDensity : ℝ) :=
    hα_δ_le.trans (hN₁ n (le_max_left N₁ _))
  have hturan_lt : (turanNumber r (ℱ : Set _) K : ℝ) / (K.choose r : ℝ) < α + δ :=
    hK₀ K hK₀_le
  have hedges_gt : turanNumber r (ℱ : Set _) K < #S.edges := by
    rw [edgeDensity_def, show Fintype.card (Σ v : V, Fin (w v)) = K from rfl,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at hS_dens
    have hlt : (turanNumber r (ℱ : Set _) K : ℝ) < (#S.edges : ℝ) :=
      (div_lt_div_iff_of_pos_right hch_pos).mp (hturan_lt.trans_le hS_dens)
    exact_mod_cast hlt
  have hnot_free : ¬ S.IsFree (ℱ : Set _) := fun hfree ↦
    hedges_gt.not_ge (card_edges_le_turanNumber_of_fintype hfree)
  rw [isFree_iff] at hnot_free
  push Not at hnot_free
  rcases hnot_free with ⟨F, hF, hemb⟩
  have hF_le_s : Fintype.card (Fin F.1) ≤ s := by
    rw [Fintype.card_fin]
    exact (Finset.le_sup (f := Sigma.fst) hF).trans (le_max_right r _)
  rcases embeds_uniformBlowup_induceFinset_of_embeds_partBlowup hF_le_s hemb with
    ⟨U, hU_card, hF_blow⟩
  have hU_le_s : #U ≤ s := hU_card.trans hF_le_s
  let φ : ↥U ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let M : UniformHypergraph r (Fin #U) := (GStar.induceFinset U).mapEquiv φ
  have hM_lam : M.lagrangian ≤ α / (r.factorial : ℝ) :=
    hG_sub hU_le_s M (mapEquiv_induceFinset_embeds GStar U φ)
  have hF_lam_le : F.2.lagrangian ≤ α / (r.factorial : ℝ) := by
    calc F.2.lagrangian
        ≤ ((GStar.induceFinset U).uniformBlowup s).lagrangian := lagrangian_mono_of_embeds hF_blow
      _ = (GStar.induceFinset U).lagrangian :=
            (GStar.induceFinset U).lagrangian_uniformBlowup (hr1.trans hrs)
      _ = M.lagrangian := (lagrangian_mapEquiv φ (GStar.induceFinset U)).symm
      _ ≤ α / (r.factorial : ℝ) := hM_lam
  exact (hℱ_lam F hF).not_ge hF_lam_le

/-- Packaged `IsNonJump` form of `not_isJump_of_host_construction`. -/
theorem isNonJump_of_host_construction {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    (hHost : ∀ s ≥ r, ∃ (V : Type*) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (GStar : UniformHypergraph r V) (ε : ℝ),
        0 < ε ∧ α / (r.factorial : ℝ) + ε ≤ GStar.lagrangian ∧
          ∀ ⦃m : ℕ⦄, m ≤ s → ∀ M : UniformHypergraph r (Fin m),
            M.Embeds GStar → M.lagrangian ≤ α / (r.factorial : ℝ)) :
    IsNonJump r α :=
  isNonJump_iff.mpr ⟨hα0, hα1, not_isJump_of_host_construction hr hα1 hHost⟩

/-! ### 3. The rational `3`-uniform non-jump `12 / 25` and higher-uniformity lifting -/

/-- The rational density `12 / 25` is a non-jump for `3`-uniform hypergraphs. -/
theorem isNonJump_twelve_div_twentyFive : IsNonJump 3 (12 / 25) := by
  refine isNonJump_of_host_construction (by norm_num) (by norm_num) (by norm_num) ?_
  intro s hs
  rcases exists_locallySparse_edges_ge (r := 3) (s := s) (c := 1)
    (by norm_num) hs (by norm_num) with ⟨t₀, ht₀⟩
  let m : ℕ := max 1 t₀
  have hm : 1 ≤ m := le_max_left 1 t₀
  have h2m : t₀ ≤ 2 * m := (le_max_right 1 t₀).trans (by omega)
  rcases ht₀ (2 * m) h2m with ⟨A, hA_edges, hA_sparse⟩
  have hA_sq : ((2 * m : ℕ) : ℝ) ^ 2 ≤ (#A.edges : ℝ) := by simpa using hA_edges
  have hratio : (12 / 25 : ℝ) / ((3 : ℕ).factorial : ℝ) = 2 / 25 := by norm_num
  refine ⟨Fin (5 * m), inferInstance, inferInstance, ⟨⟨0, by omega⟩⟩,
    yanPengSec3AlteredHost m A, 1 / (25 * (5 * (m : ℝ))), by positivity, ?_, ?_⟩
  · rw [hratio]
    exact lagrangian_yanPengSec3AlteredHost_ge hm hA_sq
  · intro k hk M hemb
    rw [hratio]
    exact lagrangian_le_two_div_twentyFive_of_embeds_yanPengSec3AlteredHost hA_sparse
      (by simpa using hk) hemb

/-- Negated-jump formulation of `isNonJump_twelve_div_twentyFive`: `12 / 25` is not a jump for
`r = 3`. -/
theorem not_isJump_twelve_div_twentyFive : ¬ IsJump 3 (12 / 25) :=
  isNonJump_twelve_div_twentyFive.not_isJump

/-- Uniformity-lifting of non-jumps across `3 ≤ r ≤ p`: if `α * r! / r ^ r` is a non-jump for
uniformity `r`, then `α * p! / p ^ p` is a non-jump for uniformity `p`. -/
theorem isNonJump_mul_factorial_div_pow {r p : ℕ} {α : ℝ} (hr : 3 ≤ r) (hrp : r ≤ p)
    (h : IsNonJump r (α * (r.factorial : ℝ) / (r : ℝ) ^ r)) :
    IsNonJump p (α * (p.factorial : ℝ) / (p : ℝ) ^ p) :=
  h.mul_factorial_div_pow_of_le (by omega) hrp

/-- For every uniformity `r ≥ 3`, `54 * r! / (25 * r ^ r)` is a non-jump. -/
theorem isNonJump_fiftyFour_div_twentyFive {r : ℕ} (hr : 3 ≤ r) :
    IsNonJump r (54 * (r.factorial : ℝ) / (25 * (r : ℝ) ^ r)) := by
  have h3 : IsNonJump 3 ((54 / 25 : ℝ) * ((3 : ℕ).factorial : ℝ) / (3 : ℝ) ^ 3) := by
    convert isNonJump_twelve_div_twentyFive using 1
    norm_num
  convert isNonJump_mul_factorial_div_pow (le_refl 3) hr h3 using 1
  ring

/-- Negated-jump formulation of `isNonJump_fiftyFour_div_twentyFive`: `54 * r! / (25 * r ^ r)` is
not a jump for any `r ≥ 3`. -/
theorem not_isJump_fiftyFour_div_twentyFive {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsJump r (54 * (r.factorial : ℝ) / (25 * (r : ℝ) ^ r)) :=
  (isNonJump_fiftyFour_div_twentyFive hr).not_isJump

/-- For every `r ≥ 3`, the non-jump `54 * r! / (25 * r ^ r)` is strictly smaller than the
Frankl–Peng–Rödl–Talbot non-jump `5 * r! / (2 * r ^ r)`. -/
theorem fiftyFour_div_twentyFive_lt_five_div_two {r : ℕ} (hr : 3 ≤ r) :
    54 * (r.factorial : ℝ) / (25 * (r : ℝ) ^ r) <
      5 * (r.factorial : ℝ) / (2 * (r : ℝ) ^ r) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hpos : 0 < (r.factorial : ℝ) / (r : ℝ) ^ r := div_pos hfac (pow_pos hr_pos r)
  calc 54 * (r.factorial : ℝ) / (25 * (r : ℝ) ^ r)
      = (54 / 25 : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) := by ring
    _ < (5 / 2 : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) :=
          mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = 5 * (r.factorial : ℝ) / (2 * (r : ℝ) ^ r) := by ring

/-- For every `r ≥ 3`, the non-jump `54 * r! / (25 * r ^ r)` lies strictly above Erdős's jump
threshold `r! / r ^ r`. -/
theorem factorial_div_pow_lt_fiftyFour_div_twentyFive {r : ℕ} (hr : 3 ≤ r) :
    (r.factorial : ℝ) / (r : ℝ) ^ r <
      54 * (r.factorial : ℝ) / (25 * (r : ℝ) ^ r) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hpos : 0 < (r.factorial : ℝ) / (r : ℝ) ^ r := div_pos hfac (pow_pos hr_pos r)
  calc (r.factorial : ℝ) / (r : ℝ) ^ r
      = 1 * ((r.factorial : ℝ) / (r : ℝ) ^ r) := (one_mul _).symm
    _ < (54 / 25 : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) :=
          mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = 54 * (r.factorial : ℝ) / (25 * (r : ℝ) ^ r) := by ring

end Papers.arxiv_2112_14943
