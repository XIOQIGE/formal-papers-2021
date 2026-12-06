module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu,
"The nonexistence of expansive actions on Suslinian continua by groups of subexponential growth",
arXiv:2104.06156 (v1), https://arxiv.org/abs/2104.06156. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Topological.ExpansiveAction
public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.Topology.Connected.Suslinian

/-!
# Definitions and Upstream Recalls for `arXiv:2104.06156v1`

This module defines Kato's open-collar closure condition
(`Papers.arxiv_2104_06156.IsCollarClosed`) and provides 1-to-1 theorem recalls inside
`namespace Papers.arxiv_2104_06156` for every cited preliminary and appendix result in Sections 2,
3, and 4 of Bingbing Liang, Enhui Shi, Zhiwen Xie, and Hui Xu, *"The nonexistence of expansive
actions on Suslinian continua by groups of subexponential growth"* (`arXiv:2104.06156v1`).
-/

public section

namespace Papers.arxiv_2104_06156

open Filter Function Set TopologicalSpace Topology
open scoped Pointwise

universe u

/-! ### 1. Kato's Open-Collar Closure Condition $(\Xi_\alpha)$ -/

/-- Kato's open-collar closure condition on a family `M : Set (TopologicalSpace.Subcontinuum X)`:
for every nontrivial `C ∈ M` and open sets `U, V ⊆ X` with `closure V ⊆ U` such that `C` meets
both `V` and `(closure U)ᶜ`, `M` contains a subcontinuum `D ⊆ C ∩ closure U` meeting both
`closure V` and `frontier U`. -/
@[expose] def IsCollarClosed {X : Type*} [TopologicalSpace X] (M : Set (Subcontinuum X)) : Prop :=
  ∀ ⦃C : Subcontinuum X⦄, C ∈ M → (C : Set X).Nontrivial →
    ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → closure V ⊆ U →
      ((C : Set X) ∩ V).Nonempty → ((C : Set X) \ closure U).Nonempty →
      ∃ D ∈ M, ((D : Set X) ∩ closure V).Nonempty ∧
        (D : Set X) ⊆ (C : Set X) ∩ closure U ∧ ((D : Set X) ∩ frontier U).Nonempty

theorem isCollarClosed_def {X : Type*} [TopologicalSpace X] (M : Set (Subcontinuum X)) :
    IsCollarClosed M =
      (∀ ⦃C : Subcontinuum X⦄, C ∈ M → (C : Set X).Nontrivial →
        ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → closure V ⊆ U →
          ((C : Set X) ∩ V).Nonempty → ((C : Set X) \ closure U).Nonempty →
          ∃ D ∈ M, ((D : Set X) ∩ closure V).Nonempty ∧
            (D : Set X) ⊆ (C : Set X) ∩ closure U ∧ ((D : Set X) ∩ frontier U).Nonempty) :=
  rfl

@[simp, grind =]
theorem isCollarClosed_iff {X : Type*} [TopologicalSpace X] {M : Set (Subcontinuum X)} :
    IsCollarClosed M ↔
      ∀ ⦃C : Subcontinuum X⦄, C ∈ M → (C : Set X).Nontrivial →
        ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → closure V ⊆ U →
          ((C : Set X) ∩ V).Nonempty → ((C : Set X) \ closure U).Nonempty →
          ∃ D ∈ M, ((D : Set X) ∩ closure V).Nonempty ∧
            (D : Set X) ⊆ (C : Set X) ∩ closure U ∧ ((D : Set X) ∩ frontier U).Nonempty :=
  Iff.rfl

/-! ### 2. Section 2 Preliminaries: Meyerovitch–Tsukamoto, Kato, and Nadler -/

/-- **Proposition 2.1 (Meyerovitch–Tsukamoto, [MT, Lemma 4.4])** (`MulAction` form):
every continuous expansive action of a finitely generated group `G` on a compact metric space `X`
admits a topologically compatible metric `D` and base `α > 1` with uniform finite-ball expansion
above scale `α ^ (-n)`. -/
theorem exists_compatible_metricSpace_of_isExpansive
    {G X : Type*} [Group G] [m₀ : MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (hexp : MulAction.IsExpansive G X) :
    ∃ (α : ℝ) (mD : MetricSpace X), 1 < α ∧
      mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧
          1 / (4 * α) ≤ @dist X mD.toDist (g • x) (g • y) :=
  MulAction.exists_compatible_metricSpace_of_isExpansive hS hexp

/-- **Proposition 2.1 (Meyerovitch–Tsukamoto, [MT, Lemma 4.4])**
(`Homeomorph.IsExpansiveAction` form). -/
theorem exists_compatible_metricSpace_of_isExpansiveAction
    {G X : Type*} [Group G] [m₀ : MetricSpace X] [CompactSpace X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {φ : G →* (X ≃ₜ X)} (hexp : Homeomorph.IsExpansiveAction φ) :
    ∃ (α : ℝ) (mD : MetricSpace X), 1 < α ∧
      mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧
          1 / (4 * α) ≤ @dist X mD.toDist (φ g x) (φ g y) :=
  Homeomorph.exists_compatible_metricSpace_of_isExpansiveAction hS hexp

/-- **Theorem 2.2 (Kato's characterization of Suslinian continua, [Kato, Theorem 3.4])**: a
compact metric space `X` is Suslinian if and only if `Subcontinuum.katoSeq X α = ∅` for some
countable ordinal `α < Ordinal.omega 1`. -/
theorem isSuslinian_iff_exists_lt_omega_one_katoSeq_eq_empty
    {X : Type u} [MetricSpace X] [CompactSpace X] :
    IsSuslinian X ↔ ∃ α : Ordinal.{u}, α < Ordinal.omega 1 ∧ Subcontinuum.katoSeq X α = ∅ :=
  TopologicalSpace.isSuslinian_iff_exists_lt_omega_one_katoSeq_eq_empty

/-- **Proposition 2.3 (compactness part)**: every transfinite Kato iterate
`Subcontinuum.katoSeq X α` is compact in the Vietoris/Hausdorff topology on `Subcontinuum X`. -/
theorem isCompact_katoSeq {X : Type u} [MetricSpace X] [CompactSpace X] (α : Ordinal.{u}) :
    IsCompact (Subcontinuum.katoSeq X α) :=
  Subcontinuum.isCompact_katoSeq α

/-- **Proposition 2.3 ($G$-invariance part)**: every transfinite Kato iterate
`Subcontinuum.katoSeq X α` is invariant under the induced continuous action of `G` on
`Subcontinuum X`. -/
theorem smul_katoSeq {G : Type*} {X : Type u} [Group G] [MetricSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (α : Ordinal.{u}) :
    g • Subcontinuum.katoSeq X α = Subcontinuum.katoSeq X α :=
  Subcontinuum.smul_katoSeq g α

/-- **Lemma 2.4 (Nadler's Boundary Bumping Theorem, [Nadler, Theorem 5.4])**: if `U` is a proper
open subset of a continuum `X` and `x ∈ closure U`, then the connected component of `x` in
`closure U` meets `frontier U`. -/
theorem exists_mem_frontier_connectedComponentIn_closure
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {U : Set X} (hU : IsOpen U) (hU_univ : U ≠ Set.univ) {x : X} (hx : x ∈ closure U) :
    (connectedComponentIn (closure U) x ∩ frontier U).Nonempty :=
  TopologicalSpace.exists_mem_frontier_connectedComponentIn_closure hU hU_univ hx

/-- **Lemma 2.5 (lower box dimension bound)**: every nontrivial continuum `A` in a metric space has
lower box dimension at least `1`. -/
theorem one_le_lowerBoxDim_of_isContinuum_nontrivial
    {X : Type*} [MetricSpace X] {A : Set X} (hA : IsContinuum A) (hnt : A.Nontrivial) :
    1 ≤ Metric.lowerBoxDim A :=
  Metric.one_le_lowerBoxDim_of_isContinuum_nontrivial hA hnt

/-- **Lemma 2.5 (uniform-scale subcontinua)**: for any nondegenerate continuum `X`, there exists
`ε₀ > 0` such that for every `ε ∈ (0, ε₀)` there are more than `1 / √ε` pairwise-disjoint
subcontinua of diameter at least `ε / 3`. -/
theorem exists_pairwiseDisjoint_subcontinua_diam_ge
    {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X] :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ 𝒜 : Finset (Subcontinuum X),
        1 / Real.sqrt ε < (𝒜.card : ℝ) ∧
        (𝒜 : Set (Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)) ∧
        ∀ K ∈ 𝒜, ε / 3 ≤ Metric.diam (K : Set X) :=
  Metric.exists_pairwiseDisjoint_subcontinua_diam_ge

/-! ### 3. Section 3 Preliminary Lemmas (Kato's Clustering & Boundary Lemmas) -/

/-- **Lemma 3.1 (Kato's clustering lemma, [Kato, Lemma 2.1])**: in any compact pseudometric
space `Y`, for every `ε > 0` and `k > 0`, there exists `n ≥ k` such that every `n`-tuple of points
in `Y` has a `k`-element strictly monotone subsequence inside an open `ε`-ball. -/
theorem exists_strictMono_ball_clustering
    {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y] {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, k ≤ n ∧ ∀ y : Fin n → Y,
      ∃ (y₀ : Y) (φ : Fin k → Fin n), StrictMono φ ∧ ∀ j : Fin k, dist y₀ (y (φ j)) < ε :=
  Metric.exists_strictMono_ball_clustering hε hk

/-- **Lemma 3.2 (Kato's open-collar subcontinuum lemma, [Kato, Lemma 2.2])**: if `U, V` are
open subsets of a Hausdorff space `X` with `closure V ⊆ U` and a subcontinuum `A` meets both `V`
and `(closure U)ᶜ`, then there exists a nontrivial subcontinuum `B ⊆ A ∩ closure U` meeting both
`V` and `frontier U`. -/
theorem exists_subcontinuum_inter_frontier
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {U V : Set X} (hU : IsOpen U) (hVU : closure V ⊆ U) (A : Subcontinuum X)
    (hAV : ((A : Set X) ∩ V).Nonempty) (hAU : ((A : Set X) \ closure U).Nonempty) :
    ∃ B : Subcontinuum X, (B : Set X).Nontrivial ∧ (B : Set X) ⊆ (A : Set X) ∩ closure U ∧
      ((B : Set X) ∩ V).Nonempty ∧ ((B : Set X) ∩ frontier U).Nonempty :=
  Subcontinuum.exists_subcontinuum_inter_frontier hU hVU A hAV hAU

/-! ### 4. Section 4 Appendix: Separation Premetric and Frink's Metrization Lemma -/

/-- **Lemma 4.1**: uniform finite-word-ball separation for expansive actions on compact metric
spaces. -/
theorem exists_wordLength_le_dist_ge_of_isExpansiveWith
    {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : MulAction.IsExpansiveWith G (X := X) c) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ ⦃x y : X⦄, ε ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • x) (g • y) :=
  MulAction.exists_wordLength_le_dist_ge_of_isExpansiveWith hS hexp hε

/-- **Lemma 4.2(1)**: symmetry of `MulAction.separationPremetric`. -/
theorem separationPremetric_comm
    {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Finset G) (c α : ℝ) (x y : X) :
    MulAction.separationPremetric S c α x y = MulAction.separationPremetric S c α y x :=
  MulAction.separationPremetric_comm S c α x y

/-- **Lemma 4.2(2a)**: nonnegativity of `MulAction.separationPremetric`. -/
theorem separationPremetric_nonneg
    {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Finset G) (c : ℝ) {α : ℝ} (hα : 0 ≤ α) (x y : X) :
    0 ≤ MulAction.separationPremetric S c α x y :=
  MulAction.separationPremetric_nonneg S c hα x y

/-- **Lemma 4.2(2b)**: `MulAction.separationPremetric S c α x y = 0 ↔ x = y`. -/
theorem separationPremetric_eq_zero_iff
    {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]
    (S : Finset G) (c : ℝ) {α : ℝ} (hα : 0 < α) (x y : X) :
    MulAction.separationPremetric S c α x y = 0 ↔ x = y :=
  MulAction.separationPremetric_eq_zero_iff S c hα x y

/-- **Lemma 4.2(3)**: $2$-quasi-ultrametric inequality `ρ x z ≤ 2 * max (ρ x y) (ρ y z)`. -/
theorem separationPremetric_quasiUltrametric
    {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : MulAction.IsExpansiveWith G (X := X) c) {l : ℕ}
    (hl : ∀ ⦃x y : X⦄, c / 2 ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ l ∧ c ≤ dist (g • x) (g • y))
    {α : ℝ} (hα : 1 < α) (hαl : α ^ l < 2) (x y z : X) :
    MulAction.separationPremetric S c α x z ≤
      2 * max (MulAction.separationPremetric S c α x y)
        (MulAction.separationPremetric S c α y z) :=
  MulAction.separationPremetric_quasiUltrametric hS hexp hl hα hαl x y z

/-- **Lemma 4.2(4)**: sequential upper semicontinuity
`limsup_{k → ∞} ρ(x_k, y_k) ≤ ρ(x, y)`. -/
theorem limsup_separationPremetric_le
    {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : MulAction.IsExpansiveWith G (X := X) c) {α : ℝ} (hα : 1 < α)
    {xk yk : ℕ → X} {x y : X} (hx : Tendsto xk atTop (𝓝 x)) (hy : Tendsto yk atTop (𝓝 y)) :
    limsup (fun k ↦ MulAction.separationPremetric S c α (xk k) (yk k)) atTop ≤
      MulAction.separationPremetric S c α x y :=
  MulAction.limsup_separationPremetric_le hS hexp hα hx hy

/-- **Lemma 4.2(5)**: open $\rho$-balls form a topological basis of `X`. -/
theorem isTopologicalBasis_separationPremetric
    {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : MulAction.IsExpansiveWith G (X := X) c) {α : ℝ} (hα : 1 < α) :
    IsTopologicalBasis
      {B : Set X | ∃ (x : X) (r : ℝ),
        0 < r ∧ B = {y : X | MulAction.separationPremetric S c α x y < r}} :=
  MulAction.isTopologicalBasis_separationPremetric hS hexp hα

/-- **Lemma 4.3 (Frink's metrization lemma, [Frink, pp. 134–135; MT, Theorem 4.1])**: any
$2$-quasi-ultrametric `ρ` admits a metric `D` satisfying `(1 / 4) * ρ x y ≤ D x y ≤ ρ x y`. -/
theorem exists_dist_quarter_le_and_le_of_quasiUltrametric
    {X : Type*} {ρ : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hcomm : ∀ x y, ρ x y = ρ y x)
    (hzero : ∀ x y, ρ x y = 0 ↔ x = y)
    (hquasi : ∀ x y z, ρ x z ≤ 2 * max (ρ x y) (ρ y z)) :
    ∃ D : X → X → ℝ,
      (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x) ∧
      (∀ x y z, D x z ≤ D x y + D y z) ∧
      (∀ x y, D x y = 0 ↔ x = y) ∧
      ∀ x y, (1 / 4 : ℝ) * ρ x y ≤ D x y ∧ D x y ≤ ρ x y :=
  Metric.exists_dist_quarter_le_and_le_of_quasiUltrametric hnonneg hcomm hzero hquasi

end Papers.arxiv_2104_06156
