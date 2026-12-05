module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Valid
   inferential models for prediction in supervised learning problems", arXiv:2112.10234v2,
   https://arxiv.org/abs/2112.10234, DOI: https://doi.org/10.1016/j.ijar.2022.08.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Randomization
public import PaperLib.Statistics.InferentialModel.Efficiency
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Symmetric Nonconformity Scores and Exchangeable Rank Calibration

This module formalizes symmetric nonconformity measures, permutation-equivariant score vectors,
ascending competition ranks, discrete uniform grid calibration of prefix predictive random sets,
and supervised regression and nearest-neighbor classification nonconformity scores following Cella
and Martin (`arXiv:2112.10234v2`, Sections 5.2, 6.1, 6.2, and 7.1):

1. **Symmetric nonconformity scores and exchangeable coordinate equivariance**: invariance of a
   leave-one-out score $\Psi$ under permutations of its training vector
   (`IsSymmetricNonconformity`), the full-sample score transformation `nonconformityVec`,
   permutation equivariance `IsSymmetricNonconformity.nonconformityVec_comp_perm`, finite-prefix
   `IsExchangeable` bridged from `TauCeti.Probability.FullyExchangeable`
   (`isExchangeable_prefix_of_fullyExchangeable`), and preservation of exchangeability under
   measurable permutation-equivariant and symmetric nonconformity maps
   (`IsExchangeable.map_equivariant`, `IsExchangeable.nonconformityVec`).
2. **Ascending competition rank, upper score counts, and exchangeable rank laws**: `Nat.card`-based
   ascending competition rank `ascendingRank` and upper score count `geScoreCount`, computable
   `Finset.filter` bridges, permutation and order-isomorphism invariance, linear-order partition
   identities, `Tuple.sort` rank bounds and injective exactness, tie-free exact uniform rank law on
   `unifRankMeasure`, and tie-tolerant first-order stochastic dominance together with exact
   finite-sample conformal tail bounds.
3. **Discrete uniform grid and prefix random set calibration**: the discrete uniform grid measure
   `discreteUnifGrid` on $\{k / m \mid 1 \le k \le m\}$ and its exact floor cumulative distribution
   formula, stochastic-dominance lower-tail validity via
   `StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid`, the nested prefix random set
   `prefixRandomSet`, exact hitting-probability calibration, and the conformal transducer contour
   identity.
4. **Supervised regression and nearest-neighbor classification scores**: the absolute regression
   residual score `regResidualScore` attaining minimal rank $1$ and maximal upper count $n + 1$ at
   the fitted response, and the $1$-nearest-neighbor extended-real score `nnNonconformityScore`
   together with its birational unit-interval order-isomorphic real representation
   `nnNonconformityScoreReal`, Shafer–Vovk $0 / 0 = 0$ and $a / 0 = \top$ conventions, rank
   equivalence, and joint Borel measurability.

## Main declarations

- `IsSymmetricNonconformity`, `nonconformityVec`,
  `IsSymmetricNonconformity.nonconformityVec_comp_perm`: leave-one-out symmetry and full-sample
  permutation equivariance.
- `isExchangeable_prefix_of_fullyExchangeable`, `IsExchangeable.map_equivariant`,
  `IsExchangeable.nonconformityVec`: finite-prefix bridge from
  `TauCeti.Probability.FullyExchangeable` to `IsExchangeable`, and equivariant nonconformity
  preservation.
- `ascendingRank`, `geScoreCount`, `ascendingRank_add_geScoreCount`, `ascendingRank_sort_le`,
  `ascendingRank_sort_eq_of_injective`: ascending competition rank, upper score counts,
  linear-order partition, and `Tuple.sort` rank bounds.
- `unifRankMeasure`, `measurableSet_lt_real_prod`, `measurableSet_lt_ennreal_prod`,
  `IsExchangeable.map_ascendingRank_eq_unifRankMeasure`,
  `IsExchangeable.stochasticallyLe_map_ascendingRank`,
  `IsExchangeable.measureReal_geScoreCount_div_le_floor_div`,
  `IsExchangeable.measureReal_geScoreCount_div_le`: tie-free uniform rank law, tie-tolerant
  stochastic dominance, and finite-sample conformal p-value tail bounds.
- `discreteUnifGrid`, `discreteUnifGrid_real_Iic`,
  `StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid`, `prefixRandomSet`,
  `isNestedFamily_range_prefixRandomSet`, `map_prefixRandomSet_contour_unifRankMeasure`,
  `unifRankMeasure_real_ascendingRank_mem_prefixRandomSet`,
  `IsExchangeable.map_geScoreCount_div_eq_discreteUnifGrid`,
  `IsExchangeable.stochasticallyLe_discreteUnifGrid_map_geScoreCount_div`: discrete uniform grid
  calibration and conformal transducer representation.
- `regResidualScore`, `nnSameDist`, `nnDiffDist`, `nnNonconformityScore`,
  `nnNonconformityScoreReal`, `nnNonconformityScoreReal_mem_Icc`: concrete regression residual and
  $1$-nearest-neighbor classification nonconformity scores.

## Source correspondence

- `\eqref{eq:prs.valid}` — `discreteUnifGrid`, `discreteUnifGrid_real_Iic`,
  `discreteUnifGrid_real_Iic_le`, `StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid`,
  `map_prefixRandomSet_contour_unifRankMeasure`
- `\eqref{eq:nonconform}` — `IsSymmetricNonconformity`, `nonconformityVec`,
  `IsSymmetricNonconformity.nonconformityVec_comp_perm`, `IsExchangeable`,
  `isExchangeable_prefix_of_fullyExchangeable`, `IsExchangeable.map_equivariant`,
  `IsExchangeable.nonconformityVec`
- `\eqref{eq:nonconform_reg}` — `regResidualScore`, `isSymmetricNonconformity_regResidualScore`,
  `measurable_regResidualScore`, `ascendingRank_nonconformityVec_regResidualScore_self`,
  `geScoreCount_nonconformityVec_regResidualScore_self`
- `\eqref{eq:astepCPrank}` — `ascendingRank`, `unifRankMeasure`,
  `IsExchangeable.map_ascendingRank_eq_unifRankMeasure`,
  `IsExchangeable.stochasticallyLe_map_ascendingRank`
- `\eqref{eq:S}` — `prefixRandomSet`, `isNestedFamily_range_prefixRandomSet`,
  `unifRankMeasure_real_mem_prefixRandomSet`
- `\eqref{eq:contourfunc}` — `geScoreCount`, `ascendingRank_add_geScoreCount`,
  `unifRankMeasure_real_ascendingRank_mem_prefixRandomSet`,
  `IsExchangeable.measureReal_geScoreCount_div_le_floor_div`,
  `IsExchangeable.measureReal_geScoreCount_div_le`
- `\eqref{eq:nonconform_class}` — `nnSameDist`, `nnDiffDist`, `nnNonconformityScore`,
  `nnNonconformityScoreReal`, `isSymmetricNonconformity_nnNonconformityScore`,
  `isSymmetricNonconformity_nnNonconformityScoreReal`, `ascendingRank_nnNonconformityScoreReal`,
  `geScoreCount_nnNonconformityScoreReal`, `measurable_nnNonconformityScore`,
  `measurable_nnNonconformityScoreReal`
-/

@[expose] public section

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2112_10234

section SymmetricNonconformity

/-- A leave-one-out nonconformity score $\Psi : \mathcal{Z}^n \to \mathcal{Z} \to \alpha$ is
symmetric if it is invariant under all coordinate permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ of its first argument. -/
def IsSymmetricNonconformity {𝒵 α : Type*} {n : ℕ} (Ψ : (Fin n → 𝒵) → 𝒵 → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒵) (w : 𝒵), Ψ (v ∘ σ) w = Ψ v w

/-- Definitional unfolding of `ProbabilityTheory.IsSymmetricNonconformity`. -/
lemma isSymmetricNonconformity_def {𝒵 α : Type*} {n : ℕ} (Ψ : (Fin n → 𝒵) → 𝒵 → α) :
    IsSymmetricNonconformity Ψ =
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒵) (w : 𝒵), Ψ (v ∘ σ) w = Ψ v w := rfl

/-- Permutation-invariance characterization of `ProbabilityTheory.IsSymmetricNonconformity`. -/
@[simp, grind =]
lemma isSymmetricNonconformity_iff {𝒵 α : Type*} {n : ℕ} {Ψ : (Fin n → 𝒵) → 𝒵 → α} :
    IsSymmetricNonconformity Ψ ↔
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒵) (w : 𝒵), Ψ (v ∘ σ) w = Ψ v w := Iff.rfl

/-- Applying a symmetric nonconformity score after permuting its training tuple leaves the value
unchanged. -/
lemma IsSymmetricNonconformity.comp_perm {𝒵 α : Type*} {n : ℕ} {Ψ : (Fin n → 𝒵) → 𝒵 → α}
    (hΨ : IsSymmetricNonconformity Ψ) (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒵) (w : 𝒵) :
    Ψ (v ∘ σ) w = Ψ v w :=
  hΨ σ v w

/-- Full-sample nonconformity score vector $T_i(z) = \Psi(z_{-i}, z_i)$ associated with a
leave-one-out score $\Psi$ on an $(n + 1)$-tuple $z : \mathrm{Fin}(n + 1) \to \mathcal{Z}$. -/
def nonconformityVec {𝒵 α : Type*} {n : ℕ} (Ψ : (Fin n → 𝒵) → 𝒵 → α)
    (z : Fin (n + 1) → 𝒵) : Fin (n + 1) → α :=
  fun i ↦ Ψ (i.removeNth z) (z i)

/-- Definitional unfolding of `ProbabilityTheory.nonconformityVec`. -/
lemma nonconformityVec_def {𝒵 α : Type*} {n : ℕ} (Ψ : (Fin n → 𝒵) → 𝒵 → α)
    (z : Fin (n + 1) → 𝒵) :
    nonconformityVec Ψ z = fun i ↦ Ψ (i.removeNth z) (z i) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.nonconformityVec`. -/
@[simp, grind =]
lemma nonconformityVec_apply {𝒵 α : Type*} {n : ℕ} (Ψ : (Fin n → 𝒵) → 𝒵 → α)
    (z : Fin (n + 1) → 𝒵) (i : Fin (n + 1)) :
    nonconformityVec Ψ z i = Ψ (i.removeNth z) (z i) := rfl

/-- Evaluating `ProbabilityTheory.nonconformityVec` at the last index of `Fin.snoc v w` recovers
$\Psi(v, w)$. -/
theorem nonconformityVec_snoc_last {𝒵 α : Type*} {n : ℕ} (Ψ : (Fin n → 𝒵) → 𝒵 → α)
    (v : Fin n → 𝒵) (w : 𝒵) :
    nonconformityVec Ψ (Fin.snoc v w) (Fin.last n) = Ψ v w := by
  simp [nonconformityVec_apply]

/-- Permutation equivariance of `ProbabilityTheory.nonconformityVec`: if $\Psi$ is symmetric in its
first argument, then permuting the input $(n + 1)$-tuple by $\pi$ permutes the output score vector
by $\pi$. -/
theorem IsSymmetricNonconformity.nonconformityVec_comp_perm {𝒵 α : Type*} {n : ℕ}
    {Ψ : (Fin n → 𝒵) → 𝒵 → α} (hΨ : IsSymmetricNonconformity Ψ)
    (z : Fin (n + 1) → 𝒵) (π : Equiv.Perm (Fin (n + 1))) :
    nonconformityVec Ψ (z ∘ π) = nonconformityVec Ψ z ∘ π := by
  ext i
  simp only [Function.comp_apply, nonconformityVec_apply]
  let e : {x : Fin (n + 1) // x ≠ i} ≃ {x : Fin (n + 1) // x ≠ π i} :=
    π.subtypeEquiv fun _ ↦ π.injective.ne_iff.symm
  let σ : Equiv.Perm (Fin n) :=
    (finSuccAboveEquiv i).trans (e.trans (finSuccAboveEquiv (π i)).symm)
  have hremove : ((π i).removeNth z) ∘ σ = i.removeNth (z ∘ π) := by
    ext j
    have hsub : finSuccAboveEquiv (π i) (σ j) = e (finSuccAboveEquiv i j) := by
      simp [σ]
    have hval : (π i).succAbove (σ j) = π (i.succAbove j) :=
      congr_arg Subtype.val hsub
    simp [Fin.removeNth_apply, hval]
  rw [← hremove, hΨ.comp_perm]

end SymmetricNonconformity

section ExchangeableTuples

open MeasureTheory

/-- Joint measurability of $\Psi : \mathcal{Z}^n \times \mathcal{Z} \to \alpha$ implies
measurability of the full-sample transformation `nonconformityVec`. -/
theorem measurable_nonconformityVec {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α]
    {n : ℕ} {Ψ : (Fin n → 𝒵) → 𝒵 → α} (hΨ : Measurable (Function.uncurry Ψ)) :
    Measurable (nonconformityVec Ψ) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hpair : Measurable (fun z : Fin (n + 1) → 𝒵 ↦ (i.removeNth z, z i)) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)).prodMk (measurable_pi_apply i)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, nonconformityVec_apply] using
    hΨ.comp hpair

/-- On canonical path space $\mathbb{N} \to \beta$, full exchangeability
`TauCeti.Probability.FullyExchangeable` implies `ProbabilityTheory.IsExchangeable` for the
initial prefix map $\omega \mapsto (i \in \mathrm{Fin}\,m \mapsto \omega(i))$. -/
theorem isExchangeable_prefix_of_fullyExchangeable {β : Type*} [MeasurableSpace β]
    {P : Measure (ℕ → β)} (hExch : TauCeti.Probability.FullyExchangeable P (fun k ω ↦ ω k))
    (m : ℕ) :
    IsExchangeable (fun (ω : ℕ → β) (i : Fin m) ↦ ω i.val) P :=
  (isExchangeable_iff_fullyExchangeable.mpr hExch).comp_embedding
    (AEMeasurable.of_eval fun k ↦ (measurable_pi_apply k).aemeasurable) ⟨Fin.val, Fin.val_injective⟩

/-- Post-composing an exchangeable measurable coordinate family with a measurable
permutation-equivariant map preserves `ProbabilityTheory.IsExchangeable`. -/
theorem IsExchangeable.map_equivariant {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {V : Ω → ι → α} {P : Measure Ω}
    (hV : IsExchangeable V P) (hV_meas : Measurable V)
    {F : (ι → α) → ι → β} (hF_meas : Measurable F)
    (hF_equiv : ∀ (σ : Equiv.Perm ι) (x : ι → α), F (x ∘ σ) = F x ∘ σ) :
    IsExchangeable (fun ω ↦ F (V ω)) P := by
  intro σ
  have hcomp : (fun ω j ↦ F (V ω) (σ j)) = F ∘ (fun ω j ↦ V ω (σ j)) := by
    ext ω i
    exact (congr_fun (hF_equiv σ (V ω)) i).symm
  rw [hcomp, ← Measure.map_map hF_meas (measurable_comp_perm hV_meas σ), hV σ,
    Measure.map_map hF_meas hV_meas]
  rfl

/-- Exchangeability of $Z : \Omega \to \mathrm{Fin}(n + 1) \to \mathcal{Z}$ is preserved under
`ProbabilityTheory.nonconformityVec` whenever $\Psi$ is symmetric and jointly measurable. -/
theorem IsExchangeable.nonconformityVec {Ω 𝒵 α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [MeasurableSpace α] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒵} {P : Measure Ω} {Ψ : (Fin n → 𝒵) → 𝒵 → α}
    (hZ : IsExchangeable Z P) (hZ_meas : Measurable Z)
    (hΨ : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ)) :
    IsExchangeable (fun ω ↦ nonconformityVec Ψ (Z ω)) P :=
  IsExchangeable.map_equivariant hZ hZ_meas (measurable_nonconformityVec hΨ_meas)
    fun σ x ↦ hΨ.nonconformityVec_comp_perm x σ

end ExchangeableTuples

section RankAndCounts

/-- Ascending competition rank $r_j(t) = 1 + |\{i \in \mathrm{Fin}(n + 1) \mid t_i < t_j\}|$ of
coordinate $j$ in an $(n + 1)$-tuple $t$. -/
noncomputable def ascendingRank {α : Type*} [LT α] {n : ℕ} (t : Fin (n + 1) → α)
    (j : Fin (n + 1)) : ℕ :=
  1 + Nat.card {i : Fin (n + 1) // t i < t j}

/-- Upper score count $|\{i \in \mathrm{Fin}(n + 1) \mid t_j \le t_i\}|$ of coordinates at least as
large as $t_j$ in an $(n + 1)$-tuple $t$. -/
noncomputable def geScoreCount {α : Type*} [LE α] {n : ℕ} (t : Fin (n + 1) → α)
    (j : Fin (n + 1)) : ℕ :=
  Nat.card {i : Fin (n + 1) // t j ≤ t i}

/-- Definitional unfolding of `ProbabilityTheory.ascendingRank`. -/
lemma ascendingRank_def {α : Type*} [LT α] {n : ℕ} (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    ascendingRank t j = 1 + Nat.card {i : Fin (n + 1) // t i < t j} := rfl

/-- Definitional unfolding of `ProbabilityTheory.geScoreCount`. -/
lemma geScoreCount_def {α : Type*} [LE α] {n : ℕ} (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    geScoreCount t j = Nat.card {i : Fin (n + 1) // t j ≤ t i} := rfl

/-- Computable `Finset.filter` representation of `ProbabilityTheory.ascendingRank` when `<` is
decidable. -/
theorem ascendingRank_eq_one_add_card_filter {α : Type*} [LT α] [DecidableLT α] {n : ℕ}
    (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    ascendingRank t j = 1 + (Finset.univ.filter fun i : Fin (n + 1) ↦ t i < t j).card := by
  rw [ascendingRank_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Computable `Finset.filter` representation of `ProbabilityTheory.geScoreCount` when `≤` is
decidable. -/
theorem geScoreCount_eq_card_filter {α : Type*} [LE α] [DecidableLE α] {n : ℕ}
    (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    geScoreCount t j = (Finset.univ.filter fun i : Fin (n + 1) ↦ t j ≤ t i).card := by
  rw [geScoreCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Permutation equivariance of `ProbabilityTheory.ascendingRank`. -/
@[simp, grind =]
theorem ascendingRank_comp_perm {α : Type*} [LT α] {n : ℕ} (t : Fin (n + 1) → α)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ascendingRank (t ∘ σ) j = ascendingRank t (σ j) := by
  rw [ascendingRank_def, ascendingRank_def]
  congr 1
  exact Nat.card_congr (σ.subtypeEquiv fun _ ↦ Iff.rfl)

/-- Permutation equivariance of `ProbabilityTheory.geScoreCount`. -/
@[simp, grind =]
theorem geScoreCount_comp_perm {α : Type*} [LE α] {n : ℕ} (t : Fin (n + 1) → α)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    geScoreCount (t ∘ σ) j = geScoreCount t (σ j) := by
  rw [geScoreCount_def, geScoreCount_def]
  exact Nat.card_congr (σ.subtypeEquiv fun _ ↦ Iff.rfl)

/-- Order-isomorphism invariance of `ascendingRank`. -/
@[simp, grind =]
theorem orderIso_ascendingRank_comp {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {n : ℕ} (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    ascendingRank (e ∘ t) j = ascendingRank t j := by
  rw [ascendingRank_def, ascendingRank_def]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ e.lt_iff_lt)

/-- Order-isomorphism invariance of `geScoreCount`. -/
@[simp, grind =]
theorem orderIso_geScoreCount_comp {α β : Type*} [LE α] [LE β] (e : α ≃o β)
    {n : ℕ} (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    geScoreCount (e ∘ t) j = geScoreCount t j := by
  rw [geScoreCount_def, geScoreCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ e.le_iff_le)

/-- Every ascending competition rank is at least $1$. -/
theorem one_le_ascendingRank {α : Type*} [LT α] {n : ℕ} (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    1 ≤ ascendingRank t j :=
  Nat.le_add_right 1 _

/-- On any preorder, the ascending competition rank in an $(n + 1)$-tuple is at most $n + 1$. -/
theorem ascendingRank_le {α : Type*} [Preorder α] {n : ℕ} (t : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    ascendingRank t j ≤ n + 1 := by
  classical
  rw [ascendingRank_eq_one_add_card_filter]
  have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ t i < t j) ⊆ Finset.univ.erase j := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_erase.mpr ⟨fun hij ↦ lt_irrefl (t j) (hij ▸ hi), Finset.mem_univ i⟩
  have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ t i < t j).card ≤ n := by
    calc (Finset.univ.filter fun i : Fin (n + 1) ↦ t i < t j).card
        ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
      _ = n := by simp
  omega

/-- On any preorder, the upper score count is at least $1$ since $t_j \le t_j$. -/
theorem one_le_geScoreCount {α : Type*} [Preorder α] {n : ℕ} (t : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    1 ≤ geScoreCount t j := by
  classical
  rw [geScoreCount_eq_card_filter]
  exact Finset.card_pos.mpr ⟨j, by simp⟩

/-- The upper score count in an $(n + 1)$-tuple is at most $n + 1$. -/
theorem geScoreCount_le {α : Type*} [LE α] {n : ℕ} (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    geScoreCount t j ≤ n + 1 := by
  classical
  rw [geScoreCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (n + 1))

/-- On any preorder, `ProbabilityTheory.ascendingRank` belongs to `Finset.Icc 1 (n + 1)`. -/
theorem ascendingRank_mem_Icc {α : Type*} [Preorder α] {n : ℕ} (t : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    ascendingRank t j ∈ Finset.Icc 1 (n + 1) :=
  Finset.mem_Icc.mpr ⟨one_le_ascendingRank t j, ascendingRank_le t j⟩

/-- On a linear order, the ascending rank and upper score count partition the $n + 1$ indices up to
the unit shift: $r_j(t) + |\{i \mid t_j \le t_i\}| = n + 2$. -/
theorem ascendingRank_add_geScoreCount {α : Type*} [LinearOrder α] {n : ℕ}
    (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    ascendingRank t j + geScoreCount t j = n + 2 := by
  classical
  rw [ascendingRank_eq_one_add_card_filter, geScoreCount_eq_card_filter]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i ↦ t i < t j)
  simp only [not_lt, Finset.card_fin] at hpart
  omega

/-- On a linear order, the upper score count equals $n + 2 - r_j(t)$. -/
theorem geScoreCount_eq_sub_ascendingRank {α : Type*} [LinearOrder α] {n : ℕ}
    (t : Fin (n + 1) → α) (j : Fin (n + 1)) :
    geScoreCount t j = n + 2 - ascendingRank t j := by
  have h := ascendingRank_add_geScoreCount t j
  omega

/-- Along the sorting permutation `Tuple.sort t`, the ascending competition rank at sorted position
$m \in \mathrm{Fin}(n + 1)$ satisfies $r_{\mathrm{sort}(t)(m)}(t) \le m + 1$ even when $t$ has
ties. -/
theorem ascendingRank_sort_le {α : Type*} [LinearOrder α] {n : ℕ} (t : Fin (n + 1) → α)
    (m : Fin (n + 1)) :
    ascendingRank t (Tuple.sort t m) ≤ m.val + 1 := by
  classical
  rw [← ascendingRank_comp_perm t (Tuple.sort t) m, ascendingRank_eq_one_add_card_filter]
  have hmono : Monotone (t ∘ Tuple.sort t) := Tuple.monotone_sort t
  have hsub : (Finset.univ.filter fun k : Fin (n + 1) ↦ (t ∘ Tuple.sort t) k <
      (t ∘ Tuple.sort t) m) ⊆ Finset.Iio m := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun hmk ↦ not_lt_of_ge (hmono hmk) hk)
  have hcard : (Finset.univ.filter fun k : Fin (n + 1) ↦ (t ∘ Tuple.sort t) k <
      (t ∘ Tuple.sort t) m).card ≤ m.val :=
    (Finset.card_le_card hsub).trans_eq (Fin.card_Iio m)
  omega

/-- Along the sorting permutation `Tuple.sort t`, the upper score count at sorted position
$m \in \mathrm{Fin}(n + 1)$ is at least $n + 1 - m$. -/
theorem le_geScoreCount_sort {α : Type*} [LinearOrder α] {n : ℕ} (t : Fin (n + 1) → α)
    (m : Fin (n + 1)) :
    n + 1 - m.val ≤ geScoreCount t (Tuple.sort t m) := by
  have hpart := ascendingRank_add_geScoreCount t (Tuple.sort t m)
  have hle := ascendingRank_sort_le t m
  omega

/-- When $t : \mathrm{Fin}(n + 1) \to \alpha$ has no ties (`Function.Injective t`), the ascending
competition rank at sorted position $m$ equals $m + 1$. -/
theorem ascendingRank_sort_eq_of_injective {α : Type*} [LinearOrder α] {n : ℕ}
    {t : Fin (n + 1) → α} (ht : Function.Injective t) (m : Fin (n + 1)) :
    ascendingRank t (Tuple.sort t m) = m.val + 1 := by
  classical
  rw [← ascendingRank_comp_perm t (Tuple.sort t) m, ascendingRank_eq_one_add_card_filter]
  have hstrict : StrictMono (t ∘ Tuple.sort t) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
  have heq : (Finset.univ.filter fun k : Fin (n + 1) ↦ (t ∘ Tuple.sort t) k <
      (t ∘ Tuple.sort t) m) = Finset.Iio m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact hstrict.lt_iff_lt
  rw [heq, Fin.card_Iio]
  omega

end RankAndCounts

section ProbabilisticRankLaws

open MeasureTheory Set
open scoped ENNReal

/-- Discrete uniform probability law on the integer rank set
$\{1, \dots, m\} \subseteq \mathbb{N}$. -/
noncomputable def unifRankMeasure (m : ℕ) : Measure ℕ :=
  uniformOn (Finset.Icc 1 m : Set ℕ)

/-- Definitional unfolding of `ProbabilityTheory.unifRankMeasure`. -/
lemma unifRankMeasure_def (m : ℕ) :
    unifRankMeasure m = uniformOn (Finset.Icc 1 m : Set ℕ) := rfl

/-- For $1 \le m$, `ProbabilityTheory.unifRankMeasure m` is a probability measure on
$\mathbb{N}$. -/
theorem isProbabilityMeasure_unifRankMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (unifRankMeasure m) :=
  isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (Finset.nonempty_Icc.mpr hm))

private lemma uniformOn_finset_apply {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (S : Finset Ω) (B : Set Ω) :
    uniformOn (S : Set Ω) B =
      ((by classical exact (S.filter (· ∈ B)).card : ℕ) : ℝ≥0∞) / S.card := by
  classical
  let T : Finset Ω := S.filter (· ∈ B)
  have hinter : (S : Set Ω) ∩ B = (S : Set Ω) ∩ (T : Set Ω) := by
    ext x
    simp [T]
  have hST : S ∩ T = T := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [← uniformOn_inter_self S.finite_toSet, hinter, uniformOn_inter_self S.finite_toSet,
    uniformOn_apply_finset, hST]

private lemma unifRankMeasure_apply (m : ℕ) (B : Set ℕ) :
    unifRankMeasure m B =
      ((by classical exact ((Finset.Icc 1 m).filter (· ∈ B)).card : ℕ) : ℝ≥0∞) / m := by
  rw [unifRankMeasure_def, uniformOn_finset_apply]
  simp [Nat.card_Icc]

private lemma card_fin_filter_val_add_one_eq_card_Icc (m : ℕ) (B : Set ℕ) :
    (by classical exact (Finset.univ.filter fun k : Fin m ↦ k.val + 1 ∈ B).card) =
      (by classical exact ((Finset.Icc 1 m).filter (· ∈ B)).card) := by
  classical
  refine Finset.card_bij (fun (k : Fin m) _ ↦ k.val + 1)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega)) (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    refine ⟨⟨r - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr1 : r - 1 + 1 = r := by omega
      rw [hr1]
      exact hr.2
    · dsimp only
      omega

/-- The strict-order relation $\{(x, y) \in \mathbb{R}^2 \mid x < y\}$ is Borel measurable. -/
@[measurability]
theorem measurableSet_lt_real_prod : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
  (isOpen_lt continuous_fst continuous_snd).measurableSet

/-- The strict-order relation $\{(x, y) \in [0, \infty]^2 \mid x < y\}$ is Borel measurable. -/
@[measurability]
theorem measurableSet_lt_ennreal_prod : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ | p.1 < p.2} :=
  (isOpen_lt continuous_fst continuous_snd).measurableSet

/-- Pairwise strict-comparison measurability on $\beta \times \beta$ implies measurability of
`ProbabilityTheory.ascendingRank` on $\beta^{n + 1}$. -/
theorem measurable_ascendingRank {β : Type*} [MeasurableSpace β] [LinearOrder β]
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) {n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun t : Fin (n + 1) → β ↦ ascendingRank t j) := by
  classical
  have hfun : (fun t : Fin (n + 1) → β ↦ ascendingRank t j) =
      fun t ↦ 1 + ∑ i : Fin (n + 1),
        ({s : Fin (n + 1) → β | s i < s j}).indicator (fun _ ↦ 1) t := by
    ext t
    rw [ascendingRank_eq_one_add_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : t i < t j <;> simp [h]
  rw [hfun]
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hpair : Measurable (fun s : Fin (n + 1) → β ↦ (s i, s j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact measurable_const.indicator (hOrd.preimage hpair)

/-- Pairwise strict-comparison measurability on $\beta \times \beta$ implies measurability of
`ProbabilityTheory.geScoreCount` on $\beta^{n + 1}$. -/
theorem measurable_geScoreCount {β : Type*} [MeasurableSpace β] [LinearOrder β]
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) {n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun t : Fin (n + 1) → β ↦ geScoreCount t j) := by
  have hfun : (fun t : Fin (n + 1) → β ↦ geScoreCount t j) =
      (fun r : ℕ ↦ n + 2 - r) ∘ (fun t : Fin (n + 1) → β ↦ ascendingRank t j) := by
    ext t
    exact geScoreCount_eq_sub_ascendingRank t j
  rw [hfun]
  exact (measurable_of_countable _).comp (measurable_ascendingRank hOrd j)

private lemma mul_measure_ascendingRank_mem {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [LinearOrder β] {n : ℕ} {T : Ω → Fin (n + 1) → β} {P : Measure Ω}
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) (B : Set ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | ascendingRank (T ω) (Fin.last n) ∈ B} =
      ∫⁻ ω, (∑ m : Fin (n + 1),
        B.indicator (1 : ℕ → ℝ≥0∞) (ascendingRank (T ω) (Tuple.sort (T ω) m))) ∂P := by
  have hMeasRank : ∀ i : Fin (n + 1), Measurable (fun ω ↦ ascendingRank (T ω) i) :=
    fun i ↦ (measurable_ascendingRank hOrd i).comp hT
  have hEqProb : ∀ i : Fin (n + 1),
      P {ω | ascendingRank (T ω) i ∈ B} = P {ω | ascendingRank (T ω) (Fin.last n) ∈ B} := by
    intro i
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
    have hE : MeasurableSet {t : Fin (n + 1) → β | ascendingRank t (Fin.last n) ∈ B} :=
      (MeasurableSet.of_discrete (s := B)).preimage (measurable_ascendingRank hOrd (Fin.last n))
    have hmap := hExch.measure_preimage_comp_perm hT.aemeasurable τ hE
    have hpre : {ω | (fun j ↦ T ω (τ j)) ∈ {t | ascendingRank t (Fin.last n) ∈ B}} =
        {ω | ascendingRank (T ω) i ∈ B} := by
      ext ω
      change ascendingRank (T ω ∘ τ) (Fin.last n) ∈ B ↔ ascendingRank (T ω) i ∈ B
      simp [τ, ascendingRank_comp_perm, Equiv.swap_apply_right]
    rwa [hpre] at hmap
  have hSumProb :
      ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | ascendingRank (T ω) (Fin.last n) ∈ B} =
        ∑ i : Fin (n + 1), P {ω | ascendingRank (T ω) i ∈ B} := by
    simp [hEqProb]
  rw [hSumProb]
  have hSetMeas : ∀ i : Fin (n + 1), MeasurableSet {ω' | ascendingRank (T ω') i ∈ B} :=
    fun i ↦ (MeasurableSet.of_discrete (s := B)).preimage (hMeasRank i)
  have hInd : ∀ i : Fin (n + 1),
      P {ω | ascendingRank (T ω) i ∈ B} =
        ∫⁻ ω, ({ω' | ascendingRank (T ω') i ∈ B}).indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
    fun i ↦ (lintegral_indicator_one (hSetMeas i)).symm
  simp_rw [hInd]
  rw [← lintegral_finsetSum Finset.univ fun i _ ↦ measurable_one.indicator (hSetMeas i)]
  refine lintegral_congr fun ω ↦ ?_
  have hpt : ∀ i : Fin (n + 1),
      ({ω' | ascendingRank (T ω') i ∈ B}).indicator (1 : Ω → ℝ≥0∞) ω =
        B.indicator (1 : ℕ → ℝ≥0∞) (ascendingRank (T ω) i) := fun i ↦ by
    by_cases h : ascendingRank (T ω) i ∈ B <;> simp [h]
  simp_rw [hpt]
  exact (Equiv.sum_comp (Tuple.sort (T ω))
    (fun i ↦ B.indicator (1 : ℕ → ℝ≥0∞) (ascendingRank (T ω) i))).symm

/-- Tie-free exact uniform rank law: if $T : \Omega \to \mathrm{Fin}(n + 1) \to \beta$ is an
exchangeable measurable tuple on a probability space $(\Omega, P)$ whose coordinates are almost
surely pairwise distinct, then the ascending rank $r_{n + 1}(T)$ has exact law
`ProbabilityTheory.unifRankMeasure (n + 1)`. -/
theorem IsExchangeable.map_ascendingRank_eq_unifRankMeasure {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {T : Ω → Fin (n + 1) → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    (hInj : ∀ᵐ ω ∂P, Function.Injective (T ω)) :
    P.map (fun ω ↦ ascendingRank (T ω) (Fin.last n)) = unifRankMeasure (n + 1) := by
  have hMeas : Measurable (fun ω ↦ ascendingRank (T ω) (Fin.last n)) :=
    (measurable_ascendingRank hOrd (Fin.last n)).comp hT
  refine Measure.ext fun B _ ↦ ?_
  rw [Measure.map_apply hMeas (MeasurableSet.of_discrete (s := B)), unifRankMeasure_apply]
  have hmul := mul_measure_ascendingRank_mem hExch hT hOrd B
  have hae : (fun ω ↦ ∑ m : Fin (n + 1),
      B.indicator (1 : ℕ → ℝ≥0∞) (ascendingRank (T ω) (Tuple.sort (T ω) m))) =ᵐ[P]
      fun _ ↦ ((by classical exact ((Finset.Icc 1 (n + 1)).filter (· ∈ B)).card : ℕ) : ℝ≥0∞) := by
    filter_upwards [hInj] with ω hω
    classical
    simp_rw [ascendingRank_sort_eq_of_injective hω]
    rw [← card_fin_filter_val_add_one_eq_card_Icc, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val + 1 ∈ B <;> simp [hm]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one] at hmul
  have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnetop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  rw [ENNReal.eq_div_iff hne0 hnetop]
  exact hmul

/-- Tie-tolerant stochastic dominance of the ascending competition rank: for any exchangeable
measurable tuple $T : \Omega \to \mathrm{Fin}(n + 1) \to \beta$ on a probability space
$(\Omega, P)$ (allowing arbitrary ties), the real-cast ascending rank $r_{n + 1}(T)$ is
stochastically dominated by the real-cast discrete uniform law on $\{1, \dots, n + 1\}$. -/
theorem IsExchangeable.stochasticallyLe_map_ascendingRank {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {T : Ω → Fin (n + 1) → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    StochasticallyLe
      (P.map (fun ω ↦ (ascendingRank (T ω) (Fin.last n) : ℝ)))
      ((unifRankMeasure (n + 1)).map (Nat.cast : ℕ → ℝ)) := by
  rw [stochasticallyLe_iff]
  intro z
  have hMeasRank : Measurable (fun ω ↦ ascendingRank (T ω) (Fin.last n)) :=
    (measurable_ascendingRank hOrd (Fin.last n)).comp hT
  have hMeasCast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hMeasRealRank : Measurable (fun ω ↦ (ascendingRank (T ω) (Fin.last n) : ℝ)) :=
    hMeasCast.comp hMeasRank
  let B : Set ℕ := {k : ℕ | z ≤ (k : ℝ)}
  rw [Measure.map_apply hMeasRealRank measurableSet_Ici,
    Measure.map_apply hMeasCast measurableSet_Ici]
  change P {ω | ascendingRank (T ω) (Fin.last n) ∈ B} ≤ unifRankMeasure (n + 1) B
  rw [unifRankMeasure_apply]
  let c : ℕ := by classical exact ((Finset.Icc 1 (n + 1)).filter (· ∈ B)).card
  change P {ω | ascendingRank (T ω) (Fin.last n) ∈ B} ≤ (c : ℝ≥0∞) / (n + 1 : ℕ)
  have hmul := mul_measure_ascendingRank_mem hExch hT hOrd B
  have hbound : ∀ ω, (∑ m : Fin (n + 1),
      B.indicator (1 : ℕ → ℝ≥0∞) (ascendingRank (T ω) (Tuple.sort (T ω) m))) ≤ (c : ℝ≥0∞) := by
    intro ω
    classical
    have hle_sum : (∑ m : Fin (n + 1),
        B.indicator (1 : ℕ → ℝ≥0∞) (ascendingRank (T ω) (Tuple.sort (T ω) m))) ≤
        ∑ m : Fin (n + 1), B.indicator (1 : ℕ → ℝ≥0∞) (m.val + 1) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hm : ascendingRank (T ω) (Tuple.sort (T ω) m) ∈ B
      · have hm' : m.val + 1 ∈ B := by
          have hsort : (ascendingRank (T ω) (Tuple.sort (T ω) m) : ℝ) ≤ (m.val + 1 : ℕ) := by
            exact_mod_cast ascendingRank_sort_le (T ω) m
          exact hm.trans hsort
        simp [hm, hm']
      · simp [hm]
    refine hle_sum.trans_eq ?_
    have hc : c = ((Finset.Icc 1 (n + 1)).filter (· ∈ B)).card := by
      dsimp only [c]
    rw [hc, ← card_fin_filter_val_add_one_eq_card_Icc, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val + 1 ∈ B <;> simp [hm]
  have hint : ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | ascendingRank (T ω) (Fin.last n) ∈ B} ≤ (c : ℝ≥0∞) := by
    rw [hmul]
    exact (lintegral_mono hbound).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnetop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
  exact hint

/-- Exact finite-sample conformal p-value tail bound (with ties allowed): for any exchangeable
measurable tuple $T : \Omega \to \mathrm{Fin}(n + 1) \to \beta$ on a probability space
$(\Omega, P)$ and every threshold $\alpha \in [0, 1]$,
$P_{\mathbb{R}}\{\omega \mid \mathrm{geScoreCount}(T(\omega), n + 1) / (n + 1) \le \alpha\}
\le \lfloor (n + 1)\alpha \rfloor / (n + 1)$. -/
theorem IsExchangeable.measureReal_geScoreCount_div_le_floor_div {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {T : Ω → Fin (n + 1) → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    P.real {ω | (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1) ≤ α} ≤
      (⌊(n + 1 : ℝ) * α⌋₊ : ℝ) / (n + 1) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let k : ℕ := ⌊(n + 1 : ℝ) * α⌋₊
  have hk_le : k ≤ n + 1 := by
    have hmul_le : (n + 1 : ℝ) * α ≤ ((n + 1 : ℕ) : ℝ) := by
      calc (n + 1 : ℝ) * α ≤ (n + 1 : ℝ) * 1 := by gcongr; exact hα.2
        _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    exact Nat.floor_le_of_le hmul_le
  have hEvent : {ω | (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1) ≤ α} =
      {ω | (n + 2 - k : ℝ) ≤ (ascendingRank (T ω) (Fin.last n) : ℝ)} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [div_le_iff₀ hn_pos, mul_comm α (n + 1 : ℝ),
      ← Nat.le_floor_iff (mul_nonneg (by positivity) hα.1),
      geScoreCount_eq_sub_ascendingRank (T ω) (Fin.last n)]
    have hr_le : ascendingRank (T ω) (Fin.last n) ≤ n + 1 := ascendingRank_le (T ω) (Fin.last n)
    constructor <;> intro h
    · have hnat : n + 2 - k ≤ ascendingRank (T ω) (Fin.last n) := by omega
      have hcast : ((n + 2 - k : ℕ) : ℝ) ≤ (ascendingRank (T ω) (Fin.last n) : ℝ) := by
        exact_mod_cast hnat
      have hsub : (n + 2 - k : ℝ) = ((n + 2 - k : ℕ) : ℝ) := by
        have hk2 : k ≤ n + 2 := by omega
        rw [Nat.cast_sub hk2]
        push_cast
        ring
      rwa [hsub]
    · have hsub : (n + 2 - k : ℝ) = ((n + 2 - k : ℕ) : ℝ) := by
        have hk2 : k ≤ n + 2 := by omega
        rw [Nat.cast_sub hk2]
        push_cast
        ring
      rw [hsub] at h
      have hnat : n + 2 - k ≤ ascendingRank (T ω) (Fin.last n) := by exact_mod_cast h
      omega
  have hStoch := IsExchangeable.stochasticallyLe_map_ascendingRank hExch hT hOrd (n + 2 - k : ℝ)
  have hMeasRank : Measurable (fun ω ↦ (ascendingRank (T ω) (Fin.last n) : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_ascendingRank hOrd (Fin.last n)).comp hT)
  have hMeasCast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  rw [Measure.map_apply hMeasRank measurableSet_Ici,
    Measure.map_apply hMeasCast measurableSet_Ici] at hStoch
  have hUnif : unifRankMeasure (n + 1) ((Nat.cast : ℕ → ℝ) ⁻¹' Ici (n + 2 - k : ℝ)) =
      (k : ℝ≥0∞) / (n + 1 : ℕ) := by
    rw [unifRankMeasure_apply]
    congr 1
    classical
    have hfilt : ((Finset.Icc 1 (n + 1)).filter
        (· ∈ (Nat.cast : ℕ → ℝ) ⁻¹' Ici (n + 2 - k : ℝ))) = Finset.Icc (n + 2 - k) (n + 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_preimage, mem_Ici]
      have hk2 : k ≤ n + 2 := by omega
      have hsub : (n + 2 - k : ℝ) = ((n + 2 - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk2]; push_cast; ring
      rw [hsub, Nat.cast_le]
      omega
    rw [hfilt, Nat.card_Icc]
    have hcard : n + 1 + 1 - (n + 2 - k) = k := by omega
    rw [hcard]
  rw [hEvent, measureReal_def]
  have hle_enn : P {ω | (n + 2 - k : ℝ) ≤ (ascendingRank (T ω) (Fin.last n) : ℝ)} ≤
      (k : ℝ≥0∞) / (n + 1 : ℕ) := hUnif ▸ hStoch
  have hnetop : ((k : ℝ≥0∞) / (n + 1 : ℕ)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top k) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  calc (P {ω | (n + 2 - k : ℝ) ≤ (ascendingRank (T ω) (Fin.last n) : ℝ)}).toReal
      ≤ ((k : ℝ≥0∞) / (n + 1 : ℕ)).toReal := ENNReal.toReal_mono hnetop hle_enn
    _ = (k : ℝ) / (n + 1) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_add,
          Nat.cast_one]

/-- Tie-tolerant conformal p-value validity bound: for any exchangeable measurable tuple
$T : \Omega \to \mathrm{Fin}(n + 1) \to \beta$ on a probability space $(\Omega, P)$ and every
$\alpha \in [0, 1]$,
$P_{\mathbb{R}}\{\omega \mid \mathrm{geScoreCount}(T(\omega), n + 1) / (n + 1) \le \alpha\}
\le \alpha$. -/
theorem IsExchangeable.measureReal_geScoreCount_div_le {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {T : Ω → Fin (n + 1) → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    P.real {ω | (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1) ≤ α} ≤ α := by
  refine (IsExchangeable.measureReal_geScoreCount_div_le_floor_div hExch hT hOrd hα).trans ?_
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hn_pos, mul_comm α (n + 1 : ℝ)]
  exact Nat.floor_le (mul_nonneg (by positivity) hα.1)

end ProbabilisticRankLaws

section DiscreteGridAndPrefixRandomSet

open MeasureTheory Set
open scoped ENNReal

/-- Discrete uniform probability measure on the $m$-point grid
$\{k / m \mid k \in \{1, \dots, m\}\} \subseteq \mathbb{R}$. -/
noncomputable def discreteUnifGrid (m : ℕ) : Measure ℝ :=
  uniformOn ((Finset.Icc 1 m).image (fun k : ℕ ↦ (k : ℝ) / m) : Set ℝ)

/-- Definitional unfolding of `ProbabilityTheory.discreteUnifGrid`. -/
lemma discreteUnifGrid_def (m : ℕ) :
    discreteUnifGrid m =
      uniformOn ((Finset.Icc 1 m).image (fun k : ℕ ↦ (k : ℝ) / m) : Set ℝ) := rfl

/-- For $1 \le m$, `ProbabilityTheory.discreteUnifGrid m` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_discreteUnifGrid {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (discreteUnifGrid m) :=
  isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr ((Finset.nonempty_Icc.mpr hm).image _))

private lemma map_uniformOn_finset_of_injOn {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSingletonClass Ω₁] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (S : Finset Ω₁) {g : Ω₁ → Ω₂} (hg_meas : Measurable g) (hg_inj : InjOn g (S : Set Ω₁)) :
    (uniformOn (S : Set Ω₁)).map g =
      uniformOn ((by classical exact S.image g : Finset Ω₂) : Set Ω₂) := by
  classical
  ext B hB
  rw [Measure.map_apply hg_meas hB, uniformOn_finset_apply, uniformOn_finset_apply,
    Finset.card_image_of_injOn hg_inj, Finset.filter_image]
  have hinj_sub : InjOn g (S.filter (fun x ↦ g x ∈ B) : Set Ω₁) :=
    hg_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  rw [Finset.card_image_of_injOn hinj_sub]
  rfl

/-- Pushing `ProbabilityTheory.unifRankMeasure m` forward along $k \mapsto k / m$ yields
`ProbabilityTheory.discreteUnifGrid m` whenever $1 \le m$. -/
theorem map_div_unifRankMeasure {m : ℕ} (hm : 1 ≤ m) :
    (unifRankMeasure m).map (fun k : ℕ ↦ (k : ℝ) / m) = discreteUnifGrid m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj : InjOn (fun k : ℕ ↦ (k : ℝ) / m) (Finset.Icc 1 m : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.cast_injective ((div_left_inj₀ hm0).mp hab)
  simpa [unifRankMeasure_def, discreteUnifGrid_def] using
    map_uniformOn_finset_of_injOn (Finset.Icc 1 m) (measurable_of_countable _) hinj

/-- Exact cumulative distribution formula for `ProbabilityTheory.discreteUnifGrid m` on $[0, 1]$:
for $1 \le m$ and $\alpha \in [0, 1]$,
$(\mathrm{discreteUnifGrid}\,m)_{\mathbb{R}}((-\infty, \alpha]) = \lfloor m \alpha \rfloor / m$. -/
theorem discreteUnifGrid_real_Iic {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (discreteUnifGrid m).real (Iic α) = (⌊(m : ℝ) * α⌋₊ : ℝ) / m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← map_div_unifRankMeasure hm,
    map_measureReal_apply (measurable_of_countable _) measurableSet_Iic,
    measureReal_def, unifRankMeasure_apply]
  have hfloor_le : ⌊(m : ℝ) * α⌋₊ ≤ m := by
    refine Nat.floor_le_of_le ?_
    calc (m : ℝ) * α ≤ (m : ℝ) * 1 := by gcongr; exact hα.2
      _ = (m : ℝ) := mul_one _
  have hfilt : (by classical exact
      (Finset.Icc 1 m).filter (· ∈ (fun k : ℕ ↦ (k : ℝ) / m) ⁻¹' Iic α)) =
      Finset.Icc 1 ⌊(m : ℝ) * α⌋₊ := by
    classical
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_preimage, mem_Iic]
    rw [div_le_iff₀ hm_pos, mul_comm α (m : ℝ),
      ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg m) hα.1)]
    omega
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- For $1 \le m$ and $\alpha \in [0, 1]$, the lower-tail probability of
`ProbabilityTheory.discreteUnifGrid m` at $\alpha$ is at most $\alpha$. -/
theorem discreteUnifGrid_real_Iic_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (discreteUnifGrid m).real (Iic α) ≤ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [discreteUnifGrid_real_Iic hm hα, div_le_iff₀ hm_pos, mul_comm α (m : ℝ)]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hα.1)

/-- Any real probability measure $\mu$ that stochastically dominates
`ProbabilityTheory.discreteUnifGrid m` ($1 \le m$) satisfies the uniform lower-tail validity bound
$\mu_{\mathbb{R}}((-\infty, \alpha]) \le \alpha$ for all $\alpha \in [0, 1]$. -/
theorem StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : StochasticallyLe (discreteUnifGrid m) μ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    μ.real (Iic α) ≤ α := by
  have : IsProbabilityMeasure (discreteUnifGrid m) := isProbabilityMeasure_discreteUnifGrid hm
  have hcdf := h.cdf_le α
  rw [cdf_eq_real, cdf_eq_real] at hcdf
  exact hcdf.trans (discreteUnifGrid_real_Iic_le hm hα)

/-- The canonical prefix random set $\mathcal{U}(u') = \{1, \dots, u'\} \subseteq \mathbb{N}$ used
in the discrete P-step targeting an integer rank in $\{1, \dots, n + 1\}$. -/
def prefixRandomSet (u' : ℕ) : Set ℕ :=
  Icc 1 u'

/-- Definitional unfolding of `ProbabilityTheory.prefixRandomSet`. -/
lemma prefixRandomSet_def (u' : ℕ) :
    prefixRandomSet u' = Icc 1 u' := rfl

/-- Membership characterization for `ProbabilityTheory.prefixRandomSet`. -/
@[simp, grind =]
lemma mem_prefixRandomSet_iff {u u' : ℕ} :
    u ∈ prefixRandomSet u' ↔ 1 ≤ u ∧ u ≤ u' := Iff.rfl

/-- The family of all prefix random sets $\{\mathcal{U}(u') \mid u' \in \mathbb{N}\}$ is nested
(`ProbabilityTheory.IsNestedFamily`). -/
theorem isNestedFamily_range_prefixRandomSet :
    IsNestedFamily (range prefixRandomSet) := by
  rw [isNestedFamily_iff]
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
  exact (le_total u₁ u₂).imp Icc_subset_Icc_right Icc_subset_Icc_right

/-- P-step hitting probability of `ProbabilityTheory.prefixRandomSet` under
`ProbabilityTheory.unifRankMeasure (n + 1)`: for $u \in \{1, \dots, n + 1\}$,
$R_n(\{u' \mid u \in \mathcal{U}(u')\}) = (n + 2 - u) / (n + 1)$. -/
theorem unifRankMeasure_real_mem_prefixRandomSet {n u : ℕ} (hu : u ∈ Finset.Icc 1 (n + 1)) :
    (unifRankMeasure (n + 1)).real {u' : ℕ | u ∈ prefixRandomSet u'} =
      ((n + 2 - u : ℕ) : ℝ) / (n + 1) := by
  obtain ⟨hu1, hun⟩ := Finset.mem_Icc.mp hu
  rw [measureReal_def, unifRankMeasure_apply]
  have hfilt : (by classical exact
      (Finset.Icc 1 (n + 1)).filter (· ∈ {u' : ℕ | u ∈ prefixRandomSet u'})) =
      Finset.Icc u (n + 1) := by
    classical
    ext u'
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_ofPred_eq, mem_prefixRandomSet_iff]
    omega
  have hcard : n + 1 + 1 - u = n + 2 - u := rfl
  rw [hfilt, Nat.card_Icc, hcard, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]

/-- Exact P-step calibration of `ProbabilityTheory.prefixRandomSet`: when $U$ is distributed
according to `ProbabilityTheory.unifRankMeasure (n + 1)`, its hitting contour
$f(U) = R_n(\{u' \mid U \in \mathcal{U}(u')\})$ has exact law
`ProbabilityTheory.discreteUnifGrid (n + 1)`. -/
theorem map_prefixRandomSet_contour_unifRankMeasure (n : ℕ) :
    (unifRankMeasure (n + 1)).map
      (fun u ↦ (unifRankMeasure (n + 1)).real {u' : ℕ | u ∈ prefixRandomSet u'}) =
      discreteUnifGrid (n + 1) := by
  let f : ℕ → ℝ := fun u ↦ (unifRankMeasure (n + 1)).real {u' : ℕ | u ∈ prefixRandomSet u'}
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hinj : InjOn f (Finset.Icc 1 (n + 1) : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hfu
    simp only [Finset.coe_Icc, mem_Icc] at hu₁ hu₂
    have heq : ((n + 2 - u₁ : ℕ) : ℝ) / (n + 1) = ((n + 2 - u₂ : ℕ) : ℝ) / (n + 1) := by
      change (unifRankMeasure (n + 1)).real {u' : ℕ | u₁ ∈ prefixRandomSet u'} =
        (unifRankMeasure (n + 1)).real {u' : ℕ | u₂ ∈ prefixRandomSet u'} at hfu
      rwa [unifRankMeasure_real_mem_prefixRandomSet (Finset.mem_Icc.mpr hu₁),
        unifRankMeasure_real_mem_prefixRandomSet (Finset.mem_Icc.mpr hu₂)] at hfu
    have hnat : n + 2 - u₁ = n + 2 - u₂ :=
      Nat.cast_injective ((div_left_inj₀ hn0).mp heq)
    omega
  have himg : (by classical exact (Finset.Icc 1 (n + 1)).image f) =
      (Finset.Icc 1 (n + 1)).image (fun k : ℕ ↦ (k : ℝ) / (n + 1 : ℕ)) := by
    classical
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨u, ⟨hu1, hun⟩, rfl⟩
      refine ⟨n + 2 - u, ⟨by omega, by omega⟩, ?_⟩
      simpa [f, Nat.cast_add, Nat.cast_one] using
        (unifRankMeasure_real_mem_prefixRandomSet (Finset.mem_Icc.mpr ⟨hu1, hun⟩)).symm
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      refine ⟨n + 2 - k, ⟨by omega, by omega⟩, ?_⟩
      have hsub : n + 2 - (n + 2 - k) = k := by omega
      have hval := unifRankMeasure_real_mem_prefixRandomSet (n := n) (u := n + 2 - k)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa [f, hsub, Nat.cast_add, Nat.cast_one] using hval
  change (uniformOn (Finset.Icc 1 (n + 1) : Set ℕ)).map f = discreteUnifGrid (n + 1)
  rw [discreteUnifGrid_def,
    map_uniformOn_finset_of_injOn (Finset.Icc 1 (n + 1)) (measurable_of_countable f) hinj, himg]

/-- Conformal transducer contour identity: for any linear order $\alpha$ and any $(n + 1)$-tuple
$t : \mathrm{Fin}(n + 1) \to \alpha$, the probability under `unifRankMeasure (n + 1)` that the
prefix random set contains $r_{n + 1}(t)$ equals the empirical upper score proportion
$|\{i \mid t_{n + 1} \le t_i\}| / (n + 1)$. -/
theorem unifRankMeasure_real_ascendingRank_mem_prefixRandomSet {α : Type*} [LinearOrder α]
    {n : ℕ} (t : Fin (n + 1) → α) :
    (unifRankMeasure (n + 1)).real
      {u' : ℕ | ascendingRank t (Fin.last n) ∈ prefixRandomSet u'} =
      (geScoreCount t (Fin.last n) : ℝ) / (n + 1) := by
  rw [unifRankMeasure_real_mem_prefixRandomSet (ascendingRank_mem_Icc t (Fin.last n)),
    geScoreCount_eq_sub_ascendingRank t (Fin.last n)]

/-- Tie-free exact conformal p-value grid law: if $T : \Omega \to \mathrm{Fin}(n + 1) \to \beta$
is exchangeable and measurable on a probability space $(\Omega, P)$ with almost surely distinct
coordinates, then the conformal p-value $\mathrm{geScoreCount}(T(\omega), n + 1) / (n + 1)$ has
exact distribution `ProbabilityTheory.discreteUnifGrid (n + 1)`. -/
theorem IsExchangeable.map_geScoreCount_div_eq_discreteUnifGrid {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {T : Ω → Fin (n + 1) → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    (hInj : ∀ᵐ ω ∂P, Function.Injective (T ω)) :
    P.map (fun ω ↦ (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1)) =
      discreteUnifGrid (n + 1) := by
  let g : ℕ → ℝ := fun u ↦ (unifRankMeasure (n + 1)).real {u' : ℕ | u ∈ prefixRandomSet u'}
  have hcomp : (fun ω ↦ (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1)) =
      g ∘ (fun ω ↦ ascendingRank (T ω) (Fin.last n)) := by
    ext ω
    exact (unifRankMeasure_real_ascendingRank_mem_prefixRandomSet (T ω)).symm
  have hMeasRank : Measurable (fun ω ↦ ascendingRank (T ω) (Fin.last n)) :=
    (measurable_ascendingRank hOrd (Fin.last n)).comp hT
  rw [hcomp, ← Measure.map_map (measurable_of_countable g) hMeasRank,
    IsExchangeable.map_ascendingRank_eq_unifRankMeasure hExch hT hOrd hInj]
  exact map_prefixRandomSet_contour_unifRankMeasure n

/-- Tie-tolerant stochastic dominance of the conformal p-value over the discrete uniform grid: for
any exchangeable measurable tuple $T : \Omega \to \mathrm{Fin}(n + 1) \to \beta$ on a probability
space $(\Omega, P)$, `ProbabilityTheory.discreteUnifGrid (n + 1)` is stochastically dominated by
the law of $\mathrm{geScoreCount}(T(\omega), n + 1) / (n + 1)$. -/
theorem IsExchangeable.stochasticallyLe_discreteUnifGrid_map_geScoreCount_div {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {T : Ω → Fin (n + 1) → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hExch : IsExchangeable T P) (hT : Measurable T)
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    StochasticallyLe
      (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1))) := by
  have : IsProbabilityMeasure (discreteUnifGrid (n + 1)) :=
    isProbabilityMeasure_discreteUnifGrid (Nat.le_add_left 1 n)
  have hMeasPval : Measurable (fun ω ↦ (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1)) :=
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ) / (n + 1))).comp
      ((measurable_geScoreCount hOrd (Fin.last n)).comp hT))
  rw [stochasticallyLe_iff_cdf_le]
  intro z
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hMeasPval measurableSet_Iic]
  by_cases hz0 : z < 0
  · have hempty : ((fun ω ↦ (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1)) ⁻¹' Iic z) = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hpos : (0 : ℝ) < (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1) := by
        have h1 : (1 : ℝ) ≤ (geScoreCount (T ω) (Fin.last n) : ℝ) := by
          exact_mod_cast one_le_geScoreCount (T ω) (Fin.last n)
        exact div_pos (by linarith) (by positivity)
      exact hz0.trans hpos
    rw [hempty, measureReal_empty]
    exact measureReal_nonneg
  · by_cases hz1 : 1 < z
    · have huniv : (discreteUnifGrid (n + 1)).real (Iic z) = 1 := by
        rw [measureReal_def, discreteUnifGrid_def]
        have hsub : (((Finset.Icc 1 (n + 1)).image
            (fun k : ℕ ↦ (k : ℝ) / (n + 1 : ℕ)) : Finset ℝ) : Set ℝ) ⊆ Iic z := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_image] at hx
          rcases hx with ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk
          rw [mem_Iic]
          have hle1 : (k : ℝ) / (n + 1 : ℕ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast hk.2
          exact hle1.trans hz1.le
        rw [uniformOn_eq_one_of (Finset.finite_toSet _)
          (Finset.coe_nonempty.mpr ((Finset.nonempty_Icc.mpr (Nat.le_add_left 1 n)).image _))
          hsub, ENNReal.toReal_one]
      rw [huniv]
      exact measureReal_le_one
    · have hzIcc : z ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt hz0, le_of_not_gt hz1⟩
      rw [discreteUnifGrid_real_Iic (Nat.le_add_left 1 n) hzIcc]
      change P.real {ω | (geScoreCount (T ω) (Fin.last n) : ℝ) / (n + 1) ≤ z} ≤
        (⌊((n + 1 : ℕ) : ℝ) * z⌋₊ : ℝ) / (n + 1 : ℕ)
      simpa only [Nat.cast_add, Nat.cast_one] using
        IsExchangeable.measureReal_geScoreCount_div_le_floor_div hExch hT hOrd hzIcc

end DiscreteGridAndPrefixRandomSet

section SupervisedNonconformityScores

open MeasureTheory Set
open scoped ENNReal

/-- Regression absolute-residual nonconformity score
$\Psi(v, (x, y)) = |y - \hat{\mu}_v(x)|$ associated with a fitted regression estimator
$\hat{\mu} : (\mathrm{Fin}\,n \to \mathcal{X} \times \mathbb{R}) \to \mathcal{X} \to \mathbb{R}$. -/
def regResidualScore {𝒳 : Type*} {n : ℕ} (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (v : Fin n → 𝒳 × ℝ) (zx : 𝒳 × ℝ) : ℝ :=
  |zx.2 - μHat v zx.1|

/-- Definitional unfolding of `ProbabilityTheory.regResidualScore`. -/
lemma regResidualScore_def {𝒳 : Type*} {n : ℕ} (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (v : Fin n → 𝒳 × ℝ) (zx : 𝒳 × ℝ) :
    regResidualScore μHat v zx = |zx.2 - μHat v zx.1| := rfl

/-- Evaluation of `ProbabilityTheory.regResidualScore` on a covariate-response pair. -/
@[simp, grind =]
lemma regResidualScore_apply {𝒳 : Type*} {n : ℕ} (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (v : Fin n → 𝒳 × ℝ) (zx : 𝒳 × ℝ) :
    regResidualScore μHat v zx = |zx.2 - μHat v zx.1| := rfl

/-- The regression residual nonconformity score is nonnegative. -/
theorem regResidualScore_nonneg {𝒳 : Type*} {n : ℕ} (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (v : Fin n → 𝒳 × ℝ) (zx : 𝒳 × ℝ) :
    0 ≤ regResidualScore μHat v zx :=
  abs_nonneg _

/-- At the fitted response $y = \hat{\mu}_v(x)$, the regression residual score vanishes. -/
theorem regResidualScore_self {𝒳 : Type*} {n : ℕ} (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (v : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    regResidualScore μHat v (x, μHat v x) = 0 := by
  simp

/-- If the regression estimator $\hat{\mu}$ is symmetric in its training vector, then
`ProbabilityTheory.regResidualScore μHat` satisfies `ProbabilityTheory.IsSymmetricNonconformity`. -/
theorem isSymmetricNonconformity_regResidualScore {𝒳 : Type*} {n : ℕ}
    {μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ}
    (hμ : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒳 × ℝ) (x : 𝒳), μHat (v ∘ σ) x = μHat v x) :
    IsSymmetricNonconformity (regResidualScore μHat) := by
  intro σ v zx
  simp [hμ σ v zx.1]

/-- Joint measurability of $\hat{\mu}$ implies joint measurability of `regResidualScore μHat`. -/
theorem measurable_regResidualScore {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ} (hμ : Measurable (Function.uncurry μHat)) :
    Measurable (Function.uncurry (regResidualScore μHat)) := by
  have hy : Measurable (fun p : (Fin n → 𝒳 × ℝ) × (𝒳 × ℝ) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hfit : Measurable (fun p : (Fin n → 𝒳 × ℝ) × (𝒳 × ℝ) ↦ μHat p.1 p.2.1) :=
    hμ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact continuous_abs.measurable.comp (hy.sub hfit)

/-- Appending the fitted response $(x, \hat{\mu}_z(x))$ achieves minimal ascending competition rank
$1$ at the test index `Fin.last n`. -/
theorem ascendingRank_nonconformityVec_regResidualScore_self {𝒳 : Type*} {n : ℕ}
    (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) (z : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    ascendingRank
      (nonconformityVec (regResidualScore μHat) (Fin.snoc z (x, μHat z x))) (Fin.last n) = 1 := by
  classical
  rw [ascendingRank_eq_one_add_card_filter]
  have hempty : (Finset.univ.filter fun i : Fin (n + 1) ↦
      nonconformityVec (regResidualScore μHat) (Fin.snoc z (x, μHat z x)) i <
        nonconformityVec (regResidualScore μHat) (Fin.snoc z (x, μHat z x)) (Fin.last n)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    rw [nonconformityVec_snoc_last, regResidualScore_self]
    exact not_lt_of_ge (regResidualScore_nonneg μHat _ _)
  rw [hempty, Finset.card_empty, add_zero]

/-- Appending the fitted response $(x, \hat{\mu}_z(x))$ achieves maximal upper score count $n + 1$
at the test index `Fin.last n` (so the conformal plausibility contour attains $1$). -/
theorem geScoreCount_nonconformityVec_regResidualScore_self {𝒳 : Type*} {n : ℕ}
    (μHat : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) (z : Fin n → 𝒳 × ℝ) (x : 𝒳) :
    geScoreCount
      (nonconformityVec (regResidualScore μHat) (Fin.snoc z (x, μHat z x))) (Fin.last n) =
      n + 1 := by
  rw [geScoreCount_eq_sub_ascendingRank, ascendingRank_nonconformityVec_regResidualScore_self]
  omega

/-- Minimum extended distance from $(x, y)$ to same-class examples in $v$:
$\inf\{ \mathrm{edist}(v_j.1, x) \mid j \in \mathrm{Fin}\,n,\, v_j.2 = y \} \in [0, \infty]$. -/
noncomputable def nnSameDist {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) : ℝ≥0∞ :=
  ⨅ j ∈ {j : Fin n | (v j).2 = zx.2}, edist (v j).1 zx.1

/-- Minimum extended distance from $(x, y)$ to different-class examples in $v$:
$\inf\{ \mathrm{edist}(v_j.1, x) \mid j \in \mathrm{Fin}\,n,\, v_j.2 \ne y \} \in [0, \infty]$. -/
noncomputable def nnDiffDist {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) : ℝ≥0∞ :=
  ⨅ j ∈ {j : Fin n | (v j).2 ≠ zx.2}, edist (v j).1 zx.1

/-- Extended-real $1$-nearest-neighbor classification nonconformity score
$\mathrm{nnSameDist}(v, zx) / \mathrm{nnDiffDist}(v, zx) \in [0, \infty]$. -/
noncomputable def nnNonconformityScore {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) : ℝ≥0∞ :=
  nnSameDist v zx / nnDiffDist v zx

/-- Real-valued $[0, 1]$-bounded $1$-nearest-neighbor nonconformity score obtained from
`ProbabilityTheory.nnNonconformityScore` via the birational order isomorphism
`ENNReal.orderIsoUnitIntervalBirational`. -/
noncomputable def nnNonconformityScoreReal {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) : ℝ :=
  ENNReal.orderIsoUnitIntervalBirational (nnNonconformityScore v zx)

/-- Image-infimum characterization of `ProbabilityTheory.nnSameDist`. -/
lemma nnSameDist_def {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnSameDist v zx =
      sInf ((fun j : Fin n ↦ edist (v j).1 zx.1) '' {j : Fin n | (v j).2 = zx.2}) :=
  sInf_image.symm

/-- Image-infimum characterization of `ProbabilityTheory.nnDiffDist`. -/
lemma nnDiffDist_def {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnDiffDist v zx =
      sInf ((fun j : Fin n ↦ edist (v j).1 zx.1) '' {j : Fin n | (v j).2 ≠ zx.2}) :=
  sInf_image.symm

/-- Definitional unfolding of `ProbabilityTheory.nnNonconformityScore`. -/
lemma nnNonconformityScore_def {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnNonconformityScore v zx = nnSameDist v zx / nnDiffDist v zx := rfl

/-- Definitional unfolding of `ProbabilityTheory.nnNonconformityScoreReal`. -/
lemma nnNonconformityScoreReal_def {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnNonconformityScoreReal v zx =
      ENNReal.orderIsoUnitIntervalBirational (nnNonconformityScore v zx) := rfl

/-- Every `ProbabilityTheory.nnNonconformityScoreReal` value lies in $[0, 1]$. -/
theorem nnNonconformityScoreReal_mem_Icc {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnNonconformityScoreReal v zx ∈ Icc (0 : ℝ) 1 :=
  (ENNReal.orderIsoUnitIntervalBirational (nnNonconformityScore v zx)).2

/-- Computable `Finset.inf` representation of `ProbabilityTheory.nnSameDist` when label equality on
$\mathcal{Y}$ is decidable. -/
theorem nnSameDist_eq_finset_inf {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] [DecidableEq 𝒴] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnSameDist v zx =
      (Finset.univ.filter fun j : Fin n ↦ (v j).2 = zx.2).inf (fun j ↦ edist (v j).1 zx.1) := by
  rw [Finset.inf_eq_iInf, nnSameDist_def, sInf_image]
  refine iInf_congr fun j ↦ ?_
  simp

/-- Computable `Finset.inf` representation of `ProbabilityTheory.nnDiffDist` when label equality on
$\mathcal{Y}$ is decidable. -/
theorem nnDiffDist_eq_finset_inf {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] [DecidableEq 𝒴] {n : ℕ}
    (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnDiffDist v zx =
      (Finset.univ.filter fun j : Fin n ↦ (v j).2 ≠ zx.2).inf (fun j ↦ edist (v j).1 zx.1) := by
  rw [Finset.inf_eq_iInf, nnDiffDist_def, sInf_image]
  refine iInf_congr fun j ↦ ?_
  simp

/-- Computable `Finset.inf` ratio representation of `ProbabilityTheory.nnNonconformityScore` when
label equality on $\mathcal{Y}$ is decidable. -/
theorem nnNonconformityScore_eq_finset_inf_div {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳]
    [DecidableEq 𝒴] {n : ℕ} (v : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    nnNonconformityScore v zx =
      (Finset.univ.filter fun j : Fin n ↦ (v j).2 = zx.2).inf (fun j ↦ edist (v j).1 zx.1) /
        (Finset.univ.filter fun j : Fin n ↦ (v j).2 ≠ zx.2).inf (fun j ↦ edist (v j).1 zx.1) := by
  rw [nnNonconformityScore_def, nnSameDist_eq_finset_inf, nnDiffDist_eq_finset_inf]

/-- `ProbabilityTheory.nnSameDist` is symmetric in its training tuple. -/
theorem isSymmetricNonconformity_nnSameDist {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ} :
    IsSymmetricNonconformity (nnSameDist : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → ℝ≥0∞) := by
  intro σ v zx
  simp only [nnSameDist_def, sInf_image, Function.comp_apply]
  exact σ.surjective.iInf_comp
    (fun j : Fin n ↦ ⨅ (_ : j ∈ {j : Fin n | (v j).2 = zx.2}), edist (v j).1 zx.1)

/-- `ProbabilityTheory.nnDiffDist` is symmetric in its training tuple. -/
theorem isSymmetricNonconformity_nnDiffDist {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ} :
    IsSymmetricNonconformity (nnDiffDist : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → ℝ≥0∞) := by
  intro σ v zx
  simp only [nnDiffDist_def, sInf_image, Function.comp_apply]
  exact σ.surjective.iInf_comp
    (fun j : Fin n ↦ ⨅ (_ : j ∈ {j : Fin n | (v j).2 ≠ zx.2}), edist (v j).1 zx.1)

/-- `ProbabilityTheory.nnNonconformityScore` satisfies
`ProbabilityTheory.IsSymmetricNonconformity`. -/
theorem isSymmetricNonconformity_nnNonconformityScore {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳]
    {n : ℕ} :
    IsSymmetricNonconformity (nnNonconformityScore : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → ℝ≥0∞) := by
  intro σ v zx
  rw [nnNonconformityScore_def, nnNonconformityScore_def,
    isSymmetricNonconformity_nnSameDist σ v zx, isSymmetricNonconformity_nnDiffDist σ v zx]

/-- `ProbabilityTheory.nnNonconformityScoreReal` satisfies
`ProbabilityTheory.IsSymmetricNonconformity`. -/
theorem isSymmetricNonconformity_nnNonconformityScoreReal {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳]
    {n : ℕ} :
    IsSymmetricNonconformity (nnNonconformityScoreReal : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → ℝ) := by
  intro σ v zx
  rw [nnNonconformityScoreReal_def, nnNonconformityScoreReal_def,
    isSymmetricNonconformity_nnNonconformityScore σ v zx]

/-- Shafer–Vovk $0 / 0 = 0$ convention: when the same-class nearest-neighbor distance vanishes
(in particular, when both `nnSameDist` and `nnDiffDist` vanish), `nnNonconformityScore` is $0$. -/
theorem nnNonconformityScore_eq_zero_of_nnSameDist_eq_zero {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳]
    {n : ℕ} {v : Fin n → 𝒳 × 𝒴} {zx : 𝒳 × 𝒴} (hSame : nnSameDist v zx = 0) :
    nnNonconformityScore v zx = 0 := by
  rw [nnNonconformityScore_def, hSame, ENNReal.zero_div]

/-- Shafer–Vovk $0 / 0 = 0$ convention on `nnNonconformityScoreReal`: when `nnSameDist` vanishes,
`nnNonconformityScoreReal` equals $0$. -/
theorem nnNonconformityScoreReal_eq_zero_of_nnSameDist_eq_zero {𝒳 𝒴 : Type*}
    [PseudoEMetricSpace 𝒳] {n : ℕ} {v : Fin n → 𝒳 × 𝒴} {zx : 𝒳 × 𝒴}
    (hSame : nnSameDist v zx = 0) :
    nnNonconformityScoreReal v zx = 0 := by
  rw [nnNonconformityScoreReal_def, nnNonconformityScore_eq_zero_of_nnSameDist_eq_zero hSame]
  simp

/-- Shafer–Vovk $a / 0 = \top$ convention: when `nnSameDist v zx ≠ 0` and `nnDiffDist v zx = 0`,
`nnNonconformityScore v zx = ⊤`. -/
theorem nnNonconformityScore_eq_top_of_nnDiffDist_eq_zero {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳]
    {n : ℕ} {v : Fin n → 𝒳 × 𝒴} {zx : 𝒳 × 𝒴}
    (hSame : nnSameDist v zx ≠ 0) (hDiff : nnDiffDist v zx = 0) :
    nnNonconformityScore v zx = ⊤ := by
  rw [nnNonconformityScore_def, hDiff, ENNReal.div_zero hSame]

/-- When `nnSameDist v zx ≠ 0` and `nnDiffDist v zx = 0`, `nnNonconformityScoreReal v zx = 1`. -/
theorem nnNonconformityScoreReal_eq_one_of_nnDiffDist_eq_zero {𝒳 𝒴 : Type*}
    [PseudoEMetricSpace 𝒳] {n : ℕ} {v : Fin n → 𝒳 × 𝒴} {zx : 𝒳 × 𝒴}
    (hSame : nnSameDist v zx ≠ 0) (hDiff : nnDiffDist v zx = 0) :
    nnNonconformityScoreReal v zx = 1 := by
  rw [nnNonconformityScoreReal_def, nnNonconformityScore_eq_top_of_nnDiffDist_eq_zero hSame hDiff]
  simp

/-- Ascending competition ranks of `ProbabilityTheory.nnNonconformityScoreReal` coincide with those
of `ProbabilityTheory.nnNonconformityScore`. -/
@[simp, grind =]
theorem ascendingRank_nnNonconformityScoreReal {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (z : Fin (n + 1) → 𝒳 × 𝒴) (j : Fin (n + 1)) :
    ascendingRank (nonconformityVec nnNonconformityScoreReal z) j =
      ascendingRank (nonconformityVec nnNonconformityScore z) j := by
  rw [ascendingRank_def, ascendingRank_def]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp only [nonconformityVec_apply, nnNonconformityScoreReal_def, Subtype.coe_lt_coe,
    OrderIso.lt_iff_lt]

/-- Upper score counts of `ProbabilityTheory.nnNonconformityScoreReal` coincide with those of
`ProbabilityTheory.nnNonconformityScore`. -/
@[simp, grind =]
theorem geScoreCount_nnNonconformityScoreReal {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] {n : ℕ}
    (z : Fin (n + 1) → 𝒳 × 𝒴) (j : Fin (n + 1)) :
    geScoreCount (nonconformityVec nnNonconformityScoreReal z) j =
      geScoreCount (nonconformityVec nnNonconformityScore z) j := by
  rw [geScoreCount_def, geScoreCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp only [nonconformityVec_apply, nnNonconformityScoreReal_def, Subtype.coe_le_coe,
    OrderIso.le_iff_le]

/-- Joint Borel measurability of `ProbabilityTheory.nnSameDist` when $\mathcal{X}$ is
second-countable with measurable opens and $\mathcal{Y}$ is countable with measurable singletons. -/
theorem measurable_nnSameDist {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [SecondCountableTopology 𝒳] [MeasurableSpace 𝒴] [Countable 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} :
    Measurable (Function.uncurry (nnSameDist (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n))) := by
  classical
  have hdiag : MeasurableSet {q : 𝒴 × 𝒴 | q.1 = q.2} := (Set.to_countable _).measurableSet
  have hfun : Function.uncurry (nnSameDist (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n)) =
      fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        ⨅ j : Fin n, if (p.1 j).2 = p.2.2 then edist (p.1 j).1 p.2.1 else ⊤ := by
    ext ⟨v, zx⟩
    simp only [Function.uncurry_apply_pair, nnSameDist_def, sInf_image]
    refine iInf_congr fun j ↦ ?_
    by_cases h : (v j).2 = zx.2 <;> simp [h]
  rw [hfun]
  refine Measurable.iInf fun j ↦ ?_
  have hEqSet : MeasurableSet {p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) | (p.1 j).2 = p.2.2} :=
    hdiag.preimage
      ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have hEdist : Measurable (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ edist (p.1 j).1 p.2.1) :=
    (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).edist
      (measurable_fst.comp measurable_snd)
  exact hEdist.piecewise hEqSet measurable_const

/-- Joint Borel measurability of `ProbabilityTheory.nnDiffDist` when $\mathcal{X}$ is
second-countable with measurable opens and $\mathcal{Y}$ is countable with measurable singletons. -/
theorem measurable_nnDiffDist {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [SecondCountableTopology 𝒳] [MeasurableSpace 𝒴] [Countable 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} :
    Measurable (Function.uncurry (nnDiffDist (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n))) := by
  classical
  have hneq : MeasurableSet {q : 𝒴 × 𝒴 | q.1 ≠ q.2} := (Set.to_countable _).measurableSet
  have hfun : Function.uncurry (nnDiffDist (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n)) =
      fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        ⨅ j : Fin n, if (p.1 j).2 ≠ p.2.2 then edist (p.1 j).1 p.2.1 else ⊤ := by
    ext ⟨v, zx⟩
    simp only [Function.uncurry_apply_pair, nnDiffDist_def, sInf_image]
    refine iInf_congr fun j ↦ ?_
    by_cases h : (v j).2 = zx.2 <;> simp [h]
  rw [hfun]
  refine Measurable.iInf fun j ↦ ?_
  have hNeSet : MeasurableSet {p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) | (p.1 j).2 ≠ p.2.2} :=
    hneq.preimage
      ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have hEdist : Measurable (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ edist (p.1 j).1 p.2.1) :=
    (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).edist
      (measurable_fst.comp measurable_snd)
  exact hEdist.piecewise hNeSet measurable_const

/-- Joint Borel measurability of `ProbabilityTheory.nnNonconformityScore` when $\mathcal{X}$ is
second-countable with measurable opens and $\mathcal{Y}$ is countable with measurable singletons. -/
theorem measurable_nnNonconformityScore {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] [SecondCountableTopology 𝒳] [MeasurableSpace 𝒴] [Countable 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} :
    Measurable (Function.uncurry (nnNonconformityScore (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n))) := by
  have hfun : Function.uncurry (nnNonconformityScore (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n)) =
      fun p ↦ Function.uncurry nnSameDist p * (Function.uncurry nnDiffDist p)⁻¹ := by
    ext ⟨v, zx⟩
    simp [nnNonconformityScore_def, div_eq_mul_inv]
  rw [hfun]
  exact measurable_nnSameDist.mul measurable_nnDiffDist.inv

/-- Joint Borel measurability of `ProbabilityTheory.nnNonconformityScoreReal` when $\mathcal{X}$ is
second-countable with measurable opens and $\mathcal{Y}$ is countable with measurable singletons. -/
theorem measurable_nnNonconformityScoreReal {𝒳 𝒴 : Type*} [PseudoEMetricSpace 𝒳]
    [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] [SecondCountableTopology 𝒳]
    [MeasurableSpace 𝒴] [Countable 𝒴] [MeasurableSingletonClass 𝒴] {n : ℕ} :
    Measurable (Function.uncurry (nnNonconformityScoreReal (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n))) := by
  have hiso : Measurable (fun x : ℝ≥0∞ ↦ (ENNReal.orderIsoUnitIntervalBirational x : ℝ)) :=
    continuous_subtype_val.measurable.comp
      ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous.measurable
  exact hiso.comp measurable_nnNonconformityScore

end SupervisedNonconformityScores

end Papers.arxiv_2112_10234

end
