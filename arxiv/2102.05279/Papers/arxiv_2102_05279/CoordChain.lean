module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.BottleneckMixing
public import Papers.arxiv_2102_05279.MagChain
public import Papers.arxiv_2102_05279.Spectral

/-!
# Good Configurations and the $2m$-Coordinate Chain

This module formalizes the good-configuration conditioning and $2m$-coordinate symmetry projection
from Section 4 of Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on
complete multipartite graphs in the high temperature regime* (`arXiv:2102.05279`):

1. **Good configurations and total-variation conditioning**: per-part positive and negative spin
   counts `posSpinCount` and `negSpinCount`, the good-configuration predicate `IsGoodConfig` and
   finset `goodConfigs`, equivalence with the quarter-block count condition
   `isGoodConfig_iff_quarter_le`, nonemptiness `goodConfigs_nonempty`, and the good-starting-states
   total-variation decomposition `glauberMaxTvDist_add_le_sup'_add_exit`.
2. **The $2m$-coordinate chain and symmetry total-variation projection**: reference sub-blocks
   `posRefSet` and `negRefSet`, overlap coordinates `coordU` and `coordV`, the finite state space
   `TwoMCoord` and projection `configToTwoMCoord`, magnetization recovery `blockMag_eq_of_twoMCoord`
   and `configToMagState_eq_of_configToTwoMCoord_eq`, exact lumpability (`twoMCoordMatrix`,
   `twoMCoordStatVec`, `twoMCoordKernel`, `markovChainLaw_map_configToTwoMCoord`), the
   sub-block-constant total-variation equality `tvDistVec_pow_glauberMatrix_eq_twoMCoord` and its
   self-reference specialization `tvDistVec_pow_glauberMatrix_eq_twoMCoord_self`, plus a concrete
   high-temperature counterexample `exists_counterexample_totalvariationdistance_nonconst` on
   $K_{2, 2}$ when the starting state is not constant on the reference sub-blocks.

## Main declarations

- **Good configurations**:
  `posSpinCount`, `negSpinCount`, `IsGoodConfig`, `goodConfigs`, `isGoodConfig_iff_quarter_le`,
  `goodConfigs_nonempty`, `glauberMaxTvDist_add_le_sup'_add_exit`.
- **$2m$-coordinate chain and symmetry projection**:
  `posRefSet`, `negRefSet`, `coordU`, `coordV`, `TwoMCoord`, `configToTwoMCoord`,
  `blockMag_eq_of_twoMCoord`, `configToMagState_eq_of_configToTwoMCoord_eq`,
  `twoMCoordStatVec`, `twoMCoordMatrix`, `twoMCoordKernel`, `markovChainLaw_map_configToTwoMCoord`,
  `IsSubBlockConst`, `tvDistVec_pow_glauberMatrix_eq_twoMCoord`,
  `tvDistVec_pow_glauberMatrix_eq_twoMCoord_self`,
  `tvDistVec_twoMCoord_le_tvDistVec_pow_glauberMatrix`,
  `exists_counterexample_totalvariationdistance_nonconst`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Good configurations (`\tilde\Omega`, `\tilde\Lambda`): `posSpinCount`, `negSpinCount`,
  `IsGoodConfig`, `goodConfigs`, `isGoodConfig_iff_quarter_le`, `goodConfigs_nonempty`.
- `\thlabel{goodstartingstatesdistance}`: `glauberMaxTvDist_add_le_sup'_add_exit`,
  `glauberMaxTvDist_add_le_goodConfigs`.
- $2m$-coordinate chain (`\mathbf{U}_t`, `\mathcal{U}`): `posRefSet`, `negRefSet`, `coordU`,
  `coordV`, `TwoMCoord`, `configToTwoMCoord`, `blockMag_eq_of_twoMCoord`,
  `configToMagState_eq_of_configToTwoMCoord_eq`, `twoMCoordStatVec`, `twoMCoordMatrix`,
  `twoMCoordKernel`, `markovChainLaw_map_configToTwoMCoord`.
- `\thlabel{totalvariationdistance}`: `IsSubBlockConst`,
  `tvDistVec_pow_glauberMatrix_eq_twoMCoord`, `tvDistVec_pow_glauberMatrix_eq_twoMCoord_self`,
  `tvDistVec_twoMCoord_le_tvDistVec_pow_glauberMatrix`,
  `exists_counterexample_totalvariationdistance_nonconst`.

## Source notes

- **Sub-block constancy hypothesis in `\thlabel{totalvariationdistance}` (`arXiv:2102.05279`)**:
  In `main.tex` (`\thlabel{totalvariationdistance}`), the statement
  fixes an arbitrary reference configuration $\tilde\sigma \in \Omega$ defining the
  $2m$-coordinate projection and an arbitrary starting configuration $\sigma \in \Omega$, and
  concludes $\|\mathbb{P}_\sigma(\sigma_t \in \cdot) - \mu\|_{\mathrm{TV}} =
  \|\mathbb{P}_{\mathbf{u}}(\mathbf{U}_t \in \cdot) - \nu\|_{\mathrm{TV}}$ by asserting in the
  proof that $\mathbb{P}_\sigma(\sigma_t \in \cdot \mid \mathbf{U}_t = \mathbf{u}')$ is uniform
  over every fiber $\Omega(\mathbf{u}')$. Within-block permutations preserving the fibers of
  $\mathbf{U}$ must stabilize the reference sub-blocks $\{v \in J_i : \tilde\sigma(i, v) = +1\}$
  and $\{v \in J_i : \tilde\sigma(i, v) = -1\}$; when $\sigma$ is not constant on each of these
  reference sub-blocks, such permutations need not fix $\sigma$, and the conditional distribution of
  $\sigma_t$ on $\Omega(\mathbf{u}')$ need not be uniform. On $K_{2, 2}$ (`sizes = ![2, 2]`) at
  inverse temperature $\beta = 1 < \beta_{\mathrm{cr}} = 2$,
  `exists_counterexample_totalvariationdistance_nonconst` exhibits explicit configurations
  $\tilde\sigma, \sigma$ for which the total-variation equality fails at both $t = 0$ and $t = 1$.
  Adding `IsSubBlockConst sizes ref σ` restores the exact equality
  (`tvDistVec_pow_glauberMatrix_eq_twoMCoord`), which holds automatically in the self-reference
  case $\tilde\sigma = \sigma$ (`tvDistVec_pow_glauberMatrix_eq_twoMCoord_self`) invoked in the
  upper-bound proof of `\thlabel{upperbound}`.
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Spin counts, good configurations, and total-variation conditioning -/

section GoodConfigs

/-- Number of $+1$ spins $u_i^\sigma = |\{v \in J_i : \sigma(i, v) = \mathrm{true}\}|$ in part
$i$. -/
def posSpinCount {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) : ℕ :=
  (configToMagState sizes σ i).1

theorem posSpinCount_def {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    posSpinCount sizes σ i = (configToMagState sizes σ i).1 := rfl

theorem posSpinCount_eq_card_filter {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    posSpinCount sizes σ i =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true).card :=
  configToMagState_def sizes σ i

theorem posSpinCount_le {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    posSpinCount sizes σ i ≤ sizes i :=
  Nat.le_of_lt_succ (configToMagState sizes σ i).2

/-- Number of $-1$ spins $v_i^\sigma = |J_i| - u_i^\sigma$ in part $i$. -/
def negSpinCount {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) : ℕ :=
  sizes i - posSpinCount sizes σ i

theorem negSpinCount_def {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    negSpinCount sizes σ i = sizes i - posSpinCount sizes σ i := rfl

@[simp, grind =]
theorem posSpinCount_add_negSpinCount {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    posSpinCount sizes σ i + negSpinCount sizes σ i = sizes i :=
  Nat.add_sub_of_le (posSpinCount_le sizes σ i)

theorem negSpinCount_le {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    negSpinCount sizes σ i ≤ sizes i := Nat.sub_le _ _

theorem negSpinCount_eq_card_filter {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    negSpinCount sizes σ i =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false).card := by
  have hcompl : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false) =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)ᶜ := by
    ext v; cases σ ⟨i, v⟩ <;> simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, ← posSpinCount_eq_card_filter, negSpinCount_def]

@[simp, grind =]
theorem posSpinCount_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) (i : Fin m) :
    posSpinCount sizes (blockPermConfig π σ) i = posSpinCount sizes σ i := by
  rw [posSpinCount_def, posSpinCount_def, configToMagState_blockPermConfig]

@[simp, grind =]
theorem negSpinCount_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) (i : Fin m) :
    negSpinCount sizes (blockPermConfig π σ) i = negSpinCount sizes σ i := by
  rw [negSpinCount_def, negSpinCount_def, posSpinCount_blockPermConfig]

@[simp, grind =]
theorem posSpinCount_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    posSpinCount sizes (flipConfig σ) i = negSpinCount sizes σ i := by
  rw [posSpinCount_def, configToMagState_flipConfig, magStateFlip_def, negSpinCount_def,
    posSpinCount_def]

@[simp, grind =]
theorem negSpinCount_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    negSpinCount sizes (flipConfig σ) i = posSpinCount sizes σ i := by
  have h := posSpinCount_add_negSpinCount sizes (flipConfig σ) i
  rw [posSpinCount_flipConfig, ← posSpinCount_add_negSpinCount sizes σ i] at h; omega

/-- Block magnetization expressed via positive and negative spin counts:
$S^{(i)}(\sigma) = (u_i^\sigma - v_i^\sigma) / n$. -/
theorem blockMag_eq_posSpinCount_sub_negSpinCount {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes)
    (i : Fin m) :
    blockMag sizes σ i =
      ((posSpinCount sizes σ i : ℝ) - (negSpinCount sizes σ i : ℝ)) /
        (totalVertices sizes : ℝ) := by
  rw [← magOfState_configToMagState, magOfState_def, ← posSpinCount_def]
  have hsum : (posSpinCount sizes σ i : ℝ) + (negSpinCount sizes σ i : ℝ) = (sizes i : ℝ) := by
    exact_mod_cast posSpinCount_add_negSpinCount sizes σ i
  congr 1; linarith

/-- Predicate $\sigma \in \tilde\Omega$ stating that every block magnetization satisfies
$|S^{(i)}(\sigma)| \le p_i / 2$. -/
def IsGoodConfig {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) : Prop :=
  ∀ i : Fin m, |blockMag sizes σ i| ≤ partProp sizes i / 2

theorem isGoodConfig_def {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    IsGoodConfig sizes σ = ∀ i : Fin m, |blockMag sizes σ i| ≤ partProp sizes i / 2 := rfl

@[simp, grind =]
theorem isGoodConfig_iff {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    IsGoodConfig sizes σ ↔ ∀ i : Fin m, |blockMag sizes σ i| ≤ partProp sizes i / 2 := Iff.rfl

theorem isGoodConfig_flipConfig {m : ℕ} (sizes : Fin m → ℕ) {σ : Config sizes}
    (hσ : IsGoodConfig sizes σ) : IsGoodConfig sizes (flipConfig σ) :=
  fun i ↦ by rw [blockMag_flipConfig, abs_neg]; exact hσ i

theorem isGoodConfig_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) {σ : Config sizes}
    (hσ : IsGoodConfig sizes σ) : IsGoodConfig sizes (blockPermConfig π σ) :=
  fun i ↦ by rw [blockMag_blockPermConfig]; exact hσ i

/-- Finset $\tilde\Omega \subseteq \Omega$ of good configurations. -/
noncomputable def goodConfigs {m : ℕ} (sizes : Fin m → ℕ) : Finset (Config sizes) :=
  @Finset.filter _ (IsGoodConfig sizes) (Classical.decPred _) Finset.univ

theorem goodConfigs_def {m : ℕ} (sizes : Fin m → ℕ) :
    goodConfigs sizes =
      @Finset.filter _ (IsGoodConfig sizes) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_goodConfigs {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    σ ∈ goodConfigs sizes ↔ IsGoodConfig sizes σ := by simp [goodConfigs_def]

/-- **Quarter-block characterization of good configurations** ($\sigma \in \tilde\Omega \iff
(u_1^\sigma, v_1^\sigma, \dots) \in \tilde\Lambda$ in `arXiv:2102.05279`): when
`0 < totalVertices sizes`, `IsGoodConfig sizes σ` holds iff every part has at least $|J_i| / 4$
spins of each sign. -/
theorem isGoodConfig_iff_quarter_le {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes)
    (σ : Config sizes) :
    IsGoodConfig sizes σ ↔
      ∀ i : Fin m,
        (sizes i : ℝ) / 4 ≤ min (posSpinCount sizes σ i : ℝ) (negSpinCount sizes σ i : ℝ) := by
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  rw [isGoodConfig_iff]; refine forall_congr' fun i ↦ ?_
  have hsum : (posSpinCount sizes σ i : ℝ) + (negSpinCount sizes σ i : ℝ) = (sizes i : ℝ) := by
    exact_mod_cast posSpinCount_add_negSpinCount sizes σ i
  rw [blockMag_eq_posSpinCount_sub_negSpinCount, partProp_def, abs_div, abs_of_pos hn_pos,
    div_div, div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right hn_pos, abs_le, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem quarter_le_posSpinCount_of_isGoodConfig {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {σ : Config sizes} (hσ : IsGoodConfig sizes σ) (i : Fin m) :
    (sizes i : ℝ) / 4 ≤ (posSpinCount sizes σ i : ℝ) :=
  (le_min_iff.mp ((isGoodConfig_iff_quarter_le hn σ).mp hσ i)).1

theorem quarter_le_negSpinCount_of_isGoodConfig {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {σ : Config sizes} (hσ : IsGoodConfig sizes σ) (i : Fin m) :
    (sizes i : ℝ) / 4 ≤ (negSpinCount sizes σ i : ℝ) :=
  (le_min_iff.mp ((isGoodConfig_iff_quarter_le hn σ).mp hσ i)).2

theorem posSpinCount_le_three_quarters_of_isGoodConfig {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {σ : Config sizes} (hσ : IsGoodConfig sizes σ) (i : Fin m) :
    (posSpinCount sizes σ i : ℝ) ≤ 3 * (sizes i : ℝ) / 4 := by
  have hsum : (posSpinCount sizes σ i : ℝ) + (negSpinCount sizes σ i : ℝ) = (sizes i : ℝ) := by
    exact_mod_cast posSpinCount_add_negSpinCount sizes σ i
  linarith [quarter_le_negSpinCount_of_isGoodConfig hn hσ i]

theorem negSpinCount_le_three_quarters_of_isGoodConfig {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {σ : Config sizes} (hσ : IsGoodConfig sizes σ) (i : Fin m) :
    (negSpinCount sizes σ i : ℝ) ≤ 3 * (sizes i : ℝ) / 4 := by
  have hsum : (posSpinCount sizes σ i : ℝ) + (negSpinCount sizes σ i : ℝ) = (sizes i : ℝ) := by
    exact_mod_cast posSpinCount_add_negSpinCount sizes σ i
  linarith [quarter_le_posSpinCount_of_isGoodConfig hn hσ i]

/-- Whenever every part has size at least $2$, `goodConfigs sizes` is nonempty. -/
theorem goodConfigs_nonempty {m : ℕ} {sizes : Fin m → ℕ} (h2 : ∀ i : Fin m, 2 ≤ sizes i) :
    (goodConfigs sizes).Nonempty := by
  let s : MagState sizes := fun i ↦ ⟨sizes i / 2, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
  refine ⟨canonConfigOfMagState sizes s, (mem_goodConfigs sizes _).mpr fun i ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) :=
    Nat.cast_pos.mpr (totalVertices_pos_of_part_pos (lt_of_lt_of_le (by omega) (h2 i)))
  rw [← magOfState_configToMagState, configToMagState_canonConfigOfMagState, magOfState_def,
    partProp_def, abs_div, abs_of_pos hn_pos]
  have hr1 : 2 * ((sizes i / 2 : ℕ) : ℝ) ≤ (sizes i : ℝ) := by
    exact_mod_cast Nat.mul_div_le (sizes i) 2
  have hr2 : (sizes i : ℝ) ≤ 2 * ((sizes i / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : sizes i ≤ 2 * (sizes i / 2) + 1)
  have hr3 : (2 : ℝ) ≤ (sizes i : ℝ) := by exact_mod_cast h2 i
  have habs : |2 * ((s i : ℕ) : ℝ) - (sizes i : ℝ)| ≤ (sizes i : ℝ) / 2 := by
    change |2 * ((sizes i / 2 : ℕ) : ℝ) - (sizes i : ℝ)| ≤ (sizes i : ℝ) / 2
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  calc |2 * ((s i : ℕ) : ℝ) - (sizes i : ℝ)| / (totalVertices sizes : ℝ)
      ≤ ((sizes i : ℝ) / 2) / (totalVertices sizes : ℝ) :=
          div_le_div_of_nonneg_right habs hn_pos.le
    _ = (sizes i : ℝ) / (totalVertices sizes : ℝ) / 2 := by ring

/-- **Good-starting-states total-variation bound** (`\thlabel{goodstartingstatesdistance}` in
`arXiv:2102.05279`): for any nonempty subset $A \subseteq \Omega$ and times $t_0, t \in \mathbb{N}$,
$$d_n(t_0 + t) \le \max_{\sigma \in A} \|\mathbb{P}_\sigma(\sigma_t \in \cdot) - \mu\|_{\mathrm{TV}}
  + \max_{\sigma \in \Omega} \mathbb{P}_\sigma(\sigma_{t_0} \notin A).$$ -/
theorem glauberMaxTvDist_add_le_sup'_add_exit {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {A : Finset (Config sizes)} (hA : A.Nonempty)
    (t₀ t : ℕ) :
    glauberMaxTvDist sizes β (t₀ + t) ≤
      A.sup' hA (fun σ ↦ tvDistVec ((glauberMatrix sizes β ^ t) σ) (gibbsVec sizes β)) +
        Finset.univ.sup' Finset.univ_nonempty
          (fun σ ↦ ∑ τ ∈ Aᶜ, (glauberMatrix sizes β ^ t₀) σ τ) := by
  rw [glauberMaxTvDist_def]
  exact Matrix.maxTvDist_add_le_sup'_add_exit (isStochasticMatrix_glauberMatrix hn β)
    (isProbDist_gibbsVec sizes β) hA t₀ t

/-- Specialization of `glauberMaxTvDist_add_le_sup'_add_exit` to `goodConfigs sizes`. -/
theorem glauberMaxTvDist_add_le_goodConfigs {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (h2 : ∀ i : Fin m, 2 ≤ sizes i) (β : ℝ) (t₀ t : ℕ) :
    glauberMaxTvDist sizes β (t₀ + t) ≤
      (goodConfigs sizes).sup' (goodConfigs_nonempty h2)
          (fun σ ↦ tvDistVec ((glauberMatrix sizes β ^ t) σ) (gibbsVec sizes β)) +
        Finset.univ.sup' Finset.univ_nonempty
          (fun σ ↦ ∑ τ ∈ (goodConfigs sizes)ᶜ, (glauberMatrix sizes β ^ t₀) σ τ) :=
  glauberMaxTvDist_add_le_sup'_add_exit hn β (goodConfigs_nonempty h2) t₀ t

end GoodConfigs

/-! ### 2. The $2m$-coordinate chain, symmetry projection, and counterexample -/

section TwoMCoordChain

/-- Positive reference sub-block `{v ∈ J_i : ref(i, v) = true}` in part `i`. -/
def posRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    Finset (Fin (sizes i)) :=
  Finset.univ.filter fun v ↦ ref ⟨i, v⟩ = true

theorem posRefSet_def {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    posRefSet sizes ref i = Finset.univ.filter fun v ↦ ref ⟨i, v⟩ = true := rfl

@[simp, grind =]
theorem mem_posRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) : v ∈ posRefSet sizes ref i ↔ ref ⟨i, v⟩ = true := by
  simp [posRefSet_def]

@[simp, grind =]
theorem card_posRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    (posRefSet sizes ref i).card = posSpinCount sizes ref i :=
  (posSpinCount_eq_card_filter sizes ref i).symm

/-- Negative reference sub-block `{v ∈ J_i : ref(i, v) = false}` in part `i`. -/
def negRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    Finset (Fin (sizes i)) :=
  Finset.univ.filter fun v ↦ ref ⟨i, v⟩ = false

theorem negRefSet_def {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    negRefSet sizes ref i = Finset.univ.filter fun v ↦ ref ⟨i, v⟩ = false := rfl

@[simp, grind =]
theorem mem_negRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (v : Fin (sizes i)) : v ∈ negRefSet sizes ref i ↔ ref ⟨i, v⟩ = false := by
  simp [negRefSet_def]

theorem negRefSet_eq_compl_posRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    negRefSet sizes ref i = (posRefSet sizes ref i)ᶜ := by
  ext v; cases ref ⟨i, v⟩ <;> simp

@[simp, grind =]
theorem card_negRefSet {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    (negRefSet sizes ref i).card = negSpinCount sizes ref i :=
  (negSpinCount_eq_card_filter sizes ref i).symm

/-- Positive-overlap coordinate $U_i(\sigma) =
|\{v \in J_i : \sigma(i, v) = \tilde\sigma(i, v) = \mathrm{true}\}|$. -/
def coordU {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true ∧ ref ⟨i, v⟩ = true).card

theorem coordU_def {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordU sizes ref σ i =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true ∧ ref ⟨i, v⟩ = true).card := rfl

/-- Negative-overlap coordinate $V_i(\sigma) =
|\{v \in J_i : \sigma(i, v) = \tilde\sigma(i, v) = \mathrm{false}\}|$. -/
def coordV {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = false).card

theorem coordV_def {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordV sizes ref σ i =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = false).card := rfl

theorem coordU_le_posSpinCount {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordU sizes ref σ i ≤ posSpinCount sizes ref i := by
  rw [coordU_def, posSpinCount_eq_card_filter]
  exact Finset.card_le_card fun _ hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩

theorem coordU_le_sizes {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordU sizes ref σ i ≤ sizes i :=
  (coordU_le_posSpinCount sizes ref σ i).trans (posSpinCount_le sizes ref i)

theorem coordV_le_negSpinCount {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordV sizes ref σ i ≤ negSpinCount sizes ref i := by
  rw [coordV_def, negSpinCount_eq_card_filter]
  exact Finset.card_le_card fun _ hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩

theorem coordV_le_sizes {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordV sizes ref σ i ≤ sizes i :=
  (coordV_le_negSpinCount sizes ref σ i).trans (negSpinCount_le sizes ref i)

@[simp, grind =]
theorem coordU_self {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    coordU sizes ref ref i = posSpinCount sizes ref i := by
  simp [coordU_def, posSpinCount_eq_card_filter]

@[simp, grind =]
theorem coordV_self {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m) :
    coordV sizes ref ref i = negSpinCount sizes ref i := by
  simp [coordV_def, negSpinCount_eq_card_filter]

theorem coordU_comm {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordU sizes ref σ i = coordU sizes σ ref i := by simp only [coordU_def, and_comm]

theorem coordV_comm {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordV sizes ref σ i = coordV sizes σ ref i := by simp only [coordV_def, and_comm]

private lemma card_filter_eq_add_filter {α : Type*} [Fintype α] (p q : α → Bool) (b : Bool) :
    (Finset.univ.filter fun v ↦ p v = b).card =
      (Finset.univ.filter fun v ↦ p v = b ∧ q v = true).card +
        (Finset.univ.filter fun v ↦ p v = b ∧ q v = false).card := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun v ↦ p v = b ∧ q v = true)
      (Finset.univ.filter fun v ↦ p v = b ∧ q v = false) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2.2; have c := (Finset.mem_filter.mp h2).2.2
    rw [a] at c; exact Bool.noConfusion c
  have hunion : (Finset.univ.filter fun v ↦ p v = b ∧ q v = true) ∪
      (Finset.univ.filter fun v ↦ p v = b ∧ q v = false) = Finset.univ.filter fun v ↦ p v = b := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases q v <;> simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Sub-quadrant `{v ∈ J_i : σ(i, v) = false ∧ ref(i, v) = true}`. -/
def quadB {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    Finset (Fin (sizes i)) :=
  Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = true

/-- Sub-quadrant `{v ∈ J_i : σ(i, v) = true ∧ ref(i, v) = false}`. -/
def quadC {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    Finset (Fin (sizes i)) :=
  Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true ∧ ref ⟨i, v⟩ = false

theorem card_quadB {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    (quadB sizes ref σ i).card = posSpinCount sizes ref i - coordU sizes ref σ i := by
  have h := card_filter_eq_add_filter (fun v ↦ ref ⟨i, v⟩) (fun v ↦ σ ⟨i, v⟩) true
  have h1 : (Finset.univ.filter fun v : Fin (sizes i) ↦ ref ⟨i, v⟩ = true ∧ σ ⟨i, v⟩ = true) =
      Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true ∧ ref ⟨i, v⟩ = true := by
    ext v; simp [and_comm]
  have h2 : (Finset.univ.filter fun v : Fin (sizes i) ↦ ref ⟨i, v⟩ = true ∧ σ ⟨i, v⟩ = false) =
      quadB sizes ref σ i := by
    ext v; simp [quadB, and_comm]
  rw [h1, h2, ← posSpinCount_eq_card_filter, ← coordU_def] at h; omega

theorem card_quadC {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    (quadC sizes ref σ i).card = negSpinCount sizes ref i - coordV sizes ref σ i := by
  have h := card_filter_eq_add_filter (fun v ↦ ref ⟨i, v⟩) (fun v ↦ σ ⟨i, v⟩) false
  have h1 : (Finset.univ.filter fun v : Fin (sizes i) ↦ ref ⟨i, v⟩ = false ∧ σ ⟨i, v⟩ = true) =
      quadC sizes ref σ i := by
    ext v; simp [quadC, and_comm]
  have h2 : (Finset.univ.filter fun v : Fin (sizes i) ↦ ref ⟨i, v⟩ = false ∧ σ ⟨i, v⟩ = false) =
      Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = false := by
    ext v; simp [and_comm]
  rw [h1, h2, ← negSpinCount_eq_card_filter, ← coordV_def] at h; omega

/-- Exact decomposition of `posSpinCount`:
$u_i^\sigma = U_i(\sigma) + (\tilde v_i - V_i(\sigma))$. -/
theorem posSpinCount_eq_coordU_add {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    posSpinCount sizes σ i =
      coordU sizes ref σ i + (negSpinCount sizes ref i - coordV sizes ref σ i) := by
  have h := card_filter_eq_add_filter (fun v ↦ σ ⟨i, v⟩) (fun v ↦ ref ⟨i, v⟩) true
  rw [← posSpinCount_eq_card_filter, ← coordU_def] at h
  change _ = _ + (quadC sizes ref σ i).card at h; rw [card_quadC] at h; exact h

/-- Exact decomposition of `negSpinCount`:
$v_i^\sigma = (\tilde u_i - U_i(\sigma)) + V_i(\sigma)$. -/
theorem negSpinCount_eq_sub_add_coordV {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes)
    (i : Fin m) :
    negSpinCount sizes σ i =
      (posSpinCount sizes ref i - coordU sizes ref σ i) + coordV sizes ref σ i := by
  have h := card_filter_eq_add_filter (fun v ↦ σ ⟨i, v⟩) (fun v ↦ ref ⟨i, v⟩) false
  rw [← negSpinCount_eq_card_filter, ← coordV_def] at h
  change _ = (quadB sizes ref σ i).card + _ at h; rw [card_quadB] at h; exact h

/-- Finite ambient state space $\prod_{i=1}^m \{0, \dots, |J_i|\}^2$ of the $2m$-coordinate
chain. -/
abbrev TwoMCoord {m : ℕ} (sizes : Fin m → ℕ) :=
  ∀ i : Fin m, Fin (sizes i + 1) × Fin (sizes i + 1)

/-- Projection sending $\sigma \in \Omega$ to its $2m$-coordinate tuple $\mathbf{U}(\sigma)$. -/
def configToTwoMCoord {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) : TwoMCoord sizes :=
  fun i ↦ (⟨coordU sizes ref σ i, Nat.lt_succ_of_le (coordU_le_sizes sizes ref σ i)⟩,
    ⟨coordV sizes ref σ i, Nat.lt_succ_of_le (coordV_le_sizes sizes ref σ i)⟩)

theorem configToTwoMCoord_def {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) :
    configToTwoMCoord sizes ref σ =
      fun i ↦ (⟨coordU sizes ref σ i, Nat.lt_succ_of_le (coordU_le_sizes sizes ref σ i)⟩,
        ⟨coordV sizes ref σ i, Nat.lt_succ_of_le (coordV_le_sizes sizes ref σ i)⟩) := rfl

@[simp, grind =]
theorem configToTwoMCoord_fst_coe {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    ((configToTwoMCoord sizes ref σ i).1 : ℕ) = coordU sizes ref σ i := rfl

@[simp, grind =]
theorem configToTwoMCoord_snd_coe {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    ((configToTwoMCoord sizes ref σ i).2 : ℕ) = coordV sizes ref σ i := rfl

theorem configToTwoMCoord_eq_iff {m : ℕ} (sizes : Fin m → ℕ) (ref σ σ' : Config sizes) :
    configToTwoMCoord sizes ref σ = configToTwoMCoord sizes ref σ' ↔
      ∀ i : Fin m, coordU sizes ref σ i = coordU sizes ref σ' i ∧
        coordV sizes ref σ i = coordV sizes ref σ' i := by
  constructor
  · intro h i; have hi := congrFun h i
    exact ⟨congrArg (fun p : Fin (sizes i + 1) × Fin (sizes i + 1) ↦ (p.1 : ℕ)) hi,
      congrArg (fun p : Fin (sizes i + 1) × Fin (sizes i + 1) ↦ (p.2 : ℕ)) hi⟩
  · intro h; ext i
    · exact (h i).1
    · exact (h i).2

/-- **Magnetization recovery from the $2m$-coordinate chain**:
$$S^{(i)}(\sigma) = \frac{2(U_i(\sigma) - V_i(\sigma)) - (\tilde u_i - \tilde v_i)}{n}.$$ -/
theorem blockMag_eq_of_twoMCoord {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    blockMag sizes σ i =
      (2 * ((coordU sizes ref σ i : ℝ) - (coordV sizes ref σ i : ℝ)) -
        ((posSpinCount sizes ref i : ℝ) - (negSpinCount sizes ref i : ℝ))) /
        (totalVertices sizes : ℝ) := by
  rw [blockMag_eq_posSpinCount_sub_negSpinCount]
  have hu : (posSpinCount sizes σ i : ℝ) = (coordU sizes ref σ i : ℝ) +
      ((negSpinCount sizes ref i : ℝ) - (coordV sizes ref σ i : ℝ)) := by
    rw [posSpinCount_eq_coordU_add sizes ref σ i, Nat.cast_add,
      Nat.cast_sub (coordV_le_negSpinCount sizes ref σ i)]
  have hv : (negSpinCount sizes σ i : ℝ) = ((posSpinCount sizes ref i : ℝ) -
      (coordU sizes ref σ i : ℝ)) + (coordV sizes ref σ i : ℝ) := by
    rw [negSpinCount_eq_sub_add_coordV sizes ref σ i, Nat.cast_add,
      Nat.cast_sub (coordU_le_posSpinCount sizes ref σ i)]
  congr 1; linarith

/-- Equal $2m$-coordinates with respect to `ref` imply equal magnetization states. -/
theorem configToMagState_eq_of_configToTwoMCoord_eq {m : ℕ} (sizes : Fin m → ℕ)
    {ref σ σ' : Config sizes}
    (h : configToTwoMCoord sizes ref σ = configToTwoMCoord sizes ref σ') :
    configToMagState sizes σ = configToMagState sizes σ' := by
  rw [configToTwoMCoord_eq_iff] at h; ext i
  change posSpinCount sizes σ i = posSpinCount sizes σ' i
  rw [posSpinCount_eq_coordU_add sizes ref σ i, posSpinCount_eq_coordU_add sizes ref σ' i,
    (h i).1, (h i).2]

/-- The Gibbs weight vector `gibbsVec sizes β` is constant on every fiber of `configToTwoMCoord`. -/
theorem gibbsVec_eq_of_configToTwoMCoord_eq {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    {ref σ σ' : Config sizes}
    (h : configToTwoMCoord sizes ref σ = configToTwoMCoord sizes ref σ') :
    gibbsVec sizes β σ = gibbsVec sizes β σ' := by
  have hmag := configToMagState_eq_of_configToTwoMCoord_eq sizes h
  obtain ⟨π₁, hπ₁⟩ := exists_blockPermConfig_eq_canon sizes σ
  obtain ⟨π₂, hπ₂⟩ := exists_blockPermConfig_eq_canon sizes σ'
  calc gibbsVec sizes β σ = gibbsVec sizes β (blockPermConfig π₁ σ) :=
        (gibbsVec_blockPermConfig π₁ β σ).symm
    _ = gibbsVec sizes β (canonConfigOfMagState sizes (configToMagState sizes σ)) := by rw [hπ₁]
    _ = gibbsVec sizes β (canonConfigOfMagState sizes (configToMagState sizes σ')) := by rw [hmag]
    _ = gibbsVec sizes β (blockPermConfig π₂ σ') := by rw [← hπ₂]
    _ = gibbsVec sizes β σ' := gibbsVec_blockPermConfig π₂ β σ'

private lemma card_pair_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (ref σ : Config sizes) (i : Fin m) (b : Bool) :
    (Finset.univ.filter fun v : Fin (sizes i) ↦
        blockPermConfig π σ ⟨i, v⟩ = b ∧ blockPermConfig π ref ⟨i, v⟩ = b).card =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = b ∧ ref ⟨i, v⟩ = b).card := by
  simp only [blockPermConfig_apply]
  refine Finset.card_bij (fun v _ ↦ π i v)
    (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ (π i).injective h) (fun w hw ↦ ⟨(π i).symm w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩)

@[simp, grind =]
theorem coordU_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (ref σ : Config sizes) (i : Fin m) :
    coordU sizes (blockPermConfig π ref) (blockPermConfig π σ) i = coordU sizes ref σ i :=
  card_pair_blockPermConfig π ref σ i true

@[simp, grind =]
theorem coordV_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (ref σ : Config sizes) (i : Fin m) :
    coordV sizes (blockPermConfig π ref) (blockPermConfig π σ) i = coordV sizes ref σ i :=
  card_pair_blockPermConfig π ref σ i false

@[simp, grind =]
theorem configToTwoMCoord_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (ref σ : Config sizes) :
    configToTwoMCoord sizes (blockPermConfig π ref) (blockPermConfig π σ) =
      configToTwoMCoord sizes ref σ := by
  ext i
  · exact coordU_blockPermConfig π ref σ i
  · exact coordV_blockPermConfig π ref σ i

private lemma exists_partPerm_of_coord_eq {m : ℕ} (sizes : Fin m → ℕ) (ref σ σ' : Config sizes)
    (i : Fin m) (hU : coordU sizes ref σ i = coordU sizes ref σ' i)
    (hV : coordV sizes ref σ i = coordV sizes ref σ' i) :
    ∃ g : Equiv.Perm (Fin (sizes i)),
      (∀ v : Fin (sizes i), ref ⟨i, g v⟩ = ref ⟨i, v⟩) ∧
        (∀ v : Fin (sizes i), σ ⟨i, g v⟩ = σ' ⟨i, v⟩) := by
  let f₁ : Fin (sizes i) → Bool × Bool := fun v ↦ (σ' ⟨i, v⟩, ref ⟨i, v⟩)
  let f₂ : Fin (sizes i) → Bool × Bool := fun v ↦ (σ ⟨i, v⟩, ref ⟨i, v⟩)
  have hcard : ∀ q : Bool × Bool,
      Fintype.card {v : Fin (sizes i) // f₁ v = q} =
        Fintype.card {v : Fin (sizes i) // f₂ v = q} := by
    rintro ⟨b₁, b₂⟩; rw [Fintype.card_subtype, Fintype.card_subtype]
    have hfilt (η : Config sizes) :
        (Finset.univ.filter fun v : Fin (sizes i) ↦ (η ⟨i, v⟩, ref ⟨i, v⟩) = (b₁, b₂)) =
          Finset.univ.filter fun v : Fin (sizes i) ↦ η ⟨i, v⟩ = b₁ ∧ ref ⟨i, v⟩ = b₂ := by
      ext v; simp
    change (Finset.univ.filter fun v : Fin (sizes i) ↦ (σ' ⟨i, v⟩, ref ⟨i, v⟩) = (b₁, b₂)).card =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ (σ ⟨i, v⟩, ref ⟨i, v⟩) = (b₁, b₂)).card
    rw [hfilt σ', hfilt σ]
    cases b₁ <;> cases b₂
    · exact (coordV_def sizes ref σ' i).symm.trans (hV.symm.trans (coordV_def sizes ref σ i))
    · change (quadB sizes ref σ' i).card = (quadB sizes ref σ i).card
      rw [card_quadB, card_quadB, hU]
    · change (quadC sizes ref σ' i).card = (quadC sizes ref σ i).card
      rw [card_quadC, card_quadC, hV]
    · exact (coordU_def sizes ref σ' i).symm.trans (hU.symm.trans (coordU_def sizes ref σ i))
  let e : (q : Bool × Bool) →
      {v : Fin (sizes i) // f₁ v = q} ≃ {v : Fin (sizes i) // f₂ v = q} :=
    fun q ↦ Classical.choice ⟨Fintype.equivOfCardEq (hcard q)⟩
  let g : Equiv.Perm (Fin (sizes i)) :=
    (Equiv.sigmaFiberEquiv f₁).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f₂))
  have hfg : ∀ v : Fin (sizes i), f₂ (g v) = f₁ v := fun v ↦ by
    dsimp only [g, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
    exact (e (f₁ v) ((Equiv.sigmaFiberEquiv f₁).symm v).2).2
  exact ⟨g, fun v ↦ congrArg Prod.snd (hfg v), fun v ↦ congrArg Prod.fst (hfg v)⟩

/-- **Transitivity of reference-stabilizing within-block permutations on $2m$-coordinate
fibers**. -/
theorem exists_blockPermConfig_eq_of_configToTwoMCoord_eq {m : ℕ} (sizes : Fin m → ℕ)
    {ref σ σ' : Config sizes}
    (h : configToTwoMCoord sizes ref σ = configToTwoMCoord sizes ref σ') :
    ∃ π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i)),
      blockPermConfig π ref = ref ∧ blockPermConfig π σ = σ' := by
  rw [configToTwoMCoord_eq_iff] at h
  choose π hπ_ref hπ_map using fun i ↦
    exists_partPerm_of_coord_eq sizes ref σ σ' i (h i).1 (h i).2
  exact ⟨π, funext fun ⟨i, v⟩ ↦ hπ_ref i v, funext fun ⟨i, v⟩ ↦ hπ_map i v⟩

/-- Stationary distribution $\nu$ of the $2m$-coordinate chain on `TwoMCoord sizes`. -/
noncomputable def twoMCoordStatVec {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    TwoMCoord sizes → ℝ :=
  pushforwardVec (configToTwoMCoord sizes ref) (gibbsVec sizes β)

theorem twoMCoordStatVec_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    twoMCoordStatVec sizes β ref =
      pushforwardVec (configToTwoMCoord sizes ref) (gibbsVec sizes β) := rfl

@[simp, grind =]
theorem twoMCoordStatVec_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes)
    (u : TwoMCoord sizes) :
    twoMCoordStatVec sizes β ref u =
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ configToTwoMCoord sizes ref σ = u), gibbsVec sizes β σ :=
  rfl

theorem isProbDist_twoMCoordStatVec {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    IsProbDist (twoMCoordStatVec sizes β ref) :=
  isProbDist_pushforwardVec (configToTwoMCoord sizes ref) (isProbDist_gibbsVec sizes β)

/-- Lumped transition matrix of the $2m$-coordinate chain on `TwoMCoord sizes`. -/
noncomputable def twoMCoordMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    Matrix (TwoMCoord sizes) (TwoMCoord sizes) ℝ :=
  Matrix.of fun u u' ↦
    let F := Finset.univ.filter fun σ : Config sizes ↦ configToTwoMCoord sizes ref σ = u
    if F.card = 0 then (if u = u' then 1 else 0)
    else (F.card : ℝ)⁻¹ *
      ∑ σ ∈ F, ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
        glauberMatrix sizes β σ τ

theorem twoMCoordMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    twoMCoordMatrix sizes β ref = Matrix.of fun u u' ↦
      let F := Finset.univ.filter fun σ : Config sizes ↦ configToTwoMCoord sizes ref σ = u
      if F.card = 0 then (if u = u' then 1 else 0)
      else (F.card : ℝ)⁻¹ *
        ∑ σ ∈ F,
          ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
            glauberMatrix sizes β σ τ := rfl

/-- Fiber-sum invariance for configurations with the same $2m$-coordinates. -/
theorem sum_glauberMatrix_twoMCoord_fiber_eq_of_eq {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    {ref σ₁ σ₂ : Config sizes}
    (h : configToTwoMCoord sizes ref σ₁ = configToTwoMCoord sizes ref σ₂) (u' : TwoMCoord sizes) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
        glauberMatrix sizes β σ₁ τ =
      ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
        glauberMatrix sizes β σ₂ τ := by
  obtain ⟨π, hπ_ref, hπ_map⟩ := exists_blockPermConfig_eq_of_configToTwoMCoord_eq sizes h.symm
  rw [← hπ_map]
  refine Finset.sum_bij (fun τ _ ↦ (blockPermConfigEquiv π).symm τ) ?_
    (fun _ _ _ _ heq ↦ (blockPermConfigEquiv π).symm.injective heq) ?_ ?_
  · intro τ hτ
    have hinv : blockPermConfig π ((blockPermConfigEquiv π).symm τ) = τ :=
      (blockPermConfigEquiv π).apply_symm_apply τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    calc configToTwoMCoord sizes ref ((blockPermConfigEquiv π).symm τ)
        = configToTwoMCoord sizes (blockPermConfig π ref)
            (blockPermConfig π ((blockPermConfigEquiv π).symm τ)) :=
            (configToTwoMCoord_blockPermConfig π ref _).symm
      _ = u' := by rw [hπ_ref, hinv, hτ]
  · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
    refine ⟨blockPermConfig π τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (blockPermConfigEquiv π).symm_apply_apply τ'⟩
    calc configToTwoMCoord sizes ref (blockPermConfig π τ')
        = configToTwoMCoord sizes (blockPermConfig π ref) (blockPermConfig π τ') := by rw [hπ_ref]
      _ = u' := by rw [configToTwoMCoord_blockPermConfig, hτ']
  · intro τ _
    have hinv : blockPermConfig π ((blockPermConfigEquiv π).symm τ) = τ :=
      (blockPermConfigEquiv π).apply_symm_apply τ
    calc glauberMatrix sizes β (blockPermConfig π σ₂) τ
        = glauberMatrix sizes β (blockPermConfig π σ₂)
            (blockPermConfig π ((blockPermConfigEquiv π).symm τ)) := by rw [hinv]
      _ = glauberMatrix sizes β σ₂ ((blockPermConfigEquiv π).symm τ) :=
          glauberMatrix_blockPermConfig π β σ₂ _

/-- **Exact lumpability of the $2m$-coordinate chain**. -/
theorem sum_glauberMatrix_fiber_eq_twoMCoordMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref σ : Config sizes) (u' : TwoMCoord sizes) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
        glauberMatrix sizes β σ τ =
      twoMCoordMatrix sizes β ref (configToTwoMCoord sizes ref σ) u' := by
  rw [twoMCoordMatrix_def, Matrix.of_apply]
  set F := Finset.univ.filter
    fun η : Config sizes ↦ configToTwoMCoord sizes ref η = configToTwoMCoord sizes ref σ
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩⟩
  simp only [Nat.ne_of_gt hpos, ↓reduceIte]
  have hconst :
      ∑ η ∈ F, ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
          glauberMatrix sizes β η τ = (F.card : ℝ) *
        ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
          glauberMatrix sizes β σ τ := by
    rw [Finset.sum_congr rfl fun η hη ↦
      sum_glauberMatrix_twoMCoord_fiber_eq_of_eq sizes β (Finset.mem_filter.mp hη).2 u',
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hpos).ne']

/-- `twoMCoordMatrix sizes β ref` is row-stochastic whenever `0 < totalVertices sizes`. -/
theorem isStochasticMatrix_twoMCoordMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    IsStochasticMatrix (twoMCoordMatrix sizes β ref) := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  refine ⟨fun u u' ↦ ?_, fun u ↦ ?_⟩
  · rw [twoMCoordMatrix_def, Matrix.of_apply]
    by_cases h0 : (Finset.univ.filter fun σ : Config sizes ↦
        configToTwoMCoord sizes ref σ = u).card = 0
    · simp only [h0, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h0, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ hP.nonneg σ τ)
  · set F := Finset.univ.filter fun σ : Config sizes ↦ configToTwoMCoord sizes ref σ = u
    rcases F.eq_empty_or_nonempty with hE | ⟨σ₀, hσ₀⟩
    · have hcard : F.card = 0 := by simp [hE]
      simp only [twoMCoordMatrix_def, Matrix.of_apply, F, hcard, ↓reduceIte]; simp
    · rw [← (Finset.mem_filter.mp hσ₀).2]
      simp_rw [← sum_glauberMatrix_fiber_eq_twoMCoordMatrix sizes β ref σ₀]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      exact hP.row_sum σ₀

/-- Multi-step lumpability of the $2m$-coordinate chain. -/
theorem pushforwardVec_pow_glauberMatrix_eq_pow_twoMCoordMatrix {m : ℕ} (sizes : Fin m → ℕ)
    (β : ℝ) (ref σ : Config sizes) (t : ℕ) :
    pushforwardVec (configToTwoMCoord sizes ref) ((glauberMatrix sizes β ^ t) σ) =
      (twoMCoordMatrix sizes β ref ^ t) (configToTwoMCoord sizes ref σ) := by
  induction t generalizing σ with
  | zero =>
    ext u'; simp only [pushforwardVec_apply, pow_zero]
    by_cases hu : configToTwoMCoord sizes ref σ = u'
    · subst hu; rw [Matrix.one_apply_eq, Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne; simp [Matrix.one_apply_ne hne.symm]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩)).elim
    · rw [Matrix.one_apply_ne hu]
      exact Finset.sum_eq_zero fun τ hτ ↦
        Matrix.one_apply_ne (fun h ↦ hu (h ▸ (Finset.mem_filter.mp hτ).2))
  | succ t ih =>
    ext u'; simp only [pushforwardVec_apply]
    rw [pow_succ', pow_succ', Matrix.mul_apply]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    have hstep (η : Config sizes) :
        ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
            glauberMatrix sizes β σ η * (glauberMatrix sizes β ^ t) η τ =
          glauberMatrix sizes β σ η *
            (twoMCoordMatrix sizes β ref ^ t) (configToTwoMCoord sizes ref η) u' := by
      rw [← Finset.mul_sum]; exact congrArg (glauberMatrix sizes β σ η * ·) (congrFun (ih η) u')
    simp_rw [hstep]
    rw [← Finset.sum_fiberwise_of_maps_to (g := configToTwoMCoord sizes ref) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) (fun η ↦ glauberMatrix sizes β σ η *
        (twoMCoordMatrix sizes β ref ^ t) (configToTwoMCoord sizes ref η) u')]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst :
        ∑ η ∈ Finset.univ.filter (fun η : Config sizes ↦ configToTwoMCoord sizes ref η = r),
            glauberMatrix sizes β σ η *
              (twoMCoordMatrix sizes β ref ^ t) (configToTwoMCoord sizes ref η) u' =
          (∑ η ∈ Finset.univ.filter (fun η : Config sizes ↦ configToTwoMCoord sizes ref η = r),
            glauberMatrix sizes β σ η) * (twoMCoordMatrix sizes β ref ^ t) r u' := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun η hη ↦ by rw [(Finset.mem_filter.mp hη).2]
    rw [hconst, sum_glauberMatrix_fiber_eq_twoMCoordMatrix]

/-- `twoMCoordStatVec sizes β ref` is stationary for `twoMCoordMatrix sizes β ref`. -/
theorem isStationaryMeasure_twoMCoordMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    IsStationaryMeasure (twoMCoordMatrix sizes β ref) (twoMCoordStatVec sizes β ref) := by
  have hstat := isStationaryMeasure_glauberMatrix hn β
  ext u'; simp only [Matrix.vecMul, dotProduct, twoMCoordStatVec_apply]
  have hterm (u : TwoMCoord sizes) :
      (∑ σ ∈ Finset.univ.filter (fun σ ↦ configToTwoMCoord sizes ref σ = u), gibbsVec sizes β σ) *
          twoMCoordMatrix sizes β ref u u' =
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ configToTwoMCoord sizes ref σ = u),
          gibbsVec sizes β σ *
            ∑ τ ∈ Finset.univ.filter (fun τ ↦ configToTwoMCoord sizes ref τ = u'),
              glauberMatrix sizes β σ τ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [← (Finset.mem_filter.mp hσ).2, ← sum_glauberMatrix_fiber_eq_twoMCoordMatrix]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ congrFun hstat τ

/-- The `ℝ≥0`-valued row-stochastic matrix associated with `twoMCoordMatrix sizes β ref`. -/
noncomputable def twoMCoordRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    Matrix.rowStochastic ℝ≥0 (TwoMCoord sizes) :=
  ⟨Matrix.of fun u u' ↦ Real.toNNReal (twoMCoordMatrix sizes β ref u u'),
    mem_rowStochastic_toNNReal (isStochasticMatrix_twoMCoordMatrix hn β ref)⟩

@[simp, grind =]
theorem twoMCoordRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) (u u' : TwoMCoord sizes) :
    ((twoMCoordRowStochastic hn β ref).val u u' : ℝ) = twoMCoordMatrix sizes β ref u u' :=
  Real.coe_toNNReal _ ((isStochasticMatrix_twoMCoordMatrix hn β ref).nonneg u u')

/-- Markov transition kernel on `TwoMCoord sizes` induced by `twoMCoordRowStochastic`. -/
noncomputable def twoMCoordKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    Kernel (TwoMCoord sizes) (TwoMCoord sizes) :=
  Matrix.rowStochastic.toKernel (twoMCoordRowStochastic hn β ref)

theorem twoMCoordKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    twoMCoordKernel hn β ref =
      Matrix.rowStochastic.toKernel (twoMCoordRowStochastic hn β ref) := rfl

instance instIsMarkovKernelTwoMCoordKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    IsMarkovKernel (twoMCoordKernel hn β ref) := by rw [twoMCoordKernel_def]; infer_instance

@[simp, grind =]
theorem twoMCoordKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) (u u' : TwoMCoord sizes) :
    twoMCoordKernel hn β ref u {u'} = ENNReal.ofReal (twoMCoordMatrix sizes β ref u u') := by
  rw [twoMCoordKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_twoMCoordMatrix hn β ref).nonneg u u')]
  congr 1; apply NNReal.coe_injective; simp

/-- **Path-space Markov chain law of the $2m$-coordinate chain**. -/
theorem markovChainLaw_map_configToTwoMCoord {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) (ν : Measure (Config sizes))
    [IsFiniteMeasure ν] :
    (markovChainLaw ν (glauberKernel hn β)).map (fun ω n ↦ configToTwoMCoord sizes ref (ω n)) =
      markovChainLaw (ν.map (configToTwoMCoord sizes ref)) (twoMCoordKernel hn β ref) := by
  refine Measure.markovChainLaw_map_comp ν (glauberKernel hn β) (twoMCoordKernel hn β ref)
    (measurable_of_finite _) fun σ ↦ Measure.ext_of_singleton fun u' ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton u'),
    twoMCoordKernel_apply_singleton]
  have hpre : configToTwoMCoord sizes ref ⁻¹' {u'} =
      ⋃ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToTwoMCoord sizes ref τ = u'),
        ({τ} : Set (Config sizes)) := by ext τ; simp
  rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun τ _ ↦ measurableSet_singleton τ)]
  simp_rw [glauberKernel_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ (isStochasticMatrix_glauberMatrix hn β).nonneg σ τ),
    sum_glauberMatrix_fiber_eq_twoMCoordMatrix]

/-- Predicate stating that $\sigma$ is constant on each reference sub-block of `ref`. -/
def IsSubBlockConst {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) : Prop :=
  ∀ i : Fin m, ∀ v w : Fin (sizes i), ref ⟨i, v⟩ = ref ⟨i, w⟩ → σ ⟨i, v⟩ = σ ⟨i, w⟩

theorem isSubBlockConst_def {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) :
    IsSubBlockConst sizes ref σ =
      ∀ i : Fin m, ∀ v w : Fin (sizes i), ref ⟨i, v⟩ = ref ⟨i, w⟩ → σ ⟨i, v⟩ = σ ⟨i, w⟩ := rfl

@[simp, grind =]
theorem isSubBlockConst_iff {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) :
    IsSubBlockConst sizes ref σ ↔
      ∀ i : Fin m, ∀ v w : Fin (sizes i), ref ⟨i, v⟩ = ref ⟨i, w⟩ → σ ⟨i, v⟩ = σ ⟨i, w⟩ := Iff.rfl

theorem isSubBlockConst_self {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) :
    IsSubBlockConst sizes ref ref := fun _ _ _ h ↦ h

theorem isSubBlockConst_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) :
    IsSubBlockConst sizes ref (flipConfig ref) := fun _ _ _ h ↦ by simp [flipConfig_apply, h]

theorem isSubBlockConst_of_block_const {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes)
    {σ : Config sizes} (h : ∀ i : Fin m, ∀ v w : Fin (sizes i), σ ⟨i, v⟩ = σ ⟨i, w⟩) :
    IsSubBlockConst sizes ref σ := fun i v w _ ↦ h i v w

/-- **Unconditional $2m$-coordinate total-variation data processing inequality**. -/
theorem tvDistVec_twoMCoord_le_tvDistVec_pow_glauberMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref σ : Config sizes) (t : ℕ) :
    tvDistVec (pushforwardVec (configToTwoMCoord sizes ref) ((glauberMatrix sizes β ^ t) σ))
        (twoMCoordStatVec sizes β ref) ≤
      tvDistVec ((glauberMatrix sizes β ^ t) σ) (gibbsVec sizes β) := by
  rw [twoMCoordStatVec_def]
  exact tvDistVec_pushforwardVec_le (configToTwoMCoord sizes ref) _ _

/-- **$2m$-coordinate total-variation projection equality** (`\thlabel{totalvariationdistance}` in
`arXiv:2102.05279`, repaired with `IsSubBlockConst sizes ref σ`). -/
theorem tvDistVec_pow_glauberMatrix_eq_twoMCoord {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    {ref σ : Config sizes} (hconst : IsSubBlockConst sizes ref σ) (t : ℕ) :
    tvDistVec ((glauberMatrix sizes β ^ t) σ) (gibbsVec sizes β) =
      tvDistVec (pushforwardVec (configToTwoMCoord sizes ref) ((glauberMatrix sizes β ^ t) σ))
        (twoMCoordStatVec sizes β ref) := by
  rw [twoMCoordStatVec_def]
  refine Matrix.tvDistVec_pow_eq_pushforward_of_symmetry (configToTwoMCoord sizes ref) σ
    (fun x y hxy ↦ gibbsVec_eq_of_configToTwoMCoord_eq sizes β hxy) (fun x y hxy ↦ ?_) t
  obtain ⟨π, hπ_ref, hπ_xy⟩ := exists_blockPermConfig_eq_of_configToTwoMCoord_eq sizes hxy
  refine ⟨blockPermConfigEquiv π, ?_, hπ_xy, fun a b ↦ glauberMatrix_blockPermConfig π β a b⟩
  ext ⟨i, v⟩; exact hconst i (π i v) v (congrFun hπ_ref ⟨i, v⟩)

/-- **Self-reference $2m$-coordinate total-variation equality** (the $\tilde\sigma = \sigma$ case
used in `\thlabel{upperbound}` of `arXiv:2102.05279`). -/
theorem tvDistVec_pow_glauberMatrix_eq_twoMCoord_self {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ : Config sizes) (t : ℕ) :
    tvDistVec ((glauberMatrix sizes β ^ t) σ) (gibbsVec sizes β) =
      tvDistVec (pushforwardVec (configToTwoMCoord sizes σ) ((glauberMatrix sizes β ^ t) σ))
        (twoMCoordStatVec sizes β σ) :=
  tvDistVec_pow_glauberMatrix_eq_twoMCoord sizes β (isSubBlockConst_self sizes σ) t

private lemma tvDistVec_pushforwardVec_lt_of_opposite_signs {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] (φ : S → T) {μ ν : S → ℝ} {x₁ x₂ : S} (hφ : φ x₁ = φ x₂)
    (hpos : 0 < μ x₁ - ν x₁) (hneg : μ x₂ - ν x₂ < 0) :
    tvDistVec (pushforwardVec φ μ) (pushforwardVec φ ν) < tvDistVec μ ν := by
  classical
  have hne : x₁ ≠ x₂ := fun h ↦ by subst h; linarith
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ |μ x - ν x|)]
  refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨φ x₁, Finset.mem_univ _, ?_⟩
  · simp only [pushforwardVec_apply, ← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  · simp only [pushforwardVec_apply, ← Finset.sum_sub_distrib]
    set F := Finset.univ.filter fun x : S ↦ φ x = φ x₁
    have hx₁ : x₁ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, rfl⟩
    have hx₂ : x₂ ∈ F.erase x₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hφ.symm⟩⟩
    set R := (F.erase x₁).erase x₂
    have hsum1 : ∑ x ∈ F, (μ x - ν x) = (μ x₁ - ν x₁) + (μ x₂ - ν x₂) + ∑ x ∈ R, (μ x - ν x) := by
      rw [← Finset.add_sum_erase _ _ hx₁, ← Finset.add_sum_erase _ _ hx₂, add_assoc]
    have hsum2 : ∑ x ∈ F, |μ x - ν x| = |μ x₁ - ν x₁| + |μ x₂ - ν x₂| + ∑ x ∈ R, |μ x - ν x| := by
      rw [← Finset.add_sum_erase _ _ hx₁, ← Finset.add_sum_erase _ _ hx₂, add_assoc]
    have hstrict : |(μ x₁ - ν x₁) + (μ x₂ - ν x₂)| < |μ x₁ - ν x₁| + |μ x₂ - ν x₂| := by
      rw [abs_of_pos hpos, abs_of_neg hneg, abs_lt]; exact ⟨by linarith, by linarith⟩
    have htri := abs_add_le ((μ x₁ - ν x₁) + (μ x₂ - ν x₂)) (∑ x ∈ R, (μ x - ν x))
    have hR := Finset.abs_sum_le_sum_abs (fun x ↦ μ x - ν x) R
    rw [hsum1, hsum2]; linarith

/-- **Counterexample to unguarded `\thlabel{totalvariationdistance}` (`arXiv:2102.05279`)**:
on $K_{2, 2}$ at $\beta = 1 < \beta_{\mathrm{cr}} = 2$, when `¬ IsSubBlockConst ![2, 2] ref σ`
the $2m$-coordinate total-variation equality fails at both $t = 0$ and $t = 1$. -/
theorem exists_counterexample_totalvariationdistance_nonconst :
    totalVertices ![2, 2] = 4 ∧
      (∀ i : Fin 2, partProp ![2, 2] i = 1 / 2) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < betaCr (partProp ![2, 2]) ∧
      ∃ ref σ : Config ![2, 2],
        ¬ IsSubBlockConst ![2, 2] ref σ ∧
          tvDistVec ((glauberMatrix ![2, 2] 1 ^ 0) σ) (gibbsVec ![2, 2] 1) ≠
            tvDistVec (pushforwardVec (configToTwoMCoord ![2, 2] ref)
              ((glauberMatrix ![2, 2] 1 ^ 0) σ)) (twoMCoordStatVec ![2, 2] 1 ref) ∧
          tvDistVec ((glauberMatrix ![2, 2] 1 ^ 1) σ) (gibbsVec ![2, 2] 1) ≠
            tvDistVec (pushforwardVec (configToTwoMCoord ![2, 2] ref)
              ((glauberMatrix ![2, 2] 1 ^ 1) σ)) (twoMCoordStatVec ![2, 2] 1 ref) := by
  have hn4 : totalVertices ![2, 2] = 4 := by simp [totalVertices_def, Fin.sum_univ_two]
  have hp : ∀ i : Fin 2, partProp ![2, 2] i = 1 / 2 := fun i ↦ by
    rw [partProp_def, hn4]; fin_cases i <;> norm_num
  have hp_pos : ∀ i : Fin 2, 0 < partProp ![2, 2] i := fun i ↦ by rw [hp i]; norm_num
  have hbetaCr : betaCr (partProp ![2, 2]) = 2 := by
    rw [betaCr_eq_inv_invBetaCr (by omega) hp_pos]
    have hsum := sum_div_invBetaCr_add_eq_one (by omega) hp_pos
    rw [Fin.sum_univ_two, hp 0, hp 1] at hsum
    have h2 : (1 / 2 : ℝ) / (invBetaCr (partProp ![2, 2]) + 1 / 2) +
        (1 / 2 : ℝ) / (invBetaCr (partProp ![2, 2]) + 1 / 2) =
        1 / (invBetaCr (partProp ![2, 2]) + 1 / 2) := by ring
    rw [h2, one_div, inv_eq_one] at hsum
    have hinv : invBetaCr (partProp ![2, 2]) = 1 / 2 := by linarith
    rw [hinv]; norm_num
  refine ⟨hn4, hp, zero_lt_one, by rw [hbetaCr]; norm_num, ?_⟩
  let ref : Config ![2, 2] := fun _ ↦ true
  let σ : Config ![2, 2] := fun u ↦ decide (u.1 = 1 ∨ u.2.1 = 0)
  let π₀ : ∀ i : Fin 2, Equiv.Perm (Fin (![2, 2] i))
    | 0 => Equiv.swap (0 : Fin 2) (1 : Fin 2)
    | 1 => Equiv.refl (Fin 2)
  let σ₂ : Config ![2, 2] := blockPermConfig π₀ σ
  have hnot_const : ¬ IsSubBlockConst ![2, 2] ref σ := fun hc ↦ by
    have h := hc 0 (0 : Fin 2) (1 : Fin 2) rfl; revert h; decide
  have hcoord : configToTwoMCoord ![2, 2] ref σ = configToTwoMCoord ![2, 2] ref σ₂ := by
    have href : blockPermConfig π₀ ref = ref := rfl
    calc configToTwoMCoord ![2, 2] ref σ
        = configToTwoMCoord ![2, 2] (blockPermConfig π₀ ref) (blockPermConfig π₀ σ) :=
            (configToTwoMCoord_blockPermConfig π₀ ref σ).symm
      _ = configToTwoMCoord ![2, 2] ref σ₂ := by rw [href]
  have hg_pos : 0 < gibbsVec ![2, 2] 1 σ := gibbsVec_pos ![2, 2] 1 σ
  have hg_eq2 : gibbsVec ![2, 2] 1 σ₂ = gibbsVec ![2, 2] 1 σ := gibbsVec_blockPermConfig π₀ 1 σ
  have hg_lt_quarter : gibbsVec ![2, 2] 1 σ < 1 / 4 := by
    let S : Finset (Config ![2, 2]) := {σ, σ₂, flipConfig σ, flipConfig σ₂}
    have hsub : S ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ S)).mpr ⟨ref, Finset.mem_univ _, by decide⟩
    obtain ⟨η, -, hη_not⟩ := Finset.exists_of_ssubset hsub
    have hsumS : ∑ τ ∈ S, gibbsVec ![2, 2] 1 τ = 4 * gibbsVec ![2, 2] 1 σ := by
      have hval : ∀ τ ∈ S, gibbsVec ![2, 2] 1 τ = gibbsVec ![2, 2] 1 σ := fun τ hτ ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
        rcases hτ with rfl | rfl | rfl | rfl
        · rfl
        · exact hg_eq2
        · exact gibbsVec_flipConfig ![2, 2] 1 σ
        · rw [gibbsVec_flipConfig, hg_eq2]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, show S.card = 4 by decide, nsmul_eq_mul]
      norm_num
    have hle1 : ∑ τ ∈ insert η S, gibbsVec ![2, 2] 1 τ ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun τ _ _ ↦ (gibbsVec_pos ![2, 2] 1 τ).le).trans_eq
        (isProbDist_gibbsVec ![2, 2] 1).sum_eq_one
    rw [Finset.sum_insert hη_not, hsumS] at hle1; linarith [gibbsVec_pos ![2, 2] 1 η]
  have hne_σ₂ : σ ≠ σ₂ := by decide
  have ht0 : tvDistVec ((glauberMatrix ![2, 2] 1 ^ 0) σ) (gibbsVec ![2, 2] 1) ≠
      tvDistVec (pushforwardVec (configToTwoMCoord ![2, 2] ref)
        ((glauberMatrix ![2, 2] 1 ^ 0) σ)) (twoMCoordStatVec ![2, 2] 1 ref) := by
    rw [twoMCoordStatVec_def]
    refine (tvDistVec_pushforwardVec_lt_of_opposite_signs (configToTwoMCoord ![2, 2] ref) hcoord
      ?_ ?_).ne'
    · simp only [pow_zero, Matrix.one_apply_eq]; linarith
    · simp only [pow_zero, Matrix.one_apply_ne hne_σ₂, hg_eq2]; linarith
  have ht1 : tvDistVec ((glauberMatrix ![2, 2] 1 ^ 1) σ) (gibbsVec ![2, 2] 1) ≠
      tvDistVec (pushforwardVec (configToTwoMCoord ![2, 2] ref)
        ((glauberMatrix ![2, 2] 1 ^ 1) σ)) (twoMCoordStatVec ![2, 2] 1 ref) := by
    rw [twoMCoordStatVec_def]
    refine (tvDistVec_pushforwardVec_lt_of_opposite_signs (configToTwoMCoord ![2, 2] ref) hcoord
      ?_ ?_).ne'
    · rw [pow_one, glauberMatrix_def, Matrix.uniformizedChain_apply, Matrix.one_apply_eq,
        isingGlauberGenerator_diag, hn4]
      have h00 : σ ⟨0, (0 : Fin 2)⟩ = true := by decide
      have h01 : σ ⟨0, (1 : Fin 2)⟩ = false := by decide
      have h10 : σ ⟨1, (0 : Fin 2)⟩ = true := by decide
      have h11 : σ ⟨1, (1 : Fin 2)⟩ = true := by decide
      have hmf0 : meanField ![2, 2] σ 0 = 1 / 2 := by
        rw [meanField_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
          Finset.sum_singleton, blockMag_def, hn4]
        have hs : (∑ v : Fin (![2, 2] 1), isingSpin (σ ⟨1, v⟩)) =
            isingSpin (σ ⟨1, (0 : Fin 2)⟩) + isingSpin (σ ⟨1, (1 : Fin 2)⟩) :=
          Fin.sum_univ_two (fun v : Fin 2 ↦ isingSpin (σ ⟨1, v⟩))
        rw [hs, h10, h11]; norm_num
      have hmf1 : meanField ![2, 2] σ 1 = 0 := by
        rw [meanField_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
          Finset.sum_singleton, blockMag_def, hn4]
        have hs : (∑ v : Fin (![2, 2] 0), isingSpin (σ ⟨0, v⟩)) =
            isingSpin (σ ⟨0, (0 : Fin 2)⟩) + isingSpin (σ ⟨0, (1 : Fin 2)⟩) :=
          Fin.sum_univ_two (fun v : Fin 2 ↦ isingSpin (σ ⟨0, v⟩))
        rw [hs, h00, h01]; norm_num
      have hsum_rates : ∑ v : MultipartiteVertex ![2, 2],
          isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ v = 2 := by
        rw [Fintype.sum_sigma, Fin.sum_univ_two]
        have hs0 : (∑ v : Fin (![2, 2] 0),
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨0, v⟩) =
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨0, (0 : Fin 2)⟩ +
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨0, (1 : Fin 2)⟩ :=
          Fin.sum_univ_two (fun v : Fin 2 ↦
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨0, v⟩)
        have hs1 : (∑ v : Fin (![2, 2] 1),
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨1, v⟩) =
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨1, (0 : Fin 2)⟩ +
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨1, (1 : Fin 2)⟩ :=
          Fin.sum_univ_two (fun v : Fin 2 ↦
            isingGlauberFlipRate 1 (multipartiteCoupling ![2, 2]) 0 σ ⟨1, v⟩)
        rw [hs0, hs1,
          isingGlauberFlipRate_multipartite ![2, 2] 1 σ 0 (0 : Fin 2),
          isingGlauberFlipRate_multipartite ![2, 2] 1 σ 0 (1 : Fin 2),
          isingGlauberFlipRate_multipartite ![2, 2] 1 σ 1 (0 : Fin 2),
          isingGlauberFlipRate_multipartite ![2, 2] 1 σ 1 (1 : Fin 2),
          hmf0, hmf1, h00, h01, h10, h11]
        simp only [↓reduceIte, Bool.false_eq_true, rMinus_zero]
        linarith [rPlus_add_rMinus 1 (1 / 2)]
      rw [hsum_rates]; push_cast; linarith
    · have hham : 2 ≤ hammingDist σ σ₂ := by decide
      rw [pow_one, glauberMatrix_def,
        uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist _ _ _ _ hham, hg_eq2]
      linarith
  exact ⟨ref, σ, hnot_const, ht0, ht1⟩

end TwoMCoordChain

end Papers.arxiv_2102_05279
