module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Spatial Parrondo Games and Interacting Particle System Definitions

This module defines the finite circular state spaces, relabeled intervals, local configuration
transitions, jump rates, discrete-time Markov transition matrices, finite-volume and
infinite-volume generators, and equilibrium mean profit observables for spatial Parrondo games
with spatially dependent game $A'$ and neighbor-dependent game $B$.

## Main declarations

- `Papers.arxiv_2101_01778.leftIndex`, `Papers.arxiv_2101_01778.rightIndex`,
  `Papers.arxiv_2101_01778.playerFinset`, `Papers.arxiv_2101_01778.PlayerSite`,
  `Papers.arxiv_2101_01778.circPred`, `Papers.arxiv_2101_01778.circSucc`: circular relabeling
  interval $\{l_N, \dots, r_N\} \subseteq \mathbb{Z}$ and cyclic neighbor maps.
- `Papers.arxiv_2101_01778.embedConfig`, `Papers.arxiv_2101_01778.psiN`: boundary-padded
  configuration embedding $\Sigma_N \to \Sigma$ and observable pullback $\psi_N$.
- `Papers.arxiv_2101_01778.flipAt`, `Papers.arxiv_2101_01778.transferInf`,
  `Papers.arxiv_2101_01778.transferFin`: single-site spin flip $\eta_x$ and directed two-site
  transfers $\eta^{x, \pm 1}$.
- `Papers.arxiv_2101_01778.neighborCodeInf`, `Papers.arxiv_2101_01778.neighborCodeFin`,
  `Papers.arxiv_2101_01778.rateAPrimeInf`, `Papers.arxiv_2101_01778.rateBInf`,
  `Papers.arxiv_2101_01778.rateBFin`: neighbor index $m_x(\eta) \in \{0, 1, 2, 3\}$ and flip
  rates $c'(x, \eta)$, $c(x, \eta)$.
- `Papers.arxiv_2101_01778.transMatAPrime`, `Papers.arxiv_2101_01778.transMatB`,
  `Papers.arxiv_2101_01778.transMatCPrime`: one-step transition matrices $\mathbf{P}_{A'}$,
  $\mathbf{P}_B$, and $\mathbf{P}_{C'}$ on $\Sigma_N$.
- `Papers.arxiv_2101_01778.discGenAPrime`, `Papers.arxiv_2101_01778.discGenB`,
  `Papers.arxiv_2101_01778.discGenCPrime`, `Papers.arxiv_2101_01778.discGenPeriodic`,
  `Papers.arxiv_2101_01778.infGenAPrime`, `Papers.arxiv_2101_01778.infGenAPrimeTwoSided`,
  `Papers.arxiv_2101_01778.infGenB`, `Papers.arxiv_2101_01778.infGenCPrime`: finite-volume
  and infinite-volume generators.
- `Papers.arxiv_2101_01778.ergodicityCondition`, `Papers.arxiv_2101_01778.meanProfitRandomFin`,
  `Papers.arxiv_2101_01778.meanProfitInf`, `Papers.arxiv_2101_01778.meanProfitPeriodicFin`:
  ergodicity parameter inequality and mean profit per turn observables.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`):
- ``, ``: `leftIndex`, `rightIndex`, `playerFinset`, `PlayerSite`,
  `circPred`, `circSucc`, `neighborCodeInf`, `neighborCodeFin`, `transMatAPrime`, `transMatB`.
- ``, ``: `rateAPrimeInf`, `rateBInf`, `rateBFin`.
- ``, ``: `ergodicityCondition`.
- ``, ``, ``, ``:
  `embedConfig`, `psiN`, `discGenAPrime`, `discGenB`, `discGenCPrime`, `discGenPeriodic`,
  `infGenAPrime`, `infGenAPrimeTwoSided`, `infGenB`, `infGenCPrime`, `meanProfitRandomFin`,
  `meanProfitInf`, `meanProfitPeriodicFin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Relabeled circular lattice $\{l_N, \dots, r_N\}$ -/

section Relabeling

/-- Left endpoint $l_N$ of the relabeled $N$-player circular interval: $-N/2$ for even $N$ and
$-(N-1)/2$ for odd $N$. -/
def leftIndex (N : ℕ) : ℤ :=
  if Even N then -((N : ℤ) / 2) else -(((N : ℤ) - 1) / 2)

/-- Right endpoint $r_N$ of the relabeled $N$-player circular interval: $N/2 - 1$ for even $N$ and
$(N-1)/2$ for odd $N$. -/
def rightIndex (N : ℕ) : ℤ :=
  if Even N then (N : ℤ) / 2 - 1 else ((N : ℤ) - 1) / 2

/-- Relation $r_N - l_N + 1 = N$ for every $N \ge 1$. -/
theorem rightIndex_sub_leftIndex_add_one {N : ℕ} (hN : 1 ≤ N) :
    rightIndex N - leftIndex N + 1 = N := by
  unfold leftIndex rightIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven
    push_cast
    omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven
    push_cast
    omega

/-- For $N \ge 1$, the left endpoint satisfies $l_N \le 0$. -/
theorem leftIndex_nonpos {N : ℕ} (hN : 1 ≤ N) : leftIndex N ≤ 0 := by
  unfold leftIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; push_cast; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven; push_cast; omega

/-- For $N \ge 1$, the right endpoint satisfies $0 \le r_N$. -/
theorem rightIndex_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ rightIndex N := by
  unfold rightIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; push_cast; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven; push_cast; omega

/-- For $N \ge 3$, $l_N \le -1$. -/
theorem leftIndex_le_neg_one {N : ℕ} (hN : 3 ≤ N) : leftIndex N ≤ -1 := by
  unfold leftIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; push_cast; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven; push_cast; omega

/-- For $N \ge 3$, $1 \le r_N$. -/
theorem one_le_rightIndex {N : ℕ} (hN : 3 ≤ N) : 1 ≤ rightIndex N := by
  unfold rightIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; push_cast; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven; push_cast; omega

/-- Upper bound $l_N \le -(K + 2)$ whenever $N \ge 2K + 4$. -/
theorem leftIndex_le_of_two_mul_add_four_le {K N : ℕ} (hN : 2 * K + 4 ≤ N) :
    leftIndex N ≤ -((K : ℤ) + 2) := by
  unfold leftIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; push_cast; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven; push_cast; omega

/-- Lower bound $K + 1 \le r_N$ whenever $N \ge 2K + 4$. -/
theorem le_rightIndex_of_two_mul_add_four_le {K N : ℕ} (hN : 2 * K + 4 ≤ N) :
    (K : ℤ) + 1 ≤ rightIndex N := by
  unfold rightIndex
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven; push_cast; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp heven; push_cast; omega

/-- Finite subset $\{l_N, \dots, r_N\} \subseteq \mathbb{Z}$ of player sites. -/
def playerFinset (N : ℕ) : Finset ℤ :=
  Finset.Icc (leftIndex N) (rightIndex N)

/-- Membership in `playerFinset N`. -/
@[simp, grind =]
theorem mem_playerFinset_iff (N : ℕ) (x : ℤ) :
    x ∈ playerFinset N ↔ leftIndex N ≤ x ∧ x ≤ rightIndex N := by
  simp [playerFinset]

/-- Cardinality of `playerFinset N` equals $N$ whenever $1 \le N$. -/
@[simp]
theorem card_playerFinset {N : ℕ} (hN : 1 ≤ N) :
    (playerFinset N).card = N := by
  rw [playerFinset, Int.card_Icc]
  have h := rightIndex_sub_leftIndex_add_one hN
  omega

/-- The site type $\{l_N, \dots, r_N\}$ of the $N$ players arranged in a circle. -/
abbrev PlayerSite (N : ℕ) : Type := {x : ℤ // x ∈ playerFinset N}

/-- `PlayerSite N` is nonempty whenever $1 \le N$. -/
theorem nonempty_playerSite {N : ℕ} (hN : 1 ≤ N) : Nonempty (PlayerSite N) :=
  ⟨⟨0, (mem_playerFinset_iff N 0).mpr ⟨leftIndex_nonpos hN, rightIndex_nonneg hN⟩⟩⟩

/-- Cardinality of `PlayerSite N` equals $N$ whenever $1 \le N$. -/
theorem card_playerSite {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (PlayerSite N) = N := by
  rw [Fintype.card_coe, card_playerFinset hN]

/-- Circular predecessor $x - 1$ on $\{l_N, \dots, r_N\}$ with $l_N - 1 := r_N$. -/
def circPred (N : ℕ) (x : PlayerSite N) : PlayerSite N :=
  if h : x.1 = leftIndex N then
    ⟨rightIndex N, (mem_playerFinset_iff N (rightIndex N)).mpr
      ⟨by have hx := (mem_playerFinset_iff N x.1).mp x.2; omega, le_rfl⟩⟩
  else
    ⟨x.1 - 1, (mem_playerFinset_iff N (x.1 - 1)).mpr
      ⟨by have hx := (mem_playerFinset_iff N x.1).mp x.2; omega,
       by have hx := (mem_playerFinset_iff N x.1).mp x.2; omega⟩⟩

/-- Circular successor $x + 1$ on $\{l_N, \dots, r_N\}$ with $r_N + 1 := l_N$. -/
def circSucc (N : ℕ) (x : PlayerSite N) : PlayerSite N :=
  if h : x.1 = rightIndex N then
    ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
      ⟨le_rfl, by have hx := (mem_playerFinset_iff N x.1).mp x.2; omega⟩⟩
  else
    ⟨x.1 + 1, (mem_playerFinset_iff N (x.1 + 1)).mpr
      ⟨by have hx := (mem_playerFinset_iff N x.1).mp x.2; omega,
       by have hx := (mem_playerFinset_iff N x.1).mp x.2; omega⟩⟩

/-- Circular predecessor and successor are left inverses on `PlayerSite N`. -/
@[simp, grind =]
theorem circPred_circSucc (N : ℕ) (x : PlayerSite N) :
    circPred N (circSucc N x) = x := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  ext
  by_cases h : x.1 = rightIndex N
  · simp [circPred, circSucc, h]
  · have hne : x.1 + 1 ≠ leftIndex N := by omega
    simp [circPred, circSucc, h, hne]

/-- Circular successor and predecessor are right inverses on `PlayerSite N`. -/
@[simp, grind =]
theorem circSucc_circPred (N : ℕ) (x : PlayerSite N) :
    circSucc N (circPred N x) = x := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  ext
  by_cases h : x.1 = leftIndex N
  · simp [circPred, circSucc, h]
  · have hne : x.1 - 1 ≠ rightIndex N := by omega
    simp [circPred, circSucc, h, hne]

/-- When $x \ne l_N$, `circPred N x` has value `x.1 - 1`. -/
theorem circPred_val_of_ne {N : ℕ} (x : PlayerSite N) (hx : x.1 ≠ leftIndex N) :
    (circPred N x).1 = x.1 - 1 := by
  simp [circPred, hx]

/-- When $x = l_N$, `circPred N x` wraps around to `r_N`. -/
theorem circPred_val_of_eq {N : ℕ} (x : PlayerSite N) (hx : x.1 = leftIndex N) :
    (circPred N x).1 = rightIndex N := by
  simp [circPred, hx]

/-- When $x \ne r_N$, `circSucc N x` has value `x.1 + 1`. -/
theorem circSucc_val_of_ne {N : ℕ} (x : PlayerSite N) (hx : x.1 ≠ rightIndex N) :
    (circSucc N x).1 = x.1 + 1 := by
  simp [circSucc, hx]

/-- When $x = r_N$, `circSucc N x` wraps around to `l_N`. -/
theorem circSucc_val_of_eq {N : ℕ} (x : PlayerSite N) (hx : x.1 = rightIndex N) :
    (circSucc N x).1 = leftIndex N := by
  simp [circSucc, hx]

/-- For $3 \le N$, `circPred N x ≠ x`. -/
theorem circPred_ne_self {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) :
    circPred N x ≠ x := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  have hlen := rightIndex_sub_leftIndex_add_one (by omega : 1 ≤ N)
  intro h
  have hv : (circPred N x).1 = x.1 := congrArg Subtype.val h
  unfold circPred at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

/-- For $3 \le N$, `circSucc N x ≠ x`. -/
theorem circSucc_ne_self {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) :
    circSucc N x ≠ x := by
  intro h
  have h1 : circPred N (circSucc N x) = circPred N x := congrArg (circPred N) h
  rw [circPred_circSucc] at h1
  exact circPred_ne_self hN x h1.symm

/-- For $3 \le N$, `circPred N x ≠ circSucc N x`. -/
theorem circPred_ne_circSucc {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) :
    circPred N x ≠ circSucc N x := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  have hlen := rightIndex_sub_leftIndex_add_one (by omega : 1 ≤ N)
  intro h
  have hv : (circPred N x).1 = (circSucc N x).1 := congrArg Subtype.val h
  unfold circPred circSucc at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

end Relabeling

/-! ### Cylinder embedding $\Sigma_N \to \Sigma$ and pullback $\psi_N$ -/

section CylinderEmbedding

/-- Boundary-padded embedding $\Sigma_N \to \Sigma := \mathbb{Z} \to \mathrm{Bool}$ sending
$(\eta(l_N), \dots, \eta(r_N))$ to $(\dots, 1, 1, \eta(l_N), \dots, \eta(r_N), 1, 1, \dots)$. -/
def embedConfig (N : ℕ) (η : PlayerSite N → Bool) (x : ℤ) : Bool :=
  if hx : x ∈ playerFinset N then η ⟨x, hx⟩ else true

/-- Evaluation of `embedConfig` at an interior site $x \in \{l_N, \dots, r_N\}$. -/
@[simp, grind =]
theorem embedConfig_of_mem {N : ℕ} (η : PlayerSite N → Bool) {x : ℤ}
    (hx : x ∈ playerFinset N) :
    embedConfig N η x = η ⟨x, hx⟩ := by
  simp [embedConfig, hx]

/-- Evaluation of `embedConfig` at a `PlayerSite N` index. -/
theorem embedConfig_coe {N : ℕ} (η : PlayerSite N → Bool) (x : PlayerSite N) :
    embedConfig N η x.1 = η x := by
  simp [embedConfig, x.2]

/-- Evaluation of `embedConfig` outside $\{l_N, \dots, r_N\}$ yields `true` ($1$). -/
@[simp, grind =]
theorem embedConfig_of_notMem {N : ℕ} (η : PlayerSite N → Bool) {x : ℤ}
    (hx : x ∉ playerFinset N) :
    embedConfig N η x = true := by
  simp [embedConfig, hx]

/-- `embedConfig N` is continuous for the product topologies on `PlayerSite N → Bool` and
`ℤ → Bool`. -/
@[fun_prop]
theorem continuous_embedConfig (N : ℕ) : Continuous (embedConfig N) := by
  refine continuous_pi fun x ↦ ?_
  by_cases hx : x ∈ playerFinset N
  · have hfn : (fun η : PlayerSite N → Bool ↦ embedConfig N η x) =
        fun η ↦ η ⟨x, hx⟩ := funext fun η ↦ embedConfig_of_mem η hx
    rw [hfn]
    exact continuous_apply (⟨x, hx⟩ : PlayerSite N)
  · have hfn : (fun η : PlayerSite N → Bool ↦ embedConfig N η x) =
        fun _ ↦ true := funext fun η ↦ embedConfig_of_notMem η hx
    rw [hfn]
    exact continuous_const

/-- `embedConfig N` is measurable for the product $\sigma$-algebras. -/
@[fun_prop]
theorem measurable_embedConfig (N : ℕ) : Measurable (embedConfig N) :=
  (continuous_embedConfig N).measurable

/-- Observable pullback $\psi_N : (\Sigma \to \mathbb{R}) \to (\Sigma_N \to \mathbb{R})$ defined by
$(\psi_N f)(\eta) := f(\dots, 1, 1, \eta(l_N), \dots, \eta(r_N), 1, 1, \dots)$. -/
def psiN (N : ℕ) (f : (ℤ → Bool) → ℝ) (η : PlayerSite N → Bool) : ℝ :=
  f (embedConfig N η)

/-- Pointwise evaluation of `psiN`. -/
@[simp, grind =]
theorem psiN_apply (N : ℕ) (f : (ℤ → Bool) → ℝ) (η : PlayerSite N → Bool) :
    psiN N f η = f (embedConfig N η) := by
  simp [psiN]

end CylinderEmbedding

/-! ### Local configuration transitions: single-site flips and directed transfers -/

section ConfigurationTransitions

/-- Single-site spin flip $\eta_x$ flipping coordinate $x$ of $\eta : \alpha \to \mathrm{Bool}$. -/
def flipAt {α : Type*} [DecidableEq α] (x : α) (η : α → Bool) : α → Bool :=
  Function.update η x (!η x)

/-- Evaluation of `flipAt x η` at `x`. -/
@[simp, grind =]
theorem flipAt_self {α : Type*} [DecidableEq α] (x : α) (η : α → Bool) :
    flipAt x η x = !η x := by
  simp [flipAt]

/-- Pointwise evaluation of `flipAt x η` at any `y`. -/
theorem flipAt_apply {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    flipAt x η y = if y = x then !η x else η y := by
  simp [flipAt, Function.update_apply]

/-- Evaluation of `flipAt x η` at $y \ne x$. -/
@[grind =]
theorem flipAt_of_ne {α : Type*} [DecidableEq α] {x y : α} (η : α → Bool) (hyx : y ≠ x) :
    flipAt x η y = η y := by
  simp [flipAt, hyx]

/-- Single-site spin flip `flipAt x` is an involution. -/
@[simp, grind =]
theorem flipAt_flipAt {α : Type*} [DecidableEq α] (x : α) (η : α → Bool) :
    flipAt x (flipAt x η) = η := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [flipAt_of_ne _ hyx]

/-- Directed two-site transfer $\eta^{x, a}$ on $\Sigma := \mathbb{Z} \to \mathrm{Bool}$:
for `a = false` ($a = -1$), sets $x - 1 \mapsto 1$ and $x \mapsto 0$;
for `a = true` ($a = +1$), sets $x \mapsto 0$ and $x + 1 \mapsto 1$. -/
def transferInf (x : ℤ) (a : Bool) (η : ℤ → Bool) : ℤ → Bool :=
  if a then
    Function.update (Function.update η x false) (x + 1) true
  else
    Function.update (Function.update η x false) (x - 1) true

/-- Evaluation of `transferInf x false η` ($\eta^{x, -1}$). -/
@[simp, grind =]
theorem transferInf_false_apply (x y : ℤ) (η : ℤ → Bool) :
    transferInf x false η y =
      if y = x - 1 then true else if y = x then false else η y := by
  unfold transferInf
  simp only [Bool.false_eq_true, ↓reduceIte, Function.update_apply]

/-- Evaluation of `transferInf x true η` ($\eta^{x, 1}$). -/
@[simp, grind =]
theorem transferInf_true_apply (x y : ℤ) (η : ℤ → Bool) :
    transferInf x true η y =
      if y = x then false else if y = x + 1 then true else η y := by
  unfold transferInf
  simp only [↓reduceIte, Function.update_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · rfl

/-- Circular directed two-site transfer $\eta^{x, a}$ on $\Sigma_N := \mathrm{PlayerSite}\ N \to
\mathrm{Bool}$: for `a = false`, sets `circPred N x ↦ true`, `x ↦ false`; for `a = true`,
sets `x ↦ false`, `circSucc N x ↦ true`. -/
def transferFin (N : ℕ) (x : PlayerSite N) (a : Bool)
    (η : PlayerSite N → Bool) : PlayerSite N → Bool :=
  if a then
    Function.update (Function.update η x false) (circSucc N x) true
  else
    Function.update (Function.update η x false) (circPred N x) true

/-- Evaluation of `transferFin N x false η`. -/
@[simp, grind =]
theorem transferFin_false_apply (N : ℕ) (x y : PlayerSite N)
    (η : PlayerSite N → Bool) :
    transferFin N x false η y =
      if y = circPred N x then true else if y = x then false else η y := by
  unfold transferFin
  simp only [Bool.false_eq_true, ↓reduceIte, Function.update_apply]

/-- Evaluation of `transferFin N x true η` when $3 \le N$. -/
theorem transferFin_true_apply {N : ℕ} (hN : 3 ≤ N) (x y : PlayerSite N)
    (η : PlayerSite N → Bool) :
    transferFin N x true η y =
      if y = x then false else if y = circSucc N x then true else η y := by
  have hne := circSucc_ne_self hN x
  unfold transferFin
  simp only [↓reduceIte, Function.update_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · rfl
  · rfl
  · rfl

end ConfigurationTransitions

/-! ### Neighbor codes, jump rates $c'(x, \eta)$ and $c(x, \eta)$, and transition matrices -/

section RatesAndMatrices

/-- Neighbor code $m_x(\eta) := 2\eta(x-1) + \eta(x+1) \in \{0, 1, 2, 3\}$ on $\Sigma$. -/
def neighborCodeInf (x : ℤ) (η : ℤ → Bool) : Fin 4 :=
  ⟨2 * (if η (x - 1) then 1 else 0) + (if η (x + 1) then 1 else 0), by
    split_ifs <;> omega⟩

/-- Evaluation of `neighborCodeInf`. -/
@[simp, grind =]
theorem neighborCodeInf_apply (x : ℤ) (η : ℤ → Bool) :
    neighborCodeInf x η =
      ⟨2 * (if η (x - 1) then 1 else 0) + (if η (x + 1) then 1 else 0), by
        split_ifs <;> omega⟩ := by
  simp [neighborCodeInf]

/-- Circular neighbor code $m_x(\eta) := 2\eta(x-1) + \eta(x+1) \in \{0, 1, 2, 3\}$ on
$\Sigma_N$. -/
def neighborCodeFin (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) : Fin 4 :=
  ⟨2 * (if η (circPred N x) then 1 else 0) + (if η (circSucc N x) then 1 else 0), by
    split_ifs <;> omega⟩

/-- Evaluation of `neighborCodeFin`. -/
@[simp, grind =]
theorem neighborCodeFin_apply (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    neighborCodeFin N x η =
      ⟨2 * (if η (circPred N x) then 1 else 0) + (if η (circSucc N x) then 1 else 0), by
        split_ifs <;> omega⟩ := by
  simp [neighborCodeFin]

/-- Infinite-volume game-$A'$ spin-flip rate
$c'(x, \eta) := \frac{1}{2}[\mathbf{1}_{\{\eta(x) = \eta(x+1)\}} +
\mathbf{1}_{\{\eta(x) = \eta(x-1)\}}]$. -/
def rateAPrimeInf (x : ℤ) (η : ℤ → Bool) : ℝ :=
  ((if η x = η (x + 1) then (1 : ℝ) else 0) + (if η x = η (x - 1) then 1 else 0)) / 2

/-- Evaluation of `rateAPrimeInf`. -/
@[simp, grind =]
theorem rateAPrimeInf_apply (x : ℤ) (η : ℤ → Bool) :
    rateAPrimeInf x η =
      ((if η x = η (x + 1) then (1 : ℝ) else 0) + (if η x = η (x - 1) then 1 else 0)) / 2 := by
  simp [rateAPrimeInf]

/-- Infinite-volume game-$B$ spin-flip rate $c(x, \eta)$: $p_{m_x(\eta)}$ if $\eta(x) = 0$ and
$1 - p_{m_x(\eta)}$ if $\eta(x) = 1$. -/
def rateBInf (p : Fin 4 → ℝ) (x : ℤ) (η : ℤ → Bool) : ℝ :=
  if η x then 1 - p (neighborCodeInf x η) else p (neighborCodeInf x η)

/-- Evaluation of `rateBInf`. -/
@[simp, grind =]
theorem rateBInf_apply (p : Fin 4 → ℝ) (x : ℤ) (η : ℤ → Bool) :
    rateBInf p x η = if η x then 1 - p (neighborCodeInf x η) else p (neighborCodeInf x η) := by
  simp [rateBInf]

/-- Finite-volume circular game-$B$ spin-flip rate $c(x, \eta)$ on $\Sigma_N$. -/
def rateBFin (p : Fin 4 → ℝ) (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) : ℝ :=
  if η x then 1 - p (neighborCodeFin N x η) else p (neighborCodeFin N x η)

/-- Evaluation of `rateBFin`. -/
@[simp, grind =]
theorem rateBFin_apply (p : Fin 4 → ℝ) (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    rateBFin p N x η =
      if η x then 1 - p (neighborCodeFin N x η) else p (neighborCodeFin N x η) := by
  simp [rateBFin]

/-- One-step transition matrix $\mathbf{P}_{A'}$ on $\Sigma_N$:
$P_{A'}(\eta, \xi) := \frac{1}{2N} \sum_{x \in \Sigma_N}
[\delta(\eta^{x, -1}, \xi) + \delta(\eta^{x, 1}, \xi)]$. -/
def transMatAPrime (N : ℕ) :
    Matrix (PlayerSite N → Bool) (PlayerSite N → Bool) ℝ :=
  Matrix.of fun η ξ ↦
    (1 / (2 * (N : ℝ))) * ∑ x : PlayerSite N,
      ((if transferFin N x false η = ξ then (1 : ℝ) else 0) +
       (if transferFin N x true η = ξ then 1 else 0))

/-- Evaluation of `transMatAPrime`. -/
@[simp, grind =]
theorem transMatAPrime_apply (N : ℕ) (η ξ : PlayerSite N → Bool) :
    transMatAPrime N η ξ =
      (1 / (2 * (N : ℝ))) * ∑ x : PlayerSite N,
        ((if transferFin N x false η = ξ then (1 : ℝ) else 0) +
         (if transferFin N x true η = ξ then 1 else 0)) := by
  simp [transMatAPrime]

/-- One-step transition matrix $\mathbf{P}_B$ on $\Sigma_N$:
$P_B(\eta, \xi) := \frac{1}{N} \sum_x [1 - c(x, \eta)] \delta(\eta, \xi) +
\frac{1}{N} \sum_x c(x, \eta) \delta(\eta_x, \xi)$. -/
def transMatB (p : Fin 4 → ℝ) (N : ℕ) :
    Matrix (PlayerSite N → Bool) (PlayerSite N → Bool) ℝ :=
  Matrix.of fun η ξ ↦
    (1 / (N : ℝ)) * ∑ x : PlayerSite N,
      ((1 - rateBFin p N x η) * (if η = ξ then 1 else 0) +
       rateBFin p N x η * (if flipAt x η = ξ then 1 else 0))

/-- Evaluation of `transMatB`. -/
@[simp, grind =]
theorem transMatB_apply (p : Fin 4 → ℝ) (N : ℕ) (η ξ : PlayerSite N → Bool) :
    transMatB p N η ξ =
      (1 / (N : ℝ)) * ∑ x : PlayerSite N,
        ((1 - rateBFin p N x η) * (if η = ξ then 1 else 0) +
         rateBFin p N x η * (if flipAt x η = ξ then 1 else 0)) := by
  simp [transMatB]

/-- One-step transition matrix $\mathbf{P}_{C'} := \gamma \mathbf{P}_{A'} + (1 - \gamma)
\mathbf{P}_B$ for the $(\gamma, 1 - \gamma)$ random mixture of games $A'$ and $B$ on $\Sigma_N$. -/
def transMatCPrime (p : Fin 4 → ℝ) (γ : ℝ) (N : ℕ) :
    Matrix (PlayerSite N → Bool) (PlayerSite N → Bool) ℝ :=
  γ • transMatAPrime N + (1 - γ) • transMatB p N

/-- Evaluation of `transMatCPrime`. -/
@[simp, grind =]
theorem transMatCPrime_apply (p : Fin 4 → ℝ) (γ : ℝ) (N : ℕ) (η ξ : PlayerSite N → Bool) :
    transMatCPrime p γ N η ξ =
      γ * transMatAPrime N η ξ + (1 - γ) * transMatB p N η ξ := by
  simp [transMatCPrime]

end RatesAndMatrices

/-! ### Discrete-time and infinite-volume generators and mean profits -/

section GeneratorsAndProfits

/-- Time-rescaled discrete generator $(\Omega^N_{A'} f)(\eta) :=
\sum_{x \in \Sigma_N} [\frac{1}{2} f(\eta^{x, -1}) + \frac{1}{2} f(\eta^{x, 1}) - f(\eta)]$. -/
def discGenAPrime (N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η : PlayerSite N → Bool) : ℝ :=
  ∑ x : PlayerSite N,
    ((1 / 2 : ℝ) * f (transferFin N x false η) +
     (1 / 2 : ℝ) * f (transferFin N x true η) - f η)

/-- Evaluation of `discGenAPrime`. -/
@[simp, grind =]
theorem discGenAPrime_apply (N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η : PlayerSite N → Bool) :
    discGenAPrime N f η =
      ∑ x : PlayerSite N,
        ((1 / 2 : ℝ) * f (transferFin N x false η) +
         (1 / 2 : ℝ) * f (transferFin N x true η) - f η) := by
  simp [discGenAPrime]

/-- Time-rescaled discrete generator $(\Omega^N_B f)(\eta) :=
\sum_{x \in \Sigma_N} c(x, \eta) [f(\eta_x) - f(\eta)]$. -/
def discGenB (p : Fin 4 → ℝ) (N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η : PlayerSite N → Bool) : ℝ :=
  ∑ x : PlayerSite N, rateBFin p N x η * (f (flipAt x η) - f η)

/-- Evaluation of `discGenB`. -/
@[simp, grind =]
theorem discGenB_apply (p : Fin 4 → ℝ) (N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η : PlayerSite N → Bool) :
    discGenB p N f η =
      ∑ x : PlayerSite N, rateBFin p N x η * (f (flipAt x η) - f η) := by
  simp [discGenB]

/-- Time-rescaled discrete generator $(\Omega^N_{C'} f)(\eta) :=
[\gamma \Omega^N_{A'} f + (1 - \gamma) \Omega^N_B f](\eta)$. -/
def discGenCPrime (p : Fin 4 → ℝ) (γ : ℝ) (N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η : PlayerSite N → Bool) : ℝ :=
  γ * discGenAPrime N f η + (1 - γ) * discGenB p N f η

/-- Evaluation of `discGenCPrime`. -/
@[simp, grind =]
theorem discGenCPrime_apply (p : Fin 4 → ℝ) (γ : ℝ) (N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η : PlayerSite N → Bool) :
    discGenCPrime p γ N f η =
      γ * discGenAPrime N f η + (1 - γ) * discGenB p N f η := by
  simp [discGenCPrime]

/-- Time-rescaled discrete generator for the nonrandom periodic pattern $(A')^r B^s$:
$(\Omega^N_{[r, s]'} f)(\eta^0) :=
\frac{N}{r + s} \sum_{\eta^{r+s} \in \Sigma_N} [f(\eta^{r+s}) - f(\eta^0)]
(\mathbf{P}_{A'}^r \mathbf{P}_B^s)(\eta^0, \eta^{r+s})$. -/
def discGenPeriodic (p : Fin 4 → ℝ) (r s N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η₀ : PlayerSite N → Bool) : ℝ :=
  ((N : ℝ) / ((r : ℝ) + (s : ℝ))) *
    ∑ η₁ : PlayerSite N → Bool,
      (f η₁ - f η₀) * ((transMatAPrime N ^ r * transMatB p N ^ s) η₀ η₁)

/-- Evaluation of `discGenPeriodic`. -/
@[simp, grind =]
theorem discGenPeriodic_apply (p : Fin 4 → ℝ) (r s N : ℕ) (f : (PlayerSite N → Bool) → ℝ)
    (η₀ : PlayerSite N → Bool) :
    discGenPeriodic p r s N f η₀ =
      ((N : ℝ) / ((r : ℝ) + (s : ℝ))) *
        ∑ η₁ : PlayerSite N → Bool,
          (f η₁ - f η₀) * ((transMatAPrime N ^ r * transMatB p N ^ s) η₀ η₁) := by
  simp [discGenPeriodic]

/-- Infinite-volume generator $\Omega_{A'}$ in spin-flip plus exclusion form on box
$[-K, K]$:
$\sum_{x \in [-K, K]} c'(x, \eta)[f(\eta_x) - f(\eta)] +
\frac{1}{2} \sum_{x \in [-K, K]} [f({}_x\eta_{x+1}) - f(\eta)]$. -/
def infGenAPrime (K : ℕ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) : ℝ :=
  ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    rateAPrimeInf x η * (f (flipAt x η) - f η) +
  (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    (f (swapCoord x (x + 1) η) - f η)

/-- Evaluation of `infGenAPrime`. -/
@[simp, grind =]
theorem infGenAPrime_apply (K : ℕ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) :
    infGenAPrime K f η =
      ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        rateAPrimeInf x η * (f (flipAt x η) - f η) +
      (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (f (swapCoord x (x + 1) η) - f η) := by
  simp [infGenAPrime]

/-- Infinite-volume generator $\Omega_{A'}$ in directed two-site transfer form on box
$[-K, K]$:
$\sum_{x \in [-K, K]} [\frac{1}{2} f(\eta^{x, -1}) + \frac{1}{2} f(\eta^{x, 1}) - f(\eta)]$. -/
def infGenAPrimeTwoSided (K : ℕ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) : ℝ :=
  ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    ((1 / 2 : ℝ) * f (transferInf x false η) +
     (1 / 2 : ℝ) * f (transferInf x true η) - f η)

/-- Evaluation of `infGenAPrimeTwoSided`. -/
@[simp, grind =]
theorem infGenAPrimeTwoSided_apply (K : ℕ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) :
    infGenAPrimeTwoSided K f η =
      ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((1 / 2 : ℝ) * f (transferInf x false η) +
         (1 / 2 : ℝ) * f (transferInf x true η) - f η) := by
  simp [infGenAPrimeTwoSided]

/-- Infinite-volume generator $\Omega_B$ on box $[-K, K]$:
$\sum_{x \in [-K, K]} c(x, \eta)[f(\eta_x) - f(\eta)]$. -/
def infGenB (p : Fin 4 → ℝ) (K : ℕ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) : ℝ :=
  ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    rateBInf p x η * (f (flipAt x η) - f η)

/-- Evaluation of `infGenB`. -/
@[simp, grind =]
theorem infGenB_apply (p : Fin 4 → ℝ) (K : ℕ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) :
    infGenB p K f η =
      ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        rateBInf p x η * (f (flipAt x η) - f η) := by
  simp [infGenB]

/-- Infinite-volume generator $\Omega_{C'} := \gamma \Omega_{A'} + (1 - \gamma) \Omega_B$ on box
$[-K, K]$. -/
def infGenCPrime (p : Fin 4 → ℝ) (γ : ℝ) (K : ℕ)
    (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) : ℝ :=
  γ * infGenAPrime K f η + (1 - γ) * infGenB p K f η

/-- Evaluation of `infGenCPrime`. -/
@[simp, grind =]
theorem infGenCPrime_apply (p : Fin 4 → ℝ) (γ : ℝ) (K : ℕ)
    (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) :
    infGenCPrime p γ K f η =
      γ * infGenAPrime K f η + (1 - γ) * infGenB p K f η := by
  simp [infGenCPrime]

/-- Sufficient parameter-space ergodicity condition from Liggett's basic inequality:
$\max(|\frac{\gamma}{2} + (1 - \gamma)(p_0 - p_1)|,
      |\frac{\gamma}{2} + (1 - \gamma)(p_2 - p_3)|) +
 \max(|\frac{\gamma}{2} + (1 - \gamma)(p_0 - p_2)|,
      |\frac{\gamma}{2} + (1 - \gamma)(p_1 - p_3)|) < 1$. -/
def ergodicityCondition (p : Fin 4 → ℝ) (γ : ℝ) : Prop :=
  max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| +
    max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| < 1

/-- Characterization of `ergodicityCondition`. -/
@[simp, grind =]
theorem ergodicityCondition_iff (p : Fin 4 → ℝ) (γ : ℝ) :
    ergodicityCondition p γ ↔
      max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| +
        max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| < 1 := by
  simp [ergodicityCondition]

/-- Two-dimensional marginal $\pi^N_{-1, 1}(b_{-1}, b_1)$ at sites $-1$ and $1$ of a probability
distribution $\pi^N$ on $\Sigma_N$ (for $3 \le N$). -/
def marginalNegOneOneFin {N : ℕ} (hN : 3 ≤ N) (πN : (PlayerSite N → Bool) → ℝ)
    (bNeg1 b1 : Bool) : ℝ :=
  let sNeg1 : PlayerSite N := ⟨-1, (mem_playerFinset_iff N (-1)).mpr
    ⟨leftIndex_le_neg_one hN, by have := one_le_rightIndex hN; omega⟩⟩
  let s1 : PlayerSite N := ⟨1, (mem_playerFinset_iff N 1).mpr
    ⟨by have := leftIndex_le_neg_one hN; omega, one_le_rightIndex hN⟩⟩
  ∑ η : PlayerSite N → Bool,
    if η sNeg1 = bNeg1 ∧ η s1 = b1 then πN η else 0

/-- Evaluation of `marginalNegOneOneFin`. -/
@[simp, grind =]
theorem marginalNegOneOneFin_apply {N : ℕ} (hN : 3 ≤ N) (πN : (PlayerSite N → Bool) → ℝ)
    (bNeg1 b1 : Bool) :
    marginalNegOneOneFin hN πN bNeg1 b1 =
      ∑ η : PlayerSite N → Bool,
        if η ⟨-1, (mem_playerFinset_iff N (-1)).mpr
              ⟨leftIndex_le_neg_one hN, by have := one_le_rightIndex hN; omega⟩⟩ = bNeg1 ∧
           η ⟨1, (mem_playerFinset_iff N 1).mpr
              ⟨by have := leftIndex_le_neg_one hN; omega, one_le_rightIndex hN⟩⟩ = b1 then
          πN η
        else 0 := by
  simp [marginalNegOneOneFin]

/-- Equilibrium mean profit per turn $\mu^N_{(\gamma, 1 - \gamma)'}$ to the $N$ players playing
the $(\gamma, 1 - \gamma)$ random mixture of games $A'$ and $B$ (for $3 \le N$). -/
def meanProfitRandomFin (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ} (hN : 3 ≤ N)
    (πN : (PlayerSite N → Bool) → ℝ) : ℝ :=
  (1 - γ) *
    (marginalNegOneOneFin hN πN false false * (2 * p 0 - 1) +
     marginalNegOneOneFin hN πN false true * (2 * p 1 - 1) +
     marginalNegOneOneFin hN πN true false * (2 * p 2 - 1) +
     marginalNegOneOneFin hN πN true true * (2 * p 3 - 1))

/-- Evaluation of `meanProfitRandomFin`. -/
@[simp, grind =]
theorem meanProfitRandomFin_apply (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ} (hN : 3 ≤ N)
    (πN : (PlayerSite N → Bool) → ℝ) :
    meanProfitRandomFin p γ hN πN =
      (1 - γ) *
        (marginalNegOneOneFin hN πN false false * (2 * p 0 - 1) +
         marginalNegOneOneFin hN πN false true * (2 * p 1 - 1) +
         marginalNegOneOneFin hN πN true false * (2 * p 2 - 1) +
         marginalNegOneOneFin hN πN true true * (2 * p 3 - 1)) := by
  simp [meanProfitRandomFin]

/-- Limiting equilibrium mean profit per turn $\mu_{(\gamma, 1 - \gamma)'}$ in terms of the
$(-1, 1)$ two-dimensional marginal of a stationary distribution $\pi$ on $\Sigma$. -/
def meanProfitInf (p : Fin 4 → ℝ) (γ : ℝ) (π : Measure (ℤ → Bool)) : ℝ :=
  (1 - γ) *
    (π.real {η : ℤ → Bool | η (-1) = false ∧ η 1 = false} * (2 * p 0 - 1) +
     π.real {η : ℤ → Bool | η (-1) = false ∧ η 1 = true} * (2 * p 1 - 1) +
     π.real {η : ℤ → Bool | η (-1) = true ∧ η 1 = false} * (2 * p 2 - 1) +
     π.real {η : ℤ → Bool | η (-1) = true ∧ η 1 = true} * (2 * p 3 - 1))

/-- Evaluation of `meanProfitInf`. -/
@[simp, grind =]
theorem meanProfitInf_apply (p : Fin 4 → ℝ) (γ : ℝ) (π : Measure (ℤ → Bool)) :
    meanProfitInf p γ π =
      (1 - γ) *
        (π.real {η : ℤ → Bool | η (-1) = false ∧ η 1 = false} * (2 * p 0 - 1) +
         π.real {η : ℤ → Bool | η (-1) = false ∧ η 1 = true} * (2 * p 1 - 1) +
         π.real {η : ℤ → Bool | η (-1) = true ∧ η 1 = false} * (2 * p 2 - 1) +
         π.real {η : ℤ → Bool | η (-1) = true ∧ η 1 = true} * (2 * p 3 - 1)) := by
  simp [meanProfitInf]

/-- Equilibrium mean profit per turn $\mu^N_{[r, s]'}$ to the $N$ players playing the nonrandom
periodic pattern $(A')^r B^s$:
$\frac{1}{r + s} \sum_{v = 0}^{s - 1} \sum_{\eta \in \Sigma_N}
(\pi^N \mathbf{P}_{A'}^r \mathbf{P}_B^v)(\eta) \frac{1}{N} \sum_{z \in \Sigma_N}
[2 p_{m_z(\eta)} - 1]$. -/
def meanProfitPeriodicFin (p : Fin 4 → ℝ) (r s N : ℕ)
    (πN : (PlayerSite N → Bool) → ℝ) : ℝ :=
  (1 / ((r : ℝ) + (s : ℝ))) *
    ∑ v ∈ Finset.range s,
      ∑ η : PlayerSite N → Bool,
        (∑ η₀ : PlayerSite N → Bool,
          πN η₀ * ((transMatAPrime N ^ r * transMatB p N ^ v) η₀ η)) *
          ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1))

/-- Evaluation of `meanProfitPeriodicFin`. -/
@[simp, grind =]
theorem meanProfitPeriodicFin_apply (p : Fin 4 → ℝ) (r s N : ℕ)
    (πN : (PlayerSite N → Bool) → ℝ) :
    meanProfitPeriodicFin p r s N πN =
      (1 / ((r : ℝ) + (s : ℝ))) *
        ∑ v ∈ Finset.range s,
          ∑ η : PlayerSite N → Bool,
            (∑ η₀ : PlayerSite N → Bool,
              πN η₀ * ((transMatAPrime N ^ r * transMatB p N ^ v) η₀ η)) *
              ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1)) := by
  simp [meanProfitPeriodicFin]

end GeneratorsAndProfits

end

end Papers.arxiv_2101_01778
