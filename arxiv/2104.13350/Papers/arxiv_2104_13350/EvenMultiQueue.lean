module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_13350.TwoQueueDynamics

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Multi-Queue Alternating System and Even-$N$ Balanced Cluster Reduction

Formalizes the general $N$-dimensional alternating $2N$-equation system (``) and
Section 3.1's balanced $(N / 2, N / 2)$ cluster reduction for an even number of queues in Philip
Doldo and Jamol Pender, *Queues with Updating Information: Finding the Amplitude of Oscillations*
(`arXiv:2104.13350v1`):

1. **General $N$-queue alternating $2N$-equation system (``)**:
   period-two pairs `IsAlternatingStepPair`, total load conservation
   $\sum_i L_i = \sum_i U_i = \lambda / \mu$, and exact equivalence with $2\Delta$-periodic
   continuous trajectories of `IsUpdatingQueueSol`.
2. **Two-cluster embeddings and even-$N$ reduction (``)**:
   two-cluster state vectors `twoClusterVec` and canonical half-partition `evenHalfFinset`, exact
   reduction of the $N$-queue logit weights, update step, FDE solutions, and alternating pairs to
   the two-queue system with scaled arrival rate $\lambda^* = 2\lambda / N$, invariance of the
   critical delay $\Delta_{\mathrm{cr}}$, supercritical existence of $2\Delta$-periodic even-$N$
   FDE solutions (`exists_evenPeriodicSol_of_even`), and $m \to \infty$ decay of the scaled linear
   amplitude approximation.

## Main declarations

- General $2N$-equation system: `Papers.arxiv_2104_13350.IsAlternatingStepPair`,
  `Papers.arxiv_2104_13350.isAlternatingStepPair_iff_forall`,
  `Papers.arxiv_2104_13350.IsAlternatingStepPair.sum_eq_rho`,
  `Papers.arxiv_2104_13350.isAlternatingStepPair_iff_exists_periodic_sol`.
- Two-cluster embeddings and even-$N$ reduction:
  `Papers.arxiv_2104_13350.twoClusterVec`,
  `Papers.arxiv_2104_13350.sum_comp_twoClusterVec`,
  `Papers.arxiv_2104_13350.twoClusterVec_eq_iff`,
  `Papers.arxiv_2104_13350.card_filter_val_lt`,
  `Papers.arxiv_2104_13350.evenHalfFinset`,
  `Papers.arxiv_2104_13350.card_evenHalfFinset`,
  `Papers.arxiv_2104_13350.logitChoice_twoClusterVec_even`,
  `Papers.arxiv_2104_13350.updatingQueueStep_twoClusterVec_even`,
  `Papers.arxiv_2104_13350.isUpdatingQueueSol_twoCluster_of_even`,
  `Papers.arxiv_2104_13350.isAlternatingStepPair_twoClusterVec_even_iff`,
  `Papers.arxiv_2104_13350.criticalDelay_scaled_two_eq`,
  `Papers.arxiv_2104_13350.exists_evenPeriodicSol_of_even`,
  `Papers.arxiv_2104_13350.tendsto_evenLinearApproxAmplitude_atTop`.

## Source correspondence

`deterministic_update_system.tex`, Section 3
(``, lines 589–720):
- $N$-dimensional alternating $2N$-equation system `` (lines 598–605).
- Even-$N$ cluster reduction and scaled fixed-point equation `` (lines 707–719).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

/-! ### 1. General $N$-Dimensional Alternating $2N$-Equation System -/

section AlternatingSystem

/-- Period-two discrete update relation $U = \mathrm{updatingQueueStep}(L)$ and
$L = \mathrm{updatingQueueStep}(U)$ for $N$-queue state vectors. -/
def IsAlternatingStepPair (lam μ θ Δ : ℝ) {N : ℕ} (L U : Fin N → ℝ) : Prop :=
  U = updatingQueueStep lam μ θ Δ L ∧ L = updatingQueueStep lam μ θ Δ U

lemma isAlternatingStepPair_def (lam μ θ Δ : ℝ) {N : ℕ} (L U : Fin N → ℝ) :
    IsAlternatingStepPair lam μ θ Δ L U =
      (U = updatingQueueStep lam μ θ Δ L ∧ L = updatingQueueStep lam μ θ Δ U) := by rfl

@[simp, grind =]
lemma isAlternatingStepPair_iff {lam μ θ Δ : ℝ} {N : ℕ} {L U : Fin N → ℝ} :
    IsAlternatingStepPair lam μ θ Δ L U ↔
      U = updatingQueueStep lam μ θ Δ L ∧ L = updatingQueueStep lam μ θ Δ U := by rfl

/-- Coordinatewise characterization of `IsAlternatingStepPair` as $2N$ nonlinear equations. -/
theorem isAlternatingStepPair_iff_forall {lam μ θ Δ : ℝ} {N : ℕ} {L U : Fin N → ℝ} :
    IsAlternatingStepPair lam μ θ Δ L U ↔
      (∀ i : Fin N, U i = L i * Real.exp (-μ * Δ) + (lam / μ) *
        (Real.exp (-θ * L i) / ∑ j : Fin N, Real.exp (-θ * L j)) * (1 - Real.exp (-μ * Δ))) ∧
      (∀ i : Fin N, L i = U i * Real.exp (-μ * Δ) + (lam / μ) *
        (Real.exp (-θ * U i) / ∑ j : Fin N, Real.exp (-θ * U j)) * (1 - Real.exp (-μ * Δ))) := by
  rw [isAlternatingStepPair_iff, funext_iff, funext_iff]
  simp only [updatingQueueStep_apply, logitChoice_apply]

private lemma exp_sq_ne_one_of_ne_zero {μ Δ : ℝ} (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) :
    Real.exp (-μ * Δ) ^ 2 ≠ 1 := by
  intro hsq
  have heq1 : Real.exp (-μ * Δ) = 1 := by nlinarith [Real.exp_pos (-μ * Δ)]
  rw [Real.exp_eq_one_iff] at heq1
  exact mul_ne_zero (neg_ne_zero.mpr hμ) hΔ heq1

/-- Any period-two pair $(L, U)$ ($N > 0$, $\mu \neq 0$, $\Delta \neq 0$) conserves total load
$\sum_i L_i = \sum_i U_i = \lambda / \mu$. -/
theorem IsAlternatingStepPair.sum_eq_rho {lam μ θ Δ : ℝ} {N : ℕ} [NeZero N]
    {L U : Fin N → ℝ} (hpair : IsAlternatingStepPair lam μ θ Δ L U) (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) :
    (∑ i : Fin N, L i) = lam / μ ∧ (∑ i : Fin N, U i) = lam / μ := by
  rcases isAlternatingStepPair_iff.mp hpair with ⟨hU, hL⟩
  have hsU := hU ▸ sum_updatingQueueStep_sub_rho lam μ θ Δ L
  have hsL := hL ▸ sum_updatingQueueStep_sub_rho lam μ θ Δ U
  have hiter : (1 - Real.exp (-μ * Δ) ^ 2) * ((∑ i : Fin N, L i) - lam / μ) = 0 := by
    linear_combination hsL + Real.exp (-μ * Δ) * hsU
  have hL_sum : (∑ i : Fin N, L i) = lam / μ := sub_eq_zero.mp ((mul_eq_zero.mp hiter).resolve_left
    (sub_ne_zero.mpr (exp_sq_ne_one_of_ne_zero hμ hΔ).symm))
  rw [hL_sum, sub_self, mul_zero, sub_eq_zero] at hsU
  exact ⟨hL_sum, hsU⟩

/-- For $\mu \neq 0$ and $\Delta > 0$, `IsAlternatingStepPair` holds iff there exists a
$2\Delta$-periodic global solution $q$ of `IsUpdatingQueueSol` with $q(0) = L$, $q(\Delta) = U$. -/
theorem isAlternatingStepPair_iff_exists_periodic_sol {lam μ θ Δ : ℝ} {N : ℕ}
    (hμ : μ ≠ 0) (hΔ : 0 < Δ) {L U : Fin N → ℝ} :
    IsAlternatingStepPair lam μ θ Δ L U ↔
      ∃ q : ℝ → Fin N → ℝ, IsUpdatingQueueSol N lam μ θ Δ q ∧
        q 0 = L ∧ q Δ = U ∧ ∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t := by
  constructor
  · intro hpair
    rcases isAlternatingStepPair_iff.mp hpair with ⟨hU, hL⟩
    let q : ℝ → Fin N → ℝ := updatingQueueTraj lam μ θ Δ L
    have hq : IsUpdatingQueueSol N lam μ θ Δ q := isUpdatingQueueSol_updatingQueueTraj hμ hΔ L
    have hstep2 : ∀ k : ℕ,
        (updatingQueueStep lam μ θ Δ)^[k + 2] L = (updatingQueueStep lam μ θ Δ)^[k] L := fun k ↦ by
      rw [Function.iterate_add_apply, Function.iterate_succ_apply',
        Function.iterate_one, ← hU, ← hL]
    refine ⟨q, hq, updatingQueueTraj_zero lam μ θ Δ L,
      by simpa [q, hU] using updatingQueueTraj_natCast_mul lam μ θ Δ L hΔ 1,
      fun t (ht : 0 ≤ t) ↦ ?_⟩
    ext i; set k : ℕ := Int.toNat ⌊t / Δ⌋
    rcases Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht) with ⟨ht1, ht2⟩
    have ht2_mem : t + 2 * Δ ∈ Icc (((k + 2 : ℕ) : ℝ) * Δ) (((k + 2 + 1 : ℕ) : ℝ) * Δ) := by
      push_cast at ht2 ⊢; exact ⟨by linarith, by linarith⟩
    have hgrid : q (((k + 2 : ℕ) : ℝ) * Δ) = q ((k : ℝ) * Δ) := by
      dsimp [q]; rw [updatingQueueTraj_natCast_mul lam μ θ Δ L hΔ (k + 2),
        updatingQueueTraj_natCast_mul lam μ θ Δ L hΔ k, hstep2 k]
    rw [hq.eq_on_Icc hμ hΔ (k + 2) ht2_mem i, hq.eq_on_Icc hμ hΔ k ⟨ht1, ht2⟩ i, hgrid,
      show t + 2 * Δ - ((k + 2 : ℕ) : ℝ) * Δ = t - (k : ℝ) * Δ by push_cast; ring]
  · rintro ⟨q, hq, rfl, rfl, hper⟩
    have hp0 : q (2 * Δ) = q 0 := by simpa using hper 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
    have h1' : q (2 * Δ) = updatingQueueStep lam μ θ Δ (q Δ) := by
      simpa [show ((1 + 1 : ℕ) : ℝ) * Δ = 2 * Δ by push_cast; ring] using hq.step_succ hμ hΔ 1
    exact isAlternatingStepPair_iff.mpr ⟨by simpa using hq.step_succ hμ hΔ 0, hp0 ▸ h1'⟩

end AlternatingSystem

/-! ### 2. Two-Cluster Embeddings and Even-$N$ Reduction -/

section EvenClusterReduction

/-- Two-cluster queue-length vector assigning `u` on `S` and `v` outside `S`. -/
def twoClusterVec {N : ℕ} (S : Finset (Fin N)) (u v : ℝ) (i : Fin N) : ℝ := if i ∈ S then u else v

lemma twoClusterVec_def {N : ℕ} (S : Finset (Fin N)) (u v : ℝ) :
    twoClusterVec S u v = fun i ↦ if i ∈ S then u else v := by rfl

@[simp, grind =]
lemma twoClusterVec_of_mem {N : ℕ} {S : Finset (Fin N)} {u v : ℝ} {i : Fin N} (hi : i ∈ S) :
    twoClusterVec S u v i = u := by
  simp [twoClusterVec, hi]

@[simp, grind =]
lemma twoClusterVec_of_notMem {N : ℕ} {S : Finset (Fin N)} {u v : ℝ} {i : Fin N} (hi : i ∉ S) :
    twoClusterVec S u v i = v := by
  simp [twoClusterVec, hi]

/-- Summation over `Fin N` of a function composed with `twoClusterVec S u v` splits into
`|S| * F u + (N - |S|) * F v`. -/
theorem sum_comp_twoClusterVec {N : ℕ} (S : Finset (Fin N)) (u v : ℝ) (F : ℝ → ℝ) :
    ∑ j : Fin N, F (twoClusterVec S u v j) =
      (S.card : ℝ) * F u + ((N : ℝ) - (S.card : ℝ)) * F v := by
  have hle : S.card ≤ N := by simpa using S.card_le_univ
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl (fun j hj ↦ by rw [twoClusterVec_of_mem hj]), Finset.sum_const,
    nsmul_eq_mul,
    Finset.sum_congr rfl (fun j hj ↦ by rw [twoClusterVec_of_notMem (Finset.mem_compl.mp hj)]),
    Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]

/-- Equality of two-cluster vectors on a nontrivial partition (`S.Nonempty` and `Sᶜ.Nonempty`)
reduces to equality of the two cluster values. -/
theorem twoClusterVec_eq_iff {N : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {u₁ v₁ u₂ v₂ : ℝ} :
    twoClusterVec S u₁ v₁ = twoClusterVec S u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  rcases hS with ⟨i₀, hi₀⟩; rcases hSc with ⟨i₁, hi₁⟩
  have h0 := congr_fun h i₀; have h1 := congr_fun h i₁
  rw [twoClusterVec_of_mem hi₀, twoClusterVec_of_mem hi₀] at h0
  rw [twoClusterVec_of_notMem (Finset.mem_compl.mp hi₁),
    twoClusterVec_of_notMem (Finset.mem_compl.mp hi₁)] at h1
  exact ⟨h0, h1⟩

/-- For `m ≤ N`, the initial segment `{i : Fin N | i.1 < m}` has cardinality `m`. -/
theorem card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.1 < m)).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · symm
    refine Finset.card_bij (fun (j : Fin m) _ ↦ (⟨j.1, by omega⟩ : Fin N))
      (fun j _ ↦ by simp) (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h)) fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩
  · simp

/-- Canonical first-half subset $\{0, \dots, m - 1\} \subseteq \mathrm{Fin}(2m)$ of size $m$. -/
def evenHalfFinset (m : ℕ) : Finset (Fin (2 * m)) := Finset.univ.filter (fun i ↦ i.1 < m)

lemma evenHalfFinset_def (m : ℕ) :
    evenHalfFinset m = Finset.univ.filter (fun i ↦ i.1 < m) := by rfl

/-- The canonical half-partition `evenHalfFinset m` has cardinality $m$. -/
@[simp]
theorem card_evenHalfFinset (m : ℕ) : (evenHalfFinset m).card = m := by
  rw [evenHalfFinset_def]
  exact card_filter_val_lt (by omega)

/-- Logit choice weights on a balanced two-cluster state ($2|S| = N > 0$) equal $2 / N$ times the
two-queue logit weights. -/
theorem logitChoice_twoClusterVec_even {N : ℕ} {S : Finset (Fin N)} (hN : 0 < N)
    (hS : 2 * S.card = N) (θ u v : ℝ) (i : Fin N) :
    logitChoice θ (twoClusterVec S u v) i =
      (2 / (N : ℝ)) *
        if i ∈ S then Real.exp (-θ * u) / (Real.exp (-θ * u) + Real.exp (-θ * v))
        else Real.exp (-θ * v) / (Real.exp (-θ * u) + Real.exp (-θ * v)) := by
  rw [logitChoice_apply, sum_comp_twoClusterVec S u v (fun x ↦ Real.exp (-θ * x))]
  have hScard : (S.card : ℝ) = (N : ℝ) / 2 := by
    linarith [show (2 : ℝ) * (S.card : ℝ) = (N : ℝ) by exact_mod_cast hS]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_ne : Real.exp (-θ * u) + Real.exp (-θ * v) ≠ 0 := by positivity
  rw [hScard]
  by_cases hi : i ∈ S
  · rw [twoClusterVec_of_mem hi]; simp only [hi, ↓reduceIte]; field_simp [hN_ne, hsum_ne]; ring
  · rw [twoClusterVec_of_notMem hi]; simp only [hi, ↓reduceIte]; field_simp [hN_ne, hsum_ne]; ring

/-- One update step on a balanced two-cluster state ($2|S| = N > 0$) evolves by the two-queue step
map with scaled arrival rate $2\lambda / N$. -/
theorem updatingQueueStep_twoClusterVec_even {N : ℕ} {S : Finset (Fin N)} (hN : 0 < N)
    (hS : 2 * S.card = N) (lam μ θ Δ u v : ℝ) :
    updatingQueueStep lam μ θ Δ (twoClusterVec S u v) =
      twoClusterVec S (updatingQueueStep (2 * lam / (N : ℝ)) μ θ Δ ![u, v] 0)
        (updatingQueueStep (2 * lam / (N : ℝ)) μ θ Δ ![u, v] 1) := by
  ext i; rw [updatingQueueStep_apply, logitChoice_twoClusterVec_even hN hS]
  rcases logitChoice_finTwo θ u v with ⟨hp0, hp1⟩
  by_cases hi : i ∈ S
  · rw [twoClusterVec_of_mem hi, twoClusterVec_of_mem hi]
    simp only [hi, ↓reduceIte, updatingQueueStep_apply, Matrix.cons_val_zero, hp0]; ring
  · rw [twoClusterVec_of_notMem hi, twoClusterVec_of_notMem hi]
    simp only [hi, ↓reduceIte, updatingQueueStep_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hp1]; ring

/-- Any two-queue solution $q_2$ with scaled arrival rate $2\lambda / N$ lifts via a balanced
partition ($2|S| = N > 0$) to an $N$-queue solution of `IsUpdatingQueueSol`. -/
theorem isUpdatingQueueSol_twoCluster_of_even {N : ℕ} {S : Finset (Fin N)} (hN : 0 < N)
    (hS : 2 * S.card = N) {lam μ θ Δ : ℝ} {q₂ : ℝ → Fin 2 → ℝ}
    (hq₂ : IsUpdatingQueueSol 2 (2 * lam / (N : ℝ)) μ θ Δ q₂) :
    IsUpdatingQueueSol N lam μ θ Δ (fun t ↦ twoClusterVec S (q₂ t 0) (q₂ t 1)) := by
  rcases isUpdatingQueueSol_iff.mp hq₂ with ⟨hcont₂, hderiv₂⟩
  rw [isUpdatingQueueSol_iff]
  refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t ht i ↦ ?_⟩
  · by_cases hi : i ∈ S
    · exact ((continuous_apply (0 : Fin 2)).comp_continuousOn hcont₂).congr
        fun s _ ↦ twoClusterVec_of_mem hi
    · exact ((continuous_apply (1 : Fin 2)).comp_continuousOn hcont₂).congr
        fun s _ ↦ twoClusterVec_of_notMem hi
  · let u := q₂ (updateTime Δ t) 0; let v := q₂ (updateTime Δ t) 1
    have hvec : q₂ (updateTime Δ t) = ![u, v] := by ext j; fin_cases j <;> rfl
    rcases logitChoice_finTwo θ u v with ⟨hp0, hp1⟩
    have hlogit := logitChoice_twoClusterVec_even hN hS θ u v i
    by_cases hi : i ∈ S
    · have hd := hderiv₂ t ht 0; rw [hvec, hp0] at hd
      refine (hd.congr (fun s _ ↦ by simp [hi]) (by simp [hi])).congr_deriv ?_
      rw [twoClusterVec_of_mem hi, show logitChoice θ
        (twoClusterVec S (q₂ (updateTime Δ t) 0) (q₂ (updateTime Δ t) 1)) i =
        logitChoice θ (twoClusterVec S u v) i from rfl, hlogit]
      simp only [hi, ↓reduceIte]; ring
    · have hd := hderiv₂ t ht 1; rw [hvec, hp1] at hd
      refine (hd.congr (fun s _ ↦ by simp [hi]) (by simp [hi])).congr_deriv ?_
      rw [twoClusterVec_of_notMem hi, show logitChoice θ
        (twoClusterVec S (q₂ (updateTime Δ t) 0) (q₂ (updateTime Δ t) 1)) i =
        logitChoice θ (twoClusterVec S u v) i from rfl, hlogit]
      simp only [hi, ↓reduceIte]; ring

/-- On a balanced partition ($2|S| = N > 0$, $\mu \neq 0$, $\Delta \neq 0$), an alternating
two-cluster pair solves `IsAlternatingStepPair` iff $L + U = \lambda^* / \mu$ and $L$ solves the
scalar fixed-point equation with $\lambda^* = 2\lambda / N$. -/
theorem isAlternatingStepPair_twoClusterVec_even_iff {N : ℕ} {S : Finset (Fin N)}
    (hN : 0 < N) (hS : 2 * S.card = N) {lam μ θ Δ L U : ℝ} (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) :
    IsAlternatingStepPair lam μ θ Δ (twoClusterVec S L U) (twoClusterVec S U L) ↔
      L + U = (2 * lam / (N : ℝ)) / μ ∧
        (2 * lam / (N : ℝ)) / μ - L = L * Real.exp (-μ * Δ) +
          ((2 * lam / (N : ℝ)) / μ) * twoQueueLogit θ ((2 * lam / (N : ℝ)) / μ) L *
            (1 - Real.exp (-μ * Δ)) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_ne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, Finset.card_compl,
      Fintype.card_fin]; omega
  set lam' : ℝ := 2 * lam / (N : ℝ); set ρ' : ℝ := lam' / μ; set a : ℝ := Real.exp (-μ * Δ)
  rcases logitChoice_finTwo θ L U with ⟨hpLU0, hpLU1⟩
  rcases logitChoice_finTwo θ U L with ⟨hpUL0, hpUL1⟩
  rw [isAlternatingStepPair_iff, updatingQueueStep_twoClusterVec_even hN hS,
    updatingQueueStep_twoClusterVec_even hN hS, twoClusterVec_eq_iff hS_ne hSc_ne,
    twoClusterVec_eq_iff hS_ne hSc_ne]
  simp only [updatingQueueStep_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hpLU0, hpLU1, hpUL0, hpUL1]
  have hsum_p : Real.exp (-θ * L) / (Real.exp (-θ * L) + Real.exp (-θ * U)) +
      Real.exp (-θ * U) / (Real.exp (-θ * L) + Real.exp (-θ * U)) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have ha_ne1 : 1 - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have heq := h.symm; dsimp [a] at heq; rw [Real.exp_eq_one_iff] at heq
    exact mul_ne_zero (neg_ne_zero.mpr hμ) hΔ heq
  constructor
  · rintro ⟨⟨hU, hL⟩, -⟩
    have hadd : (L + U - ρ') * (1 - a) = 0 := by
      have h1 : U + L = (L + U) * a + ρ' * (Real.exp (-θ * L) /
          (Real.exp (-θ * L) + Real.exp (-θ * U)) + Real.exp (-θ * U) /
          (Real.exp (-θ * L) + Real.exp (-θ * U))) * (1 - a) := by
        dsimp [ρ', a]; linear_combination hU + hL
      rw [hsum_p, mul_one] at h1; linarith
    have hLU : L + U = ρ' := by linarith [(mul_eq_zero.mp hadd).resolve_right ha_ne1]
    exact ⟨hLU, by rw [twoQueueLogit_def, show ρ' - L = U by linarith]; exact hU⟩
  · rintro ⟨hLU, hfp⟩
    rw [twoQueueLogit_def, show ρ' - L = U by linarith] at hfp
    have hL : L = U * a +
        ρ' * (Real.exp (-θ * U) / (Real.exp (-θ * L) + Real.exp (-θ * U))) * (1 - a) := by
      rw [show Real.exp (-θ * U) / (Real.exp (-θ * L) + Real.exp (-θ * U)) =
        1 - Real.exp (-θ * L) / (Real.exp (-θ * L) + Real.exp (-θ * U)) by linarith [hsum_p]]
      dsimp [ρ', a] at hLU hfp ⊢
      linear_combination (1 - Real.exp (-μ * Δ)) * hLU - hfp
    exact ⟨⟨hfp, hL⟩, by rw [add_comm (Real.exp (-θ * U))]; exact hL,
      by rw [add_comm (Real.exp (-θ * U))]; exact hfp⟩

/-- Scaling the arrival rate by $2 / N$ ($N \neq 0$) in the two-queue system preserves
$\Delta_{\mathrm{cr}}$. -/
theorem criticalDelay_scaled_two_eq (lam μ θ : ℝ) {N : ℕ} (hN : N ≠ 0) :
    criticalDelay (2 * lam / (N : ℝ)) μ θ 2 = criticalDelay lam μ θ N := by
  by_cases hμ : μ = 0
  · subst hμ; simp [criticalDelay_apply]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [criticalDelay_apply, criticalDelay_apply]; congr 3; push_cast; field_simp [hμ, hN_ne]

/-- For every even $N \ge 2$ in the supercritical regime ($\lambda, \mu, \theta > 0$,
$\lambda\theta / (\mu N) > 1$, $\Delta > \Delta_{\mathrm{cr}}$), there exists a balanced half-set
$S \subseteq \mathrm{Fin}\,N$ and a nonnegative $2\Delta$-periodic trajectory of
`IsUpdatingQueueSol N lam μ θ Δ` whose every coordinate oscillates with positive amplitude
`twoQueueSteadyStateAmplitude (2 * lam / N) μ θ Δ`, strictly bounded above by
`linearApproxAmplitude (2 * lam / N) μ θ Δ`. -/
theorem exists_evenPeriodicSol_of_even {N : ℕ} (heven : Even N) (hN : 2 ≤ N)
    {lam μ θ Δ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (N : ℝ))) (hΔ : criticalDelay lam μ θ N < Δ) :
    let lam' := 2 * lam / (N : ℝ)
    0 < twoQueueSteadyStateAmplitude lam' μ θ Δ ∧
      twoQueueSteadyStateAmplitude lam' μ θ Δ < linearApproxAmplitude lam' μ θ Δ ∧
      ∃ (S : Finset (Fin N)) (q : ℝ → Fin N → ℝ),
        2 * S.card = N ∧
        IsUpdatingQueueSol N lam μ θ Δ q ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N, 0 ≤ q t i) ∧
        (∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t) ∧
        (∀ i : Fin N,
          (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
            sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 =
            twoQueueSteadyStateAmplitude lam' μ θ Δ) := by
  intro lam'
  have hN_pos : 0 < N := by omega
  have hN_cast : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hlam' : 0 < lam' := div_pos (mul_pos two_pos hlam) hN_cast
  have hcrit' : 1 < lam' * θ / (μ * (2 : ℕ)) := by
    have heq : lam' * θ / (μ * (2 : ℕ)) = lam * θ / (μ * (N : ℝ)) := by
      dsimp [lam']; field_simp [hμ.ne', hN_cast.ne']
    rwa [heq]
  have hΔ' : criticalDelay lam' μ θ 2 < Δ := by
    rwa [criticalDelay_scaled_two_eq lam μ θ hN_pos.ne']
  have hΔ0 : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  have hamp_pos := twoQueueSteadyStateAmplitude_pos hlam' hμ hθ hcrit' hΔ'
  have hamp_lt := twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude hlam' hμ hθ hcrit' hΔ'
  obtain ⟨hq₂_sol, hper₂, hextrema₂, hamp₂⟩ :=
    twoQueuePeriodicSol_spec hlam' hμ hθ hcrit' hΔ'
  have hmin_pos := twoQueueSteadyStateMin_pos hlam' hμ hθ hΔ0
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.1 < m)
  have hS : 2 * S.card = N := by
    rw [card_filter_val_lt (by omega)]
    omega
  let q₂ := updatingQueueTraj lam' μ θ Δ
    ![twoQueueSteadyStateMin lam' μ θ Δ, lam' / μ - twoQueueSteadyStateMin lam' μ θ Δ]
  let q : ℝ → Fin N → ℝ := fun t ↦ twoClusterVec S (q₂ t 0) (q₂ t 1)
  refine ⟨hamp_pos, hamp_lt, S, q, hS,
    isUpdatingQueueSol_twoCluster_of_even hN_pos hS hq₂_sol, ?_, ?_, ?_⟩
  · intro t ht i
    dsimp only [q]
    by_cases hi : i ∈ S
    · rw [twoClusterVec_of_mem hi]
      exact hmin_pos.le.trans ((hextrema₂ 0).1.2 ⟨t, ht, rfl⟩)
    · rw [twoClusterVec_of_notMem hi]
      exact hmin_pos.le.trans ((hextrema₂ 1).1.2 ⟨t, ht, rfl⟩)
  · intro t ht
    dsimp only [q]
    rw [show q₂ (t + 2 * Δ) = q₂ t from hper₂ t ht]
  · intro i
    by_cases hi : i ∈ S
    · have him : (fun t ↦ q t i) '' Ici (0 : ℝ) = (fun t ↦ q₂ t 0) '' Ici (0 : ℝ) := by
        ext y; simp only [Set.mem_image, q, twoClusterVec_of_mem hi]
      rw [him]; exact hamp₂ 0
    · have him : (fun t ↦ q t i) '' Ici (0 : ℝ) = (fun t ↦ q₂ t 1) '' Ici (0 : ℝ) := by
        ext y; simp only [Set.mem_image, q, twoClusterVec_of_notMem hi]
      rw [him]; exact hamp₂ 1

/-- For $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$, and any $\Delta_m > 0$, the even-$N$
($N = 2(m+1)$) linear amplitude approximation converges to $0$ as $m \to \infty$. -/
theorem tendsto_evenLinearApproxAmplitude_atTop {lam μ θ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) {Δ : ℕ → ℝ} (hΔ : ∀ m, 0 < Δ m) :
    Tendsto
      (fun m : ℕ ↦ linearApproxAmplitude (2 * lam / ((2 * (m + 1) : ℕ) : ℝ)) μ θ (Δ m))
      atTop (𝓝 0) := by
  set ρ : ℕ → ℝ := fun m ↦ (2 * lam / ((2 * (m + 1) : ℕ) : ℝ)) / μ
  have hρ_eq : ∀ m : ℕ, ρ m = (lam / μ) / ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    dsimp [ρ]; push_cast; field_simp [hμ.ne']
  have hρ_nn : ∀ m : ℕ, 0 ≤ ρ m := fun m ↦ by
    rw [hρ_eq]; exact div_nonneg (div_nonneg hlam hμ.le) (Nat.cast_nonneg _)
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
    rw [funext hρ_eq]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hx_small : ∀ᶠ m in atTop, ρ m * θ / 2 < 1 / 2 :=
    (show Tendsto (fun m ↦ ρ m * θ / 2) atTop (𝓝 0) by
      simpa using (hρ_tendsto.mul_const θ).div_const 2).eventually (gt_mem_nhds (by positivity))
  have hbound : ∀ᶠ m in atTop,
      ‖linearApproxAmplitude (2 * lam / ((2 * (m + 1) : ℕ) : ℝ)) μ θ (Δ m)‖ ≤
        (3 / 2) * ρ m := by
    filter_upwards [hx_small] with m _hxm
    rw [Real.norm_eq_abs, linearApproxAmplitude_def]
    set L₁ := linearApproxL (2 * lam / ((2 * (m + 1) : ℕ) : ℝ)) μ θ (Δ m)
    set em := Real.exp (-μ * Δ m)
    have hem_pos : 0 < em := Real.exp_pos _
    have hem_lt : em < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hΔ m])
    have hinv_le : (Real.cosh (-(ρ m * θ / 2)))⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_le_one_of_one_le₀ (Real.one_le_cosh (-(ρ m * θ / 2))),
        inv_nonneg.mpr (Real.cosh_pos (-(ρ m * θ / 2))).le]
    have hc_le : (ρ m * θ / 2) * (Real.cosh (-(ρ m * θ / 2)))⁻¹ ^ 2 ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ ρ m * θ / 2 by
        have := hρ_nn m; positivity)]
    have hden_ge : 1 / 2 ≤ 1 + em -
        (ρ m * θ / 2) * (Real.cosh (-(ρ m * θ / 2)))⁻¹ ^ 2 * (1 - em) := by nlinarith
    have hfrac_nn : 0 ≤ (1 - em) / (1 + Real.exp (-ρ m * θ)) :=
      div_nonneg (by linarith) (by positivity)
    have hfrac_le : (1 - em) / (1 + Real.exp (-ρ m * θ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-ρ m * θ)])
    have hL₁_eq : L₁ = (ρ m - ρ m * ((1 - em) / (1 + Real.exp (-ρ m * θ)))) /
        (1 + em - (ρ m * θ / 2) * (Real.cosh (-(ρ m * θ / 2)))⁻¹ ^ 2 * (1 - em)) :=
      linearApproxL_def _ _ _ _
    have hL₁_nn : 0 ≤ L₁ := hL₁_eq ▸ div_nonneg (by nlinarith [hρ_nn m]) (by linarith)
    have hL₁_le : L₁ ≤ 2 * ρ m :=
      hL₁_eq ▸ (div_le_iff₀ (by linarith)).mpr (by nlinarith [hρ_nn m])
    exact abs_le.mpr ⟨by change -(3 / 2 * ρ m) ≤ ρ m / 2 - L₁; linarith [hρ_nn m],
      by change ρ m / 2 - L₁ ≤ 3 / 2 * ρ m; linarith [hρ_nn m]⟩
  exact squeeze_zero_norm' hbound (by simpa using hρ_tendsto.const_mul (3 / 2))

end EvenClusterReduction

end Papers.arxiv_2104_13350
