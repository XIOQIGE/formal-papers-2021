module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Age of
   Information for Discrete Time Status Updating System With Ber/G/1/1 Queues", arXiv:2109.00246
   (v1), https://arxiv.org/abs/2109.00246. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00246.TrueBerG11
public import Papers.arxiv_2109_00246.GeometricService

/-!
# Physical `Ber/G/1/1` Processes, Geometric Coincidence Bridge, and Counterexamples

This module continues `TrueBerG11.lean` for Jixiang Zhang and Yinfei Xu, *On Age of Information for
Discrete Time Status Updating System With Ber/G/1/1 Queues* (`arXiv:2109.00246v1`). Under standard
Lean axioms, it proves repaired Corollary 1, constructs the canonical discrete-time Markov process
on `AgeState` and `ReachableAgeState q` (with zero tail-positivity assumptions), establishes exact
coincidence between the physical and literal kernels for geometric service (verifying Section III-B
Theorem 3, Corollary 2, Equation (13), and Corollary 3 for the physical $\mathrm{Ber/Geo/1/1}$
queue), and proves concrete counterexamples for the source discrepancies documented in `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators
open scoped ProbabilityTheory

/-! ## Repaired Corollary 1: Marginal Stationary AoI Distribution and CDF -/

/-- Repaired stationary marginal AoI PMF $\Pr\{\Delta^{\mathrm{phys}} = n\}$. -/
noncomputable def trueBerG11AoIPMF (p : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, trueBerG11Stationary p q n m

theorem trueBerG11AoIPMF_def (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    trueBerG11AoIPMF p q n = ∑ m ∈ Finset.range n, trueBerG11Stationary p q n m := by rfl

@[simp, grind =]
theorem trueBerG11AoIPMF_zero (p : ℝ) (q : ℕ → ℝ) : trueBerG11AoIPMF p q 0 = 0 := by
  simp [trueBerG11AoIPMF]

/-- Closed-form repaired marginal AoI distribution. -/
theorem trueBerG11AoIPMF_eq (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    trueBerG11AoIPMF p q n =
      (p * trueBerG11Conv p q n +
        p ^ 2 * ∑ m ∈ Finset.Ico 1 n, trueBerG11Conv p q (n - m) * serviceTail q m) /
        trueBerG11NormDenom p q := by
  rcases n with _ | k
  · simp [trueBerG11AoIPMF_zero, trueBerG11Conv_zero]
  · rw [trueBerG11AoIPMF_def, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k),
      trueBerG11Stationary_zero_of_one_le p q (Nat.le_add_left 1 k)]
    have hterm : (∑ m ∈ Finset.Ico 1 (k + 1), trueBerG11Stationary p q (k + 1) m) =
        (p ^ 2 * ∑ m ∈ Finset.Ico 1 (k + 1),
          trueBerG11Conv p q (k + 1 - m) * serviceTail q m) / trueBerG11NormDenom p q := by
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      have hm_mem := Finset.mem_Ico.mp hm
      rw [trueBerG11Stationary_of_pos_of_lt p q hm_mem.1 hm_mem.2]; ring
    rw [hterm, ← add_div]

theorem trueBerG11AoIPMF_one (p : ℝ) (q : ℕ → ℝ) :
    trueBerG11AoIPMF p q 1 = (p * q 1) / trueBerG11NormDenom p q := by
  rw [trueBerG11AoIPMF_eq, trueBerG11Conv_one]; simp

theorem trueBerG11AoIPMF_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (n : ℕ) : 0 ≤ trueBerG11AoIPMF p q n := by
  rw [trueBerG11AoIPMF_def]
  exact Finset.sum_nonneg (fun m _ ↦ trueBerG11Stationary_nonneg hp0 hp1 hq_nonneg n m)

/-- Total probability of the repaired stationary marginal AoI distribution equals $1$. -/
theorem hasSum_trueBerG11AoIPMF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (trueBerG11AoIPMF p q) 1 := by
  have hprod := trueBerG11Stationary_hasSum_one hp0 hp1 hq_nonneg hq_sum hq1 htail_sum
  refine HasSum.prod_fiberwise hprod (fun n ↦ ?_)
  have hrow : (∑' m : ℕ, trueBerG11Stationary p q n m) = trueBerG11AoIPMF p q n := by
    rw [trueBerG11AoIPMF_def]
    exact tsum_eq_sum (fun m hm ↦
      trueBerG11Stationary_eq_zero_of_le p q (Nat.not_lt.mp (Finset.mem_range.not.mp hm)))
  rw [← hrow]; exact (hprod.summable.prod_factor n).hasSum

/-- Repaired stationary cumulative AoI distribution $\Pr\{\Delta^{\mathrm{phys}} \le k\}$. -/
noncomputable def trueBerG11AoICDF (p : ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 k, trueBerG11AoIPMF p q n

theorem trueBerG11AoICDF_def (p : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    trueBerG11AoICDF p q k = ∑ n ∈ Finset.Icc 1 k, trueBerG11AoIPMF p q n := by rfl

@[simp, grind =]
theorem trueBerG11AoICDF_zero (p : ℝ) (q : ℕ → ℝ) : trueBerG11AoICDF p q 0 = 0 := by
  simp [trueBerG11AoICDF]

theorem trueBerG11AoICDF_eq_sum_range (p : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    trueBerG11AoICDF p q k = ∑ n ∈ Finset.range (k + 1), trueBerG11AoIPMF p q n := by
  have hico : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [trueBerG11AoICDF_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k), trueBerG11AoIPMF_zero, zero_add, hico]

/-- Convergence of the repaired cumulative AoI distribution to $1$ as $k \to \infty$. -/
theorem tendsto_trueBerG11AoICDF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    Tendsto (trueBerG11AoICDF p q) atTop (nhds 1) := by
  have hten := (hasSum_trueBerG11AoIPMF hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, ← trueBerG11AoICDF_eq_sum_range] using hten

section AoIDist
variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
  (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
  (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))

/-- Repaired stationary marginal AoI distribution packaged as a `PMF ℕ`. -/
noncomputable def trueBerG11AoIDist : PMF ℕ :=
  pmfOfReal (trueBerG11AoIPMF p q) (trueBerG11AoIPMF_nonneg (le_of_lt hp0) hp1 hq_nonneg)
    (hasSum_trueBerG11AoIPMF hp0 hp1 hq_nonneg hq_sum hq1 htail_sum)

@[simp, grind =]
theorem trueBerG11AoIDist_apply (n : ℕ) :
    trueBerG11AoIDist p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum n =
      ENNReal.ofReal (trueBerG11AoIPMF p q n) := pmfOfReal_apply _ _ _ n
end AoIDist

/-! ## Canonical Physical Markov Process on `AgeState` -/

/-- Outgoing physical transition probabilities restricted to `AgeState` sum to $1$. -/
theorem hasSum_trueBerG11Transition_ageState {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (s : AgeState)
    (htail : s.packetAge ≠ 0 → serviceTail q s.packetAge ≠ 0) :
    HasSum (fun t : AgeState ↦ trueBerG11Transition p q s.aoi s.packetAge t.aoi t.packetAge) 1 := by
  have hcomp : (fun t : AgeState ↦ trueBerG11Transition p q s.aoi s.packetAge t.aoi t.packetAge) =
      (fun x : ℕ × ℕ ↦ trueBerG11Transition p q s.aoi s.packetAge x.1 x.2) ∘ AgeState.toProd :=
    funext (fun _ ↦ by simp [AgeState.toProd_def])
  rw [hcomp, AgeState.toProd_injective.hasSum_iff]
  · exact hasSum_trueBerG11Transition hq_sum hq1 s.packetAge_lt_aoi htail
  · intro ⟨i, j⟩ hmem
    exact trueBerG11Transition_eq_zero_of_target_le p q s.aoi s.packetAge
      (by by_contra hlt; exact hmem ⟨⟨i, j, Nat.lt_of_not_le hlt⟩, AgeState.toProd_def _⟩)

section AgeStateKernel

variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
  (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q m ≠ 0)

/-- One-step physical transition `PMF` on `AgeState` for unbounded-support service laws. -/
noncomputable def trueBerG11PMF (s : AgeState) : PMF AgeState :=
  pmfOfReal (fun t : AgeState ↦ trueBerG11Transition p q s.aoi s.packetAge t.aoi t.packetAge)
    (fun t ↦ trueBerG11Transition_nonneg hp0 hp1 hq_nonneg s.aoi s.packetAge t.aoi t.packetAge)
    (hasSum_trueBerG11Transition_ageState hq_sum hq1 s
      (fun hm ↦ htail s.packetAge (Nat.one_le_iff_ne_zero.mpr hm)))

@[simp, grind =]
theorem trueBerG11PMF_apply (s t : AgeState) :
    trueBerG11PMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail s t =
      ENNReal.ofReal (trueBerG11Transition p q s.aoi s.packetAge t.aoi t.packetAge) :=
  pmfOfReal_apply _ _ _ t

/-- Physical Markov transition kernel on `AgeState` via `ProbabilityTheory.Kernel.ofPMF`. -/
noncomputable def trueBerG11Kernel : ProbabilityTheory.Kernel AgeState AgeState :=
  ProbabilityTheory.Kernel.ofPMF (trueBerG11PMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail)

theorem trueBerG11Kernel_def :
    trueBerG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail =
      ProbabilityTheory.Kernel.ofPMF
        (trueBerG11PMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail) := by rfl

instance instIsMarkovKernelTrueBerG11Kernel :
    ProbabilityTheory.IsMarkovKernel (trueBerG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail) := by
  rw [trueBerG11Kernel_def]; infer_instance

/-- Path law of the physical discrete-time two-dimensional age-state Markov process. -/
noncomputable def trueBerG11ProcessLaw (ν : MeasureTheory.Measure AgeState) :
    MeasureTheory.Measure (ℕ → AgeState) :=
  TauCeti.Probability.markovChainLaw ν (trueBerG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail)

theorem trueBerG11ProcessLaw_def (ν : MeasureTheory.Measure AgeState) :
    trueBerG11ProcessLaw p q hp0 hp1 hq_nonneg hq_sum hq1 htail ν =
      TauCeti.Probability.markovChainLaw ν
        (trueBerG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail) := by rfl

end AgeStateKernel

/-- Restriction of `trueBerG11Stationary` to `AgeState` sums to $1$. -/
theorem hasSum_trueBerG11Stationary_ageState {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun s : AgeState ↦ trueBerG11Stationary p q s.aoi s.packetAge) 1 := by
  have hcomp : (fun s : AgeState ↦ trueBerG11Stationary p q s.aoi s.packetAge) =
      (fun x : ℕ × ℕ ↦ trueBerG11Stationary p q x.1 x.2) ∘ AgeState.toProd :=
    funext (fun _ ↦ by simp [AgeState.toProd_def])
  rw [hcomp, AgeState.toProd_injective.hasSum_iff]
  · exact trueBerG11Stationary_hasSum_one hp0 hp1 hq_nonneg hq_sum hq1 htail_sum
  · intro ⟨n, m⟩ hmem
    have hnm : n ≤ m := by
      by_contra hlt; exact hmem ⟨⟨n, m, Nat.lt_of_not_le hlt⟩, AgeState.toProd_def _⟩
    exact trueBerG11Stationary_eq_zero_of_le p q hnm

private theorem summable_trueBerG11Stationary_mul_transition {p : ℝ} {q : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (t : AgeState) :
    Summable (fun s : ℕ × ℕ ↦
      trueBerG11Stationary p q s.1 s.2 * trueBerG11Transition p q s.1 s.2 t.aoi t.packetAge) := by
  have h0 : ∀ a b : ℕ, a ≤ b → trueBerG11Stationary p q a b = 0 :=
    fun _ _ h ↦ trueBerG11Stationary_eq_zero_of_le p q h
  rcases (by omega : t.packetAge = 0 ∨ t.packetAge = 1 ∨ 2 ≤ t.packetAge) with hm0 | hm1 | hm2
  · rcases eq_or_lt_of_le t.one_le_aoi with hn1 | hn2
    · simpa only [← hn1, hm0] using (hasSum_mul_true_one_zero p q _ h0
        (hasSum_trueBerG11Stationary_idle hp0 hp1 hq_sum hq1).summable).summable
    · simpa only [hm0] using (hasSum_mul_true_zero p q _ h0 hn2
        (hasSum_trueBerG11Stationary_comp hp0 hp1 hq_sum hq1 hn2).summable).summable
  · refine summable_of_ne_finset_zero (s := {(t.aoi - 1, 0)}) (fun ⟨a, b⟩ hs ↦ ?_)
    have hne : (a, b) ≠ (t.aoi - 1, 0) := Finset.notMem_singleton.mp hs
    have htr : trueBerG11Transition p q a b t.aoi t.packetAge = 0 := by
      have h_aoi := t.one_le_aoi; rw [hm1, trueBerG11Transition_def]
      by_cases hb0 : b = 0
      · subst hb0; have ha : a ≠ t.aoi - 1 := fun h ↦ hne (Prod.ext h rfl)
        simp [show t.aoi ≠ a + 1 by omega]
      · simp [hb0]
    dsimp; rw [htr, mul_zero]
  · refine summable_of_ne_finset_zero (s := {(t.aoi - 1, t.packetAge - 1)}) (fun ⟨a, b⟩ hs ↦ ?_)
    have hne : (a, b) ≠ (t.aoi - 1, t.packetAge - 1) := Finset.notMem_singleton.mp hs
    have htr : trueBerG11Transition p q a b t.aoi t.packetAge = 0 := by
      rw [trueBerG11Transition_def]
      split_ifs <;> first | rfl | omega | (exfalso; apply hne; ext <;> omega)
    dsimp; rw [htr, mul_zero]

private theorem trueBerG11_bind_tsum {α : Type*} {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (embed : α → AgeState) (hinj : Function.Injective embed)
    (hsurj : ∀ a b : ℕ, trueBerG11Stationary p q a b ≠ 0 → ∃ s : α, (embed s).toProd = (a, b))
    (t : AgeState) :
    (∑' s : α, ENNReal.ofReal (trueBerG11Stationary p q (embed s).aoi (embed s).packetAge) *
        ENNReal.ofReal (trueBerG11Transition p q (embed s).aoi (embed s).packetAge
          t.aoi t.packetAge)) =
      ENNReal.ofReal (trueBerG11Stationary p q t.aoi t.packetAge) := by
  let f : α → ℕ × ℕ := fun s ↦ (embed s).toProd
  have hfinj : Function.Injective f := AgeState.toProd_injective.comp hinj
  let g : ℕ × ℕ → ℝ := fun x ↦
    trueBerG11Stationary p q x.1 x.2 * trueBerG11Transition p q x.1 x.2 t.aoi t.packetAge
  have hstat := (isTrueStationaryDistribution_iff _ _ _).mp
    (trueBerG11Stationary_isTrueStationaryDistribution hp0 hp1 hq_nonneg hq_sum hq1)
  have htsum : (∑' s : α, g (f s)) = trueBerG11Stationary p q t.aoi t.packetAge := by
    rw [hfinj.tsum_eq (fun ⟨a, b⟩ hne ↦ hsurj a b (left_ne_zero_of_mul hne))]
    exact (hstat.2 t.aoi t.packetAge t.packetAge_lt_aoi).symm
  have hterm : ∀ s : α,
      ENNReal.ofReal (trueBerG11Stationary p q (embed s).aoi (embed s).packetAge) *
        ENNReal.ofReal (trueBerG11Transition p q (embed s).aoi (embed s).packetAge
          t.aoi t.packetAge) = ENNReal.ofReal (g (f s)) := fun s ↦ by
    rw [← ENNReal.ofReal_mul (trueBerG11Stationary_nonneg (le_of_lt hp0) hp1 hq_nonneg _ _)]
    simp only [g, f, AgeState.toProd_def]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun s : α ↦ g (f s))
    (fun s ↦ mul_nonneg (trueBerG11Stationary_nonneg (le_of_lt hp0) hp1 hq_nonneg _ _)
      (trueBerG11Transition_nonneg (le_of_lt hp0) hp1 hq_nonneg _ _ _ _))
    ((summable_trueBerG11Stationary_mul_transition hp0 hp1 hq_sum hq1 t).comp_injective hfinj),
    htsum]

section AgeStateStationary

variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
  (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))

/-- Stationary probability mass function on `AgeState` for the physical $\mathrm{Ber/G/1/1}$ queue.
-/
noncomputable def trueBerG11StationaryPMF : PMF AgeState :=
  pmfOfReal (fun s : AgeState ↦ trueBerG11Stationary p q s.aoi s.packetAge)
    (fun s ↦ trueBerG11Stationary_nonneg (le_of_lt hp0) hp1 hq_nonneg s.aoi s.packetAge)
    (hasSum_trueBerG11Stationary_ageState hp0 hp1 hq_nonneg hq_sum hq1 htail_sum)

@[simp, grind =]
theorem trueBerG11StationaryPMF_apply (s : AgeState) :
    trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum s =
      ENNReal.ofReal (trueBerG11Stationary p q s.aoi s.packetAge) := pmfOfReal_apply _ _ _ s

/-- One-step invariance of `trueBerG11StationaryPMF` under `trueBerG11PMF`. -/
theorem trueBerG11StationaryPMF_bind_trueBerG11PMF
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q m ≠ 0) :
    (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).bind
        (trueBerG11PMF p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail) =
      trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
  ext t; simp only [PMF.bind_apply, trueBerG11StationaryPMF_apply, trueBerG11PMF_apply]
  exact trueBerG11_bind_tsum hp0 hp1 hq_nonneg hq_sum hq1 id Function.injective_id
    (fun a b hne ↦ ⟨⟨a, b, by
      by_contra hle; exact hne (trueBerG11Stationary_eq_zero_of_le p q (Nat.not_lt.mp hle))⟩,
      AgeState.toProd_def _⟩) t

/-- Invariance of `(trueBerG11StationaryPMF ...).toMeasure` under `trueBerG11Kernel`. -/
theorem trueBerG11Kernel_comp_stationaryPMF (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q m ≠ 0) :
    trueBerG11Kernel p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail ∘ₘ
        (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure =
      (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  rw [trueBerG11Kernel_def, ← PMF.toMeasure_bind, trueBerG11StationaryPMF_bind_trueBerG11PMF]

/-- Time-invariant marginal law of the stationary physical $\mathrm{Ber/G/1/1}$ Markov process. -/
theorem trueBerG11ProcessLaw_map_eval_stationary
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q m ≠ 0) (t : ℕ) :
    (trueBerG11ProcessLaw p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail
        (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure).map
        (fun x : ℕ → AgeState ↦ x t) =
      (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  induction t with
  | zero =>
    rw [trueBerG11ProcessLaw_def]; exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
  | succ t ih =>
    rw [trueBerG11ProcessLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      ← trueBerG11ProcessLaw_def, ih]
    exact trueBerG11Kernel_comp_stationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum htail

/-- Pushforward of `trueBerG11StationaryPMF` along `AgeState.aoi` equals `trueBerG11AoIDist`. -/
theorem trueBerG11StationaryPMF_map_aoi :
    (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).map AgeState.aoi =
      trueBerG11AoIDist p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
  ext n; rw [PMF.map_apply, trueBerG11AoIDist_apply, trueBerG11AoIPMF_def]
  let ι : Fin n → AgeState := fun m ↦ ⟨n, m.1, m.2⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Fin.ext (congrArg AgeState.packetAge h)
  rw [← hι_inj.tsum_eq (fun s hs ↦ by
      have hne : n = s.aoi := by by_contra h; simp [h] at hs
      exact ⟨⟨s.packetAge, hne ▸ s.packetAge_lt_aoi⟩, AgeState.ext hne rfl⟩),
    tsum_fintype]
  trans ∑ m : Fin n, ENNReal.ofReal (trueBerG11Stationary p q n m.1)
  · exact Finset.sum_congr rfl (fun m _ ↦ by simp [ι])
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦
        trueBerG11Stationary_nonneg (le_of_lt hp0) hp1 hq_nonneg n m.1),
      Fin.sum_univ_eq_sum_range]

/-- Stationary marginal AoI law along `trueBerG11ProcessLaw` at every time slot $t \in \mathbb{N}$.
-/
theorem trueBerG11ProcessLaw_map_aoi_stationary
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q m ≠ 0) (t : ℕ) :
    (trueBerG11ProcessLaw p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail
        (trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure).map
        (fun ω : ℕ → AgeState ↦ (ω t).aoi) =
      (trueBerG11AoIDist p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  have hcomp : (fun ω : ℕ → AgeState ↦ (ω t).aoi) =
      AgeState.aoi ∘ (fun ω : ℕ → AgeState ↦ ω t) := rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_of_countable AgeState.aoi)
      (measurable_pi_apply t),
    trueBerG11ProcessLaw_map_eval_stationary p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum htail t,
    PMF.toMeasure_map AgeState.aoi _ (measurable_of_countable AgeState.aoi),
    trueBerG11StationaryPMF_map_aoi]

end AgeStateStationary

/-! ## Reachable State Space and Stationary Process Without Tail-Positivity -/

/-- Reachable age-state space for an arbitrary discrete service law $q$ (possibly finite-support):
states $(n, m)$ with $m < n$ that are either idle ($m = 0$) or satisfy $\Pr\{B > m\} \ne 0$. -/
@[ext]
structure ReachableAgeState (q : ℕ → ℝ) where
  /-- Underlying valid age-state $(n, m)$ with $m < n$. -/
  state : AgeState
  /-- Reachability invariant: either idle ($m = 0$) or $\Pr\{B > m\} \ne 0$. -/
  reachable : state.packetAge = 0 ∨ serviceTail q state.packetAge ≠ 0

theorem ReachableAgeState.state_injective (q : ℕ → ℝ) :
    Function.Injective (ReachableAgeState.state (q := q)) :=
  fun _ _ h ↦ ReachableAgeState.ext h

instance instCountableReachableAgeState (q : ℕ → ℝ) : Countable (ReachableAgeState q) :=
  (ReachableAgeState.state_injective q).countable

/-- Discrete measurable space structure on `ReachableAgeState q`. -/
instance instMeasurableSpaceReachableAgeState (q : ℕ → ℝ) :
    MeasurableSpace (ReachableAgeState q) := ⊤

instance instDiscreteMeasurableSpaceReachableAgeState (q : ℕ → ℝ) :
    DiscreteMeasurableSpace (ReachableAgeState q) := ⟨fun _ ↦ trivial⟩

/-- Outgoing physical transition probabilities from any `ReachableAgeState q` sum to $1$ over
`ReachableAgeState q` without any tail-positivity assumption. -/
theorem hasSum_trueBerG11Transition_reachable {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (s : ReachableAgeState q) :
    HasSum (fun t : ReachableAgeState q ↦
      trueBerG11Transition p q s.state.aoi s.state.packetAge t.state.aoi t.state.packetAge) 1 := by
  have hinj : Function.Injective (fun t : ReachableAgeState q ↦ t.state.toProd) :=
    AgeState.toProd_injective.comp (ReachableAgeState.state_injective q)
  have hcomp :
      (fun t : ReachableAgeState q ↦
        trueBerG11Transition p q s.state.aoi s.state.packetAge t.state.aoi t.state.packetAge) =
      (fun x : ℕ × ℕ ↦ trueBerG11Transition p q s.state.aoi s.state.packetAge x.1 x.2) ∘
        (fun t : ReachableAgeState q ↦ t.state.toProd) :=
    funext fun _ ↦ by simp [AgeState.toProd_def]
  rw [hcomp, hinj.hasSum_iff]
  · exact hasSum_trueBerG11Transition hq_sum hq1 s.state.packetAge_lt_aoi
      (fun hm0 ↦ s.reachable.resolve_left hm0)
  · intro ⟨i, j⟩ hmem; by_contra hne
    have hreach : j = 0 ∨ serviceTail q j ≠ 0 := by
      rw [trueBerG11Transition_def] at hne
      split_ifs at hne with hmn hm0 h1 h2 h3 h4 h5
      · exact Or.inl h1.2
      · exact Or.inr (by dsimp only at h2; rw [h2.2]; exact right_ne_zero_of_mul hne)
      · exact Or.inl h3.2
      · contradiction
      · exact Or.inr (by
          dsimp only at h4; rw [h4.2]; rw [condServiceContProb_def, Nat.add_sub_cancel] at hne
          exact fun h0 ↦ hne (by rw [h0, zero_div]))
      · exact Or.inl h5.2
      · contradiction
      · contradiction
    exact hmem ⟨⟨⟨i, j, trueBerG11Transition_target_lt hne⟩, hreach⟩, AgeState.toProd_def _⟩

section ReachableKernel
variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)

/-- One-step physical transition `PMF` on `ReachableAgeState q` (zero tail-positivity). -/
noncomputable def trueBerG11ReachablePMF (s : ReachableAgeState q) : PMF (ReachableAgeState q) :=
  pmfOfReal (fun t : ReachableAgeState q ↦
      trueBerG11Transition p q s.state.aoi s.state.packetAge t.state.aoi t.state.packetAge)
    (fun t ↦ trueBerG11Transition_nonneg hp0 hp1 hq_nonneg
      s.state.aoi s.state.packetAge t.state.aoi t.state.packetAge)
    (hasSum_trueBerG11Transition_reachable hq_sum hq1 s)

@[simp, grind =]
theorem trueBerG11ReachablePMF_apply (s t : ReachableAgeState q) :
    trueBerG11ReachablePMF p q hp0 hp1 hq_nonneg hq_sum hq1 s t = ENNReal.ofReal
      (trueBerG11Transition p q s.state.aoi s.state.packetAge t.state.aoi t.state.packetAge) :=
  pmfOfReal_apply _ _ _ t

/-- Physical Markov transition kernel on `ReachableAgeState q` (zero tail-positivity). -/
noncomputable def trueBerG11ReachableKernel :
    ProbabilityTheory.Kernel (ReachableAgeState q) (ReachableAgeState q) :=
  ProbabilityTheory.Kernel.ofPMF (trueBerG11ReachablePMF p q hp0 hp1 hq_nonneg hq_sum hq1)

theorem trueBerG11ReachableKernel_def :
    trueBerG11ReachableKernel p q hp0 hp1 hq_nonneg hq_sum hq1 =
      ProbabilityTheory.Kernel.ofPMF
        (trueBerG11ReachablePMF p q hp0 hp1 hq_nonneg hq_sum hq1) := by rfl

instance instIsMarkovKernelTrueBerG11ReachableKernel :
    ProbabilityTheory.IsMarkovKernel
      (trueBerG11ReachableKernel p q hp0 hp1 hq_nonneg hq_sum hq1) := by
  rw [trueBerG11ReachableKernel_def]; infer_instance

/-- Path law of the physical discrete-time Markov process on `ReachableAgeState q`. -/
noncomputable def trueBerG11ReachableProcessLaw (ν : MeasureTheory.Measure (ReachableAgeState q)) :
    MeasureTheory.Measure (ℕ → ReachableAgeState q) :=
  TauCeti.Probability.markovChainLaw ν (trueBerG11ReachableKernel p q hp0 hp1 hq_nonneg hq_sum hq1)

theorem trueBerG11ReachableProcessLaw_def (ν : MeasureTheory.Measure (ReachableAgeState q)) :
    trueBerG11ReachableProcessLaw p q hp0 hp1 hq_nonneg hq_sum hq1 ν =
      TauCeti.Probability.markovChainLaw ν
        (trueBerG11ReachableKernel p q hp0 hp1 hq_nonneg hq_sum hq1) := by rfl

end ReachableKernel

private theorem trueBerG11Stationary_eq_zero_of_unreachable {p : ℝ} {q : ℕ → ℝ} {n m : ℕ}
    (h : ¬(m < n ∧ (m = 0 ∨ serviceTail q m ≠ 0))) : trueBerG11Stationary p q n m = 0 := by
  by_cases hmn : m < n
  · have hm0 : m ≠ 0 := fun h0 ↦ h ⟨hmn, Or.inl h0⟩
    have ht0 : serviceTail q m = 0 := by by_contra hne; exact h ⟨hmn, Or.inr hne⟩
    rw [trueBerG11Stationary_of_pos_of_lt p q (Nat.pos_of_ne_zero hm0) hmn, ht0]; ring
  · exact trueBerG11Stationary_eq_zero_of_le p q (Nat.not_lt.mp hmn)

/-- Restriction of `trueBerG11Stationary` to `ReachableAgeState q` sums to $1$. -/
theorem hasSum_trueBerG11Stationary_reachable {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun s : ReachableAgeState q ↦
      trueBerG11Stationary p q s.state.aoi s.state.packetAge) 1 := by
  have hinj : Function.Injective (fun s : ReachableAgeState q ↦ s.state.toProd) :=
    AgeState.toProd_injective.comp (ReachableAgeState.state_injective q)
  have hcomp :
      (fun s : ReachableAgeState q ↦ trueBerG11Stationary p q s.state.aoi s.state.packetAge) =
      (fun x : ℕ × ℕ ↦ trueBerG11Stationary p q x.1 x.2) ∘
        (fun s : ReachableAgeState q ↦ s.state.toProd) :=
    funext fun _ ↦ by simp [AgeState.toProd_def]
  rw [hcomp, hinj.hasSum_iff]
  · exact trueBerG11Stationary_hasSum_one hp0 hp1 hq_nonneg hq_sum hq1 htail_sum
  · exact fun ⟨n, m⟩ hmem ↦ trueBerG11Stationary_eq_zero_of_unreachable
      (fun ⟨hmn, hr⟩ ↦ hmem ⟨⟨⟨n, m, hmn⟩, hr⟩, AgeState.toProd_def _⟩)

section ReachableStationary
variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
  (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))

/-- Stationary probability mass function on `ReachableAgeState q` (zero tail-positivity
assumption). -/
noncomputable def trueBerG11ReachableStationaryPMF : PMF (ReachableAgeState q) :=
  pmfOfReal (fun s : ReachableAgeState q ↦ trueBerG11Stationary p q s.state.aoi s.state.packetAge)
    (fun s ↦ trueBerG11Stationary_nonneg (le_of_lt hp0) hp1 hq_nonneg s.state.aoi s.state.packetAge)
    (hasSum_trueBerG11Stationary_reachable hp0 hp1 hq_nonneg hq_sum hq1 htail_sum)

@[simp, grind =]
theorem trueBerG11ReachableStationaryPMF_apply (s : ReachableAgeState q) :
    trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum s =
      ENNReal.ofReal (trueBerG11Stationary p q s.state.aoi s.state.packetAge) :=
  pmfOfReal_apply _ _ _ s

/-- One-step invariance of `trueBerG11ReachableStationaryPMF` under `trueBerG11ReachablePMF`. -/
theorem trueBerG11ReachableStationaryPMF_bind :
    (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).bind
        (trueBerG11ReachablePMF p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1) =
      trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
  ext t; simp only [PMF.bind_apply, trueBerG11ReachableStationaryPMF_apply,
    trueBerG11ReachablePMF_apply]
  exact trueBerG11_bind_tsum hp0 hp1 hq_nonneg hq_sum hq1 ReachableAgeState.state
    (ReachableAgeState.state_injective q) (fun a b hne ↦ by
      have hreach : b < a ∧ (b = 0 ∨ serviceTail q b ≠ 0) := by
        by_contra hnot; exact hne (trueBerG11Stationary_eq_zero_of_unreachable hnot)
      exact ⟨⟨⟨a, b, hreach.1⟩, hreach.2⟩, AgeState.toProd_def _⟩) t.state

/-- Time-invariant marginal law of the stationary process on `ReachableAgeState q`. -/
theorem trueBerG11ReachableProcessLaw_map_eval_stationary (t : ℕ) :
    (trueBerG11ReachableProcessLaw p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1
        (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1
          htail_sum).toMeasure).map (fun x : ℕ → ReachableAgeState q ↦ x t) =
      (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  induction t with
  | zero =>
    rw [trueBerG11ReachableProcessLaw_def]
    exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
  | succ t ih =>
    rw [trueBerG11ReachableProcessLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      ← trueBerG11ReachableProcessLaw_def, ih, trueBerG11ReachableKernel_def, ← PMF.toMeasure_bind,
      trueBerG11ReachableStationaryPMF_bind]

private theorem trueBerG11ReachableStationaryPMF_map_state :
    (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).map
        ReachableAgeState.state =
      trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
  ext s; rw [PMF.map_apply, trueBerG11StationaryPMF_apply]
  by_cases hr : s.packetAge = 0 ∨ serviceTail q s.packetAge ≠ 0
  · rw [tsum_eq_single ⟨s, hr⟩]
    · simp
    · intro r hne; simp [show s ≠ r.state from fun h ↦ hne (ReachableAgeState.ext h.symm)]
  · have hne : ∀ r : ReachableAgeState q, s ≠ r.state := fun r h ↦ hr (h ▸ r.reachable)
    simp [hne, trueBerG11Stationary_eq_zero_of_unreachable (fun h ↦ hr h.2)]

/-- Stationary marginal AoI law along `trueBerG11ReachableProcessLaw` at slot $t$. -/
theorem trueBerG11ReachableProcessLaw_map_aoi_stationary (t : ℕ) :
    (trueBerG11ReachableProcessLaw p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1
        (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1
          htail_sum).toMeasure).map (fun ω : ℕ → ReachableAgeState q ↦ (ω t).state.aoi) =
      (trueBerG11AoIDist p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  let proj : ReachableAgeState q → ℕ := fun r ↦ r.state.aoi
  have hmap : (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).map
      proj = trueBerG11AoIDist p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
    change (trueBerG11ReachableStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).map
      (AgeState.aoi ∘ ReachableAgeState.state) = _
    rw [← PMF.map_comp, trueBerG11ReachableStationaryPMF_map_state,
      trueBerG11StationaryPMF_map_aoi]
  rw [show (fun ω : ℕ → ReachableAgeState q ↦ (ω t).state.aoi) = proj ∘ (fun ω ↦ ω t) from rfl,
    ← MeasureTheory.Measure.map_map (measurable_of_countable proj) (measurable_pi_apply t),
    trueBerG11ReachableProcessLaw_map_eval_stationary p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum t,
    PMF.toMeasure_map proj _ (measurable_of_countable proj), hmap]

end ReachableStationary

/-! ## Geometric-Service Physical Coincidence Bridge -/

/-- Memorylessness of the geometric service law: shifting `geoServiceProb γ` leaves it invariant.
-/
theorem shiftedServiceProb_geoServiceProb (γ : ℝ) :
    shiftedServiceProb (geoServiceProb γ) = geoServiceProb γ := by
  ext k; rcases k with _ | _ | r
  · simp
  · simp
  · rw [shiftedServiceProb_add_two, geoServiceProb_one, geoServiceProb_succ, geoServiceProb_succ,
      pow_succ']; ring

/-- For geometric service ($0 < \gamma < 1$), physical and literal transitions coincide. -/
theorem trueBerG11Transition_geoServiceProb_eq {p γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (n m i j : ℕ) :
    trueBerG11Transition p (geoServiceProb γ) n m i j =
      berG11Transition p (geoServiceProb γ) n m i j := by
  have h := berG11Transition_eq_trueBerG11Transition_shifted p
    (summable_geoServiceProb hγ0 (le_of_lt hγ1)) (tsum_geoServiceProb_shift hγ0 (le_of_lt hγ1))
    (by rwa [geoServiceProb_one]) n m i j
  rw [shiftedServiceProb_geoServiceProb] at h; exact h.symm

/-- Physical normalization denominator under geometric service: $(p + \gamma - p \gamma) / \gamma$.
-/
theorem trueBerG11NormDenom_geoServiceProb (p : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    trueBerG11NormDenom p (geoServiceProb γ) = (p + γ - p * γ) / γ := by
  have hsplit := (summable_serviceTail_geoServiceProb hγ0 hγ1).tsum_eq_zero_add
  rw [tsum_serviceTail_geoServiceProb hγ0 hγ1, serviceTail_geoServiceProb hγ0 hγ1 0, pow_zero]
    at hsplit
  have htail : (∑' m : ℕ, serviceTail (geoServiceProb γ) (m + 1)) = γ⁻¹ - 1 := by linarith
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  rw [trueBerG11NormDenom_def, htail]; field_simp; ring

/-- Geometric-service closed form for `trueBerG11Conv` ($p \ne \gamma$, $n \ge 1$). -/
theorem trueBerG11Conv_geoServiceProb {p γ : ℝ} (hne : p ≠ γ) {n : ℕ} (hn : 1 ≤ n) :
    trueBerG11Conv p (geoServiceProb γ) n = γ * ((1 - p) ^ n - (1 - γ) ^ n) / (γ - p) := by
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · rw [trueBerG11Conv_one, geoServiceProb_one]; field_simp; ring
    · rw [trueBerG11Conv_succ, ih (Nat.le_add_left 1 m), geoServiceProb_succ,
        pow_succ (1 - p), pow_succ (1 - γ)]; field_simp; ring

/-- Physical and closed-form $\mathrm{Ber/Geo/1/1}$ stationary distributions coincide identically.
-/
theorem trueBerG11Stationary_geoServiceProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) (n m : ℕ) :
    trueBerG11Stationary p (geoServiceProb γ) n m = berGeo11Stationary p γ n m := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have hdiff : γ - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpg)
  have hden : p + γ - p * γ ≠ 0 := by linarith [mul_nonneg (le_of_lt hp0) (sub_nonneg.mpr hγ1)]
  rcases le_or_gt n m with hnm | hmn
  · rw [trueBerG11Stationary_eq_zero_of_le p (geoServiceProb γ) hnm,
      berGeo11Stationary_eq_zero_of_le p γ hnm]
  · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · rw [trueBerG11Stationary_zero_of_one_le p (geoServiceProb γ) hmn,
        berGeo11Stationary_zero_of_one_le p γ hmn,
        trueBerG11Conv_geoServiceProb (ne_of_lt hpg) hmn,
        trueBerG11NormDenom_geoServiceProb p hγ0 hγ1]; field_simp
    · have hpow : (1 - γ) ^ n = (1 - γ) ^ (n - m) * (1 - γ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
      rw [trueBerG11Stationary_of_pos_of_lt p (geoServiceProb γ) hm hmn,
        berGeo11Stationary_of_pos_of_lt p γ hm hmn,
        trueBerG11Conv_geoServiceProb (ne_of_lt hpg) (by omega),
        serviceTail_geoServiceProb hγ0 hγ1 m,
        trueBerG11NormDenom_geoServiceProb p hγ0 hγ1, hpow]; field_simp

/-- Section III-B Theorem 3 holds verbatim for the physical $\mathrm{Ber/Geo/1/1}$ queue. -/
theorem berGeo11Stationary_isTrueStationaryDistribution {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) :
    IsTrueStationaryDistribution p (geoServiceProb γ) (berGeo11Stationary p γ) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  rw [show berGeo11Stationary p γ = trueBerG11Stationary p (geoServiceProb γ) from by
    ext n m; exact (trueBerG11Stationary_geoServiceProb_eq hp0 hpg hγ1 n m).symm]
  exact trueBerG11Stationary_isTrueStationaryDistribution hp0 (le_trans (le_of_lt hpg) hγ1)
    (fun k _ ↦ geoServiceProb_nonneg (le_of_lt hγ0) hγ1 k) (summable_geoServiceProb hγ0 hγ1)
    (tsum_geoServiceProb_shift hγ0 hγ1)

/-- Section III-B Corollary 2 PMF holds verbatim for the physical $\mathrm{Ber/Geo/1/1}$ queue. -/
theorem trueBerG11AoIPMF_geoServiceProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (n : ℕ) : trueBerG11AoIPMF p (geoServiceProb γ) n = berGeo11AoIPMF p γ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [trueBerG11AoIPMF_def, Finset.sum_congr rfl (fun m _ ↦
      trueBerG11Stationary_geoServiceProb_eq hp0 hpg hγ1 n m),
      berGeo11AoIPMF_eq_sum_stationary hp0 hpg hγ1 hn]

/-- Section III-B Corollary 2 CDF holds verbatim for the physical $\mathrm{Ber/Geo/1/1}$ queue. -/
theorem trueBerG11AoICDF_geoServiceProb_eq {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hγ1 : γ ≤ 1)
    (k : ℕ) : trueBerG11AoICDF p (geoServiceProb γ) k = berGeo11AoICDF p γ k := by
  rw [trueBerG11AoICDF_def, Finset.sum_congr rfl (fun n _ ↦
    trueBerG11AoIPMF_geoServiceProb_eq hp0 hpg hγ1 n), berGeo11AoICDF_eq_sum hp0 hpg hγ1 k]

/-- Section III-B Corollary 3 mean AoI holds verbatim for physical $\mathrm{Ber/Geo/1/1}$. -/
theorem stationaryMeanAoI_trueBerG11AoIPMF_geoServiceProb {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ < 1) :
    stationaryMeanAoI (trueBerG11AoIPMF p (geoServiceProb γ)) = berGeo11MeanAoIFormula p γ := by
  rw [show trueBerG11AoIPMF p (geoServiceProb γ) = berGeo11AoIPMF p γ from
    funext (trueBerG11AoIPMF_geoServiceProb_eq hp0 hpg (le_of_lt hγ1))]
  exact stationaryMeanAoI_berGeo11AoIPMF hp0 hpg hγ1

/-- Section III-B Equation (13) on the stationary physical Markov chain: pushforward along
`AgeState.packetAge` equals `berGeo11MarginalPacketAge p γ`. -/
theorem trueBerG11StationaryPMF_geo_map_packetAge {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) (m : ℕ) :
    ((trueBerG11StationaryPMF p (geoServiceProb γ) hp0 (le_trans (le_of_lt hpg) hγ1)
      (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
      (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
      (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1)
      (summable_serviceTail_geoServiceProb (lt_trans hp0 hpg) hγ1)).map AgeState.packetAge) m =
      ENNReal.ofReal (berGeo11MarginalPacketAge p γ m) := by
  rw [PMF.map_apply, berGeo11MarginalPacketAge_def]
  let ι : ℕ → AgeState := fun k ↦ ⟨m + 1 + k, m, by omega⟩
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ by
    have : m + 1 + k₁ = m + 1 + k₂ := congrArg AgeState.aoi h; omega
  rw [← hι_inj.tsum_eq (fun s hs ↦ by
      have hm : m = s.packetAge := by by_contra h; simp [h] at hs
      have hlt : m < s.aoi := hm ▸ s.packetAge_lt_aoi
      exact ⟨s.aoi - m - 1, AgeState.ext (by dsimp [ι]; omega) hm⟩)]
  have hsum : Summable (fun k : ℕ ↦ berGeo11Stationary p γ (m + 1 + k) m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hcomm : (fun k : ℕ ↦ berGeo11Stationary p γ (0 + 1 + k) 0) =
          fun k : ℕ ↦ berGeo11Stationary p γ (k + 1) 0 := funext (fun _ ↦ by congr 1; omega)
      rw [hcomm]; exact (hasSum_berGeo11Stationary_idle hp0 hpg hγ1).summable
    · exact (hasSum_berGeo11Stationary_busy hp0 hpg hγ1 hm).summable
  trans ∑' k : ℕ, ENNReal.ofReal (berGeo11Stationary p γ (m + 1 + k) m)
  · exact tsum_congr (fun k ↦ by simp [ι, trueBerG11Stationary_geoServiceProb_eq hp0 hpg hγ1])
  · rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ ↦ berGeo11Stationary p γ (m + 1 + k) m)
      (fun k ↦ berGeo11Stationary_nonneg (le_of_lt hp0) hpg hγ1 (m + 1 + k) m) hsum]

/-! ## Concrete Counterexamples (Standard Lean Axioms Only) -/

private theorem serviceTail_support_two {q : ℕ → ℝ} (hq0 : ∀ k : ℕ, k ≠ 1 → k ≠ 2 → q k = 0) :
    Summable q ∧ (∀ m : ℕ, 2 ≤ m → serviceTail q m = 0) ∧
      Summable (fun m : ℕ ↦ serviceTail q m) ∧
      (∑' m : ℕ, serviceTail q (m + 1)) = serviceTail q 1 := by
  have hsum : Summable q := summable_of_ne_finset_zero (s := {1, 2}) (fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hq0 k hk.1 hk.2)
  have ht2 : ∀ m : ℕ, 2 ≤ m → serviceTail q m = 0 := fun m hm ↦ by
    rw [serviceTail_def]; simp [fun k : ℕ ↦ hq0 (m + 1 + k) (by omega) (by omega)]
  have htsum : Summable (fun m : ℕ ↦ serviceTail q m) :=
    summable_of_ne_finset_zero (s := {0, 1}) (fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact ht2 m (by omega))
  exact ⟨hsum, ht2, htsum, tsum_eq_single 0 (fun m hm ↦ ht2 (m + 1) (by omega))⟩

/-- Two-point service distribution taking values $1$ and $2$ with equal probability $1 / 2$. -/
noncomputable def halfHalfServiceProb (k : ℕ) : ℝ := if k = 1 ∨ k = 2 then (1 : ℝ) / 2 else 0

theorem halfHalfServiceProb_def (k : ℕ) :
    halfHalfServiceProb k = if k = 1 ∨ k = 2 then (1 : ℝ) / 2 else 0 := by rfl

/-- Concrete counterexample separating the literal paper kernel/formulas from the physical
$\mathrm{Ber/G/1/1}$ queue at $p = 1/2$ and $q_1 = q_2 = 1/2$. -/
theorem counterexample_halfHalf_paper_vs_true :
    ((0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1 ∧ 0 < halfHalfServiceProb 1 ∧
      (∀ k : ℕ, 1 ≤ k → 0 ≤ halfHalfServiceProb k) ∧ Summable halfHalfServiceProb ∧
      (∑' k : ℕ, halfHalfServiceProb (k + 1)) = 1 ∧
      Summable (fun m : ℕ ↦ serviceTail halfHalfServiceProb m)) ∧
    (trueBerG11Transition ((1 : ℝ) / 2) halfHalfServiceProb 2 1 2 0 = 1 ∧
      berG11Transition ((1 : ℝ) / 2) halfHalfServiceProb 2 1 2 0 = 1 / 2) ∧
    (trueBerG11NormDenom ((1 : ℝ) / 2) halfHalfServiceProb = 5 / 4 ∧
      berG11NormDenom ((1 : ℝ) / 2) halfHalfServiceProb = 11 / 8) ∧
    (trueBerG11Stationary ((1 : ℝ) / 2) halfHalfServiceProb 3 2 = 0 ∧
      berG11Stationary ((1 : ℝ) / 2) halfHalfServiceProb 3 2 = 1 / 44) ∧
    (trueBerG11AoIPMF ((1 : ℝ) / 2) halfHalfServiceProb 1 = 1 / 5 ∧
      berG11AoIPMF ((1 : ℝ) / 2) halfHalfServiceProb 1 = 2 / 11) ∧
    ¬ IsTrueStationaryDistribution ((1 : ℝ) / 2) halfHalfServiceProb
        (berG11Stationary ((1 : ℝ) / 2) halfHalfServiceProb) := by
  obtain ⟨hsum, ht_ge2, htail_sum, htsum_succ⟩ := serviceTail_support_two (q := halfHalfServiceProb)
    (fun k h1 h2 ↦ by rw [halfHalfServiceProb_def]; simp [h1, h2])
  have hq1 : (∑' k : ℕ, halfHalfServiceProb (k + 1)) = 1 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [halfHalfServiceProb_def]; split_ifs <;> first | rfl | omega)]
    norm_num [halfHalfServiceProb_def]
  have ht0 := serviceTail_zero hq1
  have ht1 : serviceTail halfHalfServiceProb 1 = 1 / 2 := by
    rw [serviceTail_one hsum hq1]; norm_num [halfHalfServiceProb_def]
  have hD_true : trueBerG11NormDenom ((1 : ℝ) / 2) halfHalfServiceProb = 5 / 4 := by
    rw [trueBerG11NormDenom_def, htsum_succ, ht1]; norm_num
  have hD_paper : berG11NormDenom ((1 : ℝ) / 2) halfHalfServiceProb = 11 / 8 := by
    rw [berG11NormDenom_def, htail_sum.tsum_eq_zero_add, ht0, htsum_succ, ht1]
    norm_num [halfHalfServiceProb_def]
  have hpi_paper : berG11Stationary ((1 : ℝ) / 2) halfHalfServiceProb 3 2 = 1 / 44 := by
    rw [berG11Stationary_of_pos_of_lt _ _ (by omega) (by omega), show (3 : ℕ) - 2 = 1 by rfl,
      berG11AuxF_one, ht1, hD_paper]; norm_num [halfHalfServiceProb_def]
  refine ⟨⟨by norm_num, by norm_num, by norm_num [halfHalfServiceProb_def],
      fun k _ ↦ by rw [halfHalfServiceProb_def]; split_ifs <;> norm_num, hsum, hq1, htail_sum⟩,
    ⟨by rw [trueBerG11Transition_comp_zero _ _ Nat.zero_lt_one (by omega), condServiceCompProb_def,
        show (2 : ℕ) - 1 = 1 by rfl, ht1]; norm_num [halfHalfServiceProb_def],
      by rw [berG11Transition_comp_zero _ _ Nat.zero_lt_one (by omega), condServiceCompProb_def,
        Nat.sub_self, ht0]; norm_num [halfHalfServiceProb_def]⟩,
    ⟨hD_true, hD_paper⟩,
    ⟨by rw [trueBerG11Stationary_of_pos_of_lt _ _ (by omega) (by omega), ht_ge2 2 le_rfl]; ring,
      hpi_paper⟩,
    ⟨by rw [trueBerG11AoIPMF_one, hD_true]; norm_num [halfHalfServiceProb_def],
      by rw [berG11AoIPMF_def, Finset.range_one, Finset.sum_singleton,
        berG11Stationary_zero_of_one_le _ _ le_rfl, berG11AuxF_one, hD_paper]
         norm_num [halfHalfServiceProb_def]⟩,
    fun hstat ↦ by
      have hbal := ((isTrueStationaryDistribution_iff _ _ _).mp hstat).2 3 2 (by omega)
      rw [tsum_mul_true_succ_succ _ _ _ (le_rfl : 2 ≤ 2) (by omega), hpi_paper,
        condServiceContProb_def, show (2 : ℕ) - 1 = 1 by rfl, ht_ge2 2 le_rfl, zero_div,
        mul_zero] at hbal
      norm_num at hbal⟩

/-- Deterministic two-slot service distribution $B \equiv 2$ ($q_2 = 1$, $q_1 = 0$). -/
noncomputable def detTwoServiceProb (k : ℕ) : ℝ := if k = 2 then 1 else 0

theorem detTwoServiceProb_def (k : ℕ) :
    detTwoServiceProb k = if k = 2 then 1 else 0 := by rfl

/-- Concrete counterexample for $B \equiv 2$ ($q_1 = 0$, $q_2 = 1$) at $p = 1/2$: the literal
paper formula vanishes identically while `trueBerG11Stationary` is normalized and stationary. -/
theorem counterexample_detTwo_q1_zero :
    (detTwoServiceProb 1 = 0 ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ detTwoServiceProb k) ∧
      Summable detTwoServiceProb ∧ (∑' k : ℕ, detTwoServiceProb (k + 1)) = 1 ∧
      Summable (fun m : ℕ ↦ serviceTail detTwoServiceProb m)) ∧
    ((∀ n m : ℕ, berG11Stationary ((1 : ℝ) / 2) detTwoServiceProb n m = 0) ∧
      ¬ HasSum (fun s : ℕ × ℕ ↦ berG11Stationary ((1 : ℝ) / 2) detTwoServiceProb s.1 s.2) 1) ∧
    (IsTrueStationaryDistribution ((1 : ℝ) / 2) detTwoServiceProb
        (trueBerG11Stationary ((1 : ℝ) / 2) detTwoServiceProb) ∧
      HasSum (fun s : ℕ × ℕ ↦ trueBerG11Stationary ((1 : ℝ) / 2) detTwoServiceProb s.1 s.2) 1) ∧
    (trueBerG11NormDenom ((1 : ℝ) / 2) detTwoServiceProb = 3 / 2 ∧
      trueBerG11AoIPMF ((1 : ℝ) / 2) detTwoServiceProb 1 = 0 ∧
      trueBerG11AoIPMF ((1 : ℝ) / 2) detTwoServiceProb 2 = 1 / 3 ∧
      trueBerG11Stationary ((1 : ℝ) / 2) detTwoServiceProb 3 2 = 0) := by
  obtain ⟨hsum, ht_ge2, htail_sum, htsum_succ⟩ := serviceTail_support_two (q := detTwoServiceProb)
    (fun k _ h2 ↦ by rw [detTwoServiceProb_def]; simp [h2])
  have hq1_zero : detTwoServiceProb 1 = 0 := by norm_num [detTwoServiceProb_def]
  have hq_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ detTwoServiceProb k := fun k _ ↦ by
    rw [detTwoServiceProb_def]; split_ifs <;> norm_num
  have hq1 : (∑' k : ℕ, detTwoServiceProb (k + 1)) = 1 := by
    rw [tsum_eq_single 1 (fun k hk ↦ by
      rw [detTwoServiceProb_def]; split_ifs <;> first | rfl | omega)]
    norm_num [detTwoServiceProb_def]
  have ht1 : serviceTail detTwoServiceProb 1 = 1 := by
    rw [serviceTail_one hsum hq1, hq1_zero]; norm_num
  have hpaper_zero : ∀ n m : ℕ, berG11Stationary ((1 : ℝ) / 2) detTwoServiceProb n m = 0 :=
    fun n m ↦ by rw [berG11Stationary_def, hq1_zero]; split_ifs <;> ring
  have hD_true : trueBerG11NormDenom ((1 : ℝ) / 2) detTwoServiceProb = 3 / 2 := by
    rw [trueBerG11NormDenom_def, htsum_succ, ht1]; norm_num
  refine ⟨⟨hq1_zero, hq_nn, hsum, hq1, htail_sum⟩,
    ⟨hpaper_zero, fun h ↦ by
      have h01 : (0 : ℝ) = 1 := hasSum_zero.unique
        ((show (fun s : ℕ × ℕ ↦ berG11Stationary ((1 : ℝ) / 2) detTwoServiceProb s.1 s.2) =
          fun _ ↦ 0 from funext fun s ↦ hpaper_zero s.1 s.2) ▸ h)
      norm_num at h01⟩,
    ⟨trueBerG11Stationary_isTrueStationaryDistribution (by norm_num) (by norm_num) hq_nn hsum hq1,
      trueBerG11Stationary_hasSum_one (by norm_num) (by norm_num) hq_nn hsum hq1 htail_sum⟩,
    ⟨hD_true, by rw [trueBerG11AoIPMF_one, hq1_zero]; ring, by
      have hc1 : trueBerG11Conv ((1 : ℝ) / 2) detTwoServiceProb 1 = 0 := by
        rw [trueBerG11Conv_one, hq1_zero]
      have hc2 : trueBerG11Conv ((1 : ℝ) / 2) detTwoServiceProb 2 = 1 := by
        rw [trueBerG11Conv_succ, hc1]; norm_num [detTwoServiceProb_def]
      rw [trueBerG11AoIPMF_eq, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
        show (2 : ℕ) - 1 = 1 by rfl, hc1, hc2, hD_true]; norm_num,
      by rw [trueBerG11Stationary_of_pos_of_lt _ _ (by omega) (by omega), ht_ge2 2 le_rfl]; ring⟩⟩

/-- Concrete counterexample to the intermediate second-moment identity with an extraneous $p^2$
factor: at $p = 1/4, \gamma = 1/2$, $\sum_{n = 0}^{\infty} n^2 (1 - \gamma)^n = 6 \ne 3 / 8$. -/
theorem counterexample_appendixC_second_moment_typo :
    ((0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 < 1 / 2 ∧ (1 : ℝ) / 2 < 1) ∧
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ n) 6 ∧
    ((1 / 4 : ℝ) ^ 2 * (1 - 1 / 2) * (2 - 1 / 2)) / (1 / 2 : ℝ) ^ 3 = 3 / 8 ∧
    (6 : ℝ) ≠ 3 / 8 := by
  have hhas : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ n) 6 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (sq_nonneg _)
      (pow_nonneg (by norm_num) _))]
    have hpart : ∀ k : ℕ, ∑ n ∈ Finset.range k, (n : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ n =
        6 - (2 * ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) + 4 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
          6 * (1 / 2 : ℝ) ^ k) := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
    simp_rw [hpart]
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds (x := (6 : ℝ)).sub
      (((h2.const_mul 2).add (h1.const_mul 4)).add (h0.const_mul 6))
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, hhas, by norm_num, by norm_num⟩

end Papers.arxiv_2109_00246
