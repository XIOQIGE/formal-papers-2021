module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.MeanField
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Replica Reduction for Partially Heterogeneous Systems

Exact reduction of the $C$-replica lifted population model with $n$ object classes and $C$
identical copies per class (`n * C` total objects) to the $n$-class heterogeneous population model
from Section 4.3 (`\label{ssec:rmf:definition}`, `draft.tex:545–555`, `593–612`) and Appendix B.2
(`draft.tex:1085–1090`) of Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean
axioms.

## Main declarations

* `replicaEquiv`, `tupleEquiv`, `liftReplicaVec`, `liftReplicaCfg`, `avgReplicaVec`: index
  equivalences $\mathrm{Fin}\; n \times \mathrm{Fin}\; C \simeq \mathrm{Fin}(n C)$ and tuple
  lifts, class-constant lifting operators, and class-averaging projection.
* `replicaPop`, `isRateBounded_replicaPop`: $n C$-object lifted `HeterogeneousPopulation` model
  assigning class-uniform interaction rates across identical replicas.
* `avgReplicaVec_replicaPop_drift`, `replicaPop_drift_liftReplicaVec`,
  `avgReplicaVec_meanFieldFlow`, `meanFieldFlow_replicaPop_liftReplicaVec`,
  `replicaPop_covTensor_liftReplicaVec`: exact mean-field drift, ODE flow, and covariance tensor
  reduction identities.
* `replicaClassProb`, `replicaEmpiricalClassProb_meanField_accuracy`,
  `replicaClassProb_meanField_accuracy`: class-averaged replica marginal probability and
  $O(1 / (n C))$ mean-field accuracy for partially heterogeneous $C$-copy systems.
-/

public section

noncomputable section

open Filter Function Metric Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Replica Indexing, Lifting, and Class-Averaging Operators -/

/-- Canonical index equivalence between `(class, copy) : Fin n × Fin C` and `Fin (n * C)`. -/
def replicaEquiv (n C : ℕ) : Fin n × Fin C ≃ Fin (n * C) :=
  finProdFinEquiv

/-- Definitional expansion of `replicaEquiv`. -/
theorem replicaEquiv_def (n C : ℕ) : replicaEquiv n C = finProdFinEquiv := by rfl

/-- Evaluation of `replicaEquiv` on `(k, c)`. -/
theorem replicaEquiv_apply (n C : ℕ) (k : Fin n) (c : Fin C) :
    replicaEquiv n C (k, c) = finProdFinEquiv (k, c) := by rfl

/-- Entrywise index equivalence `(Fin d → Fin n) × (Fin d → Fin C) ≃ (Fin d → Fin (n * C))`
induced by `replicaEquiv`. -/
def tupleEquiv (n C d : ℕ) :
    (Fin d → Fin n) × (Fin d → Fin C) ≃ (Fin d → Fin (n * C)) where
  toFun p a := replicaEquiv n C (p.1 a, p.2 a)
  invFun kappa :=
    (fun a ↦ ((replicaEquiv n C).symm (kappa a)).1,
     fun a ↦ ((replicaEquiv n C).symm (kappa a)).2)
  left_inv p := by ext a <;> simp
  right_inv kappa := by ext a; simp

/-- Coordinatewise evaluation of `tupleEquiv`. -/
@[simp] theorem tupleEquiv_apply (n C d : ℕ) (κ : Fin d → Fin n) (γ : Fin d → Fin C)
    (a : Fin d) :
    tupleEquiv n C d (κ, γ) a = replicaEquiv n C (κ a, γ a) := by rfl

/-- First coordinate of `(tupleEquiv n C d).symm kappa`. -/
theorem tupleEquiv_symm_fst (n C d : ℕ) (kappa : Fin d → Fin (n * C)) (a : Fin d) :
    ((tupleEquiv n C d).symm kappa).1 a = ((replicaEquiv n C).symm (kappa a)).1 := by rfl

/-- Second coordinate of `(tupleEquiv n C d).symm kappa`. -/
theorem tupleEquiv_symm_snd (n C d : ℕ) (kappa : Fin d → Fin (n * C)) (a : Fin d) :
    ((tupleEquiv n C d).symm kappa).2 a = ((replicaEquiv n C).symm (kappa a)).2 := by rfl

/-- Class-constant lifting of an $n$-object vector `x : Fin n × S → ℝ` to `Fin (n * C) × S → ℝ`.
-/
def liftReplicaVec {n : ℕ} {S : Type*} (C : ℕ) (x : Fin n × S → ℝ) :
    Fin (n * C) × S → ℝ :=
  fun p ↦ x (((replicaEquiv n C).symm p.1).1, p.2)

/-- Definitional expansion of `liftReplicaVec`. -/
theorem liftReplicaVec_def {n : ℕ} {S : Type*} (C : ℕ) (x : Fin n × S → ℝ) :
    liftReplicaVec C x = fun p ↦ x (((replicaEquiv n C).symm p.1).1, p.2) := by rfl

/-- Coordinatewise evaluation of `liftReplicaVec`. -/
@[simp, grind =] theorem liftReplicaVec_apply {n : ℕ} {S : Type*} (C : ℕ)
    (x : Fin n × S → ℝ) (p : Fin (n * C) × S) :
    liftReplicaVec C x p = x (((replicaEquiv n C).symm p.1).1, p.2) := by rfl

/-- Evaluation of `liftReplicaVec` at `(replicaEquiv n C (k, c), s)`. -/
@[grind =] theorem liftReplicaVec_apply_equiv {n : ℕ} {S : Type*} (C : ℕ)
    (x : Fin n × S → ℝ) (k : Fin n) (c : Fin C) (s : S) :
    liftReplicaVec C x (replicaEquiv n C (k, c), s) = x (k, s) := by
  simp [liftReplicaVec_apply]

/-- Lifting preserves `simplexHull`. -/
theorem liftReplicaVec_mem_simplexHull {n : ℕ} {S : Type*} [Fintype S] (C : ℕ)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    liftReplicaVec C x ∈ simplexHull (n * C) S := by
  refine ⟨fun i s ↦ hx.1 _ s, fun i ↦ ?_⟩
  simp only [liftReplicaVec_apply]
  exact hx.2 _

/-- Class-constant lifting of a configuration `cfg : Fin n → S` to `Fin (n * C) → S`. -/
def liftReplicaCfg {n : ℕ} {S : Type*} (C : ℕ) (cfg : Fin n → S) : Fin (n * C) → S :=
  fun i ↦ cfg ((replicaEquiv n C).symm i).1

/-- Definitional expansion of `liftReplicaCfg`. -/
theorem liftReplicaCfg_def {n : ℕ} {S : Type*} (C : ℕ) (cfg : Fin n → S) :
    liftReplicaCfg C cfg = fun i ↦ cfg ((replicaEquiv n C).symm i).1 := by rfl

/-- Coordinatewise evaluation of `liftReplicaCfg`. -/
@[simp, grind =] theorem liftReplicaCfg_apply {n : ℕ} {S : Type*} (C : ℕ)
    (cfg : Fin n → S) (i : Fin (n * C)) :
    liftReplicaCfg C cfg i = cfg ((replicaEquiv n C).symm i).1 := by rfl

/-- Evaluation of `liftReplicaCfg` at `replicaEquiv n C (k, c)`. -/
@[grind =] theorem liftReplicaCfg_apply_equiv {n : ℕ} {S : Type*} (C : ℕ)
    (cfg : Fin n → S) (k : Fin n) (c : Fin C) :
    liftReplicaCfg C cfg (replicaEquiv n C (k, c)) = cfg k := by
  simp [liftReplicaCfg_apply]

/-- Binary indicator state commutes with class-constant lifting. -/
@[simp, grind =] theorem binaryState_liftReplicaCfg {n : ℕ} {S : Type*} [DecidableEq S]
    (C : ℕ) (cfg : Fin n → S) :
    binaryState (liftReplicaCfg C cfg) = liftReplicaVec C (binaryState cfg) := by
  ext p
  simp [binaryState_apply, liftReplicaVec_apply, liftReplicaCfg_apply]

/-- Empirical class average $\bar{y}_{(k, s)} = \frac{1}{C} \sum_{c = 1}^C y_{((k, c), s)}$
projecting `Fin (n * C) × S → ℝ` onto `Fin n × S → ℝ`. -/
def avgReplicaVec {n : ℕ} {S : Type*} (C : ℕ) (y : Fin (n * C) × S → ℝ) :
    Fin n × S → ℝ :=
  fun p ↦ (1 / (C : ℝ)) * ∑ c : Fin C, y (replicaEquiv n C (p.1, c), p.2)

/-- Definitional expansion of `avgReplicaVec`. -/
theorem avgReplicaVec_def {n : ℕ} {S : Type*} (C : ℕ) (y : Fin (n * C) × S → ℝ) :
    avgReplicaVec C y =
      fun p ↦ (1 / (C : ℝ)) * ∑ c : Fin C, y (replicaEquiv n C (p.1, c), p.2) := by rfl

/-- Coordinatewise evaluation of `avgReplicaVec`. -/
@[simp, grind =] theorem avgReplicaVec_apply {n : ℕ} {S : Type*} (C : ℕ)
    (y : Fin (n * C) × S → ℝ) (k : Fin n) (s : S) :
    avgReplicaVec C y (k, s) =
      (1 / (C : ℝ)) * ∑ c : Fin C, y (replicaEquiv n C (k, c), s) := by rfl

/-- For `0 < C`, `avgReplicaVec C` is a left inverse to `liftReplicaVec C`. -/
theorem avgReplicaVec_liftReplicaVec {n : ℕ} {S : Type*} {C : ℕ} (hC : 0 < C)
    (x : Fin n × S → ℝ) :
    avgReplicaVec C (liftReplicaVec C x) = x := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  ext ⟨k, s⟩
  simp [avgReplicaVec_apply, hCr]

/-- For `0 < C`, `avgReplicaVec C` maps `simplexHull (n * C) S` into `simplexHull n S`. -/
theorem avgReplicaVec_mem_simplexHull {n : ℕ} {S : Type*} [Fintype S] {C : ℕ} (hC : 0 < C)
    {y : Fin (n * C) × S → ℝ} (hy : y ∈ simplexHull (n * C) S) :
    avgReplicaVec C y ∈ simplexHull n S := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  refine ⟨fun k s ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun c _ ↦ hy.1 (replicaEquiv n C (k, c)) s), fun k ↦ ?_⟩
  simp only [avgReplicaVec_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hy.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_div, inv_mul_cancel₀ hCr]

/-! ### 2. Lifted $C$-Copy Heterogeneous Population Model -/

/-- Lifted $n C$-object `HeterogeneousPopulation` model in which all $C$ replicas of each class
`k : Fin n` share identical interaction rates `M.rate` (`draft.tex:595–603`). -/
def replicaPop {n dMax : ℕ} {S : Type*} (M : HeterogeneousPopulation n S dMax) (C : ℕ) :
    HeterogeneousPopulation (n * C) S dMax where
  rate d kappa s s' := M.rate d (fun a ↦ ((replicaEquiv n C).symm (kappa a)).1) s s'
  rate_nonneg d kappa s s' := M.rate_nonneg d _ s s'
  rate_zero_arity kappa s s' := M.rate_zero_arity _ s s'
  rate_gt_dMax _ hd kappa s s' := M.rate_gt_dMax hd _ s s'
  rate_of_not_injective _ kappa hkappa s s' := by
    refine M.rate_of_not_injective (fun hκ ↦ hkappa fun a₁ a₂ ha ↦ hκ ?_) s s'
    rw [ha]
  rate_diag_zero d kappa s := M.rate_diag_zero d _ s
  rate_perm d σ kappa s s' := M.rate_perm σ (fun a ↦ ((replicaEquiv n C).symm (kappa a)).1) s s'

/-- Interaction rate formula for `replicaPop M C`. -/
@[simp, grind =] theorem replicaPop_rate {n dMax : ℕ} {S : Type*}
    (M : HeterogeneousPopulation n S dMax) (C d : ℕ)
    (kappa : Fin d → Fin (n * C)) (s s' : Fin d → S) :
    (replicaPop M C).rate d kappa s s' =
      M.rate d (fun a ↦ ((replicaEquiv n C).symm (kappa a)).1) s s' := by rfl

/-- Uniform rate bounds transfer unchanged from `M` to `replicaPop M C`. -/
theorem isRateBounded_replicaPop {n dMax : ℕ} {S : Type*}
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) {rBar : ℝ} (hM : M.IsRateBounded rBar) :
    (replicaPop M C).IsRateBounded rBar := by
  intro d kappa s s'
  exact hM d _ s s'

/-! ### 3. Combinatorial Replica Counting and Scaling Helpers -/

/-- Continuity of finite sums of continuous real-valued functions over a `Finset`. -/
theorem continuous_finset_sum_fn {X ι : Type*} [TopologicalSpace X] (u : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ u, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ u, f i x) := by
  classical
  induction u using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a u ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self _ _)).fun_add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Number of `γ : Fin d → Fin C` matching `target` on all coordinates in `A`. -/
theorem sum_pi_ite_mem_eq {d C : ℕ} (A : Finset (Fin d)) (target : Fin d → Fin C) :
    (∑ γ : Fin d → Fin C, if ∀ a ∈ A, γ a = target a then (1 : ℝ) else 0) =
      (C : ℝ) ^ (d - A.card) := by
  let f : Fin d → Fin C → ℝ := fun a c ↦ if a ∈ A then (if c = target a then 1 else 0) else 1
  have hprod : ∀ γ : Fin d → Fin C,
      (∏ a : Fin d, f a (γ a)) = if ∀ a ∈ A, γ a = target a then (1 : ℝ) else 0 := by
    intro γ
    by_cases h : ∀ a ∈ A, γ a = target a
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      by_cases ha : a ∈ A
      · simp [f, ha, h a ha]
      · simp [f, ha]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
      push Not at h
      rcases h with ⟨a₀, ha₀, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [f, ha₀, hne])
  simp_rw [← hprod, ← Fintype.prod_sum f]
  have hfac : ∀ a : Fin d, (∑ c : Fin C, f a c) = if a ∈ A then (1 : ℝ) else (C : ℝ) := by
    intro a
    by_cases ha : a ∈ A
    · simp [f, ha]
    · simp [f, ha]
  simp_rw [hfac, Finset.prod_ite]
  have h1 : (∏ _a ∈ Finset.univ.filter (· ∈ A), (1 : ℝ)) = 1 := Finset.prod_const_one
  have h2 : (∏ _a ∈ Finset.univ.filter (· ∉ A), (C : ℝ)) = (C : ℝ) ^ (d - A.card) := by
    rw [Finset.prod_const, show Finset.univ.filter (· ∉ A) = Finset.univ \ A by ext; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin]
  rw [h1, one_mul, h2]

/-- Summing replica transition displacements over all copies `c : Fin C` recovers the base
class displacement `channelDisp κ s s' (k, s₀)`. -/
theorem sum_channelDisp_replica {n C d : ℕ} {S : Type*} [DecidableEq S]
    (κ : Fin d → Fin n) (γ : Fin d → Fin C) (s s' : Fin d → S) (k : Fin n) (s₀ : S) :
    (∑ c : Fin C,
        channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀)) =
      channelDisp κ s s' (k, s₀) := by
  simp_rw [channelDisp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.sum_sub_distrib, basisVec_apply, tupleEquiv_apply, Prod.mk.injEq,
    Equiv.apply_eq_iff_eq]
  have heq : ∀ u : S,
      (∑ c : Fin C, if (k = κ a ∧ c = γ a) ∧ s₀ = u then (1 : ℝ) else 0) =
        if k = κ a ∧ s₀ = u then 1 else 0 := fun u ↦ by
    by_cases hks : k = κ a ∧ s₀ = u
    · simp [hks.1, hks.2]
    · have h1 : ∀ c : Fin C, ¬ ((k = κ a ∧ c = γ a) ∧ s₀ = u) :=
        fun c h ↦ hks ⟨h.1.1, h.2⟩
      simp [h1, hks]
  rw [heq (s' a), heq (s a)]

/-- For injective `κ` with `κ a₀ = k`, replica displacement concentrates on copy `γ a₀`. -/
theorem channelDisp_replica_of_injective {n C d : ℕ} {S : Type*} [DecidableEq S]
    {κ : Fin d → Fin n} (hκ : Function.Injective κ) (γ : Fin d → Fin C) (s s' : Fin d → S)
    {k : Fin n} {a₀ : Fin d} (ha₀ : κ a₀ = k) (c : Fin C) (s₀ : S) :
    channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀) =
      (if γ a₀ = c then (1 : ℝ) else 0) * channelDisp κ s s' (k, s₀) := by
  have hsingle_rep :
      channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀) =
        basisVec (replicaEquiv n C (κ a₀, γ a₀)) (s' a₀) (replicaEquiv n C (k, c), s₀) -
        basisVec (replicaEquiv n C (κ a₀, γ a₀)) (s a₀) (replicaEquiv n C (k, c), s₀) := by
    rw [channelDisp_apply, ← tupleEquiv_apply n C d κ γ a₀]
    refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (by simp)
    have hne : replicaEquiv n C (k, c) ≠ replicaEquiv n C (κ a, γ a) := by
      intro h
      have hp := (replicaEquiv n C).injective h
      exact ha (hκ (ha₀.trans (congrArg Prod.fst hp)).symm)
    simp [basisVec_apply, tupleEquiv_apply, Prod.mk.injEq, hne]
  have hsingle_orig : channelDisp κ s s' (k, s₀) =
      basisVec (κ a₀) (s' a₀) (k, s₀) - basisVec (κ a₀) (s a₀) (k, s₀) := by
    rw [channelDisp_apply]
    refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (by simp)
    have hne : k ≠ κ a := fun h ↦ ha (hκ (ha₀.trans h)).symm
    simp [basisVec_apply, Prod.mk.injEq, hne]
  rw [hsingle_rep, hsingle_orig, ha₀]
  simp only [basisVec_apply, Prod.mk.injEq, Equiv.apply_eq_iff_eq, true_and]
  by_cases hc : γ a₀ = c
  · simp [hc]
  · simp [hc, Ne.symm hc]

/-- Replica displacement vanishes when `k ∉ Set.range κ`. -/
theorem channelDisp_replica_eq_zero_of_notMem {n C d : ℕ} {S : Type*} [DecidableEq S]
    (κ : Fin d → Fin n) (γ : Fin d → Fin C) (s s' : Fin d → S)
    {k : Fin n} (hk : k ∉ Set.range κ) (c : Fin C) (s₀ : S) :
    channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀) = 0 := by
  refine channelDisp_eq_zero_of_notMem_range s s' (p := (replicaEquiv n C (k, c), s₀)) ?_
  rintro ⟨a, ha⟩
  change tupleEquiv n C d (κ, γ) a = replicaEquiv n C (k, c) at ha
  rw [tupleEquiv_apply] at ha
  have hp := (replicaEquiv n C).injective ha
  exact hk ⟨a, congrArg Prod.fst hp⟩

/-- Power-cancellation identity for replica scaling of degree `d`. -/
theorem inv_nat_mul_pow_mul_pow_sub_one {n C d : ℕ} (hC : 0 < C) :
    (1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 1) =
      1 / ((d : ℝ) * (n : ℝ) ^ (d - 1)) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [Nat.cast_mul, mul_pow]
  by_cases hd : d = 0
  · subst hd; simp
  · have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    by_cases hn : (n : ℝ) ^ (d - 1) = 0
    · simp [hn]
    · field_simp

/-- Power-cancellation identity for replica scaling of degree `d ≥ 2`. -/
theorem inv_nat_mul_pow_mul_pow_sub_two {n C d : ℕ} (hC : 0 < C) (hd : 2 ≤ d) :
    (1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 2) =
      (1 / (C : ℝ)) * (1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCpow : (C : ℝ) ^ (d - 1) = (C : ℝ) ^ (d - 2) * (C : ℝ) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  rw [Nat.cast_mul, mul_pow, hCpow]
  by_cases hn : (n : ℝ) = 0
  · simp [hn, zero_pow (by omega : d - 1 ≠ 0)]
  · field_simp

/-- Power-cancellation identity for replica scaling of degree `d ≥ 3`. -/
theorem inv_nat_mul_pow_mul_pow_sub_three {n C d : ℕ} (hC : 0 < C) (hd : 3 ≤ d) :
    (1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 3) =
      (1 / (C : ℝ) ^ 2) * (1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCpow : (C : ℝ) ^ (d - 1) = (C : ℝ) ^ (d - 3) * (C : ℝ) ^ 2 := by
    rw [show d - 1 = (d - 3) + 2 by omega, pow_add]
  rw [Nat.cast_mul, mul_pow, hCpow]
  by_cases hn : (n : ℝ) = 0
  · simp [hn, zero_pow (by omega : d - 1 ≠ 0)]
  · field_simp

/-! ### 4. Exact Mean-Field Drift, Flow, and Covariance Tensor Reductions -/

/-- Exact class-averaging drift identity: for any $0 < C$ and any $y \in \mathbb{R}^{n C \times
|\mathcal{S}|}$, $\mathrm{avgReplicaVec}\; C\; (f^{(nC)}(y)) = f^{(n)}(\mathrm{avgReplicaVec}\;
C\; y)$. -/
theorem avgReplicaVec_replicaPop_drift {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    (y : Fin (n * C) × S → ℝ) :
    avgReplicaVec C ((replicaPop M C).drift y) = M.drift (avgReplicaVec C y) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  ext ⟨k, s₀⟩
  rw [avgReplicaVec_apply]
  simp_rw [HeterogeneousPopulation.drift_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (tupleEquiv n C d) (fun kappa ↦ ∑ c : Fin C, ∑ s : Fin d → S,
    ∑ s' : Fin d → S, (replicaPop M C).channelFlux kappa s s' y *
      channelDisp kappa s s' (replicaEquiv n C (k, c), s₀))]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin C))) (t := (Finset.univ : Finset _))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hinner : (∑ γ : Fin d → Fin C, ∑ c : Fin C,
      (replicaPop M C).channelFlux (tupleEquiv n C d (κ, γ)) s s' y *
        channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀)) =
      (1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
        channelDisp κ s s' (k, s₀) *
        ((C : ℝ) ^ d * ∏ a : Fin d, avgReplicaVec C y (κ a, s a)) := by
    have hterm : ∀ γ : Fin d → Fin C,
        (∑ c : Fin C,
          (replicaPop M C).channelFlux (tupleEquiv n C d (κ, γ)) s s' y *
            channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀)) =
          ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
            channelDisp κ s s' (k, s₀)) *
          ∏ a : Fin d, y (replicaEquiv n C (κ a, γ a), s a) := fun γ ↦ by
      rw [← Finset.mul_sum, sum_channelDisp_replica]
      simp only [HeterogeneousPopulation.channelFlux_def, replicaPop_rate, tupleEquiv_apply,
        Equiv.symm_apply_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun a c ↦ y (replicaEquiv n C (κ a, c), s a))]
    congr 1
    have hfac : ∀ a : Fin d, (∑ c : Fin C, y (replicaEquiv n C (κ a, c), s a)) =
        (C : ℝ) * avgReplicaVec C y (κ a, s a) := fun a ↦ by
      rw [avgReplicaVec_apply, ← mul_assoc, mul_one_div_cancel hCr, one_mul]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hinner, HeterogeneousPopulation.channelFlux_def]
  have hCpow : (C : ℝ) ^ d = (C : ℝ) ^ (d - 1) * (C : ℝ) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hpow : (1 / (C : ℝ)) *
      ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ d) =
      1 / ((d : ℝ) * (n : ℝ) ^ (d - 1)) := by
    rw [hCpow]
    calc (1 / (C : ℝ)) * ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) *
            ((C : ℝ) ^ (d - 1) * (C : ℝ)))
        = ((1 / (C : ℝ)) * (C : ℝ)) *
            ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 1)) := by ring
      _ = 1 * (1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) := by
            rw [one_div_mul_cancel hCr, inv_nat_mul_pow_mul_pow_sub_one hC]
      _ = 1 / ((d : ℝ) * (n : ℝ) ^ (d - 1)) := one_mul _
  calc (1 / (C : ℝ)) * ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
          channelDisp κ s s' (k, s₀) *
          ((C : ℝ) ^ d * ∏ a : Fin d, avgReplicaVec C y (κ a, s a)))
      = ((1 / (C : ℝ)) * ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ d)) *
          M.rate d κ s s' * (∏ a : Fin d, avgReplicaVec C y (κ a, s a)) *
          channelDisp κ s s' (k, s₀) := by ring
    _ = _ := by rw [hpow]

/-- Exact class-constant lifting of the drift vector field:
$f^{(nC)}(\mathrm{liftReplicaVec}\; C\; x) = \mathrm{liftReplicaVec}\; C\; (f^{(n)}(x))$. -/
theorem replicaPop_drift_liftReplicaVec {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    (x : Fin n × S → ℝ) :
    (replicaPop M C).drift (liftReplicaVec C x) = liftReplicaVec C (M.drift x) := by
  ext ⟨i, s₀⟩
  obtain ⟨⟨k, c⟩, rfl⟩ := (replicaEquiv n C).surjective i
  rw [liftReplicaVec_apply_equiv, HeterogeneousPopulation.drift_apply,
    HeterogeneousPopulation.drift_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Equiv.sum_comp (tupleEquiv n C d), Fintype.sum_prod_type]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Fin C)))]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hκ : Function.Injective κ
  · have hflux : ∀ γ : Fin d → Fin C,
        (replicaPop M C).channelFlux (tupleEquiv n C d (κ, γ)) s s' (liftReplicaVec C x) =
          (1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
            ∏ a : Fin d, x (κ a, s a) := fun γ ↦ by
      simp [HeterogeneousPopulation.channelFlux_def, replicaPop_rate, tupleEquiv_apply]
    simp_rw [hflux, ← Finset.mul_sum]
    by_cases hk : ∃ a₀ : Fin d, κ a₀ = k
    · rcases hk with ⟨a₀, ha₀⟩
      simp_rw [channelDisp_replica_of_injective hκ _ s s' ha₀ c s₀, ← Finset.sum_mul]
      have hcnt : (∑ γ : Fin d → Fin C, if γ a₀ = c then (1 : ℝ) else 0) =
          (C : ℝ) ^ (d - 1) := by
        simpa using sum_pi_ite_mem_eq ({a₀} : Finset (Fin d)) (fun _ ↦ c)
      rw [hcnt, HeterogeneousPopulation.channelFlux_def]
      calc (1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
            (∏ a : Fin d, x (κ a, s a)) * ((C : ℝ) ^ (d - 1) * channelDisp κ s s' (k, s₀))
          = ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 1)) *
              M.rate d κ s s' * (∏ a : Fin d, x (κ a, s a)) * channelDisp κ s s' (k, s₀) := by
            ring
        _ = _ := by rw [inv_nat_mul_pow_mul_pow_sub_one hC]
    · have hk' : k ∉ Set.range κ := fun ⟨a₀, ha₀⟩ ↦ hk ⟨a₀, ha₀⟩
      have h0 : ∀ γ : Fin d → Fin C,
          channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k, c), s₀) = 0 :=
        fun γ ↦ channelDisp_replica_eq_zero_of_notMem κ γ s s' hk' c s₀
      simp_rw [h0, Finset.sum_const_zero, mul_zero]
      rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k, s₀)) hk', mul_zero]
  · simp [HeterogeneousPopulation.channelFlux_def, replicaPop_rate, tupleEquiv_apply,
      M.rate_of_not_injective hκ s s']

/-- Exact class-averaging mean-field flow identity (`0 < C`, `y₀ ∈ simplexHull (n * C) S`,
`0 ≤ t`):
$\mathrm{avgReplicaVec}\; C\; (\boldsymbol{\phi}^{(nC)}(y_0, t)) =
\boldsymbol{\phi}^{(n)}(\mathrm{avgReplicaVec}\; C\; y_0, t)$. -/
theorem avgReplicaVec_meanFieldFlow {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {y₀ : Fin (n * C) × S → ℝ} (hy₀ : y₀ ∈ simplexHull (n * C) S) {t : ℝ} (ht : 0 ≤ t) :
    avgReplicaVec C ((replicaPop M C).meanFieldFlow y₀ t) =
      M.meanFieldFlow (avgReplicaVec C y₀) t := by
  let γ : ℝ → Fin n × S → ℝ := fun r ↦ avgReplicaVec C ((replicaPop M C).meanFieldFlow y₀ r)
  have hcont : ContinuousOn γ (Icc 0 t) :=
    (continuousOn_pi.mpr fun ⟨k, s⟩ ↦ Continuous.continuousOn
      (continuous_const.mul (continuous_finset_sum_fn Finset.univ fun c _ ↦
        ((continuous_apply (replicaEquiv n C (k, c), s)).comp
          ((replicaPop M C).continuous_meanFieldFlow.comp
            (continuous_const.prodMk continuous_id)))))).congr fun _ _ ↦ rfl
  have h0 : γ 0 = avgReplicaVec C y₀ := by simp [γ]
  have hmem : ∀ r ∈ Icc 0 t, γ r ∈ simplexHull n S := fun r hr ↦
    avgReplicaVec_mem_simplexHull hC ((replicaPop M C).meanFieldFlow_mem_simplexHull hy₀ hr.1)
  have hderiv : ∀ r ∈ Ioo 0 t, HasDerivAt γ (M.drift (γ r)) r := fun r hr ↦ by
    rw [hasDerivAt_pi]
    intro ⟨k, s⟩
    rw [← avgReplicaVec_replicaPop_drift M hC ((replicaPop M C).meanFieldFlow y₀ r),
      avgReplicaVec_apply]
    exact (HasDerivAt.fun_sum fun c _ ↦
      (replicaPop M C).hasDerivAt_meanFieldFlow_apply hy₀ hr.1.le
        (replicaEquiv n C (k, c), s)).const_mul (1 / (C : ℝ))
  exact M.eq_meanFieldFlow_of_hasDerivAt ht hcont h0 hmem hderiv t ⟨ht, le_rfl⟩

/-- Exact mean-field flow reduction for class-constant initial vectors (`0 < C`,
`x ∈ simplexHull n S`, `0 ≤ t`):
$\boldsymbol{\phi}^{(nC)}(\mathrm{liftReplicaVec}\; C\; x, t) =
\mathrm{liftReplicaVec}\; C\; (\boldsymbol{\phi}^{(n)}(x, t))$. -/
theorem meanFieldFlow_replicaPop_liftReplicaVec {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    (replicaPop M C).meanFieldFlow (liftReplicaVec C x) t =
      liftReplicaVec C (M.meanFieldFlow x t) := by
  let γ : ℝ → Fin (n * C) × S → ℝ := fun r ↦ liftReplicaVec C (M.meanFieldFlow x r)
  have hcont : ContinuousOn γ (Icc 0 t) :=
    (continuousOn_pi.mpr fun p ↦ Continuous.continuousOn
      ((continuous_apply (((replicaEquiv n C).symm p.1).1, p.2)).comp
        (M.continuous_meanFieldFlow.comp (continuous_const.prodMk continuous_id))))
  have h0 : γ 0 = liftReplicaVec C x := by simp [γ]
  have hmem : ∀ r ∈ Icc 0 t, γ r ∈ simplexHull (n * C) S :=
    fun r hr ↦ liftReplicaVec_mem_simplexHull C (M.meanFieldFlow_mem_simplexHull hx hr.1)
  have hderiv : ∀ r ∈ Ioo 0 t, HasDerivAt γ ((replicaPop M C).drift (γ r)) r := fun r hr ↦ by
    rw [hasDerivAt_pi]
    intro p
    rw [show γ r = liftReplicaVec C (M.meanFieldFlow x r) from rfl,
      replicaPop_drift_liftReplicaVec M hC (M.meanFieldFlow x r), liftReplicaVec_apply]
    exact M.hasDerivAt_meanFieldFlow_apply hx hr.1.le (((replicaEquiv n C).symm p.1).1, p.2)
  exact ((replicaPop M C).eq_meanFieldFlow_of_hasDerivAt ht hcont h0 hmem hderiv t
    ⟨ht, le_rfl⟩).symm

/-- Exact covariance-tensor scaling identity on `liftReplicaVec C x` (`0 < C`). -/
theorem replicaPop_covTensor_liftReplicaVec {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C) (x : Fin n × S → ℝ)
    (k₁ k₂ : Fin n) (c₁ c₂ : Fin C) (s₁ s₂ : S) :
    (replicaPop M C).covTensor (liftReplicaVec C x)
        (replicaEquiv n C (k₁, c₁), s₁) (replicaEquiv n C (k₂, c₂), s₂) =
      if k₁ = k₂ then
        if c₁ = c₂ then M.covTensor x (k₁, s₁) (k₂, s₂) else 0
      else (1 / (C : ℝ)) * M.covTensor x (k₁, s₁) (k₂, s₂) := by
  let lhs := (replicaPop M C).covTensor (liftReplicaVec C x)
    (replicaEquiv n C (k₁, c₁), s₁) (replicaEquiv n C (k₂, c₂), s₂)
  change lhs = _
  have expand_lhs : lhs =
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        ∑ γ : Fin d → Fin C,
          ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
            ∏ a : Fin d, x (κ a, s a)) *
            channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k₁, c₁), s₁) *
            channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k₂, c₂), s₂) := by
    dsimp [lhs]
    rw [HeterogeneousPopulation.covTensor_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Equiv.sum_comp (tupleEquiv n C d), Fintype.sum_prod_type]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Fin C)))]
    refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    simp [HeterogeneousPopulation.channelFlux_def, replicaPop_rate, tupleEquiv_apply]
  rw [expand_lhs]
  by_cases hk12 : k₁ = k₂
  · subst hk12
    by_cases hc12 : c₁ = c₂
    · subst hc12
      simp only [↓reduceIte, HeterogeneousPopulation.covTensor_def]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      by_cases hκ : Function.Injective κ
      · by_cases hk : ∃ a₀ : Fin d, κ a₀ = k₁
        · rcases hk with ⟨a₀, ha₀⟩
          have hterm : ∀ γ : Fin d → Fin C,
              ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
                ∏ a : Fin d, x (κ a, s a)) *
                channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k₁, c₁), s₁) *
                channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k₁, c₁), s₂) =
              ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
                (∏ a : Fin d, x (κ a, s a)) *
                channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₁, s₂)) *
                (if γ a₀ = c₁ then 1 else 0) := fun γ ↦ by
            rw [channelDisp_replica_of_injective hκ γ s s' ha₀ c₁ s₁,
              channelDisp_replica_of_injective hκ γ s s' ha₀ c₁ s₂]
            split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hcnt : (∑ γ : Fin d → Fin C, if γ a₀ = c₁ then (1 : ℝ) else 0) =
              (C : ℝ) ^ (d - 1) := by
            simpa using sum_pi_ite_mem_eq ({a₀} : Finset (Fin d)) (fun _ ↦ c₁)
          rw [hcnt, HeterogeneousPopulation.channelFlux_def]
          calc ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
                (∏ a : Fin d, x (κ a, s a)) *
                channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₁, s₂)) * (C : ℝ) ^ (d - 1)
              = ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 1)) *
                  M.rate d κ s s' * (∏ a : Fin d, x (κ a, s a)) *
                  channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₁, s₂) := by ring
            _ = _ := by rw [inv_nat_mul_pow_mul_pow_sub_one hC]
        · have hk' : k₁ ∉ Set.range κ := fun ⟨a₀, ha₀⟩ ↦ hk ⟨a₀, ha₀⟩
          have h0 : ∀ γ : Fin d → Fin C,
              channelDisp (tupleEquiv n C d (κ, γ)) s s'
                (replicaEquiv n C (k₁, c₁), s₁) = 0 :=
            fun γ ↦ channelDisp_replica_eq_zero_of_notMem κ γ s s' hk' c₁ s₁
          simp_rw [h0, mul_zero, zero_mul, Finset.sum_const_zero]
          rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₁, s₁)) hk', mul_zero, zero_mul]
      · simp [HeterogeneousPopulation.channelFlux_def, M.rate_of_not_injective hκ s s']
    · simp only [↓reduceIte, hc12]
      refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun κ _ ↦
        Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦
        Finset.sum_eq_zero fun γ _ ↦ ?_
      by_cases hκ : Function.Injective κ
      · by_cases hk : ∃ a₀ : Fin d, κ a₀ = k₁
        · rcases hk with ⟨a₀, ha₀⟩
          rw [channelDisp_replica_of_injective hκ γ s s' ha₀ c₁ s₁,
            channelDisp_replica_of_injective hκ γ s s' ha₀ c₂ s₂]
          by_cases hγ : γ a₀ = c₁
          · simp [hγ, hc12]
          · simp [hγ]
        · have hk' : k₁ ∉ Set.range κ := fun ⟨a₀, ha₀⟩ ↦ hk ⟨a₀, ha₀⟩
          rw [channelDisp_replica_eq_zero_of_notMem κ γ s s' hk' c₁ s₁, mul_zero, zero_mul]
      · rw [M.rate_of_not_injective hκ s s', mul_zero, zero_mul, zero_mul, zero_mul]
  · simp only [hk12, ↓reduceIte, HeterogeneousPopulation.covTensor_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    by_cases hκ : Function.Injective κ
    · by_cases hk1 : ∃ a₁ : Fin d, κ a₁ = k₁
      · by_cases hk2 : ∃ a₂ : Fin d, κ a₂ = k₂
        · rcases hk1 with ⟨a₁, ha₁⟩
          rcases hk2 with ⟨a₂, ha₂⟩
          have ha12 : a₁ ≠ a₂ := fun h ↦ hk12 (ha₁.symm.trans (congrArg κ h |>.trans ha₂))
          have hd2 : 2 ≤ d := by
            have hsub := Finset.card_le_univ ({a₁, a₂} : Finset (Fin d))
            rwa [Finset.card_pair ha12, Fintype.card_fin] at hsub
          let A : Finset (Fin d) := {a₁, a₂}
          let tgt : Fin d → Fin C := fun a ↦ if a = a₁ then c₁ else c₂
          have hterm : ∀ γ : Fin d → Fin C,
              ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
                ∏ a : Fin d, x (κ a, s a)) *
                channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k₁, c₁), s₁) *
                channelDisp (tupleEquiv n C d (κ, γ)) s s' (replicaEquiv n C (k₂, c₂), s₂) =
              ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
                (∏ a : Fin d, x (κ a, s a)) *
                channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂)) *
                (if ∀ a ∈ A, γ a = tgt a then 1 else 0) := fun γ ↦ by
            rw [channelDisp_replica_of_injective hκ γ s s' ha₁ c₁ s₁,
              channelDisp_replica_of_injective hκ γ s s' ha₂ c₂ s₂]
            by_cases h1 : γ a₁ = c₁ <;> by_cases h2 : γ a₂ = c₂
            · have hall : ∀ a ∈ A, γ a = tgt a := fun a ha ↦ by
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · simp [tgt, h1]
                · rw [Finset.mem_singleton.mp ha']; simp [tgt, ha12.symm, h2]
              rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]; simp [h1, h2]
            · have hall : ¬ ∀ a ∈ A, γ a = tgt a := fun hall ↦
                h2 (by simpa [tgt, ha12.symm] using hall a₂ (by simp [A]))
              rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]; simp [h1, h2]
            all_goals
              have hall : ¬ ∀ a ∈ A, γ a = tgt a := fun hall ↦
                h1 (by simpa [tgt] using hall a₁ (by simp [A]))
              rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]; simp [h1, h2]
          simp_rw [hterm, ← Finset.mul_sum, sum_pi_ite_mem_eq A tgt]
          have hA : A.card = 2 := Finset.card_pair ha12
          rw [hA, HeterogeneousPopulation.channelFlux_def]
          calc ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ s s' *
                (∏ a : Fin d, x (κ a, s a)) *
                channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂)) * (C : ℝ) ^ (d - 2)
              = ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 2)) *
                  M.rate d κ s s' * (∏ a : Fin d, x (κ a, s a)) *
                  channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂) := by ring
            _ = _ := by rw [inv_nat_mul_pow_mul_pow_sub_two hC hd2]; ring
        · have hk2' : k₂ ∉ Set.range κ := fun ⟨a₂, ha₂⟩ ↦ hk2 ⟨a₂, ha₂⟩
          have h0 : ∀ γ : Fin d → Fin C,
              channelDisp (tupleEquiv n C d (κ, γ)) s s'
                (replicaEquiv n C (k₂, c₂), s₂) = 0 :=
            fun γ ↦ channelDisp_replica_eq_zero_of_notMem κ γ s s' hk2' c₂ s₂
          simp_rw [h0, mul_zero, Finset.sum_const_zero]
          rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₂, s₂)) hk2', mul_zero, mul_zero]
      · have hk1' : k₁ ∉ Set.range κ := fun ⟨a₁, ha₁⟩ ↦ hk1 ⟨a₁, ha₁⟩
        have h0 : ∀ γ : Fin d → Fin C,
            channelDisp (tupleEquiv n C d (κ, γ)) s s'
              (replicaEquiv n C (k₁, c₁), s₁) = 0 :=
          fun γ ↦ channelDisp_replica_eq_zero_of_notMem κ γ s s' hk1' c₁ s₁
        simp_rw [h0, mul_zero, zero_mul, Finset.sum_const_zero]
        rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₁, s₁)) hk1',
          mul_zero, zero_mul, mul_zero]
    · simp [HeterogeneousPopulation.channelFlux_def, M.rate_of_not_injective hκ s s']

/-! ### 5. Class-Averaged Marginal Probabilities and $O(1 / (n C))$ Mean-Field Accuracy -/

/-- Expected fraction $\mathbb{E}[X^{[C\text{ copies}]}_{(k, s)}(t)]$ of replicas of class $k$
in state $s$ at time $t$ starting from identical initial states `liftReplicaCfg C cfg₀`
(Section 4.3, `draft.tex:545–555`, `595–612`). -/
def replicaClassProb {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) (cfg₀ : Fin n → S) (t : ℝ)
    (k : Fin n) (s : S) : ℝ :=
  (1 / (C : ℝ)) * ∑ c : Fin C,
    (replicaPop M C).objectStateProb (liftReplicaCfg C cfg₀) t (replicaEquiv n C (k, c)) s

/-- Definitional expansion of `replicaClassProb`. -/
theorem replicaClassProb_def {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) (cfg₀ : Fin n → S) (t : ℝ)
    (k : Fin n) (s : S) :
    replicaClassProb M C cfg₀ t k s = (1 / (C : ℝ)) * ∑ c : Fin C,
      (replicaPop M C).objectStateProb (liftReplicaCfg C cfg₀) t
        (replicaEquiv n C (k, c)) s := by rfl

/-- `replicaClassProb` equals the class average of `(replicaPop M C).expectedState`. -/
theorem replicaClassProb_eq_avgReplicaVec_expectedState {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) (C : ℕ) (cfg₀ : Fin n → S) (t : ℝ)
    (k : Fin n) (s : S) :
    replicaClassProb M C cfg₀ t k s =
      avgReplicaVec C ((replicaPop M C).expectedState (liftReplicaCfg C cfg₀) t) (k, s) := by
  rw [replicaClassProb_def, avgReplicaVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦
    (replicaPop M C).objectStateProb_eq_expectedState _ t (replicaEquiv n C (k, c)) s

/-- `replicaClassProb` expressed as CTMC expectation of the class-averaged indicator. -/
theorem replicaClassProb_eq_ctmcExpect {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) (cfg₀ : Fin n → S) (t : ℝ)
    (k : Fin n) (s : S) :
    replicaClassProb M C cfg₀ t k s = (replicaPop M C).ctmcExpect (liftReplicaCfg C cfg₀) t
      (fun cfg' ↦ (1 / (C : ℝ)) * ∑ c : Fin C, binaryState cfg' (replicaEquiv n C (k, c), s)) := by
  rw [replicaClassProb_eq_avgReplicaVec_expectedState, avgReplicaVec_apply]
  have hsum : (fun cfg' : Fin (n * C) → S ↦
      (1 / (C : ℝ)) * ∑ c : Fin C, binaryState cfg' (replicaEquiv n C (k, c), s)) =
      (1 / (C : ℝ)) • ∑ c : Fin C, fun cfg' ↦ binaryState cfg' (replicaEquiv n C (k, c), s) := by
    ext cfg'; simp [Finset.sum_apply]
  rw [hsum, HeterogeneousPopulation.ctmcExpect_smul, HeterogeneousPopulation.ctmcExpect_def,
    map_sum, Finset.sum_apply]
  rfl

/-- Nonnegativity of `replicaClassProb` for `0 ≤ t`. -/
theorem replicaClassProb_nonneg {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s : S) :
    0 ≤ replicaClassProb M C cfg₀ t k s := by
  rw [replicaClassProb_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦
    (replicaPop M C).objectStateProb_nonneg (liftReplicaCfg C cfg₀) ht _ s)

/-- Normalization of `replicaClassProb` across states `s : S` (`0 < C`, `0 ≤ t`). -/
theorem sum_replicaClassProb_eq_one {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C) (cfg₀ : Fin n → S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) :
    ∑ s : S, replicaClassProb M C cfg₀ t k s = 1 := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  simp_rw [replicaClassProb_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [(replicaPop M C).sum_objectStateProb_eq_one (liftReplicaCfg C cfg₀) ht]
  simp [hCr]

/-- Empirical $O(1 / (n C))$ mean-field accuracy for an arbitrary initial $C$-replica configuration
`cfgRep₀ : Fin (n * C) → S` (`0 < C`, `0 ≤ t`, Section 4.3). -/
theorem replicaEmpiricalClassProb_meanField_accuracy {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfgRep₀ : Fin (n * C) → S)
    (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |(1 / (C : ℝ)) * ∑ c : Fin C,
        (replicaPop M C).objectStateProb cfgRep₀ t (replicaEquiv n C (k, c)) s -
      M.meanFieldFlow (avgReplicaVec C (binaryState cfgRep₀)) t (k, s)| ≤
      mfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [← avgReplicaVec_meanFieldFlow M hC (binaryState_mem_simplexHull cfgRep₀) ht,
    avgReplicaVec_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (C : ℝ)), ← Finset.sum_sub_distrib]
  have hbound : |∑ c : Fin C,
      ((replicaPop M C).objectStateProb cfgRep₀ t (replicaEquiv n C (k, c)) s -
        (replicaPop M C).meanFieldFlow (binaryState cfgRep₀) t (replicaEquiv n C (k, c), s))| ≤
      ∑ _c : Fin C, (mfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦
      (replicaPop M C).abs_objectStateProb_sub_meanFieldFlow_le
        (isRateBounded_replicaPop M C hM) cfgRep₀ (replicaEquiv n C (k, c)) s ht)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Mean-field $O(1 / (n C))$ accuracy for the $C$-replica system starting from class-constant
configuration `liftReplicaCfg C cfg₀` (`0 < C`, `0 ≤ t`, Section 4.3). -/
theorem replicaClassProb_meanField_accuracy {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S)
    (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |replicaClassProb M C cfg₀ t k s - M.meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
      mfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ) := by
  have h := replicaEmpiricalClassProb_meanField_accuracy M hC hM (liftReplicaCfg C cfg₀) k s ht
  rwa [binaryState_liftReplicaCfg, avgReplicaVec_liftReplicaVec hC, ← replicaClassProb_def] at h

end Papers.arxiv_2111_01594
