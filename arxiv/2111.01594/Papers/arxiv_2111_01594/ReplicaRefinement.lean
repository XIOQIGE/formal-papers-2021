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

public import Papers.arxiv_2111_01594.RefinedMeanField
public import Papers.arxiv_2111_01594.ReplicaReduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Refined Mean-Field Reduction and $O(1 / (n C)^2)$ Accuracy for $C$-Replica Systems

Exact reduction of the linear refinement ODE solution $(v^{(nC)}, w^{(nC)})$ on class-constant
vectors `liftReplicaVec C x` to $(v^{(n)}, w^{(n)})$, copy-permutation invariance of the
first-moment refinement term $v^{(nC)}_{((k, c), s)} = \frac{1}{C} v^{(n)}_{(k, s)}$, and the
sharp $O(1 / (n C)^2)$ refined mean-field accuracy bound from
Section 4.3 (`draft.tex:593–612`) and Appendix B.2 (`draft.tex:1085–1090`) of Allmeier and Gast
(`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `sum_coordPartial_replicaPop_drift_liftReplicaVec`,
  `sum_coordPartial2_replicaPop_drift_liftReplicaVec`: exact first- and second-order partial
  derivative reductions of `(replicaPop M C).drift` on `liftReplicaVec C x`.
* `sum_replicaPop_refinementV_liftReplicaVec`,
  `avg_replicaPop_refinementW_liftReplicaVec`: exact closure of the summed first-moment refinement
  and class-pair-averaged covariance refinement `(vSum, wAvg)` onto
  `(M.refinementV, M.refinementW)`.
* `replicaPop_refinementV_liftReplicaVec_perm`, `replicaPop_refinementW_liftReplicaVec_perm`,
  `replicaPop_refinementV_liftReplicaVec_eq`, `replicaPop_refinementV_liftReplicaVec`:
  copy-permutation invariance and exact $1 / C$ scaling of individual replica refinement terms.
* `replicaEmpiricalClassProb_refined_accuracy`, `replicaClassProb_refined_accuracy`,
  `replicaPop_objectStateProb_sub_refined_le`: sharp $O(1 / (n C)^2)$ refined mean-field accuracy
  bounds for partially heterogeneous $C$-copy systems.
-/

public section

noncomputable section

open Filter Function Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Multilinear Partial Derivative Helpers and Replica Drift Partial Reductions -/

private theorem tupleEquiv_injective {n C d : ℕ} {κ : Fin d → Fin n}
    (hκ : Function.Injective κ) (γ : Fin d → Fin C) :
    Function.Injective (tupleEquiv n C d (κ, γ)) := by
  intro a₁ a₂ h
  simp only [tupleEquiv_apply] at h
  exact hκ (congrArg Prod.fst ((replicaEquiv n C).injective h))

private theorem coordPartial_finset_prod_notMem {n d : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    (I : Finset (Fin d)) (κ : Fin d → Fin n) (s₀ : Fin d → S) (i : Fin n × S)
    (hi : ∀ a ∈ I, (κ a, s₀ a) ≠ i) :
    coordPartial i (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) = fun _ ↦ 0 := by
  let _ := Fintype.ofFinite S
  induction I using Finset.induction_on with
  | empty =>
    ext x
    simp
  | @insert b I hb ih =>
    ext x
    have hfun : (fun y : Fin n × S → ℝ ↦ ∏ a ∈ insert b I, y (κ a, s₀ a)) =
        fun y ↦ y (κ b, s₀ b) * ∏ a ∈ I, y (κ a, s₀ a) := by
      ext y
      exact Finset.prod_insert hb
    have hd1 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ y (κ b, s₀ b)) x :=
      (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) (κ b, s₀ b)).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) x :=
      (contDiff_prod (n := ∞) fun a _ ↦
        contDiff_apply ℝ (fun _ ↦ ℝ) (κ a, s₀ a)).differentiable (by simp) x
    have hbi : (κ b, s₀ b) ≠ i := hi b (Finset.mem_insert_self b I)
    have hI0 := congrFun (ih fun a ha ↦ hi a (Finset.mem_insert_of_mem ha)) x
    rw [hfun, coordPartial_mul i hd1 hd2, coordPartial_eval,
      ite_eq_right_iff.mpr (fun h ↦ (hbi h).elim), hI0, zero_mul, mul_zero, add_zero]

private theorem coordPartial_finset_prod_mem {n d : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    {I : Finset (Fin d)} {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) {i : Fin n × S} {a₀ : Fin d} (ha₀ : a₀ ∈ I)
    (hi : (κ a₀, s₀ a₀) = i) :
    coordPartial i (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) =
      fun y ↦ ∏ a ∈ I.erase a₀, y (κ a, s₀ a) := by
  let _ := Fintype.ofFinite S
  ext x
  have hfun : (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) =
      fun y ↦ y (κ a₀, s₀ a₀) * ∏ a ∈ I.erase a₀, y (κ a, s₀ a) := by
    ext y
    exact (Finset.mul_prod_erase I (fun a ↦ y (κ a, s₀ a)) ha₀).symm
  have hd1 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ y (κ a₀, s₀ a₀)) x :=
    (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) (κ a₀, s₀ a₀)).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I.erase a₀, y (κ a, s₀ a)) x :=
    (contDiff_prod (n := ∞) fun a _ ↦
      contDiff_apply ℝ (fun _ ↦ ℝ) (κ a, s₀ a)).differentiable (by simp) x
  have herase : ∀ a ∈ I.erase a₀, (κ a, s₀ a) ≠ i := by
    intro a ha heq
    have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    exact hne (hκ ((congrArg Prod.fst heq).trans (congrArg Prod.fst hi.symm)))
  have h0 := congrFun (coordPartial_finset_prod_notMem (I.erase a₀) κ s₀ i herase) x
  rw [hfun, coordPartial_mul i hd1 hd2, coordPartial_eval,
    ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), h0, one_mul, mul_zero, add_zero]

private theorem iteratedCoordPartial_drift_eq {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (is : List (Fin n × S))
    (p : Fin n × S) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ M.drift y p) x =
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * channelDisp κ s s' p) *
          iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x := by
  have hdr : (fun y ↦ M.drift y p) =
      fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' y * channelDisp κ s s' p := by
    ext y
    exact M.drift_apply y p
  rw [hdr, iteratedCoordPartial_sum is (Finset.Icc 1 dMax) (fun d _ ↦
    ContDiff.sum fun κ _ ↦ ContDiff.sum fun s _ ↦ ContDiff.sum fun s' _ ↦
      (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [iteratedCoordPartial_sum is Finset.univ (fun κ _ ↦
    ContDiff.sum fun s _ ↦ ContDiff.sum fun s' _ ↦
      (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [iteratedCoordPartial_sum is Finset.univ (fun s _ ↦
    ContDiff.sum fun s' _ ↦ (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [iteratedCoordPartial_sum is Finset.univ (fun s' _ ↦
    (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hflux : (fun y ↦ M.channelFlux κ s s' y * channelDisp κ s s' p) =
      fun y ↦ ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * channelDisp κ s s' p) *
        ∏ a : Fin d, y (κ a, s a) := by
    ext y
    rw [M.channelFlux_def]
    ring
  rw [hflux, iteratedCoordPartial_const_mul]

private theorem sum_coordPartial_prod_liftReplicaVec {n C d : ℕ} {S : Type*}
    [Finite S] [DecidableEq S] {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) (x : Fin n × S → ℝ) (k' : Fin n) (c' : Fin C) (s' : S) :
    (∑ γ : Fin d → Fin C,
      coordPartial (replicaEquiv n C (k', c'), s')
        (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)) (liftReplicaVec C x)) =
      (C : ℝ) ^ (d - 1) * coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a)) x := by
  by_cases hmem : ∃ a₀ : Fin d, κ a₀ = k' ∧ s₀ a₀ = s'
  · rcases hmem with ⟨a₀, ha₀_k, ha₀_s⟩
    have hrhs : coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a)) x =
        ∏ a ∈ Finset.univ.erase a₀, x (κ a, s₀ a) := by
      have hfn := coordPartial_finset_prod_mem (I := Finset.univ) hκ s₀ (Finset.mem_univ a₀)
        (show (κ a₀, s₀ a₀) = (k', s') from Prod.ext ha₀_k ha₀_s)
      exact congrFun hfn x
    have hlhs : ∀ γ : Fin d → Fin C,
        coordPartial (replicaEquiv n C (k', c'), s')
          (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)) (liftReplicaVec C x) =
          (if γ a₀ = c' then (1 : ℝ) else 0) *
            coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a)) x := fun γ ↦ by
      rw [hrhs]
      by_cases hγ : γ a₀ = c'
      · have heq : (tupleEquiv n C d (κ, γ) a₀, s₀ a₀) = (replicaEquiv n C (k', c'), s') := by
          simp [tupleEquiv_apply, ha₀_k, ha₀_s, hγ]
        have hfn := coordPartial_finset_prod_mem (I := Finset.univ)
          (tupleEquiv_injective hκ γ) s₀ (Finset.mem_univ a₀) heq
        have heval : (∏ a ∈ Finset.univ.erase a₀,
            liftReplicaVec C x (tupleEquiv n C d (κ, γ) a, s₀ a)) =
            ∏ a ∈ Finset.univ.erase a₀, x (κ a, s₀ a) :=
          Finset.prod_congr rfl fun a _ ↦ by
            simp only [tupleEquiv_apply, liftReplicaVec_apply_equiv]
        rw [congrFun hfn (liftReplicaVec C x), heval,
          ite_eq_left_iff.mpr (fun h ↦ (h hγ).elim), one_mul]
      · have hnot : ∀ a ∈ (Finset.univ : Finset (Fin d)),
            (tupleEquiv n C d (κ, γ) a, s₀ a) ≠ (replicaEquiv n C (k', c'), s') := by
          intro a _ heq
          have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k', c') := by
            simpa [tupleEquiv_apply] using congrArg Prod.fst heq
          have hp := (replicaEquiv n C).injective hfst
          have ha_eq : a = a₀ := hκ ((congrArg Prod.fst hp).trans ha₀_k.symm)
          subst ha_eq
          exact hγ (congrArg Prod.snd hp)
        have hfn := coordPartial_finset_prod_notMem Finset.univ (tupleEquiv n C d (κ, γ)) s₀
          (replicaEquiv n C (k', c'), s') hnot
        rw [congrFun hfn (liftReplicaVec C x),
          ite_eq_right_iff.mpr (fun h ↦ (hγ h).elim), zero_mul]
    simp_rw [hlhs, ← Finset.sum_mul]
    have hcnt : (∑ γ : Fin d → Fin C, if γ a₀ = c' then (1 : ℝ) else 0) = (C : ℝ) ^ (d - 1) := by
      simpa using sum_pi_ite_mem_eq ({a₀} : Finset (Fin d)) (fun _ ↦ c')
    rw [hcnt]
  · push Not at hmem
    have hrhs : coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a)) x = 0 := by
      have hfn := coordPartial_finset_prod_notMem Finset.univ κ s₀ (k', s')
        fun a _ h ↦ hmem a (congrArg Prod.fst h) (congrArg Prod.snd h)
      exact congrFun hfn x
    have hlhs : ∀ γ : Fin d → Fin C,
        coordPartial (replicaEquiv n C (k', c'), s')
          (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a))
          (liftReplicaVec C x) = 0 := fun γ ↦ by
      have hnot : ∀ a ∈ (Finset.univ : Finset (Fin d)),
          (tupleEquiv n C d (κ, γ) a, s₀ a) ≠ (replicaEquiv n C (k', c'), s') := by
        intro a _ heq
        have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k', c') := by
          simpa [tupleEquiv_apply] using congrArg Prod.fst heq
        have hp := (replicaEquiv n C).injective hfst
        exact hmem a (congrArg Prod.fst hp) (congrArg Prod.snd heq)
      have hfn := coordPartial_finset_prod_notMem Finset.univ (tupleEquiv n C d (κ, γ)) s₀
        (replicaEquiv n C (k', c'), s') hnot
      exact congrFun hfn (liftReplicaVec C x)
    rw [Finset.sum_eq_zero (fun γ _ ↦ hlhs γ), hrhs, mul_zero]

private theorem sum_coordPartial2_prod_liftReplicaVec_term {n C d : ℕ} {S : Type*}
    [Finite S] [DecidableEq S] (hC : 0 < C) {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) (x : Fin n × S → ℝ) {k' k'' : Fin n} (hk : k' ≠ k'')
    (c' c'' : Fin C) (s' s'' : S) :
    ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) *
      ∑ γ : Fin d → Fin C,
        coordPartial (replicaEquiv n C (k'', c''), s'')
          (coordPartial (replicaEquiv n C (k', c'), s')
            (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)))
          (liftReplicaVec C x)) =
      (1 / (C : ℝ)) * ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) *
        coordPartial (k'', s'')
          (coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a))) x) := by
  by_cases hmem1 : ∃ a₁ : Fin d, κ a₁ = k' ∧ s₀ a₁ = s'
  · rcases hmem1 with ⟨a₁, ha₁_k, ha₁_s⟩
    have h1_rhs : coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a)) =
        fun w ↦ ∏ a ∈ Finset.univ.erase a₁, w (κ a, s₀ a) :=
      coordPartial_finset_prod_mem (I := Finset.univ) hκ s₀ (Finset.mem_univ a₁)
        (show (κ a₁, s₀ a₁) = (k', s') from Prod.ext ha₁_k ha₁_s)
    by_cases hmem2 : ∃ a₂ : Fin d, κ a₂ = k'' ∧ s₀ a₂ = s''
    · rcases hmem2 with ⟨a₂, ha₂_k, ha₂_s⟩
      have ha12 : a₁ ≠ a₂ := fun h ↦ hk (ha₁_k.symm.trans (congrArg κ h |>.trans ha₂_k))
      have ha₂_erase : a₂ ∈ (Finset.univ : Finset (Fin d)).erase a₁ :=
        Finset.mem_erase.mpr ⟨ha12.symm, Finset.mem_univ a₂⟩
      have hd2 : 2 ≤ d := by
        have hsub := Finset.card_le_univ ({a₁, a₂} : Finset (Fin d))
        rwa [Finset.card_pair ha12, Fintype.card_fin] at hsub
      have h2_rhs : coordPartial (k'', s'')
          (coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a))) x =
          ∏ a ∈ (Finset.univ.erase a₁).erase a₂, x (κ a, s₀ a) := by
        rw [h1_rhs]
        exact congrFun (coordPartial_finset_prod_mem hκ s₀ ha₂_erase
          (show (κ a₂, s₀ a₂) = (k'', s'') from Prod.ext ha₂_k ha₂_s)) x
      let A : Finset (Fin d) := {a₁, a₂}
      let tgt : Fin d → Fin C := fun a ↦ if a = a₁ then c' else c''
      have hlhs : ∀ γ : Fin d → Fin C,
          coordPartial (replicaEquiv n C (k'', c''), s'')
            (coordPartial (replicaEquiv n C (k', c'), s')
              (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)))
            (liftReplicaVec C x) =
            (if ∀ a ∈ A, γ a = tgt a then (1 : ℝ) else 0) *
              coordPartial (k'', s'')
                (coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a))) x := fun γ ↦ by
        rw [h2_rhs]
        by_cases h1 : γ a₁ = c'
        · have heq1 : (tupleEquiv n C d (κ, γ) a₁, s₀ a₁) =
              (replicaEquiv n C (k', c'), s') := by
            simp [tupleEquiv_apply, ha₁_k, ha₁_s, h1]
          have h1_lhs := coordPartial_finset_prod_mem (I := Finset.univ)
            (tupleEquiv_injective hκ γ) s₀ (Finset.mem_univ a₁) heq1
          rw [h1_lhs]
          by_cases h2 : γ a₂ = c''
          · have hall : ∀ a ∈ A, γ a = tgt a := fun a ha ↦ by
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · simp [tgt, h1]
              · rw [Finset.mem_singleton.mp ha']
                simp [tgt, ha12.symm, h2]
            have heq2 : (tupleEquiv n C d (κ, γ) a₂, s₀ a₂) =
                (replicaEquiv n C (k'', c''), s'') := by
              simp [tupleEquiv_apply, ha₂_k, ha₂_s, h2]
            have h2_lhs := coordPartial_finset_prod_mem (tupleEquiv_injective hκ γ) s₀
              ha₂_erase heq2
            have heval : (∏ a ∈ (Finset.univ.erase a₁).erase a₂,
                liftReplicaVec C x (tupleEquiv n C d (κ, γ) a, s₀ a)) =
                ∏ a ∈ (Finset.univ.erase a₁).erase a₂, x (κ a, s₀ a) :=
              Finset.prod_congr rfl fun a _ ↦ by
                simp only [tupleEquiv_apply, liftReplicaVec_apply_equiv]
            rw [congrFun h2_lhs (liftReplicaVec C x), heval,
              ite_eq_left_iff.mpr (fun h ↦ (h hall).elim), one_mul]
          · have hall : ¬ ∀ a ∈ A, γ a = tgt a := fun hall ↦
              h2 (by simpa [tgt, ha12.symm] using hall a₂ (by simp [A]))
            have hnot2 : ∀ a ∈ Finset.univ.erase a₁,
                (tupleEquiv n C d (κ, γ) a, s₀ a) ≠ (replicaEquiv n C (k'', c''), s'') := by
              intro a _ heq
              have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k'', c'') := by
                simpa [tupleEquiv_apply] using congrArg Prod.fst heq
              have hp := (replicaEquiv n C).injective hfst
              have ha_eq : a = a₂ := hκ ((congrArg Prod.fst hp).trans ha₂_k.symm)
              subst ha_eq
              exact h2 (congrArg Prod.snd hp)
            have h2_lhs := coordPartial_finset_prod_notMem (Finset.univ.erase a₁)
              (tupleEquiv n C d (κ, γ)) s₀ (replicaEquiv n C (k'', c''), s'') hnot2
            rw [congrFun h2_lhs (liftReplicaVec C x),
              ite_eq_right_iff.mpr (fun h ↦ (hall h).elim), zero_mul]
        · have hall : ¬ ∀ a ∈ A, γ a = tgt a := fun hall ↦
            h1 (by simpa [tgt] using hall a₁ (by simp [A]))
          have hnot1 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
              (tupleEquiv n C d (κ, γ) a, s₀ a) ≠ (replicaEquiv n C (k', c'), s') := by
            intro a _ heq
            have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k', c') := by
              simpa [tupleEquiv_apply] using congrArg Prod.fst heq
            have hp := (replicaEquiv n C).injective hfst
            have ha_eq : a = a₁ := hκ ((congrArg Prod.fst hp).trans ha₁_k.symm)
            subst ha_eq
            exact h1 (congrArg Prod.snd hp)
          have h1_lhs := coordPartial_finset_prod_notMem Finset.univ
            (tupleEquiv n C d (κ, γ)) s₀ (replicaEquiv n C (k', c'), s') hnot1
          rw [h1_lhs, coordPartial_const,
            ite_eq_right_iff.mpr (fun h ↦ (hall h).elim), zero_mul]
      simp_rw [hlhs, ← Finset.sum_mul, sum_pi_ite_mem_eq A tgt]
      have hA : A.card = 2 := Finset.card_pair ha12
      rw [hA, ← mul_assoc, inv_nat_mul_pow_mul_pow_sub_two hC hd2, mul_assoc]
    · push Not at hmem2
      have h2_rhs : coordPartial (k'', s'')
          (coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a))) x = 0 := by
        rw [h1_rhs]
        exact congrFun (coordPartial_finset_prod_notMem (Finset.univ.erase a₁) κ s₀ (k'', s'')
          fun a _ h ↦ hmem2 a (congrArg Prod.fst h) (congrArg Prod.snd h)) x
      have h2_lhs : ∀ γ : Fin d → Fin C,
          coordPartial (replicaEquiv n C (k'', c''), s'')
            (coordPartial (replicaEquiv n C (k', c'), s')
              (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)))
            (liftReplicaVec C x) = 0 := fun γ ↦ by
        by_cases h1 : γ a₁ = c'
        · have heq1 : (tupleEquiv n C d (κ, γ) a₁, s₀ a₁) =
              (replicaEquiv n C (k', c'), s') := by
            simp [tupleEquiv_apply, ha₁_k, ha₁_s, h1]
          rw [coordPartial_finset_prod_mem (I := Finset.univ)
            (tupleEquiv_injective hκ γ) s₀ (Finset.mem_univ a₁) heq1]
          refine congrFun (coordPartial_finset_prod_notMem (Finset.univ.erase a₁)
            (tupleEquiv n C d (κ, γ)) s₀ (replicaEquiv n C (k'', c''), s'') ?_) _
          intro a _ heq
          have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k'', c'') := by
            simpa [tupleEquiv_apply] using congrArg Prod.fst heq
          have hp := (replicaEquiv n C).injective hfst
          exact hmem2 a (congrArg Prod.fst hp) (congrArg Prod.snd heq)
        · have hnot1 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
              (tupleEquiv n C d (κ, γ) a, s₀ a) ≠ (replicaEquiv n C (k', c'), s') := by
            intro a _ heq
            have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k', c') := by
              simpa [tupleEquiv_apply] using congrArg Prod.fst heq
            have hp := (replicaEquiv n C).injective hfst
            have ha_eq : a = a₁ := hκ ((congrArg Prod.fst hp).trans ha₁_k.symm)
            subst ha_eq
            exact h1 (congrArg Prod.snd hp)
          rw [coordPartial_finset_prod_notMem Finset.univ (tupleEquiv n C d (κ, γ)) s₀
            (replicaEquiv n C (k', c'), s') hnot1, coordPartial_const]
      rw [Finset.sum_eq_zero (fun γ _ ↦ h2_lhs γ), h2_rhs, mul_zero, mul_zero, mul_zero]
  · push Not at hmem1
    have h1_rhs : coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, s₀ a)) = fun _ ↦ 0 :=
      coordPartial_finset_prod_notMem Finset.univ κ s₀ (k', s')
        fun a _ h ↦ hmem1 a (congrArg Prod.fst h) (congrArg Prod.snd h)
    have h1_lhs : ∀ γ : Fin d → Fin C,
        coordPartial (replicaEquiv n C (k', c'), s')
          (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)) = fun _ ↦ 0 := fun γ ↦ by
      refine coordPartial_finset_prod_notMem Finset.univ (tupleEquiv n C d (κ, γ)) s₀
        (replicaEquiv n C (k', c'), s') ?_
      intro a _ heq
      have hfst : replicaEquiv n C (κ a, γ a) = replicaEquiv n C (k', c') := by
        simpa [tupleEquiv_apply] using congrArg Prod.fst heq
      have hp := (replicaEquiv n C).injective hfst
      exact hmem1 a (congrArg Prod.fst hp) (congrArg Prod.snd heq)
    have h2_lhs : ∀ γ : Fin d → Fin C,
        coordPartial (replicaEquiv n C (k'', c''), s'')
          (coordPartial (replicaEquiv n C (k', c'), s')
            (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, s₀ a)))
          (liftReplicaVec C x) = 0 := fun γ ↦ by
      rw [h1_lhs γ, coordPartial_const]
    rw [Finset.sum_eq_zero (fun γ _ ↦ h2_lhs γ), h1_rhs, coordPartial_const,
      mul_zero, mul_zero, mul_zero]

/-- Exact first-order partial derivative reduction of `(replicaPop M C).drift` summed over all
output copies `c : Fin C` at `liftReplicaVec C x` (`0 < C`). -/
theorem sum_coordPartial_replicaPop_drift_liftReplicaVec {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) (x : Fin n × S → ℝ) (k k' : Fin n) (c' : Fin C) (s s' : S) :
    (∑ c : Fin C, coordPartial (replicaEquiv n C (k', c'), s')
      (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s))
      (liftReplicaVec C x)) =
      coordPartial (k', s') (fun w ↦ M.drift w (k, s)) x := by
  have hlhs : ∀ c : Fin C,
      coordPartial (replicaEquiv n C (k', c'), s')
        (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s))
        (liftReplicaVec C x) =
        ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ γ : Fin d → Fin C,
          ∑ st : Fin d → S, ∑ st' : Fin d → S,
            ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ st st' *
              channelDisp (tupleEquiv n C d (κ, γ)) st st' (replicaEquiv n C (k, c), s)) *
              coordPartial (replicaEquiv n C (k', c'), s')
                (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, st a))
                (liftReplicaVec C x) := fun c ↦ by
    change iteratedCoordPartial [(replicaEquiv n C (k', c'), s')]
      (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s)) (liftReplicaVec C x) = _
    rw [iteratedCoordPartial_drift_eq (replicaPop M C)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Equiv.sum_comp (tupleEquiv n C d), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun st _ ↦ Finset.sum_congr rfl fun st' _ ↦ ?_
    simp [replicaPop_rate, tupleEquiv_apply]
  simp_rw [hlhs]
  rw [Finset.sum_comm]
  change (∑ d ∈ Finset.Icc 1 dMax, ∑ c : Fin C, ∑ κ : Fin d → Fin n, ∑ γ : Fin d → Fin C,
      ∑ st : Fin d → S, ∑ st' : Fin d → S, _) =
    iteratedCoordPartial [(k', s')] (fun w ↦ M.drift w (k, s)) x
  rw [iteratedCoordPartial_drift_eq M]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  by_cases hκ : Function.Injective κ
  · rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin C)))
      (t := (Finset.univ : Finset (Fin d → S)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Fin C)))
      (t := (Finset.univ : Finset (Fin d → S)))]
    refine Finset.sum_congr rfl fun st _ ↦ Finset.sum_congr rfl fun st' _ ↦ ?_
    have hterm : ∀ γ : Fin d → Fin C,
        (∑ c : Fin C,
          ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ st st' *
            channelDisp (tupleEquiv n C d (κ, γ)) st st' (replicaEquiv n C (k, c), s)) *
            coordPartial (replicaEquiv n C (k', c'), s')
              (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, st a))
              (liftReplicaVec C x)) =
          ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ st st' *
            channelDisp κ st st' (k, s)) *
            coordPartial (replicaEquiv n C (k', c'), s')
              (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, st a))
              (liftReplicaVec C x) := fun γ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_channelDisp_replica]
    simp_rw [hterm, ← Finset.mul_sum, sum_coordPartial_prod_liftReplicaVec hκ st x k' c' s']
    calc ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ st st' *
            channelDisp κ st st' (k, s)) *
          ((C : ℝ) ^ (d - 1) * coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, st a)) x)
        = ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * (C : ℝ) ^ (d - 1)) *
            M.rate d κ st st' * channelDisp κ st st' (k, s) *
            coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, st a)) x := by ring
      _ = _ := by
        rw [inv_nat_mul_pow_mul_pow_sub_one hC]
        simp only [iteratedCoordPartial_cons, iteratedCoordPartial_nil]
  · simp [M.rate_of_not_injective hκ]

/-- Exact second-order partial derivative reduction of `(replicaPop M C).drift` summed over all
output copies `c : Fin C` at `liftReplicaVec C x` (`0 < C`). -/
theorem sum_coordPartial2_replicaPop_drift_liftReplicaVec {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) (x : Fin n × S → ℝ)
    (k k' k'' : Fin n) (c' c'' : Fin C) (s s' s'' : S) :
    (∑ c : Fin C,
      coordPartial (replicaEquiv n C (k'', c''), s'')
        (coordPartial (replicaEquiv n C (k', c'), s')
          (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s)))
        (liftReplicaVec C x)) =
      (1 / (C : ℝ)) *
        coordPartial (k'', s'') (coordPartial (k', s') (fun w ↦ M.drift w (k, s))) x := by
  by_cases hk : k' = k''
  · subst hk
    have hrhs : coordPartial (k', s'') (coordPartial (k', s') (fun w ↦ M.drift w (k, s))) x =
        0 := by
      change iteratedCoordPartial [(k', s''), (k', s')] (fun w ↦ M.drift w (k, s)) x = 0
      rw [iteratedCoordPartial_drift_eq M]
      refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun κ _ ↦
        Finset.sum_eq_zero fun st _ ↦ Finset.sum_eq_zero fun st' _ ↦ ?_
      by_cases hκ : Function.Injective κ
      · rw [iteratedCoordPartial_prod_eq_zero_of_not_nodup hκ st (by simp) x, mul_zero]
      · rw [M.rate_of_not_injective hκ st st', mul_zero, zero_mul, zero_mul]
    have hlhs : ∀ c : Fin C,
        coordPartial (replicaEquiv n C (k', c''), s'')
          (coordPartial (replicaEquiv n C (k', c'), s')
            (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s)))
          (liftReplicaVec C x) = 0 := fun c ↦ by
      change iteratedCoordPartial [(replicaEquiv n C (k', c''), s''),
        (replicaEquiv n C (k', c'), s')]
        (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s))
        (liftReplicaVec C x) = 0
      rw [iteratedCoordPartial_drift_eq (replicaPop M C)]
      refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun kappa _ ↦
        Finset.sum_eq_zero fun st _ ↦ Finset.sum_eq_zero fun st' _ ↦ ?_
      by_cases hκ : Function.Injective (fun a ↦ ((replicaEquiv n C).symm (kappa a)).1)
      · have hkappa : Function.Injective kappa := fun a₁ a₂ h ↦
          hκ (congrArg (fun u ↦ ((replicaEquiv n C).symm u).1) h)
        by_cases hc : c' = c''
        · subst hc
          rw [iteratedCoordPartial_prod_eq_zero_of_not_nodup hkappa st (by simp)
            (liftReplicaVec C x), mul_zero]
        · have hnotMem :
              ∃ u ∈ [(replicaEquiv n C (k', c''), s''), (replicaEquiv n C (k', c'), s')],
                u.1 ∉ Set.range kappa := by
            by_contra hboth
            push Not at hboth
            rcases hboth (replicaEquiv n C (k', c''), s'') (by simp) with ⟨a₂, ha₂⟩
            rcases hboth (replicaEquiv n C (k', c'), s') (by simp) with ⟨a₁, ha₁⟩
            have hk1 : ((replicaEquiv n C).symm (kappa a₁)).1 = k' := by
              rw [ha₁, Equiv.symm_apply_apply]
            have hk2 : ((replicaEquiv n C).symm (kappa a₂)).1 = k' := by
              rw [ha₂, Equiv.symm_apply_apply]
            have ha12 : a₁ = a₂ := hκ (hk1.trans hk2.symm)
            rw [ha12, ha₂] at ha₁
            exact hc (congrArg Prod.snd ((replicaEquiv n C).injective ha₁)).symm
          rw [iteratedCoordPartial_prod_eq_zero_of_notMem_range hkappa st hnotMem
            (liftReplicaVec C x), mul_zero]
      · rw [replicaPop_rate, M.rate_of_not_injective hκ st st', mul_zero, zero_mul, zero_mul]
    rw [Finset.sum_eq_zero (fun c _ ↦ hlhs c), hrhs, mul_zero]
  · have hlhs : ∀ c : Fin C,
        coordPartial (replicaEquiv n C (k'', c''), s'')
          (coordPartial (replicaEquiv n C (k', c'), s')
            (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s)))
          (liftReplicaVec C x) =
          ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ γ : Fin d → Fin C,
            ∑ st : Fin d → S, ∑ st' : Fin d → S,
              ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ st st' *
                channelDisp (tupleEquiv n C d (κ, γ)) st st' (replicaEquiv n C (k, c), s)) *
                coordPartial (replicaEquiv n C (k'', c''), s'')
                  (coordPartial (replicaEquiv n C (k', c'), s')
                    (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, st a)))
                  (liftReplicaVec C x) := fun c ↦ by
      change iteratedCoordPartial [(replicaEquiv n C (k'', c''), s''),
        (replicaEquiv n C (k', c'), s')]
        (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s))
        (liftReplicaVec C x) = _
      rw [iteratedCoordPartial_drift_eq (replicaPop M C)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Equiv.sum_comp (tupleEquiv n C d), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun γ _ ↦
        Finset.sum_congr rfl fun st _ ↦ Finset.sum_congr rfl fun st' _ ↦ ?_
      simp [replicaPop_rate, tupleEquiv_apply]
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    change (∑ d ∈ Finset.Icc 1 dMax, ∑ c : Fin C, ∑ κ : Fin d → Fin n, ∑ γ : Fin d → Fin C,
        ∑ st : Fin d → S, ∑ st' : Fin d → S, _) =
      (1 / (C : ℝ)) * iteratedCoordPartial [(k'', s''), (k', s')] (fun w ↦ M.drift w (k, s)) x
    rw [iteratedCoordPartial_drift_eq M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    by_cases hκ : Function.Injective κ
    · rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin C)))
        (t := (Finset.univ : Finset (Fin d → S)))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Fin C)))
        (t := (Finset.univ : Finset (Fin d → S)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun st _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun st' _ ↦ ?_
      have hterm : ∀ γ : Fin d → Fin C,
          (∑ c : Fin C,
            ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) * M.rate d κ st st' *
              channelDisp (tupleEquiv n C d (κ, γ)) st st' (replicaEquiv n C (k, c), s)) *
              coordPartial (replicaEquiv n C (k'', c''), s'')
                (coordPartial (replicaEquiv n C (k', c'), s')
                  (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, st a)))
                (liftReplicaVec C x)) =
            (M.rate d κ st st' * channelDisp κ st st' (k, s)) *
              ((1 / ((d : ℝ) * ((n * C : ℕ) : ℝ) ^ (d - 1))) *
                coordPartial (replicaEquiv n C (k'', c''), s'')
                  (coordPartial (replicaEquiv n C (k', c'), s')
                    (fun z ↦ ∏ a : Fin d, z (tupleEquiv n C d (κ, γ) a, st a)))
                  (liftReplicaVec C x)) := fun γ ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_channelDisp_replica]
        ring
      simp_rw [hterm, ← Finset.mul_sum,
        sum_coordPartial2_prod_liftReplicaVec_term hC hκ st x hk c' c'' s' s'']
      change _ = (1 / (C : ℝ)) *
        (((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ st st' * channelDisp κ st st' (k, s)) *
          coordPartial (k'', s'') (coordPartial (k', s') (fun w ↦ ∏ a : Fin d, w (κ a, st a))) x)
      ring
    · simp [M.rate_of_not_injective hκ]

/-! ### 2. Exact `(vSum, wAvg)` Refinement ODE Closure -/

private theorem refinementVW_replicaPop_liftReplicaVec_eq {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) :
    (fun (p : Fin n × S) ↦ ∑ c : Fin C, (replicaPop M C).refinementV (liftReplicaVec C x) t
      (replicaEquiv n C (p.1, c), p.2),
     fun (q : (Fin n × S) × (Fin n × S)) ↦ (1 / (C : ℝ)) * ∑ c₁ : Fin C, ∑ c₂ : Fin C,
      (replicaPop M C).refinementW (liftReplicaVec C x) t
        (replicaEquiv n C (q.1.1, c₁), q.1.2) (replicaEquiv n C (q.2.1, c₂), q.2.2)) =
      (M.refinementV x t, fun q ↦ M.refinementW x t q.1 q.2) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  let vSum : ℝ → Fin n × S → ℝ := fun r p ↦
    ∑ c : Fin C, (replicaPop M C).refinementV (liftReplicaVec C x) r
      (replicaEquiv n C (p.1, c), p.2)
  let wAvg : ℝ → (Fin n × S) × (Fin n × S) → ℝ := fun r q ↦
    (1 / (C : ℝ)) * ∑ c₁ : Fin C, ∑ c₂ : Fin C,
      (replicaPop M C).refinementW (liftReplicaVec C x) r
        (replicaEquiv n C (q.1.1, c₁), q.1.2) (replicaEquiv n C (q.2.1, c₂), q.2.2)
  let idxE : (Fin n × Fin C) × S ≃ Fin (n * C) × S :=
    Equiv.prodCongr (replicaEquiv n C) (Equiv.refl S)
  have hidxE : ∀ (k : Fin n) (c : Fin C) (s : S),
      idxE ((k, c), s) = (replicaEquiv n C (k, c), s) := fun _ _ _ ↦ rfl
  refine M.eq_refinementVW_of_hasDerivAt x ht (v := vSum) (w := wAvg)
    (continuousOn_pi.mpr fun p ↦ Continuous.continuousOn
      (continuous_finset_sum_fn Finset.univ fun c _ ↦
        (replicaPop M C).continuous_refinementV (liftReplicaVec C x)
          (replicaEquiv n C (p.1, c), p.2)))
    (continuousOn_pi.mpr fun q ↦ Continuous.continuousOn
      (continuous_const.mul (continuous_finset_sum_fn Finset.univ fun c₁ _ ↦
        continuous_finset_sum_fn Finset.univ fun c₂ _ ↦
          (replicaPop M C).continuous_refinementW (liftReplicaVec C x)
            (replicaEquiv n C (q.1.1, c₁), q.1.2)
            (replicaEquiv n C (q.2.1, c₂), q.2.2))))
    (by ext p; simp [vSum]) (by ext q; simp [wAvg])
    (fun r hr ⟨k, s⟩ ↦ ?_) (fun r hr ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ ↦ ?_) t ⟨ht, le_rfl⟩
  · have hflow : (replicaPop M C).meanFieldFlow (liftReplicaVec C x) r =
        liftReplicaVec C (M.meanFieldFlow x r) :=
      meanFieldFlow_replicaPop_liftReplicaVec M hC hx hr.1.le
    have hderiv := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
      (replicaPop M C).hasDerivAt_refinementV (liftReplicaVec C x) r
        (replicaEquiv n C (k, c), s)
    simp_rw [hflow] at hderiv
    refine hderiv.congr_deriv ?_
    have h1 : (∑ c : Fin C, ∑ u : Fin (n * C) × S,
          coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s))
            (liftReplicaVec C (M.meanFieldFlow x r)) *
          (replicaPop M C).refinementV (liftReplicaVec C x) r u) =
        ∑ u : Fin n × S,
          coordPartial u (fun w ↦ M.drift w (k, s)) (M.meanFieldFlow x r) * vSum r u := by
      rw [Finset.sum_comm, ← Equiv.sum_comp idxE, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hidxE]
      have hrhs : (∑ u : Fin n × S,
          coordPartial u (fun w ↦ M.drift w (k, s)) (M.meanFieldFlow x r) * vSum r u) =
          ∑ k' : Fin n, ∑ s' : S,
            coordPartial (k', s') (fun w ↦ M.drift w (k, s)) (M.meanFieldFlow x r) *
              vSum r (k', s') :=
        Fintype.sum_prod_type _
      rw [hrhs]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      have hc' : ∀ c' : Fin C,
          (∑ c : Fin C,
            coordPartial (replicaEquiv n C (k', c'), s')
              (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s))
              (liftReplicaVec C (M.meanFieldFlow x r)) *
            (replicaPop M C).refinementV (liftReplicaVec C x) r
              (replicaEquiv n C (k', c'), s')) =
            coordPartial (k', s') (fun w ↦ M.drift w (k, s)) (M.meanFieldFlow x r) *
              (replicaPop M C).refinementV (liftReplicaVec C x) r
                (replicaEquiv n C (k', c'), s') := fun c' ↦ by
        rw [← Finset.sum_mul,
          sum_coordPartial_replicaPop_drift_liftReplicaVec M hC (M.meanFieldFlow x r)
            k k' c' s s']
      simp_rw [hc', ← Finset.mul_sum]
      rfl
    have h2 : (∑ c : Fin C, ∑ u : Fin (n * C) × S, ∑ l : Fin (n * C) × S,
          coordPartial l (coordPartial u
            (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s)))
            (liftReplicaVec C (M.meanFieldFlow x r)) *
          (replicaPop M C).refinementW (liftReplicaVec C x) r u l) =
        ∑ u : Fin n × S, ∑ l : Fin n × S,
          coordPartial l (coordPartial u (fun w ↦ M.drift w (k, s)))
            (M.meanFieldFlow x r) * wAvg r (u, l) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin C)))
        (t := (Finset.univ : Finset (Fin (n * C) × S)))]
      rw [← Equiv.sum_comp idxE, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hidxE]
      have hrhs : (∑ u : Fin n × S, ∑ l : Fin n × S,
          coordPartial l (coordPartial u (fun w ↦ M.drift w (k, s)))
            (M.meanFieldFlow x r) * wAvg r (u, l)) =
          ∑ k' : Fin n, ∑ s' : S, ∑ k'' : Fin n, ∑ s'' : S,
            coordPartial (k'', s'') (coordPartial (k', s') (fun w ↦ M.drift w (k, s)))
              (M.meanFieldFlow x r) * wAvg r ((k', s'), (k'', s'')) := by
        simp_rw [Fintype.sum_prod_type]
      rw [hrhs]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_comm, ← Equiv.sum_comp idxE, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hidxE]
      refine Finset.sum_congr rfl fun k'' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s'' _ ↦ ?_
      rw [Finset.sum_comm]
      have hc'c'' : ∀ c' c'' : Fin C,
          (∑ c : Fin C,
            coordPartial (replicaEquiv n C (k'', c''), s'')
              (coordPartial (replicaEquiv n C (k', c'), s')
                (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k, c), s)))
              (liftReplicaVec C (M.meanFieldFlow x r)) *
            (replicaPop M C).refinementW (liftReplicaVec C x) r
              (replicaEquiv n C (k', c'), s') (replicaEquiv n C (k'', c''), s'')) =
            (1 / (C : ℝ)) *
              coordPartial (k'', s'') (coordPartial (k', s') (fun w ↦ M.drift w (k, s)))
                (M.meanFieldFlow x r) *
              (replicaPop M C).refinementW (liftReplicaVec C x) r
                (replicaEquiv n C (k', c'), s')
                (replicaEquiv n C (k'', c''), s'') := fun c' c'' ↦ by
        rw [← Finset.sum_mul,
          sum_coordPartial2_replicaPop_drift_liftReplicaVec M hC (M.meanFieldFlow x r)
            k k' k'' c' c'' s s' s'']
      simp_rw [hc'c'', mul_assoc, ← Finset.mul_sum]
      dsimp only [wAvg]
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  · have hflow : (replicaPop M C).meanFieldFlow (liftReplicaVec C x) r =
        liftReplicaVec C (M.meanFieldFlow x r) :=
      meanFieldFlow_replicaPop_liftReplicaVec M hC hx hr.1.le
    have hderiv := (HasDerivAt.fun_sum fun c₁ (_ : c₁ ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun c₂ (_ : c₂ ∈ Finset.univ) ↦
        (replicaPop M C).hasDerivAt_refinementW (liftReplicaVec C x) r
          (replicaEquiv n C (k₁, c₁), s₁) (replicaEquiv n C (k₂, c₂), s₂)).const_mul
      (1 / (C : ℝ))
    simp_rw [hflow] at hderiv
    refine hderiv.congr_deriv ?_
    have hw1 : (1 / (C : ℝ)) * ∑ c₁ : Fin C, ∑ c₂ : Fin C, ∑ u : Fin (n * C) × S,
          (replicaPop M C).refinementW (liftReplicaVec C x) r u (replicaEquiv n C (k₂, c₂), s₂) *
            coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₁, c₁), s₁))
              (liftReplicaVec C (M.meanFieldFlow x r)) =
        ∑ u : Fin n × S,
          wAvg r (u, (k₂, s₂)) *
            coordPartial u (fun w ↦ M.drift w (k₁, s₁)) (M.meanFieldFlow x r) := by
      have hswap : ∀ c₁ : Fin C,
          (∑ c₂ : Fin C, ∑ u : Fin (n * C) × S,
            (replicaPop M C).refinementW (liftReplicaVec C x) r u
                (replicaEquiv n C (k₂, c₂), s₂) *
              coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₁, c₁), s₁))
                (liftReplicaVec C (M.meanFieldFlow x r))) =
            ∑ u : Fin (n * C) × S, ∑ c₂ : Fin C,
              (replicaPop M C).refinementW (liftReplicaVec C x) r u
                  (replicaEquiv n C (k₂, c₂), s₂) *
                coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₁, c₁), s₁))
                  (liftReplicaVec C (M.meanFieldFlow x r)) := fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm, ← Equiv.sum_comp idxE, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hidxE]
      rw [Finset.mul_sum]
      have hrhs : (∑ u : Fin n × S, wAvg r (u, (k₂, s₂)) *
          coordPartial u (fun w ↦ M.drift w (k₁, s₁)) (M.meanFieldFlow x r)) =
          ∑ k' : Fin n, ∑ s' : S, wAvg r ((k', s'), (k₂, s₂)) *
            coordPartial (k', s') (fun w ↦ M.drift w (k₁, s₁)) (M.meanFieldFlow x r) :=
        Fintype.sum_prod_type _
      rw [hrhs]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum]
      have hc' : ∀ c' : Fin C,
          (1 / (C : ℝ)) * (∑ c₁ : Fin C, ∑ c₂ : Fin C,
            (replicaPop M C).refinementW (liftReplicaVec C x) r
                (replicaEquiv n C (k', c'), s') (replicaEquiv n C (k₂, c₂), s₂) *
              coordPartial (replicaEquiv n C (k', c'), s')
                (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₁, c₁), s₁))
                (liftReplicaVec C (M.meanFieldFlow x r))) =
            (1 / (C : ℝ)) * (∑ c₂ : Fin C,
              (replicaPop M C).refinementW (liftReplicaVec C x) r
                (replicaEquiv n C (k', c'), s') (replicaEquiv n C (k₂, c₂), s₂)) *
              coordPartial (k', s') (fun w ↦ M.drift w (k₁, s₁))
                (M.meanFieldFlow x r) := fun c' ↦ by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum,
          sum_coordPartial_replicaPop_drift_liftReplicaVec M hC (M.meanFieldFlow x r)
            k₁ k' c' s₁ s']
        rw [← Finset.sum_mul]
        ring
      simp_rw [hc', ← Finset.sum_mul]
      dsimp only [wAvg]
      simp_rw [← Finset.mul_sum]
    have hw2 : (1 / (C : ℝ)) * ∑ c₁ : Fin C, ∑ c₂ : Fin C, ∑ u : Fin (n * C) × S,
          (replicaPop M C).refinementW (liftReplicaVec C x) r u (replicaEquiv n C (k₁, c₁), s₁) *
            coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₂, c₂), s₂))
              (liftReplicaVec C (M.meanFieldFlow x r)) =
        ∑ u : Fin n × S,
          wAvg r (u, (k₁, s₁)) *
            coordPartial u (fun w ↦ M.drift w (k₂, s₂)) (M.meanFieldFlow x r) := by
      have hswap : ∀ c₁ : Fin C,
          (∑ c₂ : Fin C, ∑ u : Fin (n * C) × S,
            (replicaPop M C).refinementW (liftReplicaVec C x) r u
                (replicaEquiv n C (k₁, c₁), s₁) *
              coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₂, c₂), s₂))
                (liftReplicaVec C (M.meanFieldFlow x r))) =
            ∑ u : Fin (n * C) × S, ∑ c₂ : Fin C,
              (replicaPop M C).refinementW (liftReplicaVec C x) r u
                  (replicaEquiv n C (k₁, c₁), s₁) *
                coordPartial u (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₂, c₂), s₂))
                  (liftReplicaVec C (M.meanFieldFlow x r)) := fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm, ← Equiv.sum_comp idxE, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hidxE]
      rw [Finset.mul_sum]
      have hrhs : (∑ u : Fin n × S, wAvg r (u, (k₁, s₁)) *
          coordPartial u (fun w ↦ M.drift w (k₂, s₂)) (M.meanFieldFlow x r)) =
          ∑ k' : Fin n, ∑ s' : S, wAvg r ((k', s'), (k₁, s₁)) *
            coordPartial (k', s') (fun w ↦ M.drift w (k₂, s₂)) (M.meanFieldFlow x r) :=
        Fintype.sum_prod_type _
      rw [hrhs]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum]
      have hc' : ∀ c' : Fin C,
          (1 / (C : ℝ)) * (∑ c₁ : Fin C, ∑ c₂ : Fin C,
            (replicaPop M C).refinementW (liftReplicaVec C x) r
                (replicaEquiv n C (k', c'), s') (replicaEquiv n C (k₁, c₁), s₁) *
              coordPartial (replicaEquiv n C (k', c'), s')
                (fun z ↦ (replicaPop M C).drift z (replicaEquiv n C (k₂, c₂), s₂))
                (liftReplicaVec C (M.meanFieldFlow x r))) =
            (1 / (C : ℝ)) * (∑ c₁ : Fin C,
              (replicaPop M C).refinementW (liftReplicaVec C x) r
                (replicaEquiv n C (k', c'), s') (replicaEquiv n C (k₁, c₁), s₁)) *
              coordPartial (k', s') (fun w ↦ M.drift w (k₂, s₂))
                (M.meanFieldFlow x r) := fun c' ↦ by
        simp_rw [← Finset.mul_sum,
          sum_coordPartial_replicaPop_drift_liftReplicaVec M hC (M.meanFieldFlow x r)
            k₂ k' c' s₂ s']
        rw [← Finset.sum_mul]
        ring
      simp_rw [hc', ← Finset.sum_mul]
      dsimp only [wAvg]
      simp_rw [← Finset.mul_sum]
    have hcov : (1 / (C : ℝ)) * ∑ c₁ : Fin C, ∑ c₂ : Fin C,
          (replicaPop M C).covTensor (liftReplicaVec C (M.meanFieldFlow x r))
            (replicaEquiv n C (k₁, c₁), s₁) (replicaEquiv n C (k₂, c₂), s₂) =
        M.covTensor (M.meanFieldFlow x r) (k₁, s₁) (k₂, s₂) := by
      simp_rw [replicaPop_covTensor_liftReplicaVec M hC (M.meanFieldFlow x r) k₁ k₂]
      by_cases hk12 : k₁ = k₂
      · simp [hk12, hCr]
      · simp [hk12, hCr]
    simp_rw [Finset.sum_add_distrib, mul_add]
    rw [hw1, hw2, hcov]

/-- Exact sum reduction of `(replicaPop M C).refinementV` over all copies `c : Fin C` on
`liftReplicaVec C x` (`0 < C`, `x ∈ simplexHull n S`, `0 ≤ t`). -/
theorem sum_replicaPop_refinementV_liftReplicaVec {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (s : S) :
    (∑ c : Fin C, (replicaPop M C).refinementV (liftReplicaVec C x) t
      (replicaEquiv n C (k, c), s)) = M.refinementV x t (k, s) :=
  congrFun (congrArg Prod.fst (refinementVW_replicaPop_liftReplicaVec_eq M hC hx ht)) (k, s)

/-- Exact class-pair-averaged reduction of `(replicaPop M C).refinementW` on
`liftReplicaVec C x` (`0 < C`, `x ∈ simplexHull n S`, `0 ≤ t`). -/
theorem avg_replicaPop_refinementW_liftReplicaVec {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k₁ k₂ : Fin n) (s₁ s₂ : S) :
    (1 / (C : ℝ)) * ∑ c₁ : Fin C, ∑ c₂ : Fin C,
      (replicaPop M C).refinementW (liftReplicaVec C x) t
        (replicaEquiv n C (k₁, c₁), s₁) (replicaEquiv n C (k₂, c₂), s₂) =
      M.refinementW x t (k₁, s₁) (k₂, s₂) :=
  congrFun (congrArg Prod.snd (refinementVW_replicaPop_liftReplicaVec_eq M hC hx ht))
    ((k₁, s₁), (k₂, s₂))

/-! ### 3. Copy-Permutation Invariance and Individual Replica Refinement Scaling -/

private def replicaCopyPerm (n C : ℕ) (σ : Equiv.Perm (Fin C)) : Equiv.Perm (Fin (n * C)) :=
  (replicaEquiv n C).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin n)) σ).trans (replicaEquiv n C))

private theorem symm_replicaCopyPerm (n C : ℕ) (σ : Equiv.Perm (Fin C)) (i : Fin (n * C)) :
    (replicaEquiv n C).symm (replicaCopyPerm n C σ i) =
      (((replicaEquiv n C).symm i).1, σ ((replicaEquiv n C).symm i).2) := by
  simp [replicaCopyPerm]
  rfl

private theorem replicaCopyPerm_apply_equiv (n C : ℕ) (σ : Equiv.Perm (Fin C))
    (k : Fin n) (c : Fin C) :
    replicaCopyPerm n C σ (replicaEquiv n C (k, c)) = replicaEquiv n C (k, σ c) := by
  simp [replicaCopyPerm]

private def replicaCoordPerm (n : ℕ) (S : Type*) (C : ℕ) (σ : Equiv.Perm (Fin C)) :
    Equiv.Perm (Fin (n * C) × S) :=
  Equiv.prodCongr (replicaCopyPerm n C σ) (Equiv.refl S)

private theorem replicaCoordPerm_apply_equiv {n : ℕ} {S : Type*} (C : ℕ)
    (σ : Equiv.Perm (Fin C)) (k : Fin n) (c : Fin C) (s : S) :
    replicaCoordPerm n S C σ (replicaEquiv n C (k, c), s) =
      (replicaEquiv n C (k, σ c), s) := by
  simp [replicaCoordPerm, replicaCopyPerm_apply_equiv]

private def replicaPullbackCLM (n : ℕ) (S : Type*) (C : ℕ) (σ : Equiv.Perm (Fin C)) :
    (Fin (n * C) × S → ℝ) →L[ℝ] (Fin (n * C) × S → ℝ) where
  toFun z p := z (replicaCoordPerm n S C σ p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun p ↦ continuous_apply (replicaCoordPerm n S C σ p)

private theorem replicaPullbackCLM_liftReplicaVec {n : ℕ} {S : Type*} (C : ℕ)
    (σ : Equiv.Perm (Fin C)) (x : Fin n × S → ℝ) :
    replicaPullbackCLM n S C σ (liftReplicaVec C x) = liftReplicaVec C x := by
  ext ⟨i, s⟩
  change liftReplicaVec C x (replicaCopyPerm n C σ i, s) = liftReplicaVec C x (i, s)
  simp [liftReplicaVec_apply, symm_replicaCopyPerm]

private theorem replicaPullbackCLM_basisVec {n : ℕ} {S : Type*} [DecidableEq S]
    (C : ℕ) (σ : Equiv.Perm (Fin C)) (u : Fin (n * C) × S) :
    replicaPullbackCLM n S C σ (basisVec u.1 u.2) =
      basisVec ((replicaCoordPerm n S C σ).symm u).1
        ((replicaCoordPerm n S C σ).symm u).2 := by
  ext p
  change basisVec u.1 u.2 (replicaCoordPerm n S C σ p) = _
  rw [basisVec_apply, basisVec_apply]
  refine if_congr ?_ rfl rfl
  exact (Equiv.eq_symm_apply (replicaCoordPerm n S C σ)).symm

private theorem coordPartial_comp_replicaPullbackCLM {n : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (C : ℕ) (σ : Equiv.Perm (Fin C))
    {g : (Fin (n * C) × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (u : Fin (n * C) × S) (z : Fin (n * C) × S → ℝ) :
    coordPartial u (fun w ↦ g (replicaPullbackCLM n S C σ w)) z =
      coordPartial ((replicaCoordPerm n S C σ).symm u) g (replicaPullbackCLM n S C σ z) := by
  let L := replicaPullbackCLM n S C σ
  have hdiff := (hg.differentiable (by simp) (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [coordPartial_def, coordPartial_def]
  change fderiv ℝ (g ∘ ⇑L) z (basisVec u.1 u.2) = _
  rw [hdiff.fderiv, ContinuousLinearMap.comp_apply, replicaPullbackCLM_basisVec]

private theorem replicaPop_drift_perm {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) (σ : Equiv.Perm (Fin C))
    (z : Fin (n * C) × S → ℝ) (p : Fin (n * C) × S) :
    (replicaPop M C).drift z (replicaCoordPerm n S C σ p) =
      (replicaPop M C).drift (replicaPullbackCLM n S C σ z) p := by
  let perm := replicaCopyPerm n C σ
  rcases p with ⟨i, s₀⟩
  rw [HeterogeneousPopulation.drift_apply, HeterogeneousPopulation.drift_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin d ↦ perm)]
  refine Finset.sum_congr rfl fun kappa _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun s' _ ↦ ?_
  have hpi : (Equiv.piCongrRight fun _ : Fin d ↦ perm) kappa = fun a ↦ perm (kappa a) := rfl
  have hcoord : replicaCoordPerm n S C σ (i, s₀) = (perm i, s₀) := rfl
  have hrate : (replicaPop M C).rate d (fun a ↦ perm (kappa a)) s s' =
      (replicaPop M C).rate d kappa s s' := by
    simp [replicaPop_rate, perm, symm_replicaCopyPerm]
  have hprod : (∏ a : Fin d, z (perm (kappa a), s a)) =
      ∏ a : Fin d, replicaPullbackCLM n S C σ z (kappa a, s a) := rfl
  have hdisp : channelDisp (fun a ↦ perm (kappa a)) s s' (perm i, s₀) =
      channelDisp kappa s s' (i, s₀) := by
    simp only [channelDisp_apply, basisVec_apply, Prod.mk.injEq, perm.apply_eq_iff_eq]
  rw [hpi, hcoord, HeterogeneousPopulation.channelFlux_def,
    HeterogeneousPopulation.channelFlux_def, hrate, hprod, hdisp]

private theorem replicaPop_covTensor_perm {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (C : ℕ) (σ : Equiv.Perm (Fin C))
    (z : Fin (n * C) × S → ℝ) (p₁ p₂ : Fin (n * C) × S) :
    (replicaPop M C).covTensor z (replicaCoordPerm n S C σ p₁) (replicaCoordPerm n S C σ p₂) =
      (replicaPop M C).covTensor (replicaPullbackCLM n S C σ z) p₁ p₂ := by
  let perm := replicaCopyPerm n C σ
  rcases p₁ with ⟨i₁, s₁⟩
  rcases p₂ with ⟨i₂, s₂⟩
  rw [HeterogeneousPopulation.covTensor_def, HeterogeneousPopulation.covTensor_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin d ↦ perm)]
  refine Finset.sum_congr rfl fun kappa _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun s' _ ↦ ?_
  have hpi : (Equiv.piCongrRight fun _ : Fin d ↦ perm) kappa = fun a ↦ perm (kappa a) := rfl
  have hcoord1 : replicaCoordPerm n S C σ (i₁, s₁) = (perm i₁, s₁) := rfl
  have hcoord2 : replicaCoordPerm n S C σ (i₂, s₂) = (perm i₂, s₂) := rfl
  have hrate : (replicaPop M C).rate d (fun a ↦ perm (kappa a)) s s' =
      (replicaPop M C).rate d kappa s s' := by
    simp [replicaPop_rate, perm, symm_replicaCopyPerm]
  have hprod : (∏ a : Fin d, z (perm (kappa a), s a)) =
      ∏ a : Fin d, replicaPullbackCLM n S C σ z (kappa a, s a) := rfl
  have hdisp1 : channelDisp (fun a ↦ perm (kappa a)) s s' (perm i₁, s₁) =
      channelDisp kappa s s' (i₁, s₁) := by
    simp only [channelDisp_apply, basisVec_apply, Prod.mk.injEq, perm.apply_eq_iff_eq]
  have hdisp2 : channelDisp (fun a ↦ perm (kappa a)) s s' (perm i₂, s₂) =
      channelDisp kappa s s' (i₂, s₂) := by
    simp only [channelDisp_apply, basisVec_apply, Prod.mk.injEq, perm.apply_eq_iff_eq]
  rw [hpi, hcoord1, hcoord2, HeterogeneousPopulation.channelFlux_def,
    HeterogeneousPopulation.channelFlux_def, hrate, hprod, hdisp1, hdisp2]

private theorem coordPartial_replicaPop_drift_perm {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (C : ℕ) (σ : Equiv.Perm (Fin C)) (u p : Fin (n * C) × S)
    (y : Fin n × S → ℝ) :
    coordPartial (replicaCoordPerm n S C σ u)
      (fun z ↦ (replicaPop M C).drift z (replicaCoordPerm n S C σ p))
      (liftReplicaVec C y) =
      coordPartial u (fun z ↦ (replicaPop M C).drift z p) (liftReplicaVec C y) := by
  have hfn : (fun z ↦ (replicaPop M C).drift z (replicaCoordPerm n S C σ p)) =
      fun z ↦ (replicaPop M C).drift (replicaPullbackCLM n S C σ z) p :=
    funext fun z ↦ replicaPop_drift_perm M C σ z p
  rw [hfn, coordPartial_comp_replicaPullbackCLM C σ ((replicaPop M C).contDiff_drift_apply p),
    Equiv.symm_apply_apply, replicaPullbackCLM_liftReplicaVec]

private theorem coordPartial2_replicaPop_drift_perm {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (C : ℕ) (σ : Equiv.Perm (Fin C)) (l u p : Fin (n * C) × S)
    (y : Fin n × S → ℝ) :
    coordPartial (replicaCoordPerm n S C σ l)
      (coordPartial (replicaCoordPerm n S C σ u)
        (fun z ↦ (replicaPop M C).drift z (replicaCoordPerm n S C σ p)))
      (liftReplicaVec C y) =
      coordPartial l (coordPartial u (fun z ↦ (replicaPop M C).drift z p))
        (liftReplicaVec C y) := by
  have hfn : coordPartial (replicaCoordPerm n S C σ u)
        (fun z ↦ (replicaPop M C).drift z (replicaCoordPerm n S C σ p)) =
      fun z ↦ coordPartial u (fun w ↦ (replicaPop M C).drift w p)
        (replicaPullbackCLM n S C σ z) := by
    ext z
    have hdrift : (fun w ↦ (replicaPop M C).drift w (replicaCoordPerm n S C σ p)) =
        fun w ↦ (replicaPop M C).drift (replicaPullbackCLM n S C σ w) p :=
      funext fun w ↦ replicaPop_drift_perm M C σ w p
    rw [hdrift, coordPartial_comp_replicaPullbackCLM C σ
      ((replicaPop M C).contDiff_drift_apply p), Equiv.symm_apply_apply]
  rw [hfn, coordPartial_comp_replicaPullbackCLM C σ
    (ContDiff.coordPartial ((replicaPop M C).contDiff_drift_apply p)),
    Equiv.symm_apply_apply, replicaPullbackCLM_liftReplicaVec]

private theorem replicaPop_refinementVW_liftReplicaVec_perm {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) (σ : Equiv.Perm (Fin C))
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) :
    (fun p : Fin (n * C) × S ↦
      (replicaPop M C).refinementV (liftReplicaVec C x) t (replicaCoordPerm n S C σ p),
     fun q : (Fin (n * C) × S) × (Fin (n * C) × S) ↦
      (replicaPop M C).refinementW (liftReplicaVec C x) t
        (replicaCoordPerm n S C σ q.1) (replicaCoordPerm n S C σ q.2)) =
      ((replicaPop M C).refinementV (liftReplicaVec C x) t,
       fun q ↦ (replicaPop M C).refinementW (liftReplicaVec C x) t q.1 q.2) := by
  let P := replicaCoordPerm n S C σ
  let vPerm : ℝ → Fin (n * C) × S → ℝ := fun r p ↦
    (replicaPop M C).refinementV (liftReplicaVec C x) r (P p)
  let wPerm : ℝ → (Fin (n * C) × S) × (Fin (n * C) × S) → ℝ := fun r q ↦
    (replicaPop M C).refinementW (liftReplicaVec C x) r (P q.1) (P q.2)
  refine (replicaPop M C).eq_refinementVW_of_hasDerivAt (liftReplicaVec C x) ht
    (v := vPerm) (w := wPerm)
    (continuousOn_pi.mpr fun p ↦
      ((replicaPop M C).continuous_refinementV (liftReplicaVec C x) (P p)).continuousOn)
    (continuousOn_pi.mpr fun q ↦
      ((replicaPop M C).continuous_refinementW (liftReplicaVec C x) (P q.1)
        (P q.2)).continuousOn)
    (by ext p; simp [vPerm]) (by ext q; simp [wPerm])
    (fun r hr p ↦ ?_) (fun r hr p₁ p₂ ↦ ?_) t ⟨ht, le_rfl⟩
  · have hflow : (replicaPop M C).meanFieldFlow (liftReplicaVec C x) r =
        liftReplicaVec C (M.meanFieldFlow x r) :=
      meanFieldFlow_replicaPop_liftReplicaVec M hC hx hr.1.le
    refine ((replicaPop M C).hasDerivAt_refinementV (liftReplicaVec C x) r (P p)).congr_deriv ?_
    simp_rw [hflow]
    have hv1 : (∑ u : Fin (n * C) × S,
          coordPartial u (fun z ↦ (replicaPop M C).drift z (P p))
            (liftReplicaVec C (M.meanFieldFlow x r)) *
          (replicaPop M C).refinementV (liftReplicaVec C x) r u) =
        ∑ u : Fin (n * C) × S,
          coordPartial u (fun z ↦ (replicaPop M C).drift z p)
            (liftReplicaVec C (M.meanFieldFlow x r)) * vPerm r u := by
      rw [← Equiv.sum_comp P]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [coordPartial_replicaPop_drift_perm]
    have hv2 : (∑ u : Fin (n * C) × S, ∑ l : Fin (n * C) × S,
          coordPartial l (coordPartial u (fun z ↦ (replicaPop M C).drift z (P p)))
            (liftReplicaVec C (M.meanFieldFlow x r)) *
          (replicaPop M C).refinementW (liftReplicaVec C x) r u l) =
        ∑ u : Fin (n * C) × S, ∑ l : Fin (n * C) × S,
          coordPartial l (coordPartial u (fun z ↦ (replicaPop M C).drift z p))
            (liftReplicaVec C (M.meanFieldFlow x r)) * wPerm r (u, l) := by
      rw [← Equiv.sum_comp P]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp P]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [coordPartial2_replicaPop_drift_perm]
    rw [hv1, hv2]
  · have hflow : (replicaPop M C).meanFieldFlow (liftReplicaVec C x) r =
        liftReplicaVec C (M.meanFieldFlow x r) :=
      meanFieldFlow_replicaPop_liftReplicaVec M hC hx hr.1.le
    refine ((replicaPop M C).hasDerivAt_refinementW (liftReplicaVec C x) r (P p₁)
      (P p₂)).congr_deriv ?_
    simp_rw [hflow]
    have hw1 : (∑ u : Fin (n * C) × S,
          (replicaPop M C).refinementW (liftReplicaVec C x) r u (P p₂) *
            coordPartial u (fun z ↦ (replicaPop M C).drift z (P p₁))
              (liftReplicaVec C (M.meanFieldFlow x r))) =
        ∑ u : Fin (n * C) × S,
          wPerm r (u, p₂) *
            coordPartial u (fun z ↦ (replicaPop M C).drift z p₁)
              (liftReplicaVec C (M.meanFieldFlow x r)) := by
      rw [← Equiv.sum_comp P]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [coordPartial_replicaPop_drift_perm]
    have hw2 : (∑ u : Fin (n * C) × S,
          (replicaPop M C).refinementW (liftReplicaVec C x) r u (P p₁) *
            coordPartial u (fun z ↦ (replicaPop M C).drift z (P p₂))
              (liftReplicaVec C (M.meanFieldFlow x r))) =
        ∑ u : Fin (n * C) × S,
          wPerm r (u, p₁) *
            coordPartial u (fun z ↦ (replicaPop M C).drift z p₂)
              (liftReplicaVec C (M.meanFieldFlow x r)) := by
      rw [← Equiv.sum_comp P]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [coordPartial_replicaPop_drift_perm]
    have hcov : (replicaPop M C).covTensor (liftReplicaVec C (M.meanFieldFlow x r)) (P p₁)
        (P p₂) = (replicaPop M C).covTensor (liftReplicaVec C (M.meanFieldFlow x r)) p₁ p₂ := by
      rw [replicaPop_covTensor_perm, replicaPullbackCLM_liftReplicaVec]
    rw [hw1, hw2, hcov]

/-- Copy-permutation invariance of `(replicaPop M C).refinementV` on `liftReplicaVec C x`. -/
theorem replicaPop_refinementV_liftReplicaVec_perm {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) (σ : Equiv.Perm (Fin C))
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (c : Fin C) (s : S) :
    (replicaPop M C).refinementV (liftReplicaVec C x) t (replicaEquiv n C (k, σ c), s) =
      (replicaPop M C).refinementV (liftReplicaVec C x) t (replicaEquiv n C (k, c), s) := by
  have h := congrFun
    (congrArg Prod.fst (replicaPop_refinementVW_liftReplicaVec_perm M hC σ hx ht))
    (replicaEquiv n C (k, c), s)
  simpa [replicaCoordPerm_apply_equiv] using h

/-- Copy-permutation invariance of `(replicaPop M C).refinementW` on `liftReplicaVec C x`. -/
theorem replicaPop_refinementW_liftReplicaVec_perm {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) (σ : Equiv.Perm (Fin C))
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k₁ k₂ : Fin n) (c₁ c₂ : Fin C) (s₁ s₂ : S) :
    (replicaPop M C).refinementW (liftReplicaVec C x) t
        (replicaEquiv n C (k₁, σ c₁), s₁) (replicaEquiv n C (k₂, σ c₂), s₂) =
      (replicaPop M C).refinementW (liftReplicaVec C x) t
        (replicaEquiv n C (k₁, c₁), s₁) (replicaEquiv n C (k₂, c₂), s₂) := by
  have h := congrFun
    (congrArg Prod.snd (replicaPop_refinementVW_liftReplicaVec_perm M hC σ hx ht))
    ((replicaEquiv n C (k₁, c₁), s₁), (replicaEquiv n C (k₂, c₂), s₂))
  simpa [replicaCoordPerm_apply_equiv] using h

/-- Independence of
`(replicaPop M C).refinementV (liftReplicaVec C x) t (replicaEquiv n C (k, c), s)` from the copy
index `c : Fin C`. -/
theorem replicaPop_refinementV_liftReplicaVec_eq {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (c₁ c₂ : Fin C) (s : S) :
    (replicaPop M C).refinementV (liftReplicaVec C x) t (replicaEquiv n C (k, c₁), s) =
      (replicaPop M C).refinementV (liftReplicaVec C x) t (replicaEquiv n C (k, c₂), s) := by
  simpa [Equiv.swap_apply_left] using
    (replicaPop_refinementV_liftReplicaVec_perm M hC (Equiv.swap c₁ c₂) hx ht k c₁ s).symm

/-- Exact $1 / C$ scaling of the individual replica refinement term on `liftReplicaVec C x`
(`draft.tex:548`, `598`). -/
theorem replicaPop_refinementV_liftReplicaVec {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {C : ℕ} (hC : 0 < C) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (c : Fin C) (s : S) :
    (replicaPop M C).refinementV (liftReplicaVec C x) t (replicaEquiv n C (k, c), s) =
      (1 / (C : ℝ)) * M.refinementV x t (k, s) := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hsum := sum_replicaPop_refinementV_liftReplicaVec M hC hx ht k s
  have hconst : (∑ c' : Fin C, (replicaPop M C).refinementV (liftReplicaVec C x) t
      (replicaEquiv n C (k, c'), s)) =
      (C : ℝ) * (replicaPop M C).refinementV (liftReplicaVec C x) t
        (replicaEquiv n C (k, c), s) := by
    calc (∑ c' : Fin C, (replicaPop M C).refinementV (liftReplicaVec C x) t
          (replicaEquiv n C (k, c'), s))
        = ∑ _c' : Fin C, (replicaPop M C).refinementV (liftReplicaVec C x) t
            (replicaEquiv n C (k, c), s) :=
          Finset.sum_congr rfl fun c' _ ↦
            replicaPop_refinementV_liftReplicaVec_eq M hC hx ht k c' c s
      _ = (C : ℝ) * (replicaPop M C).refinementV (liftReplicaVec C x) t
            (replicaEquiv n C (k, c), s) := by simp
  rw [← hsum, hconst, ← mul_assoc, one_div_mul_cancel hCr, one_mul]

/-! ### 4. Sharp $O(1 / (n C)^2)$ Refined Mean-Field Accuracy -/

/-- Empirical $O(1 / (n C)^2)$ refined mean-field accuracy for an arbitrary initial $C$-replica
configuration `cfgRep₀ : Fin (n * C) → S` (`0 < C`, `0 ≤ t`, Section 4.3). -/
theorem replicaEmpiricalClassProb_refined_accuracy {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfgRep₀ : Fin (n * C) → S)
    (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |(1 / (C : ℝ)) * ∑ c : Fin C,
        (replicaPop M C).objectStateProb cfgRep₀ t (replicaEquiv n C (k, c)) s -
      (M.meanFieldFlow (avgReplicaVec C (binaryState cfgRep₀)) t (k, s) +
        (1 / (C : ℝ)) * ∑ c : Fin C,
          (replicaPop M C).refinementV (binaryState cfgRep₀) t
            (replicaEquiv n C (k, c), s))| ≤
      rmfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ) ^ 2 := by
  have hCr : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [← avgReplicaVec_meanFieldFlow M hC (binaryState_mem_simplexHull cfgRep₀) ht,
    avgReplicaVec_apply]
  have hrew : (1 / (C : ℝ)) * ∑ c : Fin C,
        (replicaPop M C).objectStateProb cfgRep₀ t (replicaEquiv n C (k, c)) s -
      ((1 / (C : ℝ)) * ∑ c : Fin C,
          (replicaPop M C).meanFieldFlow (binaryState cfgRep₀) t (replicaEquiv n C (k, c), s) +
        (1 / (C : ℝ)) * ∑ c : Fin C,
          (replicaPop M C).refinementV (binaryState cfgRep₀) t (replicaEquiv n C (k, c), s)) =
      (1 / (C : ℝ)) * ∑ c : Fin C,
        ((replicaPop M C).objectStateProb cfgRep₀ t (replicaEquiv n C (k, c)) s -
          ((replicaPop M C).meanFieldFlow (binaryState cfgRep₀) t (replicaEquiv n C (k, c), s) +
            (replicaPop M C).refinementV (binaryState cfgRep₀) t
              (replicaEquiv n C (k, c), s))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (C : ℝ))]
  have hbound : |∑ c : Fin C,
      ((replicaPop M C).objectStateProb cfgRep₀ t (replicaEquiv n C (k, c)) s -
        ((replicaPop M C).meanFieldFlow (binaryState cfgRep₀) t (replicaEquiv n C (k, c), s) +
          (replicaPop M C).refinementV (binaryState cfgRep₀) t
            (replicaEquiv n C (k, c), s)))| ≤
      ∑ _c : Fin C, (rmfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ) ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦
      (replicaPop M C).abs_objectStateProb_sub_refined_le
        (isRateBounded_replicaPop M C hM) cfgRep₀ (replicaEquiv n C (k, c)) s ht)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Sharp $O(1 / (n C)^2)$ refined mean-field accuracy for the $C$-replica system starting from
class-constant configuration `liftReplicaCfg C cfg₀` (`\label{eq:rmf_Ncopies_refined}`,
Section 4.3, `draft.tex:597–598`). -/
theorem replicaClassProb_refined_accuracy {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S)
    (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |replicaClassProb M C cfg₀ t k s -
      (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
        (1 / (C : ℝ)) * M.refinementV (binaryState cfg₀) t (k, s))| ≤
      rmfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ) ^ 2 := by
  have h := replicaEmpiricalClassProb_refined_accuracy M hC hM (liftReplicaCfg C cfg₀) k s ht
  rwa [binaryState_liftReplicaCfg, avgReplicaVec_liftReplicaVec hC,
    sum_replicaPop_refinementV_liftReplicaVec M hC (binaryState_mem_simplexHull cfg₀) ht k s,
    ← replicaClassProb_def] at h

/-- Per-replica $O(1 / (n C)^2)$ refined mean-field accuracy for each copy `c : Fin C` starting
from `liftReplicaCfg C cfg₀` (`0 < C`, `0 ≤ t`, Section 4.3). -/
theorem replicaPop_objectStateProb_sub_refined_le {n dMax : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {C : ℕ} (hC : 0 < C)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (cfg₀ : Fin n → S)
    (k : Fin n) (c : Fin C) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |(replicaPop M C).objectStateProb (liftReplicaCfg C cfg₀) t (replicaEquiv n C (k, c)) s -
      (M.meanFieldFlow (binaryState cfg₀) t (k, s) +
        (1 / (C : ℝ)) * M.refinementV (binaryState cfg₀) t (k, s))| ≤
      rmfErrorConst (Fintype.card S) dMax rBar t / ((n * C : ℕ) : ℝ) ^ 2 := by
  have h := (replicaPop M C).abs_objectStateProb_sub_refined_le
    (isRateBounded_replicaPop M C hM) (liftReplicaCfg C cfg₀) (replicaEquiv n C (k, c)) s ht
  rwa [binaryState_liftReplicaCfg,
    meanFieldFlow_replicaPop_liftReplicaVec M hC (binaryState_mem_simplexHull cfg₀) ht,
    liftReplicaVec_apply_equiv,
    replicaPop_refinementV_liftReplicaVec M hC (binaryState_mem_simplexHull cfg₀) ht k c s] at h

end Papers.arxiv_2111_01594
