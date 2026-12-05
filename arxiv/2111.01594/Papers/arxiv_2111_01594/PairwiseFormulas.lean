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

public import Papers.arxiv_2111_01594.DriftBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Explicit Pairwise Drift, Covariance, and Partial Derivative Formulas

Explicit coordinate formulas for the drift vector field $f^{(n)}$, the covariance rate tensor
$Q^{(n)}$, and the first and second partial derivatives of $f^{(n)}$ for heterogeneous population
models with at most pairwise interactions ($d_{\max} = 2$, `HeterogeneousPopulation.ofPairwise`),
corresponding to Section 4.1 (`\eqref{eq:drift}`), Appendix B.1 (`\eqref{eq:drift_apx}`), and
Appendix B.2 of Allmeier and Gast (`arXiv:2111.01594v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_drift_apply`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_drift_apply_erase`: explicit
  coordinate formulas for `(ofPairwise ...).drift x (k, s)` on `Fin n × S → ℝ`.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_covTensor_diag`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_covTensor_same_obj_ne`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_covTensor_ne`: explicit formulas
  for diagonal, same-object off-diagonal, and distinct-object entries of `covTensor`.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial_ofPairwise_drift_self`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial_ofPairwise_drift_same_obj_ne`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial_ofPairwise_drift_other_obj`:
  explicit first partial derivatives of pairwise `drift`.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial2_ofPairwise_drift_same_same`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial2_ofPairwise_drift_self_other`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial2_ofPairwise_drift_same_other_ne`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial2_ofPairwise_drift_other_same_ne`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial2_ofPairwise_drift_other_self`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.coordPartial2_ofPairwise_drift_other_other`:
  explicit second partial derivatives of pairwise `drift`.
* `Papers.arxiv_2111_01594.errataPairwisePop`, `Papers.arxiv_2111_01594.errataPartnerJumpPop`,
  `Papers.arxiv_2111_01594.errata_drift_counterexample`,
  `Papers.arxiv_2111_01594.errata_covTensor_counterexample`,
  `Papers.arxiv_2111_01594.errata_covTensor_diag_partner_jump_counterexample`,
  `Papers.arxiv_2111_01594.errata_drift_hessian_partner_jump_counterexample`: rate-bounded
  2-object `Bool` models witnessing the index/sign/domain discrepancies in `arXiv:2111.01594v1`.

## Formalization Notes

* Equations `\eqref{eq:drift}` (`draft.tex:470`) and `\eqref{eq:drift_apx}` (`draft.tex:1068`)
  print swapped partner-state subscripts in the $d = 2$ drift sum; repaired in
  `HeterogeneousPopulation.ofPairwise_drift_apply` and witnessed by `errata_drift_counterexample`.
* In Appendix B.2 (`draft.tex:1098`), the pairwise sum for $Q_{(k, s), (k, s)}(\mathbf{x})$ omits
  $s' \ne s$, and (`draft.tex:1101`) the formula for $Q_{(k, s), (k', s_1)}(\mathbf{x})$ flips a
  sign and omits the two opposing-jump terms; repaired in `ofPairwise_covTensor_diag` and
  `ofPairwise_covTensor_ne`, and witnessed by `errata_covTensor_diag_partner_jump_counterexample`
  and `errata_covTensor_counterexample`.
* In Appendix B.2 (`draft.tex:1112–1115`), the second-derivative display omits $s' \ne s$ in line
  1112, prints an unbound $s'$ for $s$ in line 1113, omits $\hat{s} \ne s$ in line 1114, and
  duplicates the left-hand side with transposed subscripts in line 1115; repaired in
  `coordPartial2_ofPairwise_drift_self_other`, `coordPartial2_ofPairwise_drift_same_other_ne`,
  `coordPartial2_ofPairwise_drift_other_same_ne`, and `coordPartial2_ofPairwise_drift_other_self`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace Papers.arxiv_2111_01594

/-! ### 1. Finite-Arity Channel and State-Step Reduction Lemmas -/

private theorem sum_fin_one_arrow {α : Type*} [Fintype α] (G : (Fin 1 → α) → ℝ) :
    (∑ f : Fin 1 → α, G f) = ∑ a : α, G (fun _ ↦ a) := by
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp G]; rfl

private theorem sum_fin_two_arrow {α : Type*} [Fintype α] (G : (Fin 2 → α) → ℝ) :
    (∑ f : Fin 2 → α, G f) = ∑ a : α, ∑ b : α, G ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp G, Fintype.sum_prod_type]; rfl

private theorem finTwo_comp_swap {α : Type*} (a b : α) :
    (![a, b] : Fin 2 → α) ∘ Equiv.swap 0 1 = ![b, a] := by
  ext i; fin_cases i <;> rfl

private def stateStep {S : Type*} [DecidableEq S] (s u u' : S) : ℝ :=
  (if u' = s then 1 else 0) - if u = s then 1 else 0

private theorem sum_mul_stateStep {S : Type*} [Fintype S] [DecidableEq S] (s : S) (G : S → S → ℝ) :
    (∑ u : S, ∑ u' : S, G u u' * stateStep s u u') =
      ∑ s' ∈ Finset.univ.erase s, (G s' s - G s s') := by
  have hsplit : ∀ u u' : S, G u u' * stateStep s u u' =
      (if u' = s then G u u' else 0) - if u = s then G u u' else 0 := fun u u' ↦ by
    dsimp [stateStep]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : (∑ u : S, ∑ u' : S, if u' = s then G u u' else 0) =
      G s s + ∑ s' ∈ Finset.univ.erase s, G s' s := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
  have h2 : (∑ u : S, ∑ u' : S, if u = s then G u u' else 0) =
      G s s + ∑ s' ∈ Finset.univ.erase s, G s s' := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
  rw [h1, h2]; ring

private theorem sum_ite_row_erase {S : Type*} [Fintype S] [DecidableEq S] (s : S) (H : S → S → ℝ) :
    (∑ u : S, ∑ u' : S, if u = s then if u' = s then 0 else H u u' else 0) =
      ∑ s' ∈ Finset.univ.erase s, H s s' := by
  rw [Finset.sum_eq_single s (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp only [↓reduceIte, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), zero_add]
  exact Finset.sum_congr rfl fun s' hs' ↦ by simp [(Finset.mem_erase.mp hs').1]

private theorem sum_mul_stateStep_sq {S : Type*} [Fintype S] [DecidableEq S]
    (s : S) (G : S → S → ℝ) :
    (∑ u : S, ∑ u' : S, G u u' * (stateStep s u u' * stateStep s u u')) =
      ∑ s' ∈ Finset.univ.erase s, (G s s' + G s' s) := by
  have hsplit : ∀ u u' : S, G u u' * (stateStep s u u' * stateStep s u u') =
      (if u = s then if u' = s then 0 else G u u' else 0) +
        if u' = s then if u = s then 0 else G u u' else 0 := fun u u' ↦ by
    dsimp [stateStep]; by_cases hu : u = s <;> by_cases hu' : u' = s <;> simp [hu, hu']
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_ite_row_erase s G, Finset.sum_comm, sum_ite_row_erase s (fun u' u ↦ G u u'),
    ← Finset.sum_add_distrib]

private theorem sum_mul_stateStep_ne {S : Type*} [Fintype S] [DecidableEq S]
    {s s' : S} (hs : s ≠ s') (G : S → S → ℝ) :
    (∑ u : S, ∑ u' : S, G u u' * (stateStep s u u' * stateStep s' u u')) =
      -G s s' - G s' s := by
  have hsplit : ∀ u u' : S, G u u' * (stateStep s u u' * stateStep s' u u') =
      -(if u = s then if u' = s' then G u u' else 0 else 0) -
        if u = s' then if u' = s then G u u' else 0 else 0 := fun u u' ↦ by
    dsimp [stateStep]
    by_cases hu : u = s <;> by_cases hu' : u' = s <;>
      by_cases hv : u = s' <;> by_cases hv' : u' = s' <;> simp_all
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; simp

private theorem channelDisp_one_eq {n : ℕ} {S : Type*} [DecidableEq S]
    (k₀ k : Fin n) (u u' s : S) :
    channelDisp (fun _ : Fin 1 ↦ k₀) (fun _ ↦ u) (fun _ ↦ u') (k, s) =
      if k₀ = k then stateStep s u u' else 0 := by
  rw [channelDisp_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, basisVec_apply,
    Prod.mk.injEq, stateStep]
  by_cases hk : k₀ = k
  · subst k₀; simp [eq_comm]
  · simp [hk, Ne.symm hk]

private theorem channelDisp_two_eq {n : ℕ} {S : Type*} [DecidableEq S]
    (k₀ k₁ k : Fin n) (u₀ u₁ u₀' u₁' s : S) :
    channelDisp ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] (k, s) =
      (if k₀ = k then stateStep s u₀ u₀' else 0) +
        if k₁ = k then stateStep s u₁ u₁' else 0 := by
  rw [channelDisp_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    basisVec_apply, Prod.mk.injEq, stateStep]
  by_cases hk₀ : k₀ = k <;> by_cases hk₁ : k₁ = k <;> simp [hk₀, hk₁, eq_comm]

private theorem channelDisp_two_mul_same_obj {n : ℕ} {S : Type*} [DecidableEq S]
    {k₀ k₁ : Fin n} (hk : k₀ ≠ k₁) (k : Fin n) (u₀ u₁ u₀' u₁' s₁ s₂ : S) :
    channelDisp ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] (k, s₁) *
        channelDisp ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] (k, s₂) =
      (if k₀ = k then stateStep s₁ u₀ u₀' * stateStep s₂ u₀ u₀' else 0) +
        if k₁ = k then stateStep s₁ u₁ u₁' * stateStep s₂ u₁ u₁' else 0 := by
  rw [channelDisp_two_eq, channelDisp_two_eq]
  by_cases hk₀ : k₀ = k <;> by_cases hk₁ : k₁ = k
  · exact absurd (hk₀.trans hk₁.symm) hk
  all_goals simp [hk₀, hk₁]

/-! ### 2. Coordinate Derivative Helpers on Multilinear Polynomials -/

private theorem differentiableAt_eval_coord {n : ℕ} {S : Type*} [Finite S]
    (q : Fin n × S) (x : Fin n × S → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ y q) x := by
  let _ := Fintype.ofFinite S
  exact (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) q).differentiable (by simp) x

private theorem differentiableAt_const_mul_eval {n : ℕ} {S : Type*} [Finite S]
    (c : ℝ) (q : Fin n × S) (x : Fin n × S → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ c * y q) x := by
  let _ := Fintype.ofFinite S
  exact (contDiff_const.mul (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) q)).differentiable (by simp) x

private theorem differentiableAt_const_mul_pair {n : ℕ} {S : Type*} [Finite S]
    (c : ℝ) (q₁ q₂ : Fin n × S) (x : Fin n × S → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ c * y q₁ * y q₂) x := by
  let _ := Fintype.ofFinite S
  exact ((contDiff_const.mul (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) q₁)).mul
    (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) q₂)).differentiable (by simp) x

private theorem coordPartial_const_mul_eval {n : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    (p q : Fin n × S) (c : ℝ) (x : Fin n × S → ℝ) :
    coordPartial p (fun y ↦ c * y q) x = if q = p then c else 0 := by
  rw [coordPartial_const_mul, coordPartial_eval]; split_ifs <;> ring

private theorem coordPartial_const_mul_pair {n : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    (p q₁ q₂ : Fin n × S) (c : ℝ) (x : Fin n × S → ℝ) :
    coordPartial p (fun y ↦ c * y q₁ * y q₂) x =
      (if q₁ = p then c * x q₂ else 0) + if q₂ = p then c * x q₁ else 0 := by
  have hfun : (fun y : Fin n × S → ℝ ↦ c * y q₁ * y q₂) = fun y ↦ c * (y q₁ * y q₂) := by
    ext y; ring
  rw [hfun, coordPartial_const_mul,
    coordPartial_mul p (differentiableAt_eval_coord q₁ x) (differentiableAt_eval_coord q₂ x),
    coordPartial_eval, coordPartial_eval]
  split_ifs <;> ring

private theorem coordPartial_affine_erase_sum {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (p : Fin n × S) (k : Fin n) (c₀ a : ℝ) (C : Fin n → S → ℝ) (x : Fin n × S → ℝ) :
    coordPartial p
        (fun y : Fin n × S → ℝ ↦
          c₀ + a * ∑ j ∈ Finset.univ.erase k, ∑ u : S, C j u * y (j, u)) x =
      a * if p.1 ∈ Finset.univ.erase k then C p.1 p.2 else 0 := by
  have hd_in : ∀ j, DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ ∑ u : S, C j u * y (j, u)) x :=
    fun j ↦ DifferentiableAt.fun_sum fun u _ ↦ differentiableAt_const_mul_eval (C j u) (j, u) x
  rw [coordPartial_add p (differentiableAt_const c₀)
      ((differentiableAt_const a).fun_mul (DifferentiableAt.fun_sum fun j _ ↦ hd_in j)),
    coordPartial_const, zero_add, coordPartial_const_mul,
    coordPartial_sum p _ (fun j _ ↦ hd_in j)]
  congr 1
  have hrow : ∀ j : Fin n, coordPartial p (fun y : Fin n × S → ℝ ↦ ∑ u : S, C j u * y (j, u)) x =
      if j = p.1 then C p.1 p.2 else 0 := fun j ↦ by
    rw [coordPartial_sum p _ (fun u _ ↦ differentiableAt_const_mul_eval (C j u) (j, u) x)]
    simp_rw [coordPartial_const_mul_eval]
    by_cases hj : j = p.1
    · subst j
      rw [Finset.sum_eq_single p.2 (fun u _ hu ↦ by simp [Prod.ext_iff, hu]) (by simp)]; simp
    · simp [Prod.ext_iff, hj]
  simp_rw [hrow]
  by_cases hp : p.1 ∈ Finset.univ.erase k
  · rw [Finset.sum_eq_single p.1 (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hp h)]; simp [hp]
  · rw [Finset.sum_eq_zero (fun j hj ↦ by simp [show j ≠ p.1 from fun h ↦ hp (h ▸ hj)])]
    simp [hp]

namespace HeterogeneousPopulation

section ChannelSum

variable {n : ℕ} {S : Type*} [Fintype S]
  (r₁ : Fin n → S → S → ℝ) (r₂ : Fin n → Fin n → S → S → S → S → ℝ)
  (hr₁_nonneg : ∀ k s s', 0 ≤ r₁ k s s') (hr₁_diag : ∀ k s, r₁ k s s = 0)
  (hr₂_nonneg : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
  (hr₂_diag_obj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
  (hr₂_diag_state : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
  (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂', r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂')

private theorem ofPairwise_same_obj_channelSum (x : Fin n × S → ℝ) (k : Fin n)
    (W : {d : ℕ} → (Fin d → Fin n) → (Fin d → S) → (Fin d → S) → ℝ) (ψ : S → S → ℝ)
    (hW₁ : ∀ k₀ u u', W (fun _ : Fin 1 ↦ k₀) (fun _ ↦ u) (fun _ ↦ u') =
      if k₀ = k then ψ u u' else 0)
    (hW₂ : ∀ {k₀ k₁ : Fin n}, k₀ ≠ k₁ → ∀ u₀ u₁ u₀' u₁', W ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] =
      (if k₀ = k then ψ u₀ u₀' else 0) + if k₁ = k then ψ u₁ u₁' else 0) :
    (∑ d ∈ Finset.Icc 1 2, ∑ κ : Fin d → Fin n, ∑ st : Fin d → S, ∑ st' : Fin d → S,
        (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
          hr₂_symm).channelFlux κ st st' x * W κ st st') =
      (∑ u : S, ∑ u' : S, r₁ k u u' * x (k, u) * ψ u u') +
        (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, ∑ s₁' : S,
          ∑ u : S, ∑ u' : S, r₂ k k₁ u s₁ u' s₁' * x (k, u) * x (k₁, s₁) * ψ u u' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
  congr 1
  · rw [sum_fin_one_arrow]; simp_rw [sum_fin_one_arrow, hW₁]
    rw [Finset.sum_eq_single k (fun k₀ _ hk₀ ↦ by simp [hk₀]) (by simp)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [channelFlux_def, ofPairwise_rate_one]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_one, div_self one_ne_zero, one_mul, ↓reduceIte]
  · rw [sum_fin_two_arrow]; simp_rw [sum_fin_two_arrow]
    let row : Fin n → Fin n → ℝ := fun a b ↦ ∑ u₀ : S, ∑ u₁ : S, ∑ u₀' : S, ∑ u₁' : S,
      r₂ a b u₀ u₁ u₀' u₁' * x (a, u₀) * x (b, u₁) * ψ u₀ u₀'
    have hcell : ∀ k₀ k₁ : Fin n,
        (∑ u₀ : S, ∑ u₁ : S, ∑ u₀' : S, ∑ u₁' : S,
          (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
              hr₂_symm).channelFlux ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] x *
            W ![k₀, k₁] ![u₀, u₁] ![u₀', u₁']) =
        (if k₀ = k then (1 / (2 * (n : ℝ))) * row k₀ k₁ else 0) +
          if k₁ = k then (1 / (2 * (n : ℝ))) * row k₁ k₀ else 0 := fun k₀ k₁ ↦ by
      have hpt : ∀ u₀ u₁ u₀' u₁' : S,
          (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
              hr₂_symm).channelFlux ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] x *
            W ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] =
          (if k₀ = k then
            (1 / (2 * (n : ℝ))) * (r₂ k₀ k₁ u₀ u₁ u₀' u₁' * x (k₀, u₀) * x (k₁, u₁) * ψ u₀ u₀')
           else 0) +
          if k₁ = k then
            (1 / (2 * (n : ℝ))) * (r₂ k₁ k₀ u₁ u₀ u₁' u₀' * x (k₁, u₁) * x (k₀, u₀) * ψ u₁ u₁')
          else 0 := fun u₀ u₁ u₀' u₁' ↦ by
        rw [channelFlux_def, ofPairwise_rate_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        by_cases hk₀₁ : k₀ = k₁
        · subst k₀; simp [hr₂_diag_obj]
        · rw [hW₂ hk₀₁, hr₂_symm k₀ k₁ u₀ u₁ u₀' u₁']; split_ifs <;> norm_num <;> ring
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      · by_cases hk₀ : k₀ = k <;> simp [hk₀, ← Finset.mul_sum, row]
      · by_cases hk₁ : k₁ = k
        · simp only [hk₁, ↓reduceIte, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_comm
        · simp [hk₁]
    simp_rw [hcell, Finset.sum_add_distrib]
    have hhalf : (∑ k₀ : Fin n, ∑ k₁ : Fin n,
          if k₀ = k then (1 / (2 * (n : ℝ))) * row k₀ k₁ else 0) =
        (1 / (2 * (n : ℝ))) * ∑ k₁ ∈ Finset.univ.erase k, row k k₁ := by
      rw [Finset.sum_eq_single k (fun k₀ _ hk₀ ↦ by simp [hk₀]) (by simp)]
      simp only [↓reduceIte, ← Finset.mul_sum]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hkk : row k k = 0 := by dsimp [row]; simp [hr₂_diag_obj]
      rw [hkk, zero_add]
    have htwo : (1 / (2 * (n : ℝ))) + (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [Finset.sum_comm (f := fun k₀ k₁ ↦ if k₁ = k then (1 / (2 * (n : ℝ))) * row k₁ k₀ else 0),
      hhalf, ← add_mul, htwo]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    dsimp [row]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun u _ ↦ Finset.sum_comm), Finset.sum_comm]

end ChannelSum

section PairwiseFormulas

variable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  (r₁ : Fin n → S → S → ℝ) (r₂ : Fin n → Fin n → S → S → S → S → ℝ)
  (hr₁_nonneg : ∀ k s s', 0 ≤ r₁ k s s') (hr₁_diag : ∀ k s, r₁ k s s = 0)
  (hr₂_nonneg : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
  (hr₂_diag_obj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
  (hr₂_diag_state : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
  (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂', r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂')

/-! ### 3. Explicit Pairwise Drift Formulas -/

/-- Explicit coordinate formula for `(ofPairwise ...).drift x (k, s)` summed over distinct states
`s' ≠ s` and distinct partner objects `k₁ ≠ k` (Section 4.1 `\eqref{eq:drift}` and Appendix B.1
`\eqref{eq:drift_apx}`). -/
theorem ofPairwise_drift_apply_erase (x : Fin n × S → ℝ) (k : Fin n) (s : S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
        hr₂_symm).drift x (k, s) =
      (∑ s' ∈ Finset.univ.erase s, (r₁ k s' s * x (k, s') - r₁ k s s' * x (k, s))) +
        (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s' ∈ Finset.univ.erase s,
          ∑ s₁ : S, ∑ s₁' : S,
            (r₂ k k₁ s' s₁ s s₁' * x (k, s') * x (k₁, s₁) -
              r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁)) := by
  rw [drift_apply, ofPairwise_same_obj_channelSum r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
    hr₂_diag_obj hr₂_diag_state hr₂_symm x k
    (fun κ st st' ↦ channelDisp κ st st' (k, s)) (stateStep s)
    (fun k₀ u u' ↦ channelDisp_one_eq k₀ k u u' s)
    (fun _ u₀ u₁ u₀' u₁' ↦ channelDisp_two_eq _ _ k u₀ u₁ u₀' u₁' s), sum_mul_stateStep]
  congr 2
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  simp_rw [sum_mul_stateStep s]
  rw [Finset.sum_congr rfl (fun s₁ _ ↦ Finset.sum_comm), Finset.sum_comm]

/-- Repaired explicit coordinate formula for the drift `(ofPairwise ...).drift x (k, s)` of a
pairwise ($d_{\max} = 2$) heterogeneous population model (repairing the swapped partner-state
subscripts in Equations `\eqref{eq:drift}` and `\eqref{eq:drift_apx}` of `arXiv:2111.01594v1`). -/
theorem ofPairwise_drift_apply (x : Fin n × S → ℝ) (k : Fin n) (s : S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
        hr₂_symm).drift x (k, s) =
      (∑ s' : S, (r₁ k s' s * x (k, s') - r₁ k s s' * x (k, s))) +
        (1 / (n : ℝ)) * ∑ s' : S, ∑ k₁ : Fin n, ∑ s₁ : S, ∑ s₁' : S,
          (r₂ k k₁ s' s₁' s s₁ * x (k, s') * x (k₁, s₁') -
            r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁)) := by
  rw [ofPairwise_drift_apply_erase]
  congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]; ring
  · congr 1
    have hk_restore : (∑ k₁ ∈ Finset.univ.erase k, ∑ s' ∈ Finset.univ.erase s,
          ∑ s₁ : S, ∑ s₁' : S,
            (r₂ k k₁ s' s₁ s s₁' * x (k, s') * x (k₁, s₁) -
              r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁))) =
        ∑ k₁ : Fin n, ∑ s' ∈ Finset.univ.erase s, ∑ s₁ : S, ∑ s₁' : S,
          (r₂ k k₁ s' s₁' s s₁ * x (k, s') * x (k₁, s₁') -
            r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hkk : (∑ s' ∈ Finset.univ.erase s, ∑ s₁ : S, ∑ s₁' : S,
            (r₂ k k s' s₁' s s₁ * x (k, s') * x (k, s₁') -
              r₂ k k s s₁ s' s₁' * x (k, s) * x (k, s₁))) = 0 := by simp [hr₂_diag_obj]
      rw [hkk, zero_add]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      simp_rw [Finset.sum_sub_distrib]; congr 1; exact Finset.sum_comm
    rw [hk_restore, Finset.sum_comm, ← Finset.add_sum_erase (f := fun s' ↦
      ∑ k₁ : Fin n, ∑ s₁ : S, ∑ s₁' : S,
        (r₂ k k₁ s' s₁' s s₁ * x (k, s') * x (k₁, s₁') -
          r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁))) _ (Finset.mem_univ s)]
    have hss : (∑ k₁ : Fin n, ∑ s₁ : S, ∑ s₁' : S,
          (r₂ k k₁ s s₁' s s₁ * x (k, s) * x (k₁, s₁') -
            r₂ k k₁ s s₁ s s₁' * x (k, s) * x (k₁, s₁))) = 0 := by
      refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun s₁ s₁' ↦ r₂ k k₁ s s₁' s s₁ * x (k, s) * x (k₁, s₁')),
        sub_self]
    rw [hss, zero_add]

/-! ### 4. Explicit Pairwise Covariance Rate Formulas -/

private theorem ofPairwise_covTensor_assoc (x : Fin n × S → ℝ) (i j : Fin n × S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
        hr₂_symm).covTensor x i j =
      ∑ d ∈ Finset.Icc 1 2, ∑ κ : Fin d → Fin n, ∑ st : Fin d → S, ∑ st' : Fin d → S,
        (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
          hr₂_symm).channelFlux κ st st' x *
          (channelDisp κ st st' i * channelDisp κ st st' j) := by
  rw [covTensor_def]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
    Finset.sum_congr rfl fun st _ ↦ Finset.sum_congr rfl fun st' _ ↦ mul_assoc _ _ _

/-- Repaired explicit diagonal covariance rate formula `(ofPairwise ...).covTensor x (k, s) (k, s)`
($Q_{(k, s), (k, s)}(x)$), restricting the pairwise target-state sum to `s' ∈ Finset.univ.erase s`
($s' \ne s$) because partner-only transitions ($s' = s$) satisfy $(x'_{(k,s)} - x_{(k,s)})^2 = 0$
(Appendix B.2, `draft.tex:1097–1098`). -/
theorem ofPairwise_covTensor_diag (x : Fin n × S → ℝ) (k : Fin n) (s : S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
        hr₂_symm).covTensor x (k, s) (k, s) =
      (∑ s' : S, (r₁ k s s' * x (k, s) + r₁ k s' s * x (k, s'))) +
        (1 / (n : ℝ)) * ∑ k₁ : Fin n, ∑ s₁ : S, ∑ s₁' : S, ∑ s' ∈ Finset.univ.erase s,
          (r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁) +
            r₂ k k₁ s' s₁' s s₁ * x (k, s') * x (k₁, s₁')) := by
  rw [ofPairwise_covTensor_assoc, ofPairwise_same_obj_channelSum r₁ r₂ hr₁_nonneg hr₁_diag
    hr₂_nonneg hr₂_diag_obj hr₂_diag_state hr₂_symm x k
    (fun κ st st' ↦ channelDisp κ st st' (k, s) * channelDisp κ st st' (k, s))
    (fun u u' ↦ stateStep s u u' * stateStep s u u')
    (fun k₀ u u' ↦ by rw [channelDisp_one_eq]; split_ifs <;> ring)
    (fun hk u₀ u₁ u₀' u₁' ↦ channelDisp_two_mul_same_obj hk k u₀ u₁ u₀' u₁' s s)]
  congr 1
  · rw [sum_mul_stateStep_sq, ← Finset.add_sum_erase (f := fun s' ↦
      r₁ k s s' * x (k, s) + r₁ k s' s * x (k, s')) _ (Finset.mem_univ s)]
    simp [hr₁_diag k s]
  · congr 1
    simp_rw [sum_mul_stateStep_sq s]
    rw [← Finset.add_sum_erase (f := fun k₁ ↦ ∑ s₁ : S, ∑ s₁' : S, ∑ s' ∈ Finset.univ.erase s,
      (r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁) +
        r₂ k k₁ s' s₁' s s₁ * x (k, s') * x (k₁, s₁'))) _ (Finset.mem_univ k)]
    have hkk : (∑ s₁ : S, ∑ s₁' : S, ∑ s' ∈ Finset.univ.erase s,
          (r₂ k k s s₁ s' s₁' * x (k, s) * x (k, s₁) +
            r₂ k k s' s₁' s s₁ * x (k, s') * x (k, s₁'))) = 0 := by simp [hr₂_diag_obj]
    rw [hkk, zero_add]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp_rw [Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]

/-- Explicit same-object off-diagonal covariance rate formula
`(ofPairwise ...).covTensor x (k, s) (k, s')` ($Q_{(k, s), (k, s')}(x)$) for `s ≠ s'`
(Appendix B.2, `draft.tex:1099–1100`). -/
theorem ofPairwise_covTensor_same_obj_ne (x : Fin n × S → ℝ) (k : Fin n)
    {s s' : S} (hs : s ≠ s') :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
        hr₂_symm).covTensor x (k, s) (k, s') =
      (-r₁ k s s' * x (k, s) - r₁ k s' s * x (k, s')) +
        (1 / (n : ℝ)) * ∑ k₁ : Fin n, ∑ s₁ : S, ∑ s₁' : S,
          (-r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁) -
            r₂ k k₁ s' s₁ s s₁' * x (k, s') * x (k₁, s₁)) := by
  rw [ofPairwise_covTensor_assoc, ofPairwise_same_obj_channelSum r₁ r₂ hr₁_nonneg hr₁_diag
    hr₂_nonneg hr₂_diag_obj hr₂_diag_state hr₂_symm x k
    (fun κ st st' ↦ channelDisp κ st st' (k, s) * channelDisp κ st st' (k, s'))
    (fun u u' ↦ stateStep s u u' * stateStep s' u u')
    (fun k₀ u u' ↦ by rw [channelDisp_one_eq, channelDisp_one_eq]; split_ifs <;> ring)
    (fun hk u₀ u₁ u₀' u₁' ↦ channelDisp_two_mul_same_obj hk k u₀ u₁ u₀' u₁' s s')]
  congr 1
  · rw [sum_mul_stateStep_ne hs]; ring
  · congr 1
    simp_rw [sum_mul_stateStep_ne hs]
    have hnorm : (∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, ∑ s₁' : S,
          (-(r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁)) -
            r₂ k k₁ s' s₁ s s₁' * x (k, s') * x (k₁, s₁))) =
        ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, ∑ s₁' : S,
          (-r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁) -
            r₂ k k₁ s' s₁ s s₁' * x (k, s') * x (k₁, s₁)) :=
      Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦
        Finset.sum_congr rfl fun s₁' _ ↦ by ring
    rw [hnorm, ← Finset.add_sum_erase (f := fun k₁ ↦ ∑ s₁ : S, ∑ s₁' : S,
      (-r₂ k k₁ s s₁ s' s₁' * x (k, s) * x (k₁, s₁) -
        r₂ k k₁ s' s₁ s s₁' * x (k, s') * x (k₁, s₁))) _ (Finset.mem_univ k)]
    have hkk : (∑ s₁ : S, ∑ s₁' : S,
          (-r₂ k k s s₁ s' s₁' * x (k, s) * x (k, s₁) -
            r₂ k k s' s₁ s s₁' * x (k, s') * x (k, s₁))) = 0 := by simp [hr₂_diag_obj]
    rw [hkk, zero_add]

/-- Repaired explicit off-diagonal object covariance formula `(ofPairwise ...).covTensor x (k, s)
(k', s₁)` for `k ≠ k'`, displaying all four simultaneous jump terms over `s' ≠ s`, `s₁' ≠ s₁`
(repairing the sign error and omitted cross-jump terms in Appendix B.2, `draft.tex:1101`, of
`arXiv:2111.01594v1`). -/
theorem ofPairwise_covTensor_ne (x : Fin n × S → ℝ) {k k' : Fin n} (hk : k ≠ k') (s s₁ : S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
        hr₂_symm).covTensor x (k, s) (k', s₁) =
      (1 / (n : ℝ)) * ∑ s' ∈ Finset.univ.erase s, ∑ s₁' ∈ Finset.univ.erase s₁,
        (r₂ k k' s s₁ s' s₁' * x (k, s) * x (k', s₁) +
          r₂ k k' s' s₁' s s₁ * x (k, s') * x (k', s₁') -
          r₂ k k' s s₁' s' s₁ * x (k, s) * x (k', s₁') -
          r₂ k k' s' s₁ s s₁' * x (k, s') * x (k', s₁)) := by
  let M := ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state hr₂_symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  change M.covTensor x (k, s) (k', s₁) = _
  rw [M.covTensor_def, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  have hd1 : (∑ κ : Fin 1 → Fin n, ∑ st : Fin 1 → S, ∑ st' : Fin 1 → S,
      M.channelFlux κ st st' x * channelDisp κ st st' (k, s) *
        channelDisp κ st st' (k', s₁)) = 0 := by
    simp_rw [sum_fin_one_arrow, channelDisp_one_eq]
    refine Finset.sum_eq_zero fun k₀ _ ↦ Finset.sum_eq_zero fun u _ ↦
      Finset.sum_eq_zero fun u' _ ↦ ?_
    by_cases hk₀ : k₀ = k <;> simp [hk₀, hk]
  rw [hd1, zero_add, sum_fin_two_arrow]; simp_rw [sum_fin_two_arrow]
  let term : Fin n → Fin n → ℝ := fun k₀ k₁ ↦ ∑ u₀ : S, ∑ u₁ : S, ∑ u₀' : S, ∑ u₁' : S,
    M.channelFlux ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] x *
      channelDisp ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] (k, s) *
      channelDisp ![k₀, k₁] ![u₀, u₁] ![u₀', u₁'] (k', s₁)
  change (∑ k₀ : Fin n, ∑ k₁ : Fin n, term k₀ k₁) = _
  have hzero_pair : ∀ k₀ k₁ : Fin n, (k₀ ≠ k ∧ k₁ ≠ k) ∨ (k₀ ≠ k' ∧ k₁ ≠ k') → term k₀ k₁ = 0 := by
    intro k₀ k₁ hmiss; dsimp [term]
    refine Finset.sum_eq_zero fun u₀ _ ↦ Finset.sum_eq_zero fun u₁ _ ↦
      Finset.sum_eq_zero fun u₀' _ ↦ Finset.sum_eq_zero fun u₁' _ ↦ ?_
    rcases hmiss with ⟨hk₀, hk₁⟩ | ⟨hk₀', hk₁'⟩
    · rw [channelDisp_two_eq k₀ k₁ k]; simp [hk₀, hk₁]
    · rw [channelDisp_two_eq k₀ k₁ k']; simp [hk₀', hk₁']
  have hdiag : ∀ k₀ : Fin n, term k₀ k₀ = 0 := fun k₀ ↦ by
    dsimp [term, M]
    refine Finset.sum_eq_zero fun u₀ _ ↦ Finset.sum_eq_zero fun u₁ _ ↦
      Finset.sum_eq_zero fun u₀' _ ↦ Finset.sum_eq_zero fun u₁' _ ↦ ?_
    rw [channelFlux_def, ofPairwise_rate_two]; simp [hr₂_diag_obj]
  have hsum_pair : (∑ k₀ : Fin n, ∑ k₁ : Fin n, term k₀ k₁) = term k k' + term k' k := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k, k'} : Finset (Fin n)))]
    · rw [Finset.sum_pair hk]
      have hrow1 : (∑ k₁ : Fin n, term k k₁) = term k k' := by
        refine Finset.sum_eq_single k' (fun k₁ _ hk₁' ↦ ?_) (by simp)
        by_cases hk₁ : k₁ = k
        · exact hk₁ ▸ hdiag k
        · exact hzero_pair k k₁ (Or.inr ⟨hk, hk₁'⟩)
      have hrow2 : (∑ k₁ : Fin n, term k' k₁) = term k' k := by
        refine Finset.sum_eq_single k (fun k₁ _ hk₁ ↦ ?_) (by simp)
        by_cases hk₁' : k₁ = k'
        · exact hk₁' ▸ hdiag k'
        · exact hzero_pair k' k₁ (Or.inl ⟨hk.symm, hk₁⟩)
      rw [hrow1, hrow2]
    · intro k₀ _ hk₀_not
      have hk₀ : k₀ ≠ k := fun h ↦ hk₀_not (by simp [h])
      have hk₀' : k₀ ≠ k' := fun h ↦ hk₀_not (by simp [h])
      refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
      by_cases hk₁ : k₁ = k
      · exact hzero_pair k₀ k₁ (Or.inr ⟨hk₀', hk₁ ▸ hk⟩)
      · exact hzero_pair k₀ k₁ (Or.inl ⟨hk₀, hk₁⟩)
  have hsymm_term : term k' k = term k k' := by
    dsimp [term]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁' _ ↦ Finset.sum_congr rfl fun u₀' _ ↦ ?_
    conv_lhs => rw [← finTwo_comp_swap k k', ← finTwo_comp_swap u₁ u₀, ← finTwo_comp_swap u₁' u₀']
    rw [M.channelFlux_perm (Equiv.swap 0 1), channelDisp_perm (Equiv.swap 0 1)]
  have heval : term k k' =
      (1 / (2 * (n : ℝ))) * ∑ s' ∈ Finset.univ.erase s, ∑ s₁' ∈ Finset.univ.erase s₁,
        (r₂ k k' s s₁ s' s₁' * x (k, s) * x (k', s₁) +
          r₂ k k' s' s₁' s s₁ * x (k, s') * x (k', s₁') -
          r₂ k k' s s₁' s' s₁ * x (k, s) * x (k', s₁') -
          r₂ k k' s' s₁ s s₁' * x (k, s') * x (k', s₁)) := by
    dsimp [term]
    have hinner : ∀ u₀ u₁ u₀' u₁' : S,
        M.channelFlux ![k, k'] ![u₀, u₁] ![u₀', u₁'] x *
          channelDisp ![k, k'] ![u₀, u₁] ![u₀', u₁'] (k, s) *
          channelDisp ![k, k'] ![u₀, u₁] ![u₀', u₁'] (k', s₁) =
        (1 / (2 * (n : ℝ))) *
          ((r₂ k k' u₀ u₁ u₀' u₁' * x (k, u₀) * x (k', u₁) * stateStep s₁ u₁ u₁') *
            stateStep s u₀ u₀') := fun u₀ u₁ u₀' u₁' ↦ by
      dsimp [M]
      rw [channelFlux_def, ofPairwise_rate_two, channelDisp_two_eq, channelDisp_two_eq,
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hk, hk.symm, ↓reduceIte, add_zero, zero_add]
      norm_num; ring
    simp_rw [hinner, ← Finset.mul_sum]; congr 1
    have hreord : (∑ u₀ : S, ∑ u₁ : S, ∑ u₀' : S, ∑ u₁' : S,
          (r₂ k k' u₀ u₁ u₀' u₁' * x (k, u₀) * x (k', u₁) * stateStep s₁ u₁ u₁') *
            stateStep s u₀ u₀') =
        ∑ u₀ : S, ∑ u₀' : S,
          (∑ u₁ : S, ∑ u₁' : S,
            r₂ k k' u₀ u₁ u₀' u₁' * x (k, u₀) * x (k', u₁) * stateStep s₁ u₁ u₁') *
            stateStep s u₀ u₀' := by
      refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₀' _ ↦ ?_; simp_rw [← Finset.sum_mul]
    rw [hreord]; simp_rw [sum_mul_stateStep s₁]; rw [sum_mul_stateStep s]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s₁' _ ↦ by ring
  have htwo : (1 / (2 * (n : ℝ))) + (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  rw [hsum_pair, hsymm_term, heval, ← add_mul, htwo]

/-! ### 5. Explicit First and Second Partial Derivatives of Pairwise Drift -/

private theorem coordPartial_ofPairwise_drift_eq
    (p : Fin n × S) (x : Fin n × S → ℝ) (k : Fin n) (s : S) :
    coordPartial p
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) x =
      (∑ s' ∈ Finset.univ.erase s,
        ((if (k, s') = p then r₁ k s' s else 0) - if (k, s) = p then r₁ k s s' else 0)) +
      (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s' ∈ Finset.univ.erase s,
        ∑ s₁ : S, ∑ s₁' : S,
          (((if (k, s') = p then r₂ k k₁ s' s₁ s s₁' * x (k₁, s₁) else 0) +
            if (k₁, s₁) = p then r₂ k k₁ s' s₁ s s₁' * x (k, s') else 0) -
           ((if (k, s) = p then r₂ k k₁ s s₁ s' s₁' * x (k₁, s₁) else 0) +
            if (k₁, s₁) = p then r₂ k k₁ s s₁ s' s₁' * x (k, s) else 0)) := by
  have hfun : (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
        hr₂_diag_state hr₂_symm).drift y (k, s)) =
      fun y ↦ (∑ s' ∈ Finset.univ.erase s, (r₁ k s' s * y (k, s') - r₁ k s s' * y (k, s))) +
        (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s' ∈ Finset.univ.erase s,
          ∑ s₁ : S, ∑ s₁' : S,
            (r₂ k k₁ s' s₁ s s₁' * y (k, s') * y (k₁, s₁) -
              r₂ k k₁ s s₁ s' s₁' * y (k, s) * y (k₁, s₁)) :=
    funext fun y ↦ ofPairwise_drift_apply_erase r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
      hr₂_diag_obj hr₂_diag_state hr₂_symm y k s
  have hd_uni : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦
      ∑ s' ∈ Finset.univ.erase s, (r₁ k s' s * y (k, s') - r₁ k s s' * y (k, s))) x :=
    DifferentiableAt.fun_sum fun s' _ ↦
      (differentiableAt_const_mul_eval _ _ x).fun_sub (differentiableAt_const_mul_eval _ _ x)
  have hd_in : ∀ (k₁ : Fin n) (s' s₁ s₁' : S), DifferentiableAt ℝ
      (fun y : Fin n × S → ℝ ↦ r₂ k k₁ s' s₁ s s₁' * y (k, s') * y (k₁, s₁) -
        r₂ k k₁ s s₁ s' s₁' * y (k, s) * y (k₁, s₁)) x := fun _ _ _ _ ↦
    (differentiableAt_const_mul_pair _ _ _ x).fun_sub (differentiableAt_const_mul_pair _ _ _ x)
  have hd_pair : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦
      (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s' ∈ Finset.univ.erase s,
        ∑ s₁ : S, ∑ s₁' : S,
          (r₂ k k₁ s' s₁ s s₁' * y (k, s') * y (k₁, s₁) -
            r₂ k k₁ s s₁ s' s₁' * y (k, s) * y (k₁, s₁))) x :=
    (differentiableAt_const _).fun_mul
      (DifferentiableAt.fun_sum fun k₁ _ ↦ DifferentiableAt.fun_sum fun s' _ ↦
        DifferentiableAt.fun_sum fun s₁ _ ↦ DifferentiableAt.fun_sum fun s₁' _ ↦
          hd_in k₁ s' s₁ s₁')
  rw [hfun, coordPartial_add p hd_uni hd_pair]
  congr 1
  · rw [coordPartial_sum p _ (fun s' _ ↦
      (differentiableAt_const_mul_eval _ _ x).fun_sub (differentiableAt_const_mul_eval _ _ x))]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [coordPartial_sub p (differentiableAt_const_mul_eval _ _ x)
      (differentiableAt_const_mul_eval _ _ x),
      coordPartial_const_mul_eval, coordPartial_const_mul_eval]
  · rw [coordPartial_const_mul]; congr 1
    rw [coordPartial_sum p _ (fun k₁ _ ↦ DifferentiableAt.fun_sum fun s' _ ↦
      DifferentiableAt.fun_sum fun s₁ _ ↦ DifferentiableAt.fun_sum fun s₁' _ ↦ hd_in k₁ s' s₁ s₁')]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [coordPartial_sum p _ (fun s' _ ↦ DifferentiableAt.fun_sum fun s₁ _ ↦
      DifferentiableAt.fun_sum fun s₁' _ ↦ hd_in k₁ s' s₁ s₁')]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [coordPartial_sum p _ (fun s₁ _ ↦ DifferentiableAt.fun_sum fun s₁' _ ↦ hd_in k₁ s' s₁ s₁')]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [coordPartial_sum p _ (fun s₁' _ ↦ hd_in k₁ s' s₁ s₁')]
    refine Finset.sum_congr rfl fun s₁' _ ↦ ?_
    rw [coordPartial_sub p (differentiableAt_const_mul_pair _ _ _ x)
      (differentiableAt_const_mul_pair _ _ _ x),
      coordPartial_const_mul_pair, coordPartial_const_mul_pair]

/-- Diagonal first partial derivative $\frac{\partial f_{(k, s)}}{\partial x_{(k, s)}}(x)$ of a
pairwise population model (Appendix B.2, `draft.tex:1106`). -/
theorem coordPartial_ofPairwise_drift_self (x : Fin n × S → ℝ) (k : Fin n) (s : S) :
    coordPartial (k, s)
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) x =
      -(∑ s' : S, r₁ k s s') -
        (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, ∑ s₁' : S,
          ∑ s' ∈ Finset.univ.erase s, r₂ k k₁ s s₁ s' s₁' * x (k₁, s₁) := by
  rw [coordPartial_ofPairwise_drift_eq]
  have huni : (∑ s' ∈ Finset.univ.erase s,
        ((if (k, s') = (k, s) then r₁ k s' s else 0) -
          if (k, s) = (k, s) then r₁ k s s' else 0)) = -(∑ s' : S, r₁ k s s') := by
    rw [Finset.sum_congr (g := fun s' ↦ -r₁ k s s') rfl
        (fun s' hs' ↦ by simp [(Finset.mem_erase.mp hs').1]),
      Finset.sum_neg_distrib, ← Finset.add_sum_erase (f := fun s' ↦ r₁ k s s') _
        (Finset.mem_univ s), hr₁_diag k s, zero_add]
  have hpair : (∑ k₁ ∈ Finset.univ.erase k, ∑ s' ∈ Finset.univ.erase s, ∑ s₁ : S, ∑ s₁' : S,
        (((if (k, s') = (k, s) then r₂ k k₁ s' s₁ s s₁' * x (k₁, s₁) else 0) +
          if (k₁, s₁) = (k, s) then r₂ k k₁ s' s₁ s s₁' * x (k, s') else 0) -
         ((if (k, s) = (k, s) then r₂ k k₁ s s₁ s' s₁' * x (k₁, s₁) else 0) +
          if (k₁, s₁) = (k, s) then r₂ k k₁ s s₁ s' s₁' * x (k, s) else 0))) =
      ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, ∑ s₁' : S, ∑ s' ∈ Finset.univ.erase s,
        -(r₂ k k₁ s s₁ s' s₁' * x (k₁, s₁)) := by
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hcell : ∀ s' ∈ Finset.univ.erase s,
        (∑ s₁ : S, ∑ s₁' : S,
          (((if (k, s') = (k, s) then r₂ k k₁ s' s₁ s s₁' * x (k₁, s₁) else 0) +
            if (k₁, s₁) = (k, s) then r₂ k k₁ s' s₁ s s₁' * x (k, s') else 0) -
           ((if (k, s) = (k, s) then r₂ k k₁ s s₁ s' s₁' * x (k₁, s₁) else 0) +
            if (k₁, s₁) = (k, s) then r₂ k k₁ s s₁ s' s₁' * x (k, s) else 0))) =
        ∑ s₁ : S, ∑ s₁' : S, -(r₂ k k₁ s s₁ s' s₁' * x (k₁, s₁)) := fun s' hs' ↦
      Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₁' _ ↦ by
        simp [(Finset.mem_erase.mp hs').1, (Finset.mem_erase.mp hk₁).1]
    rw [Finset.sum_congr rfl hcell, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_comm
  rw [huni, hpair]; simp_rw [Finset.sum_neg_distrib]; ring

/-- Same-object off-diagonal first partial derivative
$\frac{\partial f_{(k, s)}}{\partial x_{(k, \tilde{s})}}(x)$ for `sTilde ≠ s`
(Appendix B.2, `draft.tex:1107`). -/
theorem coordPartial_ofPairwise_drift_same_obj_ne (x : Fin n × S → ℝ) (k : Fin n)
    {s sTilde : S} (hs : sTilde ≠ s) :
    coordPartial (k, sTilde)
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) x =
      r₁ k sTilde s +
        (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, ∑ s₁' : S,
          r₂ k k₁ sTilde s₁ s s₁' * x (k₁, s₁) := by
  have hs_mem : sTilde ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩
  rw [coordPartial_ofPairwise_drift_eq]
  congr 1
  · rw [Finset.sum_eq_single sTilde
      (fun s' _ hs' ↦ by simp [hs', hs.symm]) (fun h ↦ absurd hs_mem h)]
    simp [hs.symm]
  · congr 1
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hk₁_ne : k₁ ≠ k := (Finset.mem_erase.mp hk₁).1
    rw [Finset.sum_eq_single sTilde (fun s' _ hs' ↦ ?_) (fun h ↦ absurd hs_mem h)]
    · exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₁' _ ↦ by
        simp [hk₁_ne, hs.symm]
    · exact Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun s₁' _ ↦ by
        simp [hk₁_ne, hs', hs.symm]

/-- Distinct-object first partial derivative
$\frac{\partial f_{(k, s)}}{\partial x_{(\tilde{k}, \tilde{s})}}(x)$ for `kTilde ≠ k`
(Appendix B.2, `draft.tex:1108`). -/
theorem coordPartial_ofPairwise_drift_other_obj (x : Fin n × S → ℝ)
    {k kTilde : Fin n} (hk : kTilde ≠ k) (s sTilde : S) :
    coordPartial (kTilde, sTilde)
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) x =
      (1 / (n : ℝ)) * ∑ s' : S, ∑ s₁' : S,
        (r₂ k kTilde s' sTilde s s₁' * x (k, s') -
          r₂ k kTilde s sTilde s' s₁' * x (k, s)) := by
  have hk_mem : kTilde ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
  rw [coordPartial_ofPairwise_drift_eq]
  have huni : (∑ s' ∈ Finset.univ.erase s,
        ((if (k, s') = (kTilde, sTilde) then r₁ k s' s else 0) -
          if (k, s) = (kTilde, sTilde) then r₁ k s s' else 0)) = 0 := by simp [hk.symm]
  rw [huni, zero_add]; congr 1
  rw [Finset.sum_eq_single kTilde (fun k₁ _ hk₁ ↦ ?_) (fun h ↦ absurd hk_mem h)]
  · have hcollapse : ∀ s' ∈ Finset.univ.erase s,
        (∑ s₁ : S, ∑ s₁' : S,
          (((if (k, s') = (kTilde, sTilde) then r₂ k kTilde s' s₁ s s₁' * x (kTilde, s₁) else 0) +
            if (kTilde, s₁) = (kTilde, sTilde) then r₂ k kTilde s' s₁ s s₁' * x (k, s') else 0) -
           ((if (k, s) = (kTilde, sTilde) then r₂ k kTilde s s₁ s' s₁' * x (kTilde, s₁) else 0) +
            if (kTilde, s₁) = (kTilde, sTilde) then r₂ k kTilde s s₁ s' s₁' * x (k, s) else 0))) =
        ∑ s₁' : S, (r₂ k kTilde s' sTilde s s₁' * x (k, s') -
          r₂ k kTilde s sTilde s' s₁' * x (k, s)) := fun s' _ ↦ by
      rw [Finset.sum_eq_single sTilde (fun s₁ _ hs₁ ↦ by simp [hk.symm, hs₁]) (by simp)]
      simp [hk.symm]
    rw [Finset.sum_congr rfl hcollapse, ← Finset.add_sum_erase (f := fun s' ↦ ∑ s₁' : S,
      (r₂ k kTilde s' sTilde s s₁' * x (k, s') -
        r₂ k kTilde s sTilde s' s₁' * x (k, s))) _ (Finset.mem_univ s)]; simp
  · exact Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun s₁ _ ↦
      Finset.sum_eq_zero fun s₁' _ ↦ by simp [hk.symm, hk₁]

private theorem coordPartial2_ofPairwise_drift_self_any (x : Fin n × S → ℝ)
    (k : Fin n) (p : Fin n × S) (s : S) :
    coordPartial p
        (coordPartial (k, s)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x =
      if p.1 ≠ k then
        -(1 / (n : ℝ)) * ∑ s' ∈ Finset.univ.erase s, ∑ s₁' : S, r₂ k p.1 s p.2 s' s₁'
      else 0 := by
  let C : Fin n → S → ℝ := fun k₁ s₁ ↦ ∑ s₁' : S, ∑ s' ∈ Finset.univ.erase s, r₂ k k₁ s s₁ s' s₁'
  have hinner : coordPartial (k, s)
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) =
      fun y ↦ -(∑ s' : S, r₁ k s s') +
        (-(1 / (n : ℝ))) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, C k₁ s₁ * y (k₁, s₁) := by
    ext y; rw [coordPartial_ofPairwise_drift_self]; simp only [C, Finset.sum_mul]; ring
  rw [hinner, coordPartial_affine_erase_sum]
  by_cases hp : p.1 = k
  · simp [hp]
  · simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, hp, not_false_eq_true, and_self,
      ↓reduceIte, C]; rw [Finset.sum_comm]

private theorem coordPartial2_ofPairwise_drift_same_ne_any (x : Fin n × S → ℝ)
    (k : Fin n) (p : Fin n × S) {s sTilde : S} (hs : sTilde ≠ s) :
    coordPartial p
        (coordPartial (k, sTilde)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x =
      if p.1 ≠ k then (1 / (n : ℝ)) * ∑ s₁' : S, r₂ k p.1 sTilde p.2 s s₁' else 0 := by
  let C : Fin n → S → ℝ := fun k₁ s₁ ↦ ∑ s₁' : S, r₂ k k₁ sTilde s₁ s s₁'
  have hinner : coordPartial (k, sTilde)
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) =
      fun y ↦ r₁ k sTilde s +
        (1 / (n : ℝ)) * ∑ k₁ ∈ Finset.univ.erase k, ∑ s₁ : S, C k₁ s₁ * y (k₁, s₁) := by
    ext y
    rw [coordPartial_ofPairwise_drift_same_obj_ne r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
      hr₂_diag_obj hr₂_diag_state hr₂_symm y k hs]; simp only [C, Finset.sum_mul]
  rw [hinner, coordPartial_affine_erase_sum]
  by_cases hp : p.1 = k <;> simp [hp, C]

/-- Repaired mixed second partial derivative
$\frac{\partial^2 f_{(k, s)}}{\partial x_{(\hat{k}, \hat{s})} \partial x_{(k, s)}}(x)$ for
`kHat ≠ k`, restricting the target-state sum to `s' ∈ Finset.univ.erase s` ($s' \ne s$, repairing
the omitted restriction in Appendix B.2, `draft.tex:1112`, of `arXiv:2111.01594v1`). -/
theorem coordPartial2_ofPairwise_drift_self_other (x : Fin n × S → ℝ)
    {k kHat : Fin n} (hk : kHat ≠ k) (s sHat : S) :
    coordPartial (kHat, sHat)
        (coordPartial (k, s)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x =
      -(1 / (n : ℝ)) * ∑ s' ∈ Finset.univ.erase s, ∑ s₁' : S, r₂ k kHat s sHat s' s₁' := by
  rw [coordPartial2_ofPairwise_drift_self_any]; simp [hk]

/-- Repaired mixed second partial derivative
$\frac{\partial^2 f_{(k, s)}}{\partial x_{(\hat{k}, \hat{s})} \partial x_{(k, \tilde{s})}}(x)$ for
`kHat ≠ k` and `sTilde ≠ s` (repairing the unbound `s'` typo to `s` in Appendix B.2,
`draft.tex:1113`, of `arXiv:2111.01594v1`). -/
theorem coordPartial2_ofPairwise_drift_same_other_ne (x : Fin n × S → ℝ)
    {k kHat : Fin n} (hk : kHat ≠ k) {s sTilde : S} (hs : sTilde ≠ s) (sHat : S) :
    coordPartial (kHat, sHat)
        (coordPartial (k, sTilde)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x =
      (1 / (n : ℝ)) * ∑ s₁' : S, r₂ k kHat sTilde sHat s s₁' := by
  rw [coordPartial2_ofPairwise_drift_same_ne_any r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
    hr₂_diag_obj hr₂_diag_state hr₂_symm x k (kHat, sHat) hs]; simp [hk]

/-- Mixed second partial derivative
$\frac{\partial^2 f_{(k, s)}}{\partial x_{(k, \hat{s})} \partial x_{(\tilde{k}, \tilde{s})}}(x)$
for `kTilde ≠ k` and `sHat ≠ s` (Appendix B.2, `draft.tex:1114`, making $\hat{s} \ne s$
explicit). -/
theorem coordPartial2_ofPairwise_drift_other_same_ne (x : Fin n × S → ℝ)
    {k kTilde : Fin n} (hk : kTilde ≠ k) {s sHat : S} (hs : sHat ≠ s) (sTilde : S) :
    coordPartial (k, sHat)
        (coordPartial (kTilde, sTilde)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x =
      (1 / (n : ℝ)) * ∑ s₁' : S, r₂ k kTilde sHat sTilde s s₁' := by
  rw [coordPartial_comm ((ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
    hr₂_diag_state hr₂_symm).contDiff_drift_apply (k, s))]
  exact coordPartial2_ofPairwise_drift_same_other_ne r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
    hr₂_diag_obj hr₂_diag_state hr₂_symm x hk hs sTilde

/-- Repaired mixed second partial derivative
$\frac{\partial^2 f_{(k, s)}}{\partial x_{(k, s)} \partial x_{(\tilde{k}, \tilde{s})}}(x)$ for
`kTilde ≠ k` (repairing Appendix B.2, `draft.tex:1115`, of `arXiv:2111.01594v1`). -/
theorem coordPartial2_ofPairwise_drift_other_self (x : Fin n × S → ℝ)
    {k kTilde : Fin n} (hk : kTilde ≠ k) (s sTilde : S) :
    coordPartial (k, s)
        (coordPartial (kTilde, sTilde)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x =
      -(1 / (n : ℝ)) * ∑ s' ∈ Finset.univ.erase s, ∑ s₁' : S, r₂ k kTilde s sTilde s' s₁' := by
  rw [coordPartial_comm ((ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
    hr₂_diag_state hr₂_symm).contDiff_drift_apply (k, s))]
  exact coordPartial2_ofPairwise_drift_self_other r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
    hr₂_diag_obj hr₂_diag_state hr₂_symm x hk s sTilde

/-- Vanishing of the second partial derivative
$\frac{\partial^2 f_{(k, s)}}{\partial x_{(\hat{k}, \hat{s})}
\partial x_{(\tilde{k}, \tilde{s})}}(x) = 0$ whenever both differentiation objects differ from $k$
(`kTilde ≠ k` and `kHat ≠ k`, Appendix B.2, `draft.tex:1116`). -/
theorem coordPartial2_ofPairwise_drift_other_other (x : Fin n × S → ℝ)
    {k kTilde kHat : Fin n} (hkTilde : kTilde ≠ k) (hkHat : kHat ≠ k) (s sTilde sHat : S) :
    coordPartial (kHat, sHat)
        (coordPartial (kTilde, sTilde)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x = 0 := by
  have hinner : coordPartial (kTilde, sTilde)
        (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
          hr₂_diag_state hr₂_symm).drift y (k, s)) =
      fun y ↦ (1 / (n : ℝ)) * ∑ s' : S, ∑ s₁' : S,
        (r₂ k kTilde s' sTilde s s₁' * y (k, s') - r₂ k kTilde s sTilde s' s₁' * y (k, s)) :=
    funext fun y ↦ coordPartial_ofPairwise_drift_other_obj r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
      hr₂_diag_obj hr₂_diag_state hr₂_symm y hkTilde s sTilde
  rw [hinner, coordPartial_const_mul, coordPartial_sum _ _ (fun s' _ ↦
    DifferentiableAt.fun_sum fun s₁' _ ↦
      (differentiableAt_const_mul_eval _ _ x).fun_sub (differentiableAt_const_mul_eval _ _ x))]
  have hzero : ∀ s' ∈ (Finset.univ : Finset S),
      coordPartial (kHat, sHat) (fun y ↦ ∑ s₁' : S,
        (r₂ k kTilde s' sTilde s s₁' * y (k, s') - r₂ k kTilde s sTilde s' s₁' * y (k, s))) x =
        0 := fun s' _ ↦ by
    rw [coordPartial_sum _ _ (fun s₁' _ ↦
      (differentiableAt_const_mul_eval _ _ x).fun_sub (differentiableAt_const_mul_eval _ _ x))]
    refine Finset.sum_eq_zero fun s₁' _ ↦ ?_
    rw [coordPartial_sub _ (differentiableAt_const_mul_eval _ _ x)
      (differentiableAt_const_mul_eval _ _ x),
      coordPartial_const_mul_eval, coordPartial_const_mul_eval]; simp [hkHat.symm]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Vanishing of same-object second partial derivatives
$\frac{\partial^2 f_{(k, s)}}{\partial x_{(k_1, s_1)} \partial x_{(k_1, s_2)}}(x) = 0$ of pairwise
`drift` due to multilinearity in distinct object coordinates (Appendix B.2 & Appendix E.1). -/
theorem coordPartial2_ofPairwise_drift_same_same (x : Fin n × S → ℝ)
    (k k₁ : Fin n) (s s₁ s₂ : S) :
    coordPartial (k₁, s₁)
        (coordPartial (k₁, s₂)
          (fun y ↦ (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj
            hr₂_diag_state hr₂_symm).drift y (k, s))) x = 0 := by
  by_cases hk₁ : k₁ = k
  · subst k₁
    by_cases hs₂ : s₂ = s
    · subst s₂; rw [coordPartial2_ofPairwise_drift_self_any]; simp
    · rw [coordPartial2_ofPairwise_drift_same_ne_any r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
        hr₂_diag_obj hr₂_diag_state hr₂_symm x k (k, s₁) hs₂]; simp
  · exact coordPartial2_ofPairwise_drift_other_other r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg
      hr₂_diag_obj hr₂_diag_state hr₂_symm x hk₁ hk₁ s s₂ s₁

end PairwiseFormulas

end HeterogeneousPopulation

/-! ### 6. Source Discrepancies Models and Compiling Counterexamples -/

private theorem eq_and_eq_and_ne {a b c d : ℝ} (ha : a = c) (hb : b = d) (hne : c ≠ d) :
    a = c ∧ b = d ∧ a ≠ b :=
  ⟨ha, hb, ha.symm ▸ hb.symm ▸ hne⟩

/-- Pairwise rates on $n = 2$ objects with binary state space `Bool` in which the simultaneous
transition `(false, false) → (true, true)` on distinct objects occurs at rate `1`. -/
def errataPairwiseRate2 (k₁ k₂ : Fin 2) (s₁ s₂ s₁' s₂' : Bool) : ℝ :=
  if k₁ ≠ k₂ ∧ s₁ = false ∧ s₂ = false ∧ s₁' = true ∧ s₂' = true then 1 else 0

/-- Definitional expansion of `errataPairwiseRate2`. -/
theorem errataPairwiseRate2_def (k₁ k₂ : Fin 2) (s₁ s₂ s₁' s₂' : Bool) :
    errataPairwiseRate2 k₁ k₂ s₁ s₂ s₁' s₂' =
      if k₁ ≠ k₂ ∧ s₁ = false ∧ s₂ = false ∧ s₁' = true ∧ s₂' = true then 1 else 0 := rfl

/-- Concrete 2-object `Bool` pairwise population model witnessing the subscript/sign discrepancies
in `arXiv:2111.01594v1` (`README.md#formalization-notes`). -/
def errataPairwisePop : HeterogeneousPopulation 2 Bool 2 :=
  HeterogeneousPopulation.ofPairwise (fun _ _ _ ↦ 0) errataPairwiseRate2
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ by rw [errataPairwiseRate2_def]; split_ifs <;> norm_num)
    (fun _ _ _ _ _ ↦ by simp [errataPairwiseRate2_def])
    (fun _ _ s₁ _ ↦ by cases s₁ <;> simp [errataPairwiseRate2_def])
    (fun k₁ k₂ s₁ s₂ s₁' s₂' ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> cases s₁ <;> cases s₂ <;> cases s₁' <;> cases s₂' <;>
        simp [errataPairwiseRate2_def])

/-- `errataPairwisePop` satisfies the standing uniform rate bound `IsRateBounded 1`. -/
theorem isRateBounded_errataPairwisePop : errataPairwisePop.IsRateBounded 1 :=
  HeterogeneousPopulation.isRateBounded_ofPairwise _ _ _ _ _ _ zero_le_one
    (fun _ _ _ ↦ zero_le_one)
    (fun _ _ _ _ _ _ ↦ by rw [errataPairwiseRate2_def]; split_ifs <;> norm_num)

/-- Counterexample witnessing that at `cfg = fun _ ↦ false`, the true drift
`errataPairwisePop.drift (binaryState cfg) (0, true)` equals `1 / 2`, whereas the literal
swapped-subscript formula printed in `\eqref{eq:drift}` and `\eqref{eq:drift_apx}` of
`arXiv:2111.01594v1` evaluates to `0` (`README.md#formalization-notes`). -/
theorem errata_drift_counterexample :
    let cfg : Fin 2 → Bool := fun _ ↦ false
    let x := binaryState cfg
    let paperDriftFormula : ℝ :=
      (1 / (2 : ℝ)) * ∑ s' : Bool, ∑ k₁ : Fin 2, ∑ s₁ : Bool, ∑ s₁' : Bool,
        (errataPairwiseRate2 0 k₁ s' s₁' true s₁ * x (0, s') * x (k₁, s₁) -
          errataPairwiseRate2 0 k₁ true s₁ s' s₁' * x (0, true) * x (k₁, s₁'))
    errataPairwisePop.drift x (0, true) = 1 / 2 ∧
      paperDriftFormula = 0 ∧
      errataPairwisePop.drift x (0, true) ≠ paperDriftFormula := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [errataPairwisePop, HeterogeneousPopulation.ofPairwise_drift_apply]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, binaryState_apply, errataPairwiseRate2_def]
    norm_num
  · simp only [Fin.sum_univ_two, Fintype.sum_bool, binaryState_apply, errataPairwiseRate2_def]
    norm_num

/-- Counterexample witnessing that at `cfg = fun _ ↦ false`, the true off-diagonal covariance rate
`errataPairwisePop.covTensor (binaryState cfg) (0, true) (1, true)` equals `1 / 2`, whereas the
literal formula printed in Appendix B.2 (`draft.tex:1101`) of `arXiv:2111.01594v1` evaluates to
`-1 / 2` (`README.md#formalization-notes`). -/
theorem errata_covTensor_counterexample :
    let cfg : Fin 2 → Bool := fun _ ↦ false
    let x := binaryState cfg
    let paperCovFormula : ℝ :=
      (1 / (2 : ℝ)) * ∑ s' : Bool, ∑ s₁' : Bool,
        (errataPairwiseRate2 0 1 true true s' s₁' * x (0, true) * x (1, true) -
          errataPairwiseRate2 0 1 s' s₁' true true * x (0, s') * x (1, s₁'))
    errataPairwisePop.covTensor x (0, true) (1, true) = 1 / 2 ∧
      paperCovFormula = -1 / 2 ∧
      errataPairwisePop.covTensor x (0, true) (1, true) ≠ paperCovFormula := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [errataPairwisePop, HeterogeneousPopulation.ofPairwise_covTensor_ne _ _ _ _ _ _ _ _ _
      (by decide : (0 : Fin 2) ≠ 1)]
    rw [show (Finset.univ.erase true : Finset Bool) = {false} by decide]
    simp only [Finset.sum_singleton, binaryState_apply, errataPairwiseRate2_def]; norm_num
  · simp only [Fintype.sum_bool, binaryState_apply, errataPairwiseRate2_def]; norm_num

/-- Symmetric pairwise rates on $n = 2$ objects with binary state space `Bool` in which a pairwise
comparison on `(0, 1)` at `(false, false)` transitions object `1` to `true` while leaving object
`0` in state `false` (modeling a partner-only jump as in two-choice load balancing). -/
def errataPartnerJumpRate2 (k₁ k₂ : Fin 2) (s₁ s₂ s₁' s₂' : Bool) : ℝ :=
  if (k₁ = 0 ∧ k₂ = 1 ∧ s₁ = false ∧ s₂ = false ∧ s₁' = false ∧ s₂' = true) ∨
      (k₁ = 1 ∧ k₂ = 0 ∧ s₁ = false ∧ s₂ = false ∧ s₁' = true ∧ s₂' = false) then 1 else 0

/-- Definitional expansion of `errataPartnerJumpRate2`. -/
theorem errataPartnerJumpRate2_def (k₁ k₂ : Fin 2) (s₁ s₂ s₁' s₂' : Bool) :
    errataPartnerJumpRate2 k₁ k₂ s₁ s₂ s₁' s₂' =
      if (k₁ = 0 ∧ k₂ = 1 ∧ s₁ = false ∧ s₂ = false ∧ s₁' = false ∧ s₂' = true) ∨
          (k₁ = 1 ∧ k₂ = 0 ∧ s₁ = false ∧ s₂ = false ∧ s₁' = true ∧ s₂' = false) then 1 else 0 :=
  rfl

/-- Concrete 2-object `Bool` pairwise population model with partner-only transitions witnessing the
omitted `s' ≠ s` restriction in `draft.tex:1098` and `draft.tex:1112`. -/
def errataPartnerJumpPop : HeterogeneousPopulation 2 Bool 2 :=
  HeterogeneousPopulation.ofPairwise (fun _ _ _ ↦ 0) errataPartnerJumpRate2
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ by rw [errataPartnerJumpRate2_def]; split_ifs <;> norm_num)
    (fun k _ _ _ _ ↦ by fin_cases k <;> simp [errataPartnerJumpRate2_def])
    (fun _ _ s₁ s₂ ↦ by cases s₁ <;> cases s₂ <;> simp [errataPartnerJumpRate2_def])
    (fun k₁ k₂ s₁ s₂ s₁' s₂' ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> cases s₁ <;> cases s₂ <;> cases s₁' <;> cases s₂' <;>
        simp [errataPartnerJumpRate2_def])

/-- `errataPartnerJumpPop` satisfies the standing uniform rate bound `IsRateBounded 1`. -/
theorem isRateBounded_errataPartnerJumpPop : errataPartnerJumpPop.IsRateBounded 1 :=
  HeterogeneousPopulation.isRateBounded_ofPairwise _ _ _ _ _ _ zero_le_one
    (fun _ _ _ ↦ zero_le_one)
    (fun _ _ _ _ _ _ ↦ by rw [errataPartnerJumpRate2_def]; split_ifs <;> norm_num)

/-- Counterexample witnessing that at `cfg = fun _ ↦ false`, the true diagonal covariance rate
`errataPartnerJumpPop.covTensor (binaryState cfg) (0, false) (0, false)` is `0` (object `0` never
changes state), whereas omitting `s' ≠ s` in the pairwise sum of Appendix B.2 (`draft.tex:1098`)
of `arXiv:2111.01594v1` evaluates to `1` (`README.md#formalization-notes`). -/
theorem errata_covTensor_diag_partner_jump_counterexample :
    let cfg : Fin 2 → Bool := fun _ ↦ false
    let x := binaryState cfg
    let paperDiagCovFormula : ℝ :=
      (1 / (2 : ℝ)) * ∑ k₁ : Fin 2, ∑ s₁ : Bool, ∑ s₁' : Bool, ∑ s' : Bool,
        (errataPartnerJumpRate2 0 k₁ false s₁ s' s₁' * x (0, false) * x (k₁, s₁) +
          errataPartnerJumpRate2 0 k₁ s' s₁' false s₁ * x (0, s') * x (k₁, s₁'))
    errataPartnerJumpPop.covTensor x (0, false) (0, false) = 0 ∧
      paperDiagCovFormula = 1 ∧
      errataPartnerJumpPop.covTensor x (0, false) (0, false) ≠ paperDiagCovFormula := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [errataPartnerJumpPop, HeterogeneousPopulation.ofPairwise_covTensor_diag]
    rw [show (Finset.univ.erase false : Finset Bool) = {true} by decide]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, Finset.sum_singleton, binaryState_apply,
      errataPartnerJumpRate2_def]
    norm_num
  · simp only [Fin.sum_univ_two, Fintype.sum_bool, binaryState_apply, errataPartnerJumpRate2_def]
    norm_num

/-- Counterexample witnessing that at `cfg = fun _ ↦ false`, the true mixed second partial
derivative $\frac{\partial^2 f_{(0, \mathrm{false})}}{\partial x_{(1, \mathrm{false})}
\partial x_{(0, \mathrm{false})}}(x)$ of `errataPartnerJumpPop.drift` is `0`, whereas omitting
`s' ≠ s` in Appendix B.2 (`draft.tex:1112`) of `arXiv:2111.01594v1` evaluates to `-1 / 2`
(`README.md#formalization-notes`). -/
theorem errata_drift_hessian_partner_jump_counterexample :
    let cfg : Fin 2 → Bool := fun _ ↦ false
    let x := binaryState cfg
    let paperHessianFormula : ℝ :=
      -(1 / (2 : ℝ)) * ∑ s₁' : Bool, ∑ s' : Bool,
        errataPartnerJumpRate2 0 1 false false s' s₁'
    coordPartial (1, false)
        (coordPartial (0, false) (fun y ↦ errataPartnerJumpPop.drift y (0, false))) x = 0 ∧
      paperHessianFormula = -1 / 2 ∧
      coordPartial (1, false)
        (coordPartial (0, false) (fun y ↦ errataPartnerJumpPop.drift y (0, false))) x ≠
        paperHessianFormula := by
  refine eq_and_eq_and_ne ?_ ?_ (by norm_num)
  · rw [errataPartnerJumpPop,
      HeterogeneousPopulation.coordPartial2_ofPairwise_drift_self_other _ _ _ _ _ _ _ _ _
        (by decide : (1 : Fin 2) ≠ 0)]
    rw [show (Finset.univ.erase false : Finset Bool) = {true} by decide]
    simp only [Finset.sum_singleton, Fintype.sum_bool, errataPartnerJumpRate2_def]; norm_num
  · simp only [Fintype.sum_bool, errataPartnerJumpRate2_def]; norm_num

end Papers.arxiv_2111_01594
