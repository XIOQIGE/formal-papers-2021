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

public import Papers.arxiv_2111_01594.Model

/-!
# Heterogeneous Two-Choice Load Balancing Model

Formalization of the heterogeneous two-choice load balancing model with server-dependent service
rates $\mu_k$ and finite buffer capacity $b$ from Section 5.2 of Allmeier and Gast
(`arXiv:2111.01594v1`), under standard Lean axioms.

## Diagonal Self-Pair Arrivals vs. Mean-Field Queue-Tail Drift

In `HeterogeneousPopulation`, $d$-object interaction channels act on injective tuples
$\kappa : \mathrm{Fin}\,d \to \mathrm{Fin}\,n$. When an arriving job samples two servers
independently and uniformly from $\{1, \dots, n\}$:
* Distinct-server pairs ($k_1 \ne k_2$) form $d = 2$ channels (`twoChoiceRate2`), routing jobs to
  the shorter queue at rate $2\lambda$ and breaking ties at rate $\lambda$.
* Diagonal self-pairs ($k_1 = k_2 = k$, occurring at rate $\lambda n \cdot n^{-2} = \lambda / n$)
  form $d = 1$ unilateral transitions $s \to s + 1$ (`twoChoiceRate1`).

On any binary configuration `x = binaryState cfg`, indicator idempotence and orthogonality give
$x_{(k, s_1)} x_{(k, s_2)} = \delta_{s_1, s_2} x_{(k, s_1)}$, so the linear unilateral term
$(\lambda / n) x_{(k, s_1)}$ coincides identically with the $k_2 = k$ summand
$\frac{1}{n} \sum_{s_2} \lambda (\mathbf{1}_{\{s_1 \le s_2\}} + \mathbf{1}_{\{s_1 + 1 \le s_2\}})
x_{(k, s_1)} x_{(k, s_2)}$ inside `queueTailFrac`. Consequently, `twoChoicePop_drift_binaryState`
holds identically on every binary state (matching `draft.tex:805–812`). On general fractional
points $x \in \mathrm{simplexHull}$, `twoChoicePop_drift_eq` and
`abs_twoChoicePop_drift_sub_meanFieldDrift_le` isolate the diagonal self-pair discrepancy
`twoChoiceSelfDiagGap` and bound the difference between `(twoChoicePop ...).drift x` and
`twoChoiceMeanFieldDrift` by $2\lambda / n$.

## Main declarations

* `Papers.arxiv_2111_01594.twoChoiceRate1`, `Papers.arxiv_2111_01594.twoChoiceRate2`,
  `Papers.arxiv_2111_01594.twoChoicePop`, `Papers.arxiv_2111_01594.isRateBounded_twoChoicePop`:
  unilateral and pairwise transition rates, heterogeneous population model, and uniform rate bound.
* `Papers.arxiv_2111_01594.queueTailFrac`, `Papers.arxiv_2111_01594.twoChoiceMeanFieldDrift`,
  `Papers.arxiv_2111_01594.twoChoiceSelfDiagGap`,
  `Papers.arxiv_2111_01594.twoChoicePop_drift_eq`,
  `Papers.arxiv_2111_01594.twoChoicePop_drift_binaryState`,
  `Papers.arxiv_2111_01594.abs_twoChoicePop_drift_sub_meanFieldDrift_le`: queue-tail fractions,
  exact drift decomposition on arbitrary vectors, exact agreement on all binary configurations, and
  uniform $2\lambda / n$ comparison on `simplexHull`.
* `Papers.arxiv_2111_01594.twoChoicePop_heterogeneous_example`: concrete non-degenerate
  heterogeneous two-server model ($n = 2$, $b = 2$, $\mu_0 = 1 \ne 2 = \mu_1$) satisfying
  `IsRateBounded`.

## Source correspondence

* Section 5.2: `twoChoiceRate1`, `twoChoiceRate2`, `twoChoicePop`,
  `isRateBounded_twoChoicePop`, `queueTailFrac`, `twoChoiceMeanFieldDrift`, `twoChoicePop_drift_eq`,
  `twoChoicePop_drift_binaryState`, `abs_twoChoicePop_drift_sub_meanFieldDrift_le`,
  `twoChoicePop_heterogeneous_example`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_01594

open Set
open scoped BigOperators

/-! ### Pairwise Drift and Finite-Index Helpers -/

section LoadBalancingHelpers

variable {n : ℕ} {S : Type*}

private lemma lbm_sum_fin_one {α : Type*} [Fintype α] (F : (Fin 1 → α) → ℝ) :
    ∑ f : Fin 1 → α, F f = ∑ a : α, F (fun _ ↦ a) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) F (fun a ↦ F (fun _ ↦ a)) fun f ↦
    congrArg F (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

private lemma lbm_sum_fin_two {α : Type*} [Fintype α] (F : (Fin 2 → α) → ℝ) :
    ∑ f : Fin 2 → α, F f = ∑ a : α, ∑ b : α, F ![a, b] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv α) F (fun p ↦ F ![p.1, p.2]) fun f ↦ ?_
  congr 1; ext i; fin_cases i <;> rfl

private lemma ofPairwise_drift_apply [Fintype S] [DecidableEq S]
    (r₁ : Fin n → S → S → ℝ) (r₂ : Fin n → Fin n → S → S → S → S → ℝ)
    (hr₁_nn : ∀ k s s', 0 ≤ r₁ k s s') (hr₁_diag : ∀ k s, r₁ k s s = 0)
    (hr₂_nn : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (hr₂_dobj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
    (hr₂_dst : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
    (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂', r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (x : Fin n × S → ℝ) (k : Fin n) (s : S) :
    (HeterogeneousPopulation.ofPairwise r₁ r₂ hr₁_nn hr₁_diag hr₂_nn hr₂_dobj hr₂_dst
      hr₂_symm).drift x (k, s) =
      (∑ s₁ : S, ∑ s₁' : S,
        r₁ k s₁ s₁' * x (k, s₁) * (basisVec k s₁' (k, s) - basisVec k s₁ (k, s))) +
      (1 / (n : ℝ)) * ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S,
        r₂ k k₂ s₁ s₂ s₁' s₂' * x (k, s₁) * x (k₂, s₂) *
          (basisVec k s₁' (k, s) - basisVec k s₁ (k, s)) := by
  rw [HeterogeneousPopulation.drift_apply,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  congr 1
  · rw [lbm_sum_fin_one, Finset.sum_eq_single k (fun k₁ _ hk₁ ↦ ?_) (by simp)]
    · rw [lbm_sum_fin_one]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [lbm_sum_fin_one]; refine Finset.sum_congr rfl fun s₁' _ ↦ ?_
      rw [HeterogeneousPopulation.channelFlux_def, HeterogeneousPopulation.ofPairwise_rate_one,
        channelDisp_apply, Fin.prod_univ_one, Fin.sum_univ_one]
      simp
    · refine Finset.sum_eq_zero fun st _ ↦ Finset.sum_eq_zero fun st' _ ↦ ?_
      rw [channelDisp_apply, Fin.sum_univ_one, basisVec_apply, basisVec_apply]
      simp [hk₁.symm]
  · let term (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : S) : ℝ :=
      (1 / (2 * (n : ℝ))) * r₂ k₁ k₂ s₁ s₂ s₁' s₂' * (x (k₁, s₁) * x (k₂, s₂)) *
        (basisVec k₁ s₁' (k, s) - basisVec k₁ s₁ (k, s))
    have hexp : (∑ κ : Fin 2 → Fin n, ∑ st : Fin 2 → S, ∑ st' : Fin 2 → S,
        (HeterogeneousPopulation.ofPairwise r₁ r₂ hr₁_nn hr₁_diag hr₂_nn hr₂_dobj hr₂_dst
          hr₂_symm).channelFlux κ st st' x * channelDisp κ st st' (k, s)) =
        (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S,
          term k₁ k₂ s₁ s₂ s₁' s₂') +
        (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S,
          term k₂ k₁ s₂ s₁ s₂' s₁') := by
      rw [lbm_sum_fin_two]
      simp_rw [lbm_sum_fin_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
        Finset.sum_congr rfl fun s₁' _ ↦ Finset.sum_congr rfl fun s₂' _ ↦ ?_
      rw [HeterogeneousPopulation.channelFlux_def, HeterogeneousPopulation.ofPairwise_rate_two,
        channelDisp_apply, Fin.prod_univ_two, Fin.sum_univ_two]
      simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, term,
        hr₂_symm k₁ k₂ s₁ s₂ s₁' s₂']
      ring
    have hswap : (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S,
        term k₂ k₁ s₂ s₁ s₂' s₁') =
        ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S,
          term k₁ k₂ s₁ s₂ s₁' s₂' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_comm
    have hsingle : (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S,
        term k₁ k₂ s₁ s₂ s₁' s₂') =
        ∑ k₂ : Fin n, ∑ s₁ : S, ∑ s₂ : S, ∑ s₁' : S, ∑ s₂' : S, term k k₂ s₁ s₂ s₁' s₂' :=
      Finset.sum_eq_single k (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [term, hk₁.symm])
        (by simp)
    rw [hexp, hswap, hsingle]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring

private lemma lbm_sum_dite_pred {b : ℕ} (s : Fin (b + 1)) (F : Fin (b + 1) → ℝ) :
    (∑ u : Fin (b + 1), if u.val + 1 = s.val then F u else 0) =
      if hs0 : 1 ≤ s.val then F ⟨s.val - 1, by have := s.isLt; omega⟩ else 0 := by
  split_ifs with hs0
  · refine Finset.sum_eq_single_of_mem ⟨s.val - 1, by have := s.isLt; omega⟩ (Finset.mem_univ _)
      (fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hu) |>.trans ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
  · exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hs0

private lemma lbm_sum_dite_succ {b : ℕ} (s : Fin (b + 1)) (F : Fin (b + 1) → ℝ) :
    (∑ u : Fin (b + 1), if s.val + 1 = u.val then F u else 0) =
      if hsb : s.val < b then F ⟨s.val + 1, by omega⟩ else 0 := by
  split_ifs with hsb
  · refine Finset.sum_eq_single_of_mem ⟨s.val + 1, by omega⟩ (Finset.mem_univ _)
      (fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hu) |>.trans ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · exact Finset.sum_eq_zero fun u _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (by have := u.isLt; omega) hsb

end LoadBalancingHelpers

/-! ### Heterogeneous Two-Choice Load Balancing Model -/

section TwoChoiceLoadBalancing

variable {n b : ℕ}

/-- Unilateral rate parameter `r₁` of the heterogeneous two-choice load balancing model on
`Fin (b + 1)`: service completion $s \to s - 1$ at rate $\mu_k$ and diagonal self-pair arrival
$s \to s + 1$ ($s < b$) at rate $\lambda / n$ (Section 5.2). -/
def twoChoiceRate1 (mu : Fin n → ℝ) (lam : ℝ) (k : Fin n) (s s' : Fin (b + 1)) : ℝ :=
  if s'.val + 1 = s.val then mu k
  else if s'.val = s.val + 1 then lam / (n : ℝ)
  else 0

/-- Definitional expansion of `twoChoiceRate1`. -/
theorem twoChoiceRate1_def (mu : Fin n → ℝ) (lam : ℝ) (k : Fin n) (s s' : Fin (b + 1)) :
    twoChoiceRate1 mu lam k s s' =
      if s'.val + 1 = s.val then mu k
      else if s'.val = s.val + 1 then lam / (n : ℝ)
      else 0 := rfl

/-- Nonnegativity of `twoChoiceRate1` for $\mu_k \ge 0$ and $\lambda \ge 0$. -/
theorem twoChoiceRate1_nonneg {mu : Fin n → ℝ} (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : Fin n) (s s' : Fin (b + 1)) : 0 ≤ twoChoiceRate1 mu lam k s s' := by
  rw [twoChoiceRate1_def]
  split_ifs <;> [exact hmu k; exact div_nonneg hlam (Nat.cast_nonneg n); exact le_rfl]

/-- `twoChoiceRate1` vanishes on self-transitions $s \to s$. -/
theorem twoChoiceRate1_diag (mu : Fin n → ℝ) (lam : ℝ) (k : Fin n) (s : Fin (b + 1)) :
    twoChoiceRate1 mu lam k s s = 0 := by rw [twoChoiceRate1_def]; simp

/-- Pairwise interaction rate parameter `r₂` of the heterogeneous two-choice load balancing model
for distinct servers $k_1 \ne k_2$: jobs join the shorter queue at rate $2 \lambda$ and break ties
uniformly at rate $\lambda$ when buffers are not full (Section 5.2). -/
def twoChoiceRate2 (lam : ℝ) (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (b + 1)) : ℝ :=
  if k₁ = k₂ then 0
  else if s₁.val < s₂.val then
    if s₁'.val = s₁.val + 1 ∧ s₂' = s₂ then 2 * lam else 0
  else if s₂.val < s₁.val then
    if s₁' = s₁ ∧ s₂'.val = s₂.val + 1 then 2 * lam else 0
  else if (s₁'.val = s₁.val + 1 ∧ s₂' = s₂) ∨ (s₁' = s₁ ∧ s₂'.val = s₂.val + 1) then lam
  else 0

/-- Definitional expansion of `twoChoiceRate2`. -/
theorem twoChoiceRate2_def (lam : ℝ) (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (b + 1)) :
    twoChoiceRate2 lam k₁ k₂ s₁ s₂ s₁' s₂' =
      if k₁ = k₂ then 0
      else if s₁.val < s₂.val then
        if s₁'.val = s₁.val + 1 ∧ s₂' = s₂ then 2 * lam else 0
      else if s₂.val < s₁.val then
        if s₁' = s₁ ∧ s₂'.val = s₂.val + 1 then 2 * lam else 0
      else if (s₁'.val = s₁.val + 1 ∧ s₂' = s₂) ∨ (s₁' = s₁ ∧ s₂'.val = s₂.val + 1) then lam
      else 0 := rfl

/-- Nonnegativity of `twoChoiceRate2` for $\lambda \ge 0$. -/
theorem twoChoiceRate2_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (b + 1)) :
    0 ≤ twoChoiceRate2 lam k₁ k₂ s₁ s₂ s₁' s₂' := by
  rw [twoChoiceRate2_def]; split_ifs <;> linarith

/-- `twoChoiceRate2` vanishes when both slots refer to the same server `k`. -/
theorem twoChoiceRate2_diag_obj (lam : ℝ) (k : Fin n) (s₁ s₂ s₁' s₂' : Fin (b + 1)) :
    twoChoiceRate2 lam k k s₁ s₂ s₁' s₂' = 0 := by simp [twoChoiceRate2]

/-- `twoChoiceRate2` vanishes on state self-transitions `(s₁, s₂) → (s₁, s₂)`. -/
theorem twoChoiceRate2_diag_state (lam : ℝ) (k₁ k₂ : Fin n) (s₁ s₂ : Fin (b + 1)) :
    twoChoiceRate2 lam k₁ k₂ s₁ s₂ s₁ s₂ = 0 := by rw [twoChoiceRate2_def]; simp

/-- Pairwise permutation symmetry of `twoChoiceRate2`. -/
theorem twoChoiceRate2_symm (lam : ℝ) (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (b + 1)) :
    twoChoiceRate2 lam k₂ k₁ s₂ s₁ s₂' s₁' = twoChoiceRate2 lam k₁ k₂ s₁ s₂ s₁' s₂' := by
  rw [twoChoiceRate2_def, twoChoiceRate2_def]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · have hk' : k₂ ≠ k₁ := Ne.symm hk
    simp only [hk, hk', ↓reduceIte]
    by_cases h12 : s₁.val < s₂.val
    · have h21 : ¬ (s₂.val < s₁.val) := by omega
      simp [h12, h21, and_comm]
    · by_cases h21 : s₂.val < s₁.val
      · simp [h12, h21, and_comm]
      · simp only [h12, h21, ↓reduceIte]
        have heq : ((s₂'.val = s₂.val + 1 ∧ s₁' = s₁) ∨ (s₂' = s₂ ∧ s₁'.val = s₁.val + 1)) ↔
            ((s₁'.val = s₁.val + 1 ∧ s₂' = s₂) ∨ (s₁' = s₁ ∧ s₂'.val = s₂.val + 1)) := by
          tauto
        simp [heq]

/-- Heterogeneous pairwise population model ($d_{\max} = 2$) for the two-choice load balancing
algorithm with service rates `mu`, arrival rate `lam`, and buffer capacity `b` (Section 5.2). -/
def twoChoicePop (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k) (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) :
    HeterogeneousPopulation n (Fin (b + 1)) 2 :=
  HeterogeneousPopulation.ofPairwise
    (twoChoiceRate1 mu lam) (twoChoiceRate2 lam)
    (twoChoiceRate1_nonneg hmu hlam) (twoChoiceRate1_diag mu lam)
    (twoChoiceRate2_nonneg hlam) (twoChoiceRate2_diag_obj lam)
    (twoChoiceRate2_diag_state lam) (twoChoiceRate2_symm lam)

/-- Definitional expansion of `twoChoicePop`. -/
theorem twoChoicePop_def (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k) (lam : ℝ) (hlam : 0 ≤ lam)
    (b : ℕ) :
    twoChoicePop mu hmu lam hlam b =
      HeterogeneousPopulation.ofPairwise
        (twoChoiceRate1 mu lam) (twoChoiceRate2 lam)
        (twoChoiceRate1_nonneg hmu hlam) (twoChoiceRate1_diag mu lam)
        (twoChoiceRate2_nonneg hlam) (twoChoiceRate2_diag_obj lam)
        (twoChoiceRate2_diag_state lam) (twoChoiceRate2_symm lam) := rfl

@[simp] theorem twoChoicePop_rate_one (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (κ : Fin 1 → Fin n) (s s' : Fin 1 → Fin (b + 1)) :
    (twoChoicePop mu hmu lam hlam b).rate 1 κ s s' = twoChoiceRate1 mu lam (κ 0) (s 0) (s' 0) := by
  rw [twoChoicePop_def, HeterogeneousPopulation.ofPairwise_rate_one]

@[simp] theorem twoChoicePop_rate_two (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (κ : Fin 2 → Fin n) (s s' : Fin 2 → Fin (b + 1)) :
    (twoChoicePop mu hmu lam hlam b).rate 2 κ s s' =
      twoChoiceRate2 lam (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1) := by
  rw [twoChoicePop_def, HeterogeneousPopulation.ofPairwise_rate_two]

/-- Uniform rate bound `IsRateBounded (max muMax (2 * lam))` for `twoChoicePop` whenever
$\mu_k \le \mu_{\max}$ ($\mu_{\max} \ge 0$, Section 5.2). -/
theorem isRateBounded_twoChoicePop {mu : Fin n → ℝ} (hmu : ∀ k, 0 ≤ mu k)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ} (hmuMax : 0 ≤ muMax)
    (hmu_le : ∀ k, mu k ≤ muMax) :
    (twoChoicePop mu hmu lam hlam b).IsRateBounded (max muMax (2 * lam)) := by
  have hrBar : 0 ≤ max muMax (2 * lam) := le_trans hmuMax (le_max_left _ _)
  rw [twoChoicePop_def]
  refine HeterogeneousPopulation.isRateBounded_ofPairwise _ _ _ _ _ _ hrBar
    (fun k s s' ↦ ?_) (fun k₁ k₂ s₁ s₂ s₁' s₂' ↦ ?_)
  · have hn1 : 1 ≤ n := by have := k.isLt; omega
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [twoChoiceRate1_def]
    split_ifs
    · exact le_trans (hmu_le k) (le_max_left _ _)
    · have hdiv : lam / (n : ℝ) ≤ lam := div_le_self hlam hn_ge_one
      exact le_trans (by linarith) (le_max_right _ _)
    · exact hrBar
  · rw [twoChoiceRate2_def]
    split_ifs <;> first | exact hrBar | exact le_max_right _ _ |
      exact le_trans (by linarith) (le_max_right _ _)

/-- Fraction $g_m(x) = \frac{1}{n} \sum_{k=1}^n \sum_{s \ge m} x_{(k, s)}$ of servers with queue
length at least `m` (Section 5.2). -/
def queueTailFrac (x : Fin n × Fin (b + 1) → ℝ) (m : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1), if m ≤ s.val then x (k, s) else 0

/-- Definitional expansion of `queueTailFrac`. -/
theorem queueTailFrac_def (x : Fin n × Fin (b + 1) → ℝ) (m : ℕ) :
    queueTailFrac x m =
      (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1), if m ≤ s.val then x (k, s) else 0 := rfl

/-- Nonnegativity of `queueTailFrac` on coordinatewise nonnegative vectors. -/
theorem queueTailFrac_nonneg {x : Fin n × Fin (b + 1) → ℝ} (hx : ∀ p, 0 ≤ x p) (m : ℕ) :
    0 ≤ queueTailFrac x m := by
  rw [queueTailFrac_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun s _ ↦ ?_)
  split_ifs <;> [exact hx (k, s); exact le_rfl]

/-- Upper bound `queueTailFrac x m ≤ 1` for every `x ∈ simplexHull n (Fin (b + 1))`. -/
theorem queueTailFrac_le_one_of_mem_simplexHull {x : Fin n × Fin (b + 1) → ℝ}
    (hx : x ∈ simplexHull n (Fin (b + 1))) (m : ℕ) :
    queueTailFrac x m ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [queueTailFrac]
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [queueTailFrac_def]
    calc (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1), (if m ≤ s.val then x (k, s) else 0)
        ≤ (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1), x (k, s) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦ by
            split_ifs <;> [exact le_rfl; exact hx.1 k s]) (by positivity)
      _ = 1 := by simp [hx.2, hn_pos.ne']

/-- Mean-field drift expression
$\mu_k x_{(k, s+1)} - \lambda x_{(k, s)}(g_s(x) + g_{s+1}(x)) -
(\mu_k x_{(k, s)} - \lambda x_{(k, s-1)}(g_{s-1}(x) + g_s(x))) \mathbf{1}_{\{s \ge 1\}}$
in terms of `queueTailFrac x` (Section 5.2). -/
def twoChoiceMeanFieldDrift (mu : Fin n → ℝ) (lam : ℝ)
    (x : Fin n × Fin (b + 1) → ℝ) : Fin n × Fin (b + 1) → ℝ :=
  fun p ↦
    (if hsb : p.2.val < b then
      mu p.1 * x (p.1, ⟨p.2.val + 1, by omega⟩) -
        lam * x (p.1, p.2) * (queueTailFrac x p.2.val + queueTailFrac x (p.2.val + 1))
    else 0) -
    (if hs0 : 1 ≤ p.2.val then
      mu p.1 * x (p.1, p.2) -
        lam * x (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) *
          (queueTailFrac x (p.2.val - 1) + queueTailFrac x p.2.val)
    else 0)

/-- Definitional expansion of `twoChoiceMeanFieldDrift`. -/
theorem twoChoiceMeanFieldDrift_def (mu : Fin n → ℝ) (lam : ℝ)
    (x : Fin n × Fin (b + 1) → ℝ) :
    twoChoiceMeanFieldDrift mu lam x = fun p ↦
      (if hsb : p.2.val < b then
        mu p.1 * x (p.1, ⟨p.2.val + 1, by omega⟩) -
          lam * x (p.1, p.2) * (queueTailFrac x p.2.val + queueTailFrac x (p.2.val + 1))
      else 0) -
      (if hs0 : 1 ≤ p.2.val then
        mu p.1 * x (p.1, p.2) -
          lam * x (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) *
            (queueTailFrac x (p.2.val - 1) + queueTailFrac x p.2.val)
      else 0) := rfl

@[simp] theorem twoChoiceMeanFieldDrift_apply (mu : Fin n → ℝ) (lam : ℝ)
    (x : Fin n × Fin (b + 1) → ℝ) (k : Fin n) (s : Fin (b + 1)) :
    twoChoiceMeanFieldDrift mu lam x (k, s) =
      (if hsb : s.val < b then
        mu k * x (k, ⟨s.val + 1, by omega⟩) -
          lam * x (k, s) * (queueTailFrac x s.val + queueTailFrac x (s.val + 1))
      else 0) -
      (if hs0 : 1 ≤ s.val then
        mu k * x (k, s) -
          lam * x (k, ⟨s.val - 1, by have := s.isLt; omega⟩) *
            (queueTailFrac x (s.val - 1) + queueTailFrac x s.val)
      else 0) := rfl

/-- Diagonal self-pair arrival discrepancy
$x_{(k, u)} - \sum_{s_2} (\mathbf{1}_{\{u \le s_2\}} + \mathbf{1}_{\{u + 1 \le s_2\}})
x_{(k, u)} x_{(k, s_2)}$ between the linear $d = 1$ self-pair arrival in `twoChoiceRate1` and the
quadratic $k_2 = k$ summand inside `queueTailFrac` (Section 5.2). -/
def twoChoiceSelfDiagGap (x : Fin n × Fin (b + 1) → ℝ) (k : Fin n) (u : Fin (b + 1)) : ℝ :=
  x (k, u) -
    ∑ s₂ : Fin (b + 1),
      ((if u.val ≤ s₂.val then (1 : ℝ) else 0) +
        (if u.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, u) * x (k, s₂)

/-- Definitional expansion of `twoChoiceSelfDiagGap`. -/
theorem twoChoiceSelfDiagGap_def (x : Fin n × Fin (b + 1) → ℝ) (k : Fin n) (u : Fin (b + 1)) :
    twoChoiceSelfDiagGap x k u =
      x (k, u) -
        ∑ s₂ : Fin (b + 1),
          ((if u.val ≤ s₂.val then (1 : ℝ) else 0) +
            (if u.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, u) * x (k, s₂) := rfl

/-- On every binary configuration `binaryState cfg`, `twoChoiceSelfDiagGap` vanishes identically. -/
@[simp] theorem twoChoiceSelfDiagGap_binaryState (cfg : Fin n → Fin (b + 1)) (k : Fin n)
    (u : Fin (b + 1)) :
    twoChoiceSelfDiagGap (binaryState cfg) k u = 0 := by
  rw [twoChoiceSelfDiagGap_def]
  by_cases hcfg : cfg k = u
  · rw [Finset.sum_eq_single u (fun s₂ _ hs₂ ↦ by simp [hcfg, Ne.symm hs₂]) (by simp)]
    have hn2 : ¬ (u.val + 1 ≤ u.val) := by omega
    simp [hcfg, hn2]
  · simp [hcfg]

/-- On `simplexHull n (Fin (b + 1))`, `|twoChoiceSelfDiagGap x k u| ≤ 1`. -/
theorem abs_twoChoiceSelfDiagGap_le_one {x : Fin n × Fin (b + 1) → ℝ}
    (hx : x ∈ simplexHull n (Fin (b + 1))) (k : Fin n) (u : Fin (b + 1)) :
    |twoChoiceSelfDiagGap x k u| ≤ 1 := by
  let S : ℝ := ∑ s₂ : Fin (b + 1),
    ((if u.val ≤ s₂.val then (1 : ℝ) else 0) +
      (if u.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, s₂)
  have hfac : twoChoiceSelfDiagGap x k u = x (k, u) * (1 - S) := by
    rw [twoChoiceSelfDiagGap_def]
    have hsum : (∑ s₂ : Fin (b + 1),
        ((if u.val ≤ s₂.val then (1 : ℝ) else 0) +
          (if u.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, u) * x (k, s₂)) =
        x (k, u) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s₂ _ ↦ by ring
    rw [hsum]; ring
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun s₂ _ ↦
    mul_nonneg (by positivity) (hx.1 k s₂)
  have hS_le : S ≤ 2 := calc
    S ≤ ∑ s₂ : Fin (b + 1), 2 * x (k, s₂) := Finset.sum_le_sum fun s₂ _ ↦
        mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (hx.1 k s₂)
    _ = 2 := by rw [← Finset.mul_sum, hx.2 k, mul_one]
  rw [hfac, abs_mul, abs_of_nonneg (hx.1 k u)]
  have h1S : |1 - S| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [mem_simplexHull_le_one hx (k, u), abs_nonneg (1 - S)]

private lemma sum_down_disp (G : Fin (b + 1) → ℝ) (k : Fin n) (s : Fin (b + 1)) :
    (∑ s₁ : Fin (b + 1),
      if hs₁0 : 1 ≤ s₁.val then
        G s₁ * (basisVec k ⟨s₁.val - 1, by have := s₁.isLt; omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0) =
    (if hsb : s.val < b then G ⟨s.val + 1, by omega⟩ else 0) -
      (if 1 ≤ s.val then G s else 0) := by
  have hsplit : ∀ s₁ : Fin (b + 1),
      (if hs₁0 : 1 ≤ s₁.val then
        G s₁ * (basisVec k ⟨s₁.val - 1, by have := s₁.isLt; omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0) =
      (if s.val + 1 = s₁.val then G s₁ else 0) -
        (if s₁ = s then if 1 ≤ s.val then G s else 0 else 0) := fun s₁ ↦ by
    by_cases hs₁0 : 1 ≤ s₁.val
    · have h1 : (s = ⟨s₁.val - 1, by have := s₁.isLt; omega⟩) ↔ (s.val + 1 = s₁.val) := by
        rw [Fin.ext_iff]; dsimp; omega
      simp only [hs₁0, ↓reduceDIte, basisVec_apply, Prod.mk.injEq, true_and, h1]
      by_cases heq2 : s₁ = s
      · subst heq2; split_ifs <;> first | omega | ring1
      · simp only [heq2, Ne.symm heq2, ↓reduceIte]
        split_ifs <;> ring1
    · simp only [hs₁0, ↓reduceDIte]
      by_cases heq2 : s₁ = s
      · subst heq2; split_ifs <;> first | omega | ring1
      · simp only [heq2, ↓reduceIte]
        split_ifs <;> first | omega | ring1
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [lbm_sum_dite_succ]
  congr 1; simp

private lemma sum_up_disp (H : Fin (b + 1) → ℝ) (k : Fin n) (s : Fin (b + 1)) :
    (∑ s₁ : Fin (b + 1),
      if hs₁b : s₁.val < b then
        H s₁ * (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0) =
    (if hs0 : 1 ≤ s.val then H ⟨s.val - 1, by have := s.isLt; omega⟩ else 0) -
      (if s.val < b then H s else 0) := by
  have hsplit : ∀ s₁ : Fin (b + 1),
      (if hs₁b : s₁.val < b then
        H s₁ * (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0) =
      (if s₁.val + 1 = s.val then H s₁ else 0) -
        (if s₁ = s then if s.val < b then H s else 0 else 0) := fun s₁ ↦ by
    by_cases hs₁b : s₁.val < b
    · have h1 : (s = ⟨s₁.val + 1, by omega⟩) ↔ (s₁.val + 1 = s.val) := by
        rw [Fin.ext_iff]; dsimp; omega
      simp only [hs₁b, ↓reduceDIte, basisVec_apply, Prod.mk.injEq, true_and, h1]
      by_cases heq2 : s₁ = s
      · subst heq2; split_ifs <;> first | omega | ring1
      · simp only [heq2, Ne.symm heq2, ↓reduceIte]
        split_ifs <;> ring1
    · simp only [hs₁b, ↓reduceDIte]
      by_cases heq2 : s₁ = s
      · subst heq2; split_ifs <;> first | (have := s₁.isLt; omega) | ring1
      · simp only [heq2, ↓reduceIte]
        split_ifs <;> first | (have := s.isLt; omega) | ring1
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [lbm_sum_dite_pred]
  congr 1; simp

/-- Exact polynomial decomposition of `(twoChoicePop mu hmu lam hlam b).drift x (k, s)` on any
vector $x \in \mathbb{R}^{n \times (b + 1)}$ into `twoChoiceMeanFieldDrift` plus the $O(1/n)$
diagonal self-pair discrepancy `twoChoiceSelfDiagGap` (Section 5.2). -/
theorem twoChoicePop_drift_eq (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (x : Fin n × Fin (b + 1) → ℝ)
    (k : Fin n) (s : Fin (b + 1)) :
    (twoChoicePop mu hmu lam hlam b).drift x (k, s) =
      twoChoiceMeanFieldDrift mu lam x (k, s) +
        (lam / (n : ℝ)) *
          ((if hs0 : 1 ≤ s.val then
              twoChoiceSelfDiagGap x k ⟨s.val - 1, by have := s.isLt; omega⟩
            else 0) -
            (if s.val < b then twoChoiceSelfDiagGap x k s else 0)) := by
  rw [twoChoicePop_def, ofPairwise_drift_apply]
  have hr2_sum : ∀ (k₂ : Fin n) (s₁ s₂ : Fin (b + 1)),
      (∑ s₁' : Fin (b + 1), ∑ s₂' : Fin (b + 1),
        twoChoiceRate2 lam k k₂ s₁ s₂ s₁' s₂' * x (k, s₁) * x (k₂, s₂) *
          (basisVec k s₁' (k, s) - basisVec k s₁ (k, s))) =
      if hs₁b : s₁.val < b then
        (if k = k₂ then 0
        else lam * ((if s₁.val ≤ s₂.val then 1 else 0) +
          (if s₁.val + 1 ≤ s₂.val then 1 else 0))) *
          x (k, s₁) * x (k₂, s₂) *
          (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0 := fun k₂ s₁ s₂ ↦ by
    by_cases hk₂ : k = k₂
    · subst hk₂; simp [twoChoiceRate2_diag_obj]
    · by_cases hs₁b : s₁.val < b
      · simp only [hs₁b, ↓reduceDIte, hk₂, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨s₁.val + 1, by omega⟩ (fun s₁' _ hs₁' ↦ ?_) (by simp)]
        · rw [Finset.sum_eq_single s₂ (fun s₂' _ hs₂' ↦ ?_) (by simp)]
          · rw [twoChoiceRate2_def]
            simp only [hk₂, ↓reduceIte]
            by_cases h12 : s₁.val < s₂.val
            · have hle1 : s₁.val ≤ s₂.val := by omega
              have hle2 : s₁.val + 1 ≤ s₂.val := by omega
              simp only [h12, hle1, hle2, and_self, ↓reduceIte]; ring
            · by_cases h21 : s₂.val < s₁.val
              · have hn1 : ¬ (s₁.val ≤ s₂.val) := by omega
                have hn2 : ¬ (s₁.val + 1 ≤ s₂.val) := by omega
                have hne_s₁ : (⟨s₁.val + 1, by omega⟩ : Fin (b + 1)) ≠ s₁ :=
                  Fin.ne_of_val_ne (by dsimp; omega)
                simp only [h12, h21, hn1, hn2, hne_s₁, false_and, ↓reduceIte]; ring
              · have hs_eq : s₁ = s₂ := Fin.ext (by omega)
                subst hs_eq
                have hn2 : ¬ (s₁.val + 1 ≤ s₁.val) := by omega
                simp only [lt_irrefl, le_refl, hn2, and_self, true_or, ↓reduceIte]; ring
          · have hne_s₁ : (⟨s₁.val + 1, by omega⟩ : Fin (b + 1)) ≠ s₁ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            rw [twoChoiceRate2_def]; simp [hk₂, hs₂', hne_s₁]
        · refine Finset.sum_eq_zero fun s₂' _ ↦ ?_
          by_cases hsame : s₁' = s₁
          · subst hsame; simp
          · have hval_ne : s₁'.val ≠ s₁.val + 1 := fun hv ↦ hs₁' (Fin.ext hv)
            rw [twoChoiceRate2_def]; simp [hk₂, hsame, hval_ne]
      · simp only [hs₁b, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s₁' _ ↦ Finset.sum_eq_zero fun s₂' _ ↦ ?_
        by_cases hsame : s₁' = s₁
        · subst hsame; simp
        · have hval_ne : s₁'.val ≠ s₁.val + 1 := by have := s₁'.isLt; omega
          rw [twoChoiceRate2_def]; simp [hk₂, hsame, hval_ne]
  simp_rw [hr2_sum]
  have hr1_sum : ∀ s₁ : Fin (b + 1),
      (∑ s₁' : Fin (b + 1),
        twoChoiceRate1 mu lam k s₁ s₁' * x (k, s₁) *
          (basisVec k s₁' (k, s) - basisVec k s₁ (k, s))) =
      (if hs₁0 : 1 ≤ s₁.val then
        mu k * x (k, s₁) *
          (basisVec k ⟨s₁.val - 1, by have := s₁.isLt; omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0) +
      (if hs₁b : s₁.val < b then
        (lam / (n : ℝ)) * x (k, s₁) *
          (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
      else 0) := fun s₁ ↦ by
    have hsplit : ∀ s₁' : Fin (b + 1),
        twoChoiceRate1 mu lam k s₁ s₁' * x (k, s₁) *
          (basisVec k s₁' (k, s) - basisVec k s₁ (k, s)) =
        (if s₁'.val + 1 = s₁.val then
          mu k * x (k, s₁) * (basisVec k s₁' (k, s) - basisVec k s₁ (k, s)) else 0) +
        (if s₁.val + 1 = s₁'.val then
          (lam / (n : ℝ)) * x (k, s₁) *
            (basisVec k s₁' (k, s) - basisVec k s₁ (k, s)) else 0) := fun s₁' ↦ by
      rw [twoChoiceRate1_def]
      split_ifs <;> first | omega | ring1
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [lbm_sum_dite_pred, lbm_sum_dite_succ]
  simp_rw [hr1_sum, Finset.sum_add_distrib]
  have harr_combine :
      (∑ s₁ : Fin (b + 1),
        if hs₁b : s₁.val < b then
          (lam / (n : ℝ)) * x (k, s₁) *
            (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
        else 0) +
      (1 / (n : ℝ)) * ∑ k₂ : Fin n, ∑ s₁ : Fin (b + 1), ∑ s₂ : Fin (b + 1),
        (if hs₁b : s₁.val < b then
          (if k = k₂ then 0
          else lam * ((if s₁.val ≤ s₂.val then 1 else 0) +
            (if s₁.val + 1 ≤ s₂.val then 1 else 0))) *
            x (k, s₁) * x (k₂, s₂) *
            (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
        else 0) =
      ∑ s₁ : Fin (b + 1),
        if hs₁b : s₁.val < b then
          (lam * x (k, s₁) * (queueTailFrac x s₁.val + queueTailFrac x (s₁.val + 1)) +
            (lam / (n : ℝ)) * twoChoiceSelfDiagGap x k s₁) *
            (basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s))
        else 0 := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    by_cases hs₁b : s₁.val < b
    · simp only [hs₁b, ↓reduceDIte]
      set disp := basisVec k ⟨s₁.val + 1, by omega⟩ (k, s) - basisVec k s₁ (k, s)
      let F (k₂ : Fin n) : ℝ := ∑ s₂ : Fin (b + 1),
        lam * ((if s₁.val ≤ s₂.val then (1 : ℝ) else 0) +
          (if s₁.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, s₁) * x (k₂, s₂)
      have hpull : ∀ k₂ : Fin n,
          (∑ s₂ : Fin (b + 1),
            (if k = k₂ then 0
            else lam * ((if s₁.val ≤ s₂.val then (1 : ℝ) else 0) +
              (if s₁.val + 1 ≤ s₂.val then (1 : ℝ) else 0))) *
              x (k, s₁) * x (k₂, s₂) * disp) =
          (if k = k₂ then 0 else F k₂) * disp := fun k₂ ↦ by
        by_cases hk₂ : k = k₂
        · subst hk₂; simp
        · simp only [hk₂, ↓reduceIte, F, Finset.sum_mul]
      simp_rw [hpull, ← Finset.sum_mul]
      have herase : (∑ k₂ : Fin n, if k = k₂ then 0 else F k₂) =
          (∑ k₂ : Fin n, F k₂) - F k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ F (Finset.mem_univ k)]
        simp only [↓reduceIte, zero_add, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k₂ hk₂ ↦ by simp [(Finset.ne_of_mem_erase hk₂).symm]
      have hF_full : (1 / (n : ℝ)) * (∑ k₂ : Fin n, F k₂) =
          lam * x (k, s₁) * (queueTailFrac x s₁.val + queueTailFrac x (s₁.val + 1)) := by
        rw [queueTailFrac_def, queueTailFrac_def]
        have hfac : ∀ k₂ : Fin n,
            F k₂ = lam * x (k, s₁) *
              ((∑ s₂ : Fin (b + 1), if s₁.val ≤ s₂.val then x (k₂, s₂) else 0) +
                ∑ s₂ : Fin (b + 1), if s₁.val + 1 ≤ s₂.val then x (k₂, s₂) else 0) := fun k₂ ↦ by
          dsimp only [F]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s₂ _ ↦ by split_ifs <;> ring
        simp_rw [hfac, ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
      have hF_diag : (lam / (n : ℝ)) * x (k, s₁) - (1 / (n : ℝ)) * F k =
          (lam / (n : ℝ)) * twoChoiceSelfDiagGap x k s₁ := by
        rw [twoChoiceSelfDiagGap_def]
        dsimp only [F]
        have hlam_pull : (∑ s₂ : Fin (b + 1),
            lam * ((if s₁.val ≤ s₂.val then (1 : ℝ) else 0) +
              (if s₁.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, s₁) * x (k, s₂)) =
            lam * ∑ s₂ : Fin (b + 1),
              ((if s₁.val ≤ s₂.val then (1 : ℝ) else 0) +
                (if s₁.val + 1 ≤ s₂.val then (1 : ℝ) else 0)) * x (k, s₁) * x (k, s₂) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s₂ _ ↦ by ring
        rw [hlam_pull]; ring
      rw [herase]
      calc (lam / (n : ℝ)) * x (k, s₁) * disp + (1 / (n : ℝ)) * (((∑ k₂, F k₂) - F k) * disp)
          = ((1 / (n : ℝ)) * (∑ k₂, F k₂) +
              ((lam / (n : ℝ)) * x (k, s₁) - (1 / (n : ℝ)) * F k)) * disp := by ring
        _ = (lam * x (k, s₁) * (queueTailFrac x s₁.val + queueTailFrac x (s₁.val + 1)) +
              (lam / (n : ℝ)) * twoChoiceSelfDiagGap x k s₁) * disp := by
            rw [hF_full, hF_diag]
    · simp [hs₁b]
  rw [add_assoc, harr_combine,
    sum_down_disp (fun u ↦ mu k * x (k, u)) k s,
    sum_up_disp (fun u ↦
      lam * x (k, u) * (queueTailFrac x u.val + queueTailFrac x (u.val + 1)) +
        (lam / (n : ℝ)) * twoChoiceSelfDiagGap x k u) k s,
    twoChoiceMeanFieldDrift_apply]
  by_cases hs0 : 1 ≤ s.val
  · have hpred_add : s.val - 1 + 1 = s.val := by omega
    simp only [hs0, ↓reduceDIte, ↓reduceIte, hpred_add]
    split_ifs <;> ring
  · simp only [hs0, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> ring

/-- Exact drift formula for the heterogeneous two-choice load balancing model on every binary
configuration `binaryState cfg` in terms of `queueTailFrac` (Section 5.2). -/
theorem twoChoicePop_drift_binaryState (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (cfg : Fin n → Fin (b + 1))
    (k : Fin n) (s : Fin (b + 1)) :
    (twoChoicePop mu hmu lam hlam b).drift (binaryState cfg) (k, s) =
      (if hsb : s.val < b then
        mu k * binaryState cfg (k, ⟨s.val + 1, by omega⟩) -
          lam * binaryState cfg (k, s) *
            (queueTailFrac (binaryState cfg) s.val +
              queueTailFrac (binaryState cfg) (s.val + 1))
      else 0) -
      (if hs0 : 1 ≤ s.val then
        mu k * binaryState cfg (k, s) -
          lam * binaryState cfg (k, ⟨s.val - 1, by omega⟩) *
            (queueTailFrac (binaryState cfg) (s.val - 1) +
              queueTailFrac (binaryState cfg) s.val)
      else 0) := by
  rw [twoChoicePop_drift_eq, twoChoiceMeanFieldDrift_apply]
  simp

/-- Uniform $O(1/n)$ bound comparing `(twoChoicePop mu hmu lam hlam b).drift x` with
`twoChoiceMeanFieldDrift mu lam x` across all fractional state vectors
$x \in \mathrm{simplexHull}(n, \mathrm{Fin}(b + 1))$ (Section 5.2). -/
theorem abs_twoChoicePop_drift_sub_meanFieldDrift_le {mu : Fin n → ℝ} (hmu : ∀ k, 0 ≤ mu k)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {x : Fin n × Fin (b + 1) → ℝ}
    (hx : x ∈ simplexHull n (Fin (b + 1))) (k : Fin n) (s : Fin (b + 1)) :
    |(twoChoicePop mu hmu lam hlam b).drift x (k, s) - twoChoiceMeanFieldDrift mu lam x (k, s)| ≤
      2 * (lam / (n : ℝ)) := by
  have hdiff : (twoChoicePop mu hmu lam hlam b).drift x (k, s) -
      twoChoiceMeanFieldDrift mu lam x (k, s) =
      (lam / (n : ℝ)) *
        ((if hs0 : 1 ≤ s.val then
            twoChoiceSelfDiagGap x k ⟨s.val - 1, by have := s.isLt; omega⟩
          else 0) -
          (if s.val < b then twoChoiceSelfDiagGap x k s else 0)) := by
    rw [twoChoicePop_drift_eq]; ring
  have h1 : |if hs0 : 1 ≤ s.val then
      twoChoiceSelfDiagGap x k ⟨s.val - 1, by have := s.isLt; omega⟩ else 0| ≤ 1 := by
    split_ifs
    · exact abs_twoChoiceSelfDiagGap_le_one hx k _
    · norm_num
  have h2 : |if s.val < b then twoChoiceSelfDiagGap x k s else 0| ≤ 1 := by
    split_ifs
    · exact abs_twoChoiceSelfDiagGap_le_one hx k s
    · norm_num
  have hcoef : 0 ≤ lam / (n : ℝ) := div_nonneg hlam (Nat.cast_nonneg n)
  rw [hdiff, abs_mul, abs_of_nonneg hcoef]
  calc (lam / (n : ℝ)) *
      |(if hs0 : 1 ≤ s.val then
          twoChoiceSelfDiagGap x k ⟨s.val - 1, by have := s.isLt; omega⟩ else 0) -
        (if s.val < b then twoChoiceSelfDiagGap x k s else 0)|
      ≤ (lam / (n : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left
          (le_trans (abs_sub _ _) (by linarith)) hcoef
    _ = 2 * (lam / (n : ℝ)) := by ring

/-- Concrete non-degenerate heterogeneous two-choice load balancing system ($n = 2$ servers,
buffer capacity $b = 2 \ge 1$, distinct service rates $\mu_0 = 1 \ne 2 = \mu_1$, and arrival rate
$\lambda = 1$) verifying `IsRateBounded 2` and non-trivial shorter-queue routing (Section 5.2). -/
theorem twoChoicePop_heterogeneous_example :
    let mu : Fin 2 → ℝ := ![1, 2]
    ∃ hmu : ∀ k, 0 ≤ mu k,
      mu 0 ≠ mu 1 ∧
        (twoChoicePop mu hmu 1 zero_le_one 2).IsRateBounded 2 ∧
        (twoChoicePop mu hmu 1 zero_le_one 2).rate 2 ![0, 1] ![0, 1] ![1, 1] = 2 := by
  intro mu
  have hmu : ∀ k, 0 ≤ mu k := fun k ↦ by fin_cases k <;> norm_num [mu]
  have hmu_le : ∀ k, mu k ≤ 2 := fun k ↦ by fin_cases k <;> norm_num [mu]
  refine ⟨hmu, by norm_num [mu], ?_, ?_⟩
  · have hrb := isRateBounded_twoChoicePop hmu zero_le_one 2 (by norm_num : (0 : ℝ) ≤ 2) hmu_le
    simpa using hrb
  · rw [twoChoicePop_rate_two, twoChoiceRate2_def]
    norm_num

end TwoChoiceLoadBalancing

end Papers.arxiv_2111_01594
