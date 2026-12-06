module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond J. Higham, Henry-Louis de
   Kergorlay, "Mean Field Analysis of Hypergraph Contagion Models", arXiv:2108.05451,
   https://arxiv.org/abs/2108.05451. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05451.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bernoulli Inclusion-Exclusion, Partial Derivatives, and Abel-Summation Bounds

Exact algebraic and differential identities for the independent-Bernoulli subset probability
polynomial `psi` on hyperedges:

- `lemma_bernoulli_sum`: exact inclusion-exclusion expansion of `psi h l p` in elementary
  symmetric subset products `∑ J ∈ h.powersetCard k, ∏ j ∈ J, p j` with binomial weights
  `(-1)^(k - l) * Nat.choose k l`.
- `psiPartialDeriv`, `hasDerivAt_psi_update`, `hasDerivAt_psi_coord`: exact coordinatewise
  partial derivative of `psi h l p` with respect to `p j₀`.
- `forwardDiffCoeff`, `sum_f_mul_psiPartialDeriv_eq_abel`, `lemma_rewrite_sum_partials`:
  exact Abel summation and alternating forward-difference polynomial expansion for weighted
  sums of partial derivatives `∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p`.
- `sum_f_mul_psiPartialDeriv_le`, `sum_f_mul_psiPartialDeriv_nonneg`, and
  `sum_f_mul_psi_le_one_mul_sum`: concavity and monotonicity bounds on the unit hypercube.

All proofs use standard Lean axioms only, and all declarations live strictly in
`namespace Papers.arxiv_2108_05451`.
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2108_05451

section InclusionExclusion

variable {V : Type*}

private lemma prod_one_sub_eq_sum_powerset (s : Finset V) (p : V → ℝ) :
    ∏ j ∈ s, (1 - p j) = ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ j ∈ T, p j := by
  classical
  have hrew : (∏ j ∈ s, (1 - p j)) = ∏ j ∈ s, ((-p j) + (1 : ℝ)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hrew, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hones : ∏ _j ∈ s \ T, (1 : ℝ) = 1 := Finset.prod_const_one
  rw [hones, mul_one, Finset.prod_neg]

private lemma powerset_eq_biUnion_powersetCard [DecidableEq V] (h : Finset V) :
    h.powerset = (Finset.range (h.card + 1)).biUnion h.powersetCard := by
  ext K
  simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  exact ⟨fun hK ↦ ⟨K.card, Nat.lt_succ_of_le (Finset.card_le_card hK), hK, rfl⟩,
    fun ⟨_, _, hK, _⟩ ↦ hK⟩

/-- Inclusion-exclusion expansion of the independent-Bernoulli subset probability `psi` in
terms of elementary symmetric subset products over `h`. Holds for all `l : ℕ`, including
`l = 0` and `h.card < l`. -/
theorem lemma_bernoulli_sum [DecidableEq V] (h : Finset V) (l : ℕ) (p : V → ℝ) :
    psi h l p =
      ∑ k ∈ Finset.Icc l h.card,
        (-1 : ℝ) ^ (k - l) * ((Nat.choose k l : ℕ) : ℝ) *
          ∑ J ∈ h.powersetCard k, ∏ j ∈ J, p j := by
  have hlhs :
      psi h l p =
        ∑ J ∈ h.powersetCard l, ∑ T ∈ (h \ J).powerset,
          (-1 : ℝ) ^ T.card * ∏ j ∈ J ∪ T, p j := by
    rw [psi_def]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [prod_one_sub_eq_sum_powerset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hdisj : Disjoint J T :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT)
    rw [Finset.prod_union hdisj]
    ring
  have hmid :
      (∑ J ∈ h.powersetCard l, ∑ T ∈ (h \ J).powerset,
        (-1 : ℝ) ^ T.card * ∏ j ∈ J ∪ T, p j) =
      ∑ K ∈ h.powerset, ∑ _J ∈ K.powersetCard l,
        (-1 : ℝ) ^ (K.card - l) * ∏ j ∈ K, p j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨J, T⟩ hx
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hx
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨Finset.union_subset hx.1.1 (hx.2.trans Finset.sdiff_subset),
        Finset.subset_union_left, hx.1.2⟩
    · rintro ⟨J₁, T₁⟩ hx₁ ⟨J₂, T₂⟩ hx₂ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      rcases hEq with ⟨hU, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_powerset] at hx₁ hx₂
      have hd₁ : Disjoint J₁ T₁ := Finset.disjoint_sdiff.mono_right hx₁.2
      have hd₂ : Disjoint J₁ T₂ := Finset.disjoint_sdiff.mono_right hx₂.2
      have hT : T₁ = T₂ := by
        calc T₁ = (J₁ ∪ T₁) \ J₁ := (Finset.union_sdiff_cancel_left hd₁).symm
          _ = (J₁ ∪ T₂) \ J₁ := by rw [hU]
          _ = T₂ := Finset.union_sdiff_cancel_left hd₂
      subst hT
      rfl
    · rintro ⟨K, J⟩ hy
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powersetCard] at hy
      refine ⟨⟨J, K \ J⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
        exact ⟨⟨hy.2.1.trans hy.1, hy.2.2⟩, Finset.sdiff_subset_sdiff hy.1 (Subset.refl J)⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
        exact Finset.union_sdiff_of_subset hy.2.1
    · rintro ⟨J, T⟩ hx
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hx
      have hdisj : Disjoint J T := Finset.disjoint_sdiff.mono_right hx.2
      have hcard : (J ∪ T).card - l = T.card := by
        rw [Finset.card_union_of_disjoint hdisj, hx.1.2, Nat.add_sub_cancel_left]
      rw [hcard]
  have hrhs :
      (∑ K ∈ h.powerset, ∑ _J ∈ K.powersetCard l,
        (-1 : ℝ) ^ (K.card - l) * ∏ j ∈ K, p j) =
      ∑ k ∈ Finset.Icc l h.card,
        (-1 : ℝ) ^ (k - l) * ((Nat.choose k l : ℕ) : ℝ) *
          ∑ K ∈ h.powersetCard k, ∏ j ∈ K, p j := by
    have hinner :
        (∑ K ∈ h.powerset, ∑ _J ∈ K.powersetCard l,
          (-1 : ℝ) ^ (K.card - l) * ∏ j ∈ K, p j) =
        ∑ K ∈ h.powerset,
          (-1 : ℝ) ^ (K.card - l) * ((Nat.choose K.card l : ℕ) : ℝ) * ∏ j ∈ K, p j := by
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    rw [hinner, powerset_eq_biUnion_powersetCard, Finset.sum_biUnion]
    · have hpart :
          (∑ k ∈ Finset.range (h.card + 1),
            ∑ K ∈ h.powersetCard k,
              (-1 : ℝ) ^ (K.card - l) * ((Nat.choose K.card l : ℕ) : ℝ) * ∏ j ∈ K, p j) =
          ∑ k ∈ Finset.range (h.card + 1),
            (-1 : ℝ) ^ (k - l) * ((Nat.choose k l : ℕ) : ℝ) *
              ∑ K ∈ h.powersetCard k, ∏ j ∈ K, p j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        rw [(Finset.mem_powersetCard.mp hK).2]
      rw [hpart]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc] at hnot
        have hlt : k < l := by omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun K ha hb ↦ hab <|
        (Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2
  exact hlhs.trans (hmid.trans hrhs)

end InclusionExclusion

section PartialDerivatives

variable {V : Type*}

/-- Updating `p` at a vertex `j₀ ∉ h` leaves `psi h l p` unchanged. -/
theorem psi_update_of_notMem [DecidableEq V] {h : Finset V} {j₀ : V} (hj₀ : j₀ ∉ h) (l : ℕ)
    (p : V → ℝ) (t : ℝ) :
    psi h l (Function.update p j₀ t) = psi h l p := by
  rw [psi_def, psi_def]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hsub : J ⊆ h := (Finset.mem_powersetCard.mp hJ).1
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hsub hj)
    exact Function.update_of_ne hne t p
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ (Finset.mem_sdiff.mp hj).1)
    rw [Function.update_of_ne hne]

/-- Updating `p` at a vertex `j₀ ∈ h` yields an affine function of the updated coordinate `t`. -/
theorem psi_update_of_mem [DecidableEq V] {h : Finset V} {j₀ : V} (hj₀ : j₀ ∈ h) (l : ℕ)
    (p : V → ℝ) (t : ℝ) :
    psi h l (Function.update p j₀ t) =
      (1 - t) * psi (h.erase j₀) l p +
        if l = 0 then 0 else t * psi (h.erase j₀) (l - 1) p := by
  have hnot : j₀ ∉ h.erase j₀ := Finset.notMem_erase j₀ h
  conv_lhs => rw [← Finset.insert_erase hj₀]
  rw [psi_insert hnot l (Function.update p j₀ t), Function.update_self,
    psi_update_of_notMem hnot l p t]
  by_cases hl : l = 0
  · simp [hl]
  · simp [hl, psi_update_of_notMem hnot (l - 1) p t]

/-- Exact partial derivative `∂ Ψ(h, l)(p) / ∂ p_{j₀}` of the independent-Bernoulli subset
probability polynomial `psi`. -/
def psiPartialDeriv [DecidableEq V] (h : Finset V) (l : ℕ) (j₀ : V) (p : V → ℝ) : ℝ :=
  incidenceEntry j₀ h *
    ((if l = 0 then 0 else psi (h.erase j₀) (l - 1) p) - psi (h.erase j₀) l p)

theorem psiPartialDeriv_def [DecidableEq V] (h : Finset V) (l : ℕ) (j₀ : V) (p : V → ℝ) :
    psiPartialDeriv h l j₀ p =
      incidenceEntry j₀ h *
        ((if l = 0 then 0 else psi (h.erase j₀) (l - 1) p) - psi (h.erase j₀) l p) := by
  rfl

@[simp]
theorem psiPartialDeriv_of_notMem [DecidableEq V] {h : Finset V} {j₀ : V} (hj₀ : j₀ ∉ h)
    (l : ℕ) (p : V → ℝ) :
    psiPartialDeriv h l j₀ p = 0 := by
  rw [psiPartialDeriv_def, incidenceEntry_of_notMem hj₀, zero_mul]

@[simp]
theorem psiPartialDeriv_of_mem [DecidableEq V] {h : Finset V} {j₀ : V} (hj₀ : j₀ ∈ h)
    (l : ℕ) (p : V → ℝ) :
    psiPartialDeriv h l j₀ p =
      (if l = 0 then 0 else psi (h.erase j₀) (l - 1) p) - psi (h.erase j₀) l p := by
  rw [psiPartialDeriv_def, incidenceEntry_of_mem hj₀, one_mul]

theorem psiPartialDeriv_eq_zero_of_lt [DecidableEq V] {h : Finset V} {l : ℕ} (hl : h.card < l)
    (j₀ : V) (p : V → ℝ) :
    psiPartialDeriv h l j₀ p = 0 := by
  by_cases hj₀ : j₀ ∈ h
  · have hl0 : l ≠ 0 := by omega
    have hcard : (h.erase j₀).card + 1 = h.card := Finset.card_erase_add_one hj₀
    have hlt1 : (h.erase j₀).card < l - 1 := by omega
    have hlt2 : (h.erase j₀).card < l := by omega
    rw [psiPartialDeriv_of_mem hj₀, ite_eq_right_iff.mpr fun h0 ↦ (hl0 h0).elim,
      psi_eq_zero_of_lt hlt1, psi_eq_zero_of_lt hlt2, sub_self]
  · exact psiPartialDeriv_of_notMem hj₀ l p

@[simp]
theorem psiPartialDeriv_zero_zero_vec [DecidableEq V] (h : Finset V) (j₀ : V) :
    psiPartialDeriv h 0 j₀ (fun _ ↦ 0) = -incidenceEntry j₀ h := by
  rw [psiPartialDeriv_def]
  simp

theorem psiPartialDeriv_zero_vec [DecidableEq V] (h : Finset V) {l : ℕ} (hl : 1 ≤ l) (j₀ : V) :
    psiPartialDeriv h l j₀ (fun _ ↦ 0) = incidenceEntry j₀ h * if l = 1 then 1 else 0 := by
  have hl0 : l ≠ 0 := by omega
  rw [psiPartialDeriv_def, ite_eq_right_iff.mpr fun h0 ↦ (hl0 h0).elim,
    psi_zero_vec, psi_zero_vec, ite_eq_right_iff.mpr fun h0 ↦ (hl0 h0).elim, sub_zero]
  by_cases hl1 : l = 1
  · subst hl1; simp
  · have hsub : l - 1 ≠ 0 := by omega
    simp [hl1, hsub]

/-- Exact derivative of `t ↦ psi h l (Function.update p j₀ t)` at any point `t₀ : ℝ`. -/
theorem hasDerivAt_psi_update [DecidableEq V] (h : Finset V) (l : ℕ) (j₀ : V) (p : V → ℝ)
    (t₀ : ℝ) :
    HasDerivAt (fun t ↦ psi h l (Function.update p j₀ t)) (psiPartialDeriv h l j₀ p) t₀ := by
  by_cases hj₀ : j₀ ∈ h
  · have hfun :
        (fun t ↦ psi h l (Function.update p j₀ t)) =
          fun t ↦ (1 - t) * psi (h.erase j₀) l p +
            t * (if l = 0 then 0 else psi (h.erase j₀) (l - 1) p) := by
      funext t
      rw [psi_update_of_mem hj₀ l p t]
      split_ifs <;> ring
    rw [hfun, psiPartialDeriv_of_mem hj₀]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * psi (h.erase j₀) l p)
        ((0 - 1) * psi (h.erase j₀) l p) t₀ :=
      ((hasDerivAt_const t₀ (1 : ℝ)).sub (hasDerivAt_id t₀)).mul_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ t * (if l = 0 then 0 else psi (h.erase j₀) (l - 1) p))
        (1 * (if l = 0 then 0 else psi (h.erase j₀) (l - 1) p)) t₀ :=
      (hasDerivAt_id t₀).mul_const _
    convert h1.add h2 using 1
    ring
  · have hfun : (fun t ↦ psi h l (Function.update p j₀ t)) = fun _ ↦ psi h l p := by
      funext t
      exact psi_update_of_notMem hj₀ l p t
    rw [hfun, psiPartialDeriv_of_notMem hj₀]
    exact hasDerivAt_const t₀ (psi h l p)

/-- Exact partial derivative of `psi h l` in coordinate `j₀` evaluated at `p`. -/
theorem hasDerivAt_psi_coord [DecidableEq V] (h : Finset V) (l : ℕ) (j₀ : V) (p : V → ℝ) :
    HasDerivAt (fun t ↦ psi h l (Function.update p j₀ t)) (psiPartialDeriv h l j₀ p) (p j₀) :=
  hasDerivAt_psi_update h l j₀ p (p j₀)

/-- Derivative of the weighted Bernoulli expectation `∑ l, f l * psi h l` along coordinate `j₀`
when `f 0 = 0`. -/
theorem hasDerivAt_sum_f_mul_psi_coord [DecidableEq V] (h : Finset V) (j₀ : V) {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (p : V → ℝ) :
    HasDerivAt
      (fun t ↦ ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (Function.update p j₀ t))
      (∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p) (p j₀) := by
  have hderiv :
      HasDerivAt
        (fun t ↦ ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (Function.update p j₀ t))
        (∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j₀ p) (p j₀) :=
    HasDerivAt.fun_sum fun l _ ↦ (hasDerivAt_psi_coord h l j₀ p).const_mul (f l)
  have hsum :
      (∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j₀ p) =
        ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p := by
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), hm⟩
    · intro a _ b _ hab; omega
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rwa [hsum] at hderiv

end PartialDerivatives

section AbelSummationAndForwardDiff

variable {V : Type*}

/-- Alternating binomial forward-difference coefficient `Δ^k f(0)` for `f` with `f 0 = 0`:
`∑ s ∈ Finset.Icc 1 k, (-1)^(k - s) * Nat.choose k s * f s`. -/
def forwardDiffCoeff (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (k - s) * ((Nat.choose k s : ℕ) : ℝ) * f s

theorem forwardDiffCoeff_def (f : ℕ → ℝ) (k : ℕ) :
    forwardDiffCoeff f k =
      ∑ s ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (k - s) * ((Nat.choose k s : ℕ) : ℝ) * f s := by
  rfl

@[simp]
theorem forwardDiffCoeff_zero (f : ℕ → ℝ) : forwardDiffCoeff f 0 = 0 := by
  simp [forwardDiffCoeff_def]

@[simp]
theorem forwardDiffCoeff_one (f : ℕ → ℝ) : forwardDiffCoeff f 1 = f 1 := by
  simp [forwardDiffCoeff_def]

theorem forwardDiffCoeff_two (f : ℕ → ℝ) : forwardDiffCoeff f 2 = f 2 - 2 * f 1 := by
  rw [forwardDiffCoeff_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num
  ring

theorem forwardDiffCoeff_three (f : ℕ → ℝ) :
    forwardDiffCoeff f 3 = f 3 - 3 * f 2 + 3 * f 1 := by
  rw [forwardDiffCoeff_def]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num
  ring

/-- Exact Abel-summation identity for the weighted sum of partial derivatives of `psi` when
`f 0 = 0`. -/
theorem sum_f_mul_psiPartialDeriv_eq_abel [DecidableEq V] (h : Finset V) (j₀ : V)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) (p : V → ℝ) :
    ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p =
      incidenceEntry j₀ h *
        ∑ m ∈ Finset.range h.card, (f (m + 1) - f m) * psi (h.erase j₀) m p := by
  by_cases hj₀ : j₀ ∈ h
  · rw [incidenceEntry_of_mem hj₀, one_mul]
    have hcard : (h.erase j₀).card < h.card := by
      have := Finset.card_erase_add_one hj₀
      omega
    have h1 :
        (∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p) =
          (∑ l ∈ Finset.Icc 1 h.card, f l * psi (h.erase j₀) (l - 1) p) -
            ∑ l ∈ Finset.Icc 1 h.card, f l * psi (h.erase j₀) l p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl0 : l ≠ 0 := by
        have := (Finset.mem_Icc.mp hl).1
        omega
      rw [psiPartialDeriv_of_mem hj₀, ite_eq_right_iff.mpr fun h0 ↦ (hl0 h0).elim, mul_sub]
    have hshift :
        (∑ l ∈ Finset.Icc 1 h.card, f l * psi (h.erase j₀) (l - 1) p) =
          ∑ m ∈ Finset.range h.card, f (m + 1) * psi (h.erase j₀) m p := by
      symm
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), hm⟩
      · intro a _ b _ hab; omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; simp
    have htail :
        (∑ l ∈ Finset.Icc 1 h.card, f l * psi (h.erase j₀) l p) =
          ∑ m ∈ Finset.range h.card, f m * psi (h.erase j₀) m p := by
      have hA :
          (∑ m ∈ Finset.range (h.card + 1), f m * psi (h.erase j₀) m p) =
            ∑ l ∈ Finset.Icc 1 h.card, f l * psi (h.erase j₀) l p := by
        rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]
        refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), hm⟩
        · intro a _ b _ hab; omega
        · intro l hl
          rw [Finset.mem_Icc] at hl
          exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hB :
          (∑ m ∈ Finset.range (h.card + 1), f m * psi (h.erase j₀) m p) =
            ∑ m ∈ Finset.range h.card, f m * psi (h.erase j₀) m p := by
        rw [Finset.sum_range_succ, psi_eq_zero_of_lt hcard, mul_zero, add_zero]
      exact hA.symm.trans hB
    rw [h1, hshift, htail, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  · rw [incidenceEntry_of_notMem hj₀, zero_mul]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [psiPartialDeriv_of_notMem hj₀, mul_zero]

private lemma sum_diff_mul_alt_choose_eq_forwardDiffCoeff (f : ℕ → ℝ) (hf0 : f 0 = 0) (r : ℕ) :
    (∑ m ∈ Finset.range (r + 1),
      (f (m + 1) - f m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) =
    forwardDiffCoeff f (r + 1) := by
  have hsplit :
      (∑ m ∈ Finset.range (r + 1),
        (f (m + 1) - f m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) =
      (∑ m ∈ Finset.range (r + 1),
        f (m + 1) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) -
      (∑ m ∈ Finset.range (r + 1),
        f m * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hfirst :
      (∑ m ∈ Finset.range (r + 1),
        f (m + 1) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) =
      ∑ s ∈ Finset.Icc 1 (r + 1),
        (-1 : ℝ) ^ (r + 1 - s) * ((Nat.choose r (s - 1) : ℕ) : ℝ) * f s := by
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), hm⟩
    · intro a _ b _ hab; omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      have hsub : r + 1 - (m + 1) = r - m := by omega
      rw [hsub, Nat.add_sub_cancel]
      ring
  have hsecond :
      -(∑ m ∈ Finset.range (r + 1),
        f m * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) =
      ∑ s ∈ Finset.Icc 1 (r + 1),
        (-1 : ℝ) ^ (r + 1 - s) * ((Nat.choose r s : ℕ) : ℝ) * f s := by
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    have hstep :
        (∑ m ∈ Finset.range r,
          -(f (m + 1) * ((-1 : ℝ) ^ (r - (m + 1)) * ((Nat.choose r (m + 1) : ℕ) : ℝ)))) =
        ∑ s ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ (r + 1 - s) * ((Nat.choose r s : ℕ) : ℝ) * f s := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), hm⟩
      · intro a _ b _ hab; omega
      · intro s hs
        rw [Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_range] at hm
        have hexp : r + 1 - (m + 1) = (r - (m + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
    rw [hstep]
    refine Finset.sum_subset ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs ⊢
      exact ⟨hs.1, Nat.le_succ_of_le hs.2⟩
    · intro s hs hnot
      rw [Finset.mem_Icc] at hs hnot
      have hsr : r < s := by omega
      rw [Nat.choose_eq_zero_of_lt hsr]
      simp
  rw [hsplit, sub_eq_add_neg, hfirst, hsecond, ← Finset.sum_add_distrib, forwardDiffCoeff_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpascal : ((Nat.choose (r + 1) (s' + 1) : ℕ) : ℝ) =
      ((Nat.choose r s' : ℕ) : ℝ) + ((Nat.choose r (s' + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ r s'
  rw [hpascal]
  ring

/-- Corrected polynomial expansion of `∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p`
in terms of the alternating forward-difference coefficients `forwardDiffCoeff f k` and elementary
symmetric subset products over `h.erase j₀` (including the top degree `k = h.card`). -/
theorem lemma_rewrite_sum_partials [DecidableEq V] (h : Finset V) (j₀ : V)
    (f : ℕ → ℝ) (p : V → ℝ) :
    ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p =
      incidenceEntry j₀ h *
        (f 1 + ∑ k ∈ Finset.Icc 2 h.card,
          forwardDiffCoeff f k *
            ∑ J ∈ (h.erase j₀).powersetCard (k - 1), ∏ j ∈ J, p j) := by
  by_cases hj₀ : j₀ ∈ h
  · let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else f n
    have hg0 : g 0 = 0 := by simp [g]
    have hg_pos : ∀ n, 1 ≤ n → g n = f n := fun n hn ↦ by
      have hn0 : n ≠ 0 := by omega
      simp [g, hn0]
    have hf_to_g :
        (∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p) =
          ∑ l ∈ Finset.Icc 1 h.card, g l * psiPartialDeriv h l j₀ p :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hg_pos l (Finset.mem_Icc.mp hl).1]
    have hfd_g : ∀ k, forwardDiffCoeff g k = forwardDiffCoeff f k := fun k ↦ by
      rw [forwardDiffCoeff_def, forwardDiffCoeff_def]
      refine Finset.sum_congr rfl fun s hs ↦ by rw [hg_pos s (Finset.mem_Icc.mp hs).1]
    rw [hf_to_g, sum_f_mul_psiPartialDeriv_eq_abel h j₀ g hg0 p, incidenceEntry_of_mem hj₀,
      one_mul, one_mul]
    set h' : Finset V := h.erase j₀
    have hcard : h'.card + 1 = h.card := Finset.card_erase_add_one hj₀
    let S : ℕ → ℝ := fun r ↦ ∑ J ∈ h'.powersetCard r, ∏ j ∈ J, p j
    have hS0 : S 0 = 1 := by simp [S]
    have hsub :
        (∑ m ∈ Finset.range h.card, (g (m + 1) - g m) * psi h' m p) =
        ∑ m ∈ Finset.range (h'.card + 1),
          ∑ r ∈ Finset.Icc m h'.card,
            ((g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r := by
      rw [← hcard]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [lemma_bernoulli_sum h' m p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by dsimp [S]; ring
    have hswap :
        (∑ m ∈ Finset.range (h'.card + 1),
          ∑ r ∈ Finset.Icc m h'.card,
            ((g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r) =
        ∑ r ∈ Finset.range (h'.card + 1),
          (∑ m ∈ Finset.range (r + 1),
            (g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r := by
      have h1 :
          (∑ m ∈ Finset.range (h'.card + 1),
            ∑ r ∈ Finset.Icc m h'.card,
              ((g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r) =
          ∑ m ∈ Finset.range (h'.card + 1),
            ∑ r ∈ Finset.range (h'.card + 1),
              if m ≤ r then
                ((g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r
              else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      have h2 :
          (∑ r ∈ Finset.range (h'.card + 1),
            (∑ m ∈ Finset.range (r + 1),
              (g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r) =
          ∑ r ∈ Finset.range (h'.card + 1),
            ∑ m ∈ Finset.range (h'.card + 1),
              if m ≤ r then
                ((g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r
              else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m
        simp only [Finset.mem_range, Finset.mem_filter]
        rw [Finset.mem_range] at hr
        omega
      rw [h1, h2, Finset.sum_comm]
    rw [hsub, hswap]
    have hcoeff :
        (∑ r ∈ Finset.range (h'.card + 1),
          (∑ m ∈ Finset.range (r + 1),
            (g (m + 1) - g m) * ((-1 : ℝ) ^ (r - m) * ((Nat.choose r m : ℕ) : ℝ))) * S r) =
        ∑ r ∈ Finset.range (h'.card + 1), forwardDiffCoeff f (r + 1) * S r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sum_diff_mul_alt_choose_eq_forwardDiffCoeff g hg0 r, hfd_g]
    rw [hcoeff, Finset.sum_range_succ', forwardDiffCoeff_one, hS0, mul_one, add_comm]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ r + 2) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      have hsub1 : r + 2 - 1 = r + 1 := by omega
      rw [hsub1]
  · rw [incidenceEntry_of_notMem hj₀, zero_mul]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [psiPartialDeriv_of_notMem hj₀, mul_zero]

/-- For the linear weight `f(l) = l`, the weighted partial-derivative sum equals the incidence
entry `incidenceEntry j₀ h` identically for all `p : V → ℝ`. -/
theorem sum_nat_mul_psiPartialDeriv_eq [DecidableEq V] (h : Finset V) (j₀ : V) (p : V → ℝ) :
    ∑ l ∈ Finset.Icc 1 h.card, (l : ℝ) * psiPartialDeriv h l j₀ p = incidenceEntry j₀ h := by
  rw [sum_f_mul_psiPartialDeriv_eq_abel h j₀ (fun n : ℕ ↦ (n : ℝ)) (by simp) p]
  by_cases hj₀ : j₀ ∈ h
  · rw [incidenceEntry_of_mem hj₀, one_mul]
    have hcard : (h.erase j₀).card + 1 = h.card := Finset.card_erase_add_one hj₀
    have hterm :
        (∑ m ∈ Finset.range h.card,
          (((m + 1 : ℕ) : ℝ) - (m : ℝ)) * psi (h.erase j₀) m p) =
        ∑ m ∈ Finset.range ((h.erase j₀).card + 1), psi (h.erase j₀) m p := by
      rw [hcard]
      refine Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    rw [hterm, sum_psi_eq_one]
  · simp [hj₀]

/-- Abel-summation upper bound on the unit hypercube: for any concave `f : ℝ → ℝ` on `[0, ∞)`
with `f 0 = 0`, the weighted sum of partial derivatives is bounded above by
`incidenceEntry j₀ h * f 1`. -/
theorem sum_f_mul_psiPartialDeriv_le [DecidableEq V] {h : Finset V} (j₀ : V) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) {p : V → ℝ}
    (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ l ∈ Finset.Icc 1 h.card, f (l : ℝ) * psiPartialDeriv h l j₀ p ≤
      incidenceEntry j₀ h * f 1 := by
  rw [sum_f_mul_psiPartialDeriv_eq_abel h j₀ (fun n : ℕ ↦ f (n : ℝ)) (by simpa using hf0) p]
  by_cases hj₀ : j₀ ∈ h
  · rw [incidenceEntry_of_mem hj₀, one_mul, one_mul]
    have hcard : (h.erase j₀).card + 1 = h.card := Finset.card_erase_add_one hj₀
    have hp' : ∀ j ∈ h.erase j₀, 0 ≤ p j ∧ p j ≤ 1 :=
      fun j hj ↦ hp j (Finset.mem_of_mem_erase hj)
    calc ∑ m ∈ Finset.range h.card,
          (f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)) * psi (h.erase j₀) m p
        ≤ ∑ m ∈ Finset.range h.card, f 1 * psi (h.erase j₀) m p :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_right (concaveOn_succ_sub_le_one hf hf0 m) (psi_nonneg m hp')
      _ = f 1 * ∑ m ∈ Finset.range ((h.erase j₀).card + 1), psi (h.erase j₀) m p := by
          rw [hcard, ← Finset.mul_sum]
      _ = f 1 := by rw [sum_psi_eq_one, mul_one]
  · simp [hj₀]

/-- Abel-summation nonnegativity bound on the unit hypercube: when `f 0 = 0` and `f` is
monotone nondecreasing on `ℕ`, the weighted sum of partial derivatives is nonnegative. -/
theorem sum_f_mul_psiPartialDeriv_nonneg [DecidableEq V] {h : Finset V} (j₀ : V) {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf_mono : ∀ m, f m ≤ f (m + 1)) {p : V → ℝ}
    (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) :
    0 ≤ ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j₀ p := by
  rw [sum_f_mul_psiPartialDeriv_eq_abel h j₀ f hf0 p]
  refine mul_nonneg (incidenceEntry_nonneg j₀ h) (Finset.sum_nonneg fun m _ ↦ ?_)
  exact mul_nonneg (sub_nonneg.mpr (hf_mono m))
    (psi_nonneg m fun j hj ↦ hp j (Finset.mem_of_mem_erase hj))

/-- Concave expectation upper bound on the unit hypercube: for any concave `f : ℝ → ℝ` on
`[0, ∞)` with `f 0 = 0` (without assuming monotonicity),
`∑ l ∈ Finset.range (h.card + 1), f l * psi h l p ≤ f 1 * ∑ j ∈ h, p j`. -/
theorem sum_f_mul_psi_le_one_mul_sum [DecidableEq V] {h : Finset V} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) {p : V → ℝ}
    (hp : ∀ j ∈ h, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ l ∈ Finset.range (h.card + 1), f (l : ℝ) * psi h l p ≤ f 1 * ∑ j ∈ h, p j := by
  calc ∑ l ∈ Finset.range (h.card + 1), f (l : ℝ) * psi h l p
      ≤ ∑ l ∈ Finset.range (h.card + 1), (f 1 * (l : ℝ)) * psi h l p :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_right (concaveOn_apply_nat_le_one_mul hf hf0 l) (psi_nonneg l hp)
    _ = f 1 * ∑ l ∈ Finset.range (h.card + 1), (l : ℝ) * psi h l p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = f 1 * ∑ j ∈ h, p j := by rw [sum_mul_psi_eq_sum]

end AbelSummationAndForwardDiff

end Papers.arxiv_2108_05451

end
