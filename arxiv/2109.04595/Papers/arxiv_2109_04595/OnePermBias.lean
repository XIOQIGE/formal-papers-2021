module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04595.OnePerm
public import Papers.arxiv_2109_04595.MinHash
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymptotic Bias, Counterexamples, and Non-Vacuity Witnesses for C-MinHash-$(\pi,\pi)$

This module establishes the finite-sample and asymptotic bias bounds for C-MinHash-$(\pi,\pi)$
(Section 3, `main.tex:303`), a concrete finite-`D` bias witness (`main.tex:272-274`),
compiling counterexamples to the literal printed expressions of Theorem 3.1
(`main.tex:284` and `main.tex:290`), and non-degenerate intended-domain joint non-vacuity
witnesses for Theorems 2.1 and 3.1 of Xiaoyun Li and Ping Li,
*C-MinHash: Practically Reducing Two Permutations to Just One* (`arXiv:2109.04595`).

## Main results

* `Papers.arxiv_2109_04595.cMinHashOnePerm_collisionProb_bias_le`,
  `Papers.arxiv_2109_04595.cMinHashOnePermEstimator_bias_le`,
  `Papers.arxiv_2109_04595.cMinHashOnePermEstimator_bias_tendsto_zero`:
  quantitative `f^2 / D` bias bound and vanishing asymptotic bias as `D \to \infty`.
* `Papers.arxiv_2109_04595.cMinHashOnePermEstimator_biased_example`:
  concrete non-zero bias example at `D = 3, K = 1` (`5/6 \ne 1/2`).
* `Papers.arxiv_2109_04595.theorem_mean_M2_literal_false`,
  `Papers.arxiv_2109_04595.theorem_mean_M2_case3c_literal_false`:
  refutations of the literal `main.tex:284` and `main.tex:290` formulas.
* `Papers.arxiv_2109_04595.nonvacuity_two_perm_theorem`,
  `Papers.arxiv_2109_04595.nonvacuity_mean_M2_theorem`:
  intended-domain non-vacuity witnesses on `D = 4, K = 2, a = 2, f = 3`.
-/

public section

namespace Papers.arxiv_2109_04595

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators

section AsymptoticBias

variable {D : ℕ}

/-- Quantitative finite-sample bias bound for any single shift `k` of C-MinHash-$(\pi,\pi)$:
`|\mathbb{E}[\mathbbm{1}_k] - J| \le f^2 / D`.

Conditioning on the good event `S \subseteq \mathcal{M}_{\leftarrow k}^c(\pi)` (where
`S = \mathrm{support}(\bm v) \cup \mathrm{support}(\bm w)`), right-composition by permutations
supported on `S` preserves `\mathcal{M}_{\leftarrow k}(\pi)` and `\pi|_{\mathcal{M}_{\leftarrow k}}`
while acting transitively on `S`, so the conditional collision probability equals `a / f = J`
exactly. The complement event has probability at most `f^2 / D` by a union bound over
`S \times S`. -/
theorem cMinHashOnePerm_collisionProb_bias_le {v w : Fin D → Bool}
    (hf : 0 < unionCard v w) (k : ℕ) :
    |(∫ π, collisionInd (cMinHashOnePermVal k π v) (cMinHashOnePermVal k π w)
        ∂(onePermMeasure D)) - jaccardVec v w| ≤
      ((unionCard v w : ℝ) ^ 2) / (D : ℝ) := by
  classical
  have hD_pos : 0 < D := lt_of_lt_of_le hf (unionCard_le_dim v w)
  set S := support v ∪ support w
  set O := locSet v w .O
  set f := unionCard v w
  set a := commonCard v w
  have hScard : S.card = f := (unionCard_eq v w).symm
  have hOcard : O.card = a := card_locSet_O v w
  have hOsubS : O ⊆ S := by
    rw [show O = support v ∩ support w from locSet_O_eq v w]
    exact Finset.inter_subset_union
  let Coll : Finset (Equiv.Perm (Fin D)) :=
    Finset.univ.filter fun π ↦ cMinHashOnePermVal k π v = cMinHashOnePermVal k π w
  let Good : Finset (Equiv.Perm (Fin D)) :=
    Finset.univ.filter fun π ↦ S ⊆ mBackCompl v w k π
  let Bad : Finset (Equiv.Perm (Fin D)) :=
    Finset.univ.filter fun π ↦ ¬ S ⊆ mBackCompl v w k π
  -- Step 1: On `Good`, right-composing by permutations of `S` gives exact `a / f` fraction.
  let GS : Finset (Equiv.Perm (Fin D)) :=
    Finset.univ.filter fun τ ↦ ∀ x, x ∉ S → τ x = x
  have hGS_card : GS.card = f.factorial := by
    have hbij : GS.card = Fintype.card (Equiv.Perm {x : Fin D // x ∈ S}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij'
        (fun τ hτ ↦
          { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, by
              by_contra hn
              have hfix := (Finset.mem_filter.mp hτ).2 (τ x) hn
              exact hn ((τ.injective hfix).symm ▸ hx)⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨τ.symm x, by
              by_contra hn
              have hfix := (Finset.mem_filter.mp hτ).2 (τ.symm x) hn
              rw [Equiv.apply_symm_apply] at hfix
              exact hn (hfix ▸ hx)⟩
            left_inv := fun ⟨x, _⟩ ↦ by simp
            right_inv := fun ⟨x, _⟩ ↦ by simp })
        (fun σ _ ↦
          { toFun := fun x ↦ if hx : x ∈ S then (σ ⟨x, hx⟩).1 else x
            invFun := fun x ↦ if hx : x ∈ S then (σ.symm ⟨x, hx⟩).1 else x
            left_inv := fun x ↦ by
              by_cases hx : x ∈ S
              · simp [hx, (σ ⟨x, hx⟩).2]
              · simp [hx]
            right_inv := fun x ↦ by
              by_cases hx : x ∈ S
              · simp [hx, (σ.symm ⟨x, hx⟩).2]
              · simp [hx] })
        (fun _ _ ↦ Finset.mem_univ _)
        (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by simp [hx]⟩)
        (fun τ hτ ↦ by
          ext x
          by_cases hx : x ∈ S
          · simp [hx]
          · simp [hx, (Finset.mem_filter.mp hτ).2 x hx])
        (fun σ _ ↦ by ext ⟨x, hx⟩; simp)
    rw [hbij, Fintype.card_perm, Fintype.card_coe, hScard]
  -- For `τ ∈ GS`, `mBackCompl v w k (τ.trans π) = mBackCompl v w k π`.
  have hmBack_trans : ∀ τ ∈ GS, ∀ π : Equiv.Perm (Fin D),
      mBackCompl v w k (τ.trans π) = mBackCompl v w k π := by
    intro τ hτ π
    have hfix := (Finset.mem_filter.mp hτ).2
    rw [mBackCompl_eq_iff, ← (mBackCompl_eq_iff v w k π (mBackCompl v w k π)).mp rfl]
    ext m
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, ?_⟩⟩
    · have hu_nS : u ∉ S := by
        rw [locSet_dash_eq, Finset.mem_compl] at hu; exact hu
      rwa [hfix u hu_nS] at heq
    · have hu_nS : u ∉ S := by
        rw [locSet_dash_eq, Finset.mem_compl] at hu; exact hu
      rwa [hfix u hu_nS]
  -- For `π ∈ Good` and `τ ∈ GS`, `τ.trans π ∈ Good`, and `collEvent` preserves `(j, i)` while
  -- transforming `π⁻¹(i^*)` by `τ⁻¹`.
  have hGood_count : (Good ∩ Coll).card * f = Good.card * a := by
    -- Double count pairs `(π, τ) ∈ Good × GS` such that `τ.trans π ∈ Coll`.
    let pairs := (Good ×ˢ GS).filter fun p ↦ p.2.trans p.1 ∈ Coll
    -- First way: for each fixed `τ ∈ GS`, `π ↦ τ.trans π` bijects `Good` onto `Good`, so
    -- `pairs.card = GS.card * (Good ∩ Coll).card`.
    have hway1 : pairs.card = GS.card * (Good ∩ Coll).card := by
      have hsum : pairs.card = ∑ τ ∈ GS, (Good.filter fun π ↦ τ.trans π ∈ Coll).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.card_filter]
      rw [hsum]
      have hconst : ∀ τ ∈ GS, (Good.filter fun π ↦ τ.trans π ∈ Coll).card = (Good ∩ Coll).card := by
        intro τ hτ
        refine Finset.card_bij'
          (fun π _ ↦ τ.trans π)
          (fun π' _ ↦ τ.symm.trans π')
          ?_ ?_ ?_ ?_
        · intro π hπ
          obtain ⟨hG, hC⟩ := Finset.mem_filter.mp hπ
          have hG' : τ.trans π ∈ Good := by
            simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
            rwa [hmBack_trans τ hτ π]
          exact Finset.mem_inter.mpr ⟨hG', hC⟩
        · intro π' hπ'
          obtain ⟨hG', hC'⟩ := Finset.mem_inter.mp hπ'
          have hτinv : τ.symm ∈ GS := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
            have hfix := (Finset.mem_filter.mp hτ).2 x hx
            exact (Equiv.symm_apply_eq τ).mpr hfix.symm
          have hG : τ.symm.trans π' ∈ Good := by
            simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hG' ⊢
            rwa [hmBack_trans τ.symm hτinv π']
          have hcomp : τ.trans (τ.symm.trans π') = π' := by ext x; simp
          exact Finset.mem_filter.mpr ⟨hG, hcomp.symm ▸ hC'⟩
        · intro π _; ext x; simp
        · intro π' _; ext x; simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    -- Second way: for each `π ∈ Good`, `τ.trans π ∈ Coll` iff `τ⁻¹ u₀ ∈ O` for a fixed `u₀ ∈ S`,
    -- which holds for `a * (f - 1)!` permutations `τ ∈ GS`.
    have hway2 : pairs.card = Good.card * (a * (f - 1).factorial) := by
      have hsum : pairs.card = ∑ π ∈ Good, (GS.filter fun τ ↦ τ.trans π ∈ Coll).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Finset.card_filter]
      rw [hsum]
      have hconst : ∀ π ∈ Good,
          (GS.filter fun τ ↦ τ.trans π ∈ Coll).card = a * (f - 1).factorial := by
        intro π hπG
        have hSsub : S ⊆ mBackCompl v w k π := (Finset.mem_filter.mp hπG).2
        -- Find the argmin `i₀` of `π` on `(mBackCompl v w k π)ᶜ`.
        have hMne : ((mBackCompl v w k π)ᶜ).Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, card_mBackCompl]
          have := unionCard_le_dim v w; omega
        obtain ⟨i₀, hi₀⟩ := exists_isPermMin π hMne
        have hi₀_nM : i₀ ∉ mBackCompl v w k π := Finset.mem_compl.mp hi₀.1
        set u₀ := π.symm (circShift D k i₀)
        have hu₀_S : u₀ ∈ S := by
          have : u₀ ∉ locSet v w .dash := fun h ↦ hi₀_nM ((mem_mBackCompl).mpr h)
          rwa [locSet_dash_eq, Finset.mem_compl, not_not] at this
        -- For every `τ ∈ GS`, `τ.trans π ∈ Coll ↔ τ.symm u₀ ∈ O`.
        have hiff : ∀ τ ∈ GS, (τ.trans π ∈ Coll ↔ τ.symm u₀ ∈ O) := by
          intro τ hτ
          have hfix := (Finset.mem_filter.mp hτ).2
          have hmBeq := hmBack_trans τ hτ π
          have hpi_eq : ∀ t, t ∉ mBackCompl v w k π → (τ.trans π) t = π t := by
            intro t ht
            have ht_nS : t ∉ S := fun h ↦ ht (hSsub h)
            simp [Equiv.trans_apply, hfix t ht_nS]
          simp only [Coll, Finset.mem_filter, Finset.mem_univ, true_and,
            cMinHashOnePerm_eq_iff_exists_collEvent hf k]
          constructor
          · rintro ⟨j, i, hij, hmin, hiO⟩
            have hi_nM : i ∉ mBackCompl v w k π := by
              rw [← hmBeq, mem_mBackCompl]
              intro hd
              exact Finset.disjoint_left.mp
                (disjoint_locSet v w (by decide : LocType.O ≠ LocType.dash)) hiO hd
            have hi_eq : i = i₀ := by
              have h1 : π i ≤ π i₀ := by
                rw [← hpi_eq i hi_nM, ← hpi_eq i₀ hi₀_nM, hij]
                exact hmin i₀ (hmBeq.symm ▸ hi₀_nM)
              have h2 : π i₀ ≤ π i := hi₀.2 i (Finset.mem_compl.mpr hi_nM)
              exact π.injective (le_antisymm h1 h2)
            rw [hi_eq] at hiO
            rw [Equiv.symm_trans_apply] at hiO
            exact hiO
          · intro hO
            refine ⟨π i₀, i₀, hpi_eq i₀ hi₀_nM, ?_, ?_⟩
            · intro t ht
              have ht' : t ∉ mBackCompl v w k π := hmBeq ▸ ht
              rw [hpi_eq t ht']
              exact hi₀.2 t (Finset.mem_compl.mpr ht')
            · rw [Equiv.symm_trans_apply]
              exact hO
        have hfilt : GS.filter (fun τ ↦ τ.trans π ∈ Coll) = GS.filter (fun τ ↦ τ.symm u₀ ∈ O) := by
          ext τ
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hτ, h⟩ ↦ ⟨hτ, (hiff τ hτ).mp h⟩, fun ⟨hτ, h⟩ ↦ ⟨hτ, (hiff τ hτ).mpr h⟩⟩
        rw [hfilt]
        -- Partition by `y = τ.symm u₀ ∈ O`, i.e., `τ y = u₀`.
        have hunion : GS.filter (fun τ ↦ τ.symm u₀ ∈ O) =
            O.biUnion fun y ↦ GS.filter fun τ ↦ τ y = u₀ := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨hτ, hO⟩ ↦ ⟨τ.symm u₀, hO, hτ, by simp⟩,
            fun ⟨y, hyO, hτ, hy⟩ ↦ ⟨hτ, by rw [← hy, Equiv.symm_apply_apply]; exact hyO⟩⟩
        have hdisj : Set.PairwiseDisjoint (O : Set (Fin D))
            (fun y ↦ GS.filter fun τ ↦ τ y = u₀) := by
          intro y₁ _ y₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro τ h₁ h₂
          have heq := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
          exact hne (τ.injective heq)
        rw [hunion, Finset.card_biUnion hdisj]
        have hfib : ∀ y ∈ O, (GS.filter fun τ ↦ τ y = u₀).card = (f - 1).factorial := by
          intro y hyO
          have hyS : y ∈ S := hOsubS hyO
          let α := {x : Fin D // x ∈ S}
          have hbij : (GS.filter fun τ ↦ τ y = u₀).card =
              (Finset.univ.filter fun σ : Equiv.Perm α ↦ σ ⟨y, hyS⟩ = ⟨u₀, hu₀_S⟩).card := by
            refine Finset.card_bij'
              (fun τ hτ ↦
                { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, by
                    by_contra hn
                    have hfix := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2 (τ x) hn
                    exact hn ((τ.injective hfix).symm ▸ hx)⟩
                  invFun := fun ⟨x, hx⟩ ↦ ⟨τ.symm x, by
                    by_contra hn
                    have hfix := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2 (τ.symm x) hn
                    rw [Equiv.apply_symm_apply] at hfix
                    exact hn (hfix ▸ hx)⟩
                  left_inv := fun ⟨x, _⟩ ↦ by simp
                  right_inv := fun ⟨x, _⟩ ↦ by simp })
              (fun σ _ ↦
                { toFun := fun x ↦ if hx : x ∈ S then (σ ⟨x, hx⟩).1 else x
                  invFun := fun x ↦ if hx : x ∈ S then (σ.symm ⟨x, hx⟩).1 else x
                  left_inv := fun x ↦ by
                    by_cases hx : x ∈ S
                    · simp [hx, (σ ⟨x, hx⟩).2]
                    · simp [hx]
                  right_inv := fun x ↦ by
                    by_cases hx : x ∈ S
                    · simp [hx, (σ.symm ⟨x, hx⟩).2]
                    · simp [hx] })
              (fun τ hτ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp hτ).2⟩)
              (fun σ hσ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by simp [hx]⟩,
                  by simp [hyS, congrArg Subtype.val (Finset.mem_filter.mp hσ).2]⟩)
              (fun τ hτ ↦ by
                ext x
                by_cases hx : x ∈ S
                · simp [hx]
                · simp [hx, (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2 x hx])
              (fun σ _ ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [hx]))
          rw [hbij]
          have hcnt := card_equiv_fix_and_maps_subset (α := α) (β := α) rfl
            ⟨y, hyS⟩ ⟨u₀, hu₀_S⟩ ∅ ∅ (Finset.notMem_empty _) (Finset.notMem_empty _)
          simp only [Finset.notMem_empty, false_implies, implies_true, and_true,
            Finset.card_empty, Nat.choose_zero_right, Nat.factorial_zero, mul_one, one_mul,
            Nat.sub_zero] at hcnt
          have hα : Fintype.card α = f := by rw [Fintype.card_coe, hScard]
          rwa [hα] at hcnt
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hOcard]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hfac : f.factorial = f * (f - 1).factorial := by
      cases hfv : f with
      | zero => rw [hfv] at hf; omega
      | succ m => simp [Nat.factorial_succ]
    have hpos : 0 < (f - 1).factorial := Nat.factorial_pos _
    have hcomb : (Good ∩ Coll).card * f * (f - 1).factorial =
        Good.card * a * (f - 1).factorial := by
      have h12 : GS.card * (Good ∩ Coll).card = Good.card * (a * (f - 1).factorial) :=
        hway1.symm.trans hway2
      rw [hGS_card, hfac] at h12
      linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hcomb
  -- Step 2: Union bound `Bad.card ≤ f^2 * (D - 1)!`.
  have hBad_le : Bad.card ≤ f * f * (D - 1).factorial := by
    have hsub : Bad ⊆ (S ×ˢ S).biUnion fun p ↦
        Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ π p.2 = circShift D k p.1 := by
      intro π hπ
      have hnot : ¬ S ⊆ mBackCompl v w k π := (Finset.mem_filter.mp hπ).2
      rw [Finset.not_subset] at hnot
      obtain ⟨t, htS, ht_nM⟩ := hnot
      rw [mem_mBackCompl, locSet_dash_eq, Finset.mem_compl, not_not] at ht_nM
      refine Finset.mem_biUnion.mpr ⟨(t, π.symm (circShift D k t)),
        Finset.mem_product.mpr ⟨htS, ht_nM⟩, ?_⟩
      simp
    have hcard_one : ∀ p : Fin D × Fin D,
        (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ π p.2 = circShift D k p.1).card =
          (D - 1).factorial := by
      intro p
      have hcnt := card_equiv_fix_and_maps_subset (α := Fin D) (β := Fin D) rfl
        p.2 (circShift D k p.1) ∅ ∅ (Finset.notMem_empty _) (Finset.notMem_empty _)
      simp only [Finset.notMem_empty, false_implies, implies_true, and_true,
        Finset.card_empty, Nat.choose_zero_right, Nat.factorial_zero, mul_one, one_mul,
        Nat.sub_zero, Fintype.card_fin] at hcnt
      exact hcnt
    calc
      Bad.card ≤ ((S ×ˢ S).biUnion fun p ↦
            Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ π p.2 = circShift D k p.1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ S ×ˢ S,
            (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ π p.2 = circShift D k p.1).card :=
          Finset.card_biUnion_le
      _ = ∑ _p ∈ S ×ˢ S, (D - 1).factorial := Finset.sum_congr rfl fun p _ ↦ hcard_one p
      _ = f * f * (D - 1).factorial := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_product, hScard]
  -- Step 3: Combine Steps 1 and 2 to obtain `|P(Coll) - J| ≤ P(Bad) ≤ f^2 / D`.
  rw [onePermMeasure_eq_discreteUniform]
  simp_rw [collisionInd_eq_ite]
  rw [integral_discreteUniform_ite, Fintype.card_perm, Fintype.card_fin]
  have hDfac_ne : (D.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D)
  have hf_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit_all : Good.card + Bad.card = D.factorial := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro π h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Good ∪ Bad = Finset.univ := by
      ext π; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hsplit_coll : (Good ∩ Coll).card + (Bad ∩ Coll).card = Coll.card := by
    have hdisj : Disjoint (Good ∩ Coll) (Bad ∩ Coll) := by
      rw [Finset.disjoint_left]; intro π h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
    have hunion : (Good ∩ Coll) ∪ (Bad ∩ Coll) = Coll := by
      ext π; simp only [Good, Bad, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hJ_eq : jaccardVec v w = (a : ℝ) / (f : ℝ) := jaccardVec_eq_div hf
  have hJ0 : 0 ≤ jaccardVec v w := by
    rw [hJ_eq]; positivity
  have hJ1 : jaccardVec v w ≤ 1 := by
    rw [hJ_eq, div_le_one (Nat.cast_pos.mpr hf)]
    exact_mod_cast commonCard_le_unionCard v w
  have hGood_prob : ((Good ∩ Coll).card : ℝ) / (D.factorial : ℝ) =
      jaccardVec v w * ((Good.card : ℝ) / (D.factorial : ℝ)) := by
    rw [hJ_eq]
    have hGC : ((Good ∩ Coll).card : ℝ) * (f : ℝ) = (Good.card : ℝ) * (a : ℝ) := by
      exact_mod_cast hGood_count
    field_simp [hDfac_ne, hf_ne]
    linarith
  have hdiff : ((Coll.card : ℝ) / (D.factorial : ℝ)) - jaccardVec v w =
      ((Bad ∩ Coll).card : ℝ) / (D.factorial : ℝ) -
        jaccardVec v w * ((Bad.card : ℝ) / (D.factorial : ℝ)) := by
    have h1 : (Coll.card : ℝ) = ((Good ∩ Coll).card : ℝ) + ((Bad ∩ Coll).card : ℝ) := by
      exact_mod_cast hsplit_coll.symm
    have h2 : (Good.card : ℝ) + (Bad.card : ℝ) = (D.factorial : ℝ) := by
      exact_mod_cast hsplit_all
    rw [h1, add_div, hGood_prob]
    have hGeq : (Good.card : ℝ) / (D.factorial : ℝ) = 1 - (Bad.card : ℝ) / (D.factorial : ℝ) := by
      field_simp [hDfac_ne]; linarith
    rw [hGeq]; ring
  have hBadColl_le : ((Bad ∩ Coll).card : ℝ) / (D.factorial : ℝ) ≤
      (Bad.card : ℝ) / (D.factorial : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hBadColl_nonneg : 0 ≤ ((Bad ∩ Coll).card : ℝ) / (D.factorial : ℝ) := by positivity
  have hBad_nonneg : 0 ≤ (Bad.card : ℝ) / (D.factorial : ℝ) := by positivity
  have hJBad_nonneg : 0 ≤ jaccardVec v w * ((Bad.card : ℝ) / (D.factorial : ℝ)) :=
    mul_nonneg hJ0 hBad_nonneg
  have hJBad_le : jaccardVec v w * ((Bad.card : ℝ) / (D.factorial : ℝ)) ≤
      (Bad.card : ℝ) / (D.factorial : ℝ) :=
    mul_le_of_le_one_left hBad_nonneg hJ1
  have habs : |((Coll.card : ℝ) / (D.factorial : ℝ)) - jaccardVec v w| ≤
      (Bad.card : ℝ) / (D.factorial : ℝ) := by
    rw [hdiff, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hBad_prob_le : (Bad.card : ℝ) / (D.factorial : ℝ) ≤ ((f : ℝ) ^ 2) / (D : ℝ) := by
    have hDfac_succ : D.factorial = D * (D - 1).factorial := by
      cases D with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hD1_ne : ((D - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hBadR : (Bad.card : ℝ) ≤ (f : ℝ) * (f : ℝ) * ((D - 1).factorial : ℝ) := by
      exact_mod_cast hBad_le
    calc
      (Bad.card : ℝ) / (D.factorial : ℝ)
        ≤ ((f : ℝ) * (f : ℝ) * ((D - 1).factorial : ℝ)) / (D.factorial : ℝ) :=
          div_le_div_of_nonneg_right hBadR (Nat.cast_nonneg _)
      _ = ((f : ℝ) ^ 2) / (D : ℝ) := by
          rw [hDfac_succ, Nat.cast_mul]; field_simp [hD_ne, hD1_ne]
  exact habs.trans hBad_prob_le

/-- Quantitative finite-sample bias bound for the `K`-hash C-MinHash-$(\pi,\pi)$ estimator
(`0 < K`): `|\mathbb{E}[\hat J_{\pi,\pi}] - J| \le f^2 / D`. -/
theorem cMinHashOnePermEstimator_bias_le {v w : Fin D → Bool}
    (hf : 0 < unionCard v w) {K : ℕ} (hK : 0 < K) :
    |(∫ π, cMinHashOnePermEstimator K v w π ∂(onePermMeasure D)) - jaccardVec v w| ≤
      ((unionCard v w : ℝ) ^ 2) / (D : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [cMinHashOnePermEstimator_expect_eq_avg]
  have hrew : (1 / (K : ℝ)) * (∑ k : Fin K,
        ∫ π, collisionInd (cMinHashOnePermVal (k.val + 1) π v)
          (cMinHashOnePermVal (k.val + 1) π w) ∂(onePermMeasure D)) - jaccardVec v w =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        ((∫ π, collisionInd (cMinHashOnePermVal (k.val + 1) π v)
          (cMinHashOnePermVal (k.val + 1) π w) ∂(onePermMeasure D)) - jaccardVec v w) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    field_simp [hKne]
  rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))]
  calc
    (1 / (K : ℝ)) * |∑ k : Fin K,
        ((∫ π, collisionInd (cMinHashOnePermVal (k.val + 1) π v)
          (cMinHashOnePermVal (k.val + 1) π w) ∂(onePermMeasure D)) - jaccardVec v w)|
      ≤ (1 / (K : ℝ)) * ∑ k : Fin K,
          |(∫ π, collisionInd (cMinHashOnePermVal (k.val + 1) π v)
            (cMinHashOnePermVal (k.val + 1) π w) ∂(onePermMeasure D)) - jaccardVec v w| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (K : ℝ)) * ∑ _k : Fin K, ((unionCard v w : ℝ) ^ 2) / (D : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ cMinHashOnePerm_collisionProb_bias_le hf (k.val + 1))
          (by positivity)
    _ = ((unionCard v w : ℝ) ^ 2) / (D : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKne]

/-- Asymptotic unbiasedness of C-MinHash-$(\pi,\pi)$ as `D \to \infty` (Section 3, `main.tex:303`):
for any family of binary vector pairs `(v_D, w_D)` with `0 < f_D \le F` and positive sketch sizes
`K_D > 0`, the bias `\mathbb{E}[\hat J_{\pi,\pi}] - J` tends to `0` as `D \to \infty`. -/
theorem cMinHashOnePermEstimator_bias_tendsto_zero
    (v w : (D : ℕ) → Fin D → Bool) (K : ℕ → ℕ) (F : ℕ)
    (hf_pos : ∀ D, 1 ≤ D → 0 < unionCard (v D) (w D))
    (hf_le : ∀ D, unionCard (v D) (w D) ≤ F)
    (hK : ∀ D, 0 < K D) :
    Tendsto
      (fun D ↦ (∫ π, cMinHashOnePermEstimator (K D) (v D) (w D) π ∂(onePermMeasure D)) -
        jaccardVec (v D) (w D))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun D : ℕ ↦ ((F : ℝ) ^ 2) / (D : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (F : ℝ) ^ 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with D hD
  rw [Real.norm_eq_abs]
  calc
    |(∫ π, cMinHashOnePermEstimator (K D) (v D) (w D) π ∂(onePermMeasure D)) -
        jaccardVec (v D) (w D)|
      ≤ ((unionCard (v D) (w D) : ℝ) ^ 2) / (D : ℝ) :=
        cMinHashOnePermEstimator_bias_le (hf_pos D hD) (hK D)
    _ ≤ ((F : ℝ) ^ 2) / (D : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
        have hF : (unionCard (v D) (w D) : ℝ) ≤ (F : ℝ) := by exact_mod_cast hf_le D
        nlinarith [Nat.cast_nonneg (α := ℝ) (unionCard (v D) (w D))]

end AsymptoticBias

section CounterexamplesAndWitnesses

/-- The `D = 3` binary vector `\bm v = (1, 1, 0)` used for the finite-`D` bias witness and
Theorem 3.1 counterexamples (`\bm x = (O, \times, -)`). -/
private def exV3 : Fin 3 → Bool := ![true, true, false]

/-- The `D = 3` binary vector `\bm w = (1, 0, 0)` (`a = 1, f = 2, J = 1/2`). -/
private def exW3 : Fin 3 → Bool := ![true, false, false]

private theorem exV3_support : support exV3 = {0, 1} := by
  ext i; fin_cases i <;> simp [exV3]

private theorem exW3_support : support exW3 = {0} := by
  ext i; fin_cases i <;> simp [exW3]

private theorem ex3_locSet_O : locSet exV3 exW3 .O = {0} := by
  rw [locSet_O_eq, exV3_support, exW3_support]; decide

private theorem ex3_locSet_X : locSet exV3 exW3 .X = {1} := by
  rw [locSet_X_eq, exV3_support, exW3_support]; decide

private theorem ex3_locSet_dash : locSet exV3 exW3 .dash = {2} := by
  rw [locSet_dash_eq, exV3_support, exW3_support]; decide

private theorem ex3_commonCard : commonCard exV3 exW3 = 1 := by
  rw [← card_locSet_O, ex3_locSet_O]; rfl

private theorem ex3_unionCard : unionCard exV3 exW3 = 2 := by
  rw [unionCard_eq, exV3_support, exW3_support]; decide

private theorem ex3_jaccard : jaccardVec exV3 exW3 = 1 / 2 := by
  rw [jaccardVec_eq_div (by rw [ex3_unionCard]; omega), ex3_commonCard, ex3_unionCard]; norm_num

private theorem circShift3_1_0 : circShift 3 1 0 = 1 := by ext; simp
private theorem circShift3_1_1 : circShift 3 1 1 = 2 := by ext; simp
private theorem circShift3_1_2 : circShift 3 1 2 = 0 := by ext; simp

private theorem circShift3_1_symm_0 : (circShift 3 1).symm 0 = 2 := by ext; simp
private theorem circShift3_1_symm_1 : (circShift 3 1).symm 1 = 0 := by ext; simp
private theorem circShift3_1_symm_2 : (circShift 3 1).symm 2 = 1 := by ext; simp

/-- On `D = 3`, `exV3 = (1,1,0)`, `exW3 = (1,0,0)`, `k = 1`, C-MinHash-$(\pi,\pi)$ collides for
every permutation `\pi \ne 1`, giving exact collision probability `5/6`. -/
private theorem ex3_collisionProb :
    ∫ π, collisionInd (cMinHashOnePermVal 1 π exV3) (cMinHashOnePermVal 1 π exW3)
        ∂(onePermMeasure 3) = 5 / 6 := by
  rw [onePermMeasure_eq_discreteUniform]
  simp_rw [collisionInd_eq_ite]
  rw [integral_discreteUniform_ite, Fintype.card_perm, Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) ↦
        cMinHashOnePermVal 1 π exV3 = cMinHashOnePermVal 1 π exW3) =
      Finset.univ.erase (1 : Equiv.Perm (Fin 3)) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [cMinHashOnePerm_eq_iff_exists_collEvent (by rw [ex3_unionCard]; omega) 1 π]
    -- Translate `collEvent` on `D = 3` into an explicit condition on `π`.
    have hiff_π : (∃ j i : Fin 3, collEvent exV3 exW3 1 j i π) ↔
        π ((circShift 3 1).symm (π 0)) ≤ π ((circShift 3 1).symm (π 1)) := by
      have hmin_iff : ∀ t : Fin 3, t ∉ mBackCompl exV3 exW3 1 π ↔
          t = (circShift 3 1).symm (π 0) ∨ t = (circShift 3 1).symm (π 1) := by
        intro t
        rw [mem_mBackCompl, ex3_locSet_dash, Finset.mem_singleton]
        constructor
        · intro h
          have hu : π.symm (circShift 3 1 t) = 0 ∨ π.symm (circShift 3 1 t) = 1 := by
            generalize hx : π.symm (circShift 3 1 t) = x
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx h
          rcases hu with h0 | h1
          · left; exact (Equiv.eq_symm_apply _).mpr ((Equiv.symm_apply_eq π).mp h0)
          · right; exact (Equiv.eq_symm_apply _).mpr ((Equiv.symm_apply_eq π).mp h1)
        · rintro (rfl | rfl) <;> simp
      constructor
      · rintro ⟨j, i, hij, hmin, hiO⟩
        rw [ex3_locSet_O, Finset.mem_singleton] at hiO
        have hi0 : i = (circShift 3 1).symm (π 0) :=
          (Equiv.eq_symm_apply _).mpr ((Equiv.symm_apply_eq π).mp hiO)
        rw [← hi0, hij]
        exact hmin ((circShift 3 1).symm (π 1)) ((hmin_iff _).mpr (Or.inr rfl))
      · intro hle
        refine ⟨π ((circShift 3 1).symm (π 0)), (circShift 3 1).symm (π 0), rfl, ?_, ?_⟩
        · intro t ht
          rcases (hmin_iff t).mp ht with rfl | rfl
          · exact le_rfl
          · exact hle
        · rw [ex3_locSet_O, Finset.mem_singleton]; simp
    rw [hiff_π]
    -- Case-split on the 6 permutations of `Fin 3`.
    have h01 : π 0 ≠ π 1 := fun h ↦ absurd (π.injective h) (by decide)
    have h02 : π 0 ≠ π 2 := fun h ↦ absurd (π.injective h) (by decide)
    have h12 : π 1 ≠ π 2 := fun h ↦ absurd (π.injective h) (by decide)
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    rcases hfin3 (π 0) with hp0 | hp0 | hp0 <;>
      rcases hfin3 (π 1) with hp1 | hp1 | hp1 <;>
      rcases hfin3 (π 2) with hp2 | hp2 | hp2
    all_goals try exact absurd (hp0.trans hp1.symm) h01
    all_goals try exact absurd (hp0.trans hp2.symm) h02
    all_goals try exact absurd (hp1.trans hp2.symm) h12
    · -- `π = id`
      have hid : π = 1 := by
        ext x; fin_cases x <;> simp [hp0, hp1, hp2]
      simp [hid, circShift3_1_symm_0, circShift3_1_symm_1]
    · -- `(0, 2, 1)`
      have hne : π ≠ 1 := fun h ↦ by rw [h] at hp1; exact absurd hp1 (by decide)
      simp [hne, hp0, hp1, hp2, circShift3_1_symm_0, circShift3_1_symm_2]
    · -- `(1, 0, 2)`
      have hne : π ≠ 1 := fun h ↦ by rw [h] at hp0; exact absurd hp0 (by decide)
      simp [hne, hp0, hp1, hp2, circShift3_1_symm_1, circShift3_1_symm_0]
    · -- `(1, 2, 0)`
      have hne : π ≠ 1 := fun h ↦ by rw [h] at hp0; exact absurd hp0 (by decide)
      simp [hne, hp0, hp1, circShift3_1_symm_1, circShift3_1_symm_2]
    · -- `(2, 0, 1)`
      have hne : π ≠ 1 := fun h ↦ by rw [h] at hp0; exact absurd hp0 (by decide)
      simp [hne, hp0, hp1, hp2, circShift3_1_symm_2, circShift3_1_symm_0]
    · -- `(2, 1, 0)`
      have hne : π ≠ 1 := fun h ↦ by rw [h] at hp0; exact absurd hp0 (by decide)
      simp [hne, hp0, hp1, circShift3_1_symm_2, circShift3_1_symm_1]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  norm_num

/-- **Section 3 bias witness (`main.tex:272-274`)**: C-MinHash-$(\pi,\pi)$ is strictly biased for
finite `D`. At `D = 3, K = 1`, `\bm v = (1, 1, 0)`, `\bm w = (1, 0, 0)`, the true Jaccard
similarity is `1/2`, whereas `\mathbb{E}[\hat J_{\pi,\pi}] = 5/6`. -/
theorem cMinHashOnePermEstimator_biased_example :
    ∃ (v w : Fin 3 → Bool),
      0 < unionCard v w ∧
      (∫ π, cMinHashOnePermEstimator 1 v w π ∂(onePermMeasure 3)) = 5 / 6 ∧
      jaccardVec v w = 1 / 2 ∧
      (∫ π, cMinHashOnePermEstimator 1 v w π ∂(onePermMeasure 3)) ≠ jaccardVec v w := by
  refine ⟨exV3, exW3, by rw [ex3_unionCard]; omega, ?_, ex3_jaccard, ?_⟩
  · rw [cMinHashOnePermEstimator_expect_eq_avg, Fin.sum_univ_one]
    simpa using ex3_collisionProb
  · rw [cMinHashOnePermEstimator_expect_eq_avg, Fin.sum_univ_one, ex3_jaccard]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, div_one, one_mul, ex3_collisionProb]
    norm_num

/-- Helper: exact `classCounts` for `(exV3, exW3, k = 1)` at `j = 0, 1, 2`. -/
private theorem ex3_classCounts (j : Fin 3) (c : Side × LocType) :
    classCounts exV3 exW3 1 j c =
      match j, c with
      | 0, (.plus, .O) => 1
      | 0, (.plus, .X) => 1
      | 0, (.minus, .dash) => 1
      | 1, (.minus, .O) => 1
      | 1, (.plus, .X) => 1
      | 1, (.minus, .dash) => 1
      | 2, (.minus, .O) => 1
      | 2, (.minus, .X) => 1
      | 2, (.minus, .dash) => 1
      | _, _ => 0 := by
  rw [classCounts_eq]
  rcases c with ⟨s, q⟩
  cases s <;> cases q
  · have hcell : cell exV3 exW3 1 j (.minus, .O) =
        Finset.univ.filter fun i : Fin 3 ↦ (i.val + 1) % 3 ≤ j.val ∧ i = 0 := by
      ext i
      simp [mem_cell, ← mem_locSet, ex3_locSet_O, Fin.le_def]
    rw [hcell]; fin_cases j <;> decide
  · have hcell : cell exV3 exW3 1 j (.minus, .X) =
        Finset.univ.filter fun i : Fin 3 ↦ (i.val + 1) % 3 ≤ j.val ∧ i = 1 := by
      ext i
      simp [mem_cell, ← mem_locSet, ex3_locSet_X, Fin.le_def]
    rw [hcell]; fin_cases j <;> decide
  · have hcell : cell exV3 exW3 1 j (.minus, .dash) =
        Finset.univ.filter fun i : Fin 3 ↦ (i.val + 1) % 3 ≤ j.val ∧ i = 2 := by
      ext i
      simp [mem_cell, ← mem_locSet, ex3_locSet_dash, Fin.le_def]
    rw [hcell]; fin_cases j <;> decide
  · have hcell : cell exV3 exW3 1 j (.plus, .O) =
        Finset.univ.filter fun i : Fin 3 ↦ j.val < (i.val + 1) % 3 ∧ i = 0 := by
      ext i
      simp [mem_cell, ← mem_locSet, ex3_locSet_O, Fin.lt_def]
    rw [hcell]; fin_cases j <;> decide
  · have hcell : cell exV3 exW3 1 j (.plus, .X) =
        Finset.univ.filter fun i : Fin 3 ↦ j.val < (i.val + 1) % 3 ∧ i = 1 := by
      ext i
      simp [mem_cell, ← mem_locSet, ex3_locSet_X, Fin.lt_def]
    rw [hcell]; fin_cases j <;> decide
  · have hcell : cell exV3 exW3 1 j (.plus, .dash) =
        Finset.univ.filter fun i : Fin 3 ↦ j.val < (i.val + 1) % 3 ∧ i = 2 := by
      ext i
      simp [mem_cell, ← mem_locSet, ex3_locSet_dash, Fin.lt_def]
    rw [hcell]; fin_cases j <;> decide

/-- Helper: characterizing `thetaDomain exV3 exW3 1 j` as 3 single-hot vectors for `j : Fin 3`. -/
private theorem ex3_thetaDomain_eq (j : Fin 3) :
    thetaDomain exV3 exW3 1 j =
      match j with
      | 0 => {Pi.single (.plus, .O) 1, Pi.single (.plus, .X) 1, Pi.single (.minus, .dash) 1}
      | 1 => {Pi.single (.minus, .O) 1, Pi.single (.plus, .X) 1, Pi.single (.minus, .dash) 1}
      | 2 => {Pi.single (.minus, .O) 1, Pi.single (.minus, .X) 1, Pi.single (.minus, .dash) 1} := by
  have h31 : 3 - unionCard exV3 exW3 = 1 := by rw [ex3_unionCard]
  have hmem_single : ∀ (z : Side × LocType → ℕ),
      (∑ c, z c = 1) ↔ ∃ c₀ : Side × LocType, z = Pi.single c₀ 1 := by
    intro z
    constructor
    · intro hsum
      have hex : ∃ c₀ ∈ (Finset.univ : Finset (Side × LocType)), 0 < z c₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ c : Side × LocType, z c = 0 :=
          Finset.sum_eq_zero fun c hc ↦ Nat.le_zero.mp (hall c hc)
        omega
      obtain ⟨c₀, _, hc₀⟩ := hex
      refine ⟨c₀, ?_⟩
      have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ c₀)
      have hz1 : z c₀ = 1 := by omega
      have hrest : ∑ c ∈ Finset.univ.erase c₀, z c = 0 := by omega
      ext c
      by_cases hc : c = c₀
      · subst hc; simp [hz1]
      · simp only [Pi.single_eq_of_ne hc]
        exact (Finset.sum_eq_zero_iff.mp hrest) c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    · rintro ⟨c₀, rfl⟩; simp
  fin_cases j <;>
    (ext z
     rw [mem_thetaDomain, h31, hmem_single]
     simp only [Finset.mem_insert, Finset.mem_singleton]
     constructor
     · rintro ⟨⟨c₀, rfl⟩, hle⟩
       have hc0 := hle c₀
       simp only [Pi.single_eq_same] at hc0
       rcases c₀ with ⟨s, q⟩
       cases s <;> cases q <;> simp [ex3_classCounts] at hc0 ⊢
     · rintro (rfl | rfl | rfl)
       all_goals refine ⟨⟨_, rfl⟩, fun c ↦ ?_⟩
       all_goals rcases c with ⟨s, q⟩; cases s <;> cases q <;> simp [ex3_classCounts])

/-- Helper: `hyperProb exV3 exW3 1 j z = 1 / 3` for every `z ∈ thetaDomain exV3 exW3 1 j`. -/
private theorem ex3_hyperProb (j : Fin 3) {z : Side × LocType → ℕ}
    (hz : z ∈ thetaDomain exV3 exW3 1 j) :
    hyperProb exV3 exW3 1 j z = 1 / 3 := by
  rw [hyperProb_eq_of_mem hz, ex3_unionCard]
  have hprod : ∏ c : Side × LocType, ((classCounts exV3 exW3 1 j c).choose (z c) : ℝ) = 1 := by
    refine Finset.prod_eq_one fun c _ ↦ ?_
    have hle := (mem_thetaDomain.mp hz).2 c
    have hbound : classCounts exV3 exW3 1 j c ≤ 1 := by
      rcases c with ⟨s, q⟩; fin_cases j <;> cases s <;> cases q <;> simp [ex3_classCounts]
    have h01 : classCounts exV3 exW3 1 j c = 0 ∨ classCounts exV3 exW3 1 j c = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0] at hle ⊢; have hz0 : z c = 0 := by omega
      rw [hz0]; norm_num
    · rw [h1] at hle ⊢
      have hz01 : z c = 0 ∨ z c = 1 := by omega
      rcases hz01 with hz0 | hz1
      · rw [hz0]; norm_num
      · rw [hz1]; norm_num
  rw [hprod]; norm_num

/-- Helper: `theoremMeanM2Case1bOnlyRHS exV3 exW3 1 = 2 / 3`. -/
private theorem ex3_case1bOnly_eq : theoremMeanM2Case1bOnlyRHS exV3 exW3 1 = 2 / 3 := by
  have hrep : theoremMeanM2RHS exV3 exW3 1 = 5 / 6 := by
    rw [← cMinHashOnePerm_collisionProb_eq (by rw [ex3_unionCard]; omega) 1, ex3_collisionProb]
  have hdiff : theoremMeanM2Case1bOnlyRHS exV3 exW3 1 - theoremMeanM2RHS exV3 exW3 1 =
      -(1 / 6) := by
    rw [theoremMeanM2Case1bOnlyRHS_eq, theoremMeanM2RHS_eq, ← Finset.sum_sub_distrib]
    have hterm_j : ∀ j : Fin 3,
        (∑ z ∈ thetaDomain exV3 exW3 1 j,
          hyperProb exV3 exW3 1 j z *
            ((∑ q : LocType, psiLiteral exV3 exW3 1 j z q) + case1bTerm exV3 exW3 1 j z)) -
        (∑ z ∈ thetaDomain exV3 exW3 1 j,
          hyperProb exV3 exW3 1 j z *
            ((∑ q : LocType, psi exV3 exW3 1 j z q) + case1bTerm exV3 exW3 1 j z)) =
        (1 / 3 : ℝ) * ∑ z ∈ thetaDomain exV3 exW3 1 j,
          (psiGtTermLiteral exV3 exW3 1 j z .dash - psiGtTerm exV3 exW3 1 j z .dash) := by
      intro j
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [ex3_hyperProb j hz, ← mul_sub]
      congr 1
      have hqsub : (∑ q : LocType, psiLiteral exV3 exW3 1 j z q) -
            (∑ q : LocType, psi exV3 exW3 1 j z q) =
          psiGtTermLiteral exV3 exW3 1 j z .dash - psiGtTerm exV3 exW3 1 j z .dash := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single LocType.dash]
        · rw [psiLiteral_eq, psi_eq]; ring
        · intro q _ hq
          rw [psiLiteral_eq, psi_eq, psiGtTermLiteral_eq, psiGtTerm_of_ne_dash _ _ _ _ _ hq]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, Fin.sum_univ_three]
    have hfilt0 :
        (locSet exV3 exW3 .dash).filter (fun i ↦ circShift 3 1 i < (0 : Fin 3)) = ∅ := by
      rw [ex3_locSet_dash]; ext i; simp
    have hfilt1 :
        (locSet exV3 exW3 .dash).filter (fun i ↦ circShift 3 1 i < (1 : Fin 3)) = {2} := by
      rw [ex3_locSet_dash]; ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, circShift3_1_2]; decide⟩⟩
    have hfilt2 :
        (locSet exV3 exW3 .dash).filter (fun i ↦ circShift 3 1 i < (2 : Fin 3)) = {2} := by
      rw [ex3_locSet_dash]; ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, circShift3_1_2]; decide⟩⟩
    have h0 : ∑ z ∈ thetaDomain exV3 exW3 1 0,
        (psiGtTermLiteral exV3 exW3 1 0 z .dash - psiGtTerm exV3 exW3 1 0 z .dash) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [psiGtTermLiteral_eq, psiGtTerm_dash, hfilt0]; simp
    have hsum_ne_dash : ∀ (g : LocType → ℝ),
        ∑ p ∈ Finset.univ.filter (· ≠ LocType.dash), g p = g .O + g .X := by
      intro g
      have hset : (Finset.univ.filter (· ≠ LocType.dash)) = {.O, .X} := by decide
      rw [hset, Finset.sum_pair (by decide)]
    have hsum3 : ∀ f : LocType → ℕ, ∑ q : LocType, f q = f .O + f .X + f .dash := fun f ↦ by
      have : (Finset.univ : Finset LocType) = {.O, .X, .dash} := by decide
      rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    have h1 : ∑ z ∈ thetaDomain exV3 exW3 1 1,
        (psiGtTermLiteral exV3 exW3 1 1 z .dash - psiGtTerm exV3 exW3 1 1 z .dash) = -(1 / 2) := by
      rw [ex3_thetaDomain_eq]
      have hd12 : (Pi.single (Side.minus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.plus, .X) 1 := fun h ↦ by
        have := congrFun h (.minus, .O); simp at this
      have hd13 : (Pi.single (Side.minus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.minus, .O); simp at this
      have hd23 : (Pi.single (Side.plus, LocType.X) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.plus, .X); simp at this
      rw [Finset.sum_insert (by simp [hd12, hd13]), Finset.sum_pair hd23]
      simp only [psiGtTermLiteral_eq, psiGtTerm_dash, hfilt1, Finset.sum_singleton]
      simp only [hsum_ne_dash, indHash_eq, circShift3_1_symm_1, ex3_locSet_O, ex3_locSet_X,
        ex3_locSet_dash, Finset.mem_singleton, ex3_classCounts, tildeP_dash, jStar_eq,
        remCount_O, remCount_X, remCount_dash, bZero_eq, ex3_commonCard, ex3_unionCard,
        hsum3, Pi.single_apply]
      norm_num
    have h2 : ∑ z ∈ thetaDomain exV3 exW3 1 2,
        (psiGtTermLiteral exV3 exW3 1 2 z .dash - psiGtTerm exV3 exW3 1 2 z .dash) = 0 := by
      rw [ex3_thetaDomain_eq]
      have hd12 : (Pi.single (Side.minus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .X) 1 := fun h ↦ by
        have := congrFun h (.minus, .O); simp at this
      have hd13 : (Pi.single (Side.minus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.minus, .O); simp at this
      have hd23 : (Pi.single (Side.minus, LocType.X) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.minus, .X); simp at this
      rw [Finset.sum_insert (by simp [hd12, hd13]), Finset.sum_pair hd23]
      simp only [psiGtTermLiteral_eq, psiGtTerm_dash, hfilt2, Finset.sum_singleton]
      simp only [hsum_ne_dash, indHash_eq, circShift3_1_symm_2, ex3_locSet_O, ex3_locSet_X,
        ex3_locSet_dash, Finset.mem_singleton, ex3_classCounts, tildeP_dash, jStar_eq,
        remCount_O, remCount_X, remCount_dash, bZero_eq, ex3_commonCard, ex3_unionCard,
        hsum3, Pi.single_apply]
      norm_num
    rw [h0, h1, h2]; norm_num
  linarith

/-- **Counterexample to literal `main.tex:290` (`q = 3, j > i^*` branch of Theorem 3.1)**:
even after restoring `j = i^*` in Case 1b, applying the `q \in \{1, 2\}` expression of
`main.tex:290` to `q = 3` gives `2/3 \ne 5/6` on `D = 3`, `\bm v = (1,1,0)`, `\bm w = (1,0,0)`,
`k = 1`. -/
theorem theorem_mean_M2_case3c_literal_false :
    ∃ (v w : Fin 3 → Bool),
      0 < unionCard v w ∧
      theoremMeanM2Case1bOnlyRHS v w 1 = 2 / 3 ∧
      (∫ π, collisionInd (cMinHashOnePermVal 1 π v) (cMinHashOnePermVal 1 π w)
          ∂(onePermMeasure 3)) = 5 / 6 ∧
      theoremMeanM2Case1bOnlyRHS v w 1 ≠
        ∫ π, collisionInd (cMinHashOnePermVal 1 π v) (cMinHashOnePermVal 1 π w)
          ∂(onePermMeasure 3) :=
  ⟨exV3, exW3, by rw [ex3_unionCard]; omega, ex3_case1bOnly_eq, ex3_collisionProb,
    by rw [ex3_case1bOnly_eq, ex3_collisionProb]; norm_num⟩

/-- **Counterexample to literal `main.tex:284-291` (Theorem 3.1 as printed)**:
omitting the `j = i^*` restriction on the Case 1b sum yields `4/3 > 1` (while the true expectation
is `5/6`) on `D = 3, \bm v = (1,1,0), \bm w = (1,0,0), k = 1`. -/
theorem theorem_mean_M2_literal_false :
    ∃ (v w : Fin 3 → Bool),
      0 < unionCard v w ∧
      theoremMeanM2LiteralRHS v w 1 = 4 / 3 ∧
      (∫ π, collisionInd (cMinHashOnePermVal 1 π v) (cMinHashOnePermVal 1 π w)
          ∂(onePermMeasure 3)) = 5 / 6 ∧
      theoremMeanM2LiteralRHS v w 1 ≠
        ∫ π, collisionInd (cMinHashOnePermVal 1 π v) (cMinHashOnePermVal 1 π w)
          ∂(onePermMeasure 3) := by
  have hdiff : theoremMeanM2LiteralRHS exV3 exW3 1 - theoremMeanM2Case1bOnlyRHS exV3 exW3 1 =
      2 / 3 := by
    rw [theoremMeanM2LiteralRHS_eq, theoremMeanM2Case1bOnlyRHS_eq, ← Finset.sum_sub_distrib]
    have hterm_j : ∀ j : Fin 3,
        (∑ z ∈ thetaDomain exV3 exW3 1 j,
          hyperProb exV3 exW3 1 j z *
            ((∑ q : LocType, psiLiteral exV3 exW3 1 j z q) +
              ∑ i ∈ locSet exV3 exW3 .O,
                (1 - (z (.minus, .O) : ℝ) /
                    (classCounts exV3 exW3 1 (circShift 3 1 i) (.minus, .O) : ℝ)) *
                  tildeP exV3 exW3 j z .O)) -
        (∑ z ∈ thetaDomain exV3 exW3 1 j,
          hyperProb exV3 exW3 1 j z *
            ((∑ q : LocType, psiLiteral exV3 exW3 1 j z q) + case1bTerm exV3 exW3 1 j z)) =
        (1 / 3 : ℝ) * ∑ z ∈ thetaDomain exV3 exW3 1 j,
          ((1 - (z (.minus, .O) : ℝ)) * tildeP exV3 exW3 j z .O -
            case1bTerm exV3 exW3 1 j z) := by
      intro j
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [ex3_hyperProb j hz, ← mul_sub]
      congr 1
      rw [ex3_locSet_O, Finset.sum_singleton, circShift3_1_0, ex3_classCounts]
      norm_num
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, Fin.sum_univ_three]
    have hsum3 : ∀ f : LocType → ℕ, ∑ q : LocType, f q = f .O + f .X + f .dash := fun f ↦ by
      have : (Finset.univ : Finset LocType) = {.O, .X, .dash} := by decide
      rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    have hc1b0 : ∀ z, case1bTerm exV3 exW3 1 0 z = 0 := fun z ↦ by
      rw [case1bTerm_eq, ex3_locSet_O]
      have : ({0} : Finset (Fin 3)).filter (fun i ↦ (0 : Fin 3) = circShift 3 1 i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; rw [circShift3_1_0]; decide
      rw [this]; simp
    have hc1b1 : ∀ z, case1bTerm exV3 exW3 1 1 z =
        (1 - (z (.minus, .O) : ℝ)) * tildeP exV3 exW3 1 z .O := fun z ↦ by
      rw [case1bTerm_eq, ex3_locSet_O]
      have : ({0} : Finset (Fin 3)).filter (fun i ↦ (1 : Fin 3) = circShift 3 1 i) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, circShift3_1_0]⟩⟩
      rw [this, Finset.sum_singleton, ex3_classCounts]; norm_num
    have hc1b2 : ∀ z, case1bTerm exV3 exW3 1 2 z = 0 := fun z ↦ by
      rw [case1bTerm_eq, ex3_locSet_O]
      have : ({0} : Finset (Fin 3)).filter (fun i ↦ (2 : Fin 3) = circShift 3 1 i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; rw [circShift3_1_0]; decide
      rw [this]; simp
    have h1 : ∑ z ∈ thetaDomain exV3 exW3 1 1,
        ((1 - (z (.minus, .O) : ℝ)) * tildeP exV3 exW3 1 z .O -
          case1bTerm exV3 exW3 1 1 z) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ by rw [hc1b1]; ring
    have h0 : ∑ z ∈ thetaDomain exV3 exW3 1 0,
        ((1 - (z (.minus, .O) : ℝ)) * tildeP exV3 exW3 0 z .O -
          case1bTerm exV3 exW3 1 0 z) = 2 := by
      rw [ex3_thetaDomain_eq]
      have hd12 : (Pi.single (Side.plus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.plus, .X) 1 := fun h ↦ by
        have := congrFun h (.plus, .O); simp at this
      have hd13 : (Pi.single (Side.plus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.plus, .O); simp at this
      have hd23 : (Pi.single (Side.plus, LocType.X) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.plus, .X); simp at this
      rw [Finset.sum_insert (by simp [hd12, hd13]), Finset.sum_pair hd23]
      simp only [hc1b0, sub_zero, tildeP_O, remCount_O, remCount_X, remCount_dash, bZero_eq,
        ex3_commonCard, ex3_unionCard, hsum3, Pi.single_apply]
      norm_num
    have h2 : ∑ z ∈ thetaDomain exV3 exW3 1 2,
        ((1 - (z (.minus, .O) : ℝ)) * tildeP exV3 exW3 2 z .O -
          case1bTerm exV3 exW3 1 2 z) = 0 := by
      rw [ex3_thetaDomain_eq]
      have hd12 : (Pi.single (Side.minus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .X) 1 := fun h ↦ by
        have := congrFun h (.minus, .O); simp at this
      have hd13 : (Pi.single (Side.minus, LocType.O) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.minus, .O); simp at this
      have hd23 : (Pi.single (Side.minus, LocType.X) 1 : Side × LocType → ℕ) ≠
          Pi.single (.minus, .dash) 1 := fun h ↦ by
        have := congrFun h (.minus, .X); simp at this
      rw [Finset.sum_insert (by simp [hd12, hd13]), Finset.sum_pair hd23]
      simp only [hc1b2, sub_zero, tildeP_O, remCount_O, remCount_X, remCount_dash, bZero_eq,
        ex3_commonCard, ex3_unionCard, hsum3, Pi.single_apply]
      norm_num
    rw [h0, h1, h2]; norm_num
  have hval : theoremMeanM2LiteralRHS exV3 exW3 1 = 4 / 3 := by
    have := ex3_case1bOnly_eq; linarith
  exact ⟨exV3, exW3, by rw [ex3_unionCard]; omega, hval, ex3_collisionProb,
    by rw [hval, ex3_collisionProb]; norm_num⟩

/-- Non-degenerate intended-domain joint witness for Theorem 2.1
(`cMinHashTwoPerm_variance_lt_minHash`):
on `D = 4, K = 2`, `\bm v = (1, 1, 1, 0)` and `\bm w = (1, 1, 0, 0)` satisfy `a = 2, f = 3`,
all three `LocType` classes nonempty, `J = 2/3 \in (0, 1)`, `2 \le K \le D`, and strict variance
reduction `\mathrm{Var}[\hat J_{\sigma,\pi}] < \mathrm{Var}[\hat J_{MH}]`. -/
theorem nonvacuity_two_perm_theorem :
    ∃ (v w : Fin 4 → Bool),
      0 < jaccardVec v w ∧ jaccardVec v w < 1 ∧
      (locSet v w .O).Nonempty ∧ (locSet v w .X).Nonempty ∧ (locSet v w .dash).Nonempty ∧
      variance (mΩ := ⊤) (cMinHashTwoPermEstimator 2 v w) (twoPermMeasure 4) <
        variance (mΩ := ⊤) (minHashEstimator 2 v w) (minHashMeasure 4 2) := by
  let v : Fin 4 → Bool := ![true, true, true, false]
  let w : Fin 4 → Bool := ![true, true, false, false]
  have hv : support v = {0, 1, 2} := by ext i; fin_cases i <;> simp [v]
  have hw : support w = {0, 1} := by ext i; fin_cases i <;> simp [w]
  have hO : locSet v w .O = {0, 1} := by rw [locSet_O_eq, hv, hw]; decide
  have hX : locSet v w .X = {2} := by rw [locSet_X_eq, hv, hw]; decide
  have hD : locSet v w .dash = {3} := by rw [locSet_dash_eq, hv, hw]; decide
  have ha : commonCard v w = 2 := by rw [← card_locSet_O, hO]; decide
  have hf : unionCard v w = 3 := by rw [unionCard_eq, hv, hw]; decide
  have hJ : jaccardVec v w = 2 / 3 := by
    rw [jaccardVec_eq_div (by rw [hf]; omega), ha, hf]; norm_num
  have hJ0 : 0 < jaccardVec v w := by rw [hJ]; norm_num
  have hJ1 : jaccardVec v w < 1 := by rw [hJ]; norm_num
  exact ⟨v, w, hJ0, hJ1, by rw [hO]; exact ⟨0, by simp⟩, by rw [hX]; exact ⟨2, by simp⟩,
    by rw [hD]; exact ⟨3, by simp⟩,
    cMinHashTwoPerm_variance_lt_minHash (by omega) (by omega) hJ0 hJ1⟩

/-- Non-degenerate intended-domain joint witness for Theorem 3.1 (`cMinHashOnePerm_collisionProb_eq`
and `cMinHashOnePermEstimator_expect_eq`) on `D = 4, K = 2`, `\bm v = (1, 1, 1, 0)`,
`\bm w = (1, 1, 0, 0)` with all three `LocType` classes nonempty. -/
theorem nonvacuity_mean_M2_theorem :
    ∃ (v w : Fin 4 → Bool),
      0 < unionCard v w ∧
      (locSet v w .O).Nonempty ∧ (locSet v w .X).Nonempty ∧ (locSet v w .dash).Nonempty ∧
      (∫ π, cMinHashOnePermEstimator 2 v w π ∂(onePermMeasure 4)) =
        (1 / (2 : ℝ)) * ∑ k : Fin 2, theoremMeanM2RHS v w (k.val + 1) := by
  let v : Fin 4 → Bool := ![true, true, true, false]
  let w : Fin 4 → Bool := ![true, true, false, false]
  have hv : support v = {0, 1, 2} := by ext i; fin_cases i <;> simp [v]
  have hw : support w = {0, 1} := by ext i; fin_cases i <;> simp [w]
  have hO : locSet v w .O = {0, 1} := by rw [locSet_O_eq, hv, hw]; decide
  have hX : locSet v w .X = {2} := by rw [locSet_X_eq, hv, hw]; decide
  have hD : locSet v w .dash = {3} := by rw [locSet_dash_eq, hv, hw]; decide
  have hf : unionCard v w = 3 := by rw [unionCard_eq, hv, hw]; decide
  have hfp : 0 < unionCard v w := by rw [hf]; omega
  refine ⟨v, w, hfp, by rw [hO]; exact ⟨0, by simp⟩, by rw [hX]; exact ⟨2, by simp⟩,
    by rw [hD]; exact ⟨3, by simp⟩, ?_⟩
  simpa using cMinHashOnePermEstimator_expect_eq hfp 2

end CounterexamplesAndWitnesses

end Papers.arxiv_2109_04595
