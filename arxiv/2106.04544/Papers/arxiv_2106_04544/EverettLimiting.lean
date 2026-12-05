module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.FaithfulModel

@[expose] public section

namespace Papers.arxiv_2106_04544

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

universe u v

variable {I : Type u}

section EverettLimiting

/-! ### Part 1: Finite-stage product-measure variance and Chebyshev concentration -/

/-- Exact total mass `1` of a product probability weight over `Fin n → ι`. -/
theorem prod_weight_sum_eq_one {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hsum : ∑ k : ι, w k = 1) :
    ∑ y : Fin n → ι, ∏ j : Fin n, w (y j) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hsum]

/-- Exact mean `n * p` of the empirical hit count `|{j : y j ∈ S}|` under a product
probability measure on `Fin n → ι` with single-trial hit probability `p = ∑_{k ∈ S} w k`. -/
theorem prod_weight_count_mean {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hsum : ∑ k : ι, w k = 1) (S : Finset ι) :
    ∑ y : Fin n → ι, (∏ j : Fin n, w (y j)) *
        ((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) =
      (n : ℝ) * (∑ k ∈ S, w k) := by
  have hcard : ∀ y : Fin n → ι,
      ((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) =
        ∑ j : Fin n, if y j ∈ S then (1 : ℝ) else 0 := by
    intro y
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [hcard]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin n,
      (∑ y : Fin n → ι, (∏ m : Fin n, w (y m)) * if y j ∈ S then (1 : ℝ) else 0) =
        ∑ k ∈ S, w k := by
    intro j
    have hsplit : ∀ y : Fin n → ι,
        (∏ m : Fin n, w (y m)) * (if y j ∈ S then (1 : ℝ) else 0) =
          (w (y j) * if y j ∈ S then (1 : ℝ) else 0) *
            ∏ m ∈ Finset.univ.erase j, w (y m) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ w (y m)) (Finset.mem_univ j)]
      ring
    simp_rw [hsplit]
    let e : (ι × ({m : Fin n // m ≠ j} → ι)) ≃ (Fin n → ι) :=
      (Equiv.piSplitAt j (fun _ ↦ ι)).symm
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hrest : ∀ a : ι, ∑ g : {m : Fin n // m ≠ j} → ι,
        ∏ m ∈ Finset.univ.erase j, w (e (a, g) m) = 1 := by
      intro a
      have hprod_eq : ∀ g : {m : Fin n // m ≠ j} → ι,
          ∏ m ∈ Finset.univ.erase j, w (e (a, g) m) =
            ∏ m : {m : Fin n // m ≠ j}, w (g m) := by
        intro g
        refine Finset.prod_bij (fun m hm ↦ ⟨m, (Finset.mem_erase.mp hm).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun m₁ _ m₂ _ h ↦ Subtype.ext_iff.mp h)
          (fun m _ ↦ ⟨m.1, Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩, rfl⟩)
          (fun m hm ↦ ?_)
        have hne : m ≠ j := (Finset.mem_erase.mp hm).1
        dsimp only [e]
        rw [Equiv.piSplitAt_symm_apply]
        split_ifs with h
        · exact False.elim (hne h)
        · rfl
      simp_rw [hprod_eq, ← Fintype.prod_sum, hsum, Finset.prod_const_one]
    have hinner : ∀ a : ι,
        (∑ g : {m : Fin n // m ≠ j} → ι,
          (w (e (a, g) j) * if e (a, g) j ∈ S then (1 : ℝ) else 0) *
            ∏ m ∈ Finset.univ.erase j, w (e (a, g) m)) =
          w a * (if a ∈ S then (1 : ℝ) else 0) := by
      intro a
      have ha : ∀ g : {m : Fin n // m ≠ j} → ι, e (a, g) j = a := by
        intro g
        dsimp only [e]
        rw [Equiv.piSplitAt_symm_apply]
        split_ifs with h
        · rfl
        · exact False.elim (h rfl)
      simp_rw [ha]
      simp_rw [← Finset.mul_sum]
      rw [hrest a, mul_one]
    simp_rw [hinner, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact variance `n * p * (1 - p)` of the empirical hit count `|{j : y j ∈ S}|` under a
product probability measure on `Fin n → ι`. -/
theorem prod_weight_count_variance {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hsum : ∑ k : ι, w k = 1) (S : Finset ι) :
    ∑ y : Fin n → ι, (∏ j : Fin n, w (y j)) *
        (((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) -
          (n : ℝ) * (∑ k ∈ S, w k)) ^ 2 =
      (n : ℝ) * (∑ k ∈ S, w k) * (1 - ∑ k ∈ S, w k) := by
  set p := ∑ k ∈ S, w k
  induction n with
  | zero =>
    simp
  | succ m ih =>
    let e : (ι × (Fin m → ι)) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (a : ι) (g : Fin m → ι),
        (∏ j : Fin (m + 1), w (e (a, g) j)) *
          (((Finset.univ.filter fun j : Fin (m + 1) ↦ e (a, g) j ∈ S).card : ℝ) -
            ((m + 1 : ℕ) : ℝ) * p) ^ 2 =
          w a * ((∏ j : Fin m, w (g j)) *
            ((((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p) +
              ((if a ∈ S then (1 : ℝ) else 0) - p)) ^ 2) := by
      intro a g
      have hprod : ∏ j : Fin (m + 1), w (e (a, g) j) =
          w a * ∏ j : Fin m, w (g j) := by
        rw [Fin.prod_univ_succ]
        rfl
      have hcard : ((Finset.univ.filter fun j : Fin (m + 1) ↦ e (a, g) j ∈ S).card : ℝ) =
          (if a ∈ S then (1 : ℝ) else 0) +
            ((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) := by
        have he0 : e (a, g) 0 = a := rfl
        have hesucc : ∀ j : Fin m, e (a, g) (Fin.succ j) = g j := fun _ ↦ rfl
        rw [Fin.univ_succ, Finset.filter_cons, he0]
        split_ifs
        · rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
          have hcard_eq : (Finset.univ.filter ((fun j ↦ e (a, g) j ∈ S) ∘
              (⟨Fin.succ, Fin.succ_injective m⟩ : Fin m ↪ Fin (m + 1)))).card =
              (Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card := by
            congr 1
          rw [hcard_eq]
          push_cast
          ring
        · rw [Finset.filter_map, Finset.card_map]
          have hcard_eq : (Finset.univ.filter ((fun j ↦ e (a, g) j ∈ S) ∘
              (⟨Fin.succ, Fin.succ_injective m⟩ : Fin m ↪ Fin (m + 1)))).card =
              (Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card := by
            congr 1
          rw [hcard_eq]
          ring
      rw [hprod, hcard]
      push_cast
      ring_nf
    simp_rw [hstep, ← Finset.mul_sum]
    have hexpand : ∀ a : ι,
        (∑ g : Fin m → ι, (∏ j : Fin m, w (g j)) *
          ((((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p) +
            ((if a ∈ S then (1 : ℝ) else 0) - p)) ^ 2) =
          (∑ g : Fin m → ι, (∏ j : Fin m, w (g j)) *
            (((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p) ^ 2) +
          2 * ((if a ∈ S then (1 : ℝ) else 0) - p) *
            (∑ g : Fin m → ι, (∏ j : Fin m, w (g j)) *
              (((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p)) +
          ((if a ∈ S then (1 : ℝ) else 0) - p) ^ 2 *
            (∑ g : Fin m → ι, ∏ j : Fin m, w (g j)) := by
      intro a
      have hsq : ∀ g : Fin m → ι,
          (∏ j : Fin m, w (g j)) *
            ((((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p) +
              ((if a ∈ S then (1 : ℝ) else 0) - p)) ^ 2 =
            (∏ j : Fin m, w (g j)) *
              (((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p) ^ 2 +
            2 * ((if a ∈ S then (1 : ℝ) else 0) - p) *
              ((∏ j : Fin m, w (g j)) *
                (((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p)) +
            ((if a ∈ S then (1 : ℝ) else 0) - p) ^ 2 * (∏ j : Fin m, w (g j)) := by
        intro g
        ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmean0 : (∑ g : Fin m → ι, (∏ j : Fin m, w (g j)) *
        (((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p)) = 0 := by
      have hsub : ∀ g : Fin m → ι,
          (∏ j : Fin m, w (g j)) *
            (((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) - (m : ℝ) * p) =
            (∏ j : Fin m, w (g j)) *
              ((Finset.univ.filter fun j : Fin m ↦ g j ∈ S).card : ℝ) -
              ((m : ℝ) * p) * (∏ j : Fin m, w (g j)) := by
        intro g; ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        prod_weight_count_mean w hsum S, prod_weight_sum_eq_one w hsum]
      simp [p]
    simp_rw [hexpand, ih, hmean0, prod_weight_sum_eq_one w hsum, mul_zero, add_zero, mul_one]
    have hbernoulli : ∑ a : ι, w a * ((if a ∈ S then (1 : ℝ) else 0) - p) ^ 2 = p * (1 - p) := by
      have hsq' : ∀ a : ι,
          w a * ((if a ∈ S then (1 : ℝ) else 0) - p) ^ 2 =
            (1 - 2 * p) * (w a * if a ∈ S then (1 : ℝ) else 0) + p ^ 2 * w a := by
        intro a
        split_ifs <;> ring
      simp_rw [hsq', Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      have hsumS : (∑ a : ι, w a * if a ∈ S then (1 : ℝ) else 0) = p := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, p]
      rw [hsumS]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, hbernoulli]
    push_cast
    ring

/-- **Finite-stage Chebyshev concentration**: for any `n ≥ 1` and `ε > 0`, the product-measure
probability of deviating from the quantum probability `p = ∑_{k ∈ S} w k` by at least `ε`
is bounded by `1 / (4 * n * ε ^ 2)`. -/
theorem prod_weight_chebyshev_le {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k : ι, w k = 1)
    (S : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n → ι ↦
        ε ≤ |((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) / (n : ℝ) -
          ∑ k ∈ S, w k|),
      ∏ j : Fin n, w (y j)) ≤ 1 / (4 * (n : ℝ) * ε ^ 2) := by
  set p := ∑ k ∈ S, w k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hvar := prod_weight_count_variance (n := n) w hsum S
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg fun k _ ↦ hw k
  have hp_le_one : p ≤ 1 := hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) (fun k _ _ ↦ hw k)
  have hp_quarter : p * (1 - p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  let bad := Finset.univ.filter (fun y : Fin n → ι ↦
    ε ≤ |((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) / (n : ℝ) - p|)
  have hmarkov : ((n : ℝ) ^ 2 * ε ^ 2) *
      (∑ y ∈ bad, ∏ j : Fin n, w (y j)) ≤ (n : ℝ) * p * (1 - p) := by
    rw [Finset.mul_sum, ← hvar]
    calc
      (∑ y ∈ bad, ((n : ℝ) ^ 2 * ε ^ 2) * ∏ j : Fin n, w (y j))
        ≤ ∑ y ∈ bad, (∏ j : Fin n, w (y j)) *
            (((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p) ^ 2 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy_dev := (Finset.mem_filter.mp hy).2
          have hprod_nn : 0 ≤ ∏ j : Fin n, w (y j) := Finset.prod_nonneg fun j _ ↦ hw (y j)
          have hdiff : ((n : ℝ) * ε) ^ 2 ≤
              (((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p) ^ 2 := by
            have h1 : (n : ℝ) * ε ≤
                |((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p| := by
              have hmul := mul_le_mul_of_nonneg_left hy_dev hn_pos.le
              have habs_eq : (n : ℝ) * |((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) /
                  (n : ℝ) - p| =
                  |((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p| := by
                rw [← abs_of_pos hn_pos, ← abs_mul, mul_sub, abs_of_pos hn_pos,
              mul_div_cancel₀ _ hn_pos.ne']
              rwa [habs_eq] at hmul
            calc
              ((n : ℝ) * ε) ^ 2 ≤
                  |((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p| ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
              _ = (((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p) ^ 2 :=
                sq_abs _
          calc
            (n : ℝ) ^ 2 * ε ^ 2 * ∏ j : Fin n, w (y j)
              = (∏ j : Fin n, w (y j)) * ((n : ℝ) * ε) ^ 2 := by ring
            _ ≤ (∏ j : Fin n, w (y j)) *
                  (((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p) ^ 2 :=
                mul_le_mul_of_nonneg_left hdiff hprod_nn
      _ ≤ ∑ y : Fin n → ι, (∏ j : Fin n, w (y j)) *
            (((Finset.univ.filter fun j : Fin n ↦ y j ∈ S).card : ℝ) - (n : ℝ) * p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
            (fun y _ _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ hw (y j)) (sq_nonneg _))
  calc
    (∑ y ∈ bad, ∏ j : Fin n, w (y j))
      ≤ ((n : ℝ) * p * (1 - p)) / ((n : ℝ) ^ 2 * ε ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
    _ ≤ ((n : ℝ) * (1 / 4)) / ((n : ℝ) ^ 2 * ε ^ 2) := by
          rw [mul_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp_quarter hn_pos.le) (by positivity)
    _ = 1 / (4 * (n : ℝ) * ε ^ 2) := by
          field_simp [hn_pos.ne', hε.ne']

/-! ### Part 2: General stagewise finite-support Loeb probability measures -/

section StageFintypeLoeb

variable {U : Ultrafilter I} {α : Type*}

/-- Canonical stagewise representative `I → Set α` of an internal subset `E : U.InternalSet α`. -/
noncomputable def internalRep (E : U.InternalSet α) : I → Set α :=
  Quot.out E

lemma internalRep_coe (E : U.InternalSet α) :
    ((internalRep E : I → Set α) : U.InternalSet α) = E :=
  Quot.out_eq E

lemma internalSet_eq_of_toSet_eq' {E₁ E₂ : U.InternalSet α}
    (h : Ultrafilter.InternalSet.toSet U E₁ = Ultrafilter.InternalSet.toSet U E₂) :
    E₁ = E₂ := by
  classical
  refine Germ.inductionOn₂ E₁ E₂ (fun S₁ S₂ h ↦ ?_) h
  refine Germ.coe_eq.mpr ?_
  by_contra hnot
  have hne : ∀ᶠ i in U.toFilter, S₁ i ≠ S₂ i :=
    U.frequently_iff_eventually.mp (Filter.not_eventually.mp hnot)
  have hex : ∀ᶠ i in U.toFilter, ∃ x : α, x ∈ S₁ i ↔ x ∉ S₂ i := by
    refine hne.mono fun i hi ↦ ?_
    by_contra hall
    push Not at hall
    exact hi (Set.ext fun x ↦ by
      rcases hall x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact ⟨fun hx1 ↦ False.elim (h1 hx1), fun hx2 ↦ False.elim (h2 hx2)⟩)
  by_cases hne_α : Nonempty α
  · obtain ⟨x₀⟩ := hne_α
    let f : I → α :=
      fun i ↦ if h : ∃ x : α, x ∈ S₁ i ↔ x ∉ S₂ i then h.choose else x₀
    have hmem1 : ((f : Germ U.toFilter α) ∈
        Ultrafilter.InternalSet.toSet U ((S₁ : I → Set α) : U.InternalSet α)) ↔
        ((f : Germ U.toFilter α) ∈
        Ultrafilter.InternalSet.toSet U ((S₂ : I → Set α) : U.InternalSet α)) := by
      rw [h]
    rw [Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe,
      Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe] at hmem1
    have hspec : ∀ᶠ i in U.toFilter, f i ∈ S₁ i ↔ f i ∉ S₂ i :=
      hex.mono fun i hi ↦ by
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact hi.choose_spec
    by_cases h1 : ∀ᶠ i in U.toFilter, f i ∈ S₁ i
    · have h2 : ∀ᶠ i in U.toFilter, f i ∈ S₂ i := hmem1.mp h1
      obtain ⟨i, hs, hi1, hi2⟩ := (hspec.and (h1.and h2)).exists
      exact (hs.mp hi1) hi2
    · have hn1 : ∀ᶠ i in U.toFilter, f i ∉ S₁ i :=
        U.frequently_iff_eventually.mp (Filter.not_eventually.mp h1)
      have hn2 : ∀ᶠ i in U.toFilter, f i ∉ S₂ i := by
        have hnot2 : ¬ ∀ᶠ i in U.toFilter, f i ∈ S₂ i := fun h2 ↦ h1 (hmem1.mpr h2)
        exact U.frequently_iff_eventually.mp (Filter.not_eventually.mp hnot2)
      obtain ⟨i, hs, hni1, hni2⟩ := (hspec.and (hn1.and hn2)).exists
      exact hni1 (hs.mpr hni2)
  · obtain ⟨i, x, _⟩ := hex.exists
    exact hne_α ⟨x⟩

/-- Internal content on `InternalSubsetAlgebra U α` defined by stagewise finite supports
`supp i : Finset α` and nonnegative weights `w i : α → ℝ` summing to `1` at every stage. -/
noncomputable def internalFintypeContent (U : Ultrafilter I) (supp : I → Finset α)
    (w : I → α → ℝ) (hw_nn : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ i, ∑ x ∈ supp i, w i x = 1) :
    InternalRealContent U α := by
  classical
  exact
    { val := fun S ↦
        if hS : S ∈ InternalSubsetAlgebra U α then
          limUnder U.toFilter fun i ↦
            ∑ x ∈ (supp i).filter (· ∈ internalRep hS.choose i), w i x
        else 0
      nonneg := fun S hS ↦ (by
    rw [dite_eq_left_of_eq_true (eq_true hS)]
    let g : I → ℝ := fun i ↦ ∑ x ∈ (supp i).filter (· ∈ internalRep hS.choose i), w i x
    have hnn : ∀ i : I, 0 ≤ g i := fun i ↦ Finset.sum_nonneg fun x _ ↦ hw_nn i x
    have hle1 : ∀ i : I, g i ≤ 1 := fun i ↦
      hw_sum i ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ ↦ hw_nn i x)
    have hbd : Set.Icc (0 : ℝ) 1 ∈ Filter.map g U.toFilter := by
      change ∀ᶠ i in U.toFilter, g i ∈ Set.Icc 0 1
      filter_upwards with i
      exact ⟨hnn i, hle1 i⟩
    obtain ⟨r, _, hr⟩ :=
      isCompact_Icc.ultrafilter_le_nhds (U.map g) (Filter.le_principal_iff.mpr hbd)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_nhds_limUnder ⟨r, hr⟩) ?_
    filter_upwards with i
    exact hnn i)
      empty_eq := (by
    have hemp : (∅ : Set (Germ U.toFilter α)) ∈ InternalSubsetAlgebra U α :=
      (isSetRing_internalSubsetAlgebra U α).empty_mem
    rw [dite_eq_left_of_eq_true (eq_true hemp)]
    have hev0 : ∀ᶠ i in U.toFilter, internalRep hemp.choose i = ∅ := by
      have h1 : ∀ x : Germ U.toFilter α,
          x ∉ Ultrafilter.InternalSet.toSet U
            ((internalRep hemp.choose : I → Set α) : U.InternalSet α) := by
        intro x
        rw [internalRep_coe]
        exact Set.eq_empty_iff_forall_notMem.mp hemp.choose_spec.symm x
      by_contra hnot
      have hne : ∀ᶠ i in U.toFilter, (internalRep hemp.choose i).Nonempty :=
        (U.frequently_iff_eventually.mp (Filter.not_eventually.mp hnot)).mono
          fun _ hi ↦ Set.nonempty_iff_ne_empty.mpr hi
      by_cases hne_α : Nonempty α
      · obtain ⟨x₀⟩ := hne_α
        let f : I → α :=
          fun i ↦ if hi : (internalRep hemp.choose i).Nonempty then hi.choose else x₀
        apply h1 (f : Germ U.toFilter α)
        rw [Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe]
        exact hne.mono fun i hi ↦ by
          dsimp only [f]
          rw [dite_eq_left_of_eq_true (eq_true hi)]
          exact hi.choose_spec
      · obtain ⟨i, x, _⟩ := hne.exists
        exact hne_α ⟨x⟩
    have hcongr : ∀ᶠ i in U.toFilter,
        (∑ x ∈ (supp i).filter (· ∈ internalRep hemp.choose i), w i x) = 0 :=
      hev0.mono fun i hi ↦ by simp [hi]
    exact tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨0, tendsto_const_nhds.congr' (hcongr.mono fun _ h ↦ h.symm)⟩)
      (tendsto_const_nhds.congr' (hcongr.mono fun _ h ↦ h.symm)))
      union_eq := fun {S T} hS hT hdisj ↦ by
        have hST : S ∪ T ∈ InternalSubsetAlgebra U α :=
          (isSetRing_internalSubsetAlgebra U α).union_mem hS hT
        rw [dite_eq_left_of_eq_true (eq_true hST),
          dite_eq_left_of_eq_true (eq_true hS),
          dite_eq_left_of_eq_true (eq_true hT)]
        have hconv : ∀ E : U.InternalSet α, Tendsto (fun i ↦
            ∑ x ∈ (supp i).filter (· ∈ internalRep E i), w i x) U.toFilter
            (𝓝 (limUnder U.toFilter fun i ↦
              ∑ x ∈ (supp i).filter (· ∈ internalRep E i), w i x)) := by
          intro E
          let g : I → ℝ := fun i ↦ ∑ x ∈ (supp i).filter (· ∈ internalRep E i), w i x
          have hbd : Set.Icc (0 : ℝ) 1 ∈ Filter.map g U.toFilter := by
            change ∀ᶠ i in U.toFilter, g i ∈ Set.Icc 0 1
            filter_upwards with i
            exact ⟨Finset.sum_nonneg fun x _ ↦ hw_nn i x,
              hw_sum i ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun x _ _ ↦ hw_nn i x)⟩
          obtain ⟨r, _, hr⟩ :=
            isCompact_Icc.ultrafilter_le_nhds (U.map g) (Filter.le_principal_iff.mpr hbd)
          exact tendsto_nhds_limUnder ⟨r, hr⟩
        have hST_eq : Ultrafilter.InternalSet.toSet U hST.choose = S ∪ T := hST.choose_spec.symm
        have hS_eq : Ultrafilter.InternalSet.toSet U hS.choose = S := hS.choose_spec.symm
        have hT_eq : Ultrafilter.InternalSet.toSet U hT.choose = T := hT.choose_spec.symm
        have hunion_set :
            Ultrafilter.InternalSet.toSet U
              ((internalRep hST.choose : I → Set α) : U.InternalSet α) =
            Ultrafilter.InternalSet.toSet U
              (((internalRep hS.choose : I → Set α) : U.InternalSet α) ⊔
                ((internalRep hT.choose : I → Set α) : U.InternalSet α)) := by
          rw [internalRep_coe, internalRep_coe, internalRep_coe, hST_eq]
          ext x
          rw [Set.mem_union, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_sup_iff,
            ← Ultrafilter.InternalSet.mem_toSet_iff, ← Ultrafilter.InternalSet.mem_toSet_iff,
            hS_eq, hT_eq]
        have hbot_set :
            Ultrafilter.InternalSet.toSet U
              (((internalRep hS.choose : I → Set α) : U.InternalSet α) ⊓
                ((internalRep hT.choose : I → Set α) : U.InternalSet α)) =
            Ultrafilter.InternalSet.toSet U (⊥ : U.InternalSet α) := by
          ext x
          simp only [Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_inf_iff,
            Ultrafilter.not_internalMem_bot, iff_false, not_and]
          intro hxS hxT
          rw [internalRep_coe, ← Ultrafilter.InternalSet.mem_toSet_iff, hS_eq] at hxS
          rw [internalRep_coe, ← Ultrafilter.InternalSet.mem_toSet_iff, hT_eq] at hxT
          exact Set.disjoint_left.mp hdisj hxS hxT
        have hev_union : ∀ᶠ i in U.toFilter,
            internalRep hST.choose i = internalRep hS.choose i ∪ internalRep hT.choose i :=
          Germ.coe_eq.mp (internalSet_eq_of_toSet_eq' hunion_set)
        have hev_disj : ∀ᶠ i in U.toFilter,
            Disjoint (internalRep hS.choose i) (internalRep hT.choose i) :=
          (Germ.coe_eq.mp (internalSet_eq_of_toSet_eq' hbot_set)).mono
            fun _ hi ↦ Set.disjoint_iff_inter_eq_empty.mpr hi
        have hcongr : ∀ᶠ i in U.toFilter,
            (∑ x ∈ (supp i).filter (· ∈ internalRep hST.choose i), w i x) =
            (∑ x ∈ (supp i).filter (· ∈ internalRep hS.choose i), w i x) +
            (∑ x ∈ (supp i).filter (· ∈ internalRep hT.choose i), w i x) := by
          filter_upwards [hev_union, hev_disj] with i hu hd
          have hf_union :
              (supp i).filter (· ∈ internalRep hST.choose i) =
              (supp i).filter (· ∈ internalRep hS.choose i) ∪
              (supp i).filter (· ∈ internalRep hT.choose i) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_union, hu, Set.mem_union]
            tauto
          have hf_disj :
              Disjoint
                ((supp i).filter (· ∈ internalRep hS.choose i))
                ((supp i).filter (· ∈ internalRep hT.choose i)) := by
            rw [Finset.disjoint_left]
            intro x hxS hxT
            exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hxT).2
          rw [hf_union, Finset.sum_union hf_disj]
        exact tendsto_nhds_unique (hconv hST.choose)
          (((hconv hS.choose).add (hconv hT.choose)).congr' (hcongr.mono fun _ h ↦ h.symm)) }

/-- Loeb probability measure induced by stagewise finite supports and weights. -/
noncomputable def loebFintypeMeasure (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete)
    [Nonempty α] (supp : I → Finset α) (w : I → α → ℝ)
    (hw_nn : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ i, ∑ x ∈ supp i, w i x = 1) :
    @Measure (Germ U.toFilter α) (loebMeasurableSpace U α) :=
  loebMeasureOfInternalContent hU (internalFintypeContent U supp w hw_nn hw_sum)

theorem loebFintypeMeasure_internalSet (U : Ultrafilter I)
    (hU : U.toFilter.IsCountablyIncomplete)
    [Nonempty α] (supp : I → Finset α) (w : I → α → ℝ)
    (hw_nn : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ i, ∑ x ∈ supp i, w i x = 1)
    (E : U.InternalSet α) :
    loebFintypeMeasure U hU supp w hw_nn hw_sum (Ultrafilter.InternalSet.toSet U E) =
      ENNReal.ofReal (limUnder U.toFilter fun i ↦
        by classical exact ∑ x ∈ (supp i).filter (· ∈ internalRep E i), w i x) := by
  classical
  have hmem : Ultrafilter.InternalSet.toSet U E ∈ InternalSubsetAlgebra U α := ⟨E, rfl⟩
  rw [loebFintypeMeasure, loebMeasureOfInternalContent_apply hU _ hmem]
  congr 1
  dsimp only [internalFintypeContent]
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  have heq : hmem.choose = E := internalSet_eq_of_toSet_eq' hmem.choose_spec.symm
  exact congrArg (fun S : U.InternalSet α ↦ limUnder U.toFilter fun i ↦
    ∑ x ∈ (supp i).filter (· ∈ internalRep S i), w i x) heq

lemma infinitesimallyClose_real_const_iff (U : Ultrafilter I) (f : I → ℝ) (t : ℝ) :
    U.InfinitesimallyClose (f : Germ U.toFilter ℝ) (t : Germ U.toFilter ℝ) ↔
      ∀ ε > 0, ∀ᶠ i in U.toFilter, |f i - t| < ε := by
  rw [U.infinitesimallyClose_iff]
  constructor
  · rintro ⟨g, hfg, htg⟩ ε hε
    have hg : g = t := U.eq_of_mem_monadSet htg (U.const_mem_monadSet t)
    subst hg
    have ht := (U.coe_mem_monadSet_iff_tendsto_nhds f).mp hfg
    exact (Metric.tendsto_nhds.mp ht ε hε).mono fun i hi ↦ by simpa [Real.dist_eq] using hi
  · intro hall
    refine ⟨t, (U.coe_mem_monadSet_iff_tendsto_nhds f).mpr ?_, U.const_mem_monadSet t⟩
    exact Metric.tendsto_nhds.mpr fun ε hε ↦
      (hall ε hε).mono fun i hi ↦ by simpa [Real.dist_eq] using hi

end StageFintypeLoeb

/-! ### Part 3: Nonstandard Everett relative frequency theorem for repeated spin measurements -/

section HyperfiniteSpin

variable {U : Ultrafilter I}

/-- Count of `x`-spin up (`true`) outcomes in a finite `n`-trial binary record
`x : Fin n → Bool`. -/
def spinUpCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j = true).card

lemma spinUpCount_def {n : ℕ} (x : Fin n → Bool) :
    spinUpCount x = (Finset.univ.filter fun j : Fin n ↦ x j = true).card :=
  rfl

/-- Relative frequency `i_x / n` of `x`-spin up outcomes in a finite `n`-trial binary record. -/
noncomputable def spinFreq {n : ℕ} (x : Fin n → Bool) : ℝ :=
  (spinUpCount x : ℝ) / (n : ℝ)

lemma spinFreq_def {n : ℕ} (x : Fin n → Bool) :
    spinFreq x = (spinUpCount x : ℝ) / (n : ℝ) :=
  rfl

/-- Born probability weight `|α^{i_x} β^{n - i_x}|^2` of branch `x : Fin n → Bool` after `n`
independent measurements of `α |↑_x⟩ + β |↓_x⟩`. -/
noncomputable def spinBranchWeight (α β : ℂ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ‖α ^ spinUpCount x * β ^ (n - spinUpCount x)‖ ^ 2

lemma spinBranchWeight_def (α β : ℂ) {n : ℕ} (x : Fin n → Bool) :
    spinBranchWeight α β x = ‖α ^ spinUpCount x * β ^ (n - spinUpCount x)‖ ^ 2 :=
  rfl

theorem spinBranchWeight_eq_prod (α β : ℂ) {n : ℕ} (x : Fin n → Bool) :
    spinBranchWeight α β x =
      ∏ j : Fin n, if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2 := by
  dsimp only [spinBranchWeight]
  rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2,
    mul_comm (n - _) 2, pow_mul, pow_mul]
  have hup : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = true),
      if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2) = (‖α‖ ^ 2) ^ spinUpCount x := by
    calc
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = true),
          if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2)
        = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = true), ‖α‖ ^ 2 := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hxj : x j = true := (Finset.mem_filter.mp hj).2
          split_ifs
          rfl
      _ = (‖α‖ ^ 2) ^ spinUpCount x := Finset.prod_const _
  have hdown : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(x j = true)),
      if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2) = (‖β‖ ^ 2) ^ (n - spinUpCount x) := by
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ ¬(x j = true))).card =
        n - spinUpCount x := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun j ↦ x j = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      dsimp only [spinUpCount]
      omega
    calc
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(x j = true)),
          if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2)
        = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(x j = true)), ‖β‖ ^ 2 := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hxj : ¬(x j = true) := (Finset.mem_filter.mp hj).2
          split_ifs
          rfl
      _ = (‖β‖ ^ 2) ^ (Finset.univ.filter (fun j : Fin n ↦ ¬(x j = true))).card :=
          Finset.prod_const _
      _ = (‖β‖ ^ 2) ^ (n - spinUpCount x) := by rw [hcard]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ x j = true),
    hup, hdown]

/-- Embed a finite `n`-trial binary branch `x : Fin n → Bool` into `ℕ → Bool` by padding with
`false` beyond index `n`. -/
def padSpinBranch {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun k ↦ if h : k < n then x ⟨k, h⟩ else false

lemma padSpinBranch_def {n : ℕ} (x : Fin n → Bool) :
    padSpinBranch x = fun k ↦ if h : k < n then x ⟨k, h⟩ else false :=
  rfl

lemma padSpinBranch_apply {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    padSpinBranch x k = if h : k < n then x ⟨k, h⟩ else false :=
  rfl

/-- The hyperfinite set of `2^K` measurement branches inside `*(ℕ → Bool)`. -/
def hyperfiniteSpinBranches (K : I → ℕ) : Set (Germ U.toFilter (ℕ → Bool)) :=
  Ultrafilter.InternalSet.toSet U
    ((fun i ↦ {f : ℕ → Bool | ∀ k ≥ K i, f k = false}) : U.InternalSet (ℕ → Bool))

/-- Internal relative frequency `λ_b = i_b / K` on `*(ℕ → Bool)` at hypernatural length `K`. -/
noncomputable def internalSpinFreq (K : I → ℕ) :
    Germ U.toFilter (ℕ → Bool) → Germ U.toFilter ℝ :=
  fun b ↦ Germ.liftOn b
    (fun f ↦ ((fun i ↦ spinFreq (fun j : Fin (K i) ↦ f i j.1)) : Germ U.toFilter ℝ))
    (by
      intro f g hfg
      refine Germ.coe_eq.mpr ?_
      filter_upwards [hfg] with i hi
      congr 1
      ext j
      exact congrFun hi j.1)

/-- The event `{b ∈ 2^K : λ_b ≈ ‖α‖^2}` of branches exhibiting the Born relative frequency
up to an infinitesimal (`main.tex:471`). -/
def everettSpinTypicalSet (K : I → ℕ) (α : ℂ) : Set (Germ U.toFilter (ℕ → Bool)) :=
  {b ∈ hyperfiniteSpinBranches K |
    U.InfinitesimallyClose (internalSpinFreq K b) ((‖α‖ ^ 2 : ℝ) : Germ U.toFilter ℝ)}

/-- Stagewise finite support `2^{K_i}` of padded binary strings of length `K i`. -/
noncomputable def spinBranchSupport (K : I → ℕ) (i : I) : Finset (ℕ → Bool) := by
  classical
  exact Finset.univ.image (padSpinBranch (n := K i))

lemma spinBranchSupport_def (K : I → ℕ) (i : I) :
    spinBranchSupport K i = by classical exact Finset.univ.image (padSpinBranch (n := K i)) :=
  rfl

/-- Stagewise Born weight on `ℕ → Bool` supported on `spinBranchSupport K i`. -/
noncomputable def spinStageWeight (K : I → ℕ) (α β : ℂ) (i : I) (f : ℕ → Bool) : ℝ :=
  spinBranchWeight α β (fun j : Fin (K i) ↦ f j.1)

lemma spinStageWeight_def (K : I → ℕ) (α β : ℂ) (i : I) (f : ℕ → Bool) :
    spinStageWeight K α β i f = spinBranchWeight α β (fun j : Fin (K i) ↦ f j.1) :=
  rfl

lemma spinBranchSupport_sum (K : I → ℕ) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (i : I) :
    ∑ f ∈ spinBranchSupport K i, spinStageWeight K α β i f = 1 := by
  classical
  dsimp only [spinBranchSupport]
  rw [Finset.sum_image]
  · have heq : ∀ x : Fin (K i) → Bool,
        spinStageWeight K α β i (padSpinBranch x) = spinBranchWeight α β x := by
      intro x
      dsimp only [spinStageWeight]
      congr 1
      ext j
      dsimp only [padSpinBranch]
      split_ifs with h
      · rfl
      · exact False.elim (h j.2)
    simp_rw [heq, spinBranchWeight_eq_prod]
    exact prod_weight_sum_eq_one (fun b : Bool ↦ if b then ‖α‖ ^ 2 else ‖β‖ ^ 2) (by simp [hnorm])
  · intro x _ y _ hxy
    ext j
    have h := congrFun hxy j.1
    dsimp only [padSpinBranch] at h
    split_ifs at h with h1
    · exact h
    · exact False.elim (h1 j.2)

/-- Loeb probability measure `μ_L^{|ψ⟩}` on the hyperfinite branch space `2^K`. -/
noncomputable def everettSpinLoebMeasure (U : Ultrafilter I)
    (hU : U.toFilter.IsCountablyIncomplete)
    (K : I → ℕ) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    @Measure (Germ U.toFilter (ℕ → Bool)) (loebMeasurableSpace U (ℕ → Bool)) :=
  loebFintypeMeasure U hU (spinBranchSupport K) (spinStageWeight K α β)
    (fun _ _ ↦ sq_nonneg _) (spinBranchSupport_sum K hnorm)

/-- **Nonstandard Everett relative frequency theorem (`main.tex:470-472`)**:
for an infinite hypernatural `K ∈ *ℕ` and prepared qubit state `α |↑_x⟩ + β |↓_x⟩` with
`|α|^2 + |β|^2 = 1`, the Loeb measure `μ_L^{|ψ⟩}` assigns probability `1` to the set of
branches `{x ∈ 2^K : λ_x ≈ |α|^2}`. -/
theorem everett_hyperfinite_spin_relative_frequency
    (hU : U.toFilter.IsCountablyIncomplete) {K : I → ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    everettSpinLoebMeasure U hU K hnorm (everettSpinTypicalSet K α) = 1 := by
  classical
  let : MeasurableSpace (Germ U.toFilter (ℕ → Bool)) := loebMeasurableSpace U (ℕ → Bool)
  let μ := everettSpinLoebMeasure U hU K hnorm
  let E : ℕ → U.InternalSet (ℕ → Bool) := fun m ↦
    ((fun i ↦ {f : ℕ → Bool |
      (∀ k ≥ K i, f k = false) ∧
        |spinFreq (fun j : Fin (K i) ↦ f j.1) - ‖α‖ ^ 2| < 1 / ((m + 1 : ℕ) : ℝ)}) :
      U.InternalSet (ℕ → Bool))
  have htypical_eq : everettSpinTypicalSet K α =
      ⋂ m : ℕ, Ultrafilter.InternalSet.toSet U (E m) := by
    ext b
    refine Germ.inductionOn b fun f ↦ ?_
    change ((f : Germ U.toFilter (ℕ → Bool)) ∈ hyperfiniteSpinBranches K ∧
        U.InfinitesimallyClose
          ((fun i ↦ spinFreq (fun j : Fin (K i) ↦ f i j.1)) : Germ U.toFilter ℝ)
          ((‖α‖ ^ 2 : ℝ) : Germ U.toFilter ℝ)) ↔
      (f : Germ U.toFilter (ℕ → Bool)) ∈ ⋂ m : ℕ, Ultrafilter.InternalSet.toSet U (E m)
    simp only [hyperfiniteSpinBranches, E, Set.mem_iInter,
      Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe]
    rw [infinitesimallyClose_real_const_iff]
    constructor
    · rintro ⟨hbranch, hclose⟩ m
      have hm_pos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      filter_upwards [hbranch, hclose (1 / ((m + 1 : ℕ) : ℝ)) hm_pos] with i hbi hci
      exact ⟨hbi, hci⟩
    · intro hall
      refine ⟨?_, fun ε hε ↦ ?_⟩
      · filter_upwards [hall 0] with i hi
        exact hi.1
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        have hm' : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
          simpa [Nat.cast_add, Nat.cast_one] using hm
        filter_upwards [hall m] with i hi
        exact hi.2.trans hm'
  have hE_meas : ∀ m : ℕ, MeasurableSet (Ultrafilter.InternalSet.toSet U (E m)) :=
    fun m ↦ MeasurableSpace.measurableSet_generateFrom ⟨E m, rfl⟩
  have hE_anti : Antitone (fun m : ℕ ↦ Ultrafilter.InternalSet.toSet U (E m)) := by
    intro m n hmn b
    refine Germ.inductionOn b fun f hb ↦ ?_
    simp only [E, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe] at hb ⊢
    filter_upwards [hb] with i hi
    refine ⟨hi.1, hi.2.trans_le ?_⟩
    gcongr
  have hE_one : ∀ m : ℕ, μ (Ultrafilter.InternalSet.toSet U (E m)) = 1 := by
    intro m
    have happly := loebFintypeMeasure_internalSet U hU (spinBranchSupport K)
      (spinStageWeight K α β) (fun _ _ ↦ sq_nonneg _) (spinBranchSupport_sum K hnorm) (E m)
    change loebFintypeMeasure U hU (spinBranchSupport K) (spinStageWeight K α β)
      (fun _ _ ↦ sq_nonneg _) (spinBranchSupport_sum K hnorm)
      (Ultrafilter.InternalSet.toSet U (E m)) = 1
    rw [happly, ← ENNReal.ofReal_one]
    congr 1
    have hev_rep : ∀ᶠ i in U.toFilter,
        internalRep (E m) i = {f : ℕ → Bool |
          (∀ k ≥ K i, f k = false) ∧
            |spinFreq (fun j : Fin (K i) ↦ f j.1) - ‖α‖ ^ 2| < 1 / ((m + 1 : ℕ) : ℝ)} :=
      Germ.coe_eq.mp (internalRep_coe (E m))
    let w : Bool → ℝ := fun b ↦ if b then ‖α‖ ^ 2 else ‖β‖ ^ 2
    have hw_nn : ∀ b : Bool, 0 ≤ w b := by
      intro b; cases b <;> simp [w]
    have hw_sum : ∑ b : Bool, w b = 1 := by simp [w, hnorm]
    have hp_true : (∑ b ∈ ({true} : Finset Bool), w b) = ‖α‖ ^ 2 := by simp [w]
    have hlow : ∀ᶠ i in U.toFilter,
        1 - 1 / (4 * (K i : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) ≤
          ∑ f ∈ (spinBranchSupport K i).filter (· ∈ internalRep (E m) i),
            spinStageWeight K α β i f := by
      filter_upwards [hev_rep, tendsto_atTop.mp hK 1] with i hrep hKi
      have htot := spinBranchSupport_sum K hnorm i
      have hcompl :
          (∑ f ∈ (spinBranchSupport K i).filter (· ∉ internalRep (E m) i),
            spinStageWeight K α β i f) ≤
          1 / (4 * (K i : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
        have hsub :
            (spinBranchSupport K i).filter (· ∉ internalRep (E m) i) ⊆
            (Finset.univ.filter (fun x : Fin (K i) → Bool ↦
              1 / ((m + 1 : ℕ) : ℝ) ≤ |spinFreq x - ‖α‖ ^ 2|)).image padSpinBranch := by
          intro f hf
          obtain ⟨hf_supp, hf_not⟩ := Finset.mem_filter.mp hf
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf_supp
          refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, rfl⟩
          rw [hrep, Set.mem_ofPred_eq, not_and_or, not_lt] at hf_not
          rcases hf_not with hbad | hge
          · exfalso
            apply hbad
            intro k hk
            dsimp only [padSpinBranch]
            split_ifs with hlt
            · omega
            · rfl
          · have hrec : (fun j : Fin (K i) ↦ padSpinBranch x j.1) = x := by
              ext j; dsimp only [padSpinBranch]
              split_ifs with hlt
              · rfl
              · exact False.elim (hlt j.2)
            rwa [hrec] at hge
        have hcheb := prod_weight_chebyshev_le (n := K i) hKi hw_nn hw_sum ({true} : Finset Bool)
          (ε := 1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
        have hp_true' : (∑ b ∈ ({true} : Finset Bool), if b = true then ‖α‖ ^ 2 else ‖β‖ ^ 2) =
            ‖α‖ ^ 2 := by
          simp
        dsimp only [w] at hcheb
        simp_rw [hp_true'] at hcheb
        calc
          (∑ f ∈ (spinBranchSupport K i).filter (· ∉ internalRep (E m) i),
              spinStageWeight K α β i f)
            ≤ ∑ f ∈ (Finset.univ.filter (fun x : Fin (K i) → Bool ↦
                1 / ((m + 1 : ℕ) : ℝ) ≤ |spinFreq x - ‖α‖ ^ 2|)).image padSpinBranch,
              spinStageWeight K α β i f := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ ?_
              dsimp only [spinStageWeight, spinBranchWeight]
              exact sq_nonneg _
          _ = ∑ x ∈ Finset.univ.filter (fun x : Fin (K i) → Bool ↦
                1 / ((m + 1 : ℕ) : ℝ) ≤ |spinFreq x - ‖α‖ ^ 2|),
              spinBranchWeight α β x := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [spinStageWeight]
              congr 1; ext j; dsimp only [padSpinBranch]
              split_ifs with hlt
              · rfl
              · exact False.elim (hlt j.2)
            · intro x _ y _ hxy
              ext j; have h := congrFun hxy j.1
              dsimp only [padSpinBranch] at h
              split_ifs at h with hlt
              · exact h
              · exact False.elim (hlt j.2)
          _ ≤ 1 / (4 * (K i : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
            simp_rw [spinBranchWeight_eq_prod]
            dsimp only [spinFreq, spinUpCount]
            simp only [Finset.mem_singleton] at hcheb
            exact hcheb
      have hsplit := Finset.sum_filter_add_sum_filter_not (spinBranchSupport K i)
        (· ∈ internalRep (E m) i) (f := spinStageWeight K α β i)
      rw [htot] at hsplit
      linarith
    have hhigh : ∀ᶠ i in U.toFilter,
        (∑ f ∈ (spinBranchSupport K i).filter (· ∈ internalRep (E m) i),
          spinStageWeight K α β i f) ≤ 1 := by
      filter_upwards with i
      rw [← spinBranchSupport_sum K hnorm i]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (· ∈ internalRep (E m) i) (spinBranchSupport K i)) fun f _ _ ↦ ?_
      dsimp only [spinStageWeight, spinBranchWeight]
      exact sq_nonneg _
    have hlim_low : Tendsto (fun i ↦ 1 - 1 / (4 * (K i : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2))
        U.toFilter (𝓝 1) := by
      have hcast : Tendsto (fun i ↦ (K i : ℝ)) U.toFilter atTop :=
        tendsto_natCast_atTop_atTop.comp hK
      have hden : Tendsto (fun i ↦ 4 * (K i : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2)
          U.toFilter atTop :=
        (hcast.const_mul_atTop (by positivity)).atTop_mul_const (by positivity)
      have hzero : Tendsto (fun i ↦ 1 / (4 * (K i : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2))
          U.toFilter (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub hzero
    have hlim_val : Tendsto (fun i ↦
        ∑ f ∈ (spinBranchSupport K i).filter (· ∈ internalRep (E m) i),
          spinStageWeight K α β i f) U.toFilter (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨1, hlim_val⟩) hlim_val
  rw [htypical_eq, hE_anti.measure_iInter (fun m ↦ (hE_meas m).nullMeasurableSet)
    ⟨0, by rw [hE_one 0]; exact ENNReal.one_ne_top⟩, iInf_congr hE_one]
  exact iInf_const

end HyperfiniteSpin

end EverettLimiting

end Papers.arxiv_2106_04544

end
