module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.Shapley
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli Pair-Count Concentration and Beta-Integral Bounds

Supporting probability lemmas for the adversarial 2-to-1 minor construction (Section 5,
Theorem 23):
* Exact variance and Chebyshev tail bound for the count of `(b, b)` pairs in `2m` i.i.d.
  `Bernoulli(p)` bits (`bernoulliAverage_pair_tail_le`);
* Exact binomial probability `C(m, r) (q²)^r (1 - q²)^{m - r}` (`bernoulliAverage_pair_eq_choose`);
* Beta-integral upper bounds on `[1/2, 1]` and `[0, 1/2]` (`integral_half_one_pair_choose_le`,
  `integral_zero_half_pair_choose_le`);
* Coordinate marginalization for `bernoulliAverage` along an embedding
  (`bernoulliAverage_comp_emb`).
-/

namespace Papers.lipics_icalp_2021_37

open Finset Cslib.BitString MeasureTheory

public section

/-- Number of pairs `(2k, 2k+1)` in `y : Fin (2 * m) → Bool` equal to `(b, b)`. -/
@[expose] def pairMatchCount {m : ℕ} (y : Fin (2 * m) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin m =>
    y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b).card

/-- Cardinality characterization of `pairMatchCount`. -/
theorem pairMatchCount_eq_card {m : ℕ} (y : Fin (2 * m) → Bool) (b : Bool) :
    pairMatchCount y b =
      (Finset.univ.filter fun k : Fin m =>
        y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b).card :=
  rfl

/-- Reindexing equivalence `Fin (2 * m) ≃ Fin m × Bool`. -/
private def pairIdxEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Bool where
  toFun := fun i => (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  invFun := fun p => ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩
  left_inv := fun i => Fin.ext (by dsimp; by_cases h : i.1 % 2 = 1 <;> simp [h] <;> omega)
  right_inv := fun ⟨k, c⟩ => by
    cases c
    · simp
    · simp [Fin.ext_iff]; omega

/-- Equivalence between `Fin (2 * m) → Bool` and `Fin m → Bool × Bool`. -/
private def pairFunEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin m → Bool × Bool) where
  toFun := fun y k => (y ⟨2 * k.1, by omega⟩, y ⟨2 * k.1 + 1, by omega⟩)
  invFun := fun z i =>
    if i.1 % 2 = 0 then (z ⟨i.1 / 2, by omega⟩).1 else (z ⟨i.1 / 2, by omega⟩).2
  left_inv := fun y => by
    funext i; dsimp; split_ifs
    · congr 1; apply Fin.ext; dsimp; omega
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv := fun z => by
    funext k
    ext <;> simp [show (2 * k.1) % 2 = 0 by omega,
      show (2 * k.1) / 2 = k.1 by omega,
      show (2 * k.1 + 1) / 2 = k.1 by omega]

private lemma bernoulliWeight_pairFunEquiv_symm (m : ℕ) (p : ℝ) (z : Fin m → Bool × Bool) :
    bernoulliWeight p ((pairFunEquiv m).symm z) =
      ∏ k : Fin m, ((if (z k).1 then p else 1 - p) * (if (z k).2 then p else 1 - p)) := by
  unfold bernoulliWeight
  rw [← Equiv.prod_comp (pairIdxEquiv m).symm, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_bool]
  simp only [pairIdxEquiv, Equiv.coe_fn_symm_mk, pairFunEquiv, ↓reduceIte, Bool.false_eq_true,
    add_zero]
  simp only [show (2 * k.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte,
    show (2 * k.1 + 1) / 2 = k.1 by omega,
    show (2 * k.1) % 2 = 0 by omega,
    show (2 * k.1) / 2 = k.1 by omega, Fin.eta]
  ring

/-- Factorization of `bernoulliAverage` on a product of pair functions. -/
private lemma bernoulliAverage_pair_prod (m : ℕ) (p : ℝ) (g : Fin m → Bool → Bool → ℝ) :
    bernoulliAverage p (fun y : Fin (2 * m) → Bool =>
      ∏ k : Fin m, g k (y ⟨2 * k.1, by omega⟩) (y ⟨2 * k.1 + 1, by omega⟩)) =
    ∏ k : Fin m, (p * p * g k true true + p * (1 - p) * g k true false +
      (1 - p) * p * g k false true + (1 - p) * (1 - p) * g k false false) := by
  unfold bernoulliAverage
  rw [← Equiv.sum_comp (pairFunEquiv m).symm]
  have hterm : ∀ z : Fin m → Bool × Bool,
      bernoulliWeight p ((pairFunEquiv m).symm z) *
        (∏ k : Fin m, g k ((pairFunEquiv m).symm z ⟨2 * k.1, by omega⟩)
          ((pairFunEquiv m).symm z ⟨2 * k.1 + 1, by omega⟩)) =
      ∏ k : Fin m,
        ((if (z k).1 then p else 1 - p) * (if (z k).2 then p else 1 - p) *
          g k (z k).1 (z k).2) := by
    intro z
    have h1 : ∀ k : Fin m, (pairFunEquiv m).symm z ⟨2 * k.1, by omega⟩ = (z k).1 := fun k => by
      simp [pairFunEquiv, show (2 * k.1) % 2 = 0 by omega, show (2 * k.1) / 2 = k.1 by omega]
    have h2 : ∀ k : Fin m, (pairFunEquiv m).symm z ⟨2 * k.1 + 1, by omega⟩ = (z k).2 := fun k => by
      simp [pairFunEquiv, show (2 * k.1 + 1) / 2 = k.1 by omega]
    simp_rw [h1, h2]
    rw [bernoulliWeight_pairFunEquiv_symm, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : Fin m) (c : Bool × Bool) =>
    ((if c.1 = true then p else 1 - p) * (if c.2 = true then p else 1 - p)) * g k c.1 c.2)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Exact variance of `pairMatchCount y b` under i.i.d. `Bernoulli(p)`. -/
theorem bernoulliAverage_pair_chebyshev (m : ℕ) (p : ℝ) (b : Bool) :
    bernoulliAverage p (fun y : Fin (2 * m) → Bool =>
      ((pairMatchCount y b : ℝ) - (m : ℝ) * (if b then p else 1 - p) ^ 2) ^ 2) =
      (m : ℝ) * ((if b then p else 1 - p) ^ 2 * (1 - (if b then p else 1 - p) ^ 2)) := by
  let q : ℝ := if b then p else 1 - p
  let X : Fin m → (Fin (2 * m) → Bool) → ℝ := fun k y =>
    if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then 1 else 0
  have hcard_eq : ∀ y : Fin (2 * m) → Bool, (pairMatchCount y b : ℝ) = ∑ k : Fin m, X k y :=
    fun y => by simp [pairMatchCount, X, Finset.sum_boole]
  have hvar_single : ∀ k₀ : Fin m,
      bernoulliAverage p (fun y => (X k₀ y - q ^ 2) ^ 2) = q ^ 2 * (1 - q ^ 2) := by
    intro k₀
    have h := bernoulliAverage_pair_prod m p (fun k a c =>
      if k = k₀ then ((if a = b ∧ c = b then 1 else 0) - q ^ 2) ^ 2 else 1)
    have hprod_eq : ∀ y : Fin (2 * m) → Bool,
        (∏ k : Fin m,
          if k = k₀ then ((if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then 1
            else 0) - q ^ 2) ^ 2
          else 1) = (X k₀ y - q ^ 2) ^ 2 := fun y => by simp [X]
    simp_rw [hprod_eq] at h
    rw [h]
    have hterm : ∀ k : Fin m,
        (p * p *
           (if k = k₀ then ((if true = b ∧ true = b then (1 : ℝ) else 0) - q ^ 2) ^ 2 else 1) +
         p * (1 - p) *
           (if k = k₀ then ((if true = b ∧ false = b then 1 else 0) - q ^ 2) ^ 2 else 1) +
         (1 - p) * p *
           (if k = k₀ then ((if false = b ∧ true = b then 1 else 0) - q ^ 2) ^ 2 else 1) +
         (1 - p) * (1 - p) *
           (if k = k₀ then ((if false = b ∧ false = b then 1 else 0) - q ^ 2) ^ 2 else 1)) =
        if k = k₀ then q ^ 2 * (1 - q ^ 2) else 1 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp only [↓reduceIte]; cases b <;> simp [q] <;> ring
      · simp only [hk, ↓reduceIte]; ring
    simp_rw [hterm]; simp
  have hcov : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      bernoulliAverage p (fun y => (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2)) = 0 := by
    intro k₁ k₂ hne
    have h := bernoulliAverage_pair_prod m p (fun k a c =>
      if k = k₁ ∨ k = k₂ then (if a = b ∧ c = b then 1 else 0) - q ^ 2 else 1)
    have hprod_eq : ∀ y : Fin (2 * m) → Bool,
        (∏ k : Fin m,
          if k = k₁ ∨ k = k₂ then
            (if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then 1 else 0) - q ^ 2
          else 1) = (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2) := by
      intro y
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ k₂⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase k₁).erase k₂,
          (if k = k₁ ∨ k = k₂ then
            (if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then 1 else 0) - q ^ 2
          else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hk2 := Finset.mem_erase.1 hk
          have hk1 := Finset.mem_erase.1 hk2.2
          simp [hk1.1, hk2.1]
      rw [hrest, mul_one]; simp [X]
    simp_rw [hprod_eq] at h
    rw [h]
    apply Finset.prod_eq_zero (Finset.mem_univ k₁)
    simp only [true_or, ↓reduceIte]
    cases b <;> simp [q] <;> ring
  have hexpand : ∀ y : Fin (2 * m) → Bool,
      ((pairMatchCount y b : ℝ) - (m : ℝ) * q ^ 2) ^ 2 =
      ∑ k₁ : Fin m, ∑ k₂ : Fin m, (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2) := by
    intro y
    rw [hcard_eq y]
    have hsub : (∑ k : Fin m, X k y) - (m : ℝ) * q ^ 2 = ∑ k : Fin m, (X k y - q ^ 2) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [hsub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
  simp_rw [show (if b then p else 1 - p) = q from rfl, hexpand]
  have hlin : ∀ (F : Fin m → (Fin (2 * m) → Bool) → ℝ),
      bernoulliAverage p (fun y => ∑ i : Fin m, F i y) = ∑ i : Fin m, bernoulliAverage p (F i) := by
    intro F; unfold bernoulliAverage; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hlin (fun k₁ y => ∑ k₂ : Fin m, (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2))]
  have hinner : ∀ k₁ : Fin m,
      bernoulliAverage p (fun y => ∑ k₂ : Fin m, (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2)) =
      q ^ 2 * (1 - q ^ 2) := by
    intro k₁
    rw [hlin (fun k₂ y => (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2))]
    calc ∑ k₂ : Fin m, bernoulliAverage p (fun y => (X k₁ y - q ^ 2) * (X k₂ y - q ^ 2))
        = ∑ k₂ : Fin m, if k₂ = k₁ then q ^ 2 * (1 - q ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hk : k₂ = k₁
          · subst hk; simp only [↓reduceIte, ← sq]; exact hvar_single k₂
          · simp only [hk, ↓reduceIte]; exact hcov k₁ k₂ (Ne.symm hk)
      _ = q ^ 2 * (1 - q ^ 2) := by simp
  simp_rw [hinner]; simp

/-- Chebyshev tail bound for `pairMatchCount y b` under i.i.d. `Bernoulli(p)`. -/
theorem bernoulliAverage_pair_tail_le (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    bernoulliAverage p (fun y : Fin (2 * m) → Bool =>
      if δ ≤ |(pairMatchCount y b : ℝ) - (m : ℝ) * (if b then p else 1 - p) ^ 2|
      then (1 : ℝ) else 0) ≤ (m : ℝ) / (4 * δ ^ 2) := by
  let q : ℝ := if b then p else 1 - p
  have hq2_le : q ^ 2 * (1 - q ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]
  have hpt : ∀ y : Fin (2 * m) → Bool,
      (if δ ≤ |(pairMatchCount y b : ℝ) - (m : ℝ) * q ^ 2| then (1 : ℝ) else 0) ≤
      (((pairMatchCount y b : ℝ) - (m : ℝ) * q ^ 2) ^ 2) / δ ^ 2 := by
    intro y
    split_ifs with h
    · rw [le_div_iff₀ (sq_pos_of_pos hδ), one_mul]
      calc δ ^ 2 ≤ |(pairMatchCount y b : ℝ) - (m : ℝ) * q ^ 2| ^ 2 := sq_le_sq' (by linarith) h
        _ = _ := sq_abs _
    · positivity
  have hbw_nn : ∀ y : Fin (2 * m) → Bool, 0 ≤ bernoulliWeight p y := fun y =>
    Finset.prod_nonneg fun i _ => by cases y i <;> simp <;> linarith
  have havg_le : bernoulliAverage p (fun y : Fin (2 * m) → Bool =>
      if δ ≤ |(pairMatchCount y b : ℝ) - (m : ℝ) * q ^ 2| then (1 : ℝ) else 0) ≤
      bernoulliAverage p (fun y : Fin (2 * m) → Bool =>
        ((pairMatchCount y b : ℝ) - (m : ℝ) * q ^ 2) ^ 2) / δ ^ 2 := by
    unfold bernoulliAverage
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpt y) (hbw_nn y)
  calc _ ≤ ((m : ℝ) * (q ^ 2 * (1 - q ^ 2))) / δ ^ 2 := by
        rw [← bernoulliAverage_pair_chebyshev m p b]; exact havg_le
    _ ≤ ((m : ℝ) * (1 / 4)) / δ ^ 2 := by gcongr
    _ = (m : ℝ) / (4 * δ ^ 2) := by ring

/-- Exact probability that `pairMatchCount y b = r` is `C(m, r) (q²)^r (1 - q²)^{m - r}`. -/
theorem bernoulliAverage_pair_eq_choose (m r : ℕ) (p : ℝ) (b : Bool) :
    bernoulliAverage p (fun y : Fin (2 * m) → Bool =>
      if pairMatchCount y b = r then (1 : ℝ) else 0) =
      (Nat.choose m r : ℝ) * ((if b then p else 1 - p) ^ 2) ^ r *
        (1 - (if b then p else 1 - p) ^ 2) ^ (m - r) := by
  let q : ℝ := if b then p else 1 - p
  let Sset : Finset (Finset (Fin m)) := Finset.univ.filter fun S : Finset (Fin m) => S.card = r
  have hSset_card : Sset.card = Nat.choose m r := by
    have hpow : Sset = Finset.powersetCard r (Finset.univ : Finset (Fin m)) := by
      ext S; simp [Sset, Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hind : ∀ y : Fin (2 * m) → Bool,
      (if pairMatchCount y b = r then (1 : ℝ) else 0) =
      ∑ S ∈ Sset, ∏ k : Fin m,
        if k ∈ S then
          (if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then (1 : ℝ) else 0)
        else
          (if ¬ (y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b) then (1 : ℝ)
            else 0) := by
    intro y
    let T : Finset (Fin m) := Finset.univ.filter fun k : Fin m =>
      y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b
    have hprod : ∀ S : Finset (Fin m),
        (∏ k : Fin m,
          if k ∈ S then
            (if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then (1 : ℝ) else 0)
          else
            (if ¬ (y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b) then (1 : ℝ)
              else 0)) =
        if S = T then (1 : ℝ) else 0 := by
      intro S
      by_cases hST : S = T
      · subst hST
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun k _ => ?_
        by_cases hk : k ∈ T
        · have hcond := (Finset.mem_filter.1 hk).2; simp [hk, hcond]
        · have hcond : ¬ (y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b) := fun hc =>
            hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
          simp [hk, hcond]
      · simp only [hST, ↓reduceIte]
        have hex : ∃ k : Fin m, (k ∈ S ∧ k ∉ T) ∨ (k ∉ S ∧ k ∈ T) := by
          by_contra h
          push Not at h
          apply hST; ext k
          exact ⟨fun hkS => (h k).1 hkS,
                 fun hkT => by_contra fun hkS => (h k).2 hkS hkT⟩
        obtain ⟨k, ⟨hkS, hkT⟩ | ⟨hkS, hkT⟩⟩ := hex
        · apply Finset.prod_eq_zero (Finset.mem_univ k)
          have hcond : ¬ (y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b) := fun hc =>
            hkT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
          simp [hkS, hcond]
        · apply Finset.prod_eq_zero (Finset.mem_univ k)
          have hcond := (Finset.mem_filter.1 hkT).2
          simp [hkS, hcond]
    simp_rw [hprod]
    by_cases hTr : T.card = r
    · have hTmem : T ∈ Sset := Finset.mem_filter.2 ⟨Finset.mem_univ _, hTr⟩
      simp [pairMatchCount, T, hTr, hTmem]
    · have hTnot : T ∉ Sset := fun h => hTr (Finset.mem_filter.1 h).2
      simp [pairMatchCount, T, hTr, hTnot]
  unfold bernoulliAverage
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS_term : ∀ S ∈ Sset,
      ∑ y : Fin (2 * m) → Bool, bernoulliWeight p y *
        (∏ k : Fin m,
          if k ∈ S then
            (if y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b then (1 : ℝ) else 0)
          else
            (if ¬ (y ⟨2 * k.1, by omega⟩ = b ∧ y ⟨2 * k.1 + 1, by omega⟩ = b) then (1 : ℝ)
              else 0)) =
      (q ^ 2) ^ r * (1 - q ^ 2) ^ (m - r) := by
    intro S hS
    have hScard : S.card = r := (Finset.mem_filter.1 hS).2
    have hprod := bernoulliAverage_pair_prod m p (fun k c1 c2 =>
      if k ∈ S then (if c1 = b ∧ c2 = b then (1 : ℝ) else 0)
      else (if ¬ (c1 = b ∧ c2 = b) then (1 : ℝ) else 0))
    change bernoulliAverage p _ = _
    rw [hprod]
    have hfac : ∀ k : Fin m,
        (p * p * (if k ∈ S then (if true = b ∧ true = b then (1 : ℝ) else 0)
            else (if ¬ (true = b ∧ true = b) then 1 else 0)) +
         p * (1 - p) * (if k ∈ S then (if true = b ∧ false = b then 1 else 0)
            else (if ¬ (true = b ∧ false = b) then 1 else 0)) +
         (1 - p) * p * (if k ∈ S then (if false = b ∧ true = b then 1 else 0)
            else (if ¬ (false = b ∧ true = b) then 1 else 0)) +
         (1 - p) * (1 - p) * (if k ∈ S then (if false = b ∧ false = b then 1 else 0)
            else (if ¬ (false = b ∧ false = b) then 1 else 0))) =
        if k ∈ S then q ^ 2 else 1 - q ^ 2 := by
      intro k
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceIte]; cases b <;> simp [q] <;> ring
      · simp only [hk, ↓reduceIte]; cases b <;> simp [q] <;> ring
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun k : Fin m => k ∈ S).card = r := by simpa using hScard
    have h2 : (Finset.univ.filter fun k : Fin m => k ∉ S).card = m - r := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun k => k ∈ S)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      rw [h1] at this; omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hS_term, Finset.sum_const, hSset_card, nsmul_eq_mul]
  ring

/-- Beta-integral bound: `∫_{1/2}^1 C(m, r) (p²)^r (1 - p²)^{m - r} dp ≤ 1 / (m + 1)`. -/
theorem integral_half_one_pair_choose_le (m r : ℕ) (hrm : r ≤ m) :
    ∫ p in (1 / 2 : ℝ)..1,
      (Nat.choose m r : ℝ) * (p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) ≤ 1 / ((m : ℝ) + 1) := by
  have hmono : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 1,
      (Nat.choose m r : ℝ) * (p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) ≤
      (Nat.choose m r : ℝ) * ((p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) * (2 * p)) := by
    intro p hp
    have h1 : 1 ≤ 2 * p := by linarith [hp.1]
    have h2 : 0 ≤ (Nat.choose m r : ℝ) * (p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) := by
      have hp2 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
      positivity
    nlinarith
  have hcont1 : Continuous (fun p : ℝ =>
      (Nat.choose m r : ℝ) * (p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r)) := by fun_prop
  have hcont2 : Continuous (fun p : ℝ =>
      (Nat.choose m r : ℝ) * ((p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) * (2 * p))) := by fun_prop
  have hle1 : ∫ p in (1 / 2 : ℝ)..1,
      (Nat.choose m r : ℝ) * (p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) ≤
      ∫ p in (1 / 2 : ℝ)..1,
        (Nat.choose m r : ℝ) * ((p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) * (2 * p)) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) hmono
  have hsub : ∫ p in (1 / 2 : ℝ)..1, ((p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) * (2 * p)) =
      ∫ u in ((1 / 2 : ℝ) ^ 2)..(1 ^ 2 : ℝ), u ^ r * (1 - u) ^ (m - r) := by
    have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun p : ℝ => p ^ 2) (2 * x) x :=
      fun x _ => by simpa using hasDerivAt_pow 2 x
    have hcont_f : Continuous (fun u : ℝ => u ^ r * (1 - u) ^ (m - r)) := by fun_prop
    have hcont_d : ContinuousOn (fun x : ℝ => 2 * x) (Set.uIcc (1 / 2 : ℝ) 1) := by fun_prop
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      intervalIntegral.integral_comp_mul_deriv hderiv hcont_d hcont_f
  have hle_full : ∫ u in ((1 / 2 : ℝ) ^ 2)..(1 ^ 2 : ℝ), u ^ r * (1 - u) ^ (m - r) ≤
      ∫ u in (0 : ℝ)..1, u ^ r * (1 - u) ^ (m - r) := by
    have hcont_f : Continuous (fun u : ℝ => u ^ r * (1 - u) ^ (m - r)) := by fun_prop
    have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ u ^ r * (1 - u) ^ (m - r) := fun u hu => by
      have hu0 : 0 ≤ u := hu.1
      have : 0 ≤ 1 - u := by linarith [hu.2]
      positivity
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 4))
      (hcont_f.intervalIntegrable (μ := volume) (1 / 4 : ℝ) 1)
    have hfirst_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4), u ^ r * (1 - u) ^ (m - r) :=
      intervalIntegral.integral_nonneg (by norm_num) hnn
    have heq1 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    have heq2 : (1 : ℝ) ^ 2 = 1 := by norm_num
    rw [heq1, heq2]; linarith
  have hbeta := integral_pow_mul_one_sub_pow r (m - r)
  have hrm_add : r + (m - r) = m := Nat.add_sub_of_le hrm
  rw [hrm_add] at hbeta
  have hchoose_prod : (Nat.choose m r : ℝ) * ((r.factorial : ℝ) * ((m - r).factorial : ℝ) /
      ((m + 1).factorial : ℝ)) = 1 / ((m : ℝ) + 1) := by
    have hch := Nat.choose_mul_factorial_mul_factorial hrm
    have hchR : (Nat.choose m r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast hch
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    rw [hfac]; field_simp [hmf, hm1]; linarith
  calc ∫ p in (1 / 2 : ℝ)..1,
        (Nat.choose m r : ℝ) * (p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r)
      ≤ ∫ p in (1 / 2 : ℝ)..1,
          (Nat.choose m r : ℝ) * ((p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) * (2 * p)) := hle1
    _ = (Nat.choose m r : ℝ) *
          ∫ p in (1 / 2 : ℝ)..1, ((p ^ 2) ^ r * (1 - p ^ 2) ^ (m - r) * (2 * p)) :=
        intervalIntegral.integral_const_mul _ _
    _ = (Nat.choose m r : ℝ) *
          ∫ u in ((1 / 2 : ℝ) ^ 2)..(1 ^ 2 : ℝ), u ^ r * (1 - u) ^ (m - r) := by rw [hsub]
    _ ≤ (Nat.choose m r : ℝ) * ∫ u in (0 : ℝ)..1, u ^ r * (1 - u) ^ (m - r) :=
        mul_le_mul_of_nonneg_left hle_full (Nat.cast_nonneg _)
    _ = 1 / ((m : ℝ) + 1) := by rw [hbeta, hchoose_prod]

/-- Symmetric Beta-integral bound on `[0, 1/2]` for `(1 - p)²`. -/
theorem integral_zero_half_pair_choose_le (m r : ℕ) (hrm : r ≤ m) :
    ∫ p in (0 : ℝ)..(1 / 2),
      (Nat.choose m r : ℝ) * ((1 - p) ^ 2) ^ r * (1 - (1 - p) ^ 2) ^ (m - r) ≤
      1 / ((m : ℝ) + 1) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun q : ℝ => (Nat.choose m r : ℝ) * (q ^ 2) ^ r * (1 - q ^ 2) ^ (m - r))
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (d := 1)
  have heq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have heq0 : (1 : ℝ) - 0 = 1 := by norm_num
  rw [heq, heq0] at hcomp
  rw [hcomp]
  exact integral_half_one_pair_choose_le m r hrm

/-- Marginalizing out unused coordinates in `bernoulliAverage` along an embedding `e`. -/
theorem bernoulliAverage_comp_emb {m k : ℕ} (e : Fin m ↪ Fin k) (p : ℝ)
    (G : (Fin m → Bool) → ℝ) :
    bernoulliAverage p (fun x : Fin k → Bool => G (x ∘ e)) = bernoulliAverage p G := by
  classical
  let S : Finset (Fin k) := Finset.univ.map e
  let e1 : (Fin k → Bool) ≃ (Fin m → Bool) × ({j : Fin k // j ∉ S} → Bool) :=
    { toFun := fun x => (fun i => x (e i), fun j => x j.1)
      invFun := fun ⟨y, z⟩ j =>
        if h : j ∈ S then
          y (Classical.choose (Finset.mem_map.1 h))
        else z ⟨j, h⟩
      left_inv := fun x => by
        funext j; dsimp
        by_cases h : j ∈ S
        · simp only [dite_eq_left h]
          rw [(Classical.choose_spec (Finset.mem_map.1 h)).2]
        · simp only [dite_eq_right h]
      right_inv := fun ⟨y, z⟩ => by
        ext i
        · have hmem : e i ∈ S := Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
          simp only [dite_eq_left hmem]
          exact congrArg y (e.injective (Classical.choose_spec (Finset.mem_map.1 hmem)).2)
        · simp only [dite_eq_right i.2] }
  have hbw : ∀ (y : Fin m → Bool) (z : {j : Fin k // j ∉ S} → Bool),
      bernoulliWeight p (e1.symm (y, z)) =
      bernoulliWeight p y * ∏ j : {j : Fin k // j ∉ S}, if z j then p else 1 - p := by
    intro y z
    unfold bernoulliWeight
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j : Fin k => j ∈ S)]
    congr 1
    · refine Finset.prod_bij
        (fun j hj => Classical.choose (Finset.mem_map.1 (Finset.mem_filter.1 hj).2))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := (Classical.choose_spec (Finset.mem_map.1 (Finset.mem_filter.1 hj₁).2)).2
        have h2 := (Classical.choose_spec (Finset.mem_map.1 (Finset.mem_filter.1 hj₂).2)).2
        rw [← h1, ← h2, hEq]
      · intro i _
        have hmem : e i ∈ Finset.univ.filter fun j : Fin k => j ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
        refine ⟨e i, hmem, ?_⟩
        exact e.injective (Classical.choose_spec (Finset.mem_map.1 (Finset.mem_filter.1 hmem).2)).2
      · intro j hj
        have hmem : j ∈ S := (Finset.mem_filter.1 hj).2
        simp [e1, dite_eq_left hmem]
    · refine Finset.prod_bij
        (fun j hj => (⟨j, (Finset.mem_filter.1 hj).2⟩ : {j : Fin k // j ∉ S}))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ hEq; exact congrArg Subtype.val hEq
      · intro j _; exact ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩
      · intro j hj
        have hnot : j ∉ S := (Finset.mem_filter.1 hj).2
        simp [e1, dite_eq_right hnot]
  have hsum_z : ∑ z : {j : Fin k // j ∉ S} → Bool,
      ∏ j : {j : Fin k // j ∉ S}, (if z j then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {j : Fin k // j ∉ S}) (c : Bool) => if c then p else 1 - p)]
    exact Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp
  unfold bernoulliAverage
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hG : ∀ z : {j : Fin k // j ∉ S} → Bool, G (e1.symm (y, z) ∘ e) = G y := by
    intro z
    congr 1; funext i
    have hmem : e i ∈ S := Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
    simp only [Function.comp_apply, e1, Equiv.coe_fn_symm_mk, dite_eq_left hmem]
    exact congrArg y (e.injective (Classical.choose_spec (Finset.mem_map.1 hmem)).2)
  simp_rw [hG, hbw]
  calc ∑ z : {j : Fin k // j ∉ S} → Bool,
        bernoulliWeight p y * (∏ j : {j : Fin k // j ∉ S}, if z j then p else 1 - p) * G y
      = (bernoulliWeight p y * G y) *
          ∑ z : {j : Fin k // j ∉ S} → Bool,
            ∏ j : {j : Fin k // j ∉ S}, if z j then p else 1 - p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ = bernoulliWeight p y * G y := by rw [hsum_z, mul_one]

end

end Papers.lipics_icalp_2021_37
