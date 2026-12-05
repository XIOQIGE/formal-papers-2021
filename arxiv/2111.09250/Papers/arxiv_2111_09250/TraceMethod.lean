module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.TraceWalks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Power Calculations and Ordered Graph Matrix Norm Bounds

Formalization of Appendix A (`thm:tracepowercalculations`, `appendix-norm-bounds.tex:60-153`)
and Section 6.8 (`psdness.tex:1385-1419`) of `arXiv:2111.09250`:

- Dual-direction walk-counting encodings (`card_walks_with_mask_le_L`, `card_walks_with_mask_le_R`,
  `prod_costL_mul_costR_le`).
- `trace_power_ordered_bound` (`thm:tracepowercalculations`, `appendix-norm-bounds.tex:69-153`):
  trace-power expectation upper bound for proper ordered-tuple graph matrices.
- `bernoulliAverage_markov_lt`: strict Markov inequality under `bernoulliAverage`.
- `ordered_probabilistic_norm_bound` (`psdness.tex:1385-1419`): high-probability spectral norm
  bound for proper ordered-tuple graph matrices at `q = D_V`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-- Per-vertex left-to-right encoding cost at an interior copy `j`. -/
private noncomputable def costL (α : AugShape) (n q : ℕ) (M : Mask α q)
    (j : Fin (2 * q)) (x : Fin α.v) : ℝ :=
  if x ∈ leftBdy α j then 1
  else if M.1 j x = false then (n : ℝ)
  else ((2 * q * α.v : ℕ) : ℝ)

/-- Per-vertex right-to-left encoding cost at an interior copy `j`. -/
private noncomputable def costR (α : AugShape) (n q : ℕ) (M : Mask α q)
    (j : Fin (2 * q)) (x : Fin α.v) : ℝ :=
  if x ∈ rightBdy α j then 1
  else if M.2 j x = false then (n : ℝ)
  else ((2 * q * α.v : ℕ) : ℝ)

/-- Left-to-right walk count bound for any subset `S` of walks with a fixed `ValidMask`. -/
private lemma card_walks_with_mask_le_L (α : AugShape) {n q : ℕ}
    (hn : 1 ≤ n) (hv : 1 ≤ α.v) (hq : 1 ≤ q)
    {M : Mask α q} (hM : ValidMask α q hq M)
    (S : Finset (Fin (2 * q) → (Fin α.v ↪ Fin n)))
    (hS : ∀ Φ ∈ S, TraceWalk α n q Φ ∧ hasLeft Φ = M.1 ∧ hasRight Φ = M.2) :
    (S.card : ℝ) ≤
      (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
        ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
        ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x := by
  classical
  let Cell (j : Fin (2 * q)) (x : Fin α.v) : Type :=
    if j.1 = 0 then Fin n
    else if j.1 + 1 < 2 * q then
      if x ∈ leftBdy α j then Unit
      else if M.1 j x = false then Fin n
      else Fin (2 * q) × Fin α.v
    else
      if x ∈ α.U ∪ α.V then Unit
      else if M.1 j x = false then Fin n
      else Fin (2 * q) × Fin α.v
  let : ∀ j x, Fintype (Cell j x) := fun j x ↦ by
    dsimp only [Cell]; split_ifs <;> infer_instance
  have hcard_Cell : ∀ j x, Fintype.card (Cell j x) =
      if j.1 = 0 then n
      else if j.1 + 1 < 2 * q then
        if x ∈ leftBdy α j then 1
        else if M.1 j x = false then n
        else 2 * q * α.v
      else
        if x ∈ α.U ∪ α.V then 1
        else if M.1 j x = false then n
        else 2 * q * α.v := fun j x ↦ by
    rw [Fintype.card_eq_nat_card]
    dsimp only [Cell]
    split_ifs <;> simp
  have hcast_inj : ∀ {β γ : Type} (h : β = γ) {a b : β}, cast h a = cast h b → a = b := by
    rintro β _ rfl a b hab; exact hab
  let enc : (Fin (2 * q) → (Fin α.v ↪ Fin n)) → ∀ j x, Cell j x := fun Φ j x ↦
    if h0 : j.1 = 0 then cast (by simp [Cell, h0]) (Φ j x)
    else if hint : j.1 + 1 < 2 * q then
      if hLB : x ∈ leftBdy α j then cast (by simp [Cell, h0, hint, hLB]) ()
      else if hLf : M.1 j x = false then cast (by simp [Cell, h0, hint, hLB, hLf]) (Φ j x)
      else cast (by simp [Cell, h0, hint, hLB, hLf])
        (if hex : ∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x then
          (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)
        else (⟨0, by omega⟩, ⟨0, hv⟩))
    else
      if hUV : x ∈ α.U ∪ α.V then
        cast (by simp only [Cell, ite_eq_right h0, ite_eq_right hint, ite_eq_left hUV]) ()
      else if hLf : M.1 j x = false then
        cast (by simp only [Cell, ite_eq_right h0, ite_eq_right hint, ite_eq_right hUV,
          ite_eq_left hLf]) (Φ j x)
      else
        cast (by simp only [Cell, ite_eq_right h0, ite_eq_right hint, ite_eq_right hUV,
          ite_eq_right hLf])
          (if hex : ∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x then
            (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)
          else (⟨0, by omega⟩, ⟨0, hv⟩))
  have hinj : Set.InjOn enc ↑S := by
    intro Φ₁ h₁ Φ₂ h₂ hEq
    obtain ⟨hW₁, hL₁, _⟩ := hS Φ₁ h₁
    obtain ⟨hW₂, hL₂, _⟩ := hS Φ₂ h₂
    have hb₁ := traceWalk_boundary_eq hq hW₁
    have hb₂ := traceWalk_boundary_eq hq hW₂
    have hstep : ∀ (k : ℕ) (hk : k < 2 * q), Φ₁ ⟨k, hk⟩ = Φ₂ ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let j : Fin (2 * q) := ⟨k, hk⟩
        refine Function.Embedding.ext fun x ↦ ?_
        change Φ₁ j x = Φ₂ j x
        have hcell := congrFun (congrFun hEq j) x
        by_cases h0 : k = 0
        · have hj0 : j.1 = 0 := h0
          simp only [enc, hj0, ↓reduceDIte] at hcell
          exact hcast_inj _ hcell
        · have hj0 : j.1 ≠ 0 := h0
          have hj1 : 1 ≤ j.1 := by dsimp [j]; omega
          by_cases hint : k + 1 < 2 * q
          · have hjint : j.1 + 1 < 2 * q := hint
            by_cases hLB : x ∈ leftBdy α j
            · have hprev := ih (k - 1) (by omega) (by omega)
              rw [← hb₁.1 j hj1 x hLB, ← hb₂.1 j hj1 x hLB]
              exact congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hprev
            · by_cases hLf : M.1 j x = false
              · simp only [enc, hj0, hjint, hLB, hLf, ↓reduceDIte] at hcell
                exact hcast_inj _ hcell
              · have hLt : M.1 j x = true := Bool.eq_true_of_not_eq_false hLf
                have hex₁ : ∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ₁ j' y = Φ₁ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasLeft_eq, hL₁]; exact hLt)
                have hex₂ : ∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ₂ j' y = Φ₂ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasLeft_eq, hL₂]; exact hLt)
                simp only [enc, hj0, hjint, hLB, hLf, ↓reduceDIte] at hcell
                have hcell' := hcast_inj _ hcell
                simp only [hex₁, hex₂, ↓reduceDIte] at hcell'
                let j₁ := Classical.choose hex₁
                let y₁ := Classical.choose (Classical.choose_spec hex₁).2
                let j₂ := Classical.choose hex₂
                let y₂ := Classical.choose (Classical.choose_spec hex₂).2
                have hj'eq : j₁ = j₂ := congrArg Prod.fst hcell'
                have hyeq : y₁ = y₂ := congrArg Prod.snd hcell'
                have hlt₁ : j₁.1 < k := (Classical.choose_spec hex₁).1
                have hs₁ : Φ₁ j₁ y₁ = Φ₁ j x := Classical.choose_spec (Classical.choose_spec hex₁).2
                have hs₂ : Φ₂ j₂ y₂ = Φ₂ j x := Classical.choose_spec (Classical.choose_spec hex₂).2
                have hprev : Φ₁ j₁ = Φ₂ j₁ := ih j₁.1 hlt₁ j₁.2
                calc Φ₁ j x = Φ₁ j₁ y₁ := hs₁.symm
                  _ = Φ₂ j₁ y₁ := congrArg (fun f : Fin α.v ↪ Fin n ↦ f y₁) hprev
                  _ = Φ₂ j₂ y₂ := by rw [hj'eq, hyeq]
                  _ = Φ₂ j x := hs₂
          · have hklast : k = 2 * q - 1 := by omega
            have hjint : ¬ (j.1 + 1 < 2 * q) := hint
            by_cases hUV : x ∈ α.U ∪ α.V
            · rcases Finset.mem_union.mp hUV with hxU | hxV
              · have hprev := ih 0 (by omega) (by omega)
                have hjlast : j = ⟨2 * q - 1, by omega⟩ := Fin.ext hklast
                rw [hjlast, hb₁.2.2 x hxU, hb₂.2.2 x hxU]
                exact congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hprev
              · have hodd : j.1 % 2 ≠ 0 := by dsimp [j]; omega
                have hLB : x ∈ leftBdy α j := by simp [leftBdy_eq, hodd, hxV]
                have hprev := ih (k - 1) (by omega) (by omega)
                rw [← hb₁.1 j hj1 x hLB, ← hb₂.1 j hj1 x hLB]
                exact congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hprev
            · by_cases hLf : M.1 j x = false
              · simp only [enc, hj0, hjint, hUV, hLf, ↓reduceDIte] at hcell
                exact hcast_inj _ hcell
              · have hLt : M.1 j x = true := Bool.eq_true_of_not_eq_false hLf
                have hex₁ : ∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ₁ j' y = Φ₁ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasLeft_eq, hL₁]; exact hLt)
                have hex₂ : ∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ₂ j' y = Φ₂ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasLeft_eq, hL₂]; exact hLt)
                simp only [enc, hj0, hjint, hUV, hLf, ↓reduceDIte] at hcell
                have hcell' := hcast_inj _ hcell
                simp only [hex₁, hex₂, ↓reduceDIte] at hcell'
                let j₁ := Classical.choose hex₁
                let y₁ := Classical.choose (Classical.choose_spec hex₁).2
                let j₂ := Classical.choose hex₂
                let y₂ := Classical.choose (Classical.choose_spec hex₂).2
                have hj'eq : j₁ = j₂ := congrArg Prod.fst hcell'
                have hyeq : y₁ = y₂ := congrArg Prod.snd hcell'
                have hlt₁ : j₁.1 < k := (Classical.choose_spec hex₁).1
                have hs₁ : Φ₁ j₁ y₁ = Φ₁ j x := Classical.choose_spec (Classical.choose_spec hex₁).2
                have hs₂ : Φ₂ j₂ y₂ = Φ₂ j x := Classical.choose_spec (Classical.choose_spec hex₂).2
                have hprev : Φ₁ j₁ = Φ₂ j₁ := ih j₁.1 hlt₁ j₁.2
                calc Φ₁ j x = Φ₁ j₁ y₁ := hs₁.symm
                  _ = Φ₂ j₁ y₁ := congrArg (fun f : Fin α.v ↪ Fin n ↦ f y₁) hprev
                  _ = Φ₂ j₂ y₂ := by rw [hj'eq, hyeq]
                  _ = Φ₂ j x := hs₂
    exact funext fun j ↦ hstep j.1 j.2
  have hcard_le : S.card ≤ ∏ j : Fin (2 * q), ∏ x : Fin α.v, Fintype.card (Cell j x) := by
    calc S.card
        ≤ (Finset.univ : Finset (∀ j x, Cell j x)).card :=
          Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = Fintype.card (∀ j x, Cell j x) := Finset.card_univ
      _ = ∏ j : Fin (2 * q), ∏ x : Fin α.v, Fintype.card (Cell j x) := by
          simp_rw [Fintype.card_pi]
  have hcardR : (S.card : ℝ) ≤
      ∏ j : Fin (2 * q), ∏ x : Fin α.v, (Fintype.card (Cell j x) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hcard_le
    simpa only [Nat.cast_prod] using this
  -- Split `Fin (2 * q)` into `{0}`, `{2q - 1}`, and `interiorCopies q`:
  let j0 : Fin (2 * q) := ⟨0, by omega⟩
  let jL : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
  have hjne : j0 ≠ jL := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, jL] at this; omega
  have huniv : (Finset.univ : Finset (Fin (2 * q))) =
      insert j0 (insert jL (interiorCopies q)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, interiorCopies_eq, Finset.mem_filter, true_and,
      true_iff]
    by_cases h0 : j.1 = 0
    · left; exact Fin.ext h0
    · by_cases hL : j.1 = 2 * q - 1
      · right; left; exact Fin.ext hL
      · right; right; omega
  have hj0_not : j0 ∉ insert jL (interiorCopies q) := by
    simp only [Finset.mem_insert, interiorCopies_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or]
    exact ⟨hjne, by dsimp [j0]; omega⟩
  have hjL_not : jL ∉ interiorCopies q := by
    simp only [interiorCopies_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [jL]; omega
  rw [huniv, Finset.prod_insert hj0_not, Finset.prod_insert hjL_not] at hcardR
  have h0_eq : ∏ x : Fin α.v, (Fintype.card (Cell j0 x) : ℝ) = (n : ℝ) ^ α.v := by
    simp [hcard_Cell, j0]
  have hint_eq : ∀ j ∈ interiorCopies q,
      ∏ x : Fin α.v, (Fintype.card (Cell j x) : ℝ) = ∏ x : Fin α.v, costL α n q M j x := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hj0 : j.1 ≠ 0 := by omega
    rw [hcard_Cell]
    dsimp only [costL]
    simp only [hj0, hj2, ↓reduceIte]
    split_ifs <;> simp
  have hlast_le : ∏ x : Fin α.v, (Fintype.card (Cell jL x) : ℝ) ≤
      (n : ℝ) ^ α.isolatedVerts.card *
        ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK1 : (1 : ℝ) ≤ ((2 * q * α.v : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * q * α.v by nlinarith)
    have hper : ∀ x : Fin α.v,
        (Fintype.card (Cell jL x) : ℝ) ≤
          (if x ∈ α.isolatedVerts then (n : ℝ) else 1) *
            (if x ∈ Finset.univ \ (α.U ∪ α.V) then ((2 * q * α.v : ℕ) : ℝ) else 1) := by
      intro x
      have h0 : jL.1 ≠ 0 := by dsimp [jL]; omega
      have hni : ¬ (jL.1 + 1 < 2 * q) := by dsimp [jL]; omega
      rw [hcard_Cell]
      simp only [h0, hni, ↓reduceIte]
      by_cases hUV : x ∈ α.U ∪ α.V
      · have hnotS : x ∉ Finset.univ \ (α.U ∪ α.V) := by simp [hUV]
        simp only [hUV, hnotS, ↓reduceIte, Nat.cast_one, mul_one]
        split_ifs <;> linarith
      · have hinS : x ∈ Finset.univ \ (α.U ∪ α.V) := by simp [hUV]
        simp only [hUV, hinS, ↓reduceIte]
        by_cases hLf : M.1 jL x = false
        · have hxU : x ∉ α.U := fun h ↦ hUV (Finset.mem_union_left _ h)
          have hxV : x ∉ α.V := fun h ↦ hUV (Finset.mem_union_right _ h)
          have hRf : M.2 jL x = false := hM.2.1 x
          have hiso : x ∈ α.isolatedVerts := hM.2.2.2.2.2.1 jL x hxU hxV hLf hRf
          simp only [hLf, hiso, ↓reduceIte]
          calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * ((2 * q * α.v : ℕ) : ℝ) := by gcongr
        · rw [ite_eq_right hLf]
          split_ifs
          · calc ((2 * q * α.v : ℕ) : ℝ) = 1 * ((2 * q * α.v : ℕ) : ℝ) := (one_mul _).symm
              _ ≤ (n : ℝ) * ((2 * q * α.v : ℕ) : ℝ) := by gcongr
          · simp
    calc ∏ x : Fin α.v, (Fintype.card (Cell jL x) : ℝ)
        ≤ ∏ x : Fin α.v, ((if x ∈ α.isolatedVerts then (n : ℝ) else 1) *
            (if x ∈ Finset.univ \ (α.U ∪ α.V) then ((2 * q * α.v : ℕ) : ℝ) else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun x _ ↦ hper x)
      _ = (∏ x : Fin α.v, if x ∈ α.isolatedVerts then (n : ℝ) else 1) *
            (∏ x : Fin α.v,
              if x ∈ Finset.univ \ (α.U ∪ α.V) then ((2 * q * α.v : ℕ) : ℝ) else 1) :=
          Finset.prod_mul_distrib
      _ = (n : ℝ) ^ α.isolatedVerts.card *
            ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
          rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter,
            Finset.prod_const, Finset.prod_const]
  have hint_prod : ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, (Fintype.card (Cell j x) : ℝ) =
      ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x :=
    Finset.prod_congr rfl hint_eq
  rw [h0_eq, hint_prod] at hcardR
  have hint_nn : 0 ≤ ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      unfold costL; split_ifs <;> positivity
  calc (S.card : ℝ)
      ≤ (n : ℝ) ^ α.v * (∏ x : Fin α.v, (Fintype.card (Cell jL x) : ℝ)) *
          (∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x) := by linarith
    _ ≤ (n : ℝ) ^ α.v * ((n : ℝ) ^ α.isolatedVerts.card *
          ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card) *
          (∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x) := by gcongr
    _ = (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
          ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
          ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x := by
        rw [pow_add]; ring

/-- Right-to-left walk count bound for any subset `S` of walks with a fixed `ValidMask`. -/
private lemma card_walks_with_mask_le_R (α : AugShape) {n q : ℕ}
    (hn : 1 ≤ n) (hv : 1 ≤ α.v) (hq : 1 ≤ q)
    {M : Mask α q} (hM : ValidMask α q hq M)
    (S : Finset (Fin (2 * q) → (Fin α.v ↪ Fin n)))
    (hS : ∀ Φ ∈ S, TraceWalk α n q Φ ∧ hasLeft Φ = M.1 ∧ hasRight Φ = M.2) :
    (S.card : ℝ) ≤
      (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
        ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
        ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x := by
  classical
  let Cell (j : Fin (2 * q)) (x : Fin α.v) : Type :=
    if j.1 = 2 * q - 1 then Fin n
    else if 1 ≤ j.1 then
      if x ∈ rightBdy α j then Unit
      else if M.2 j x = false then Fin n
      else Fin (2 * q) × Fin α.v
    else
      if x ∈ α.U ∪ α.V then Unit
      else if M.2 j x = false then Fin n
      else Fin (2 * q) × Fin α.v
  let : ∀ j x, Fintype (Cell j x) := fun j x ↦ by
    dsimp only [Cell]; split_ifs <;> infer_instance
  have hcard_Cell : ∀ j x, Fintype.card (Cell j x) =
      if j.1 = 2 * q - 1 then n
      else if 1 ≤ j.1 then
        if x ∈ rightBdy α j then 1
        else if M.2 j x = false then n
        else 2 * q * α.v
      else
        if x ∈ α.U ∪ α.V then 1
        else if M.2 j x = false then n
        else 2 * q * α.v := fun j x ↦ by
    rw [Fintype.card_eq_nat_card]
    dsimp only [Cell]
    split_ifs <;> simp
  have hcast_inj : ∀ {β γ : Type} (h : β = γ) {a b : β}, cast h a = cast h b → a = b := by
    rintro β _ rfl a b hab; exact hab
  let enc : (Fin (2 * q) → (Fin α.v ↪ Fin n)) → ∀ j x, Cell j x := fun Φ j x ↦
    if hL : j.1 = 2 * q - 1 then cast (by simp [Cell, hL]) (Φ j x)
    else if hint : 1 ≤ j.1 then
      if hRB : x ∈ rightBdy α j then cast (by simp [Cell, hL, hint, hRB]) ()
      else if hRf : M.2 j x = false then cast (by simp [Cell, hL, hint, hRB, hRf]) (Φ j x)
      else cast (by simp [Cell, hL, hint, hRB, hRf])
        (if hex : ∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x then
          (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)
        else (⟨0, by omega⟩, ⟨0, hv⟩))
    else
      if hUV : x ∈ α.U ∪ α.V then
        cast (by simp only [Cell, ite_eq_right hL, ite_eq_right hint, ite_eq_left hUV]) ()
      else if hRf : M.2 j x = false then
        cast (by simp only [Cell, ite_eq_right hL, ite_eq_right hint, ite_eq_right hUV,
          ite_eq_left hRf]) (Φ j x)
      else
        cast (by simp only [Cell, ite_eq_right hL, ite_eq_right hint, ite_eq_right hUV,
          ite_eq_right hRf])
          (if hex : ∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x then
            (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)
          else (⟨0, by omega⟩, ⟨0, hv⟩))
  have hinj : Set.InjOn enc ↑S := by
    intro Φ₁ h₁ Φ₂ h₂ hEq
    obtain ⟨hW₁, _, hR₁⟩ := hS Φ₁ h₁
    obtain ⟨hW₂, _, hR₂⟩ := hS Φ₂ h₂
    have hb₁ := traceWalk_boundary_eq hq hW₁
    have hb₂ := traceWalk_boundary_eq hq hW₂
    have hstep : ∀ (d : ℕ) (hd : d < 2 * q),
        Φ₁ ⟨2 * q - 1 - d, by omega⟩ = Φ₂ ⟨2 * q - 1 - d, by omega⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        let j : Fin (2 * q) := ⟨2 * q - 1 - d, by omega⟩
        refine Function.Embedding.ext fun x ↦ ?_
        change Φ₁ j x = Φ₂ j x
        have hcell := congrFun (congrFun hEq j) x
        by_cases hL : j.1 = 2 * q - 1
        · simp only [enc, hL, ↓reduceDIte] at hcell
          exact hcast_inj _ hcell
        · have hjlt : j.1 + 1 < 2 * q := by dsimp [j] at hL ⊢; omega
          by_cases hint : 1 ≤ j.1
          · by_cases hRB : x ∈ rightBdy α j
            · have hnext := ih (d - 1) (by dsimp [j] at hL; omega) (by omega)
              have hidx : (⟨2 * q - 1 - (d - 1), by omega⟩ : Fin (2 * q)) = ⟨j.1 + 1, hjlt⟩ :=
                Fin.ext (by dsimp [j] at hL ⊢; omega)
              rw [hidx] at hnext
              rw [← hb₁.2.1 j hjlt x hRB, ← hb₂.2.1 j hjlt x hRB]
              exact congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hnext
            · by_cases hRf : M.2 j x = false
              · simp only [enc, hL, hint, hRB, hRf, ↓reduceDIte] at hcell
                exact hcast_inj _ hcell
              · have hRt : M.2 j x = true := Bool.eq_true_of_not_eq_false hRf
                have hex₁ : ∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ₁ j' y = Φ₁ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasRight_eq, hR₁]; exact hRt)
                have hex₂ : ∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ₂ j' y = Φ₂ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasRight_eq, hR₂]; exact hRt)
                simp only [enc, hL, hint, hRB, hRf, ↓reduceDIte] at hcell
                have hcell' := hcast_inj _ hcell
                simp only [hex₁, hex₂, ↓reduceDIte] at hcell'
                let j₁ := Classical.choose hex₁
                let y₁ := Classical.choose (Classical.choose_spec hex₁).2
                let j₂ := Classical.choose hex₂
                let y₂ := Classical.choose (Classical.choose_spec hex₂).2
                have hj'eq : j₁ = j₂ := congrArg Prod.fst hcell'
                have hyeq : y₁ = y₂ := congrArg Prod.snd hcell'
                have hgt₁ : j.1 < j₁.1 := (Classical.choose_spec hex₁).1
                have hs₁ : Φ₁ j₁ y₁ = Φ₁ j x := Classical.choose_spec (Classical.choose_spec hex₁).2
                have hs₂ : Φ₂ j₂ y₂ = Φ₂ j x := Classical.choose_spec (Classical.choose_spec hex₂).2
                let d' := 2 * q - 1 - j₁.1
                have hd'_lt : d' < d := by dsimp [j, d'] at hgt₁ ⊢; have := j₁.2; omega
                have hprev := ih d' hd'_lt (by dsimp [d']; omega)
                have hmk : (⟨2 * q - 1 - d', by omega⟩ : Fin (2 * q)) = j₁ :=
                  Fin.ext (by dsimp [d']; have := j₁.2; omega)
                rw [hmk] at hprev
                calc Φ₁ j x = Φ₁ j₁ y₁ := hs₁.symm
                  _ = Φ₂ j₁ y₁ := congrArg (fun f : Fin α.v ↪ Fin n ↦ f y₁) hprev
                  _ = Φ₂ j₂ y₂ := by rw [hj'eq, hyeq]
                  _ = Φ₂ j x := hs₂
          · have hj0 : j.1 = 0 := by omega
            by_cases hUV : x ∈ α.U ∪ α.V
            · rcases Finset.mem_union.mp hUV with hxU | hxV
              · have hprev := ih 0 (by dsimp [j] at hL; omega) (by omega)
                have hjzero : j = ⟨0, by omega⟩ := Fin.ext hj0
                have hmk : (⟨2 * q - 1 - 0, by omega⟩ : Fin (2 * q)) = ⟨2 * q - 1, by omega⟩ :=
                  Fin.ext (by simp)
                rw [hmk] at hprev
                rw [hjzero, ← hb₁.2.2 x hxU, ← hb₂.2.2 x hxU]
                exact congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hprev
              · have hRB : x ∈ rightBdy α j := by simp [rightBdy_eq, hj0, hxV]
                have hnext := ih (d - 1) (by dsimp [j] at hL; omega) (by omega)
                have hidx : (⟨2 * q - 1 - (d - 1), by omega⟩ : Fin (2 * q)) = ⟨j.1 + 1, hjlt⟩ :=
                  Fin.ext (by dsimp [j] at hL ⊢; omega)
                rw [hidx] at hnext
                rw [← hb₁.2.1 j hjlt x hRB, ← hb₂.2.1 j hjlt x hRB]
                exact congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hnext
            · by_cases hRf : M.2 j x = false
              · simp only [enc, hL, hint, hUV, hRf, ↓reduceDIte] at hcell
                exact hcast_inj _ hcell
              · have hRt : M.2 j x = true := Bool.eq_true_of_not_eq_false hRf
                have hex₁ : ∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ₁ j' y = Φ₁ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasRight_eq, hR₁]; exact hRt)
                have hex₂ : ∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ₂ j' y = Φ₂ j x :=
                  @of_decide_eq_true _ (Classical.propDecidable _)
                    (by rw [← hasRight_eq, hR₂]; exact hRt)
                simp only [enc, hL, hint, hUV, hRf, ↓reduceDIte] at hcell
                have hcell' := hcast_inj _ hcell
                simp only [hex₁, hex₂, ↓reduceDIte] at hcell'
                let j₁ := Classical.choose hex₁
                let y₁ := Classical.choose (Classical.choose_spec hex₁).2
                let j₂ := Classical.choose hex₂
                let y₂ := Classical.choose (Classical.choose_spec hex₂).2
                have hj'eq : j₁ = j₂ := congrArg Prod.fst hcell'
                have hyeq : y₁ = y₂ := congrArg Prod.snd hcell'
                have hgt₁ : j.1 < j₁.1 := (Classical.choose_spec hex₁).1
                have hs₁ : Φ₁ j₁ y₁ = Φ₁ j x := Classical.choose_spec (Classical.choose_spec hex₁).2
                have hs₂ : Φ₂ j₂ y₂ = Φ₂ j x := Classical.choose_spec (Classical.choose_spec hex₂).2
                let d' := 2 * q - 1 - j₁.1
                have hd'_lt : d' < d := by dsimp [j, d'] at hgt₁ ⊢; have := j₁.2; omega
                have hprev := ih d' hd'_lt (by dsimp [d']; omega)
                have hmk : (⟨2 * q - 1 - d', by omega⟩ : Fin (2 * q)) = j₁ :=
                  Fin.ext (by dsimp [d']; have := j₁.2; omega)
                rw [hmk] at hprev
                calc Φ₁ j x = Φ₁ j₁ y₁ := hs₁.symm
                  _ = Φ₂ j₁ y₁ := congrArg (fun f : Fin α.v ↪ Fin n ↦ f y₁) hprev
                  _ = Φ₂ j₂ y₂ := by rw [hj'eq, hyeq]
                  _ = Φ₂ j x := hs₂
    exact funext fun j ↦ by
      have h := hstep (2 * q - 1 - j.1) (by have := j.2; omega)
      have hmk : (⟨2 * q - 1 - (2 * q - 1 - j.1), by have := j.2; omega⟩ : Fin (2 * q)) = j :=
        Fin.ext (by dsimp; have := j.2; omega)
      rwa [hmk] at h
  have hcard_le : S.card ≤ ∏ j : Fin (2 * q), ∏ x : Fin α.v, Fintype.card (Cell j x) := by
    calc S.card
        ≤ (Finset.univ : Finset (∀ j x, Cell j x)).card :=
          Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = Fintype.card (∀ j x, Cell j x) := Finset.card_univ
      _ = ∏ j : Fin (2 * q), ∏ x : Fin α.v, Fintype.card (Cell j x) := by
          simp_rw [Fintype.card_pi]
  have hcardR : (S.card : ℝ) ≤
      ∏ j : Fin (2 * q), ∏ x : Fin α.v, (Fintype.card (Cell j x) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hcard_le
    simpa only [Nat.cast_prod] using this
  let j0 : Fin (2 * q) := ⟨0, by omega⟩
  let jL : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
  have hjne : j0 ≠ jL := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, jL] at this; omega
  have huniv : (Finset.univ : Finset (Fin (2 * q))) =
      insert j0 (insert jL (interiorCopies q)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, interiorCopies_eq, Finset.mem_filter, true_and,
      true_iff]
    by_cases h0 : j.1 = 0
    · left; exact Fin.ext h0
    · by_cases hL : j.1 = 2 * q - 1
      · right; left; exact Fin.ext hL
      · right; right; omega
  have hj0_not : j0 ∉ insert jL (interiorCopies q) := by
    simp only [Finset.mem_insert, interiorCopies_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or]
    exact ⟨hjne, by dsimp [j0]; omega⟩
  have hjL_not : jL ∉ interiorCopies q := by
    simp only [interiorCopies_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [jL]; omega
  rw [huniv, Finset.prod_insert hj0_not, Finset.prod_insert hjL_not] at hcardR
  have hL_eq : ∏ x : Fin α.v, (Fintype.card (Cell jL x) : ℝ) = (n : ℝ) ^ α.v := by
    simp [hcard_Cell, jL]
  have hint_eq : ∀ j ∈ interiorCopies q,
      ∏ x : Fin α.v, (Fintype.card (Cell j x) : ℝ) = ∏ x : Fin α.v, costR α n q M j x := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hjneL : j.1 ≠ 2 * q - 1 := by omega
    rw [hcard_Cell]
    dsimp only [costR]
    simp only [hjneL, hj1, ↓reduceIte]
    split_ifs <;> simp
  have h0_le : ∏ x : Fin α.v, (Fintype.card (Cell j0 x) : ℝ) ≤
      (n : ℝ) ^ α.isolatedVerts.card *
        ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK1 : (1 : ℝ) ≤ ((2 * q * α.v : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * q * α.v by nlinarith)
    have hper : ∀ x : Fin α.v,
        (Fintype.card (Cell j0 x) : ℝ) ≤
          (if x ∈ α.isolatedVerts then (n : ℝ) else 1) *
            (if x ∈ Finset.univ \ (α.U ∪ α.V) then ((2 * q * α.v : ℕ) : ℝ) else 1) := by
      intro x
      have hneL : j0.1 ≠ 2 * q - 1 := by dsimp [j0]; omega
      have hni : ¬ (1 ≤ j0.1) := by dsimp [j0]; omega
      rw [hcard_Cell]
      simp only [hneL, hni, ↓reduceIte]
      by_cases hUV : x ∈ α.U ∪ α.V
      · have hnotS : x ∉ Finset.univ \ (α.U ∪ α.V) := by simp [hUV]
        simp only [hUV, hnotS, ↓reduceIte, Nat.cast_one, mul_one]
        split_ifs <;> linarith
      · have hinS : x ∈ Finset.univ \ (α.U ∪ α.V) := by simp [hUV]
        simp only [hUV, hinS, ↓reduceIte]
        by_cases hRf : M.2 j0 x = false
        · have hxU : x ∉ α.U := fun h ↦ hUV (Finset.mem_union_left _ h)
          have hxV : x ∉ α.V := fun h ↦ hUV (Finset.mem_union_right _ h)
          have hLf : M.1 j0 x = false := hM.1 x
          have hiso : x ∈ α.isolatedVerts := hM.2.2.2.2.2.1 j0 x hxU hxV hLf hRf
          simp only [hRf, hiso, ↓reduceIte]
          calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * ((2 * q * α.v : ℕ) : ℝ) := by gcongr
        · rw [ite_eq_right hRf]
          split_ifs
          · calc ((2 * q * α.v : ℕ) : ℝ) = 1 * ((2 * q * α.v : ℕ) : ℝ) := (one_mul _).symm
              _ ≤ (n : ℝ) * ((2 * q * α.v : ℕ) : ℝ) := by gcongr
          · simp
    calc ∏ x : Fin α.v, (Fintype.card (Cell j0 x) : ℝ)
        ≤ ∏ x : Fin α.v, ((if x ∈ α.isolatedVerts then (n : ℝ) else 1) *
            (if x ∈ Finset.univ \ (α.U ∪ α.V) then ((2 * q * α.v : ℕ) : ℝ) else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun x _ ↦ hper x)
      _ = (∏ x : Fin α.v, if x ∈ α.isolatedVerts then (n : ℝ) else 1) *
            (∏ x : Fin α.v,
              if x ∈ Finset.univ \ (α.U ∪ α.V) then ((2 * q * α.v : ℕ) : ℝ) else 1) :=
          Finset.prod_mul_distrib
      _ = (n : ℝ) ^ α.isolatedVerts.card *
            ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
          rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter,
            Finset.prod_const, Finset.prod_const]
  have hint_prod : ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, (Fintype.card (Cell j x) : ℝ) =
      ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x :=
    Finset.prod_congr rfl hint_eq
  rw [hL_eq, hint_prod] at hcardR
  have hint_nn : 0 ≤ ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      unfold costR; split_ifs <;> positivity
  calc (S.card : ℝ)
      ≤ (∏ x : Fin α.v, (Fintype.card (Cell j0 x) : ℝ)) * (n : ℝ) ^ α.v *
          (∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x) := by linarith
    _ ≤ ((n : ℝ) ^ α.isolatedVerts.card *
          ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card) * (n : ℝ) ^ α.v *
          (∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x) := by gcongr
    _ = (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
          ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
          ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x := by
        rw [pow_add]; ring

/-- Per-copy product of left-to-right and right-to-left costs at an interior copy `j`. -/
private lemma prod_costL_mul_costR_le (α : AugShape) {n q : ℕ}
    (hn : 1 ≤ n) (hv : 1 ≤ α.v) (hq : 1 ≤ q)
    {M : Mask α q} (hM : ValidMask α q hq M)
    {j : Fin (2 * q)} (hj : j ∈ interiorCopies q) :
    (∏ x : Fin α.v, costL α n q M j x) * (∏ x : Fin α.v, costR α n q M j x) ≤
      (n : ℝ) ^ (α.v - (sepOfMask M.1 M.2 j).card + α.isolatedVerts.card) *
        ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp (sepOfMask M.1 M.2 j)) := by
  classical
  obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
  let S := sepOfMask M.1 M.2 j
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK1 : (1 : ℝ) ≤ ((2 * q * α.v : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * q * α.v by nlinarith)
  let pN : Fin α.v → ℕ := fun x ↦
    (if x ∉ S then 1 else 0) + (if x ∈ α.isolatedVerts then 1 else 0)
  let pK : Fin α.v → ℕ := fun x ↦
    (if x ∈ Finset.univ \ (α.U ∪ α.V) then 1 else 0) +
      (if x ∈ S \ (α.U ∩ α.V) then 1 else 0)
  have hper : ∀ x : Fin α.v,
      costL α n q M j x * costR α n q M j x ≤
        (n : ℝ) ^ (pN x) * ((2 * q * α.v : ℕ) : ℝ) ^ (pK x) := by
    intro x
    have hAB_union : leftBdy α j ∪ rightBdy α j = α.U ∪ α.V := by
      simp only [leftBdy_eq, rightBdy_eq]; split_ifs <;> [rfl; exact Finset.union_comm _ _]
    have hAB_inter : leftBdy α j ∩ rightBdy α j = α.U ∩ α.V := by
      simp only [leftBdy_eq, rightBdy_eq]; split_ifs <;> [rfl; exact Finset.inter_comm _ _]
    have hmemS : x ∈ S ↔ M.1 j x = true ∧ M.2 j x = true := by
      simp [S, sepOfMask_eq]
    have hUmem : x ∈ α.U ∪ α.V ↔ x ∈ leftBdy α j ∨ x ∈ rightBdy α j := by
      rw [← hAB_union, Finset.mem_union]
    have hImem : x ∈ α.U ∩ α.V ↔ x ∈ leftBdy α j ∧ x ∈ rightBdy α j := by
      rw [← hAB_inter, Finset.mem_inter]
    have hmono : ∀ a b : ℕ, a ≤ pN x → b ≤ pK x →
        (n : ℝ) ^ a * ((2 * q * α.v : ℕ) : ℝ) ^ b ≤
          (n : ℝ) ^ (pN x) * ((2 * q * α.v : ℕ) : ℝ) ^ (pK x) := fun a b ha hb ↦
      mul_le_mul (pow_le_pow_right₀ hn1 ha) (pow_le_pow_right₀ hK1 hb)
        (by positivity) (by positivity)
    dsimp only [costL, costR]
    by_cases hA : x ∈ leftBdy α j <;> by_cases hB : x ∈ rightBdy α j
    · simp only [ite_eq_left hA, ite_eq_left hB, mul_one]
      simpa using hmono 0 0 (Nat.zero_le _) (Nat.zero_le _)
    · have hLt : M.1 j x = true := hM.2.2.1 j hj1 x hA
      have hxI : x ∉ α.U ∩ α.V := fun h ↦ hB (hImem.mp h).2
      cases hR : M.2 j x
      · have hxS : x ∉ S := by simp [hmemS, hR]
        have hpN : 1 ≤ pN x := by dsimp [pN]; simp [hxS]
        simp only [ite_eq_left hA, ite_eq_right hB, ↓reduceIte, one_mul]
        simpa using hmono 1 0 hpN (Nat.zero_le _)
      · have hxS : x ∈ S := hmemS.mpr ⟨hLt, hR⟩
        have hpK : 1 ≤ pK x := by
          dsimp [pK]; simp [Finset.mem_sdiff, hxS, hxI]
        simp only [ite_eq_left hA, ite_eq_right hB, Bool.true_eq_false, ↓reduceIte, one_mul]
        simpa using hmono 0 1 (Nat.zero_le _) hpK
    · have hRt : M.2 j x = true := hM.2.2.2.1 j hj2 x hB
      have hxI : x ∉ α.U ∩ α.V := fun h ↦ hA (hImem.mp h).1
      cases hL : M.1 j x
      · have hxS : x ∉ S := by simp [hmemS, hL]
        have hpN : 1 ≤ pN x := by dsimp [pN]; simp [hxS]
        simp only [ite_eq_right hA, ite_eq_left hB, ↓reduceIte, mul_one]
        simpa using hmono 1 0 hpN (Nat.zero_le _)
      · have hxS : x ∈ S := hmemS.mpr ⟨hL, hRt⟩
        have hpK : 1 ≤ pK x := by
          dsimp [pK]; simp [Finset.mem_sdiff, hxS, hxI]
        simp only [ite_eq_right hA, ite_eq_left hB, Bool.true_eq_false, ↓reduceIte, mul_one]
        simpa using hmono 0 1 (Nat.zero_le _) hpK
    · have hxUV : x ∉ α.U ∪ α.V := fun h ↦ (hUmem.mp h).elim hA hB
      have hxI : x ∉ α.U ∩ α.V := fun h ↦ hA (hImem.mp h).1
      have hxInt : x ∈ Finset.univ \ (α.U ∪ α.V) := by simp [hxUV]
      cases hL : M.1 j x <;> cases hR : M.2 j x
      · have hxS : x ∉ S := by simp [hmemS, hL]
        have hxU : x ∉ α.U := fun h ↦ hxUV (Finset.mem_union_left _ h)
        have hxV : x ∉ α.V := fun h ↦ hxUV (Finset.mem_union_right _ h)
        have hiso : x ∈ α.isolatedVerts := hM.2.2.2.2.2.1 j x hxU hxV hL hR
        have hpN : 2 ≤ pN x := by dsimp [pN]; simp [hxS, hiso]
        simp only [ite_eq_right hA, ite_eq_right hB, ↓reduceIte]
        simpa [sq] using hmono 2 0 hpN (Nat.zero_le _)
      · have hxS : x ∉ S := by simp [hmemS, hL]
        have hpN : 1 ≤ pN x := by dsimp [pN]; simp [hxS]
        have hpK : 1 ≤ pK x := by dsimp [pK]; simp [hxInt]
        simp only [ite_eq_right hA, ite_eq_right hB, Bool.true_eq_false, ↓reduceIte]
        simpa using hmono 1 1 hpN hpK
      · have hxS : x ∉ S := by simp [hmemS, hR]
        have hpN : 1 ≤ pN x := by dsimp [pN]; simp [hxS]
        have hpK : 1 ≤ pK x := by dsimp [pK]; simp [hxInt]
        simp only [ite_eq_right hA, ite_eq_right hB, Bool.true_eq_false, ↓reduceIte]
        simpa [mul_comm] using hmono 1 1 hpN hpK
      · have hxS : x ∈ S := hmemS.mpr ⟨hL, hR⟩
        have hpK : 2 ≤ pK x := by dsimp [pK]; simp [hxInt, Finset.mem_sdiff, hxS, hxI]
        simp only [ite_eq_right hA, ite_eq_right hB, Bool.true_eq_false, ↓reduceIte]
        simpa [sq] using hmono 0 2 (Nat.zero_le _) hpK
  rw [← Finset.prod_mul_distrib]
  have hnn : ∀ x : Fin α.v, 0 ≤ costL α n q M j x * costR α n q M j x := fun x ↦ by
    unfold costL costR; split_ifs <;> positivity
  calc ∏ x : Fin α.v, (costL α n q M j x * costR α n q M j x)
      ≤ ∏ x : Fin α.v, ((n : ℝ) ^ (pN x) * ((2 * q * α.v : ℕ) : ℝ) ^ (pK x)) :=
        Finset.prod_le_prod₀ (fun x _ ↦ hnn x) (fun x _ ↦ hper x)
    _ = (∏ x : Fin α.v, (n : ℝ) ^ (pN x)) *
          (∏ x : Fin α.v, ((2 * q * α.v : ℕ) : ℝ) ^ (pK x)) := Finset.prod_mul_distrib
    _ = (n : ℝ) ^ (∑ x : Fin α.v, pN x) *
          ((2 * q * α.v : ℕ) : ℝ) ^ (∑ x : Fin α.v, pK x) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    _ = (n : ℝ) ^ (α.v - S.card + α.isolatedVerts.card) *
          ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp S) := by
        congr 2
        · simp only [pN, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
          congr 1
          · have : (Finset.univ.filter fun x : Fin α.v ↦ x ∉ S) = Finset.univ \ S := by
              ext x; simp
            rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin]
          · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp only [pK, AugShape.sepCombExp_eq, Finset.sum_add_distrib, Finset.sum_boole,
          Nat.cast_id]
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ### Step D: Trace power calculation and probabilistic norm bound -/

/-- **Theorem (`thm:tracepowercalculations`, `appendix-norm-bounds.tex:69-153`)**:
for any proper augmented shape `α` (`α.E.Nodup`, `α.Q_quasi = 0`, `∀ e ∈ α.E, e ∉ α.F_miss`),
any `q ≥ 1`, and any `0 < p ≤ 1 / 2`, the `2q`-th trace moment of `α.orderedGraphMatrix n p ω`
satisfies:
`E[tr((M_α^(ord) (M_α^(ord))ᵀ)^q)] ≤ max_{S sep of α} (n^{|S|} * (4^{w(α)} *
  n^{(|V(α)| - |S| + |I_α|)/2} * (√(2q |V(α)|))^{sepCombExp α S} * (√((1-p)/p))^{|E(S)|})^{2q})`. -/
theorem trace_power_ordered_bound {n q : ℕ} {p : ℝ} (hq : 1 ≤ q) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        ((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ) ^ q).trace) ≤
      Finset.sup' α.separators α.separators_nonempty fun S ↦
        (n : ℝ) ^ S.card *
          ((4 : ℝ) ^ α.vertexExcess *
            (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (Real.sqrt ((2 * q * α.v : ℕ) : ℝ)) ^ (α.sepCombExp S) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card) ^ (2 * q) := by
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hbase_ge1 : 1 ≤ Real.sqrt ((1 - p) / p) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg h1p.le hp0.le), one_pow, le_div_iff₀ hp0]
    linarith
  -- Define the per-separator term `f S`:
  let f : Finset (Fin α.v) → ℝ := fun S ↦
    (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (Real.sqrt ((2 * q * α.v : ℕ) : ℝ)) ^ (α.sepCombExp S) *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card
  have hf_nn : ∀ S, 0 ≤ f S := fun S ↦ by dsimp only [f]; positivity
  -- Align RHS `sup'` with `fun S ↦ (n : ℝ) ^ S.card * ((4 : ℝ) ^ α.vertexExcess * f S) ^ (2 * q)`:
  have hsup_eq :
      (Finset.sup' α.separators α.separators_nonempty fun S ↦
        (n : ℝ) ^ S.card *
          ((4 : ℝ) ^ α.vertexExcess *
            (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (Real.sqrt ((2 * q * α.v : ℕ) : ℝ)) ^ (α.sepCombExp S) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card) ^ (2 * q)) =
      Finset.sup' α.separators α.separators_nonempty fun S ↦
        (n : ℝ) ^ S.card * ((4 : ℝ) ^ α.vertexExcess * f S) ^ (2 * q) := by
    refine Finset.sup'_congr _ rfl fun S _ ↦ ?_
    dsimp only [f]; ring
  rw [hsup_eq]
  -- Degenerate case `α.v = 0`:
  by_cases hv0 : α.v = 0
  · have htr1 : ∀ ω : NonDiagEdge n → Bool,
        ((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ) ^ q).trace = 1 := by
      intro ω
      rw [trace_pow_orderedGraphMatrix α n p ω hq]
      let : Unique (Fin α.v ↪ Fin n) :=
        ⟨⟨⟨fun x ↦ Fin.elim0 (hv0 ▸ x), fun x ↦ Fin.elim0 (hv0 ▸ x)⟩⟩,
          fun g ↦ Function.Embedding.ext fun x ↦ Fin.elim0 (hv0 ▸ x)⟩
      rw [Fintype.sum_unique]
      have hW : TraceWalk α n q default :=
        ⟨fun _ v ↦ Fin.elim0 (hv0 ▸ v.1), fun _ u ↦ Fin.elim0 (hv0 ▸ u.1)⟩
      simp only [hW, ↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hE0 : α.E = 0 := Multiset.eq_zero_of_forall_notMem fun e _ ↦
        Sym2.inductionOn e.1 fun a _ ↦ Fin.elim0 (hv0 ▸ a)
      have hF0 : α.F_miss = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦
        Sym2.inductionOn e.1 fun a _ ↦ Fin.elim0 (hv0 ▸ a)
      simp [AugRibbon.weight_eq, hE0, hF0, hQ, indSetIndicator_eq_ite]
    simp_rw [htr1]
    have havg1 : Cslib.BitString.bernoulliAverage p (fun _ : NonDiagEdge n →
      Bool ↦ (1 : ℝ)) = 1 := by
      simpa using bernoulliAverage_prod_factor (ι := NonDiagEdge n) p (fun _ _ ↦ 1)
    rw [havg1]
    have hU0 : α.U = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 (hv0 ▸ x)
    have hV0 : α.V = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 (hv0 ▸ x)
    have hI0 : α.isolatedVerts = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 (hv0 ▸ x)
    have hS0 : (∅ : Finset (Fin α.v)) ∈ α.separators := by
      rw [← hU0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVertexSep_left _ _ _⟩
    have hvex : α.vertexExcess = 0 := by simp [AugShape.vertexExcess_eq, hv0, hU0, hV0]
    have hcomb : α.sepCombExp ∅ = 0 := by
      have : IsEmpty (Fin α.v) := by rw [hv0]; infer_instance
      simp [AugShape.sepCombExp_eq, Finset.eq_empty_of_isEmpty]
    refine le_trans ?_ (Finset.le_sup' (f := fun S ↦
      (n : ℝ) ^ S.card * ((4 : ℝ) ^ α.vertexExcess * f S) ^ (2 * q)) hS0)
    simp only [Finset.card_empty, pow_zero, one_mul, hvex, Real.rpow_zero, f, hv0, hI0,
      Nat.sub_zero, add_zero, Nat.cast_zero, zero_div, hcomb, mul_one]
    have : (1 : ℝ) ≤ (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges ∅).card := one_le_pow₀ hbase_ge1
    exact one_le_pow₀ this
  -- Degenerate case `n = 0` (with `α.v ≥ 1`):
  by_cases hn0 : n = 0
  · have htr0 : ∀ ω : NonDiagEdge n → Bool,
        ((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ) ^ q).trace = 0 := by
      intro ω
      rw [trace_pow_orderedGraphMatrix α n p ω hq]
      refine Finset.sum_eq_zero fun Φ _ ↦ ?_
      exact Fin.elim0 (hn0 ▸ Φ ⟨0, by omega⟩ ⟨0, by omega⟩)
    simp_rw [htr0]
    have havg0 : Cslib.BitString.bernoulliAverage p (fun _ : NonDiagEdge n →
      Bool ↦ (0 : ℝ)) = 0 := by
      unfold Cslib.BitString.bernoulliAverage; simp
    rw [havg0]
    obtain ⟨S₀, hS₀⟩ := α.separators_nonempty
    exact le_trans (by positivity) (Finset.le_sup' (f := fun S ↦
      (n : ℝ) ^ S.card * ((4 : ℝ) ^ α.vertexExcess * f S) ^ (2 * q)) hS₀)
  -- Main non-degenerate case `1 ≤ n` and `1 ≤ α.v`:
  have hn1 : 1 ≤ n := by omega
  have hv1 : 1 ≤ α.v := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hK1 : (1 : ℝ) ≤ ((2 * q * α.v : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * q * α.v by nlinarith)
  -- Expand trace inside `bernoulliAverage`:
  have hlin : Cslib.BitString.bernoulliAverage p (fun ω ↦
        ((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ) ^ q).trace) =
      ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
        if TraceWalk α n q Φ then
          Cslib.BitString.bernoulliAverage p
            (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)
        else 0 := by
    simp_rw [trace_pow_orderedGraphMatrix α n p _ hq]
    unfold Cslib.BitString.bernoulliAverage
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    by_cases hW : TraceWalk α n q Φ
    · simp [hW]
    · simp [hW]
  rw [hlin]
  -- Pick maximizer `S*` of `f S` over `α.separators`:
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    Finset.exists_max_image α.separators f α.separators_nonempty
  -- Group nonzero `TraceWalk` terms by their valid mask `M = (hasLeft Φ, hasRight Φ)`:
  let GoodΦ := Finset.univ.filter fun Φ : Fin (2 * q) → (Fin α.v ↪ Fin n) ↦
    TraceWalk α n q Φ ∧
      Cslib.BitString.bernoulliAverage p
        (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω) ≠ 0
  let VM := Finset.univ.filter (ValidMask α q hq)
  have hsum_good : ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
        (if TraceWalk α n q Φ then
          Cslib.BitString.bernoulliAverage p
            (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)
        else 0) ≤
      ∑ M ∈ VM, ∑ Φ ∈ GoodΦ.filter (fun Φ ↦ (hasLeft Φ, hasRight Φ) = M),
        |Cslib.BitString.bernoulliAverage p
          (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)| := by
    have h1 : ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
          (if TraceWalk α n q Φ then
            Cslib.BitString.bernoulliAverage p
              (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)
          else 0) =
        ∑ Φ ∈ GoodΦ, Cslib.BitString.bernoulliAverage p
          (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω) := by
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_congr ?_ fun Φ hΦ ↦ by
        have hW := (Finset.mem_filter.mp hΦ).2
        by_cases h : TraceWalk α n q Φ
        · simp [h]
        · simp [h] at hW
      ext Φ
      simp only [GoodΦ, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hW : TraceWalk α n q Φ <;> simp [hW]
    rw [h1]
    have h2 : ∑ Φ ∈ GoodΦ, Cslib.BitString.bernoulliAverage p
          (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω) ≤
        ∑ Φ ∈ GoodΦ, |Cslib.BitString.bernoulliAverage p
          (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)| :=
      Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    refine h2.trans_eq ?_
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun Φ hΦ ↦ ?_) _
    obtain ⟨hW, hne⟩ := (Finset.mem_filter.mp hΦ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      validMask_of_traceWalk hq hp0 hp12 α hE hQ hdisj hW hne⟩
  -- Bound each valid-mask fiber by `(n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q)`:
  have hfiber : ∀ M ∈ VM,
      ∑ Φ ∈ GoodΦ.filter (fun Φ ↦ (hasLeft Φ, hasRight Φ) = M),
        |Cslib.BitString.bernoulliAverage p
          (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)| ≤
      (n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q) := by
    intro M hMmem
    have hM := (Finset.mem_filter.mp hMmem).2
    let fib := GoodΦ.filter (fun Φ ↦ (hasLeft Φ, hasRight Φ) = M)
    have hfib : ∀ Φ ∈ fib, TraceWalk α n q Φ ∧ hasLeft Φ = M.1 ∧ hasRight Φ = M.2 := fun Φ hΦ ↦ by
      obtain ⟨hG, hMeq⟩ := Finset.mem_filter.mp hΦ
      exact ⟨(Finset.mem_filter.mp hG).2.1, congrArg Prod.fst hMeq, congrArg Prod.snd hMeq⟩
    let Efac : ℝ := ∏ j ∈ interiorCopies q,
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges (sepOfMask M.1 M.2 j)).card
    have hsum_le : ∑ Φ ∈ fib,
          |Cslib.BitString.bernoulliAverage p
            (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)| ≤
        (fib.card : ℝ) * Efac := by
      calc ∑ Φ ∈ fib, _
          ≤ ∑ _Φ ∈ fib, Efac := Finset.sum_le_sum fun Φ hΦ ↦ by
              have hMeq := (Finset.mem_filter.mp hΦ).2
              have hL : hasLeft Φ = M.1 := congrArg Prod.fst hMeq
              have hR : hasRight Φ = M.2 := congrArg Prod.snd hMeq
              have hb := abs_bernoulliAverage_traceWalk_le hp0 hp12 α hE hQ Φ
              rwa [hL, hR] at hb
        _ = (fib.card : ℝ) * Efac := by rw [Finset.sum_const, nsmul_eq_mul]
    -- Bound `(fib.card : ℝ) ^ 2 ≤ N_L * N_R`:
    have hL := card_walks_with_mask_le_L α hn1 hv1 hq hM fib hfib
    have hR := card_walks_with_mask_le_R α hn1 hv1 hq hM fib hfib
    have hsq : ((fib.card : ℝ) * Efac) ^ 2 ≤
        ((n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q)) ^ 2 := by
      -- Combine `N_L * N_R * Efac^2`:
      let P_int := ∏ j ∈ interiorCopies q, (f (sepOfMask M.1 M.2 j)) ^ 2
      have hLR_int :
          ((∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x) *
            (∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x)) * Efac ^ 2 ≤ P_int := by
        rw [← Finset.prod_mul_distrib, show Efac ^ 2 = ∏ j ∈ interiorCopies q,
          ((Real.sqrt ((1 - p) / p)) ^ (α.sepEdges (sepOfMask M.1 M.2 j)).card) ^ 2 by
            rw [Finset.prod_pow], ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ ↦ by
          have hcL : 0 ≤ ∏ x : Fin α.v, costL α n q M j x :=
            Finset.prod_nonneg fun _ _ ↦ by unfold costL; split_ifs <;> positivity
          have hcR : 0 ≤ ∏ x : Fin α.v, costR α n q M j x :=
            Finset.prod_nonneg fun _ _ ↦ by unfold costR; split_ifs <;> positivity
          positivity) fun j hj ↦ ?_
        have hcopy := prod_costL_mul_costR_le α hn1 hv1 hq hM hj
        have hf2 : (f (sepOfMask M.1 M.2 j)) ^ 2 =
            (n : ℝ) ^ (α.v - (sepOfMask M.1 M.2 j).card + α.isolatedVerts.card) *
              ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp (sepOfMask M.1 M.2 j)) *
              ((Real.sqrt ((1 - p) / p)) ^ (α.sepEdges (sepOfMask M.1 M.2 j)).card) ^ 2 := by
          dsimp only [f]
          rw [mul_pow, mul_pow]
          congr 2
          · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
              div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
          · rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hf2]
        exact mul_le_mul_of_nonneg_right hcopy (sq_nonneg _)
      have hP_le : P_int ≤ ((f Sstar) ^ 2) ^ (2 * q - 2) := by
        have hstep : P_int ≤ ∏ _j ∈ interiorCopies q, (f Sstar) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
          have hsep : sepOfMask M.1 M.2 j ∈ α.separators :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.2.2.2.2.2.2 j hj1 hj2⟩
          exact pow_le_pow_left₀ (hf_nn _) (hSstar_max _ hsep) 2
        rw [Finset.prod_const, card_interiorCopies hq] at hstep
        exact hstep
      -- Compare endpoint factor against `n^{2 |S*|} * (f S*)^4`:
      have hend : ((n : ℝ) ^ (α.v + α.isolatedVerts.card) *
            ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card) ^ 2 ≤
          ((n : ℝ) ^ Sstar.card * (f Sstar) ^ 2) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have hfS2 : (f Sstar) ^ 2 =
            (n : ℝ) ^ (α.v - Sstar.card + α.isolatedVerts.card) *
              ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp Sstar) *
              ((Real.sqrt ((1 - p) / p)) ^ (α.sepEdges Sstar).card) ^ 2 := by
          dsimp only [f]; rw [mul_pow, mul_pow]
          congr 2
          · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
              div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
          · rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hfS2]
        have hle_v : Sstar.card ≤ α.v := by
          simpa [Fintype.card_fin] using Finset.card_le_univ Sstar
        have hn_eq : (n : ℝ) ^ Sstar.card * (n : ℝ) ^ (α.v - Sstar.card + α.isolatedVerts.card) =
            (n : ℝ) ^ (α.v + α.isolatedVerts.card) := by
          rw [← pow_add]; congr 1; omega
        have hK_le : ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card ≤
            ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp Sstar) :=
          pow_le_pow_right₀ hK1 (Nat.le_add_right _ _)
        have hE_ge1 : (1 : ℝ) ≤ ((Real.sqrt ((1 - p) / p)) ^ (α.sepEdges Sstar).card) ^ 2 :=
          one_le_pow₀ (one_le_pow₀ hbase_ge1)
        calc (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
              ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card
            = (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
                ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ (α.v + α.isolatedVerts.card) *
                ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp Sstar) *
                ((Real.sqrt ((1 - p) / p)) ^ (α.sepEdges Sstar).card) ^ 2 := by gcongr
          _ = (n : ℝ) ^ Sstar.card *
                ((n : ℝ) ^ (α.v - Sstar.card + α.isolatedVerts.card) *
                  ((2 * q * α.v : ℕ) : ℝ) ^ (α.sepCombExp Sstar) *
                  ((Real.sqrt ((1 - p) / p)) ^ (α.sepEdges Sstar).card) ^ 2) := by
              rw [← mul_assoc, ← mul_assoc, hn_eq]
      have hmul_LR : (fib.card : ℝ) ^ 2 * Efac ^ 2 ≤
          ((n : ℝ) ^ (α.v + α.isolatedVerts.card) *
            ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card) ^ 2 * P_int := by
        have hcL_nn : 0 ≤ ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x :=
          Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
            unfold costL; split_ifs <;> positivity
        have h1 : (fib.card : ℝ) * (fib.card : ℝ) ≤
            ((n : ℝ) ^ (α.v + α.isolatedVerts.card) *
              ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
              ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x) *
            ((n : ℝ) ^ (α.v + α.isolatedVerts.card) *
              ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
              ∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x) :=
          mul_le_mul hL hR (Nat.cast_nonneg _) (mul_nonneg (by positivity) hcL_nn)
        rw [sq]
        calc (fib.card : ℝ) * (fib.card : ℝ) * Efac ^ 2
            ≤ _ * Efac ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = ((n : ℝ) ^ (α.v + α.isolatedVerts.card) *
                ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card) ^ 2 *
                (((∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costL α n q M j x) *
                  (∏ j ∈ interiorCopies q, ∏ x : Fin α.v, costR α n q M j x)) * Efac ^ 2) := by
                ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hLR_int (sq_nonneg _)
      have hP_nn : 0 ≤ P_int := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      have hq2 : 2 + (2 * q - 2) = 2 * q := by omega
      calc ((fib.card : ℝ) * Efac) ^ 2 = (fib.card : ℝ) ^ 2 * Efac ^ 2 := mul_pow _ _ 2
        _ ≤ ((n : ℝ) ^ (α.v + α.isolatedVerts.card) *
              ((2 * q * α.v : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card) ^ 2 * P_int := hmul_LR
        _ ≤ ((n : ℝ) ^ Sstar.card * (f Sstar) ^ 2) ^ 2 * ((f Sstar) ^ 2) ^ (2 * q - 2) :=
            mul_le_mul hend hP_le hP_nn (sq_nonneg _)
        _ = ((n : ℝ) ^ Sstar.card) ^ 2 *
              (((f Sstar) ^ 2) ^ 2 * ((f Sstar) ^ 2) ^ (2 * q - 2)) := by
            rw [mul_pow]; ring
        _ = ((n : ℝ) ^ Sstar.card) ^ 2 * ((f Sstar) ^ 2) ^ (2 * q) := by
            rw [← pow_add, hq2]
        _ = ((n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q)) ^ 2 := by
            generalize f Sstar = y
            rw [mul_pow, ← pow_mul y 2 (2 * q), ← pow_mul y (2 * q) 2, mul_comm 2 (2 * q)]
    exact hsum_le.trans (le_of_sq_le_sq hsq (mul_nonneg (by positivity) (pow_nonneg (hf_nn _) _)))
  -- Sum over all valid masks `M ∈ VM` and compare to `sup'`:
  have hmask := card_validMasks_le α hq
  calc ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
        (if TraceWalk α n q Φ then
          Cslib.BitString.bernoulliAverage p
            (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)
        else 0)
      ≤ ∑ M ∈ VM, ∑ Φ ∈ GoodΦ.filter (fun Φ ↦ (hasLeft Φ, hasRight Φ) = M),
          |Cslib.BitString.bernoulliAverage p
            (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)| := hsum_good
    _ ≤ ∑ _M ∈ VM, ((n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q)) := Finset.sum_le_sum hfiber
    _ = (VM.card : ℝ) * ((n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ ((2 * q : ℝ) * α.vertexExcess) * ((n : ℝ) ^ Sstar.card * (f Sstar) ^ (2 * q)) :=
        mul_le_mul_of_nonneg_right hmask (mul_nonneg (by positivity) (pow_nonneg (hf_nn _) _))
    _ = (n : ℝ) ^ Sstar.card * ((4 : ℝ) ^ α.vertexExcess * f Sstar) ^ (2 * q) := by
        have h4pow : ((4 : ℝ) ^ α.vertexExcess) ^ (2 * q) =
            (4 : ℝ) ^ ((2 * q : ℝ) * α.vertexExcess) := by
          rw [← Real.rpow_natCast _ (2 * q), ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        generalize f Sstar = y
        rw [mul_pow ((4 : ℝ) ^ α.vertexExcess) y, h4pow]; ring
    _ ≤ Finset.sup' α.separators α.separators_nonempty fun S ↦
          (n : ℝ) ^ S.card * ((4 : ℝ) ^ α.vertexExcess * f S) ^ (2 * q) :=
        Finset.le_sup' (f := fun S ↦
          (n : ℝ) ^ S.card * ((4 : ℝ) ^ α.vertexExcess * f S) ^ (2 * q)) hSstar_mem

/-- Strict Markov inequality under `Cslib.BitString.bernoulliAverage`: if `f ≥ 0`, `t > 0`,
`ε' > 0`, and `E[f] ≤ ε' * t`, then `Pr[f > t] < ε'`. -/
theorem bernoulliAverage_markov_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {t ε' : ℝ} (ht : 0 < t) (hε : 0 < ε')
    (hexp : Cslib.BitString.bernoulliAverage p f ≤ ε' * t) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦ if t < f ω then (1 : ℝ) else 0) < ε' := by
  classical
  have hw_nn : ∀ ω : ι → Bool, 0 ≤ Cslib.BitString.bernoulliWeight p ω := fun ω ↦ by
    unfold Cslib.BitString.bernoulliWeight
    exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
  by_cases hex : ∃ ω : ι → Bool, 0 < Cslib.BitString.bernoulliWeight p ω ∧ t < f ω
  · have hstrict : Cslib.BitString.bernoulliAverage p
        (fun ω ↦ if t < f ω then (1 : ℝ) else 0) * t < Cslib.BitString.bernoulliAverage p f := by
      unfold Cslib.BitString.bernoulliAverage
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun ω _ ↦ ?_) ?_
      · by_cases hlt : t < f ω
        · simp only [hlt, ↓reduceIte, mul_one]
          exact mul_le_mul_of_nonneg_left hlt.le (hw_nn ω)
        · simp only [hlt, ↓reduceIte, mul_zero, zero_mul]
          exact mul_nonneg (hw_nn ω) (hf ω)
      · obtain ⟨ω₀, hw₀, hlt₀⟩ := hex
        refine ⟨ω₀, Finset.mem_univ _, ?_⟩
        simp only [hlt₀, ↓reduceIte, mul_one]
        exact mul_lt_mul_of_pos_left hlt₀ hw₀
    have hlt : Cslib.BitString.bernoulliAverage p (fun ω ↦ if t < f ω then (1 : ℝ) else 0) * t <
        ε' * t := lt_of_lt_of_le hstrict hexp
    exact lt_of_mul_lt_mul_right hlt ht.le
  · push Not at hex
    have h0 : Cslib.BitString.bernoulliAverage p (fun ω ↦ if t < f ω then (1 : ℝ) else 0) = 0 := by
      unfold Cslib.BitString.bernoulliAverage
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hlt : t < f ω
      · have hw0 : Cslib.BitString.bernoulliWeight p ω = 0 :=
          le_antisymm (by by_contra h; exact not_le_of_gt hlt (hex ω (not_le.mp h))) (hw_nn ω)
        rw [hw0, zero_mul]
      · simp [hlt]
    rw [h0]; exact hε

/-- **Ordered-tuple probabilistic norm bound (`psdness.tex:1385-1419`)**:
if `D_SoS ≥ 1`, `D_V ≥ 1`, `n ≥ 1`, `D_SoS * log n ≤ D_V`, `0 < p ≤ 1 / 2`, `ε' > 0`, and `α` is a
proper shape (`α.E.Nodup`, `α.Q_quasi = 0`, `∀ e ∈ α.E, e ∉ α.F_miss`) with `|U_α|, |V_α| ≤ D_SoS`
and `|V(α)| ≤ 3 * D_V`, then with failure probability strictly less than `ε'`:
`‖M_α^(ordered)‖ ≤ 2 * (1 / ε')^{1 / (2 D_V)} * max_{S sep of α} (n^{(|V(α)| - |S| + |I_α|)/2} *
  4^{w(α)} * (5 D_V)^{sepCombExp α S} * (√((1-p)/p))^{|E(S)|})`. -/
theorem ordered_probabilistic_norm_bound {n D_SoS D_V : ℕ} {p ε' : ℝ}
    (hn : 1 ≤ n) (hDS : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hDV_log : (D_SoS : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hε : 0 < ε')
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss)
    (hU : α.U.card ≤ D_SoS) (_hV : α.V.card ≤ D_SoS) (hv : α.v ≤ 3 * D_V) :
    let B : ℝ := 2 * (1 / ε') ^ (1 / (2 * (D_V : ℝ))) *
      Finset.sup' α.separators α.separators_nonempty fun S ↦
        (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp S) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card
    Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if B < matOpNorm (α.orderedGraphMatrix n p ω) then (1 : ℝ) else 0) < ε' := by
  intro B
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have hDS_ge1 : (1 : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hDS
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  -- Show `n^{1/(2 D_V)} ≤ 2` and `n^{|U ∩ V| / (2 D_V)} ≤ 2`:
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 : ℝ) < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp (1 : ℝ) := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hn_root : (n : ℝ) ^ (1 / (2 * (D_V : ℝ))) ≤ 2 := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine (Real.exp_le_exp.mpr ?_).trans hexp_half
    have hlog_le : Real.log (n : ℝ) ≤ (D_V : ℝ) :=
      le_trans (by nlinarith) hDV_log
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hn_UV_root : (n : ℝ) ^ (((α.U ∩ α.V).card : ℝ) / (2 * (D_V : ℝ))) ≤ 2 := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine (Real.exp_le_exp.mpr ?_).trans hexp_half
    have hUV : ((α.U ∩ α.V).card : ℝ) ≤ (D_SoS : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hU
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  -- Show `2 * √(2 D_V |V(α)|) ≤ 5 * D_V`:
  have hsqrt_le : 2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ) ≤ 5 * (D_V : ℝ) := by
    have hvR : (α.v : ℝ) ≤ 3 * (D_V : ℝ) := by exact_mod_cast hv
    have hsq : (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ 2 ≤ (5 * (D_V : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; nlinarith
    nlinarith [Real.sqrt_nonneg ((2 * D_V * α.v : ℕ) : ℝ)]
  -- Show `B > 0`:
  let g : Finset (Fin α.v) → ℝ := fun S ↦
    (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (4 : ℝ) ^ α.vertexExcess *
      (5 * (D_V : ℝ)) ^ (α.sepCombExp S) *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card
  have hB_pos : 0 < B := by
    obtain ⟨S₀, hS₀⟩ := α.separators_nonempty
    have hg0 : 0 < g S₀ := by dsimp only [g]; positivity
    have hsup_pos : 0 < Finset.sup' α.separators α.separators_nonempty g :=
      lt_of_lt_of_le hg0 (Finset.le_sup' (f := g) hS₀)
    dsimp only [B]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _)) hsup_pos
  -- Show `E[‖M_ord‖^{2 D_V}] ≤ ε' * B^{2 D_V}`:
  have hmoment : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V)) ≤
      ε' * B ^ (2 * D_V) := by
    have hle_tr : Cslib.BitString.bernoulliAverage p
        (fun ω ↦ (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V)) ≤
        Cslib.BitString.bernoulliAverage p (fun ω ↦
          ((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ) ^ D_V).trace) := by
      unfold Cslib.BitString.bernoulliAverage
      refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (matOpNorm_pow_two_mul_le_trace_pow _ hDV) ?_
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
    refine hle_tr.trans ((trace_power_ordered_bound hDV hp0 hp12 α hE hQ hdisj).trans ?_)
    refine Finset.sup'_le _ _ fun S hS ↦ ?_
    have hsep : IsVertexSep α.toShape.simpleGraph α.U α.V S := (Finset.mem_filter.mp hS).2
    have hinter : α.U ∩ α.V ⊆ S := inter_subset_of_isVertexSep hsep
    have hScard : S.card = (α.U ∩ α.V).card + (S \ (α.U ∩ α.V)).card := by
      rw [Finset.card_sdiff_of_subset hinter]
      have := Finset.card_le_card hinter; omega
    -- Bound `(n : ℝ) ^ S.card ≤ (2 * 2 ^ (α.sepCombExp S)) ^ (2 * D_V)`:
    have hnS_le : (n : ℝ) ^ S.card ≤ ((2 : ℝ) * (2 : ℝ) ^ (α.sepCombExp S)) ^ (2 * D_V) := by
      have h1 : (n : ℝ) ^ (α.U ∩ α.V).card ≤ (2 : ℝ) ^ (2 * D_V) := by
        have := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hn_UV_root (2 * D_V)
        rw [← Real.rpow_natCast _ (2 * D_V), ← Real.rpow_mul hn_pos.le] at this
        have hexp : ((α.U ∩ α.V).card : ℝ) / (2 * (D_V : ℝ)) * ((2 * D_V : ℕ) : ℝ) =
            ((α.U ∩ α.V).card : ℝ) := by push_cast; field_simp [hDV_pos.ne']
        rwa [hexp, Real.rpow_natCast] at this
      have h2 : (n : ℝ) ^ (S \ (α.U ∩ α.V)).card ≤
          ((2 : ℝ) ^ (S \ (α.U ∩ α.V)).card) ^ (2 * D_V) := by
        have hbase : (n : ℝ) ≤ (2 : ℝ) ^ (2 * D_V) := by
          have := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hn_root (2 * D_V)
          rw [← Real.rpow_natCast _ (2 * D_V), ← Real.rpow_mul hn_pos.le] at this
          have hexp : (1 : ℝ) / (2 * (D_V : ℝ)) * ((2 * D_V : ℕ) : ℝ) = 1 := by
            push_cast; field_simp [hDV_pos.ne']
          rwa [hexp, Real.rpow_one] at this
        calc (n : ℝ) ^ (S \ (α.U ∩ α.V)).card
            ≤ ((2 : ℝ) ^ (2 * D_V)) ^ (S \ (α.U ∩ α.V)).card :=
              pow_le_pow_left₀ hn_pos.le hbase _
          _ = ((2 : ℝ) ^ (S \ (α.U ∩ α.V)).card) ^ (2 * D_V) := by
              rw [← pow_mul, mul_comm, pow_mul]
      have h3 : (2 : ℝ) ^ (S \ (α.U ∩ α.V)).card ≤ (2 : ℝ) ^ (α.sepCombExp S) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
      rw [hScard, pow_add, mul_pow]
      exact mul_le_mul h1 (h2.trans (pow_le_pow_left₀ (by positivity) h3 _))
        (by positivity) (by positivity)
    -- Bound the `(2 * D_V)`-th power of `B`:
    have hε_pow : ε' * ((1 / ε') ^ (1 / (2 * (D_V : ℝ)))) ^ (2 * D_V) = 1 := by
      rw [← Real.rpow_natCast _ (2 * D_V), ← Real.rpow_mul (by positivity)]
      have hexp : (1 : ℝ) / (2 * (D_V : ℝ)) * ((2 * D_V : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hDV_pos.ne']
      rw [hexp, Real.rpow_one, one_div, mul_inv_cancel₀ hε.ne']
    have hB_pow : ε' * B ^ (2 * D_V) =
        (2 * Finset.sup' α.separators α.separators_nonempty g) ^ (2 * D_V) := by
      dsimp only [B]
      rw [mul_assoc, mul_pow, mul_pow, ← mul_assoc, mul_comm ε' ((2 : ℝ) ^ (2 * D_V)),
        mul_assoc, ← mul_assoc ε', hε_pow, one_mul, ← mul_pow]
    rw [hB_pow]
    have hg_le : g S ≤ Finset.sup' α.separators α.separators_nonempty g :=
      Finset.le_sup' (f := g) hS
    calc (n : ℝ) ^ S.card *
          ((4 : ℝ) ^ α.vertexExcess *
            (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp S) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card) ^ (2 * D_V)
        ≤ ((2 : ℝ) * (2 : ℝ) ^ (α.sepCombExp S)) ^ (2 * D_V) *
          ((4 : ℝ) ^ α.vertexExcess *
            (n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp S) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card) ^ (2 * D_V) :=
          mul_le_mul_of_nonneg_right hnS_le (by positivity)
      _ = (2 * ((n : ℝ) ^ (((α.v - S.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess *
            (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp S) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges S).card)) ^ (2 * D_V) := by
          rw [← mul_pow]; congr 1; rw [mul_pow]; ring
      _ ≤ (2 * g S) ^ (2 * D_V) := by
          refine pow_le_pow_left₀ (by positivity) ?_ (2 * D_V)
          dsimp only [g]
          gcongr
      _ ≤ (2 * Finset.sup' α.separators α.separators_nonempty g) ^ (2 * D_V) := by
          refine pow_le_pow_left₀ (by positivity) ?_ (2 * D_V)
          gcongr
  -- Convert event `B < ‖M‖` to `B ^ (2 D_V) < ‖M‖ ^ (2 D_V)` and apply Markov:
  have hev : (fun ω ↦ if B < matOpNorm (α.orderedGraphMatrix n p ω) then (1 : ℝ) else 0) =
      (fun ω ↦ if B ^ (2 * D_V) < (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V)
        then (1 : ℝ) else 0) := by
    funext ω
    have hiff : B < matOpNorm (α.orderedGraphMatrix n p ω) ↔
        B ^ (2 * D_V) < (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V) := by
      constructor
      · intro h; exact pow_lt_pow_left₀ h hB_pos.le (by omega)
      · intro h
        by_contra hle; push Not at hle
        exact not_le_of_gt h (pow_le_pow_left₀ (matOpNorm_nonneg _) hle (2 * D_V))
    simp [hiff]
  rw [hev]
  exact bernoulliAverage_markov_lt hp0.le hp1.le
    (fun ω ↦ pow_nonneg (matOpNorm_nonneg _) _) (pow_pos hB_pos _) hε hmoment

end Papers.arxiv_2111_09250
