module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Everton R. Lira, Heverton B. de Macêdo,
   Danielli A. Lima, Leonardo Alt, Gina M. B. Oliveira, "A reversible system based on hybrid
   toggle radius-4 cellular automata and its application as a block cipher", arXiv:2106.04777,
   https://arxiv.org/abs/2106.04777, DOI: https://doi.org/10.1007/s11047-023-09941-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04777.Defs
import Mathlib.Tactic.Ring

/-!
# Reversibility of Hybrid Toggle Cellular Automata (Section 4, Theorem 1)

Formalizes Section 4 of Lira, de Macêdo, Lima, Alt, and Oliveira
(`arXiv:2106.04777`), proving Theorem 1 (`\label{theorem:reversibility}`, `main.tex:465-520`):
for any valid main toggle rule `φ_m` and matching border rule `φ_b`, every lattice configuration
`s^t` has a unique pre-image `s^{t-1}`, computed constructively by `backwardStep`.

## Main results

* `Papers.arxiv_2106_04777.backwardStep_left_main_eq` and `backwardStep_right_main_eq`:
  explicit verification of Equations (6)–(7).
* `Papers.arxiv_2106_04777.forwardStep_backwardStep` and `backwardStep_forwardStep`:
  two-sided inversion `Φ(λ(s)) = s` and `λ(Φ(s)) = s` for every `r`, `N ≥ 2r`, toggle direction
  `d`, `d`-toggle main rule `φ_m`, and `d`-border rule `φ_b`.
* `Papers.arxiv_2106_04777.theorem_reversibility_at` and `theorem_reversibility`:
  Theorem 1 for arbitrary toroidal border start `b₀` and
  standard border `{0, …, 2r - 1}`.
* `Papers.arxiv_2106_04777.theorem_reversibility_hca`:
  Theorem 1 specialized to HCA (`r = 4`, `N = 128`) for any 257-bit key `K`.
* `Papers.arxiv_2106_04777.forwardStepPerm` and `hcaForwardStepPerm`:
  reversibility packaged as `Equiv.Perm`.
* `Papers.arxiv_2106_04777.nonvacuity_theorem_reversibility`,
  `sharpness_not_reversible_of_non_toggle_main`, and
  `sharpness_not_reversible_of_mismatched_direction`: joint non-vacuity and sharpness witnesses.
-/

public section

namespace Papers.arxiv_2106_04777

open Cslib

/-! ### Coordinate Identities for Sequential Pre-Image Order -/

private theorem backwardStep_left_order_eq {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) {t : ℕ} (ht : t < N) :
    backwardStep .left r φm φb s (modIdx ((r : ℤ) - 1 - (t : ℤ))) =
      backwardLeftOrder r N φm φb s t := by
  simp only [backwardStep_left_apply, modIdx_sub_right]
  have h : modIdx (N := N) ((r : ℤ) - 1 - ((r : ℤ) - 1 - (t : ℤ))) = ⟨t, ht⟩ := by
    rw [show (r : ℤ) - 1 - ((r : ℤ) - 1 - (t : ℤ)) = (t : ℤ) by ring]
    exact modIdx_nat_lt ht
  rw [h]

private theorem backwardStep_right_order_eq {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) {t : ℕ} (ht : t < N) :
    backwardStep .right r φm φb s (modIdx ((r : ℤ) + (t : ℤ))) =
      backwardRightOrder r N φm φb s t := by
  simp only [backwardStep_right_apply, modIdx_sub_left]
  have h : modIdx (N := N) ((r : ℤ) + (t : ℤ) - (r : ℤ)) = ⟨t, ht⟩ := by
    rw [show (r : ℤ) + (t : ℤ) - (r : ℤ) = (t : ℤ) by ring]
    exact modIdx_nat_lt ht
  rw [h]

private theorem leftOrder_lt_iff {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N) (j : Fin N) :
    (modIdx (N := N) (2 * (r : ℤ) - 1 - (j : ℤ)) : ℕ) < 2 * r ↔ j.val < 2 * r := by
  have hval := modIdx_val (N := N) (2 * (r : ℤ) - 1 - (j : ℤ))
  by_cases hj : j.val < 2 * r
  · have h1 : 0 ≤ 2 * (r : ℤ) - 1 - (j : ℤ) := by omega
    have h2 : 2 * (r : ℤ) - 1 - (j : ℤ) < N := by omega
    rw [Int.emod_eq_of_lt h1 h2] at hval
    constructor <;> intro _ <;> omega
  · have h1 : 0 ≤ (N : ℤ) + (2 * (r : ℤ) - 1 - (j : ℤ)) := by omega
    have h2 : (N : ℤ) + (2 * (r : ℤ) - 1 - (j : ℤ)) < N := by omega
    have hmod : (2 * (r : ℤ) - 1 - (j : ℤ)) % (N : ℤ) =
        (N : ℤ) + (2 * (r : ℤ) - 1 - (j : ℤ)) := by
      have hshift : ((N : ℤ) + (2 * (r : ℤ) - 1 - (j : ℤ))) % (N : ℤ) =
          (2 * (r : ℤ) - 1 - (j : ℤ)) % (N : ℤ) := by
        rw [Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
      rw [← hshift, Int.emod_eq_of_lt h1 h2]
    rw [hmod] at hval
    constructor <;> intro _ <;> omega

private theorem leftOrder_target_eq {r N : ℕ} [NeZero N] (j : Fin N) :
    modIdx (N := N) (2 * (r : ℤ) - 1 -
      ((modIdx (N := N) (2 * (r : ℤ) - 1 - (j : ℤ)) : Fin N) : ℤ)) = j := by
  rw [modIdx_sub_right, show 2 * (r : ℤ) - 1 - (2 * (r : ℤ) - 1 - (j : ℤ)) = (j : ℤ) by ring,
    modIdx_coe]

private theorem leftOrder_cell_eq {r N : ℕ} [NeZero N] (j : Fin N) (k : Fin (2 * r + 1))
    {t : Fin N} (ht : t = modIdx (2 * (r : ℤ) - 1 - (j : ℤ))) (hkt : k.val ≤ t.val) :
    modIdx (N := N) ((j : ℤ) + (k : ℤ) - (r : ℤ)) =
      modIdx (N := N) ((r : ℤ) - 1 - ((t.val - k.val : ℕ) : ℤ)) := by
  have hsub : ((t.val - k.val : ℕ) : ℤ) = (t : ℤ) - (k : ℤ) := Int.ofNat_sub hkt
  rw [hsub, ht,
    show (r : ℤ) - 1 - (((modIdx (N := N) (2 * (r : ℤ) - 1 - (j : ℤ)) : Fin N) : ℤ) - (k : ℤ)) =
      ((r : ℤ) - 1 + (k : ℤ)) - ((modIdx (N := N) (2 * (r : ℤ) - 1 - (j : ℤ)) : Fin N) : ℤ)
      by ring,
    modIdx_sub_right, modIdx_eq_iff]
  ring_nf

private theorem rightOrder_cell_eq {r N : ℕ} [NeZero N] (j : Fin N) (k : Fin (2 * r + 1))
    (hkj : 2 * r - k.val ≤ j.val) :
    modIdx (N := N) ((j : ℤ) + (k : ℤ) - (r : ℤ)) =
      modIdx (N := N) ((r : ℤ) + ((j.val - (2 * r - k.val) : ℕ) : ℤ)) := by
  have hsub1 : ((j.val - (2 * r - k.val) : ℕ) : ℤ) = (j : ℤ) - ((2 * r - k.val : ℕ) : ℤ) :=
    Int.ofNat_sub hkj
  have hsub2 : ((2 * r - k.val : ℕ) : ℤ) = 2 * (r : ℤ) - (k : ℤ) := by
    have hk : k.val ≤ 2 * r := by omega
    have := Int.ofNat_sub hk
    push_cast at this
    exact this
  rw [hsub1, hsub2, modIdx_eq_iff]
  ring_nf

/-! ### Explicit Verification of Equations (6) and (7) -/

/-- Verification of Equation (6) (`\label{bitPreImageMainLeft}`, `main.tex:320-329`): for any
non-border cell `i` in left-toggle backward evolution, `s^{t-1}[i]` is computed by applying `φ_m`
to `(s^t[(i + r) mod N], s^{t-1}[(i + 1) mod N], …, s^{t-1}[(i + 2r) mod N])`. -/
theorem backwardStep_left_main_eq {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (φm φb : CARule r) (s : BitString N) (i : Fin N)
    (hm : 2 * r ≤ (modIdx (N := N) ((i : ℤ) + (r : ℤ)) : ℕ)) :
    backwardStep .left r φm φb s i =
      φm (fun k =>
        if k.val = 0 then s (modIdx ((i : ℤ) + (r : ℤ)))
        else backwardStep .left r φm φb s (modIdx ((i : ℤ) + (k : ℤ)))) := by
  set j : Fin N := modIdx ((i : ℤ) + (r : ℤ))
  set t : Fin N := modIdx (2 * (r : ℤ) - 1 - (j : ℤ))
  have ht_eq : modIdx (N := N) ((r : ℤ) - 1 - (i : ℤ)) = t := by
    simp only [t, j, modIdx_sub_right]
    rw [modIdx_eq_iff]; ring_nf
  have ht_ge : 2 * r ≤ t.val := by
    have hiff := leftOrder_lt_iff hN j
    have hnj : ¬ j.val < 2 * r := by omega
    exact Nat.le_of_not_lt (fun h => hnj (hiff.mp h))
  have htarget : modIdx (N := N) (2 * (r : ℤ) - 1 - (t : ℤ)) = j := leftOrder_target_eq j
  have hnotlt : ¬ t.val < 2 * r := by omega
  rw [backwardStep_left_apply, ht_eq, backwardLeftOrder_ge φm φb s hnotlt, htarget]
  congr 1
  funext k
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have htk : t.val - k.val < N := by omega
    rw [← backwardStep_left_order_eq φm φb s htk]
    congr 1
    have hkt : k.val ≤ t.val := by omega
    rw [← leftOrder_cell_eq j k rfl hkt]
    simp only [j]
    rw [show ((modIdx (N := N) ((i : ℤ) + (r : ℤ)) : Fin N) : ℤ) + (k : ℤ) - (r : ℤ) =
        ((modIdx (N := N) ((i : ℤ) + (r : ℤ)) : Fin N) : ℤ) + ((k : ℤ) - (r : ℤ)) by ring,
      modIdx_add_left, modIdx_eq_iff]
    ring_nf

/-- Verification of Equation (7) (`\label{bitPreImageMainRight}`, `main.tex:331-340`): for any
non-border cell `i` in right-toggle backward evolution, `s^{t-1}[i]` is computed by applying `φ_m`
to `(s^{t-1}[(i - 2r) mod N], …, s^{t-1}[(i - 1) mod N], s^t[(i - r) mod N])`. -/
theorem backwardStep_right_main_eq {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) (i : Fin N)
    (hm : 2 * r ≤ (modIdx (N := N) ((i : ℤ) - (r : ℤ)) : ℕ)) :
    backwardStep .right r φm φb s i =
      φm (fun k =>
        if k.val = 2 * r then s (modIdx ((i : ℤ) - (r : ℤ)))
        else backwardStep .right r φm φb s
          (modIdx ((i : ℤ) - ((2 * r - k.val : ℕ) : ℤ)))) := by
  set j : Fin N := modIdx ((i : ℤ) - (r : ℤ))
  have hnotlt : ¬ j.val < 2 * r := by omega
  rw [backwardStep_right_apply, backwardRightOrder_ge φm φb s hnotlt, modIdx_coe]
  congr 1
  funext k
  by_cases hk : k.val = 2 * r
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hjk : j.val - (2 * r - k.val) < N := by omega
    rw [← backwardStep_right_order_eq φm φb s hjk]
    congr 1
    have hle : 2 * r - k.val ≤ j.val := by omega
    rw [← rightOrder_cell_eq j k hle]
    have hsub : ((2 * r - k.val : ℕ) : ℤ) = 2 * (r : ℤ) - (k : ℤ) := by
      have hk' : k.val ≤ 2 * r := by omega
      have := Int.ofNat_sub hk'
      push_cast at this
      exact this
    rw [hsub]
    simp only [j]
    rw [show ((modIdx (N := N) ((i : ℤ) - (r : ℤ)) : Fin N) : ℤ) + (k : ℤ) - (r : ℤ) =
        ((modIdx (N := N) ((i : ℤ) - (r : ℤ)) : Fin N) : ℤ) + ((k : ℤ) - (r : ℤ)) by ring,
      modIdx_add_left, modIdx_eq_iff]
    ring_nf

/-! ### Two-Sided Inversion `Φ ∘ λ = id` and `λ ∘ Φ = id` -/

private theorem forwardStep_backwardStep_left {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {φm φb : CARule r} (hm : IsLeftToggle φm) (hb : IsBorderRule .left φb)
    (s : BitString N) :
    forwardStep r φm φb (backwardStep .left r φm φb s) = s := by
  funext j
  set t : Fin N := modIdx (2 * (r : ℤ) - 1 - (j : ℤ))
  have htarget : modIdx (N := N) (2 * (r : ℤ) - 1 - (t : ℤ)) = j := leftOrder_target_eq j
  have hcell0 : modIdx (N := N) ((j : ℤ) - (r : ℤ)) =
      modIdx (N := N) ((r : ℤ) - 1 - (t : ℤ)) := by
    simp only [t, modIdx_sub_right]
    rw [modIdx_eq_iff]; ring_nf
  rw [forwardStep_apply]
  by_cases hj : j.val < 2 * r
  · simp only [hj, ↓reduceIte]
    have ht_lt : t.val < 2 * r := (leftOrder_lt_iff hN j).mpr hj
    rw [hb.eval_left_const, neighborhood_zero, hcell0,
      backwardStep_left_order_eq φm φb s t.isLt, backwardLeftOrder_lt φm φb s ht_lt, htarget]
    exact hb.involutive_const (s j)
  · simp only [hj, ↓reduceIte]
    have ht_ge : 2 * r ≤ t.val :=
      Nat.le_of_not_lt (fun h => hj ((leftOrder_lt_iff hN j).mp h))
    have hnotlt : ¬ t.val < 2 * r := by omega
    have hnb0 : neighborhood r (backwardStep .left r φm φb s) j 0 =
        φm (Fin.cons (s j) (Fin.tail (neighborhood r (backwardStep .left r φm φb s) j))) := by
      rw [neighborhood_zero, hcell0, backwardStep_left_order_eq φm φb s t.isLt,
        backwardLeftOrder_ge φm φb s hnotlt, htarget]
      congr 1
      funext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro k'
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.cons_succ, Fin.tail]
        have htk : t.val - (k'.val + 1) < N := by omega
        rw [← backwardStep_left_order_eq φm φb s htk]
        have hkt : k'.succ.val ≤ t.val := by omega
        have hcellk := leftOrder_cell_eq j k'.succ rfl hkt
        simpa only [neighborhood_apply, Fin.val_succ] using
          congrArg (backwardStep .left r φm φb s) hcellk.symm
    have hcons : neighborhood r (backwardStep .left r φm φb s) j =
        Fin.cons (neighborhood r (backwardStep .left r φm φb s) j 0)
          (Fin.tail (neighborhood r (backwardStep .left r φm φb s) j)) :=
      (Fin.cons_self_tail _).symm
    rw [hcons, hnb0]
    exact hm.involutive (s j) (Fin.tail (neighborhood r (backwardStep .left r φm φb s) j))

private theorem backwardLeftOrder_forwardStep {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {φm φb : CARule r} (hm : IsLeftToggle φm) (hb : IsBorderRule .left φb)
    (s : BitString N) :
    ∀ t : ℕ, t < N →
      backwardLeftOrder r N φm φb (forwardStep r φm φb s) t =
        s (modIdx ((r : ℤ) - 1 - (t : ℤ))) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    set j : Fin N := modIdx (2 * (r : ℤ) - 1 - (t : ℤ))
    have ht_eq : modIdx (N := N) (2 * (r : ℤ) - 1 - (j : ℤ)) = ⟨t, ht⟩ := by
      simp only [j, modIdx_sub_right,
        show 2 * (r : ℤ) - 1 - (2 * (r : ℤ) - 1 - (t : ℤ)) = (t : ℤ) by ring]
      exact modIdx_nat_lt ht
    have hcell0 : modIdx (N := N) ((j : ℤ) - (r : ℤ)) =
        modIdx (N := N) ((r : ℤ) - 1 - (t : ℤ)) := by
      simp only [j, modIdx_sub_left]
      rw [modIdx_eq_iff]; ring_nf
    by_cases hlt : t < 2 * r
    · rw [backwardLeftOrder_lt φm φb (forwardStep r φm φb s) hlt]
      have hj : j.val < 2 * r := (leftOrder_lt_iff hN j).mp (by rw [ht_eq]; exact hlt)
      change φb (fun _ => forwardStep r φm φb s j) = _
      rw [forwardStep_apply]
      simp only [hj, ↓reduceIte]
      rw [hb.eval_left_const (neighborhood r s j), neighborhood_zero, hcell0]
      exact hb.involutive_const _
    · rw [backwardLeftOrder_ge φm φb (forwardStep r φm φb s) hlt]
      have hj : ¬ j.val < 2 * r := fun h => hlt (by
        have := (leftOrder_lt_iff hN j).mpr h
        rw [ht_eq] at this
        exact this)
      have hj_eq : forwardStep r φm φb s j = φm (neighborhood r s j) := by
        rw [forwardStep_apply]; simp only [hj, ↓reduceIte]
      have harg : (fun k : Fin (2 * r + 1) =>
          if k.val = 0 then forwardStep r φm φb s j
          else backwardLeftOrder r N φm φb (forwardStep r φm φb s) (t - k.val)) =
          Fin.cons (φm (neighborhood r s j)) (Fin.tail (neighborhood r s j)) := by
        funext k
        refine Fin.cases ?_ ?_ k
        · simp [hj_eq]
        · intro k'
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.cons_succ, Fin.tail,
            neighborhood_apply]
          rw [ih (t - (k'.val + 1)) (by omega) (by omega)]
          have hkt : k'.succ.val ≤ t := by omega
          have hcellk := leftOrder_cell_eq j k'.succ ht_eq.symm (by simpa using hkt)
          simpa only [Fin.val_succ] using congrArg s hcellk.symm
      change φm (fun k =>
          if k.val = 0 then forwardStep r φm φb s j
          else backwardLeftOrder r N φm φb (forwardStep r φm φb s) (t - k.val)) = _
      rw [harg]
      have hnb : φm (neighborhood r s j) =
          φm (Fin.cons (neighborhood r s j 0) (Fin.tail (neighborhood r s j))) := by
        rw [Fin.cons_self_tail]
      rw [hnb, hm.involutive, neighborhood_zero, hcell0]

private theorem backwardStep_forwardStep_left {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {φm φb : CARule r} (hm : IsLeftToggle φm) (hb : IsBorderRule .left φb)
    (s : BitString N) :
    backwardStep .left r φm φb (forwardStep r φm φb s) = s := by
  funext i
  set t : Fin N := modIdx ((r : ℤ) - 1 - (i : ℤ))
  rw [backwardStep_left_apply, backwardLeftOrder_forwardStep hN hm hb s t.val t.isLt]
  simp only [t, modIdx_sub_right,
    show (r : ℤ) - 1 - ((r : ℤ) - 1 - (i : ℤ)) = (i : ℤ) by ring, modIdx_coe]

private theorem forwardStep_backwardStep_right {r N : ℕ} [NeZero N]
    {φm φb : CARule r} (hm : IsRightToggle φm) (hb : IsBorderRule .right φb)
    (s : BitString N) :
    forwardStep r φm φb (backwardStep .right r φm φb s) = s := by
  funext j
  rw [forwardStep_apply]
  by_cases hj : j.val < 2 * r
  · simp only [hj, ↓reduceIte]
    rw [hb.eval_right_const, neighborhood_last,
      show modIdx (N := N) ((j : ℤ) + (r : ℤ)) = modIdx (N := N) ((r : ℤ) + (j : ℤ)) by
        rw [add_comm],
      backwardStep_right_order_eq φm φb s j.isLt, backwardRightOrder_lt φm φb s hj, modIdx_coe]
    exact hb.involutive_const (s j)
  · simp only [hj, ↓reduceIte]
    have hnblast : neighborhood r (backwardStep .right r φm φb s) j (Fin.last (2 * r)) =
        φm (Fin.snoc (Fin.init (neighborhood r (backwardStep .right r φm φb s) j)) (s j)) := by
      rw [neighborhood_last,
        show modIdx (N := N) ((j : ℤ) + (r : ℤ)) = modIdx (N := N) ((r : ℤ) + (j : ℤ)) by
          rw [add_comm],
        backwardStep_right_order_eq φm φb s j.isLt, backwardRightOrder_ge φm φb s hj, modIdx_coe]
      congr 1
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro k'
        have hne : ¬ k'.val = 2 * r := by omega
        simp only [Fin.val_castSucc, hne, ↓reduceIte, Fin.snoc_castSucc, Fin.init]
        have hjk : j.val - (2 * r - k'.val) < N := by omega
        rw [← backwardStep_right_order_eq φm φb s hjk]
        have hle : 2 * r - k'.castSucc.val ≤ j.val := by
          simp only [Fin.val_castSucc]; omega
        have hcellk := rightOrder_cell_eq j k'.castSucc hle
        simpa only [neighborhood_apply, Fin.val_castSucc] using
          congrArg (backwardStep .right r φm φb s) hcellk.symm
    have hsnoc : neighborhood r (backwardStep .right r φm φb s) j =
        Fin.snoc (Fin.init (neighborhood r (backwardStep .right r φm φb s) j))
          (neighborhood r (backwardStep .right r φm φb s) j (Fin.last (2 * r))) :=
      (Fin.snoc_init_self _).symm
    rw [hsnoc, hnblast]
    exact hm.involutive (Fin.init (neighborhood r (backwardStep .right r φm φb s) j)) (s j)

private theorem backwardRightOrder_forwardStep {r N : ℕ} [NeZero N]
    {φm φb : CARule r} (hm : IsRightToggle φm) (hb : IsBorderRule .right φb)
    (s : BitString N) :
    ∀ t : ℕ, t < N →
      backwardRightOrder r N φm φb (forwardStep r φm φb s) t =
        s (modIdx ((r : ℤ) + (t : ℤ))) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    set j : Fin N := ⟨t, ht⟩
    have hmodj : modIdx (N := N) (t : ℤ) = j := modIdx_nat_lt ht
    by_cases hlt : t < 2 * r
    · rw [backwardRightOrder_lt φm φb (forwardStep r φm φb s) hlt, hmodj, forwardStep_apply]
      simp only [j, hlt, ↓reduceIte]
      rw [hb.eval_right_const (neighborhood r s ⟨t, ht⟩), neighborhood_last,
        show ((⟨t, ht⟩ : Fin N) : ℤ) + (r : ℤ) = (r : ℤ) + (t : ℤ) by simp [add_comm]]
      exact hb.involutive_const _
    · rw [backwardRightOrder_ge φm φb (forwardStep r φm φb s) hlt, hmodj]
      have hj_eq : forwardStep r φm φb s j = φm (neighborhood r s j) := by
        rw [forwardStep_apply]; simp only [j, hlt, ↓reduceIte]
      have harg : (fun k : Fin (2 * r + 1) =>
          if k.val = 2 * r then forwardStep r φm φb s j
          else backwardRightOrder r N φm φb (forwardStep r φm φb s) (t - (2 * r - k.val))) =
          Fin.snoc (Fin.init (neighborhood r s j)) (φm (neighborhood r s j)) := by
        funext k
        refine Fin.lastCases ?_ ?_ k
        · simp [hj_eq]
        · intro k'
          have hne : ¬ k'.val = 2 * r := by omega
          simp only [Fin.val_castSucc, hne, ↓reduceIte, Fin.snoc_castSucc, Fin.init,
            neighborhood_apply]
          rw [ih (t - (2 * r - k'.val)) (by omega) (by omega)]
          have hle : 2 * r - k'.castSucc.val ≤ j.val := by
            simp only [j, Fin.val_castSucc]; omega
          have hcellk := rightOrder_cell_eq j k'.castSucc hle
          simpa only [j, Fin.val_castSucc] using congrArg s hcellk.symm
      rw [harg]
      have hnb : φm (neighborhood r s j) =
          φm (Fin.snoc (Fin.init (neighborhood r s j))
            (neighborhood r s j (Fin.last (2 * r)))) := by
        rw [Fin.snoc_init_self]
      rw [hnb, hm.involutive, neighborhood_last, add_comm]

private theorem backwardStep_forwardStep_right {r N : ℕ} [NeZero N]
    {φm φb : CARule r} (hm : IsRightToggle φm) (hb : IsBorderRule .right φb)
    (s : BitString N) :
    backwardStep .right r φm φb (forwardStep r φm φb s) = s := by
  funext i
  set t : Fin N := modIdx ((i : ℤ) - (r : ℤ))
  rw [backwardStep_right_apply, backwardRightOrder_forwardStep hm hb s t.val t.isLt]
  simp only [t, modIdx_add_right,
    show (r : ℤ) + ((i : ℤ) - (r : ℤ)) = (i : ℤ) by ring, modIdx_coe]

/-- Forward evolution after backward evolution recovers any lattice configuration `s`:
`Φ(λ(s, φ_m, φ_b), φ_m, φ_b) = s`. -/
theorem forwardStep_backwardStep {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) (s : BitString N) :
    forwardStep r φm φb (backwardStep d r φm φb s) = s := by
  cases d with
  | left => exact forwardStep_backwardStep_left hN (isToggle_left_iff.mp hm) hb s
  | right => exact forwardStep_backwardStep_right (isToggle_right_iff.mp hm) hb s

/-- Backward evolution after forward evolution recovers any lattice configuration `s`:
`λ(Φ(s, φ_m, φ_b), φ_m, φ_b) = s`. -/
theorem backwardStep_forwardStep {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) (s : BitString N) :
    backwardStep d r φm φb (forwardStep r φm φb s) = s := by
  cases d with
  | left => exact backwardStep_forwardStep_left hN (isToggle_left_iff.mp hm) hb s
  | right => exact backwardStep_forwardStep_right (isToggle_right_iff.mp hm) hb s

/-- Two-sided inversion for arbitrary toroidal border starting position `b₀`:
`Φ_{b₀}(λ_{b₀}(s)) = s`. -/
theorem forwardStepAt_backwardStepAt {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (b₀ : Fin N) {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) (s : BitString N) :
    forwardStepAt r b₀ φm φb (backwardStepAt d r b₀ φm φb s) = s := by
  rw [forwardStepAt_eq_shift, backwardStepAt_eq_shift, shiftLeft_shiftRight,
    forwardStep_backwardStep hN hm hb, shiftRight_shiftLeft]

/-- Two-sided inversion for arbitrary toroidal border starting position `b₀`:
`λ_{b₀}(Φ_{b₀}(s)) = s`. -/
theorem backwardStepAt_forwardStepAt {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (b₀ : Fin N) {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) (s : BitString N) :
    backwardStepAt d r b₀ φm φb (forwardStepAt r b₀ φm φb s) = s := by
  rw [forwardStepAt_eq_shift, backwardStepAt_eq_shift, shiftLeft_shiftRight,
    backwardStep_forwardStep hN hm hb, shiftRight_shiftLeft]

/-! ### Theorem 1 -/

/-- **Theorem 1** (`\label{theorem:reversibility}`, `main.tex:465-518`) in full toroidal
generality: for any radius `r`, lattice size `N ≥ 2r`, arbitrary border placement `b₀`,
`d`-toggle main rule `φ_m`, and matching `d`-border rule `φ_b`, every configuration `s` has
one and only one pre-image `sPrev` under `forwardStepAt r b₀ φ_m φ_b`. -/
theorem theorem_reversibility_at {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (b₀ : Fin N) {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) (s : BitString N) :
    ∃! sPrev : BitString N, forwardStepAt r b₀ φm φb sPrev = s :=
  ⟨backwardStepAt d r b₀ φm φb s,
    forwardStepAt_backwardStepAt hN b₀ hm hb s,
    fun s' hs' => by
      rw [← hs']
      exact (backwardStepAt_forwardStepAt hN b₀ hm hb s').symm⟩

/-- **Theorem 1** (`\label{theorem:reversibility}`, `main.tex:465-518`) for standard border
`{0, …, 2r - 1}`: every configuration `s` has a unique pre-image under `forwardStep`. -/
theorem theorem_reversibility {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) (s : BitString N) :
    ∃! sPrev : BitString N, forwardStep r φm φb sPrev = s :=
  theorem_reversibility_at hN ⟨0, NeZero.pos N⟩ hm hb s

/-- **Theorem 1** (`\label{theorem:reversibility}`, `main.tex:465-518`) specialized to the
128-bit radius-4 HCA model: for every 257-bit key `K` and every 128-bit configuration `s`,
there exists a unique pre-image `sPrev` under `hcaForwardStep K` (namely `hcaBackwardStep K s`). -/
theorem theorem_reversibility_hca (K : BitString 257) (s : BitString 128) :
    ∃! sPrev : BitString 128, hcaForwardStep K sPrev = s :=
  theorem_reversibility (by decide : 2 * hcaRadius ≤ hcaBlockSize)
    (createRuleMain_isToggle (r := hcaRadius) K)
    (createRuleBorder_isBorderRule (r := hcaRadius) K) s

/-- HCA forward evolution inverts HCA backward evolution (`main.tex:520`). -/
theorem hcaForwardStep_hcaBackwardStep (K : BitString 257) (s : BitString 128) :
    hcaForwardStep K (hcaBackwardStep K s) = s :=
  forwardStep_backwardStep (by decide : 2 * hcaRadius ≤ hcaBlockSize)
    (createRuleMain_isToggle (r := hcaRadius) K)
    (createRuleBorder_isBorderRule (r := hcaRadius) K) s

/-- HCA backward evolution inverts HCA forward evolution (`main.tex:520`). -/
theorem hcaBackwardStep_hcaForwardStep (K : BitString 257) (s : BitString 128) :
    hcaBackwardStep K (hcaForwardStep K s) = s :=
  backwardStep_forwardStep (by decide : 2 * hcaRadius ≤ hcaBlockSize)
    (createRuleMain_isToggle (r := hcaRadius) K)
    (createRuleBorder_isBorderRule (r := hcaRadius) K) s

/-- Reversibility of a single hybrid CA step as a bijection (`Equiv.Perm (BitString N)`). -/
@[expose] def forwardStepPerm {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    {d : ToggleDirection} {φm φb : CARule r}
    (hm : IsToggle d φm) (hb : IsBorderRule d φb) : Equiv.Perm (BitString N) where
  toFun := forwardStep r φm φb
  invFun := backwardStep d r φm φb
  left_inv := backwardStep_forwardStep hN hm hb
  right_inv := forwardStep_backwardStep hN hm hb

/-- Reversibility of a single 128-bit radius-4 HCA step as a bijection
(`Equiv.Perm (BitString 128)`). -/
@[expose] def hcaForwardStepPerm (K : BitString 257) : Equiv.Perm (BitString 128) where
  toFun := hcaForwardStep K
  invFun := hcaBackwardStep K
  left_inv := hcaBackwardStep_hcaForwardStep K
  right_inv := hcaForwardStep_hcaBackwardStep K

/-- Single-step HCA forward evolution is bijective for every key `K` (`main.tex:520`). -/
theorem hcaForwardStep_bijective (K : BitString 257) :
    Function.Bijective (hcaForwardStep K) :=
  (hcaForwardStepPerm K).bijective

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Joint non-vacuity witness for `theorem_reversibility_at` and `theorem_reversibility_hca`
on a concrete non-constant radius-4 key and non-constant 128-bit lattice configuration,
confirming the step is nontrivial (`hcaForwardStep K s ≠ s`). -/
theorem nonvacuity_theorem_reversibility :
    ∃ (K : BitString 257) (s : BitString 128),
      IsToggle (keyDirection (r := hcaRadius) K) (createRuleMain (r := hcaRadius) K) ∧
      IsBorderRule (keyDirection (r := hcaRadius) K) (createRuleBorder (r := hcaRadius) K) ∧
      hcaForwardStep K s ≠ s ∧
      ∃! sPrev : BitString 128, hcaForwardStep K sPrev = s := by
  let K : BitString 257 := fun i => decide (i.val % 3 = 2)
  let s : BitString 128 := fun i => decide (i.val % 2 = 0)
  refine ⟨K, s, createRuleMain_isToggle (r := hcaRadius) K,
    createRuleBorder_isBorderRule (r := hcaRadius) K, ?_, theorem_reversibility_hca K s⟩
  intro heq
  have h0 := congrFun heq ⟨0, by decide⟩
  have hdir : keyDirection (r := hcaRadius) K = .left := by decide
  have hk0 : keyRuleBits (r := hcaRadius) K ⟨0, Nat.two_pow_pos _⟩ = false := by decide
  have hs124 : s (modIdx ((⟨0, by decide⟩ : Fin 128) - (hcaRadius : ℤ))) = true := by decide
  have h0' : hcaForwardStep K s ⟨0, by decide⟩ = false := by
    rw [hcaForwardStep_eq]
    simp only [forwardStep_apply, show (0 : ℕ) < 2 * hcaRadius by decide,
      ↓reduceIte, createRuleBorder_eval, hdir, neighborhood_zero, hk0, hs124]
    rfl
  have hs0 : s ⟨0, by decide⟩ = true := by decide
  rw [h0', hs0] at h0
  exact Bool.false_ne_true h0

/-- Sharpness witness: dropping `IsToggle` on `φ_m` breaks reversibility (even with a valid
left-toggle border rule `borderRuleLeftInv 1`, a non-toggle main rule yields distinct
configurations with the same forward image). -/
theorem sharpness_not_reversible_of_non_toggle_main :
    ∃ (φm φb : CARule 1),
      ¬ IsLeftToggle φm ∧ IsBorderRule .left φb ∧
      ¬ Function.Injective (forwardStep 1 (N := 4) φm φb) := by
  refine ⟨fun _ => false, borderRuleLeftInv 1, ?_, isBorderRule_leftInv 1, ?_⟩
  · intro h
    have h0 := isLeftToggle_iff.mp h false (fun _ => false)
    exact Bool.false_ne_true h0
  · intro hinj
    let s₁ : BitString 4 := fun i => decide (i.val = 1)
    let s₂ : BitString 4 := fun i => decide (i.val = 1 ∨ i.val = 2)
    have hne : s₁ ≠ s₂ := by decide
    have heq : forwardStep 1 (fun _ => false) (borderRuleLeftInv 1) s₁ =
        forwardStep 1 (fun _ => false) (borderRuleLeftInv 1) s₂ := by decide
    exact hne (hinj heq)

/-- Sharpness witness: mismatched toggle directions between `φ_m` (left-toggle Rule 30) and
`φ_b` (right-toggle `borderRuleRightCopy 1`) break reversibility even though both rules are
valid toggle/border rules in opposite directions. -/
theorem sharpness_not_reversible_of_mismatched_direction :
    IsLeftToggle rule30 ∧ IsBorderRule .right (borderRuleRightCopy 1) ∧
    ¬ Function.Injective (forwardStep 1 (N := 3) rule30 (borderRuleRightCopy 1)) := by
  refine ⟨isLeftToggle_rule30, isBorderRule_rightCopy 1, ?_⟩
  intro hinj
  let s₁ : BitString 3 := fun i => decide (i.val = 2)
  let s₂ : BitString 3 := fun i => decide (i.val = 0 ∨ i.val = 2)
  have hne : s₁ ≠ s₂ := by decide
  have heq : forwardStep 1 rule30 (borderRuleRightCopy 1) s₁ =
      forwardStep 1 rule30 (borderRuleRightCopy 1) s₂ := by decide
  exact hne (hinj heq)

end Papers.arxiv_2106_04777
