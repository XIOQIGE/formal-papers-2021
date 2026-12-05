module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.Defs
public import Papers.arxiv_2108_07441.SeriesParallelGraph

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.PlanarTriangleGeo
import Papers.arxiv_2108_07441.MaxPlanarAngles
import Papers.arxiv_2108_07441.SeriesParallelNest

/-!
# Hyperbolic Drawings of Series-Parallel Graphs (Theorem 4)

This module proves Theorem 4 (`thm:serpar`) from Section 4.1 of David Eppstein's *"Limitations on
Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`), together with the hairpin bandwidth
bound (`≤ 18`) for `boundedBandwidthSPGraph n`, the full geometric analysis of `K_{1,1,n-2}`
(`completeTripartiteOneOne`), and the compiling counterexample showing `K_{1,1,n-2}` has linear
bandwidth `≥ (n - 1) / 2`.
-/

open MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 2. Hairpin Bandwidth Bound (`≤ 18`) and `K_{1,1,m}` Unbounded Bandwidth -/

/-- Even-odd hairpin bijection on `Fin k`: places `0` at `0`, `k - 1` at `≤ 1`, and maps
consecutive indices `j, j + 1` within distance `≤ 2`. -/
private def hairpinFold (k : ℕ) (j : Fin k) : Fin k :=
  if h : 2 * j.val < k then ⟨2 * j.val, h⟩
  else ⟨2 * (k - 1 - j.val) + 1, by omega⟩

private def hairpinUnfold (k : ℕ) (m : Fin k) : Fin k :=
  if m.val % 2 = 0 then ⟨m.val / 2, by omega⟩
  else ⟨k - 1 - m.val / 2, by omega⟩

private lemma hairpinUnfold_fold (k : ℕ) (j : Fin k) :
    hairpinUnfold k (hairpinFold k j) = j := by
  ext
  simp only [hairpinFold, hairpinUnfold, apply_dite Fin.val, apply_ite Fin.val]
  have := j.isLt
  split_ifs <;> omega

private lemma hairpinFold_unfold (k : ℕ) (m : Fin k) :
    hairpinFold k (hairpinUnfold k m) = m := by
  ext
  simp only [hairpinFold, hairpinUnfold, apply_dite Fin.val, apply_ite Fin.val]
  have := m.isLt
  split_ifs <;> omega

private lemma hairpinFold_step_le (k : ℕ) {j : ℕ} (hj : j + 1 < k) :
    Int.natAbs (((hairpinFold k ⟨j, by omega⟩).val : ℤ) -
      ((hairpinFold k ⟨j + 1, hj⟩).val : ℤ)) ≤ 2 := by
  simp only [hairpinFold, apply_dite Fin.val]
  split_ifs <;> omega

/-- `spTriangleChainAux k r` has bandwidth at most `18` whenever `1 ≤ k` and `r ≤ 5`. -/
theorem hasBandwidthLe_spTriangleChainAux {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ 5) :
    HasBandwidthLe (spTriangleChainAux k r) 18 := by
  let N := 2 + 6 * k + r
  -- Map original vertex index `v` to its hairpin position `pos v`.
  let pos : Fin N → Fin N := fun v ↦
    if h0 : v.val < 2 then ⟨v.val, by omega⟩
    else if hbr : v.val < 2 + 6 * k then
      let d := v.val - 2
      let b := d / (2 * k)
      let rem := d % (2 * k)
      let j := rem / 2
      let t := rem % 2
      have hrem_lt : rem < 2 * k := Nat.mod_lt d (by omega)
      have hj_lt : j < k := by omega
      ⟨2 + r + 6 * (hairpinFold k ⟨j, hj_lt⟩).val + 2 * b + t, by
        have hb : b < 3 := Nat.div_lt_of_lt_mul (by omega)
        have hfold := (hairpinFold k ⟨j, hj_lt⟩).isLt
        omega⟩
    else
      ⟨2 + (v.val - (2 + 6 * k)), by have := v.isLt; omega⟩
  let invPos : Fin N → Fin N := fun p ↦
    if hp0 : p.val < 2 then ⟨p.val, by omega⟩
    else if hpr : p.val < 2 + r then ⟨2 + 6 * k + (p.val - 2), by have := p.isLt; omega⟩
    else
      let q := p.val - (2 + r)
      let m := q / 6
      let rem := q % 6
      let b := rem / 2
      let t := rem % 2
      have hm_lt : m < k := by have := p.isLt; omega
      let j := (hairpinUnfold k ⟨m, hm_lt⟩).val
      ⟨2 + 2 * k * b + 2 * j + t, by
        have hj := (hairpinUnfold k ⟨m, hm_lt⟩).isLt
        have hb : b < 3 := by omega
        have hmul : 2 * k * b ≤ 4 * k := by nlinarith
        omega⟩
  have hpos_br_val : ∀ (x : Fin N) (_ : ¬ x.val < 2) (_ : x.val < 2 + 6 * k),
      (pos x).val = 2 + r +
        6 * (hairpinFold k ⟨(x.val - 2) % (2 * k) / 2,
          by have := Nat.mod_lt (x.val - 2) (by omega : 0 < 2 * k); omega⟩).val +
        2 * ((x.val - 2) / (2 * k)) + (x.val - 2) % (2 * k) % 2 := by
    intro x hx0 hxbr; dsimp only [pos]; simp only [hx0, hxbr, ↓reduceDIte]
  have hinvPos_br_val : ∀ (y : Fin N) (_ : ¬ y.val < 2) (_ : ¬ y.val < 2 + r),
      (invPos y).val = 2 + 2 * k * ((y.val - (2 + r)) % 6 / 2) +
        2 * (hairpinUnfold k ⟨(y.val - (2 + r)) / 6, by have := y.isLt; omega⟩).val +
        (y.val - (2 + r)) % 6 % 2 := by
    intro y hy0 hypad; dsimp only [invPos]; simp only [hy0, hypad, ↓reduceDIte]
  have hinv_left : ∀ v : Fin N, invPos (pos v) = v := by
    intro v; ext
    by_cases h0 : v.val < 2
    · dsimp only [pos, invPos]
      simp only [h0, ↓reduceDIte]
    · by_cases hbr : v.val < 2 + 6 * k
      · let d := v.val - 2
        let b := d / (2 * k)
        let rem := d % (2 * k)
        let j := rem / 2
        let t := rem % 2
        have hb3 : b < 3 := Nat.div_lt_of_lt_mul (by omega)
        have hrem_lt : rem < 2 * k := Nat.mod_lt d (by omega)
        have ht2 : t < 2 := by omega
        have hjlt : j < k := by omega
        let f := (hairpinFold k ⟨j, hjlt⟩).val
        have hpx : (pos v).val = 2 + r + 6 * f + 2 * b + t := hpos_br_val v h0 hbr
        have hp1 : ¬ (pos v).val < 2 := by omega
        have hp2 : ¬ (pos v).val < 2 + r := by omega
        rw [hinvPos_br_val (pos v) hp1 hp2]
        have hm_eq : ((pos v).val - (2 + r)) / 6 = f := by omega
        have hb_eq : ((pos v).val - (2 + r)) % 6 / 2 = b := by omega
        have ht_eq : ((pos v).val - (2 + r)) % 6 % 2 = t := by omega
        have hunf : (hairpinUnfold k ⟨((pos v).val - (2 + r)) / 6,
            by have := (pos v).isLt; omega⟩).val = j := by
          have hfin : (⟨((pos v).val - (2 + r)) / 6, by have := (pos v).isLt; omega⟩ : Fin k) =
              hairpinFold k ⟨j, hjlt⟩ := Fin.ext hm_eq
          rw [hfin, hairpinUnfold_fold]
        rw [hb_eq, ht_eq, hunf]
        have hdiv : 2 * k * b + rem = d := by
          have := Nat.div_add_mod d (2 * k); omega
        have hdiv2 : 2 * j + t = rem := by
          have := Nat.div_add_mod rem 2; omega
        omega
      · dsimp only [pos, invPos]
        simp only [h0, hbr, ↓reduceDIte, apply_dite Fin.val]
        have := v.isLt
        split_ifs <;> omega
  have hinv_right : ∀ p : Fin N, pos (invPos p) = p := by
    intro p; ext
    by_cases h0 : p.val < 2
    · dsimp only [invPos, pos]
      simp only [h0, ↓reduceDIte]
    · by_cases hpad : p.val < 2 + r
      · dsimp only [invPos, pos]
        simp only [h0, hpad, ↓reduceDIte, apply_dite Fin.val]
        have := p.isLt
        split_ifs <;> omega
      · let q := p.val - (2 + r)
        let m := q / 6
        let rem := q % 6
        let b := rem / 2
        let t := rem % 2
        have hmlt : m < k := by have := p.isLt; omega
        have hb3 : b < 3 := by omega
        have ht2 : t < 2 := by omega
        let j := (hairpinUnfold k ⟨m, hmlt⟩).val
        have hjlt : j < k := (hairpinUnfold k ⟨m, hmlt⟩).isLt
        have hmul : 2 * k * b ≤ 4 * k := by nlinarith
        have hip : (invPos p).val = 2 + 2 * k * b + 2 * j + t := hinvPos_br_val p h0 hpad
        have hi1 : ¬ (invPos p).val < 2 := by omega
        have hi2 : (invPos p).val < 2 + 6 * k := by omega
        rw [hpos_br_val (invPos p) hi1 hi2]
        have hd_eq : (invPos p).val - 2 = 2 * k * b + (2 * j + t) := by omega
        have hb_eq : ((invPos p).val - 2) / (2 * k) = b := by
          rw [hd_eq, Nat.mul_add_div (by omega : 0 < 2 * k), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem_eq : ((invPos p).val - 2) % (2 * k) = 2 * j + t := by
          rw [hd_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hj_eq : ((invPos p).val - 2) % (2 * k) / 2 = j := by rw [hrem_eq]; omega
        have ht_eq : ((invPos p).val - 2) % (2 * k) % 2 = t := by rw [hrem_eq]; omega
        have hfold : (hairpinFold k ⟨((invPos p).val - 2) % (2 * k) / 2,
            by have := Nat.mod_lt ((invPos p).val - 2) (by omega : 0 < 2 * k); omega⟩).val =
            m := by
          have hfin : (⟨((invPos p).val - 2) % (2 * k) / 2,
              by have := Nat.mod_lt ((invPos p).val - 2) (by omega : 0 < 2 * k); omega⟩ : Fin k) =
              hairpinUnfold k ⟨m, hmlt⟩ := Fin.ext hj_eq
          rw [hfin, hairpinFold_unfold]
        rw [hb_eq, ht_eq, hfold]
        omega
  let e : Fin N ≃ Fin N := ⟨invPos, pos, hinv_right, hinv_left⟩
  refine hasBandwidthLe_iff.mpr ⟨N, e, fun {i j} hij ↦ ?_⟩
  have hpi : pos (e i) = i := hinv_right i
  have hpj : pos (e j) = j := hinv_right j
  rw [← hpi, ← hpj]
  set u := e i; set v := e j
  have huv : (spTriangleChainAux k r).Adj u v := hij
  rw [spTriangleChainAux_adj] at huv
  -- Helper: compute `pos` on each vertex class cleanly.
  have hpos_0 : (pos ⟨0, by omega⟩).val = 0 := by simp [pos]
  have hpos_1 : (pos ⟨1, by omega⟩).val = 1 := by simp [pos]
  have hpos_br : ∀ (b : Fin 3) (jj : Fin k) (t : Fin 2),
      (pos ⟨2 + 2 * k * b.val + 2 * jj.val + t.val, by
        have hmul : 2 * k * b.val ≤ 4 * k := by have := b.isLt; nlinarith
        have := jj.isLt; have := t.isLt; omega⟩).val =
        2 + r + 6 * (hairpinFold k jj).val + 2 * b.val + t.val := by
    intro b jj t
    have hmul : 2 * k * b.val ≤ 4 * k := by have := b.isLt; nlinarith
    have h1 : ¬ (2 + 2 * k * b.val + 2 * jj.val + t.val < 2) := by omega
    have h2 : 2 + 2 * k * b.val + 2 * jj.val + t.val < 2 + 6 * k := by
      have := jj.isLt; have := t.isLt; omega
    dsimp only [pos]
    simp only [h1, h2, ↓reduceDIte]
    have hd : 2 + 2 * k * b.val + 2 * jj.val + t.val - 2 =
      2 * k * b.val + (2 * jj.val + t.val) := by
      omega
    have hlt2k : 2 * jj.val + t.val < 2 * k := by have := jj.isLt; have := t.isLt; omega
    have hb_eq : (2 + 2 * k * b.val + 2 * jj.val + t.val - 2) / (2 * k) = b.val := by
      rw [hd, Nat.mul_add_div (by omega : 0 < 2 * k), Nat.div_eq_of_lt hlt2k, add_zero]
    have hrem : (2 + 2 * k * b.val + 2 * jj.val + t.val - 2) % (2 * k) = 2 * jj.val + t.val := by
      rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2k]
    have hj_eq : (2 + 2 * k * b.val + 2 * jj.val + t.val - 2) % (2 * k) / 2 = jj.val := by
      rw [hrem]; have := t.isLt; omega
    have ht_eq : (2 + 2 * k * b.val + 2 * jj.val + t.val - 2) % (2 * k) % 2 = t.val := by
      rw [hrem]; have := t.isLt; omega
    have hfin : (⟨(2 + 2 * k * b.val + 2 * jj.val + t.val - 2) % (2 * k) / 2, by omega⟩ : Fin k) =
      jj :=
      Fin.ext hj_eq
    rw [hb_eq, ht_eq, hfin]
  have hpos_pad : ∀ (m : Fin r),
      (pos ⟨2 + 6 * k + m.val, by have := m.isLt; omega⟩).val = 2 + m.val := by
    intro m; dsimp only [pos]
    simp only [show ¬ (2 + 6 * k + m.val < 2) by omega,
      show ¬ (2 + 6 * k + m.val < 2 + 6 * k) by omega, ↓reduceDIte]
    omega
  have hfold0 : (hairpinFold k ⟨0, by omega⟩).val = 0 := by
    simp only [hairpinFold, apply_dite Fin.val]; split_ifs <;> omega
  have hfold_last : (hairpinFold k ⟨k - 1, by omega⟩).val ≤ 1 := by
    simp only [hairpinFold, apply_dite Fin.val]; split_ifs <;> omega
  have hpos_val : ∀ (x y : Fin N), x.val = y.val → (pos x).val = (pos y).val :=
    fun _ _ h ↦ congrArg (fun z ↦ (pos z).val) (Fin.ext h)
  have hbase_bound : ∀ a c : Fin N,
      ((a.val = 0 ∧ c.val = 1) ∨
        (∃ b : Fin 3,
          let off := 2 + 2 * k * b.val
          (a.val = 0 ∧ c.val = off) ∨ (a.val = 1 ∧ c.val = off) ∨
          ∃ jj : Fin k,
            let uj := off + 2 * jj.val
            let wj := off + 2 * jj.val + 1
            let unext := if jj.val + 1 < k then off + 2 * (jj.val + 1) else 1
            (a.val = uj ∧ c.val = wj) ∨ (a.val = wj ∧ c.val = unext) ∨ (a.val = uj ∧
              c.val = unext)) ∨
        (∃ m : Fin r, (a.val = 2 ∧ c.val = 2 + 6 * k + m.val) ∨
          (a.val = 1 ∧ c.val = 2 + 6 * k + m.val))) →
      Int.natAbs (((pos a).val : ℤ) - ((pos c).val : ℤ)) ≤ 18 := by
    intro a c h
    rcases h with ⟨ha0, hc1⟩ | ⟨b, hb⟩ | ⟨m, hm⟩
    · have hpa : (pos a).val = 0 := (hpos_val a ⟨0, by omega⟩ ha0).trans hpos_0
      have hpc : (pos c).val = 1 := (hpos_val c ⟨1, by omega⟩ hc1).trans hpos_1
      rw [hpa, hpc]; omega
    · have hbmul : 2 * k * b.val ≤ 4 * k := by have := b.isLt; nlinarith
      rcases hb with ⟨ha0, hc⟩ | ⟨ha1, hc⟩ | ⟨jj, hjj⟩
      · have hpa : (pos a).val = 0 := (hpos_val a ⟨0, by omega⟩ ha0).trans hpos_0
        have hpc : (pos c).val = 2 + r + 6 * 0 + 2 * b.val + 0 := by
          have := (hpos_val c ⟨2 + 2 * k * b.val + 2 * (⟨0, hk⟩ : Fin k).val + (0 : Fin 2).val,
            by omega⟩ (by simpa using hc)).trans (hpos_br b ⟨0, hk⟩ 0)
          simpa [hfold0] using this
        rw [hpa, hpc]; have := b.isLt; omega
      · have hpa : (pos a).val = 1 := (hpos_val a ⟨1, by omega⟩ ha1).trans hpos_1
        have hpc : (pos c).val = 2 + r + 6 * 0 + 2 * b.val + 0 := by
          have := (hpos_val c ⟨2 + 2 * k * b.val + 2 * (⟨0, hk⟩ : Fin k).val + (0 : Fin 2).val,
            by omega⟩ (by simpa using hc)).trans (hpos_br b ⟨0, hk⟩ 0)
          simpa [hfold0] using this
        rw [hpa, hpc]; have := b.isLt; omega
      · have hjlt := jj.isLt
        rcases hjj with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩
        · have hpa := (hpos_val a ⟨2 + 2 * k * b.val + 2 * jj.val + (0 : Fin 2).val,
            by omega⟩ (by simpa using ha)).trans (hpos_br b jj 0)
          have hpc := (hpos_val c ⟨2 + 2 * k * b.val + 2 * jj.val + (1 : Fin 2).val,
            by omega⟩ (by simpa using hc)).trans (hpos_br b jj 1)
          rw [hpa, hpc]; omega
        · by_cases hlt : jj.val + 1 < k
          · simp only [hlt, ↓reduceIte] at hc
            have hpa := (hpos_val a ⟨2 + 2 * k * b.val + 2 * jj.val + (1 : Fin 2).val,
              by omega⟩ (by simpa using ha)).trans (hpos_br b jj 1)
            have hpc := (hpos_val c ⟨2 + 2 * k * b.val + 2 * (⟨jj.val + 1, hlt⟩ : Fin k).val +
              (0 : Fin 2).val, by omega⟩ (by simpa using hc)).trans (hpos_br b ⟨jj.val + 1, hlt⟩ 0)
            have hstep := hairpinFold_step_le k hlt
            have hjj_eq : (⟨jj.val, by omega⟩ : Fin k) = jj := rfl
            rw [hjj_eq] at hstep; rw [hpa, hpc]; omega
          · simp only [hlt, ↓reduceIte] at hc
            have hjj_lt := jj.isLt
            have hjj_last : jj = ⟨k - 1, by omega⟩ := Fin.ext (show jj.val = k - 1 by omega)
            have hpa := (hpos_val a ⟨2 + 2 * k * b.val + 2 * jj.val + (1 : Fin 2).val,
              by omega⟩ (by simpa using ha)).trans (hpos_br b jj 1)
            have hpc : (pos c).val = 1 := (hpos_val c ⟨1, by omega⟩ hc).trans hpos_1
            rw [hpa, hpc, hjj_last]; have := b.isLt; omega
        · by_cases hlt : jj.val + 1 < k
          · simp only [hlt, ↓reduceIte] at hc
            have hpa := (hpos_val a ⟨2 + 2 * k * b.val + 2 * jj.val + (0 : Fin 2).val,
              by omega⟩ (by simpa using ha)).trans (hpos_br b jj 0)
            have hpc := (hpos_val c ⟨2 + 2 * k * b.val + 2 * (⟨jj.val + 1, hlt⟩ : Fin k).val +
              (0 : Fin 2).val, by omega⟩ (by simpa using hc)).trans (hpos_br b ⟨jj.val + 1, hlt⟩ 0)
            have hstep := hairpinFold_step_le k hlt
            have hjj_eq : (⟨jj.val, by omega⟩ : Fin k) = jj := rfl
            rw [hjj_eq] at hstep; rw [hpa, hpc]; omega
          · simp only [hlt, ↓reduceIte] at hc
            have hjj_lt := jj.isLt
            have hjj_last : jj = ⟨k - 1, by omega⟩ := Fin.ext (show jj.val = k - 1 by omega)
            have hpa := (hpos_val a ⟨2 + 2 * k * b.val + 2 * jj.val + (0 : Fin 2).val,
              by omega⟩ (by simpa using ha)).trans (hpos_br b jj 0)
            have hpc : (pos c).val = 1 := (hpos_val c ⟨1, by omega⟩ hc).trans hpos_1
            rw [hpa, hpc, hjj_last]; have := b.isLt; omega
    · have hmlt := m.isLt
      rcases hm with ⟨ha2, hc⟩ | ⟨ha1, hc⟩
      · have hpa : (pos a).val = 2 + r := by
          have := (hpos_val a ⟨2 + 2 * k * (0 : Fin 3).val + 2 * (⟨0, hk⟩ : Fin k).val +
            (0 : Fin 2).val, by omega⟩ (by simpa using ha2)).trans (hpos_br 0 ⟨0, hk⟩ 0)
          simpa [hfold0] using this
        have hpc := (hpos_val c ⟨2 + 6 * k + m.val, by omega⟩ hc).trans (hpos_pad m)
        rw [hpa, hpc]; omega
      · have hpa : (pos a).val = 1 := (hpos_val a ⟨1, by omega⟩ ha1).trans hpos_1
        have hpc := (hpos_val c ⟨2 + 6 * k + m.val, by omega⟩ hc).trans (hpos_pad m)
        rw [hpa, hpc]; omega
  rcases huv.2 with h | h
  · exact hbase_bound u v h
  · have := hbase_bound v u h
    omega

/-- `boundedBandwidthSPGraph n` has bandwidth at most `18` for all `n`. -/
theorem hasBandwidthLe_boundedBandwidthSPGraph (n : ℕ) :
    HasBandwidthLe (boundedBandwidthSPGraph n) 18 := by
  by_cases h8 : 8 ≤ n
  · rw [boundedBandwidthSPGraph_of_ge_eight h8]
    obtain ⟨N, v, hv⟩ := hasBandwidthLe_iff.mp (hasBandwidthLe_spTriangleChainAux
      (k := (n - 2) / 6) (r := (n - 2) % 6) (by omega) (by omega))
    exact hasBandwidthLe_iff.mpr ⟨N, v.trans (finCongr (by omega)).symm, fun i j hij ↦ by
      apply hv; simpa using hij⟩
  · exact hasBandwidthLe_iff.mpr ⟨n, Equiv.refl _, fun i j _ ↦ by
      have := i.isLt; have := j.isLt; omega⟩

/-- **Case-1 Formalization Note counterexample (`main.tex:217-233`)**: `K_{1,1,m}` has unbounded
(linear) bandwidth `≥ (m + 1) / 2` because vertex `0` is adjacent to all other `m + 1` vertices. -/
theorem counterexample_bandwidth_completeTripartiteOneOne (m : ℕ) :
    (m + 1) / 2 ≤ graphBandwidth (completeTripartiteOneOne m) := by
  set k := graphBandwidth (completeTripartiteOneOne m)
  obtain ⟨N, v, hv⟩ := hasBandwidthLe_iff.mp (graphBandwidth_le_iff.mp (le_refl k))
  have hN : N = m + 2 := by
    have := Fintype.card_congr v; simpa using this
  let i₀ : Fin N := v.symm ⟨0, by omega⟩
  have hi₀_eq : v i₀ = ⟨0, by omega⟩ := v.apply_symm_apply _
  let iMin : Fin N := ⟨0, by omega⟩
  let iMax : Fin N := ⟨N - 1, by omega⟩
  have hdist_le : ∀ j : Fin N, j ≠ i₀ → Int.natAbs ((i₀.val : ℤ) - (j.val : ℤ)) ≤ k := by
    intro j hj
    apply hv
    rw [hi₀_eq, completeTripartiteOneOne_adj]
    exact ⟨fun heq ↦ hj (v.injective (heq.symm.trans hi₀_eq.symm)), Or.inl (by simp)⟩
  by_cases h1 : i₀ = iMin
  · have hne : iMax ≠ i₀ := by
      rw [h1]; intro h; have := congrArg Fin.val h; simp [iMin, iMax] at this; omega
    have := hdist_le iMax hne; rw [h1] at this; simp [iMin, iMax] at this; omega
  · by_cases h2 : i₀ = iMax
    · have hne : iMin ≠ i₀ := by
        rw [h2]; intro h; have := congrArg Fin.val h; simp [iMin, iMax] at this; omega
      have := hdist_le iMin hne; rw [h2] at this; simp [iMin, iMax] at this; omega
    · have ha := hdist_le iMin (Ne.symm h1)
      have hb := hdist_le iMax (Ne.symm h2)
      simp [iMin, iMax] at ha hb
      omega


/-- **Theorem 4, Part 1 (`thm:serpar` vertex-edge resolution)**: there exists a constant `C > 0`
such that for all `n ≥ 5`, every hyperbolic planar drawing of `boundedBandwidthSPGraph n` has
vertex-edge resolution at most `C / √n`. -/
theorem theorem_serpar_ve_res :
    ∃ C > 0, ∀ (n : ℕ), 5 ≤ n →
      ∀ (p : Fin n → ℍ), IsHyperbolicPlanarDrawing (boundedBandwidthSPGraph n) p →
        vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤ C / Real.sqrt n := by
  refine ⟨150, by norm_num, fun n hn p hD ↦ ?_⟩
  by_cases h8 : 8 ≤ n
  · -- Reduce `boundedBandwidthSPGraph n` to `spTriangleChainAux k r` via `finCongr`.
    set k := (n - 2) / 6
    set r := (n - 2) % 6
    have hk : 1 ≤ k := by omega
    have hkn : n = 2 + 6 * k + r := by omega
    let p' : Fin (2 + 6 * k + r) → ℍ := fun v ↦ p ((finCongr hkn).symm v)
    have hD' : IsHyperbolicPlanarDrawing (spTriangleChainAux k r) p' := by
      rw [boundedBandwidthSPGraph_of_ge_eight h8] at hD
      refine ⟨hD.injective.comp (finCongr hkn).symm.injective, ?_, ?_⟩
      · intro u v huv w hwu hwv
        exact hD.vertex_notMem_edge (by simpa using huv) ((finCongr hkn).symm w)
          (fun h ↦ hwu ((finCongr hkn).symm.injective h))
          (fun h ↦ hwv ((finCongr hkn).symm.injective h))
      · intro u v u' v' huv hu'v' hne
        have hne' : s((finCongr hkn).symm u, (finCongr hkn).symm v) ≠
            s((finCongr hkn).symm u', (finCongr hkn).symm v') := by
          intro h; apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [(finCongr hkn).symm.injective h1, (finCongr hkn).symm.injective h2]
          · rw [(finCongr hkn).symm.injective h1, (finCongr hkn).symm.injective h2, Sym2.eq_swap]
        exact hD.disjoint_openEdges (by simpa using huv) (by simpa using hu'v') hne'
    have hve_eq : ∀ {w a b : Fin (2 + 6 * k + r)}, (spTriangleChainAux k r).Adj a b →
        w ≠ a → w ≠ b →
          vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤
            Metric.infDist (p' w) (geodesicSegment (p' a) (p' b)) := by
      intro w a b hab hwa hwb
      apply vertexEdgeResolution_le (G := boundedBandwidthSPGraph n) (f := p)
        (u := (finCongr hkn).symm a) (v := (finCongr hkn).symm b) (w := (finCongr hkn).symm w)
      · rw [boundedBandwidthSPGraph_of_ge_eight h8]; simpa using hab
      · exact (finCongr hkn).symm.injective.ne hwa
      · exact (finCongr hkn).symm.injective.ne hwb
    obtain ⟨bOut, bIn, hne_b, hnc_out, hmem_tri, hnc_j, hsub_j, hdisj_j⟩ :=
      spTriangleChainAux_enclosed_branch hk hD'
    set s : Fin (2 + 6 * k + r) := ⟨0, by omega⟩
    set t : Fin (2 + 6 * k + r) := ⟨1, by omega⟩
    have hbOut_mul : 2 * k * bOut.val ≤ 4 * k := by have := bOut.isLt; nlinarith
    have hbIn_mul : 2 * k * bIn.val ≤ 4 * k := by have := bIn.isLt; nlinarith
    set aOut : Fin (2 + 6 * k + r) := ⟨2 + 2 * k * bOut.val, by omega⟩
    let uIn (j : Fin k) : Fin (2 + 6 * k + r) :=
      ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := j.isLt; omega⟩
    let wIn (j : Fin k) : Fin (2 + 6 * k + r) :=
      ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := j.isLt; omega⟩
    let uNext (j : Fin k) : Fin (2 + 6 * k + r) :=
      if h : j.val + 1 < k then ⟨2 + 2 * k * bIn.val + 2 * (j.val + 1), by omega⟩ else t
    by_cases hk101 : k ≤ 100
    · -- Small `k ≤ 100` (`n ≤ 607`): `p' (uIn 0) ∈ triangle (p' s) (p' t) (p' aOut)` gives `≤ 5`.
      have hst : (spTriangleChainAux k r).Adj s t := by
        rw [spTriangleChainAux_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [s, t] at this; omega,
          Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      have hsa : (spTriangleChainAux k r).Adj s aOut := by
        rw [spTriangleChainAux_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [s, aOut] at this; omega,
          Or.inl (Or.inr (Or.inl ⟨bOut, Or.inl ⟨rfl, rfl⟩⟩))⟩
      have hta : (spTriangleChainAux k r).Adj t aOut := by
        rw [spTriangleChainAux_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [t, aOut] at this; omega,
          Or.inl (Or.inr (Or.inl ⟨bOut, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
      have hne_u0 : uIn ⟨0, hk⟩ ≠ s ∧ uIn ⟨0, hk⟩ ≠ t ∧ uIn ⟨0, hk⟩ ≠ aOut := by
        refine ⟨?_, ?_, ?_⟩ <;> (
          intro h; have hv := congrArg Fin.val h; dsimp [uIn, s, t, aOut] at hv)
        · omega
        · omega
        · have : bIn.val ≠ bOut.val := fun heq ↦ hne_b (Fin.ext heq.symm)
          have hmul_eq : 2 * k * bIn.val = 2 * k * bOut.val := by omega
          exact this (mul_left_cancel₀ (by omega : 2 * k ≠ 0) hmul_eq)
      obtain ⟨I, rI, hinc, _⟩ := lemma_inradius hnc_out
      have hclose := exists_two_sides_exp_close_of_mem_triangle hnc_out hinc (hmem_tri ⟨0, hk⟩).1
      have hle5 : vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤ 5 := by
        have hexp : 5 * Real.exp (-dist (p' (uIn ⟨0, hk⟩)) I) ≤ 5 := by
          have : Real.exp (-dist (p' (uIn ⟨0, hk⟩)) I) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)
          linarith
        rcases hclose with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hve_eq hst hne_u0.1 hne_u0.2.1).trans (h1.trans hexp)
        · exact (hve_eq hta hne_u0.2.1 hne_u0.2.2).trans (h1.trans hexp)
        · exact (hve_eq hsa.symm hne_u0.2.2 hne_u0.1).trans (h1.trans hexp)
      have hn_le : (n : ℝ) ≤ 900 := by exact_mod_cast (show n ≤ 900 by omega)
      have hsqrt_le : Real.sqrt n ≤ 30 := by
        calc Real.sqrt n ≤ Real.sqrt (30 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 30 := Real.sqrt_sq (by norm_num)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      exact hle5.trans ((le_div_iff₀ hsqrt_pos).mpr (by nlinarith))
    · -- Large `k ≥ 101`: pigeonhole on the `k` pairwise disjoint triangles inside `T_out`!
      push Not at hk101
      have hsum_le := sum_volume_triangles_le_of_pairwise_disjoint hnc_out
        (T := fun j : Fin k ↦ (p' (uIn j), p' (wIn j), p' (uNext j))) hnc_j hsub_j hdisj_j
      have hvol_lt : (volume (triangle (p' s) (p' t) (p' aOut))).toReal < Real.pi :=
        lemma_max_triangle_area_lt hnc_out
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hex_small : ∃ j : Fin k,
          (volume (triangle (p' (uIn j)) (p' (wIn j)) (p' (uNext j)))).toReal < Real.pi / k := by
        by_contra hnone; push Not at hnone
        have hge : Real.pi ≤ ∑ j : Fin k,
            (volume (triangle (p' (uIn j)) (p' (wIn j)) (p' (uNext j)))).toReal := by
          calc Real.pi = ∑ _j : Fin k, (Real.pi / (k : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_div_cancel₀ _ hk_pos.ne']
            _ ≤ ∑ j : Fin k, (volume (triangle (p' (uIn j)) (p' (wIn j)) (p' (uNext j)))).toReal :=
                Finset.sum_le_sum fun j _ ↦ hnone j
        linarith
      obtain ⟨j, hj_area⟩ := hex_small
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hsmall_eps : Real.pi / (k : ℝ) < 1 / 32 := by
        rw [div_lt_iff₀ hk_pos]
        have hk_ge : (101 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 101 ≤ k)
        linarith
      have hlem5 := lemma_height_to_area (hnc_j j)
      have hlt1 : min 1 (triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) ^ 2) < 1 := by
        linarith
      have hsq_le : triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) ^ 2 ≤
          32 * (Real.pi / (k : ℝ)) := by
        have heq : min 1 (triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) ^ 2) =
            triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) ^ 2 := by
          rcases le_total 1 (triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) ^ 2)
            with h1 | h2
          · rw [min_eq_left h1] at hlt1; linarith
          · exact min_eq_right h2
        rw [heq] at hlem5; linarith
      have hh_le : triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) ≤
          Real.sqrt (32 * (Real.pi / (k : ℝ))) :=
        (Real.le_sqrt (triangleHeight_nonneg _ _ _) (by positivity)).mpr hsq_le
      have huw_j : (spTriangleChainAux k r).Adj (uIn j) (wIn j) := by
        rw [spTriangleChainAux_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [uIn, wIn] at this; omega,
          Or.inl (Or.inr (Or.inl ⟨bIn, Or.inr (Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩)⟩))⟩
      have hwn_j : (spTriangleChainAux k r).Adj (wIn j) (uNext j) := by
        rw [spTriangleChainAux_adj]
        refine ⟨by
            intro h; have hv := congrArg Fin.val h
            dsimp only [wIn, uNext, t] at hv; simp only [apply_dite Fin.val] at hv
            split_ifs at hv <;> omega,
          Or.inl (Or.inr (Or.inl ⟨bIn, Or.inr (Or.inr ⟨j, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩)⟩))⟩
        dsimp only [uNext, t]; simp only [apply_dite Fin.val]; split_ifs <;> rfl
      have hun_j : (spTriangleChainAux k r).Adj (uIn j) (uNext j) := by
        rw [spTriangleChainAux_adj]
        refine ⟨by
            intro h; have hv := congrArg Fin.val h
            dsimp only [uIn, uNext, t] at hv; simp only [apply_dite Fin.val] at hv
            split_ifs at hv <;> omega,
          Or.inl (Or.inr (Or.inl ⟨bIn, Or.inr (Or.inr ⟨j, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩)⟩))⟩
        dsimp only [uNext, t]; simp only [apply_dite Fin.val]; split_ifs <;> rfl
      have hve_le_h : vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤
          triangleHeight (p' (uIn j)) (p' (wIn j)) (p' (uNext j)) := by
        rcases triangleHeight_le_iff.mp (le_refl (triangleHeight (p' (uIn j)) (p' (wIn j))
            (p' (uNext j)))) with h1 | h2 | h3
        · exact (hve_eq hwn_j huw_j.ne hun_j.ne).trans h1
        · exact (hve_eq hun_j.symm hwn_j.ne huw_j.ne.symm).trans h2
        · exact (hve_eq huw_j hun_j.ne.symm hwn_j.ne.symm).trans h3
      have hkn_le : (n : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast (show n ≤ 7 * k by omega)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      calc vertexEdgeResolution (boundedBandwidthSPGraph n) p
          ≤ Real.sqrt (32 * (Real.pi / (k : ℝ))) := hve_le_h.trans hh_le
        _ ≤ 150 / Real.sqrt n := by
            rw [le_div_iff₀ hsqrt_pos, ← Real.sqrt_mul (by positivity)]
            calc Real.sqrt (32 * (Real.pi / (k : ℝ)) * (n : ℝ))
                ≤ Real.sqrt (150 ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  have hdiv : (n : ℝ) / (k : ℝ) ≤ 7 := (div_le_iff₀ hk_pos).mpr hkn_le
                  have : 32 * (Real.pi / (k : ℝ)) * (n : ℝ) =
                    32 * Real.pi * ((n : ℝ) / (k : ℝ)) := by
                    ring
                  rw [this]; nlinarith [hpi_lt, Real.pi_pos]
              _ = 150 := Real.sqrt_sq (by norm_num)
  · -- `5 ≤ n ≤ 7`: `boundedBandwidthSPGraph n = completeTripartiteOneOne (n - 2)` with `n - 2 ≥ 3`!
    set m := n - 2
    have hm3 : 3 ≤ m := by omega
    have hmn : n = m + 2 := by omega
    let p' : Fin (m + 2) → ℍ := fun v ↦ p ((finCongr hmn).symm v)
    have hD' : IsHyperbolicPlanarDrawing (completeTripartiteOneOne m) p' := by
      rw [boundedBandwidthSPGraph_of_lt_eight (by omega) (by omega)] at hD
      refine ⟨hD.injective.comp (finCongr hmn).symm.injective, ?_, ?_⟩
      · intro u v huv w hwu hwv
        exact hD.vertex_notMem_edge (by simpa using huv) ((finCongr hmn).symm w)
          (fun h ↦ hwu ((finCongr hmn).symm.injective h))
          (fun h ↦ hwv ((finCongr hmn).symm.injective h))
      · intro u v u' v' huv hu'v' hne
        have hne' : s((finCongr hmn).symm u, (finCongr hmn).symm v) ≠
            s((finCongr hmn).symm u', (finCongr hmn).symm v') := by
          intro h; apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [(finCongr hmn).symm.injective h1, (finCongr hmn).symm.injective h2]
          · rw [(finCongr hmn).symm.injective h1, (finCongr hmn).symm.injective h2, Sym2.eq_swap]
        exact hD.disjoint_openEdges (by simpa using huv) (by simpa using hu'v') hne'
    have hE' := isHyperbolicPlanarDrawing_iff_parabola.mp hD'
    set ν : Fin (m + 2) → ℂ := fun v ↦ parabolaMap (p' v)
    let s : Fin (m + 2) := ⟨0, by omega⟩
    let t : Fin (m + 2) := ⟨1, by omega⟩
    let v0 : Fin (m + 2) := ⟨2, by omega⟩
    let v1 : Fin (m + 2) := ⟨3, by omega⟩
    let v2 : Fin (m + 2) := ⟨4, by omega⟩
    have hadj : ∀ a b : Fin (m + 2), a ≠ b → (a.val < 2 ∨ b.val < 2) →
        (completeTripartiteOneOne m).Adj a b :=
      fun _ _ hne h ↦ completeTripartiteOneOne_adj.mpr ⟨hne, h⟩
    have hst := hadj s t (by intro h; have := congrArg Fin.val h; simp [s, t] at this)
      (Or.inl (by simp [s]))
    have hsv : ∀ v : Fin (m + 2), 2 ≤ v.val → (completeTripartiteOneOne m).Adj s v := fun v hv ↦
      hadj s v (by intro h; have := congrArg Fin.val h; simp [s] at this; omega)
        (Or.inl (by simp [s]))
    have htv : ∀ v : Fin (m + 2), 2 ≤ v.val → (completeTripartiteOneOne m).Adj t v := fun v hv ↦
      hadj t v (by intro h; have := congrArg Fin.val h; simp [t] at this; omega)
        (Or.inl (by simp [t]))
    have hv0_ge : 2 ≤ v0.val := by dsimp [v0]; omega
    have hv1_ge : 2 ≤ v1.val := by dsimp [v1]; omega
    have hv2_ge : 2 ≤ v2.val := by dsimp [v2]; omega
    have hcr0 := triangle_cross2D_ne_zero hE' hst (htv v0 hv0_ge) (hsv v0 hv0_ge).symm
    have hcr1 := triangle_cross2D_ne_zero hE' hst (htv v1 hv1_ge) (hsv v1 hv1_ge).symm
    have hcr2 := triangle_cross2D_ne_zero hE' hst (htv v2 hv2_ge) (hsv v2 hv2_ge).symm
    have hex_nest : ∃ a b : Fin (m + 2), 2 ≤ a.val ∧ 2 ≤ b.val ∧ a ≠ b ∧
        ν b ∈ openTriangle (ν s) (ν t) (ν a) := by
      have hsame_pair : ∃ x y : Fin (m + 2), 2 ≤ x.val ∧ 2 ≤ y.val ∧ x ≠ y ∧
          0 < SimpleGraph.cross2D (ν t - ν s) (ν x - ν s) *
            SimpleGraph.cross2D (ν t - ν s) (ν y - ν s) := by
        have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
        have h02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
        have h12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
        rcases lt_or_gt_of_ne hcr0 with h0 | h0 <;>
        rcases lt_or_gt_of_ne hcr1 with h1 | h1 <;>
        rcases lt_or_gt_of_ne hcr2 with h2 | h2
        · exact ⟨v0, v1, hv0_ge, hv1_ge, h01, mul_pos_of_neg_of_neg h0 h1⟩
        · exact ⟨v0, v1, hv0_ge, hv1_ge, h01, mul_pos_of_neg_of_neg h0 h1⟩
        · exact ⟨v0, v2, hv0_ge, hv2_ge, h02, mul_pos_of_neg_of_neg h0 h2⟩
        · exact ⟨v1, v2, hv1_ge, hv2_ge, h12, mul_pos h1 h2⟩
        · exact ⟨v1, v2, hv1_ge, hv2_ge, h12, mul_pos_of_neg_of_neg h1 h2⟩
        · exact ⟨v0, v2, hv0_ge, hv2_ge, h02, mul_pos h0 h2⟩
        · exact ⟨v0, v1, hv0_ge, hv1_ge, h01, mul_pos h0 h1⟩
        · exact ⟨v0, v1, hv0_ge, hv1_ge, h01, mul_pos h0 h1⟩
      obtain ⟨x, y, hx, hy, hxy, hsame⟩ := hsame_pair
      rcases same_side_triangle_nest hE' hst (hsv x hx) (htv x hx) (hsv y hy)
        (htv y hy) hxy hsame with
        h | h
      · exact ⟨y, x, hy, hx, hxy.symm, h⟩
      · exact ⟨x, y, hx, hy, hxy, h⟩
    obtain ⟨a, b, ha2, hb2, hab_ne, hb_ot⟩ := hex_nest
    have hnc_a : NonCollinearH (p' s) (p' t) (p' a) :=
      nonCollinearH_iff_cross2D_ne_zero.mpr
        (triangle_cross2D_ne_zero hE' hst (htv a ha2) (hsv a ha2).symm)
    have hb_tri : p' b ∈ triangle (p' s) (p' t) (p' a) := by
      have h1 : parabolaMap (p' b) ∈ parabolaMap '' triangle (p' s) (p' t) (p' a) := by
        rw [parabolaMap_image_triangle hnc_a]; exact openTriangle_subset_convexHull _ _ _ hb_ot
      rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
    obtain ⟨I, rI, hinc, _⟩ := lemma_inradius hnc_a
    have hclose := exists_two_sides_exp_close_of_mem_triangle hnc_a hinc hb_tri
    have hve_le : ∀ {w x y : Fin (m + 2)}, (completeTripartiteOneOne m).Adj x y →
        w ≠ x → w ≠ y →
          vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤
            Metric.infDist (p' w) (geodesicSegment (p' x) (p' y)) := by
      intro w x y hxy hwx hwy
      apply vertexEdgeResolution_le (G := boundedBandwidthSPGraph n) (f := p)
        (u := (finCongr hmn).symm x) (v := (finCongr hmn).symm y) (w := (finCongr hmn).symm w)
      · rw [boundedBandwidthSPGraph_of_lt_eight (by omega) (by omega)]; simpa using hxy
      · exact (finCongr hmn).symm.injective.ne hwx
      · exact (finCongr hmn).symm.injective.ne hwy
    have hbs : b ≠ s := fun h ↦ by have : b.val = 0 := congrArg Fin.val h; omega
    have hbt : b ≠ t := fun h ↦ by have : b.val = 1 := congrArg Fin.val h; omega
    have hle5 : vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤ 5 := by
      have hexp : 5 * Real.exp (-dist (p' b) I) ≤ 5 := by
        have : Real.exp (-dist (p' b) I) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)
        linarith
      rcases hclose with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hve_le hst hbs hbt).trans (h1.trans hexp)
      · exact (hve_le (htv a ha2) hbt hab_ne.symm).trans (h1.trans hexp)
      · exact (hve_le (hsv a ha2).symm hab_ne.symm hbs).trans (h1.trans hexp)
    have hsqrt_le : Real.sqrt n ≤ 3 := by
      calc Real.sqrt n ≤ Real.sqrt (3 ^ 2) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ 9 by omega))
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    exact hle5.trans ((le_div_iff₀ hsqrt_pos).mpr (by nlinarith))

/-- **Theorem 4, Part 2 (`thm:serpar` angular resolution)**: for every `c > 0`, there exist
`C > 0` and `γ > 0` such that for all `n ≥ 5`, every hyperbolic planar drawing of
`boundedBandwidthSPGraph n` with vertex-vertex resolution `≥ c` has angular resolution at most
`C * exp (-γ * n)`. -/
theorem theorem_serpar_vv_angle {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ γ > 0, ∀ (n : ℕ), 5 ≤ n →
      ∀ (p : Fin n → ℍ), IsHyperbolicPlanarDrawing (boundedBandwidthSPGraph n) p →
        c ≤ vertexVertexResolution p →
        angularResolution (boundedBandwidthSPGraph n) p ≤ C * Real.exp (-γ * n) := by
  obtain ⟨C₀, hC₀_pos, γ₀, hγ₀_pos, htri_ang⟩ := angle_le_exp_of_triangle_enclosing_points hc
  let γ : ℝ := γ₀ / 4
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let C : ℝ := max (C₀ * Real.exp (2 * γ₀)) (Real.pi * Real.exp (8 * γ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, γ, hγ_pos, fun n hn p hD hvv ↦ ?_⟩
  by_cases h8 : 8 ≤ n
  · set k := (n - 2) / 6
    set r := (n - 2) % 6
    have hk : 1 ≤ k := by omega
    have hkn : n = 2 + 6 * k + r := by omega
    let p' : Fin (2 + 6 * k + r) → ℍ := fun v ↦ p ((finCongr hkn).symm v)
    have hD' : IsHyperbolicPlanarDrawing (spTriangleChainAux k r) p' := by
      rw [boundedBandwidthSPGraph_of_ge_eight h8] at hD
      refine ⟨hD.injective.comp (finCongr hkn).symm.injective, ?_, ?_⟩
      · intro u v huv w hwu hwv
        exact hD.vertex_notMem_edge (by simpa using huv) ((finCongr hkn).symm w)
          (fun h ↦ hwu ((finCongr hkn).symm.injective h))
          (fun h ↦ hwv ((finCongr hkn).symm.injective h))
      · intro u v u' v' huv hu'v' hne
        have hne' : s((finCongr hkn).symm u, (finCongr hkn).symm v) ≠
            s((finCongr hkn).symm u', (finCongr hkn).symm v') := by
          intro h; apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [(finCongr hkn).symm.injective h1, (finCongr hkn).symm.injective h2]
          · rw [(finCongr hkn).symm.injective h1, (finCongr hkn).symm.injective h2, Sym2.eq_swap]
        exact hD.disjoint_openEdges (by simpa using huv) (by simpa using hu'v') hne'
    obtain ⟨bOut, bIn, _, hnc_out, hmem_tri, _, _, _⟩ :=
      spTriangleChainAux_enclosed_branch hk hD'
    set s : Fin (2 + 6 * k + r) := ⟨0, by omega⟩
    set t : Fin (2 + 6 * k + r) := ⟨1, by omega⟩
    have hbOut_mul : 2 * k * bOut.val ≤ 4 * k := by have := bOut.isLt; nlinarith
    have hbIn_mul : 2 * k * bIn.val ≤ 4 * k := by have := bIn.isLt; nlinarith
    set aOut : Fin (2 + 6 * k + r) := ⟨2 + 2 * k * bOut.val, by omega⟩
    let uIn (j : Fin k) : Fin (2 + 6 * k + r) :=
      ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := j.isLt; omega⟩
    let wIn (j : Fin k) : Fin (2 + 6 * k + r) :=
      ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := j.isLt; omega⟩
    classical
    let S_idx : Finset (Fin (2 + 6 * k + r)) :=
      (Finset.univ.image uIn) ∪ (Finset.univ.image wIn)
    let S : Finset ℍ := S_idx.image p'
    have hdisj_uw : Disjoint (Finset.univ.image uIn) (Finset.univ.image wIn) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j2, _, h⟩
      have := congrArg Fin.val h; dsimp [uIn, wIn] at this; omega
    have huIn_inj : Function.Injective uIn := fun j1 j2 h ↦ by
      have := congrArg Fin.val h; dsimp [uIn] at this; ext; omega
    have hwIn_inj : Function.Injective wIn := fun j1 j2 h ↦ by
      have := congrArg Fin.val h; dsimp [wIn] at this; ext; omega
    have hS_card : S.card = 2 * k := by
      rw [Finset.card_image_of_injective _ hD'.injective, Finset.card_union_of_disjoint hdisj_uw,
        Finset.card_image_of_injective _ huIn_inj, Finset.card_image_of_injective _ hwIn_inj,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS_mem : ∀ x ∈ S, x ∈ triangle (p' s) (p' t) (p' aOut) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_image.mp hv1 with ⟨j, _, rfl⟩; exact (hmem_tri j).1
      · rcases Finset.mem_image.mp hv2 with ⟨j, _, rfl⟩; exact (hmem_tri j).2
    have hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ dist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have huv : (finCongr hkn).symm u ≠ (finCongr hkn).symm v :=
        fun h ↦ hxy (congrArg p h)
      exact hvv.trans (vertexVertexResolution_le (f := p) (u := (finCongr hkn).symm u)
        (v := (finCongr hkn).symm v) huv)
    have hmin := htri_ang hnc_out S hS_ne hS_mem hS_sep
    rw [hS_card] at hmin
    have hst : (spTriangleChainAux k r).Adj s t := by
      rw [spTriangleChainAux_adj]
      exact ⟨by intro h; have := congrArg Fin.val h; dsimp [s, t] at this; omega,
        Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    have hsa : (spTriangleChainAux k r).Adj s aOut := by
      rw [spTriangleChainAux_adj]
      exact ⟨by intro h; have := congrArg Fin.val h; dsimp [s, aOut] at this; omega,
        Or.inl (Or.inr (Or.inl ⟨bOut, Or.inl ⟨rfl, rfl⟩⟩))⟩
    have hta : (spTriangleChainAux k r).Adj t aOut := by
      rw [spTriangleChainAux_adj]
      exact ⟨by intro h; have := congrArg Fin.val h; dsimp [t, aOut] at this; omega,
        Or.inl (Or.inr (Or.inl ⟨bOut, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
    have hang_le : angularResolution (boundedBandwidthSPGraph n) p ≤
        min (interiorAngle (p' s) (p' t) (p' aOut))
          (min (interiorAngle (p' t) (p' aOut) (p' s))
            (interiorAngle (p' aOut) (p' s) (p' t))) := by
      have hadj_n : ∀ {a b : Fin (2 + 6 * k + r)}, (spTriangleChainAux k r).Adj a b →
          (boundedBandwidthSPGraph n).Adj ((finCongr hkn).symm a) ((finCongr hkn).symm b) := by
        intro a b hab; rw [boundedBandwidthSPGraph_of_ge_eight h8]; simpa using hab
      refine le_min ?_ (le_min ?_ ?_)
      · exact angularResolution_le (G := boundedBandwidthSPGraph n) (f := p)
          (hadj_n hst) (hadj_n hsa) ((finCongr hkn).symm.injective.ne hta.ne)
      · exact angularResolution_le (G := boundedBandwidthSPGraph n) (f := p)
          (hadj_n hta) (hadj_n hst.symm) ((finCongr hkn).symm.injective.ne hsa.ne.symm)
      · exact angularResolution_le (G := boundedBandwidthSPGraph n) (f := p)
          (hadj_n hsa.symm) (hadj_n hta.symm) ((finCongr hkn).symm.injective.ne hst.ne)
    -- Compare `C₀ * exp (-γ₀ * (2 * k))` with `C * exp (-γ * n)`:
    -- Since `n = 2 + 6*k + r ≤ 6*k + 7` and `k ≥ 1`, `n / 4 ≤ 2 * k + 2` (in fact `6*k + 7 ≤ 8*k +
    -- 8`),
    -- so `-γ₀ * (2 * k) ≤ 2 * γ₀ - γ * n`!
    have hexp_le : C₀ * Real.exp (-γ₀ * ((2 * k : ℕ) : ℝ)) ≤ C * Real.exp (-γ * (n : ℝ)) := by
      have harg : -γ₀ * ((2 * k : ℕ) : ℝ) ≤ 2 * γ₀ + -γ * (n : ℝ) := by
        have hnk : (n : ℝ) ≤ 8 * (k : ℝ) + 8 := by exact_mod_cast (show n ≤ 8 * k + 8 by omega)
        have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
        rw [h2k]; dsimp [γ]; nlinarith
      calc C₀ * Real.exp (-γ₀ * ((2 * k : ℕ) : ℝ))
          ≤ C₀ * Real.exp (2 * γ₀ + -γ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC₀_pos.le
        _ = (C₀ * Real.exp (2 * γ₀)) * Real.exp (-γ * (n : ℝ)) := by rw [Real.exp_add]; ring
        _ ≤ C * Real.exp (-γ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact hang_le.trans (hmin.trans hexp_le)
  · -- `5 ≤ n ≤ 7`: any angle of triangle `(0, 1, 2)` is `≤ π ≤ C * exp (-γ * n)`!
    have hmn : n = (n - 2) + 2 := by omega
    let s : Fin n := ⟨0, by omega⟩
    let t : Fin n := ⟨1, by omega⟩
    let v : Fin n := ⟨2, by omega⟩
    have hst : (boundedBandwidthSPGraph n).Adj s t := by
      rw [boundedBandwidthSPGraph_of_lt_eight (by omega) (by omega)]
      rw [SimpleGraph.comap_adj, completeTripartiteOneOne_adj]
      exact ⟨by intro h; have hv := congrArg Fin.val h; simp [s, t] at hv,
        Or.inl (by simp [s])⟩
    have htv : (boundedBandwidthSPGraph n).Adj t v := by
      rw [boundedBandwidthSPGraph_of_lt_eight (by omega) (by omega)]
      rw [SimpleGraph.comap_adj, completeTripartiteOneOne_adj]
      exact ⟨by intro h; have hv := congrArg Fin.val h; simp [t, v] at hv,
        Or.inl (by simp [t])⟩
    have hsv_ne : s ≠ v := by intro h; have := congrArg Fin.val h; dsimp [s, v] at this; omega
    have hang_le_pi : angularResolution (boundedBandwidthSPGraph n) p ≤ Real.pi :=
      (angularResolution_le (G := boundedBandwidthSPGraph n) (f := p) hst.symm htv hsv_ne).trans
        (interiorAngle_le_pi _ _ _)
    have hn_le8 : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
    calc angularResolution (boundedBandwidthSPGraph n) p
        ≤ Real.pi := hang_le_pi
      _ = Real.pi * Real.exp (8 * γ) * Real.exp (-8 * γ) := by
          rw [mul_assoc, ← Real.exp_add, show 8 * γ + -8 * γ = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-γ * (n : ℝ)) := by
          refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le hC_pos.le

/-- **Theorem 4 (`thm:serpar`)**: for every `n ≥ 5`, there exists an `n`-vertex series-parallel
graph `G` of bounded bandwidth (`≤ 18`) such that every hyperbolic planar drawing of `G` has
vertex-edge resolution `O(1 / √n)`, and for every `c > 0`, every hyperbolic planar drawing of `G`
with vertex-vertex resolution `≥ c` has angular resolution exponentially small in `n`. -/
theorem theorem_serpar :
    ∃ (B : ℕ) (C_ve : ℝ), 0 < C_ve ∧
      (∀ (n : ℕ), 5 ≤ n →
        IsSeriesParallel (boundedBandwidthSPGraph n) ∧
        HasBandwidthLe (boundedBandwidthSPGraph n) B ∧
        ∀ (p : Fin n → ℍ), IsHyperbolicPlanarDrawing (boundedBandwidthSPGraph n) p →
          vertexEdgeResolution (boundedBandwidthSPGraph n) p ≤ C_ve / Real.sqrt n) ∧
      (∀ {c : ℝ}, 0 < c → ∃ C > 0, ∃ γ > 0, ∀ (n : ℕ), 5 ≤ n →
        ∀ (p : Fin n → ℍ), IsHyperbolicPlanarDrawing (boundedBandwidthSPGraph n) p →
          c ≤ vertexVertexResolution p →
          angularResolution (boundedBandwidthSPGraph n) p ≤ C * Real.exp (-γ * n)) := by
  obtain ⟨C_ve, hC_ve, hve⟩ := theorem_serpar_ve_res
  exact ⟨18, C_ve, hC_ve,
    fun n hn ↦ ⟨isSeriesParallel_boundedBandwidthSPGraph (by omega),
      hasBandwidthLe_boundedBandwidthSPGraph n, hve n hn⟩,
    fun hc ↦ theorem_serpar_vv_angle hc⟩

/-! ### 5. Geometric Bounds for `K_{1,1,m}` (`completeTripartiteOneOne`, Figure 4) -/

/-- For `K_{1,1,m}` (`m ≥ 3`), every hyperbolic planar drawing has vertex-edge resolution
`O(1 / √m)` (following Eppstein's proof via `⌈m / 2⌉` nested triangles on one side of edge `0-1`
and `quad_small_area_ve_res`). -/
theorem completeTripartiteOneOne_ve_res :
    ∃ C > 0, ∀ (m : ℕ), 3 ≤ m →
      ∀ (p : Fin (m + 2) → ℍ), IsHyperbolicPlanarDrawing (completeTripartiteOneOne m) p →
        vertexEdgeResolution (completeTripartiteOneOne m) p ≤ C / Real.sqrt (m + 2) := by
  refine ⟨150, by norm_num, fun m hm p hD ↦ ?_⟩
  have hE := isHyperbolicPlanarDrawing_iff_parabola.mp hD
  set ν : Fin (m + 2) → ℂ := fun v ↦ parabolaMap (p v)
  let s : Fin (m + 2) := ⟨0, by omega⟩
  let t : Fin (m + 2) := ⟨1, by omega⟩
  have hst : (completeTripartiteOneOne m).Adj s t := completeTripartiteOneOne_adj.mpr
    ⟨by intro h; have hv := congrArg Fin.val h; simp [s, t] at hv,
      Or.inl (by simp [s])⟩
  have hsv : ∀ v : Fin (m + 2), 2 ≤ v.val → (completeTripartiteOneOne m).Adj s v := fun v hv ↦
    completeTripartiteOneOne_adj.mpr
      ⟨by intro h; have := congrArg Fin.val h; simp [s] at this; omega,
        Or.inl (by simp [s])⟩
  have htv : ∀ v : Fin (m + 2), 2 ≤ v.val → (completeTripartiteOneOne m).Adj t v := fun v hv ↦
    completeTripartiteOneOne_adj.mpr
      ⟨by intro h; have := congrArg Fin.val h; simp [t] at this; omega,
        Or.inl (by simp [t])⟩
  -- Split the `m` apices `{v | 2 ≤ v.val}` into the two half-planes of line `ν s → ν t`.
  let apices : Finset (Fin (m + 2)) := Finset.univ.filter (fun v ↦ 2 ≤ v.val)
  have hap_card : apices.card = m := by
    have hcomp : Finset.univ \ apices = {s, t} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, apices, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s, t]; omega
    have hsub : apices ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    have hst_ne : s ≠ t := by intro h; have hv := congrArg Fin.val h; simp [s, t] at hv
    rw [hcomp, Finset.card_pair hst_ne, Finset.card_univ, Fintype.card_fin] at hsdiff
    omega
  let posSide := apices.filter (fun v ↦ 0 < SimpleGraph.cross2D (ν t - ν s) (ν v - ν s))
  let negSide := apices.filter (fun v ↦ SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) < 0)
  have hpart : posSide.card + negSide.card = m := by
    have hunion : posSide ∪ negSide = apices := by
      ext v
      simp only [posSide, negSide, Finset.mem_union, Finset.mem_filter, apices, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        have hcr := triangle_cross2D_ne_zero hE hst (htv v hv) (hsv v hv).symm
        rcases lt_or_gt_of_ne hcr with h | h
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl ⟨hv, h⟩
    have hdisj : Disjoint posSide negSide := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hap_card]
  -- Pick the larger side `L` (card `q ≥ (m + 1) / 2 ≥ 2`): every pair in `L` is strictly nested!
  have hex_L : ∃ L : Finset (Fin (m + 2)), (m + 1) / 2 ≤ L.card ∧
      (∀ v ∈ L, 2 ≤ v.val) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y →
        ν x ∈ openTriangle (ν s) (ν t) (ν y) ∨ ν y ∈ openTriangle (ν s) (ν t) (ν x)) := by
    by_cases hge : negSide.card ≤ posSide.card
    · refine ⟨posSide, by omega, fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2,
        fun x hx y hy hxy ↦ ?_⟩
      have hx2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      exact same_side_triangle_nest hE hst (hsv x hx2) (htv x hx2) (hsv y hy2) (htv y hy2) hxy
        (mul_pos (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    · refine ⟨negSide, by omega, fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2,
        fun x hx y hy hxy ↦ ?_⟩
      have hx2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      exact same_side_triangle_nest hE hst (hsv x hx2) (htv x hx2) (hsv y hy2) (htv y hy2) hxy
        (mul_pos_of_neg_of_neg (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  obtain ⟨L, hL_card, hL_ge2, hL_nest⟩ := hex_L
  -- Order `L` by strict nesting (Euclidean area `|cross2D (ν t - ν s) (ν v - ν s)|` strictly
  -- increases under `ν x ∈ openTriangle (ν s) (ν t) (ν y)`!).
  have hnest_area : ∀ {x y : Fin (m + 2)},
      SimpleGraph.cross2D (ν t - ν s) (ν y - ν s) ≠ 0 →
      ν x ∈ openTriangle (ν s) (ν t) (ν y) →
      |SimpleGraph.cross2D (ν t - ν s) (ν x - ν s)| <
        |SimpleGraph.cross2D (ν t - ν s) (ν y - ν s)| := by
    intro x y hcr_y hx_ot
    rcases mem_openTriangle_iff.mp hx_ot with ⟨r, u, hr, hu, hru, hcomb⟩
    have hlin : ν x - ν s = r • (ν t - ν s) + u • (ν y - ν s) := by rw [hcomb]; module
    have hcr_eq : SimpleGraph.cross2D (ν t - ν s) (ν x - ν s) =
        u * SimpleGraph.cross2D (ν t - ν s) (ν y - ν s) := by
      rw [hlin]
      simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]; ring
    rw [hcr_eq, abs_mul, abs_of_pos hu]
    have habs_pos : 0 < |SimpleGraph.cross2D (ν t - ν s) (ν y - ν s)| := abs_pos.mpr hcr_y
    nlinarith
  -- Sort `L` in strictly increasing order of `f(v) = |cross2D (ν t - ν s) (ν v - ν s)|`!
  let f : Fin (m + 2) → ℝ := fun v ↦ |SimpleGraph.cross2D (ν t - ν s) (ν v - ν s)|
  have hf_inj : Set.InjOn f L := fun x hx y hy hxy ↦ by
    by_contra hne
    have hcrx := triangle_cross2D_ne_zero hE hst (htv x (hL_ge2 x hx)) (hsv x (hL_ge2 x hx)).symm
    have hcry := triangle_cross2D_ne_zero hE hst (htv y (hL_ge2 y hy)) (hsv y (hL_ge2 y hy)).symm
    rcases hL_nest x hx y hy hne with h | h
    · exact absurd hxy (ne_of_lt (hnest_area hcry h))
    · exact absurd hxy (ne_of_gt (hnest_area hcrx h))
  -- Inductively order `L` into `ord : Fin L.card → Fin (m + 2)` with `∀ i < j, ν (ord i) ∈
  -- openTriangle s t (ord j)`!
  set q := L.card
  let imgF : Finset ℝ := L.image f
  have himg_card : imgF.card = q := Finset.card_image_of_injOn hf_inj
  let eF : Fin q ≃o imgF := (Finset.orderIsoOfFin imgF himg_card)
  let ord : Fin q → Fin (m + 2) := fun i ↦
    Classical.choose (Finset.mem_image.mp (eF i).2)
  have hord_mem : ∀ i : Fin q, ord i ∈ L := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (eF i).2)).1
  have hord_f : ∀ i : Fin q, f (ord i) = (eF i).1 := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (eF i).2)).2
  have hord_nest : ∀ {i j : Fin q}, i < j →
      ν (ord i) ∈ openTriangle (ν s) (ν t) (ν (ord j)) := by
    intro i j hij
    have hf_lt : f (ord i) < f (ord j) := by rw [hord_f, hord_f]; exact eF.strictMono hij
    have hne : ord i ≠ ord j := fun h ↦ (ne_of_lt hf_lt) (congrArg f h)
    have hcri := triangle_cross2D_ne_zero hE hst (htv (ord i) (hL_ge2 _ (hord_mem i)))
      (hsv (ord i) (hL_ge2 _ (hord_mem i))).symm
    rcases hL_nest _ (hord_mem i) _ (hord_mem j) hne with h | h
    · exact h
    · exact absurd (hnest_area hcri h) (not_lt.mpr hf_lt.le)
  have hq2 : 2 ≤ q := by omega
  let aOut := ord ⟨q - 1, by omega⟩
  have hnc_out : NonCollinearH (p s) (p t) (p aOut) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr (triangle_cross2D_ne_zero hE hst
      (htv aOut (hL_ge2 _ (hord_mem _))) (hsv aOut (hL_ge2 _ (hord_mem _))).symm)
  by_cases hm400 : m ≤ 400
  · -- Small `m ≤ 400`: `ord 0 ∈ openTriangle (ν s) (ν t) (ν aOut)` gives `ve_res ≤ 5`.
    have h0_ot := hord_nest (i := ⟨0, by omega⟩) (j :=
      ⟨q - 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
    have h0_tri : p (ord ⟨0, by omega⟩) ∈ triangle (p s) (p t) (p aOut) := by
      have h1 : parabolaMap (p (ord ⟨0,
        by omega⟩)) ∈ parabolaMap '' triangle (p s) (p t) (p aOut) := by
        rw [parabolaMap_image_triangle hnc_out]; exact openTriangle_subset_convexHull _ _ _ h0_ot
      rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
    obtain ⟨I, rI, hinc, _⟩ := lemma_inradius hnc_out
    have hclose := exists_two_sides_exp_close_of_mem_triangle hnc_out hinc h0_tri
    have hne_0a : ord ⟨0, by omega⟩ ≠ aOut := fun h ↦ by
      have := hord_f ⟨0, by omega⟩; have := hord_f ⟨q - 1, by omega⟩
      have hlt : (eF ⟨0, by omega⟩).1 < (eF ⟨q - 1, by omega⟩).1 :=
        eF.strictMono (Fin.mk_lt_mk.mpr (by omega))
      rw [h] at *; linarith
    have h0s : ord ⟨0, by omega⟩ ≠ s := by
      intro h; have := hL_ge2 _ (hord_mem ⟨0, by omega⟩); rw [h] at this; simp [s] at this
    have h0t : ord ⟨0, by omega⟩ ≠ t := by
      intro h; have := hL_ge2 _ (hord_mem ⟨0, by omega⟩); rw [h] at this; simp [t] at this
    have hle5 : vertexEdgeResolution (completeTripartiteOneOne m) p ≤ 5 := by
      have hexp : 5 * Real.exp (-dist (p (ord ⟨0, by omega⟩)) I) ≤ 5 := by
        have : Real.exp (-dist (p (ord ⟨0, by omega⟩)) I) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)
        linarith
      rcases hclose with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p) hst h0s h0t).trans
          (h1.trans hexp)
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (htv aOut (hL_ge2 _ (hord_mem _))) h0t hne_0a).trans (h1.trans hexp)
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (hsv aOut (hL_ge2 _ (hord_mem _))).symm hne_0a h0s).trans (h1.trans hexp)
    have hsqrt_le : Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ 30 := by
      calc Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ Real.sqrt (30 ^ 2) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (show m + 2 ≤ 900 by omega))
        _ = 30 := Real.sqrt_sq (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m + 2))
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [← hcast]
    exact hle5.trans ((le_div_iff₀ hsqrt_pos).mpr (by nlinarith [hsqrt_le]))
  · -- Large `m ≥ 401` (`q ≥ 201`): for each `i : Fin (q - 1)`, the nested triangles
    -- `T_i = (s, t, ord i) ⊂ T_{i+1} = (s, t, ord (i+1))` bound a non-convex quadrilateral
    -- `s - ord (i+1) - t - ord i` split by diagonal `ord i - ord (i+1)` into TWO non-collinear
    -- triangles `△ (s, ord i, ord (i+1))` and `△ (t, ord i, ord (i+1))` whose `openTriangle`
    -- interiors are pairwise disjoint across ALL `i ∈ Fin (q - 1)` AND disjoint from `T_i`!
    push Not at hm400
    have hq201 : 201 ≤ q := by omega
    -- Each nested shell `T_{i+1} \ T_i` splits along `ord i - ord (i+1)` into two disjoint
    -- non-collinear open triangles `△(s, ord i, ord (i+1))` and `△(t, ord i, ord (i+1))`.
    have hshell_props : ∀ i : Fin (q - 1),
        let u := ord ⟨i.val, by omega⟩
        let v := ord ⟨i.val + 1, by omega⟩
        NonCollinearH (p s) (p u) (p v) ∧
        NonCollinearH (p t) (p u) (p v) ∧
        (openTriangle (ν s) (ν u) (ν v) ⊆
          openTriangle (ν s) (ν t) (ν v) \ convexHull ℝ ({ν s, ν t, ν u} : Set ℂ)) ∧
        (openTriangle (ν t) (ν u) (ν v) ⊆
          openTriangle (ν s) (ν t) (ν v) \ convexHull ℝ ({ν s, ν t, ν u} : Set ℂ)) ∧
        Disjoint (openTriangle (ν s) (ν u) (ν v)) (openTriangle (ν t) (ν u) (ν v)) := by
      intro i
      set u := ord ⟨i.val, by omega⟩
      set v := ord ⟨i.val + 1, by omega⟩
      have hu_ot : ν u ∈ openTriangle (ν s) (ν t) (ν v) :=
        hord_nest (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩)
          (Fin.mk_lt_mk.mpr (by omega))
      rcases mem_openTriangle_iff.mp hu_ot with ⟨β, γ, hβ, hγ, hβγ, hu_eq⟩
      set α : ℝ := 1 - β - γ
      have hα_def : α = 1 - β - γ := rfl
      have hα : 0 < α := by linarith
      have hcr_v := triangle_cross2D_ne_zero hE hst (htv v (hL_ge2 _ (hord_mem _)))
        (hsv v (hL_ge2 _ (hord_mem _))).symm
      have hcr_su : SimpleGraph.cross2D (ν u - ν s) (ν v - ν s) =
          β * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
        have hlin : ν u - ν s = β • (ν t - ν s) + γ • (ν v - ν s) := by
          rw [hu_eq, hα_def]; module
        rw [hlin]
        simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
          Complex.smul_im, smul_eq_mul]; ring
      have hcr_tu : SimpleGraph.cross2D (ν u - ν t) (ν v - ν t) =
          -α * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
        have hlin1 : ν u - ν t = α • (ν s - ν t) + γ • (ν v - ν t) := by
          rw [hu_eq, hα_def]; module
        rw [hlin1]
        simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
      have hnc_su : NonCollinearH (p s) (p u) (p v) :=
        nonCollinearH_iff_cross2D_ne_zero.mpr (by rw [hcr_su]; exact mul_ne_zero hβ.ne' hcr_v)
      have hnc_tu : NonCollinearH (p t) (p u) (p v) :=
        nonCollinearH_iff_cross2D_ne_zero.mpr
          (by rw [hcr_tu]; exact mul_ne_zero (neg_ne_zero.mpr hα.ne') hcr_v)
      refine ⟨hnc_su, hnc_tu, ?_, ?_, ?_⟩
      · intro z hz
        rcases mem_openTriangle_iff.mp hz with ⟨b, c, hb, hc, hbc, rfl⟩
        refine ⟨mem_openTriangle_iff.mpr
          ⟨b * β, b * γ + c, by positivity, by positivity, by nlinarith, ?_⟩, ?_⟩
        · rw [hu_eq, hα_def]; module
        · intro hz_cv; rw [mem_convexHull_triple_iff] at hz_cv
          rcases hz_cv with ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hxsum, hxcomb⟩
          -- Take `cross2D (ν u - ν s) (z - ν s)`:
          -- opposite signs since `x₂ ≥ 0, γ > 0, c > 0, β > 0`.
          have hlhs : (1 - b - c) • ν s + b • ν u + c • ν v - ν s =
              b • (ν u - ν s) + c • (ν v - ν s) := by module
          have hrhs : x₁ • ν s + x₂ • ν t + x₃ • ν u - ν s =
              x₂ • (ν t - ν s) + x₃ • (ν u - ν s) := by
            calc x₁ • ν s + x₂ • ν t + x₃ • ν u - ν s
                = x₁ • ν s + x₂ • ν t + x₃ • ν u - (x₁ + x₂ + x₃) • ν s := by rw [hxsum, one_smul]
              _ = x₂ • (ν t - ν s) + x₃ • (ν u - ν s) := by module
          have heq_sub : b • (ν u - ν s) + c • (ν v - ν s) =
              x₂ • (ν t - ν s) + x₃ • (ν u - ν s) := by rw [← hlhs, ← hrhs, hxcomb]
          have hcr_eq := congrArg (SimpleGraph.cross2D (ν u - ν s)) heq_sub
          have hL : SimpleGraph.cross2D (ν u - ν s) (b • (ν u - ν s) + c • (ν v - ν s)) =
              c * β * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
            have : SimpleGraph.cross2D (ν u - ν s) (b • (ν u - ν s) + c • (ν v - ν s)) =
                c * SimpleGraph.cross2D (ν u - ν s) (ν v - ν s) := by
              simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
                Complex.smul_im, smul_eq_mul]; ring
            rw [this, hcr_su]; ring
          have hR : SimpleGraph.cross2D (ν u - ν s) (x₂ • (ν t - ν s) + x₃ • (ν u - ν s)) =
              -(x₂ * γ) * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
            have hu_s : ν u - ν s = β • (ν t - ν s) + γ • (ν v - ν s) := by
              rw [hu_eq, hα_def]; module
            rw [hu_s]
            simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
              Complex.smul_im, smul_eq_mul]; ring
          rw [hL, hR] at hcr_eq
          have : c * β = -(x₂ * γ) := mul_right_cancel₀ hcr_v hcr_eq
          nlinarith
      · intro z hz
        rcases mem_openTriangle_iff.mp hz with ⟨b, c, hb, hc, hbc, rfl⟩
        refine ⟨mem_openTriangle_iff.mpr
          ⟨(1 - b - c) + b * β, b * γ + c, by nlinarith, by positivity, by nlinarith, ?_⟩, ?_⟩
        · rw [hu_eq, hα_def]; module
        · intro hz_cv; rw [mem_convexHull_triple_iff] at hz_cv
          rcases hz_cv with ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hxsum, hxcomb⟩
          have hlhs : (1 - b - c) • ν t + b • ν u + c • ν v - ν t =
              b • (ν u - ν t) + c • (ν v - ν t) := by module
          have hrhs : x₁ • ν s + x₂ • ν t + x₃ • ν u - ν t =
              x₁ • (ν s - ν t) + x₃ • (ν u - ν t) := by
            calc x₁ • ν s + x₂ • ν t + x₃ • ν u - ν t
                = x₁ • ν s + x₂ • ν t + x₃ • ν u - (x₁ + x₂ + x₃) • ν t := by rw [hxsum, one_smul]
              _ = x₁ • (ν s - ν t) + x₃ • (ν u - ν t) := by module
          have heq_sub : b • (ν u - ν t) + c • (ν v - ν t) =
              x₁ • (ν s - ν t) + x₃ • (ν u - ν t) := by rw [← hlhs, ← hrhs, hxcomb]
          have hcr_eq := congrArg (SimpleGraph.cross2D (ν u - ν t)) heq_sub
          have hL : SimpleGraph.cross2D (ν u - ν t) (b • (ν u - ν t) + c • (ν v - ν t)) =
              -(c * α) * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
            have : SimpleGraph.cross2D (ν u - ν t) (b • (ν u - ν t) + c • (ν v - ν t)) =
                c * SimpleGraph.cross2D (ν u - ν t) (ν v - ν t) := by
              simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
                Complex.smul_im, smul_eq_mul]; ring
            rw [this, hcr_tu]; ring
          have hR : SimpleGraph.cross2D (ν u - ν t) (x₁ • (ν s - ν t) + x₃ • (ν u - ν t)) =
              (x₁ * γ) * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
            have hu_t : ν u - ν t = α • (ν s - ν t) + γ • (ν v - ν t) := by
              rw [hu_eq, hα_def]; module
            rw [hu_t]
            simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
          rw [hL, hR] at hcr_eq
          have : -(c * α) = x₁ * γ := mul_right_cancel₀ hcr_v hcr_eq
          nlinarith
      · rw [Set.disjoint_left]
        intro z hz1' hz2'
        rcases mem_openTriangle_iff.mp hz1' with ⟨b1, c1, hb1, hc1, hbc1, hz1⟩
        rcases mem_openTriangle_iff.mp hz2' with ⟨b2, c2, hb2, hc2, hbc2, hz2⟩
        -- Take `cross2D (ν v - ν u) (z - ν u)`!
        have hl1 : z - ν u = (1 - b1 - c1) • (ν s - ν u) + c1 • (ν v - ν u) := by rw [hz1]; module
        have hl2 : z - ν u = (1 - b2 - c2) • (ν t - ν u) + c2 • (ν v - ν u) := by rw [hz2]; module
        have hcr1 : SimpleGraph.cross2D (ν v - ν u) (z - ν u) =
            (1 - b1 - c1) * β * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
          rw [hl1, hu_eq, hα_def]
          simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
        have hcr2 : SimpleGraph.cross2D (ν v - ν u) (z - ν u) =
            -((1 - b2 - c2) * α) * SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) := by
          rw [hl2, hu_eq, hα_def]
          simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
        have heq := hcr1.symm.trans hcr2
        have : (1 - b1 - c1) * β = -((1 - b2 - c2) * α) := mul_right_cancel₀ hcr_v heq
        nlinarith
    -- Helper: `i < j` implies `openTriangle T_i ⊆ convexHull T_j` (and in fact `openTriangle T_j`
    -- contains `openTriangle T_i`!).
    have htri_mono : ∀ {a b : Fin q}, a ≤ b →
        openTriangle (ν s) (ν t) (ν (ord a)) ⊆
          convexHull ℝ ({ν s, ν t, ν (ord b)} : Set ℂ) := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact openTriangle_subset_convexHull _ _ _
      · refine (openTriangle_subset_convexHull _ _ _).trans
          (convexHull_min ?_ (convex_convexHull ℝ _))
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact openTriangle_subset_convexHull _ _ _ (hord_nest hlt)
    -- Index the `2 * (q - 1)` pairwise disjoint triangles by `Fin (2 * (q - 1))`!
    let T : Fin (2 * (q - 1)) → ℍ × ℍ × ℍ := fun idx ↦
      let i : Fin (q - 1) := ⟨idx.val / 2, by omega⟩
      if idx.val % 2 = 0 then (p s, p (ord ⟨i.val, by omega⟩), p (ord ⟨i.val + 1, by omega⟩))
      else (p t, p (ord ⟨i.val, by omega⟩), p (ord ⟨i.val + 1, by omega⟩))
    have hT_nc : ∀ idx, NonCollinearH (T idx).1 (T idx).2.1 (T idx).2.2 := fun idx ↦ by
      dsimp only [T]; split_ifs
      · exact (hshell_props ⟨idx.val / 2, by omega⟩).1
      · exact (hshell_props ⟨idx.val / 2, by omega⟩).2.1
    have hT_sub : ∀ idx, openTriangle (parabolaMap (T idx).1) (parabolaMap (T idx).2.1)
        (parabolaMap (T idx).2.2) ⊆ convexHull ℝ ({ν s, ν t, ν aOut} : Set ℂ) := fun idx ↦ by
      dsimp only [T]; split_ifs
      · exact ((hshell_props ⟨idx.val / 2, by omega⟩).2.2.1.trans Set.sdiff_subset).trans
          (htri_mono (a := ⟨idx.val / 2 + 1, by omega⟩) (b := ⟨q - 1, by omega⟩)
            (Fin.mk_le_mk.mpr (by omega)))
      · exact ((hshell_props ⟨idx.val / 2, by omega⟩).2.2.2.1.trans Set.sdiff_subset).trans
          (htri_mono (a := ⟨idx.val / 2 + 1, by omega⟩) (b := ⟨q - 1, by omega⟩)
            (Fin.mk_le_mk.mpr (by omega)))
    have hT_disj : ∀ idx₁ idx₂ : Fin (2 * (q - 1)), idx₁ ≠ idx₂ →
        Disjoint
          (openTriangle (parabolaMap (T idx₁).1) (parabolaMap (T idx₁).2.1)
            (parabolaMap (T idx₁).2.2))
          (openTriangle (parabolaMap (T idx₂).1) (parabolaMap (T idx₂).2.1)
            (parabolaMap (T idx₂).2.2)) := by
      intro idx₁ idx₂ hne
      set i₁ : Fin (q - 1) := ⟨idx₁.val / 2, by omega⟩
      set i₂ : Fin (q - 1) := ⟨idx₂.val / 2, by omega⟩
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · -- `i₁ < i₂`: `T idx₁ ⊆ convexHull T_{i₂}`, while `T idx₂` avoids `convexHull T_{i₂}`.
        have hsub1 : openTriangle (parabolaMap (T idx₁).1) (parabolaMap (T idx₁).2.1)
            (parabolaMap (T idx₁).2.2) ⊆ convexHull ℝ ({ν s, ν t, ν (ord ⟨i₂.val,
              by omega⟩)} : Set ℂ) := by
          dsimp only [T]; split_ifs
          · exact ((hshell_props i₁).2.2.1.trans Set.sdiff_subset).trans
              (htri_mono (a := ⟨i₁.val + 1, by omega⟩) (b := ⟨i₂.val, by omega⟩)
                (Fin.mk_le_mk.mpr (by omega)))
          · exact ((hshell_props i₁).2.2.2.1.trans Set.sdiff_subset).trans
              (htri_mono (a := ⟨i₁.val + 1, by omega⟩) (b := ⟨i₂.val, by omega⟩)
                (Fin.mk_le_mk.mpr (by omega)))
        have hsub2 : openTriangle (parabolaMap (T idx₂).1) (parabolaMap (T idx₂).2.1)
            (parabolaMap (T idx₂).2.2) ⊆ (convexHull ℝ ({ν s, ν t, ν (ord ⟨i₂.val,
              by omega⟩)} : Set ℂ))ᶜ := by
          intro z hz
          dsimp only [T] at hz; split_ifs at hz
          · exact ((hshell_props i₂).2.2.1 hz).2
          · exact ((hshell_props i₂).2.2.2.1 hz).2
        exact Set.disjoint_left.mpr fun z h1 h2 ↦ hsub2 h2 (hsub1 h1)
      · have hdiv_eq : idx₁.val / 2 = idx₂.val / 2 := heq
        have hmod : idx₁.val % 2 ≠ idx₂.val % 2 := fun hm ↦ hne (Fin.ext (by omega))
        dsimp only [T]
        split_ifs with m1 m2
        · omega
        · have h := (hshell_props i₁).2.2.2.2
          simpa only [i₁, hdiv_eq] using h
        · have h := (hshell_props i₁).2.2.2.2.symm
          simpa only [i₁, hdiv_eq] using h
        · omega
      · have hsub2 : openTriangle (parabolaMap (T idx₂).1) (parabolaMap (T idx₂).2.1)
            (parabolaMap (T idx₂).2.2) ⊆ convexHull ℝ ({ν s, ν t, ν (ord ⟨i₁.val,
              by omega⟩)} : Set ℂ) := by
          dsimp only [T]; split_ifs
          · exact ((hshell_props i₂).2.2.1.trans Set.sdiff_subset).trans
              (htri_mono (a := ⟨i₂.val + 1, by omega⟩) (b := ⟨i₁.val, by omega⟩)
                (Fin.mk_le_mk.mpr (by omega)))
          · exact ((hshell_props i₂).2.2.2.1.trans Set.sdiff_subset).trans
              (htri_mono (a := ⟨i₂.val + 1, by omega⟩) (b := ⟨i₁.val, by omega⟩)
                (Fin.mk_le_mk.mpr (by omega)))
        have hsub1 : openTriangle (parabolaMap (T idx₁).1) (parabolaMap (T idx₁).2.1)
            (parabolaMap (T idx₁).2.2) ⊆ (convexHull ℝ ({ν s, ν t, ν (ord ⟨i₁.val,
              by omega⟩)} : Set ℂ))ᶜ := by
          intro z hz
          dsimp only [T] at hz; split_ifs at hz
          · exact ((hshell_props i₁).2.2.1 hz).2
          · exact ((hshell_props i₁).2.2.2.1 hz).2
        exact Set.disjoint_left.mpr fun z h1 h2 ↦ hsub1 h1 (hsub2 h2)
    -- Sum of areas of all `q - 1` quadrilateral pairs `< π`, so some pair `i` has BOTH triangle
    -- areas `≤ π / (q - 1) < 1 / 32`! Apply `quad_small_area_ve_res`!
    have hsum_le := sum_volume_triangles_le_of_pairwise_disjoint hnc_out hT_nc hT_sub hT_disj
    have hvol_lt : (volume (triangle (p s) (p t) (p aOut))).toReal < Real.pi :=
      lemma_max_triangle_area_lt hnc_out
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hex_pair : ∃ i : Fin (q - 1),
        (volume (triangle (p s) (p (ord ⟨i.val, by omega⟩)) (p (ord ⟨i.val +
          1, by omega⟩)))).toReal +
        (volume (triangle (p t) (p (ord ⟨i.val, by omega⟩)) (p (ord ⟨i.val +
          1, by omega⟩)))).toReal <
          Real.pi / ((q - 1 : ℕ) : ℝ) := by
      by_contra hnone; push Not at hnone
      have hsum_eq : ∑ idx : Fin (2 * (q -
        1)), (volume (triangle (T idx).1 (T idx).2.1 (T idx).2.2)).toReal =
          ∑ i : Fin (q - 1),
            ((volume (triangle (p s) (p (ord ⟨i.val, by omega⟩)) (p (ord ⟨i.val +
              1, by omega⟩)))).toReal +
             (volume (triangle (p t) (p (ord ⟨i.val, by omega⟩)) (p (ord ⟨i.val +
               1, by omega⟩)))).toReal) := by
        let e2 : Fin (q - 1) × Fin 2 ≃ Fin (2 * (q - 1)) :=
          { toFun := fun ⟨i, b⟩ ↦ ⟨2 * i.val + b.val, by have := i.isLt; have := b.isLt; omega⟩
            invFun := fun idx ↦ (⟨idx.val / 2, by omega⟩, ⟨idx.val % 2, by omega⟩)
            left_inv := fun ⟨i, b⟩ ↦ by
              apply Prod.ext <;> (ext; dsimp; have := b.isLt; omega)
            right_inv := fun idx ↦ by ext; dsimp; omega }
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        have h0 : (T (e2 (i, 0))) =
          (p s, p (ord ⟨i.val, by omega⟩), p (ord ⟨i.val + 1, by omega⟩)) := by
          dsimp [T, e2]; have : (2 * i.val) % 2 = 0 := by omega
          have hdiv : (2 * i.val) / 2 = i.val := by omega
          simp [this, hdiv]
        have h1 : (T (e2 (i, 1))) =
          (p t, p (ord ⟨i.val, by omega⟩), p (ord ⟨i.val + 1, by omega⟩)) := by
          dsimp [T, e2]
          have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
          simp [hdiv]
        rw [h0, h1]
      have hge : Real.pi ≤ ∑ idx : Fin (2 * (q - 1)),
          (volume (triangle (T idx).1 (T idx).2.1 (T idx).2.2)).toReal := by
        rw [hsum_eq]
        calc Real.pi = ∑ _i : Fin (q - 1), (Real.pi / ((q - 1 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel₀ _ hq1_pos.ne']
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hnone i
      linarith
    obtain ⟨i, hi_sum⟩ := hex_pair
    set u := ord ⟨i.val, by omega⟩
    set v := ord ⟨i.val + 1, by omega⟩
    set ε : ℝ := Real.pi / ((q - 1 : ℕ) : ℝ)
    have hε_pos : 0 < ε := div_pos Real.pi_pos hq1_pos
    have hε_lt : ε < 1 / 32 := by
      rw [div_lt_iff₀ hq1_pos]
      have hq1_ge : (200 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 200 ≤ q - 1)
      linarith [Real.pi_lt_d2]
    have ha1 : (volume (triangle (p u) (p s) (p v))).toReal ≤ ε := by
      rw [triangle_swap_left]
      linarith [ENNReal.toReal_nonneg (a := volume (triangle (p t) (p u) (p v)))]
    have ha2 : (volume (triangle (p u) (p v) (p t))).toReal ≤ ε := by
      rw [triangle_rotate]
      linarith [ENNReal.toReal_nonneg (a := volume (triangle (p s) (p u) (p v)))]
    have hnc1 : NonCollinearH (p u) (p s) (p v) := (hshell_props i).1.swap_left
    have hnc2 : NonCollinearH (p u) (p v) (p t) := (hshell_props i).2.1.rotate
    have hquad := quad_small_area_ve_res hnc1 hnc2 hε_pos hε_lt ha1 ha2
    have hu2 : 2 ≤ u.val := hL_ge2 u (hord_mem ⟨i.val, by omega⟩)
    have hv2 : 2 ≤ v.val := hL_ge2 v (hord_mem ⟨i.val + 1, by omega⟩)
    have hus : u ≠ s := fun h ↦ by have : u.val = 0 := congrArg Fin.val h; omega
    have hut : u ≠ t := fun h ↦ by have : u.val = 1 := congrArg Fin.val h; omega
    have hvs : v ≠ s := fun h ↦ by have : v.val = 0 := congrArg Fin.val h; omega
    have hvt : v ≠ t := fun h ↦ by have : v.val = 1 := congrArg Fin.val h; omega
    have huv : u ≠ v := fun h ↦ by
      have hlt : (eF ⟨i.val, by omega⟩).1 < (eF ⟨i.val + 1, by omega⟩).1 :=
        eF.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h1 := hord_f ⟨i.val, by omega⟩; have h2 := hord_f ⟨i.val + 1, by omega⟩
      dsimp only [u, v] at h; rw [h] at h1; linarith
    have hve_le_q : vertexEdgeResolution (completeTripartiteOneOne m) p ≤
        2 * Real.sqrt (32 * ε) := by
      rcases hquad with h | h | h | h | h | h
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (hsv v hv2) hus huv).trans h
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (hsv u hu2).symm huv.symm hvs).trans h
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (htv v hv2).symm huv hut).trans h
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (htv u hu2) hvt huv.symm).trans h
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (htv u hu2) hst.ne hus.symm).trans h
      · exact (vertexEdgeResolution_le (G := completeTripartiteOneOne m) (f := p)
          (htv v hv2).symm hvs.symm hst.ne).trans h
    have hsqrt_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m + 2))
    have hmq : ((m + 2 : ℕ) : ℝ) ≤ 3 * ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 2 ≤ 3 * (q - 1) by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [← hcast]
    calc vertexEdgeResolution (completeTripartiteOneOne m) p
        ≤ 2 * Real.sqrt (32 * ε) := hve_le_q
      _ ≤ 150 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hsqrt_pos, mul_assoc, ← Real.sqrt_mul (by positivity)]
          have h75 : Real.sqrt (32 * ε * ((m + 2 : ℕ) : ℝ)) ≤ 75 := by
            calc Real.sqrt (32 * ε * ((m + 2 : ℕ) : ℝ))
                ≤ Real.sqrt (75 ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  have hdiv : ((m + 2 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 3 :=
                    (div_le_iff₀ hq1_pos).mpr hmq
                  have hrew : 32 * ε * ((m + 2 : ℕ) : ℝ) =
                      32 * Real.pi * (((m + 2 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
                    dsimp [ε]; ring
                  rw [hrew]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
              _ = 75 := Real.sqrt_sq (by norm_num)
          linarith

/-- For `K_{1,1,m}` (`m ≥ 3`), every hyperbolic planar drawing with vertex-vertex resolution `≥ c`
has exponentially small angular resolution. -/
theorem completeTripartiteOneOne_vv_angle {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ γ > 0, ∀ (m : ℕ), 3 ≤ m →
      ∀ (p : Fin (m + 2) → ℍ), IsHyperbolicPlanarDrawing (completeTripartiteOneOne m) p →
        c ≤ vertexVertexResolution p →
        angularResolution (completeTripartiteOneOne m) p ≤ C * Real.exp (-γ * (m + 2)) := by
  obtain ⟨C₀, hC₀_pos, γ₀, hγ₀_pos, htri_ang⟩ := angle_le_exp_of_triangle_enclosing_points hc
  let γ : ℝ := γ₀ / 3
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let C : ℝ := C₀ * Real.exp (2 * γ₀)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, γ, hγ_pos, fun m hm p hD hvv ↦ ?_⟩
  have hE := isHyperbolicPlanarDrawing_iff_parabola.mp hD
  set ν : Fin (m + 2) → ℂ := fun v ↦ parabolaMap (p v)
  let s : Fin (m + 2) := ⟨0, by omega⟩
  let t : Fin (m + 2) := ⟨1, by omega⟩
  have hst : (completeTripartiteOneOne m).Adj s t := completeTripartiteOneOne_adj.mpr
    ⟨by intro h; have hv := congrArg Fin.val h; simp [s, t] at hv,
      Or.inl (by simp [s])⟩
  have hsv : ∀ v : Fin (m + 2), 2 ≤ v.val → (completeTripartiteOneOne m).Adj s v := fun v hv ↦
    completeTripartiteOneOne_adj.mpr
      ⟨by intro h; have := congrArg Fin.val h; simp [s] at this; omega,
        Or.inl (by simp [s])⟩
  have htv : ∀ v : Fin (m + 2), 2 ≤ v.val → (completeTripartiteOneOne m).Adj t v := fun v hv ↦
    completeTripartiteOneOne_adj.mpr
      ⟨by intro h; have := congrArg Fin.val h; simp [t] at this; omega,
        Or.inl (by simp [t])⟩
  let apices : Finset (Fin (m + 2)) := Finset.univ.filter (fun v ↦ 2 ≤ v.val)
  have hap_card : apices.card = m := by
    have hcomp : Finset.univ \ apices = {s, t} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, apices, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s, t]; omega
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ apices)
    have hst_ne : s ≠ t := by intro h; have hv := congrArg Fin.val h; simp [s, t] at hv
    rw [hcomp, Finset.card_pair hst_ne, Finset.card_univ, Fintype.card_fin] at hsdiff
    omega
  let posSide := apices.filter (fun v ↦ 0 < SimpleGraph.cross2D (ν t - ν s) (ν v - ν s))
  let negSide := apices.filter (fun v ↦ SimpleGraph.cross2D (ν t - ν s) (ν v - ν s) < 0)
  have hpart : posSide.card + negSide.card = m := by
    have hunion : posSide ∪ negSide = apices := by
      ext v; simp only [posSide, negSide, Finset.mem_union, Finset.mem_filter, apices,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        rcases lt_or_gt_of_ne (triangle_cross2D_ne_zero hE hst (htv v hv) (hsv v hv).symm)
          with h | h
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl ⟨hv, h⟩
    have hdisj : Disjoint posSide negSide := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hap_card]
  have hex_L : ∃ L : Finset (Fin (m + 2)), (m + 1) / 2 ≤ L.card ∧
      (∀ v ∈ L, 2 ≤ v.val) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y →
        ν x ∈ openTriangle (ν s) (ν t) (ν y) ∨ ν y ∈ openTriangle (ν s) (ν t) (ν x)) := by
    by_cases hge : negSide.card ≤ posSide.card
    · refine ⟨posSide, by omega, fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2,
        fun x hx y hy hxy ↦ ?_⟩
      have hx2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      exact same_side_triangle_nest hE hst (hsv x hx2) (htv x hx2) (hsv y hy2) (htv y hy2) hxy
        (mul_pos (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    · refine ⟨negSide, by omega, fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2,
        fun x hx y hy hxy ↦ ?_⟩
      have hx2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      exact same_side_triangle_nest hE hst (hsv x hx2) (htv x hx2) (hsv y hy2) (htv y hy2) hxy
        (mul_pos_of_neg_of_neg (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  obtain ⟨L, hL_card, hL_ge2, hL_nest⟩ := hex_L
  let f : Fin (m + 2) → ℝ := fun v ↦ |SimpleGraph.cross2D (ν t - ν s) (ν v - ν s)|
  obtain ⟨aOut, haOut_L, haOut_max⟩ := L.exists_max_image f (Finset.card_pos.mp (by omega))
  have hnc_out : NonCollinearH (p s) (p t) (p aOut) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr (triangle_cross2D_ne_zero hE hst
      (htv aOut (hL_ge2 _ haOut_L)) (hsv aOut (hL_ge2 _ haOut_L)).symm)
  have hL_in : ∀ x ∈ L, p x ∈ triangle (p s) (p t) (p aOut) := by
    intro x hx
    by_cases hxa : x = aOut
    · subst hxa
      have h1 : parabolaMap (p x) ∈ parabolaMap '' triangle (p s) (p t) (p x) := by
        rw [parabolaMap_image_triangle hnc_out]; exact subset_convexHull ℝ _ (by simp)
      rcases h1 with ⟨w, hw, heq⟩; exact (parabolaMap_injective heq) ▸ hw
    · have hot : ν x ∈ openTriangle (ν s) (ν t) (ν aOut) := by
        rcases hL_nest x hx aOut haOut_L hxa with h | h
        · exact h
        · exfalso
          rcases mem_openTriangle_iff.mp h with ⟨r, u, hr, hu, hru, hcomb⟩
          have hlin : ν aOut - ν s = r • (ν t - ν s) + u • (ν x - ν s) := by rw [hcomb]; module
          have hcr_eq : SimpleGraph.cross2D (ν t - ν s) (ν aOut - ν s) =
              u * SimpleGraph.cross2D (ν t - ν s) (ν x - ν s) := by
            rw [hlin]; simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im,
              Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
          have hcr_x := triangle_cross2D_ne_zero hE hst (htv x (hL_ge2 _ hx))
            (hsv x (hL_ge2 _ hx)).symm
          have hle := haOut_max x hx
          dsimp only [f] at hle
          rw [hcr_eq, abs_mul, abs_of_pos hu] at hle
          have : 0 < |SimpleGraph.cross2D (ν t - ν s) (ν x - ν s)| := abs_pos.mpr hcr_x
          nlinarith
      have h1 : parabolaMap (p x) ∈ parabolaMap '' triangle (p s) (p t) (p aOut) := by
        rw [parabolaMap_image_triangle hnc_out]; exact openTriangle_subset_convexHull _ _ _ hot
      rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
  classical
  let S : Finset ℍ := L.image p
  have hS_card : S.card = L.card := Finset.card_image_of_injective _ hD.injective
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_mem : ∀ z ∈ S, z ∈ triangle (p s) (p t) (p aOut) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hL_in x hx
  have hS_sep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → c ≤ dist z₁ z₂ := by
    intro z₁ h1 z₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, rfl⟩
    exact hvv.trans (vertexVertexResolution_le (f := p) (u := u) (v :=
      v) fun h ↦ hne (congrArg p h))
  have hmin := htri_ang hnc_out S hS_ne hS_mem hS_sep
  rw [hS_card] at hmin
  have hang_le : angularResolution (completeTripartiteOneOne m) p ≤
      min (interiorAngle (p s) (p t) (p aOut))
        (min (interiorAngle (p t) (p aOut) (p s)) (interiorAngle (p aOut) (p s) (p t))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact angularResolution_le (G := completeTripartiteOneOne m) (f := p)
        hst (hsv aOut (hL_ge2 _ haOut_L)) (htv aOut (hL_ge2 _ haOut_L)).ne
    · exact angularResolution_le (G := completeTripartiteOneOne m) (f := p)
        (htv aOut (hL_ge2 _ haOut_L)) hst.symm (hsv aOut (hL_ge2 _ haOut_L)).ne.symm
    · exact angularResolution_le (G := completeTripartiteOneOne m) (f := p)
        (hsv aOut (hL_ge2 _ haOut_L)).symm (htv aOut (hL_ge2 _ haOut_L)).symm hst.ne
  have harg : -γ₀ * (L.card : ℝ) ≤ 2 * γ₀ + -γ * ((m + 2 : ℕ) : ℝ) := by
    have hL_ge : ((m + 2 : ℕ) : ℝ) / 3 - 2 ≤ (L.card : ℝ) := by
      have h1 : m + 2 ≤ 3 * L.card + 6 := by omega
      have h1' : ((m + 2 : ℕ) : ℝ) ≤ 3 * (L.card : ℝ) + 6 := by exact_mod_cast h1
      linarith
    dsimp [γ]; nlinarith
  have hexp_le : C₀ * Real.exp (-γ₀ * (L.card : ℝ)) ≤ C * Real.exp (-γ * ((m : ℝ) + 2)) := by
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [← hcast]
    calc C₀ * Real.exp (-γ₀ * (L.card : ℝ))
        ≤ C₀ * Real.exp (2 * γ₀ + -γ * ((m + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC₀_pos.le
      _ = C * Real.exp (-γ * ((m + 2 : ℕ) : ℝ)) := by dsimp [C]; rw [Real.exp_add]; ring
  exact hang_le.trans (hmin.trans hexp_le)

end

end Papers.arxiv_2108_07441
