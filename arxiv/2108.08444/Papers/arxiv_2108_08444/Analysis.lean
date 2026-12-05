module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08444.LowerBounds
public import Papers.arxiv_2108_08444.Phase1Cost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4: Phase 2 Cost Analysis and `1 + 24 / n` Approximation Guarantee for `TTP(2)`

This module completes the traveling-distance analysis (`main.tex:628-693`) of
`imahoriSchedule m hm r` for `n = 4m + 2` teams and derives the headline `1 + 24 / n`
approximation theorem for all `m ≥ 7` (`n ≥ 30`):

* **Phase 2 surplus bounds (`main.tex:628-666`)**:
  - `T₁` surplus is at most `14 * ∑_{p < B} d(2p, 2p + 1) + 16 * evenSubcycleCost d B _`
    (`eq. (5)`),
  - combined Phase 1 gray surplus and Phase 2 `T₂` surplus is at most
    `(∑_{j ≥ n - 6} s(j)) + t(n - 8) + t(n - 7) + 2 * d(n - 8, n - 7)`.
* **Headline theorem (`main.tex:674-687`)**: combining `exists_isMinPerfectMatching`, the sharp
  Star+Matching tour repair `exists_hamiltonianCycle_le_avg_star_add_matching` (in place of the
  false `length(C) ≤ d(T) + d(M)` claim refuted in `LowerBounds.lean`), `exists_good_numbering`,
  and `eq. (6)` for `n ≥ 30` yields a feasible `TTP2Schedule (4 * m + 2)` of total traveling
  distance at most `(1 + 24 / n) * (Δ + n * d(M)) ≤ (1 + 24 / n) * OPT`.

## Main results

* `Papers.arxiv_2108_08444.exists_shift_totalDist_le`: pre-relabeling cost bound for the best
  initial shift `r : Fin (2 * m - 3)`.
* `Papers.arxiv_2108_08444.eq6_bound`: arithmetic inequality (`eq. (6)`, `main.tex:674-677`).
* `Papers.arxiv_2108_08444.ttp2_approx_four_mul_add_two`: main `1 + 24 / (4m + 2)` approximation
  theorem for `TTP(2)` on `n = 4m + 2 ≥ 30` teams (`main.tex:678-687`).
* `Papers.arxiv_2108_08444.ttp2_approx_witness_thirty`: concrete non-degenerate joint
  non-vacuity witness on `n = 30` teams with strictly positive total traveling distance.
-/

public section

namespace Papers.arxiv_2108_08444

/-! ### Phase 2 surplus bounds for `T₁` and `T₂` (`main.tex:628-666`) -/

/-- Because Phase 2 is mirrored (`7` slots + venue-flipped mirror), the sum of `singleSlotCost`
across all `14` Phase 2 slots equals the sum of distances to the `7` half-schedule opponents. -/
private theorem sum_phase2_singleSlotCost {m : ℕ} (hm : 4 ≤ m)
    (d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ) (r : Fin (2 * m - 3))
    (i : Fin (4 * m + 2)) :
    ∑ s : Fin 14, singleSlotCost d (imahoriSchedule m hm r).toDRRSchedule i
        ⟨4 * (2 * m - 3) + s.val, by omega⟩ =
      ∑ s7 : Fin 7, d i (phase2Game m hm ⟨s7.val, by omega⟩ i).1 := by
  have hsplit : (∑ s : Fin 14, singleSlotCost d (imahoriSchedule m hm r).toDRRSchedule i
        ⟨4 * (2 * m - 3) + s.val, by omega⟩) =
      ∑ s7 : Fin 7,
        (singleSlotCost d (imahoriSchedule m hm r).toDRRSchedule i
          ⟨4 * (2 * m - 3) + s7.val, by omega⟩ +
         singleSlotCost d (imahoriSchedule m hm r).toDRRSchedule i
          ⟨4 * (2 * m - 3) + (7 + s7.val), by omega⟩) := by
    rw [Finset.sum_add_distrib]
    simpa [Fin.castAdd, Fin.natAdd] using Fin.sum_univ_add (a := 7) (b := 7)
      (f := fun s : Fin 14 => singleSlotCost d (imahoriSchedule m hm r).toDRRSchedule i
        ⟨4 * (2 * m - 3) + s.val, by omega⟩)
  rw [hsplit]
  refine Finset.sum_congr rfl fun s7 _ => ?_
  have h1 := imahoriSchedule_phase2 hm r ⟨s7.val, by omega⟩ i
  have h2 := imahoriSchedule_phase2 hm r ⟨7 + s7.val, by omega⟩ i
  have h1f : (imahoriSchedule m hm r).opp i ⟨4 * (2 * m - 3) + s7.val, by omega⟩ =
      (phase2Game m hm ⟨s7.val, by omega⟩ i).1 := congrArg Prod.fst h1
  have h1s : (imahoriSchedule m hm r).isHome i ⟨4 * (2 * m - 3) + s7.val, by omega⟩ =
      (phase2Game m hm ⟨s7.val, by omega⟩ i).2 := congrArg Prod.snd h1
  have h2f : (imahoriSchedule m hm r).opp i ⟨4 * (2 * m - 3) + (7 + s7.val), by omega⟩ =
      (phase2Game m hm ⟨7 + s7.val, by omega⟩ i).1 := congrArg Prod.fst h2
  have h2s : (imahoriSchedule m hm r).isHome i ⟨4 * (2 * m - 3) + (7 + s7.val), by omega⟩ =
      (phase2Game m hm ⟨7 + s7.val, by omega⟩ i).2 := congrArg Prod.snd h2
  rw [singleSlotCost_eq, singleSlotCost_eq]
  change (if (imahoriSchedule m hm r).isHome i ⟨4 * (2 * m - 3) + s7.val, by omega⟩ then 0
      else d i ((imahoriSchedule m hm r).opp i ⟨4 * (2 * m - 3) + s7.val, by omega⟩)) +
    (if (imahoriSchedule m hm r).isHome i ⟨4 * (2 * m - 3) + (7 + s7.val), by omega⟩ then 0
      else d i ((imahoriSchedule m hm r).opp i ⟨4 * (2 * m - 3) + (7 + s7.val), by omega⟩)) = _
  rw [h1f, h1s, h2f, h2s, phase2Game_mirror_fst m hm s7 i, phase2Game_mirror_snd m hm s7 i]
  cases (phase2Game m hm ⟨s7.val, by omega⟩ i).2 <;> simp

/-- Exact set of 7 Phase 2 opponents for black team `(p, c)` in `T₁`, used for the triangle
inequalities of `main.tex:635-644`. -/
private theorem sum_phase2T1_opps {m : ℕ} (hm : 4 ≤ m)
    (d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ) (p : Fin (2 * m - 3)) (c : Bool) :
    let B := 2 * m - 3
    let nxt (k : ℕ) : Fin B := ⟨(p.val + k) % B, Nat.mod_lt _ (by omega)⟩
    let prv (k : ℕ) : Fin B := ⟨(p.val + B - k) % B, Nat.mod_lt _ (by omega)⟩
    ∑ s7 : Fin 7, d (blackTeam m p c) (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p c)).1 =
      d (blackTeam m p c) (blackTeam m p (!c)) +
      d (blackTeam m p c) (blackTeam m (nxt 1) c) +
      d (blackTeam m p c) (blackTeam m (prv 1) c) +
      d (blackTeam m p c) (blackTeam m (nxt 1) (!c)) +
      d (blackTeam m p c) (blackTeam m (prv 1) (!c)) +
      d (blackTeam m p c) (blackTeam m (nxt 2) (!c)) +
      d (blackTeam m p c) (blackTeam m (prv 2) (!c)) := by
  intro B nxt prv
  have hev : ∀ s7 : Fin 7,
      (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p c)).1 =
        blackTeam m (phase2T1Half m hm s7 p c).1 (phase2T1Half m hm s7 p c).2.1 := fun s7 => by
    rw [phase2Game_black]
    have h7 : (⟨s7.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = s7 :=
      Fin.ext (Nat.mod_eq_of_lt s7.isLt)
    dsimp only
    rw [h7]
  simp_rw [hev]
  rw [Fin.sum_univ_seven]
  have h012 := ((phase2T1Half_slot012_perm hm p c).map
    (fun x => d (blackTeam m p c) (blackTeam m x.1 x.2))).sum_eq
  have h3456 := ((phase2T1Half_slot3456_perm hm p c).map
    (fun x => d (blackTeam m p c) (blackTeam m x.1 x.2))).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h012 h3456
  linarith

/-- Phase 2 `T₁` surplus bound (`eq. (5)`, `main.tex:635-651`). -/
private theorem phase2_T1_surplus_le {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (htri : ∀ u v w, d u w ≤ d u v + d v w) :
    let B := 2 * m - 3
    ∑ p : Fin B,
      ((∑ s7 : Fin 7,
          d (blackTeam m p false) (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p false)).1) +
       (∑ s7 : Fin 7,
          d (blackTeam m p true) (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p true)).1)) ≤
      14 * (∑ p : Fin B, d (blackTeam m p false) (blackTeam m p true)) +
      16 * evenSubcycleCost d B (by omega) := by
  intro B
  have hB : 5 ≤ B := by omega
  let mW (q : Fin B) : ℝ := d (blackTeam m q false) (blackTeam m q true)
  let cW (q : Fin B) : ℝ :=
    d (blackTeam m q true) (blackTeam m ⟨(q.val + 1) % B, Nat.mod_lt _ (by omega)⟩ true)
  have hcW_sum : ∑ q : Fin B, cW q = evenSubcycleCost d B (by omega) := by
    rw [evenSubcycleCost_eq_sum]
    refine Finset.sum_congr rfl fun q _ =>
      congrArg₂ d (Fin.ext (by simp [blackTeam_val])) (Fin.ext (by simp [blackTeam_val]))
  -- Helper: cyclic shift sum identity on `Fin B`.
  have hshift_sum : ∀ (f : Fin B → ℝ) (k : ℕ),
      ∑ p : Fin B, f ⟨(p.val + k) % B, Nat.mod_lt _ (by omega)⟩ = ∑ p : Fin B, f p := by
    intro f k
    let e : Fin B ≃ Fin B :=
      ⟨fun p => ⟨(p.val + k) % B, Nat.mod_lt _ (by omega)⟩,
       fun p => ⟨(p.val + B - k % B) % B, Nat.mod_lt _ (by omega)⟩,
       fun p => by
         apply Fin.ext; dsimp
         have hk := Nat.mod_lt k (by omega : 0 < B)
         have h1 : (p.val + k) % B + B - k % B = (p.val + k) % B + (B - k % B) := by omega
         rw [h1, Nat.mod_add_mod,
           show p.val + k + (B - k % B) = p.val + (B + B * (k / B)) by
             have := Nat.div_add_mod k B; omega,
           show p.val + (B + B * (k / B)) = p.val + (1 + k / B) * B by ring,
           Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt],
       fun p => by
         apply Fin.ext; dsimp
         have hk := Nat.mod_lt k (by omega : 0 < B)
         have hsub : p.val + B - k % B + k = p.val + (B - k % B) + k := by omega
         rw [Nat.mod_add_mod, hsub,
           show p.val + (B - k % B) + k = p.val + (B + B * (k / B)) by
             have := Nat.div_add_mod k B; omega,
           show p.val + (B + B * (k / B)) = p.val + (1 + k / B) * B by ring,
           Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]⟩
    exact Equiv.sum_comp e f
  have hshift_sub : ∀ (f : Fin B → ℝ) (k : ℕ) (hk : k ≤ B),
      ∑ p : Fin B, f ⟨(p.val + B - k) % B, Nat.mod_lt _ (by omega)⟩ = ∑ p : Fin B, f p := by
    intro f k hk
    have h1 : ∀ p : Fin B, (p.val + B - k) % B = (p.val + (B - k)) % B := fun p => by
      congr 1; omega
    simp_rw [h1]
    exact hshift_sum f (B - k)
  -- Pointwise triangle inequalities for `blackTeam m p false` (`main.tex:635-638`)
  -- and `blackTeam m p true` (`main.tex:641-644`).
  have hpt : ∀ p : Fin B,
      let n1 : Fin B := ⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩
      let p1 : Fin B := ⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩
      let n2 : Fin B := ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin B := ⟨(p.val + B - 2) % B, Nat.mod_lt _ (by omega)⟩
      ((∑ s7 : Fin 7,
          d (blackTeam m p false) (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p false)).1) +
       (∑ s7 : Fin 7,
          d (blackTeam m p true) (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p true)).1)) ≤
        (mW p2 + 2 * mW p1 + 8 * mW p + 2 * mW n1 + mW n2) +
        (2 * cW p2 + 6 * cW p1 + 6 * cW p + 2 * cW n1) := by
    intro p n1 p1 n2 p2
    rw [sum_phase2T1_opps hm d p false, sum_phase2T1_opps hm d p true]
    simp only [Bool.not_false, Bool.not_true]
    have hsucc_p1 : (⟨(p1.val + 1) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) = p := by
      apply Fin.ext; dsimp [p1]
      rw [Nat.mod_add_mod, show p.val + B - 1 + 1 = p.val + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    have hsucc_p2 : (⟨(p2.val + 1) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) = p1 := by
      apply Fin.ext; dsimp [p1, p2]
      rw [Nat.mod_add_mod, show p.val + B - 2 + 1 = p.val + B - 1 by omega]
    have hsucc_n1 : (⟨(n1.val + 1) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) = n2 := by
      apply Fin.ext; dsimp [n1, n2]
      rw [Nat.mod_add_mod, show p.val + 1 + 1 = p.val + 2 by omega]
    -- Edge identities on the even cycle
    have hc_p : d (blackTeam m p true) (blackTeam m n1 true) = cW p := rfl
    have hc_p1 : d (blackTeam m p true) (blackTeam m p1 true) = cW p1 := by
      rw [hsymm]; dsimp [cW]; rw [hsucc_p1]
    have hc_n1 : d (blackTeam m n1 true) (blackTeam m n2 true) = cW n1 := by
      dsimp [cW]; rw [hsucc_n1]
    have hc_p2 : d (blackTeam m p1 true) (blackTeam m p2 true) = cW p2 := by
      rw [hsymm]; dsimp [cW]; rw [hsucc_p2]
    -- Triangle bounds from `e(p)` (`blackTeam m p true`)
    have he_n1F : d (blackTeam m p true) (blackTeam m n1 false) ≤ cW p + mW n1 := by
      have h := htri (blackTeam m p true) (blackTeam m n1 true) (blackTeam m n1 false)
      rw [hsymm (blackTeam m n1 true) (blackTeam m n1 false)] at h; exact h
    have he_p1F : d (blackTeam m p true) (blackTeam m p1 false) ≤ cW p1 + mW p1 := by
      have h := htri (blackTeam m p true) (blackTeam m p1 true) (blackTeam m p1 false)
      rw [hc_p1, hsymm (blackTeam m p1 true) (blackTeam m p1 false)] at h; exact h
    have he_n2T : d (blackTeam m p true) (blackTeam m n2 true) ≤ cW p + cW n1 := by
      have h := htri (blackTeam m p true) (blackTeam m n1 true) (blackTeam m n2 true)
      rw [hc_p, hc_n1] at h; exact h
    have he_p2T : d (blackTeam m p true) (blackTeam m p2 true) ≤ cW p1 + cW p2 := by
      have h := htri (blackTeam m p true) (blackTeam m p1 true) (blackTeam m p2 true)
      rw [hc_p1, hc_p2] at h; exact h
    have he_n2F : d (blackTeam m p true) (blackTeam m n2 false) ≤ cW p + cW n1 + mW n2 := by
      have h := htri (blackTeam m p true) (blackTeam m n2 true) (blackTeam m n2 false)
      rw [hsymm (blackTeam m n2 true) (blackTeam m n2 false)] at h; linarith
    have he_p2F : d (blackTeam m p true) (blackTeam m p2 false) ≤ cW p1 + cW p2 + mW p2 := by
      have h := htri (blackTeam m p true) (blackTeam m p2 true) (blackTeam m p2 false)
      rw [hsymm (blackTeam m p2 true) (blackTeam m p2 false)] at h; linarith
    -- Triangle bounds from `o(p)` (`blackTeam m p false`) via `e(p)`
    have ho_n1T : d (blackTeam m p false) (blackTeam m n1 true) ≤ mW p + cW p :=
      htri (blackTeam m p false) (blackTeam m p true) (blackTeam m n1 true)
    have ho_p1T : d (blackTeam m p false) (blackTeam m p1 true) ≤ mW p + cW p1 := by
      have h := htri (blackTeam m p false) (blackTeam m p true) (blackTeam m p1 true)
      rw [hc_p1] at h; exact h
    have ho_n1F : d (blackTeam m p false) (blackTeam m n1 false) ≤ mW p + cW p + mW n1 := by
      have h := htri (blackTeam m p false) (blackTeam m p true) (blackTeam m n1 false)
      linarith
    have ho_p1F : d (blackTeam m p false) (blackTeam m p1 false) ≤ mW p + cW p1 + mW p1 := by
      have h := htri (blackTeam m p false) (blackTeam m p true) (blackTeam m p1 false)
      linarith
    have ho_n2T : d (blackTeam m p false) (blackTeam m n2 true) ≤ mW p + cW p + cW n1 := by
      have h := htri (blackTeam m p false) (blackTeam m p true) (blackTeam m n2 true)
      linarith
    have ho_p2T : d (blackTeam m p false) (blackTeam m p2 true) ≤ mW p + cW p1 + cW p2 := by
      have h := htri (blackTeam m p false) (blackTeam m p true) (blackTeam m p2 true)
      linarith
    have hself : d (blackTeam m p true) (blackTeam m p false) = mW p := hsymm _ _
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hshift_sub mW 2 (by omega), hshift_sub mW 1 (by omega), hshift_sum mW 1, hshift_sum mW 2,
    hshift_sub cW 2 (by omega), hshift_sub cW 1 (by omega), hshift_sum cW 1, hcW_sum] at hsum
  rw [Finset.sum_add_distrib]
  dsimp only [mW] at hsum
  linarith

/-- Phase 2 `T₂` surplus equals `∑_{j' ≠ j} d(gray j, gray j')` for every `j : Fin 8`. -/
private theorem phase2_T2_surplus_eq {m : ℕ} (hm : 4 ≤ m)
    (d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ) (j : Fin 8) :
    ∑ s7 : Fin 7, d (grayTeam m j) (phase2Game m hm ⟨s7.val, by omega⟩ (grayTeam m j)).1 =
      ∑ j' ∈ Finset.univ.erase j, d (grayTeam m j) (grayTeam m j') := by
  have hev : ∀ s7 : Fin 7,
      (phase2Game m hm ⟨s7.val, by omega⟩ (grayTeam m j)).1 =
        grayTeam m (second2Table j s7).1 := fun s7 => by
    rw [phase2Game_gray]
    have h7 : (⟨s7.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = s7 :=
      Fin.ext (Nat.mod_eq_of_lt s7.isLt)
    dsimp only
    rw [h7]
  simp_rw [hev]
  -- `s7 ↦ (second2Table j s7).1` is a bijection from `Fin 7` to `Finset.univ.erase j`!
  have hbij : Function.Bijective (fun s7 : Fin 7 =>
      (⟨(second2Table j s7).1, second2_props.1 j s7⟩ : {x : Fin 8 // x ≠ j})) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨j', hj'⟩
      obtain ⟨s7, hs7⟩ := second2_props.2.2.1 j j' hj'.symm
      exact ⟨s7, Subtype.ext hs7⟩
    · rw [Fintype.card_fin]
      have h1 := Fintype.card_subtype_compl (fun x : Fin 8 => x = j)
      simp only [Fintype.card_fin, Fintype.card_unique] at h1
      exact h1.symm
  refine Finset.sum_bij (fun s7 _ => (second2Table j s7).1) ?_ ?_ ?_ ?_
  · intro s7 _; exact Finset.mem_erase.mpr ⟨second2_props.1 j s7, Finset.mem_univ _⟩
  · intro s₁ _ s₂ _ h
    exact hbij.1 (Subtype.ext h)
  · intro j' hj'
    rw [Finset.mem_erase] at hj'
    obtain ⟨s7, hs7⟩ := second2_props.2.2.1 j j' hj'.1.symm
    exact ⟨s7, Finset.mem_univ s7, hs7⟩
  · intro _ _; rfl

/-! ### Combined pre-relabeling cost bound for the best shift `r*` -/

/-- **Combined Section 4 bound before team relabeling**: for every `m ≥ 4` (`n = 4m + 2`) and
symmetric triangle-inequality distances `d`, there exists an initial shift `r : Fin (2m - 3)`
achieving the combined cost bound of `main.tex:603-666`. -/
theorem exists_shift_totalDist_le {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w) :
    let n := 4 * m + 2
    let B := 2 * m - 3
    let heven : Even n := ⟨2 * m + 1, by omega⟩
    ∃ r : Fin B,
      totalDist d (imahoriSchedule m hm r).toDRRSchedule ≤
        totalStarWeight d +
        totalStarWeight d / (n - 8 : ℝ) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), starWeight d j) +
        (pairTargetDist d ⟨n - 8, by omega⟩ + pairTargetDist d ⟨n - 7, by omega⟩) +
        ((n : ℝ) + 6) * matchingWeight d (stdMatching heven) +
        16 * evenSubcycleCost d B (by omega) := by
  intro n B heven
  have hB : 5 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have _ : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  -- Choose shift `r*` minimizing `lastBlockSurplus hm d r` (`eq. (4)`, `main.tex:621-626`)!
  obtain ⟨r, -, hr_min⟩ := Finset.exists_min_image Finset.univ (lastBlockSurplus hm d)
    Finset.univ_nonempty
  refine ⟨r, ?_⟩
  have hr_le : lastBlockSurplus hm d r ≤ totalStarWeight d / ((n : ℝ) - 8) := by
    have hsum_min : (B : ℝ) * lastBlockSurplus hm d r ≤
        ∑ r' : Fin B, lastBlockSurplus hm d r' := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun r' _ =>
        hr_min r' (Finset.mem_univ r')
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have havg := sum_lastBlockSurplus_le_half_totalStarWeight hm hnonneg hsymm
    have h2B : (n : ℝ) - 8 = 2 * (B : ℝ) := by
      have : n - 8 = 2 * B := by omega
      have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
      have hcast : ((n - 8 : ℕ) : ℝ) = (n : ℝ) - 8 := by
        rw [Nat.cast_sub (by omega : 8 ≤ n)]; norm_num
      rw [← hcast, this]; push_cast; ring
    have hpos8 : (0 : ℝ) < (n : ℝ) - 8 := by linarith
    rw [le_div_iff₀ hpos8, h2B]
    linarith
  -- Sum Phase 1 block surpluses over all `B` blocks!
  have hP1 : ∑ b : Fin B, ∑ i : Fin n,
      blockSurplus d (imahoriSchedule m hm r).toDRRSchedule i b.val (by omega) ≤
      (2 * (B : ℝ)) * matchingWeight d (stdMatching heven) +
      (∑ j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)),
        ∑ p : Fin B, (d (grayTeam m j) (blackTeam m p false) +
          d (grayTeam m j) (blackTeam m p true))) +
      lastBlockSurplus hm d r := by
    have hstep := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      phase1_block_surplus_le hm hnonneg hsymm r b
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hstep
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstep
    have hlast_sum : ∑ b : Fin B, (if b.val = 2 * m - 4 then lastBlockSurplus hm d r else 0) =
        lastBlockSurplus hm d r := by
      have h1 : ∀ b : Fin B, (b.val = 2 * m - 4) ↔ b = ⟨2 * m - 4, by omega⟩ := fun b =>
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp_rw [h1]
      simp
    have hgray_sum :
        (∑ b : Fin B, ∑ c : Bool,
          (d (grayTeam m 2) (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) c) +
           d (grayTeam m 3) (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) c) +
           d (grayTeam m 4) (blackTeam m (pairAt r b ⟨0, by omega⟩) c) +
           d (grayTeam m 5) (blackTeam m (pairAt r b ⟨0, by omega⟩) c) +
           d (grayTeam m 6) (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) c) +
           d (grayTeam m 7) (blackTeam m (pairAt r b ⟨1, by omega⟩) c))) =
        ∑ j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)),
          ∑ p : Fin B, (d (grayTeam m j) (blackTeam m p false) +
            d (grayTeam m j) (blackTeam m p true)) := by
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      rw [sum_pairAt_block r ⟨m - 2, by omega⟩ (fun p => d (grayTeam m 2) (blackTeam m p false)),
        sum_pairAt_block r ⟨m - 2, by omega⟩ (fun p => d (grayTeam m 2) (blackTeam m p true)),
        sum_pairAt_block r ⟨m - 2, by omega⟩ (fun p => d (grayTeam m 3) (blackTeam m p false)),
        sum_pairAt_block r ⟨m - 2, by omega⟩ (fun p => d (grayTeam m 3) (blackTeam m p true)),
        sum_pairAt_block r ⟨0, by omega⟩ (fun p => d (grayTeam m 4) (blackTeam m p false)),
        sum_pairAt_block r ⟨0, by omega⟩ (fun p => d (grayTeam m 4) (blackTeam m p true)),
        sum_pairAt_block r ⟨0, by omega⟩ (fun p => d (grayTeam m 5) (blackTeam m p false)),
        sum_pairAt_block r ⟨0, by omega⟩ (fun p => d (grayTeam m 5) (blackTeam m p true)),
        sum_pairAt_block r ⟨2 * m - 4, by omega⟩ (fun p => d (grayTeam m 6) (blackTeam m p false)),
        sum_pairAt_block r ⟨2 * m - 4, by omega⟩ (fun p => d (grayTeam m 6) (blackTeam m p true)),
        sum_pairAt_block r ⟨1, by omega⟩ (fun p => d (grayTeam m 7) (blackTeam m p false)),
        sum_pairAt_block r ⟨1, by omega⟩ (fun p => d (grayTeam m 7) (blackTeam m p true))]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show (2 : Fin 8) ≠ 3 by decide, show (2 : Fin 8) ≠ 4 by decide,
        show (2 : Fin 8) ≠ 5 by decide, show (2 : Fin 8) ≠ 6 by decide,
        show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 4 by decide,
        show (3 : Fin 8) ≠ 5 by decide, show (3 : Fin 8) ≠ 6 by decide,
        show (3 : Fin 8) ≠ 7 by decide, show (4 : Fin 8) ≠ 5 by decide,
        show (4 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 7 by decide,
        show (5 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 7 by decide,
        show (6 : Fin 8) ≠ 7 by decide, or_self, not_false_eq_true]
      ring
    rw [hlast_sum, hgray_sum] at hstep
    linarith
  -- Combine Phase 1 gray surplus + Phase 2 `T₂` surplus (`main.tex:653-666`)!
  have hGray_star : ∀ j : Fin 8,
      (∑ p : Fin B, (d (grayTeam m j) (blackTeam m p false) +
          d (grayTeam m j) (blackTeam m p true))) +
      (∑ j' ∈ Finset.univ.erase j, d (grayTeam m j) (grayTeam m j')) =
      starWeight d (grayTeam m j) := by
    intro j
    rw [starWeight_eq_sum]
    have hstar : ∑ v ∈ Finset.univ.erase (grayTeam m j), d (grayTeam m j) v =
        ∑ v : Fin n, if v = grayTeam m j then 0 else d (grayTeam m j) v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (grayTeam m j))]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
    rw [hstar, sum_teams_split hm]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => by simp [blackTeam_ne_grayTeam hm]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j' hj' => by
        have hne : grayTeam m j' ≠ grayTeam m j := fun h =>
          (Finset.mem_erase.mp hj').1 (grayTeam_inj hm h)
        simp [hne]
  have hG6_eq : (∑ j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)), starWeight d (grayTeam m j)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), starWeight d j := by
    refine Finset.sum_bij (fun j _ => grayTeam m j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [grayTeam_val hm]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [n] <;> omega
    · intro j₁ _ j₂ _ h; exact grayTeam_inj hm h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let j : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
      have hj : j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hval : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by
          dsimp [j, n] at *; omega
        rcases hval with h | h | h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; left; exact Fin.ext h
        · right; right; right; right; left; exact Fin.ext h
        · right; right; right; right; right; exact Fin.ext h
      exact ⟨j, hj, Fin.ext (by rw [grayTeam_val hm]; dsimp [j]; omega)⟩
    · intro _ _; rfl
  have hT2_0 : ∑ j' ∈ Finset.univ.erase (0 : Fin 8), d (grayTeam m 0) (grayTeam m j') =
      d (grayTeam m 0) (grayTeam m 1) + pairTargetDist d ⟨n - 8, by omega⟩ := by
    have h0 : grayTeam m 0 = ⟨n - 8, by omega⟩ :=
      Fin.ext (by rw [grayTeam_val hm]; dsimp [n]; omega)
    rw [pairTargetDist_eq_sum, ← h0]
    have h1 : ∑ j' ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)), d (grayTeam m 0) (grayTeam m j') =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), d (grayTeam m 0) j := by
      refine Finset.sum_bij (fun j _ => grayTeam m j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [grayTeam_val hm]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [n] <;> omega
      · intro j₁ _ j₂ _ h; exact grayTeam_inj hm h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let j : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
        have hj : j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hval : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by
            dsimp [j, n] at *; omega
          rcases hval with h | h | h | h | h | h
          · left; exact Fin.ext h
          · right; left; exact Fin.ext h
          · right; right; left; exact Fin.ext h
          · right; right; right; left; exact Fin.ext h
          · right; right; right; right; left; exact Fin.ext h
          · right; right; right; right; right; exact Fin.ext h
        exact ⟨j, hj, Fin.ext (by rw [grayTeam_val hm]; dsimp [j]; omega)⟩
      · intro _ _; rfl
    rw [← h1]
    have her : (Finset.univ.erase (0 : Fin 8)) = insert (1 : Fin 8) {2, 3, 4, 5, 6, 7} := by decide
    rw [her, Finset.sum_insert (by decide)]
  have hT2_1 : ∑ j' ∈ Finset.univ.erase (1 : Fin 8), d (grayTeam m 1) (grayTeam m j') =
      d (grayTeam m 0) (grayTeam m 1) + pairTargetDist d ⟨n - 7, by omega⟩ := by
    have h1eq : grayTeam m 1 = ⟨n - 7, by omega⟩ :=
      Fin.ext (by rw [grayTeam_val hm]; dsimp [n]; omega)
    rw [pairTargetDist_eq_sum, ← h1eq]
    have h1 : ∑ j' ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)), d (grayTeam m 1) (grayTeam m j') =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), d (grayTeam m 1) j := by
      refine Finset.sum_bij (fun j _ => grayTeam m j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [grayTeam_val hm]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [n] <;> omega
      · intro j₁ _ j₂ _ h; exact grayTeam_inj hm h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let j : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
        have hj : j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hval : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by
            dsimp [j, n] at *; omega
          rcases hval with h | h | h | h | h | h
          · left; exact Fin.ext h
          · right; left; exact Fin.ext h
          · right; right; left; exact Fin.ext h
          · right; right; right; left; exact Fin.ext h
          · right; right; right; right; left; exact Fin.ext h
          · right; right; right; right; right; exact Fin.ext h
        exact ⟨j, hj, Fin.ext (by rw [grayTeam_val hm]; dsimp [j]; omega)⟩
      · intro _ _; rfl
    rw [← h1]
    have her : (Finset.univ.erase (1 : Fin 8)) = insert (0 : Fin 8) {2, 3, 4, 5, 6, 7} := by decide
    rw [her, Finset.sum_insert (by decide), hsymm (grayTeam m 1) (grayTeam m 0)]
  -- Absorb `14 * ∑_{p < B} d(2p, 2p+1) + 2 * d(gBR0, gBR1) ≤ 14 * d(stdMatching)`!
  have hM_part : 14 * (∑ p : Fin B, d (blackTeam m p false) (blackTeam m p true)) +
      2 * d (grayTeam m 0) (grayTeam m 1) ≤ 14 * matchingWeight d (stdMatching heven) := by
    have hM_eq : matchingWeight d (stdMatching heven) =
        (∑ p : Fin B, d (blackTeam m p false) (blackTeam m p true)) +
        (d (grayTeam m 0) (grayTeam m 1) + d (grayTeam m 2) (grayTeam m 3) +
         d (grayTeam m 4) (grayTeam m 5) + d (grayTeam m 6) (grayTeam m 7)) := by
      rw [matchingWeight_stdMatching heven hsymm]
      have hhalf : n / 2 = B + 4 := by dsimp [n, B]; omega
      let e : Fin (n / 2) ≃ Fin (B + 4) := finCongr hhalf
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by
          congr 1 <;> exact Fin.ext (by simp [e, blackTeam_val])
      · rw [Fin.sum_univ_four]
        simp only [Fin.natAdd]
        congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;>
          congr 1 <;> exact Fin.ext (by simp [e, grayTeam_val hm, B]; omega)
    rw [hM_eq]
    linarith [hnonneg (grayTeam m 0) (grayTeam m 1), hnonneg (grayTeam m 2) (grayTeam m 3),
      hnonneg (grayTeam m 4) (grayTeam m 5), hnonneg (grayTeam m 6) (grayTeam m 7)]
  -- Put Phase 1 + Phase 2 together!
  have hmain := totalDist_sub_totalStarWeight_le hm hnonneg hsymm htri r
  dsimp only at hmain
  have hP2 : ∑ i : Fin n, ∑ s : Fin 14,
      singleSlotCost d (imahoriSchedule m hm r).toDRRSchedule i ⟨4 * B + s.val, by omega⟩ =
      (∑ p : Fin B,
        ((∑ s7 : Fin 7, d (blackTeam m p false)
            (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p false)).1) +
         (∑ s7 : Fin 7, d (blackTeam m p true)
            (phase2Game m hm ⟨s7.val, by omega⟩ (blackTeam m p true)).1))) +
      (∑ j : Fin 8, ∑ j' ∈ Finset.univ.erase j, d (grayTeam m j) (grayTeam m j')) := by
    dsimp only [B]
    simp_rw [sum_phase2_singleSlotCost hm d r]
    rw [sum_teams_split hm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => phase2_T2_surplus_eq hm d j
  have hT2_split : ∑ j : Fin 8, ∑ j' ∈ Finset.univ.erase j, d (grayTeam m j) (grayTeam m j') =
      (∑ j' ∈ Finset.univ.erase (0 : Fin 8), d (grayTeam m 0) (grayTeam m j')) +
      (∑ j' ∈ Finset.univ.erase (1 : Fin 8), d (grayTeam m 1) (grayTeam m j')) +
      ∑ j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)),
        ∑ j' ∈ Finset.univ.erase j, d (grayTeam m j) (grayTeam m j') := by
    have hun : (Finset.univ : Finset (Fin 8)) =
        insert 0 (insert 1 {2, 3, 4, 5, 6, 7}) := by decide
    rw [hun, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
    ring
  have hG6_comb :
      (∑ j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)),
        ∑ p : Fin B, (d (grayTeam m j) (blackTeam m p false) +
          d (grayTeam m j) (blackTeam m p true))) +
      (∑ j ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)),
        ∑ j' ∈ Finset.univ.erase j, d (grayTeam m j) (grayTeam m j')) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), starWeight d j := by
    rw [← Finset.sum_add_distrib, ← hG6_eq]
    exact Finset.sum_congr rfl fun j _ => hGray_star j
  have hT1 := phase2_T1_surplus_le hm hsymm htri
  dsimp only at hT1
  have h2B_cast : 2 * (B : ℝ) + 14 = (n : ℝ) + 6 := by
    have : 2 * B + 14 = n + 6 := by dsimp [n, B]; omega
    exact_mod_cast this
  have hM_mul : 2 * (B : ℝ) * matchingWeight d (stdMatching heven) +
      14 * matchingWeight d (stdMatching heven) =
      ((n : ℝ) + 6) * matchingWeight d (stdMatching heven) := by
    rw [← add_mul, h2B_cast]
  rw [hP2, hT2_split, hT2_0, hT2_1] at hmain
  linarith [hmain, hP1, hT1, hG6_comb, hM_part, hr_le, hM_mul]

/-! ### Arithmetic inequality `eq. (6)` and headline `1 + 24 / n` theorem (`main.tex:674-687`) -/

/-- Arithmetic inequality (`eq. (6)`, `main.tex:674-677`): for `n ≥ 30` and `0 ≤ Δ`,
`Δ / (n - 8) + 12 * Δ / (n * (n - 6)) ≤ 2 * Δ / n`. -/
theorem eq6_bound {n : ℕ} (hn : 30 ≤ n) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Δ / ((n : ℝ) - 8) + 12 * Δ / ((n : ℝ) * ((n : ℝ) - 6)) ≤ 2 * Δ / (n : ℝ) := by
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 8 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 6 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) := by linarith
  rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt (mul_pos h3 h2)),
    div_le_div_iff₀ (mul_pos h1 (mul_pos h3 h2)) h3]
  have hdiff : 2 * Δ * (((n : ℝ) - 8) * ((n : ℝ) * ((n : ℝ) - 6))) -
      (Δ * ((n : ℝ) * ((n : ℝ) - 6)) + ((n : ℝ) - 8) * (12 * Δ)) * (n : ℝ) =
      Δ * (n : ℝ) * (((n : ℝ) - 30) * ((n : ℝ) - 4) + 72) := by ring
  have h30 : (0 : ℝ) ≤ (n : ℝ) - 30 := by linarith
  have h4 : (0 : ℝ) ≤ (n : ℝ) - 4 := by linarith
  have hnn : 0 ≤ Δ * (n : ℝ) * (((n : ℝ) - 30) * ((n : ℝ) - 4) + 72) := by positivity
  linarith

/-- **Headline `1 + 24 / n` approximation theorem for `TTP(2)` (`main.tex:678-687`)**:
for every `m ≥ 7` (`n = 4 * m + 2 ≥ 30`) and every nonnegative, symmetric, triangle-inequality
distance matrix `d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ`, there exists a feasible
`TTP2Schedule (4 * m + 2)` whose total traveling distance is at most
`(1 + 24 / n) * (Δ + n * d(M))` for every minimum-weight perfect matching `M`, and hence at most
`1 + 24 / n` times the total traveling distance of EVERY feasible `TTP(2)` schedule on `n` teams.
(The proof uses the sharp Star+Matching tour repair
`exists_hamiltonianCycle_le_avg_star_add_matching`
in place of the false `length(C) ≤ d(T) + d(M)` step refuted in `LowerBounds.lean`.) -/
theorem ttp2_approx_four_mul_add_two {m : ℕ} (hm : 7 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w) :
    ∃ S : TTP2Schedule (4 * m + 2),
      (∀ M : TauCeti.PerfectMatching (Fin (4 * m + 2)), IsMinPerfectMatching d M →
        totalDist d S.toDRRSchedule ≤
          (1 + 24 / (4 * m + 2 : ℝ)) *
            (totalStarWeight d + (4 * m + 2 : ℝ) * matchingWeight d M)) ∧
      (∀ S' : TTP2Schedule (4 * m + 2),
        totalDist d S.toDRRSchedule ≤
          (1 + 24 / (4 * m + 2 : ℝ)) * totalDist d S'.toDRRSchedule) := by
  let n := 4 * m + 2
  have hn30 : 30 ≤ n := by omega
  have heven : Even n := ⟨2 * m + 1, by omega⟩
  have hm4 : 4 ≤ m := by omega
  -- Step 1: Pick a minimum-weight perfect matching `M₀` and build the Star+Matching tour `C`.
  obtain ⟨M₀, hM₀⟩ := exists_isMinPerfectMatching (V := Fin n) (by simpa using heven) d
  obtain ⟨C, hC_perm, hC_le⟩ :=
    exists_hamiltonianCycle_le_avg_star_add_matching heven (by omega) hnonneg hsymm htri M₀
  -- Step 2: Apply the good numbering permutation `σ` (`Numbering.lean`).
  obtain ⟨σ, hσ_M, hσ_a, hσ_b, hσ_c⟩ :=
    exists_good_numbering heven (by omega) hnonneg hsymm htri M₀ C hC_perm
  let d' : Fin n → Fin n → ℝ := fun u v => d (σ u) (σ v)
  have hd'_nonneg : ∀ u v, 0 ≤ d' u v := fun u v => hnonneg (σ u) (σ v)
  have hd'_symm : ∀ u v, d' u v = d' v u := fun u v => hsymm (σ u) (σ v)
  have hd'_tri : ∀ u v w, d' u w ≤ d' u v + d' v w := fun u v w => htri (σ u) (σ v) (σ w)
  -- Step 3: Build Imahori's schedule for `d'` at the best shift `r*` and pull back via `σ.symm`!
  obtain ⟨r, hr⟩ := exists_shift_totalDist_le hm4 hd'_nonneg hd'_symm hd'_tri
  let S : TTP2Schedule n := (imahoriSchedule m hm4 r).relabel σ.symm
  have hS_dist : totalDist d S.toDRRSchedule =
      totalDist d' (imahoriSchedule m hm4 r).toDRRSchedule := by
    have hrel := totalDist_relabel d' σ.symm (imahoriSchedule m hm4 r).toDRRSchedule
    have hd_back : (fun u v => d' (σ.symm u) (σ.symm v)) = d := by
      funext u v; simp [d']
    rw [hd_back] at hrel
    dsimp only [S]
    rw [TTP2Schedule.toDRRSchedule_relabel]
    exact hrel
  -- Step 4: Match `Δ`, `d(M₀)`, and `evenSubcycleCost` invariants under relabeling `σ`.
  have hΔ_eq : totalStarWeight d' = totalStarWeight d := totalStarWeight_relabel d σ
  have hM_eq : matchingWeight d' (stdMatching heven) = matchingWeight d M₀ := by
    rw [← hσ_M, matchingWeight_congr]
  have hB_eq : n / 2 - 4 = 2 * m - 3 := by dsimp [n]; omega
  have heven_sub : evenSubcycleCost d' (2 * m - 3) (by omega) ≤
      totalStarWeight d / (n : ℝ) + matchingWeight d M₀ := by
    have hsub_eq : evenSubcycleCost d' (2 * m - 3) (by omega) =
        evenSubcycleCost d' (n / 2 - 4) (by omega) := by
      simp only [evenSubcycleCost_eq_sum]
      let e : Fin (2 * m - 3) ≃ Fin (n / 2 - 4) := finCongr hB_eq.symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ =>
        congrArg₂ d' (Fin.ext (by simp [e])) (Fin.ext (by simp [e, hB_eq]))
    linarith [hsub_eq, hσ_c, hC_le]
  -- Step 5: Combine all terms with `eq6_bound` to derive `(1 + 24 / n) * (Δ + n * d(M₀))`!
  have hΔ_nn : 0 ≤ totalStarWeight d := totalStarWeight_nonneg hnonneg
  have hM_nn : 0 ≤ matchingWeight d M₀ := matchingWeight_nonneg hnonneg M₀
  have h6 := eq6_bound hn30 hΔ_nn
  have hcast_n : (4 * (m : ℝ) + 2) = (n : ℝ) := by dsimp [n]; push_cast; ring
  have hbound_M₀ : totalDist d S.toDRRSchedule ≤
      (1 + 24 / (n : ℝ)) * (totalStarWeight d + (n : ℝ) * matchingWeight d M₀) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hgoal_expand :
        (1 + 24 / (n : ℝ)) * (totalStarWeight d + (n : ℝ) * matchingWeight d M₀) =
        totalStarWeight d + 6 * totalStarWeight d / (n : ℝ) + 2 * totalStarWeight d / (n : ℝ) +
        16 * (totalStarWeight d / (n : ℝ)) + ((n : ℝ) + 24) * matchingWeight d M₀ := by
      field_simp [hne]; ring
    rw [hgoal_expand, hS_dist]
    rw [hΔ_eq] at hσ_a hσ_b
    rw [hΔ_eq, hM_eq] at hr
    linarith [hr, hσ_a, hσ_b, heven_sub, h6, hM_nn]
  refine ⟨S, ?_, ?_⟩
  · intro M hM
    have hMeq : matchingWeight d M = matchingWeight d M₀ :=
      le_antisymm (hM.le M₀) (hM₀.le M)
    rw [hMeq, hcast_n]
    exact hbound_M₀
  · intro S'
    have hlb := independent_lower_bound heven hsymm htri S' hM₀
    have hfac : (0 : ℝ) ≤ 1 + 24 / (n : ℝ) := by positivity
    rw [hcast_n]
    exact hbound_M₀.trans (mul_le_mul_of_nonneg_left hlb hfac)

/-! ### Non-degenerate intended-domain joint non-vacuity witness (`n = 30`, `m = 7`) -/

/-- Concrete intended-domain distance matrix on `n = 30` teams: 1D Euclidean line metric
`d i j = |(i : ℝ) - (j : ℝ)|`. -/
def lineDist30 (i j : Fin 30) : ℝ := |(i.val : ℝ) - (j.val : ℝ)|

/-- Joint non-vacuity witness for `ttp2_approx_four_mul_add_two` on `n = 30` (`m = 7`):
`lineDist30` satisfies all hypotheses of the headline theorem, yields a feasible `TTP2Schedule 30`
satisfying the `1 + 24 / 30` approximation guarantee against every feasible schedule, and has
strictly positive total traveling distance (`0 < totalDist`). -/
theorem ttp2_approx_witness_thirty :
    ∃ S : TTP2Schedule (4 * 7 + 2),
      0 < totalDist lineDist30 S.toDRRSchedule ∧
      (∀ S' : TTP2Schedule (4 * 7 + 2),
        totalDist lineDist30 S.toDRRSchedule ≤
          (1 + 24 / (4 * 7 + 2 : ℝ)) * totalDist lineDist30 S'.toDRRSchedule) := by
  have hnonneg : ∀ u v : Fin 30, 0 ≤ lineDist30 u v := fun _ _ => abs_nonneg _
  have hsymm : ∀ u v : Fin 30, lineDist30 u v = lineDist30 v u := fun u v => by
    unfold lineDist30; rw [← neg_sub, abs_neg]
  have htri : ∀ u v w : Fin 30, lineDist30 u w ≤ lineDist30 u v + lineDist30 v w := fun u v w => by
    unfold lineDist30
    have h : (u.val : ℝ) - (w.val : ℝ) =
        ((u.val : ℝ) - (v.val : ℝ)) + ((v.val : ℝ) - (w.val : ℝ)) :=
      by ring
    rw [h]
    exact abs_add_le _ _
  obtain ⟨S, -, happrox⟩ := ttp2_approx_four_mul_add_two (m := 7) (by omega) hnonneg hsymm htri
  refine ⟨S, ?_, happrox⟩
  -- Strictly positive total traveling distance via `independent_lower_bound`: `Δ > 0`!
  have heven : Even (4 * 7 + 2) := ⟨15, by omega⟩
  obtain ⟨M, hM⟩ := exists_isMinPerfectMatching (V := Fin (4 * 7 + 2))
    (by simpa using heven) lineDist30
  have hlb := independent_lower_bound heven hsymm htri S hM
  have hM_nn : 0 ≤ matchingWeight lineDist30 M := matchingWeight_nonneg hnonneg M
  have hΔ_pos : 0 < totalStarWeight lineDist30 := by
    rw [totalStarWeight_eq_sum]
    have h0_pos : 0 < starWeight lineDist30 (0 : Fin 30) := by
      rw [starWeight_eq_sum]
      have h1_mem : (1 : Fin 30) ∈ Finset.univ.erase (0 : Fin 30) := by decide
      have h1_pos : 0 < lineDist30 0 1 := by unfold lineDist30; norm_num
      have hle : lineDist30 0 1 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 30), lineDist30 0 j :=
        Finset.single_le_sum (fun j _ => hnonneg 0 j) h1_mem
      linarith
    have hle : starWeight lineDist30 (0 : Fin 30) ≤ ∑ i : Fin 30, starWeight lineDist30 i :=
      Finset.single_le_sum (fun i _ => starWeight_nonneg hnonneg i) (Finset.mem_univ 0)
    linarith
  have hM_mul : 0 ≤ ((4 * 7 + 2 : ℕ) : ℝ) * matchingWeight lineDist30 M :=
    mul_nonneg (Nat.cast_nonneg _) hM_nn
  linarith

end Papers.arxiv_2108_08444
