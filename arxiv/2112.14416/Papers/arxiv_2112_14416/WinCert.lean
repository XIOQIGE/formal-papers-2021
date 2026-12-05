module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.GameCore
public import Papers.arxiv_2112_14416.Pi01ApproxClass
public import Papers.arxiv_2112_14416.CompactCubeCover

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Compact History Cubes and Computable Open-Box Failure Conditions

Develops the compact supermartingale history cube and rational open-box decompositions of
game-rule, catching, and capital-threshold failure (`BadOrWonBox`, `ValidPlayClosed`), proving
`rePred_badOrWonBox` and `not_validPlayClosed_iff_exists_badOrWonBox`.

## Main declarations

- `Papers.arxiv_2112_14416.boundRoot`, `Papers.arxiv_2112_14416.liftCoordBox`,
  `Papers.arxiv_2112_14416.zeroSatTail`, `Papers.arxiv_2112_14416.restrictHorizonBox`,
  `Papers.arxiv_2112_14416.sumGtBox`, `Papers.arxiv_2112_14416.sumGtBoxPred`,
  `Papers.arxiv_2112_14416.sumLtBox`, `Papers.arxiv_2112_14416.notCatchBox`,
  `Papers.arxiv_2112_14416.notCatchBoxPred`, `Papers.arxiv_2112_14416.BadOrWonBox`,
  `Papers.arxiv_2112_14416.ValidPlayClosed`, `Papers.arxiv_2112_14416.rePred_badOrWonBox`,
  `Papers.arxiv_2112_14416.not_validPlayClosed_iff_exists_badOrWonBox`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `generalizebetting3combine.tex` (`\label{singfootnote0}`, lines 71–131):
  rational open-box decomposition of approximation-class membership, catching, and threshold
  failure (`BadOrWonBox`, `ValidPlayClosed`, `rePred_badOrWonBox`).
- `singlesidedcombine.tex` (Proof of Theorem `\label{singth3}`, lines 156–200): `sumGtBoxPred`,
  `notCatchBoxPred`, and `not_validPlayClosed_iff_exists_badOrWonBox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Compact History Cubes and Computable Open-Box Conditions -/

private lemma computable_ratLeBool : Computable fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2) :=
  computablePred_rat_le.decide

private lemma computable_ratMax : Computable₂ (max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computable_ratLeBool Computable.snd Computable.fst).of_eq
    fun ⟨a, b⟩ ↦ by
      by_cases h : a ≤ b
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)]

private lemma computable_ratListSum : Computable (List.sum : List ℚ → ℚ) :=
  (computable_list_foldr Computable.id (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))).of_eq fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => exact congr_arg (a + ·) ih

/-- Dyadic rational upper bound `(2 : ℚ) ^ τ.length * max cTop 1` on `(ℕ × ℕ × List Bool)`. -/
def boundRoot (cTop : ℚ) (z : ℕ × ℕ × List Bool) : ℚ :=
  (2 : ℚ) ^ z.2.2.length * max cTop 1

/-- Definitional unfolding of `boundRoot`. -/
theorem boundRoot_def (cTop : ℚ) (z : ℕ × ℕ × List Bool) :
    boundRoot cTop z = (2 : ℚ) ^ z.2.2.length * max cTop 1 := by rfl

@[simp, grind =]
theorem boundRoot_apply (cTop : ℚ) (z : ℕ × ℕ × List Bool) :
    boundRoot cTop z = (2 : ℚ) ^ z.2.2.length * max cTop 1 := by rfl

/-- Every entry of `boundRoot cTop` is nonnegative. -/
theorem boundRoot_nonneg (cTop : ℚ) (z : ℕ × ℕ × List Bool) : 0 ≤ boundRoot cTop z := by
  rw [boundRoot_def]
  exact mul_nonneg (by positivity) ((zero_le_one (α := ℚ)).trans (le_max_right cTop 1))

/-- Uniform computability of `boundRoot` in `(cTop, z)`. -/
theorem computable₂_boundRoot : Computable₂ boundRoot := by
  have hpow : Computable fun p : ℚ × (ℕ × ℕ × List Bool) ↦ (2 : ℚ) ^ p.2.2.2.length :=
    computable_rat_pow.comp (Computable.const (2 : ℚ))
      (Computable.list_length.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hmax : Computable fun p : ℚ × (ℕ × ℕ × List Bool) ↦ max p.1 1 :=
    computable_ratMax.comp Computable.fst (Computable.const (1 : ℚ))
  exact Computable₂.mk <| (computable_rat_mul.comp hpow hmax).of_eq fun _ ↦ rfl

/-- Lift a coordinate-`j` rational open box on `ℕ × List Bool` to `ℕ × ℕ × List Bool`. -/
def liftCoordBox (j : ℕ) (B : RatBox (ℕ × List Bool)) : RatBox (ℕ × ℕ × List Bool) :=
  mapCoordRatBox (fun p ↦ (p.1, j, p.2)) B

/-- Definitional unfolding of `liftCoordBox`. -/
theorem liftCoordBox_def (j : ℕ) (B : RatBox (ℕ × List Bool)) :
    liftCoordBox j B = mapCoordRatBox (fun p ↦ (p.1, j, p.2)) B := by rfl

/-- Uniform computability of `liftCoordBox` in `(j, B)`. -/
theorem computable₂_liftCoordBox : Computable₂ liftCoordBox := by
  have hmap : Computable fun p : (ℕ × RatBox (ℕ × List Bool)) × RatBound (ℕ × List Bool) ↦
      (((p.2.1.1, p.1.1, p.2.1.2), p.2.2) : RatBound (ℕ × ℕ × List Bool)) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.snd)).pair
      ((Computable.fst.comp Computable.fst).pair
        (Computable.snd.comp (Computable.fst.comp Computable.snd)))).pair
      (Computable.snd.comp Computable.snd)
  exact Computable₂.mk <| (computable_list_map' Computable.snd hmap).of_eq fun _ ↦ by
    rw [liftCoordBox_def, mapCoordRatBox_def]

@[simp, grind =]
theorem evalRatBox_liftCoordBox (j : ℕ) (F : (ℕ × ℕ × List Bool) → ℝ)
    (B : RatBox (ℕ × List Bool)) :
    evalRatBox F (liftCoordBox j B) ↔ evalRatBox (fun p ↦ F (p.1, j, p.2)) B := by
  rw [liftCoordBox_def, evalRatBox_mapCoordRatBox]; rfl

/-- Decidable check that every bound of `B` beyond time `t` (`t < b.1.1`) holds at `0`. -/
def zeroSatTail (t : ℕ) (B : RatBox (ℕ × List Bool)) : Bool :=
  B.all fun b ↦ decide (b.1.1 ≤ t) ||
    ((b.2.1.all fun l ↦ decide (l < 0)) && (b.2.2.all fun u ↦ decide (0 < u)))

/-- Definitional unfolding of `zeroSatTail`. -/
theorem zeroSatTail_def (t : ℕ) (B : RatBox (ℕ × List Bool)) :
    zeroSatTail t B = B.all fun b ↦ decide (b.1.1 ≤ t) ||
      ((b.2.1.all fun l ↦ decide (l < 0)) && (b.2.2.all fun u ↦ decide (0 < u))) := by rfl

/-- Filter a box `B` on `ℕ × List Bool` to constraints with time coordinate `≤ t`. -/
def restrictHorizonBox (t : ℕ) (B : RatBox (ℕ × List Bool)) : RatBox (ℕ × List Bool) :=
  B.filter fun b ↦ decide (b.1.1 ≤ t)

/-- Definitional unfolding of `restrictHorizonBox`. -/
theorem restrictHorizonBox_def (t : ℕ) (B : RatBox (ℕ × List Bool)) :
    restrictHorizonBox t B = B.filter fun b ↦ decide (b.1.1 ≤ t) := by rfl

/-- Uniform computability of `zeroSatTail` in `(t, B)`. -/
theorem computable₂_zeroSatTail : Computable₂ zeroSatTail := by
  let Z := (ℕ × RatBox (ℕ × List Bool)) × RatBound (ℕ × List Bool)
  have hle : Computable fun z : Z ↦ decide (z.2.1.1 ≤ z.1.1) :=
    Primrec.nat_le.decide.to_comp.comp
      (Computable.fst.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.fst)
  have hlo : Computable fun z : Z ↦ z.2.2.1.all fun l ↦ decide (l < 0) :=
    computable_option_all (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_rat_lt_bool Computable.snd (Computable.const (0 : ℚ)))
  have hhi : Computable fun z : Z ↦ z.2.2.2.all fun u ↦ decide (0 < u) :=
    computable_option_all (Computable.snd.comp (Computable.snd.comp Computable.snd))
      (computable_rat_lt_bool (Computable.const (0 : ℚ)) Computable.snd)
  have hbound : Computable fun z : Z ↦ decide (z.2.1.1 ≤ z.1.1) ||
      ((z.2.2.1.all fun l ↦ decide (l < 0)) && (z.2.2.2.all fun u ↦ decide (0 < u))) :=
    Primrec.or.to_comp.comp hle (Primrec.and.to_comp.comp hlo hhi)
  exact Computable₂.mk <| (computable_list_all Computable.snd hbound).of_eq fun _ ↦ rfl

/-- Uniform computability of `restrictHorizonBox` in `(t, B)`. -/
theorem computable₂_restrictHorizonBox : Computable₂ restrictHorizonBox := by
  have hle : Computable fun z : (ℕ × RatBox (ℕ × List Bool)) × RatBound (ℕ × List Bool) ↦
      decide (z.2.1.1 ≤ z.1.1) :=
    Primrec.nat_le.decide.to_comp.comp
      (Computable.fst.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.fst)
  exact Computable₂.mk <| (computable_list_filter Computable.snd hle).of_eq fun _ ↦ rfl

/-- Equivalence between `evalRatBox (approxAt L) B` (for `L` of length `t + 1` given by `F`) and
`zeroSatTail t B = true ∧ evalRatBox F (liftCoordBox j (restrictHorizonBox t B))`. -/
theorem evalRatBox_approxAt_ofFn_iff (t j : ℕ) (F : (ℕ × ℕ × List Bool) → ℝ)
    (B : RatBox (ℕ × List Bool)) :
    evalRatBox (approxAt (List.ofFn fun r : Fin (t + 1) ↦ fun τ ↦ F (r.1, j, τ))) B ↔
      zeroSatTail t B = true ∧ evalRatBox F (liftCoordBox j (restrictHorizonBox t B)) := by
  let L := List.ofFn fun r : Fin (t + 1) ↦ fun τ ↦ F (r.1, j, τ)
  have hL_eq : ∀ p : ℕ × List Bool, approxAt L p = if p.1 ≤ t then F (p.1, j, p.2) else 0 := by
    rintro ⟨r, τ⟩
    by_cases hr : r ≤ t
    · have hlt : r < t + 1 := Nat.lt_succ_of_le hr
      simpa [L, hr] using approxAt_ofFn_fin (fun s : Fin (t + 1) ↦ fun τ ↦ F (s.1, j, τ))
        ⟨r, hlt⟩ τ
    · have hle : L.length ≤ r := by simp [L]; omega
      simp [hr, approxAt_of_le hle τ]
  rw [evalRatBox_liftCoordBox]
  simp only [evalRatBox_iff, zeroSatTail_def, List.all_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, restrictHorizonBox_def,
    List.mem_filter]
  refine ⟨fun h ↦ ⟨fun b hb ↦ ?_, fun b ⟨hb, hbt⟩ ↦ ?_⟩, fun ⟨htail, hres⟩ b hb ↦ ?_⟩
  · by_cases hbt : b.1.1 ≤ t
    · exact Or.inl hbt
    · right
      have h0 := evalRatBound_iff.mp (h b hb)
      rw [hL_eq b.1] at h0
      split_ifs at h0
      exact ⟨fun l hl ↦ by exact_mod_cast h0.1 l hl,
        fun u hu ↦ by exact_mod_cast h0.2 u hu⟩
  · have hb_eval := evalRatBound_iff.mp (h b hb)
    rw [hL_eq b.1] at hb_eval
    split_ifs at hb_eval
    exact evalRatBound_iff.mpr hb_eval
  · rw [evalRatBound_iff, hL_eq b.1]
    split_ifs with hbt
    · exact evalRatBound_iff.mp (hres b ⟨hb, hbt⟩)
    · rcases htail b hb with hle | ⟨hlo, hhi⟩
      · exact absurd hle hbt
      · exact ⟨fun l hl ↦ by exact_mod_cast hlo l hl, fun u hu ↦ by exact_mod_cast hhi u hu⟩

/-- Open box forcing `qs[j] < F (r, j, τ)` for `j < k`. -/
def sumGtBox (r : ℕ) (τ : List Bool) (k : ℕ) (qs : List ℚ) : RatBox (ℕ × ℕ × List Bool) :=
  (List.range k).map fun j ↦ ((r, j, τ), some (qs.getD j 0), none)

/-- Definitional unfolding of `sumGtBox`. -/
theorem sumGtBox_def (r : ℕ) (τ : List Bool) (k : ℕ) (qs : List ℚ) :
    sumGtBox r τ k qs = (List.range k).map fun j ↦ ((r, j, τ), some (qs.getD j 0), none) := by
  rfl

/-- `REPred` rational open-box witness predicate for `(c : ℝ) < ∑ j : Fin k, F (r, j.1, τ)`. -/
def sumGtBoxPred (r : ℕ) (τ : List Bool) (k : ℕ) (c : ℚ)
    (B : RatBox (ℕ × ℕ × List Bool)) : Prop :=
  ∃ qs : List ℚ, qs.length = k ∧ c < qs.sum ∧ B = sumGtBox r τ k qs

/-- Definitional unfolding of `sumGtBoxPred`. -/
theorem sumGtBoxPred_def (r : ℕ) (τ : List Bool) (k : ℕ) (c : ℚ)
    (B : RatBox (ℕ × ℕ × List Bool)) :
    sumGtBoxPred r τ k c B =
      (∃ qs : List ℚ, qs.length = k ∧ c < qs.sum ∧ B = sumGtBox r τ k qs) := by rfl

@[grind =]
theorem sumGtBoxPred_iff {r : ℕ} {τ : List Bool} {k : ℕ} {c : ℚ}
    {B : RatBox (ℕ × ℕ × List Bool)} :
    sumGtBoxPred r τ k c B ↔
      ∃ qs : List ℚ, qs.length = k ∧ c < qs.sum ∧ B = sumGtBox r τ k qs := by rfl

private lemma sum_eq_sum_getD {k : ℕ} {qs : List ℚ} (hlen : qs.length = k) :
    (qs.sum : ℝ) = ∑ j : Fin k, (qs.getD j.1 0 : ℝ) := by
  have hof : qs = List.ofFn fun j : Fin k ↦ qs.getD j.1 0 :=
    List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ by simp [List.getD_eq_getElem?_getD, hi₁]
  conv_lhs => rw [hof]
  simp only [List.sum_ofFn, Rat.cast_sum]

/-- Exact open-box union representation of `{F | (c : ℝ) < ∑ j : Fin k, F (r, j.1, τ)}`. -/
theorem setOf_sumGt_eq_iUnion_sumGtBoxPred (r : ℕ) (τ : List Bool) (k : ℕ) (c : ℚ) :
    {F : (ℕ × ℕ × List Bool) → ℝ | (c : ℝ) < ∑ j : Fin k, F (r, j.1, τ)} =
      ⋃ (B : RatBox (ℕ × ℕ × List Bool)) (_ : sumGtBoxPred r τ k c B),
        {F : (ℕ × ℕ × List Bool) → ℝ | evalRatBox F B} := by
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, sumGtBoxPred_iff]
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlt
      exact ⟨sumGtBox r τ 0 [], ⟨[], rfl, by exact_mod_cast hlt, rfl⟩, by simp [sumGtBox_def]⟩
    | succ k' =>
      have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) + 1 := by positivity
      let δ : ℝ := ((∑ j : Fin (k' + 1), F (r, j.1, τ)) - (c : ℝ)) / (((k' + 1 : ℕ) : ℝ) + 1)
      have hex : ∀ j : Fin (k' + 1),
          ∃ q : ℚ, F (r, j.1, τ) - δ < (q : ℝ) ∧ (q : ℝ) < F (r, j.1, τ) :=
        fun j ↦ exists_rat_btwn (sub_lt_self _ (div_pos (sub_pos.mpr hlt) hkpos))
      classical
      let qOf (j : Fin (k' + 1)) : ℚ := Classical.choose (hex j)
      let qs : List ℚ := List.ofFn qOf
      have hqs_sum : (c : ℝ) < (qs.sum : ℝ) := by
        have hsum_cast : (qs.sum : ℝ) = ∑ j : Fin (k' + 1), (qOf j : ℝ) := by
          simp only [qs, List.sum_ofFn, Rat.cast_sum]
        have hsum_lo := Finset.sum_lt_sum (fun j _ ↦ (Classical.choose_spec (hex j)).1.le)
          ⟨0, Finset.mem_univ _, (Classical.choose_spec (hex 0)).1⟩
        have hkδ : ((k' + 1 : ℕ) : ℝ) * δ < (∑ j : Fin (k' + 1), F (r, j.1, τ)) - (c : ℝ) := by
          dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ hkpos]; nlinarith [sub_pos.mpr hlt]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_lo
        linarith
      refine ⟨sumGtBox r τ (k' + 1) qs, ⟨qs, List.length_ofFn, Rat.cast_lt.mp hqs_sum, rfl⟩, ?_⟩
      rw [sumGtBox_def, evalRatBox_iff]; rintro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hj
      have hget : qs.getD j 0 = qOf ⟨j, hj⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [qs, hj]),
          Option.getD_some]
        simp only [qs, List.getElem_ofFn]
      rw [evalRatBound_mk, hget]
      exact ⟨fun l hl ↦ by cases hl; exact (Classical.choose_spec (hex ⟨j, hj⟩)).2,
        fun _ h ↦ nomatch h⟩
  · rintro ⟨B, ⟨qs, hlen, hsum, rfl⟩, heval⟩
    rw [sumGtBox_def, evalRatBox_iff] at heval
    refine (Rat.cast_lt.mpr hsum).trans_le ?_
    rw [sum_eq_sum_getD hlen]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := (evalRatBound_mk F (r, j.1, τ) (some (qs.getD j.1 0)) none).mp
      (heval _ (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩))
    exact (hj.1 _ rfl).le

/-- Uniform `REPred` decidability of `sumGtBoxPred` in `((r, τ, k, c), B)`. -/
theorem rePred_sumGtBoxPred :
    REPred fun p : (ℕ × List Bool × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool) ↦
      sumGtBoxPred p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  let Z := ((ℕ × List Bool × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool)) × List ℚ
  have hlen : ComputablePred fun z : Z ↦ z.2.length = z.1.1.2.2.1 :=
    computablePred_eq (Computable.list_length.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp Computable.fst))))
  have hsum : ComputablePred fun z : Z ↦ z.1.1.2.2.2 < z.2.sum :=
    computablePred_rat_lt_of
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp Computable.fst))))
      (computable_ratListSum.comp Computable.snd)
  have hrange : Computable fun z : Z ↦ List.range z.1.1.2.2.1 :=
    Primrec.list_range.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp Computable.fst))))
  have hitem : Computable fun q : Z × ℕ ↦
      (((q.1.1.1.1, q.2, q.1.1.1.2.1), some (q.1.2.getD q.2 0), none) :
        RatBound (ℕ × ℕ × List Bool)) :=
    ((Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
      (Computable.snd.pair
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst)))))).pair
      ((Primrec.option_some.to_comp.comp
        ((Primrec.list_getD (0 : ℚ)).to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd)).pair
        (Computable.const (none : Option ℚ)))
  have hbox : Computable fun z : Z ↦ sumGtBox z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.2 :=
    (computable_list_map' hrange hitem).of_eq fun _ ↦ rfl
  have heq : ComputablePred fun z : Z ↦
      z.1.2 = sumGtBox z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.2 :=
    computablePred_eq (Computable.snd.comp Computable.fst) hbox
  exact rePred_exists ((hlen.and (hsum.and heq)).to_re)

private lemma list_inits_eq_map_take (σ : List Bool) :
    σ.inits = (List.range (σ.length + 1)).map (σ.take ·) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ _
    simp [List.getElem_inits]

private lemma computable_listInits : Computable (List.inits : List Bool → List (List Bool)) := by
  have hrange : Computable fun σ : List Bool ↦ List.range (σ.length + 1) :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.list_length)
  exact (computable_list_map' hrange
    (Primrec.list_take.to_comp.comp Computable.snd Computable.fst)).of_eq fun σ ↦
      (list_inits_eq_map_take σ).symm

private lemma computable_listZip {α β : Type*} [Primcodable α] [Primcodable β]
    (a₀ : α) (b₀ : β) : Computable₂ (List.zip : List α → List β → List (α × β)) := by
  have hmin : Computable fun p : List α × List β ↦ min p.1.length p.2.length :=
    Primrec.nat_min.to_comp.comp (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp Computable.snd)
  have hget : Computable fun q : (List α × List β) × ℕ ↦
      (q.1.1.getD q.2 a₀, q.1.2.getD q.2 b₀) :=
    ((Primrec.list_getD a₀).to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd).pair
      ((Primrec.list_getD b₀).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)
  refine Computable₂.mk <|
    (computable_list_map' (Primrec.list_range.to_comp.comp hmin) hget).of_eq fun ⟨l₁, l₂⟩ ↦ ?_
  apply List.ext_getElem
  · simp
  · intro i h₁ _
    simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
    have hi₁ : i < l₁.length := by simp at h₁; omega
    have hi₂ : i < l₂.length := by simp at h₁; omega
    simp [List.getD_eq_getElem?_getD, hi₁, hi₂]

/-- Open box forcing `F (r, j, τ) < qs[j]` for `j < k`. -/
def sumLtBox (r : ℕ) (τ : List Bool) (k : ℕ) (qs : List ℚ) : RatBox (ℕ × ℕ × List Bool) :=
  (List.range k).map fun j ↦ ((r, j, τ), none, some (qs.getD j 0))

/-- Definitional unfolding of `sumLtBox`. -/
theorem sumLtBox_def (r : ℕ) (τ : List Bool) (k : ℕ) (qs : List ℚ) :
    sumLtBox r τ k qs = (List.range k).map fun j ↦ ((r, j, τ), none, some (qs.getD j 0)) := by
  rfl

private lemma exists_sumLtBox_of_sum_lt {r : ℕ} {τ : List Bool} {k : ℕ} {d : ℚ}
    {F : (ℕ × ℕ × List Bool) → ℝ} (hlt : ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ)) :
    ∃ qs : List ℚ, qs.length = k ∧ qs.sum < d ∧ evalRatBox F (sumLtBox r τ k qs) := by
  cases k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlt
    exact ⟨[], rfl, by exact_mod_cast hlt, by simp [sumLtBox_def]⟩
  | succ k' =>
    have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) + 1 := by positivity
    let δ : ℝ := ((d : ℝ) - ∑ j : Fin (k' + 1), F (r, j.1, τ)) / (((k' + 1 : ℕ) : ℝ) + 1)
    have hex : ∀ j : Fin (k' + 1),
        ∃ q : ℚ, F (r, j.1, τ) < (q : ℝ) ∧ (q : ℝ) < F (r, j.1, τ) + δ :=
      fun j ↦ exists_rat_btwn (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hlt) hkpos))
    classical
    let qOf (j : Fin (k' + 1)) : ℚ := Classical.choose (hex j)
    let qs : List ℚ := List.ofFn qOf
    have hqs_sum : (qs.sum : ℝ) < (d : ℝ) := by
      have hsum_cast : (qs.sum : ℝ) = ∑ j : Fin (k' + 1), (qOf j : ℝ) := by
        simp only [qs, List.sum_ofFn, Rat.cast_sum]
      have hsum_hi := Finset.sum_lt_sum (fun j _ ↦ (Classical.choose_spec (hex j)).2.le)
        ⟨0, Finset.mem_univ _, (Classical.choose_spec (hex 0)).2⟩
      have hkδ : ((k' + 1 : ℕ) : ℝ) * δ < (d : ℝ) - ∑ j : Fin (k' + 1), F (r, j.1, τ) := by
        dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ hkpos]; nlinarith [sub_pos.mpr hlt]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_hi
      linarith
    refine ⟨qs, List.length_ofFn, Rat.cast_lt.mp hqs_sum, ?_⟩
    rw [sumLtBox_def, evalRatBox_iff]; rintro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hj
    have hget : qs.getD j 0 = qOf ⟨j, hj⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [qs, hj]),
        Option.getD_some]
      simp only [qs, List.getElem_ofFn]
    rw [evalRatBound_mk, hget]
    exact ⟨(fun _ h ↦ nomatch h),
      fun u hu ↦ by cases hu; exact (Classical.choose_spec (hex ⟨j, hj⟩)).1⟩

private lemma sum_lt_of_evalRatBox_sumLtBox {r : ℕ} {τ : List Bool} {k : ℕ} {d : ℚ}
    {F : (ℕ × ℕ × List Bool) → ℝ} {qs : List ℚ} (hlen : qs.length = k) (hsum : qs.sum < d)
    (heval : evalRatBox F (sumLtBox r τ k qs)) :
    ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ) := by
  rw [sumLtBox_def, evalRatBox_iff] at heval
  refine lt_of_le_of_lt ?_ (Rat.cast_lt.mpr hsum)
  rw [sum_eq_sum_getD hlen]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (evalRatBound_mk F (r, j.1, τ) none (some (qs.getD j.1 0))).mp
    (heval _ (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩))
  exact (hj.2 _ rfl).le

/-- Open box witnessing that every prefix `τ ∈ σ.inits` fails to catch `d` at round `r`. -/
def notCatchBox (r : ℕ) (σ : List Bool) (k : ℕ) (qss : List (List ℚ)) :
    RatBox (ℕ × ℕ × List Bool) :=
  ((List.zip σ.inits qss).map fun p ↦ sumLtBox r p.1 k p.2).flatten

/-- Definitional unfolding of `notCatchBox`. -/
theorem notCatchBox_def (r : ℕ) (σ : List Bool) (k : ℕ) (qss : List (List ℚ)) :
    notCatchBox r σ k qss =
      ((List.zip σ.inits qss).map fun p ↦ sumLtBox r p.1 k p.2).flatten := by rfl

/-- `REPred` rational open-box witness predicate for
`∀ τ <+: σ, ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ)`. -/
def notCatchBoxPred (r : ℕ) (σ : List Bool) (k : ℕ) (d : ℚ)
    (B : RatBox (ℕ × ℕ × List Bool)) : Prop :=
  ∃ qss : List (List ℚ), qss.length = σ.inits.length ∧
    (∀ qs ∈ qss, qs.length = k ∧ qs.sum < d) ∧ B = notCatchBox r σ k qss

/-- Definitional unfolding of `notCatchBoxPred`. -/
theorem notCatchBoxPred_def (r : ℕ) (σ : List Bool) (k : ℕ) (d : ℚ)
    (B : RatBox (ℕ × ℕ × List Bool)) :
    notCatchBoxPred r σ k d B =
      (∃ qss : List (List ℚ), qss.length = σ.inits.length ∧
        (∀ qs ∈ qss, qs.length = k ∧ qs.sum < d) ∧ B = notCatchBox r σ k qss) := by rfl

@[grind =]
theorem notCatchBoxPred_iff {r : ℕ} {σ : List Bool} {k : ℕ} {d : ℚ}
    {B : RatBox (ℕ × ℕ × List Bool)} :
    notCatchBoxPred r σ k d B ↔
      ∃ qss : List (List ℚ), qss.length = σ.inits.length ∧
        (∀ qs ∈ qss, qs.length = k ∧ qs.sum < d) ∧ B = notCatchBox r σ k qss := by rfl

/-- Exact open-box union representation of `{F | ∀ τ <+: σ, ∑ j : Fin k, F (r, j.1, τ) < d}`. -/
theorem setOf_forall_prefix_sum_lt_eq_iUnion_notCatchBoxPred
    (r : ℕ) (σ : List Bool) (k : ℕ) (d : ℚ) :
    {F : (ℕ × ℕ × List Bool) → ℝ |
        ∀ τ : List Bool, τ <+: σ → ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ)} =
      ⋃ (B : RatBox (ℕ × ℕ × List Bool)) (_ : notCatchBoxPred r σ k d B),
        {F : (ℕ × ℕ × List Bool) → ℝ | evalRatBox F B} := by
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, notCatchBoxPred_iff]
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · classical
    let wit (τ : List Bool) : List ℚ :=
      if h : ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ) then
        Classical.choose (exists_sumLtBox_of_sum_lt h)
      else []
    let qss : List (List ℚ) := σ.inits.map wit
    have hwit : ∀ τ ∈ σ.inits, (wit τ).length = k ∧ (wit τ).sum < d ∧
        evalRatBox F (sumLtBox r τ k (wit τ)) := fun τ hτ ↦ by
      have h : ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ) := hlt τ ((List.mem_inits _ _).mp hτ)
      simpa [wit, h] using Classical.choose_spec (exists_sumLtBox_of_sum_lt h)
    refine ⟨notCatchBox r σ k qss, ⟨qss, List.length_map (f := wit), fun qs hqs ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hqs
      exact ⟨(hwit τ hτ).1, (hwit τ hτ).2.1⟩
    · rw [notCatchBox_def, evalRatBox_flatten]
      intro box hbox
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbox
      obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
      rw [List.length_zip] at hi
      have hi₁ : i < σ.inits.length := Nat.lt_of_lt_of_le hi (min_le_left _ _)
      have hi₂ : i < qss.length := Nat.lt_of_lt_of_le hi (min_le_right _ _)
      have hpeq : p = (σ.inits[i], qss[i]) := by
        simpa [List.getElem_zip] using hp_eq.symm
      rw [hpeq]
      have hqeq : qss[i] = wit σ.inits[i] := by simp [qss]
      rw [hqeq]
      exact (hwit σ.inits[i] (List.getElem_mem hi₁)).2.2
  · rintro ⟨B, ⟨qss, hlen, hqss, rfl⟩, heval⟩ τ hpref
    have hτ : τ ∈ σ.inits := (List.mem_inits _ _).mpr hpref
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    have hiq : i < qss.length := by omega
    have hzip_mem : (σ.inits[i], qss[i]) ∈ List.zip σ.inits qss := by
      have hlt : i < (List.zip σ.inits qss).length := by rw [List.length_zip]; exact lt_min hi hiq
      have hget : (List.zip σ.inits qss)[i] = (σ.inits[i], qss[i]) := by simp
      rw [← hget]; exact List.getElem_mem hlt
    have hbox_mem : sumLtBox r σ.inits[i] k qss[i] ∈
        (List.zip σ.inits qss).map fun p ↦ sumLtBox r p.1 k p.2 :=
      List.mem_map.mpr ⟨_, hzip_mem, rfl⟩
    rw [notCatchBox_def, evalRatBox_flatten] at heval
    have hmem_qss := hqss qss[i] (List.getElem_mem hiq)
    exact sum_lt_of_evalRatBox_sumLtBox hmem_qss.1 hmem_qss.2 (heval _ hbox_mem)

private lemma computable_sumLtBox :
    Computable fun p : (ℕ × List Bool × ℕ) × List ℚ ↦
      sumLtBox p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let S := (ℕ × List Bool × ℕ) × List ℚ
  have hrange : Computable fun p : S ↦ List.range p.1.2.2 :=
    Primrec.list_range.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hr : Computable fun q : S × ℕ ↦ q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hτ : Computable fun q : S × ℕ ↦ q.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hq : Computable fun q : S × ℕ ↦ q.1.2.getD q.2 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp
      (Computable.snd.comp Computable.fst) Computable.snd
  have hitem : Computable fun q : S × ℕ ↦
      (((q.1.1.1, q.2, q.1.1.2.1), (none : Option ℚ), some (q.1.2.getD q.2 0)) :
        RatBound (ℕ × ℕ × List Bool)) :=
    (hr.pair (Computable.snd.pair hτ)).pair
      ((Computable.const (none : Option ℚ)).pair (Primrec.option_some.to_comp.comp hq))
  exact (computable_list_map' hrange hitem).of_eq fun _ ↦ rfl

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    (p : β → Prop) {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred fun a ↦ p (f a) :=
  Partrec.comp hp hf

private lemma rePred_comp_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (q : α → Prop)
    (hp : REPred p) (hf : Computable f) (heq : ∀ a, q a ↔ p (f a)) :
    REPred q :=
  (rePred_comp p hp hf).of_eq fun a ↦ (heq a).symm

private lemma rePred_exists_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α × β → Prop} (q : α → Prop)
    (hp : REPred p) (heq : ∀ a, q a ↔ ∃ b : β, p (a, b)) :
    REPred q :=
  (rePred_exists (p := fun a b ↦ p (a, b)) hp).of_eq fun a ↦ (heq a).symm

private lemma computable_notCatchBox :
    Computable fun p : (ℕ × List Bool × ℕ) × List (List ℚ) ↦
      notCatchBox p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let S := (ℕ × List Bool × ℕ) × List (List ℚ)
  have hσ : Computable fun p : S ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hzip : Computable fun p : S ↦ List.zip p.1.2.1.inits p.2 :=
    (computable_listZip ([] : List Bool) ([] : List ℚ)).comp
      (computable_listInits.comp hσ) Computable.snd
  have harg : Computable fun q : S × (List Bool × List ℚ) ↦
      ((q.1.1.1, q.2.1, q.1.1.2.2), q.2.2) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.fst.comp Computable.snd).pair
        (Computable.snd.comp (Computable.snd.comp
          (Computable.fst.comp Computable.fst))))).pair
      (Computable.snd.comp Computable.snd)
  have hitem0 := computable_sumLtBox.comp harg
  have hitem : Computable fun q : S × (List Bool × List ℚ) ↦
      sumLtBox q.1.1.1 q.2.1 q.1.1.2.2 q.2.2 :=
    hitem0.of_eq fun _ ↦ rfl
  have hmap0 := computable_list_map' hzip hitem
  have hmap : Computable fun p : S ↦
      (List.zip p.1.2.1.inits p.2).map fun b ↦ sumLtBox p.1.1 b.1 p.1.2.2 b.2 :=
    hmap0.of_eq fun _ ↦ rfl
  have hflat0 := computable_list_flatten.comp hmap
  exact hflat0.of_eq fun _ ↦ rfl

private lemma computable_qssCheck :
    Computable fun p : (ℕ × ℚ) × List (List ℚ) ↦
      p.2.all fun qs ↦ decide (qs.length = p.1.1) && decide (qs.sum < p.1.2) := by
  let S := (ℕ × ℚ) × List (List ℚ)
  have hitem : Computable fun q : S × List ℚ ↦
      decide (q.2.length = q.1.1.1) && decide (q.2.sum < q.1.1.2) :=
    Primrec.and.to_comp.comp
      (computable_eq_bool (Computable.list_length.comp Computable.snd)
        (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      (computable_rat_lt_bool (computable_ratListSum.comp Computable.snd)
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  exact computable_list_all Computable.snd hitem

/-- Uniform `REPred` decidability of `notCatchBoxPred` in `((r, σ, k, d), B)`. -/
theorem rePred_notCatchBoxPred :
    REPred fun p : (ℕ × List Bool × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool) ↦
      notCatchBoxPred p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  let Z := ((ℕ × List Bool × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool)) × List (List ℚ)
  have hr : Computable fun z : Z ↦ z.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hσ : Computable fun z : Z ↦ z.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hk : Computable fun z : Z ↦ z.1.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst)))
  have hd : Computable fun z : Z ↦ z.1.1.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst)))
  have hlen : ComputablePred fun z : Z ↦ z.2.length = z.1.1.2.1.inits.length :=
    computablePred_eq (Computable.list_length.comp Computable.snd)
      (Computable.list_length.comp (computable_listInits.comp hσ))
  have hqs_all : ComputablePred fun z : Z ↦
      (z.2.all fun qs ↦ decide (qs.length = z.1.1.2.2.1) &&
        decide (qs.sum < z.1.1.2.2.2)) = true :=
    computablePred_eq
      ((computable_qssCheck.comp ((hk.pair hd).pair Computable.snd)).of_eq fun _ ↦ rfl)
      (Computable.const true)
  have hqs : ComputablePred fun z : Z ↦
      ∀ qs ∈ z.2, qs.length = z.1.1.2.2.1 ∧ qs.sum < z.1.1.2.2.2 :=
    hqs_all.of_eq fun z ↦ by
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hbox : Computable fun z : Z ↦ notCatchBox z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.2 :=
    (computable_notCatchBox.comp ((hr.pair (hσ.pair hk)).pair Computable.snd)).of_eq fun _ ↦ rfl
  have heq : ComputablePred fun z : Z ↦
      z.1.2 = notCatchBox z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.2 :=
    computablePred_eq (Computable.snd.comp Computable.fst) hbox
  exact rePred_exists_iff _ (hlen.and (hqs.and heq)).to_re fun _ ↦ notCatchBoxPred_iff

/-- Unified `REPred` predicate enumerating rational open boxes witnessing that `F` violates
approximation-class membership, prefix catching at `d`, or root bound `≤ c` on `σs`. -/
def BadOrWonBox (R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop)
    (lvl k : ℕ) (c d : ℚ) (σs : List (List Bool))
    (B : RatBox (ℕ × ℕ × List Bool)) : Prop :=
  (σs ≠ [] ∧ ∃ j < k, ∃ B₀ : RatBox (ℕ × List Bool),
    R (lvl, j, σs.length - 1, B₀) ∧
    zeroSatTail (σs.length - 1) B₀ = true ∧
    B = liftCoordBox j (restrictHorizonBox (σs.length - 1) B₀)) ∨
  (∃ r < σs.length, ∃ i ≤ r, notCatchBoxPred r (σs.getD i []) k d B) ∨
  (∃ r < σs.length, sumGtBoxPred r [] k c B)

/-- Definitional unfolding of `BadOrWonBox`. -/
theorem badOrWonBox_def (R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop)
    (lvl k : ℕ) (c d : ℚ) (σs : List (List Bool))
    (B : RatBox (ℕ × ℕ × List Bool)) :
    BadOrWonBox R lvl k c d σs B =
      ((σs ≠ [] ∧ ∃ j < k, ∃ B₀ : RatBox (ℕ × List Bool),
        R (lvl, j, σs.length - 1, B₀) ∧
        zeroSatTail (σs.length - 1) B₀ = true ∧
        B = liftCoordBox j (restrictHorizonBox (σs.length - 1) B₀)) ∨
      (∃ r < σs.length, ∃ i ≤ r, notCatchBoxPred r (σs.getD i []) k d B) ∨
      (∃ r < σs.length, sumGtBoxPred r [] k c B)) := by rfl

@[grind =]
theorem badOrWonBox_iff {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvl k : ℕ} {c d : ℚ} {σs : List (List Bool)}
    {B : RatBox (ℕ × ℕ × List Bool)} :
    BadOrWonBox R lvl k c d σs B ↔
      (σs ≠ [] ∧ ∃ j < k, ∃ B₀ : RatBox (ℕ × List Bool),
        R (lvl, j, σs.length - 1, B₀) ∧
        zeroSatTail (σs.length - 1) B₀ = true ∧
        B = liftCoordBox j (restrictHorizonBox (σs.length - 1) B₀)) ∨
      (∃ r < σs.length, ∃ i ≤ r, notCatchBoxPred r (σs.getD i []) k d B) ∨
      (∃ r < σs.length, sumGtBoxPred r [] k c B) := by rfl

private lemma rePred_badOrWon_branch1 {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    (hR : REPred R) :
    REPred fun p : (ℕ × ℕ × ℕ) × RatBox (ℕ × ℕ × List Bool) ↦
      ∃ w : ℕ × RatBox (ℕ × List Bool),
        w.1 < p.1.2.1 ∧ R (p.1.1, w.1, p.1.2.2, w.2) ∧
          zeroSatTail p.1.2.2 w.2 = true ∧
          p.2 = liftCoordBox w.1 (restrictHorizonBox p.1.2.2 w.2) := by
  let Z := ((ℕ × ℕ × ℕ) × RatBox (ℕ × ℕ × List Bool)) × (ℕ × RatBox (ℕ × List Bool))
  have hjk : ComputablePred fun z : Z ↦ z.2.1 < z.1.1.2.1 :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).computablePred
  have ht : Computable fun z : Z ↦ z.1.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hR' : REPred fun z : Z ↦ R (z.1.1.1, z.2.1, z.1.1.2.2, z.2.2) :=
    rePred_comp R hR
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.fst.comp Computable.snd).pair
          (ht.pair (Computable.snd.comp Computable.snd))))
  have htail : ComputablePred fun z : Z ↦ zeroSatTail z.1.1.2.2 z.2.2 = true :=
    computablePred_eq (computable₂_zeroSatTail.comp ht (Computable.snd.comp Computable.snd))
      (Computable.const true)
  have hbox : ComputablePred fun z : Z ↦
      z.1.2 = liftCoordBox z.2.1 (restrictHorizonBox z.1.1.2.2 z.2.2) :=
    computablePred_eq (Computable.snd.comp Computable.fst)
      (computable₂_liftCoordBox.comp (Computable.fst.comp Computable.snd)
        (computable₂_restrictHorizonBox.comp ht (Computable.snd.comp Computable.snd)))
  exact rePred_exists (rePred_and hjk.to_re (rePred_and hR' (htail.and hbox).to_re))

private lemma rePred_badOrWon_branch2 :
    REPred fun p : (List (List Bool) × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool) ↦
      ∃ w : ℕ × ℕ, w.1 < p.1.1.length ∧ w.2 ≤ w.1 ∧
        notCatchBoxPred w.1 (p.1.1.getD w.2 []) p.1.2.1 p.1.2.2 p.2 := by
  let Z := ((List (List Bool) × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool)) × (ℕ × ℕ)
  have hr : ComputablePred fun z : Z ↦ z.2.1 < z.1.1.1.length :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).computablePred
  have hi : ComputablePred fun z : Z ↦ z.2.2 ≤ z.2.1 :=
    (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).computablePred
  have hσi : Computable fun z : Z ↦ z.1.1.1.getD z.2.2 [] :=
    (Primrec.list_getD ([] : List Bool)).to_comp.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.snd)
  have hk : Computable fun z : Z ↦ z.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hd : Computable fun z : Z ↦ z.1.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hnc : REPred fun z : Z ↦
      notCatchBoxPred z.2.1 (z.1.1.1.getD z.2.2 []) z.1.1.2.1 z.1.1.2.2 z.1.2 :=
    rePred_comp_iff _ rePred_notCatchBoxPred
      (((Computable.fst.comp Computable.snd).pair (hσi.pair (hk.pair hd))).pair
        (Computable.snd.comp Computable.fst))
      fun _ ↦ Iff.rfl
  exact rePred_exists_iff _ (rePred_and hr.to_re (rePred_and hi.to_re hnc)) fun _ ↦ Iff.rfl

private lemma rePred_badOrWon_branch3 :
    REPred fun p : (ℕ × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool) ↦
      ∃ r : ℕ, r < p.1.1 ∧ sumGtBoxPred r [] p.1.2.1 p.1.2.2 p.2 := by
  let Z := ((ℕ × ℕ × ℚ) × RatBox (ℕ × ℕ × List Bool)) × ℕ
  have hr : ComputablePred fun z : Z ↦ z.2 < z.1.1.1 :=
    (Primrec.nat_lt.comp Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).computablePred
  have hk : Computable fun z : Z ↦ z.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hc : Computable fun z : Z ↦ z.1.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hsg : REPred fun z : Z ↦ sumGtBoxPred z.2 [] z.1.1.2.1 z.1.1.2.2 z.1.2 :=
    rePred_comp_iff _ rePred_sumGtBoxPred
      ((Computable.snd.pair ((Computable.const ([] : List Bool)).pair (hk.pair hc))).pair
        (Computable.snd.comp Computable.fst))
      fun _ ↦ Iff.rfl
  exact rePred_exists_iff _ (rePred_and hr.to_re hsg) fun _ ↦ Iff.rfl

/-- Uniform `REPred` decidability of `BadOrWonBox R` whenever `R` is `REPred`. -/
theorem rePred_badOrWonBox {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R) :
    REPred fun p : (ℕ × ℕ × ℚ × ℚ × List (List Bool)) × RatBox (ℕ × ℕ × List Bool) ↦
      BadOrWonBox R p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 := by
  let Q := (ℕ × ℕ × ℚ × ℚ × List (List Bool)) × RatBox (ℕ × ℕ × List Bool)
  have hlvl : Computable fun q : Q ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hk : Computable fun q : Q ↦ q.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hc : Computable fun q : Q ↦ q.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hd : Computable fun q : Q ↦ q.1.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.fst)))
  have hσs : Computable fun q : Q ↦ q.1.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.fst)))
  have hne : ComputablePred fun q : Q ↦ q.1.2.2.2.2 ≠ [] :=
    (computablePred_eq (Computable.list_length.comp hσs) (Computable.const 0)).not.of_eq
      fun q ↦ by simp
  have ht : Computable fun q : Q ↦ q.1.2.2.2.2.length - 1 :=
    Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hσs) (Computable.const 1)
  have h1 : REPred fun q : Q ↦
      q.1.2.2.2.2 ≠ [] ∧ ∃ j < q.1.2.1, ∃ B₀ : RatBox (ℕ × List Bool),
        R (q.1.1, j, q.1.2.2.2.2.length - 1, B₀) ∧
        zeroSatTail (q.1.2.2.2.2.length - 1) B₀ = true ∧
        q.2 = liftCoordBox j (restrictHorizonBox (q.1.2.2.2.2.length - 1) B₀) := by
    have hb1 := rePred_comp_iff
      (fun q : Q ↦ ∃ w : ℕ × RatBox (ℕ × List Bool),
        w.1 < q.1.2.1 ∧ R (q.1.1, w.1, q.1.2.2.2.2.length - 1, w.2) ∧
          zeroSatTail (q.1.2.2.2.2.length - 1) w.2 = true ∧
          q.2 = liftCoordBox w.1 (restrictHorizonBox (q.1.2.2.2.2.length - 1) w.2))
      (rePred_badOrWon_branch1 hR)
      ((hlvl.pair (hk.pair ht)).pair Computable.snd)
      fun _ ↦ Iff.rfl
    exact (rePred_and hne.to_re hb1).of_eq fun q ↦
      ⟨fun ⟨hne', ⟨j, B₀⟩, hj, hR0, ht0, hB⟩ ↦ ⟨hne', j, hj, B₀, hR0, ht0, hB⟩,
       fun ⟨hne', j, hj, B₀, hR0, ht0, hB⟩ ↦ ⟨hne', ⟨j, B₀⟩, hj, hR0, ht0, hB⟩⟩
  have h2 : REPred fun q : Q ↦
      ∃ r < q.1.2.2.2.2.length, ∃ i ≤ r,
        notCatchBoxPred r (q.1.2.2.2.2.getD i []) q.1.2.1 q.1.2.2.2.1 q.2 := by
    have hb2 := rePred_comp_iff
      (fun q : Q ↦ ∃ w : ℕ × ℕ, w.1 < q.1.2.2.2.2.length ∧ w.2 ≤ w.1 ∧
        notCatchBoxPred w.1 (q.1.2.2.2.2.getD w.2 []) q.1.2.1 q.1.2.2.2.1 q.2)
      rePred_badOrWon_branch2
      ((hσs.pair (hk.pair hd)).pair Computable.snd)
      fun _ ↦ Iff.rfl
    exact hb2.of_eq fun q ↦
      ⟨fun ⟨⟨r, i⟩, hr, hi, hnc⟩ ↦ ⟨r, hr, i, hi, hnc⟩,
       fun ⟨r, hr, i, hi, hnc⟩ ↦ ⟨⟨r, i⟩, hr, hi, hnc⟩⟩
  have h3 : REPred fun q : Q ↦
      ∃ r < q.1.2.2.2.2.length, sumGtBoxPred r [] q.1.2.1 q.1.2.2.1 q.2 :=
    rePred_comp_iff _ rePred_badOrWon_branch3
      (((Computable.list_length.comp hσs).pair (hk.pair hc)).pair Computable.snd)
      fun _ ↦ Iff.rfl
  exact (rePred_or h1 (rePred_or h2 h3)).of_eq fun p ↦ (badOrWonBox_iff).symm

/-- Closed valid-play predicate on `F : (ℕ × ℕ × List Bool) → ℝ` along enumerated strings `σs`. -/
def ValidPlayClosed {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ))) (c d : ℝ)
    (σs : List (List Bool)) (F : (ℕ × ℕ × List Bool) → ℝ) : Prop :=
  (σs ≠ [] → ∀ j : Fin k, List.ofFn (fun r : Fin σs.length ↦ fun τ ↦ F (r.1, j.1, τ)) ∈ 𝓜 j) ∧
    (∀ (r : ℕ) (hr : r < σs.length), ∀ (i : ℕ) (hi : i ≤ r),
      ∃ τ : List Bool, τ <+: σs[i]'(Nat.lt_of_le_of_lt hi hr) ∧ d ≤ ∑ j : Fin k, F (r, j.1, τ)) ∧
    (∀ r < σs.length, ∑ j : Fin k, F (r, j.1, []) ≤ c)

/-- Definitional unfolding of `ValidPlayClosed`. -/
theorem validPlayClosed_def {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ))) (c d : ℝ)
    (σs : List (List Bool)) (F : (ℕ × ℕ × List Bool) → ℝ) :
    ValidPlayClosed 𝓜 c d σs F =
      ((σs ≠ [] →
        ∀ j : Fin k, List.ofFn (fun r : Fin σs.length ↦ fun τ ↦ F (r.1, j.1, τ)) ∈ 𝓜 j) ∧
        (∀ (r : ℕ) (hr : r < σs.length), ∀ (i : ℕ) (hi : i ≤ r),
          ∃ τ : List Bool, τ <+: σs[i]'(Nat.lt_of_le_of_lt hi hr) ∧
            d ≤ ∑ j : Fin k, F (r, j.1, τ)) ∧
        (∀ r < σs.length, ∑ j : Fin k, F (r, j.1, []) ≤ c)) := by rfl

@[grind =]
theorem validPlayClosed_iff {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))} {c d : ℝ}
    {σs : List (List Bool)} {F : (ℕ × ℕ × List Bool) → ℝ} :
    ValidPlayClosed 𝓜 c d σs F ↔
      (σs ≠ [] →
        ∀ j : Fin k, List.ofFn (fun r : Fin σs.length ↦ fun τ ↦ F (r.1, j.1, τ)) ∈ 𝓜 j) ∧
        (∀ (r : ℕ) (hr : r < σs.length), ∀ (i : ℕ) (hi : i ≤ r),
          ∃ τ : List Bool, τ <+: σs[i]'(Nat.lt_of_le_of_lt hi hr) ∧
            d ≤ ∑ j : Fin k, F (r, j.1, τ)) ∧
        (∀ r < σs.length, ∑ j : Fin k, F (r, j.1, []) ≤ c) := by rfl

private lemma ofFn_sub_add_one {α : Type*} (f : ℕ → α) {m t : ℕ} (hm : m = t + 1) :
    (List.ofFn fun r : Fin m ↦ f r.1) = List.ofFn fun r : Fin (t + 1) ↦ f r.1 :=
  List.ext_getElem (by simp [hm]) fun _ _ _ ↦ by simp only [List.getElem_ofFn]

/-- Exact equivalence between failing `ValidPlayClosed` and landing in a `BadOrWonBox`. -/
theorem not_validPlayClosed_iff_exists_badOrWonBox {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} {lvl : ℕ}
    (hR_spec : ∀ (j : Fin k) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 j ↔ ∃ B : RatBox (ℕ × List Bool), R (lvl, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    (c d : ℚ) (σs : List (List Bool)) (F : (ℕ × ℕ × List Bool) → ℝ) :
    ¬ ValidPlayClosed 𝓜 (c : ℝ) (d : ℝ) σs F ↔
      ∃ B : RatBox (ℕ × ℕ × List Bool), BadOrWonBox R lvl k c d σs B ∧ evalRatBox F B := by
  rw [validPlayClosed_iff]
  simp only [not_and_or, not_forall, not_exists, not_le, exists_prop]
  have hc₁ : (σs ≠ [] ∧ ∃ j : Fin k,
      List.ofFn (fun r : Fin σs.length ↦ fun τ ↦ F (r.1, j.1, τ)) ∉ 𝓜 j) ↔
      ∃ B : RatBox (ℕ × ℕ × List Bool),
        (σs ≠ [] ∧ ∃ j < k, ∃ B₀ : RatBox (ℕ × List Bool),
          R (lvl, j, σs.length - 1, B₀) ∧
          zeroSatTail (σs.length - 1) B₀ = true ∧
          B = liftCoordBox j (restrictHorizonBox (σs.length - 1) B₀)) ∧
        evalRatBox F B := by
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, j, hj⟩
      have hlen : σs.length = (σs.length - 1) + 1 :=
        (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)).symm
      let L := List.ofFn fun r : Fin σs.length ↦ fun τ ↦ F (r.1, j.1, τ)
      obtain ⟨B₀, hRB₀, heB₀⟩ := (hR_spec j (σs.length - 1) L (by simp [L, ← hlen])).mp hj
      rw [show L = _ from ofFn_sub_add_one (fun r τ ↦ F (r, j.1, τ)) hlen,
        evalRatBox_approxAt_ofFn_iff] at heB₀
      exact ⟨_, ⟨hne, j.1, j.2, B₀, hRB₀, heB₀.1, rfl⟩, heB₀.2⟩
    · rintro ⟨B, ⟨hne, j, hj, B₀, hRB₀, htail, rfl⟩, heval⟩
      have hlen : σs.length = (σs.length - 1) + 1 :=
        (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)).symm
      let L := List.ofFn fun r : Fin σs.length ↦ fun τ ↦ F (r.1, j, τ)
      refine ⟨hne, ⟨j, hj⟩, (hR_spec ⟨j, hj⟩ (σs.length - 1) L (by simp [L, ← hlen])).mpr
        ⟨B₀, hRB₀, ?_⟩⟩
      rw [show L = _ from ofFn_sub_add_one (fun r τ ↦ F (r, j, τ)) hlen,
        evalRatBox_approxAt_ofFn_iff]
      exact ⟨htail, heval⟩
  have hc₂ : (∃ (r : ℕ) (hr : r < σs.length) (i : ℕ) (hi : i ≤ r),
      ∀ τ : List Bool, τ <+: σs[i]'(Nat.lt_of_le_of_lt hi hr) →
        ∑ j : Fin k, F (r, j.1, τ) < (d : ℝ)) ↔
      ∃ B : RatBox (ℕ × ℕ × List Bool),
        (∃ r < σs.length, ∃ i ≤ r, notCatchBoxPred r (σs.getD i []) k d B) ∧
        evalRatBox F B := by
    have hget : ∀ (r i : ℕ) (hr : r < σs.length) (hi : i ≤ r),
        σs.getD i [] = σs[i]'(Nat.lt_of_le_of_lt hi hr) := fun r i hr hi ↦ by
      have hi_len : i < σs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
    refine ⟨fun ⟨r, hr, i, hi, hlt⟩ ↦ ?_, fun ⟨B, ⟨r, hr, i, hi, hPB⟩, heB⟩ ↦ ?_⟩
    · have hset := Set.ext_iff.mp (setOf_forall_prefix_sum_lt_eq_iUnion_notCatchBoxPred r
        (σs.getD i []) k d) F
      rw [hget r i hr hi] at hset
      obtain ⟨B, hPB, heB⟩ := Set.mem_iUnion₂.mp (hset.mp hlt)
      exact ⟨B, ⟨r, hr, i, hi, (hget r i hr hi).symm ▸ hPB⟩, heB⟩
    · have hset := Set.ext_iff.mp (setOf_forall_prefix_sum_lt_eq_iUnion_notCatchBoxPred r
        (σs.getD i []) k d) F
      refine ⟨r, hr, i, hi, ?_⟩
      rw [← hget r i hr hi]; exact hset.mpr (Set.mem_iUnion₂.mpr ⟨B, hPB, heB⟩)
  have hc₃ : (∃ r < σs.length, (c : ℝ) < ∑ j : Fin k, F (r, j.1, [])) ↔
      ∃ B : RatBox (ℕ × ℕ × List Bool),
        (∃ r < σs.length, sumGtBoxPred r [] k c B) ∧ evalRatBox F B := by
    refine ⟨fun ⟨r, hr, hlt⟩ ↦ ?_, fun ⟨B, ⟨r, hr, hPB⟩, heB⟩ ↦ ?_⟩
    · obtain ⟨B, hPB, heB⟩ := Set.mem_iUnion₂.mp
        ((Set.ext_iff.mp (setOf_sumGt_eq_iUnion_sumGtBoxPred r [] k c) F).mp hlt)
      exact ⟨B, ⟨r, hr, hPB⟩, heB⟩
    · exact ⟨r, hr, (Set.ext_iff.mp (setOf_sumGt_eq_iUnion_sumGtBoxPred r [] k c) F).mpr
        (Set.mem_iUnion₂.mpr ⟨B, hPB, heB⟩)⟩
  simp only [badOrWonBox_iff, exists_or, or_and_right]
  simp only [← imp_iff_not_or]
  rw [← hc₁, ← hc₂, ← hc₃]

end Papers.arxiv_2112_14416
