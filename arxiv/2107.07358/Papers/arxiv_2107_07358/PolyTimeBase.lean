module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.KMeansAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Encodings and Core Geometric Subroutines (`PolyTimeBase`)

Defines canonical binary multi-tape Turing machine encodings (`encRatPoint`, `encRatPointList`,
`encRatKMeansInstance`, `encJVState`) and proves `Turing.MultiTapeTM.ComputableInPolyTime` for
rational arithmetic folds, exact rational Euclidean geometry, `[DKKR03]` candidate enumeration,
deduplication, and cost matrices.

## Main definitions

* `Papers.arxiv_2107_07358.encRatPoint`, `encRatPointList`, `encRatKMeansInstance`: canonical
  binary Turing-machine encodings for rational Euclidean `k`-Means inputs and center sets.
* `Papers.arxiv_2107_07358.encJVState`: internal binary/unary encoding of `JVState`.

## Main results

* `Papers.arxiv_2107_07358.rat_foldl_add_polyTime`: polynomial-time rational list summation.
* `Papers.arxiv_2107_07358.ratSqDist_polyTime`, `ratKMeansCost_polyTime`,
  `ratCentroid_polyTime`, `tuplesOfLen_polyTime`, `tuplesUpTo_polyTime`,
  `dkkrCandidates_polyTime`, `dedupRatPoints_polyTime`, `costMatrix_polyTime`,
  `minPosPairwiseSqDist_polyTime`, `maxMatrixEntry_polyTime`.
-/

public section

namespace Papers.arxiv_2107_07358

open Turing.MultiTapeTM

/-! ### Canonical Binary Multi-Tape Turing Machine Encodings -/

/-- Canonical binary encoding of a rational point `x : RatPoint` as a framed list of binary
rationals. -/
public abbrev encRatPoint : RatPoint ↪ List Bool :=
  encList encRat

/-- Canonical binary encoding of a finite list of rational points `List RatPoint`. -/
public abbrev encRatPointList : List RatPoint ↪ List Bool :=
  encList encRatPoint

/-- Canonical binary encoding of a rational Euclidean `k`-Means instance `(dim, demands, k)` using
binary natural encodings for both `dim` and `k` and binary rational encodings for all coordinates.
-/
@[expose] public def encRatKMeansInstance : RatKMeansInstance ↪ List Bool :=
  ⟨fun inst => encPair encNat (encPair encRatPointList encNat) (inst.dim, (inst.demands, inst.k)),
    fun a b h => by
      have h1 := (encPair encNat (encPair encRatPointList encNat)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h1
      obtain ⟨hdim, hdem, hk⟩ := h1
      subst hdim; subst hdem; subst hk; rfl⟩

/-- Encoding of `JVState` as a nested framed pair using unary encoding for witness indices
(bounded by `M`). -/
@[expose] public def encJVState : JVState ↪ List Bool :=
  let encT := encPair encRat
    (encPair (encList encRat)
      (encPair (encList encBool)
        (encPair (encList encBool)
          (encPair (encList encRat) (encList encUnary)))))
  ⟨fun st => encT (st.time, (st.alpha, (st.active, (st.isOpen, (st.openTime, st.witness))))),
    fun a b h => by
      have h1 := encT.injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h1
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl⟩

private theorem ratKMeans_toTuple_polyTime :
    ComputableInPolyTime
      (fun inst : RatKMeansInstance => (inst.dim, (inst.demands, inst.k)))
      encRatKMeansInstance (encPair encNat (encPair encRatPointList encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time projection `RatKMeansInstance.dim` (binary). -/
public theorem ratKMeans_dim_polyTime :
    ComputableInPolyTime RatKMeansInstance.dim encRatKMeansInstance encNat :=
  (ComputableInPolyTime.fst encNat (encPair encRatPointList encNat)).comp
    ratKMeans_toTuple_polyTime

/-- Polynomial-time projection `RatKMeansInstance.demands`. -/
public theorem ratKMeans_demands_polyTime :
    ComputableInPolyTime RatKMeansInstance.demands encRatKMeansInstance encRatPointList :=
  ((ComputableInPolyTime.fst encRatPointList encNat).comp
    (ComputableInPolyTime.snd encNat (encPair encRatPointList encNat))).comp
    ratKMeans_toTuple_polyTime

/-- Polynomial-time projection `RatKMeansInstance.k` (binary). -/
public theorem ratKMeans_k_polyTime :
    ComputableInPolyTime RatKMeansInstance.k encRatKMeansInstance encNat :=
  ((ComputableInPolyTime.snd encRatPointList encNat).comp
    (ComputableInPolyTime.snd encNat (encPair encRatPointList encNat))).comp
    ratKMeans_toTuple_polyTime

/-- Tuple carrier isomorphic to `JVState` for polynomial-time encoding projections. -/
public abbrev JVStateTuple :=
  ℚ × (List ℚ × (List Bool × (List Bool × (List ℚ × List ℕ))))

/-- Tuple encoding matching `encJVState`. -/
public abbrev encJVStateTuple : JVStateTuple ↪ List Bool :=
  encPair encRat
    (encPair (encList encRat)
      (encPair (encList encBool)
        (encPair (encList encBool)
          (encPair (encList encRat) (encList encUnary)))))

/-- Polynomial-time unpacking of `JVState` to `JVStateTuple`. -/
public theorem jvState_toTuple_polyTime :
    ComputableInPolyTime
      (fun st : JVState =>
        (st.time, (st.alpha, (st.active, (st.isOpen, (st.openTime, st.witness))))))
      encJVState encJVStateTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time packing of `JVStateTuple` into `JVState`. -/
public theorem jvState_ofTuple_polyTime :
    ComputableInPolyTime
      (fun t : JVStateTuple =>
        ({ time := t.1
           alpha := t.2.1
           active := t.2.2.1
           isOpen := t.2.2.2.1
           openTime := t.2.2.2.2.1
           witness := t.2.2.2.2.2 } : JVState))
      encJVStateTuple encJVState :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Linear upper bound on the encoded bit-length of a `JVState` in terms of its components. -/
public theorem encJVState_length_le (st : JVState) :
    (encJVState st).length ≤
      32 * ((encRat st.time).length + (encList encRat st.alpha).length +
        (encList encBool st.active).length + (encList encBool st.isOpen).length +
        (encList encRat st.openTime).length + (encList encUnary st.witness).length + 4) := by
  change (encJVStateTuple
    (st.time, st.alpha, st.active, st.isOpen, st.openTime, st.witness)).length ≤ _
  simp only [encJVStateTuple, length_encPair]
  omega

/-- Polynomial-time projection `JVState.time`. -/
public theorem jvState_time_polyTime :
    ComputableInPolyTime JVState.time encJVState encRat := by
  have h := (ComputableInPolyTime.fst encRat _).comp jvState_toTuple_polyTime
  exact h.of_enc_eq fun _ => rfl

/-- Polynomial-time projection `JVState.alpha`. -/
public theorem jvState_alpha_polyTime :
    ComputableInPolyTime JVState.alpha encJVState (encList encRat) := by
  have h := ((ComputableInPolyTime.fst (encList encRat) _).comp
    (ComputableInPolyTime.snd encRat _)).comp jvState_toTuple_polyTime
  exact h.of_enc_eq fun _ => rfl

/-- Polynomial-time projection `JVState.active`. -/
public theorem jvState_active_polyTime :
    ComputableInPolyTime JVState.active encJVState (encList encBool) := by
  have h := ((ComputableInPolyTime.fst (encList encBool) _).comp
    ((ComputableInPolyTime.snd (encList encRat) _).comp
      (ComputableInPolyTime.snd encRat _))).comp jvState_toTuple_polyTime
  exact h.of_enc_eq fun _ => rfl

/-- Polynomial-time projection `JVState.isOpen`. -/
public theorem jvState_isOpen_polyTime :
    ComputableInPolyTime JVState.isOpen encJVState (encList encBool) := by
  have h := ((ComputableInPolyTime.fst (encList encBool) _).comp
    ((ComputableInPolyTime.snd (encList encBool) _).comp
      ((ComputableInPolyTime.snd (encList encRat) _).comp
        (ComputableInPolyTime.snd encRat _)))).comp jvState_toTuple_polyTime
  exact h.of_enc_eq fun _ => rfl

/-- Polynomial-time projection `JVState.openTime`. -/
public theorem jvState_openTime_polyTime :
    ComputableInPolyTime JVState.openTime encJVState (encList encRat) := by
  have h := ((ComputableInPolyTime.fst (encList encRat) (encList encUnary)).comp
    ((ComputableInPolyTime.snd (encList encBool) _).comp
      ((ComputableInPolyTime.snd (encList encBool) _).comp
        ((ComputableInPolyTime.snd (encList encRat) _).comp
          (ComputableInPolyTime.snd encRat _))))).comp jvState_toTuple_polyTime
  exact h.of_enc_eq fun _ => rfl

/-- Polynomial-time projection `JVState.witness`. -/
public theorem jvState_witness_polyTime :
    ComputableInPolyTime JVState.witness encJVState (encList encUnary) := by
  have h := ((ComputableInPolyTime.snd (encList encRat) (encList encUnary)).comp
    ((ComputableInPolyTime.snd (encList encBool) _).comp
      ((ComputableInPolyTime.snd (encList encBool) _).comp
        ((ComputableInPolyTime.snd (encList encRat) _).comp
          (ComputableInPolyTime.snd encRat _))))).comp jvState_toTuple_polyTime
  exact h.of_enc_eq fun _ => rfl

/-! ### Elementary Boolean, Min/Max, and Rational Fold Combinators -/

/-- Boolean conjunction `&&` of two polynomial-time Booleans is polynomial-time. -/
public theorem bool_and_polyTime {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool := by
  have h := ComputableInPolyTime.ite (encC := encBool) hf hg (ComputableInPolyTime.const false)
  exact h.of_enc_eq fun x => by
    congr 1
    cases f x <;> simp

/-- `min` of two polynomial-time rationals is polynomial-time. -/
public theorem rat_min_polyTime {α : Type} {encIn : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat) (hg : ComputableInPolyTime g encIn encRat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encRat := by
  have h := ComputableInPolyTime.ite (encC := encBool) (ComputableInPolyTime.rat_le' hf hg) hf hg
  exact h.of_enc_eq fun x => by
    congr 1
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, min_eq_right (le_of_not_ge hle)]

/-- `max` of two polynomial-time rationals is polynomial-time. -/
public theorem rat_max_polyTime {α : Type} {encIn : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat) (hg : ComputableInPolyTime g encIn encRat) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encRat := by
  have h := ComputableInPolyTime.ite (encC := encBool) (ComputableInPolyTime.rat_le' hf hg) hg hf
  exact h.of_enc_eq fun x => by
    congr 1
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, max_eq_left (le_of_not_ge hle)]

private theorem rat_add_den_le_and_num_le (a b : ℚ) :
    (a + b).den ≤ a.den * b.den ∧
    (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
  have hsum_eq : (a + b) = ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) /
      ((a.den * b.den : ℕ) : ℚ) := by
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have ha0 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
    have hb0 : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
    conv_lhs => rw [ha, hb]
    push_cast
    rw [div_add_div _ _ ha0 hb0]
    ring
  have hcross_q : ((a + b).num : ℚ) * ((a.den * b.den : ℕ) : ℚ) =
      ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) * ((a + b).den : ℚ) := by
    have hs := (Rat.num_div_den (a + b)).trans hsum_eq
    have h1 : ((a + b).den : ℚ) ≠ 0 := by exact_mod_cast (a + b).den_nz
    have h2 : ((a.den * b.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos a.pos b.pos).ne'
    exact (div_eq_div_iff h1 h2).mp hs
  have hcross : (a + b).num * ((a.den * b.den : ℕ) : ℤ) =
      (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * ((a + b).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd : (a + b).den ∣ a.den * b.den := by
    have hnat : (a + b).num.natAbs * (a.den * b.den) =
        (a + b).den * (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs := by
      have := congrArg Int.natAbs hcross
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
      linarith
    exact (a + b).reduced.symm.dvd_of_dvd_mul_left ⟨_, hnat⟩
  obtain ⟨g, hg⟩ := hdvd
  have hg_pos : 1 ≤ g := by
    have hpos : 0 < a.den * b.den := Nat.mul_pos a.pos b.pos
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hg
    · exact h
  have hden_le : (a + b).den ≤ a.den * b.den := Nat.le_of_dvd (Nat.mul_pos a.pos b.pos) ⟨g, hg⟩
  have hnum_le : (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have hnat : (a + b).num.natAbs * ((a + b).den * g) =
        (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs * (a + b).den := by
      rw [← hg]
      have := congrArg Int.natAbs hcross
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hcancel : (a + b).num.natAbs * g =
        (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs := by
      have hd_pos : 0 < (a + b).den := (a + b).pos
      have hmul : (a + b).num.natAbs * g * (a + b).den =
          (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs * (a + b).den := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
    calc (a + b).num.natAbs ≤ (a + b).num.natAbs * g := Nat.le_mul_of_pos_right _ hg_pos
      _ = (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs := hcancel
      _ ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by
            simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨hden_le, hnum_le⟩

/-- Product of denominators of a list of rationals is bounded by `2^(encList encRat l).length`. -/
public theorem prod_den_le_two_pow_encList (l : List ℚ) :
    (l.map Rat.den).prod ≤ 2 ^ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons q t ih =>
    simp only [List.map_cons, List.prod_cons, encList_cons, List.length_append, length_frame]
    have hq : q.den ≤ 2 ^ (encRat q).length := (den_lt_two_pow_length_encRat q).le
    have hmul : q.den * (t.map Rat.den).prod ≤
        2 ^ (encRat q).length * 2 ^ (encList encRat t).length :=
      Nat.mul_le_mul hq ih
    rw [← pow_add] at hmul
    exact hmul.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

private theorem sum_num_le_two_pow_encList (l : List ℚ) :
    (l.map fun q => q.num.natAbs).sum ≤ 2 ^ (2 * (encList encRat l).length) := by
  set L := (encList encRat l).length
  have hlen : l.length ≤ L :=
    SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) l
  have hsum : (l.map fun q => q.num.natAbs).sum ≤ l.length * 2 ^ L :=
    list_sum_map_le l (fun q => q.num.natAbs) (2 ^ L) fun q hq =>
      (natAbs_num_lt_two_pow_length_encRat q).le.trans
        (Nat.pow_le_pow_right (by omega)
          (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) l q hq))
  have hL_pow : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  calc (l.map fun q => q.num.natAbs).sum ≤ l.length * 2 ^ L := hsum
    _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (hlen.trans hL_pow)
    _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]

private theorem prefix_prod_den_le {c l : List ℚ} (h : c <+: l) :
    (c.map Rat.den).prod ≤ (l.map Rat.den).prod := by
  obtain ⟨r, rfl⟩ := h
  simp only [List.map_append, List.prod_append]
  have hr : 1 ≤ (r.map Rat.den).prod := by
    induction r with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos q.pos ih
  exact Nat.le_mul_of_pos_right _ hr

private theorem prefix_sum_num_le {c l : List ℚ} (h : c <+: l) :
    (c.map fun q => q.num.natAbs).sum ≤ (l.map fun q => q.num.natAbs).sum := by
  obtain ⟨r, rfl⟩ := h
  simp only [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- Summing any list of rationals via `List.foldl (· + ·) 0` is computable in polynomial time. -/
public theorem rat_foldl_add_polyTime :
    ComputableInPolyTime (fun l : List ℚ => l.foldl (· + ·) 0) (encList encRat) encRat := by
  refine (ComputableInPolyTime.foldl_spec (encIn := encList encRat) (encA := encRat)
    (encB := encRat) (encL := encList encRat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    ComputableInPolyTime.rat_add
    (fun _ consumed acc =>
      acc.den ≤ (consumed.map Rat.den).prod ∧
      acc.num.natAbs ≤
        (consumed.map fun q => q.num.natAbs).sum * (consumed.map Rat.den).prod)
    (fun _ => by simp) ?_
    (size := fun l => 7 * (encList encRat l).length + 6)
    (PolyBounded.of_forall_le 13 1 fun l => by
      simp only [pow_one]; omega) ?_).1
  · intro l consumed acc b _ ⟨hden, hnum⟩
    obtain ⟨hd, hn⟩ := rat_add_den_le_and_num_le acc b
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    refine ⟨hd.trans (Nat.mul_le_mul_right _ hden), ?_⟩
    have hb_pos : 1 ≤ b.den := b.pos
    have h1 : acc.num.natAbs * b.den ≤
        (consumed.map fun q => q.num.natAbs).sum * ((consumed.map Rat.den).prod * b.den) := by
      have := Nat.mul_le_mul_right b.den hnum
      simpa only [Nat.mul_assoc] using this
    have h2 : b.num.natAbs * acc.den ≤ b.num.natAbs * ((consumed.map Rat.den).prod * b.den) :=
      Nat.mul_le_mul_left _ (hden.trans (Nat.le_mul_of_pos_right _ hb_pos))
    calc (acc + b).num.natAbs ≤ acc.num.natAbs * b.den + b.num.natAbs * acc.den := hn
      _ ≤ (consumed.map fun q => q.num.natAbs).sum * ((consumed.map Rat.den).prod * b.den) +
          b.num.natAbs * ((consumed.map Rat.den).prod * b.den) := Nat.add_le_add h1 h2
      _ = ((consumed.map fun q => q.num.natAbs).sum + b.num.natAbs) *
          ((consumed.map Rat.den).prod * b.den) := (Nat.add_mul _ _ _).symm
  · intro l consumed acc hpref ⟨hden, hnum⟩
    set L := (encList encRat l).length
    have hprod_le : (consumed.map Rat.den).prod ≤ 2 ^ L :=
      (prefix_prod_den_le hpref).trans (prod_den_le_two_pow_encList l)
    have hsum_le : (consumed.map fun q => q.num.natAbs).sum ≤ 2 ^ (2 * L) :=
      (prefix_sum_num_le hpref).trans (sum_num_le_two_pow_encList l)
    have hden_le : acc.den ≤ 2 ^ L := hden.trans hprod_le
    have hnum_le : acc.num.natAbs ≤ 2 ^ (3 * L) := by
      calc acc.num.natAbs
          ≤ (consumed.map fun q => q.num.natAbs).sum * (consumed.map Rat.den).prod := hnum
        _ ≤ 2 ^ (2 * L) * 2 ^ L := Nat.mul_le_mul hsum_le hprod_le
        _ = 2 ^ (3 * L) := by rw [← pow_add]; congr 1; omega
    have hsz := length_encRat_le acc hnum_le hden_le
    have hs1 : (2 ^ (3 * L)).size = 3 * L + 1 := Nat.size_pow
    have hs2 : (2 ^ L).size = L + 1 := Nat.size_pow
    omega

/-- Left fold of `min` over a list of rationals is computable in polynomial time. -/
public theorem rat_foldl_min_polyTime :
    ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.foldl min p.2)
      (encPair (encList encRat) encRat) encRat := by
  refine (ComputableInPolyTime.foldl_spec
    (encIn := encPair (encList encRat) encRat) (encA := encRat) (encB := encRat)
    (encL := encList encRat)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (rat_min_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    (fun p _ acc => acc = p.2 ∨ acc ∈ p.1)
    (fun _ => Or.inl rfl)
    (fun p _ acc b hpref hinv => by
      rcases le_total acc b with hle | hle
      · rw [min_eq_left hle]; exact hinv
      · rw [min_eq_right hle]; exact Or.inr (hpref.subset (by simp)))
    (size := fun p => (encPair (encList encRat) encRat p).length)
    PolyBounded.self
    (fun p _ acc _ hinv => by
      rcases hinv with rfl | hmem
      · exact length_le_encPair_right _ _ p
      · exact (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
          p.1 acc hmem).trans (length_le_encPair_left _ _ p))).1

/-- Left fold of `max` over a list of rationals is computable in polynomial time. -/
public theorem rat_foldl_max_polyTime :
    ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.foldl max p.2)
      (encPair (encList encRat) encRat) encRat := by
  refine (ComputableInPolyTime.foldl_spec
    (encIn := encPair (encList encRat) encRat) (encA := encRat) (encB := encRat)
    (encL := encList encRat)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (rat_max_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    (fun p _ acc => acc = p.2 ∨ acc ∈ p.1)
    (fun _ => Or.inl rfl)
    (fun p _ acc b hpref hinv => by
      rcases le_total acc b with hle | hle
      · rw [max_eq_right hle]; exact Or.inr (hpref.subset (by simp))
      · rw [max_eq_left hle]; exact hinv)
    (size := fun p => (encPair (encList encRat) encRat p).length)
    PolyBounded.self
    (fun p _ acc _ hinv => by
      rcases hinv with rfl | hmem
      · exact length_le_encPair_right _ _ p
      · exact (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
          p.1 acc hmem).trans (length_le_encPair_left _ _ p))).1

/-- `listMinRat` is computable in polynomial time. -/
public theorem listMinRat_polyTime :
    ComputableInPolyTime (fun p : List ℚ × ℚ => listMinRat p.1 p.2)
      (encPair (encList encRat) encRat) encRat := by
  have hemp : ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.isEmpty)
      (encPair (encList encRat) encRat) encBool :=
    ((ComputableInPolyTime.listIsEmpty' encRat).comp
      (ComputableInPolyTime.fst (encList encRat) encRat)).of_enc_eq fun _ => rfl
  have htail : ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.tail)
      (encPair (encList encRat) encRat) (encList encRat) :=
    ((ComputableInPolyTime.listTail encRat).comp
      (ComputableInPolyTime.fst (encList encRat) encRat)).of_enc_eq fun _ => rfl
  have hhead : ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.headD p.2)
      (encPair (encList encRat) encRat) encRat :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.fst (encList encRat) encRat)
      (ComputableInPolyTime.snd (encList encRat) encRat)
  have hfold : ComputableInPolyTime (fun p : List ℚ × ℚ => p.1.tail.foldl min (p.1.headD p.2))
      (encPair (encList encRat) encRat) encRat :=
    (rat_foldl_min_polyTime.comp
      (ComputableInPolyTime.pair (enc₁ := encList encRat) (enc₂ := encRat) htail hhead)).of_enc_eq
      fun _ => rfl
  have h := ComputableInPolyTime.ite (encC := encBool) hemp
    (ComputableInPolyTime.snd (encList encRat) encRat) hfold
  exact h.of_enc_eq fun p => by
    congr 1
    rcases p with ⟨l, fb⟩
    cases l with
    | nil => simp [listMinRat_nil]
    | cons a rest => simp [listMinRat_cons]

/-! ### Exact Rational Geometry and `[DKKR03]` Candidate Generation -/

/-- `ratSqDist` is computable in polynomial time. -/
public theorem ratSqDist_polyTime :
    ComputableInPolyTime (fun p : RatPoint × RatPoint => ratSqDist p.1 p.2)
      (encPair encRatPoint encRatPoint) encRat := by
  have hmap : ComputableInPolyTime
      (fun p : RatPoint × RatPoint => (p.1.zip p.2).map fun q => (q.1 - q.2) * (q.1 - q.2))
      (encPair encRatPoint encRatPoint) (encList encRat) := by
    refine (ComputableInPolyTime.map ?_).comp (ComputableInPolyTime.zip encRat encRat)
    fun_prop
  have h := rat_foldl_add_polyTime.comp hmap
  exact h.of_enc_eq fun p => by
    congr 1
    simp only [Function.comp_apply, ratSqDist_eq_foldl, List.foldl_map]

/-- `ratSqDistToSet` is computable in polynomial time. -/
public theorem ratSqDistToSet_polyTime :
    ComputableInPolyTime (fun p : RatPoint × List RatPoint => ratSqDistToSet p.1 p.2)
      (encPair encRatPoint encRatPointList) encRat := by
  have hdists : ComputableInPolyTime
      (fun p : RatPoint × List RatPoint => p.2.map fun t => ratSqDist p.1 t)
      (encPair encRatPoint encRatPointList) (encList encRat) :=
    ComputableInPolyTime.mapWith ratSqDist_polyTime
      (ComputableInPolyTime.fst encRatPoint encRatPointList)
      (ComputableInPolyTime.snd encRatPoint encRatPointList)
  have h := listMinRat_polyTime.comp
    (ComputableInPolyTime.pair (enc₁ := encList encRat) (enc₂ := encRat)
      hdists (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ)))
  exact h.of_enc_eq fun p => by
    congr 1
    rcases p with ⟨x, S⟩
    cases S with
    | nil => rfl
    | cons s rest =>
      simp only [Function.comp_apply, List.map_cons, listMinRat_cons, ratSqDistToSet_cons,
        List.foldl_map]

/-- `ratKMeansCost` is computable in polynomial time. -/
public theorem ratKMeansCost_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × List RatPoint => ratKMeansCost p.1 p.2)
      (encPair encRatPointList encRatPointList) encRat := by
  have hdists : ComputableInPolyTime
      (fun p : List RatPoint × List RatPoint => p.1.map fun x => ratSqDistToSet x p.2)
      (encPair encRatPointList encRatPointList) (encList encRat) :=
    ComputableInPolyTime.mapWith
      (ratSqDistToSet_polyTime.comp
        (ComputableInPolyTime.pair (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd encRatPointList encRatPointList)
      (ComputableInPolyTime.fst encRatPointList encRatPointList)
  have h := rat_foldl_add_polyTime.comp hdists
  exact h.of_enc_eq fun p => by
    congr 1
    simp only [Function.comp_apply, ratKMeansCost_eq_foldl, List.foldl_map]

/-- `ratCentroid` is computable in polynomial time for unary `dim`. -/
public theorem ratCentroid_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × ℕ => ratCentroid p.1 p.2)
      (encPair encRatPointList encUnary) encRatPoint := by
  have hcoord : ComputableInPolyTime
      (fun p : List RatPoint × ℕ =>
        ((p.1.map fun x => x.getD p.2 0).foldl (· + ·) 0) / (p.1.length : ℚ))
      (encPair encRatPointList encUnary) encRat := by
    have hvals : ComputableInPolyTime
        (fun p : List RatPoint × ℕ => p.1.map fun x => x.getD p.2 0)
        (encPair encRatPointList encUnary) (encList encRat) :=
      ComputableInPolyTime.mapWith
        (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd encUnary encRatPoint)
          (ComputableInPolyTime.fst encUnary encRatPoint) (0 : ℚ))
        (ComputableInPolyTime.snd encRatPointList encUnary)
        (ComputableInPolyTime.fst encRatPointList encUnary)
    have hsum := rat_foldl_add_polyTime.comp hvals
    have hlen : ComputableInPolyTime (fun p : List RatPoint × ℕ => (p.1.length : ℚ))
        (encPair encRatPointList encUnary) encRat := by fun_prop
    exact ComputableInPolyTime.rat_div' hsum hlen
  have h := ComputableInPolyTime.mapWith hcoord
    (ComputableInPolyTime.fst encRatPointList encUnary)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encRatPointList encUnary))
  exact h.of_enc_eq fun p => by
    congr 1
    simp only [Function.comp_apply, ratCentroid_eq_map, List.foldl_map]

/-- For every fixed constant `m : ℕ`, `tuplesOfLen m` is computable in polynomial time. -/
public theorem tuplesOfLen_polyTime {α : Type} (encA : α ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (tuplesOfLen m : List α → List (List α))
      (encList encA) (encList (encList encA)) := by
  induction m with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ m ih =>
    have hinner : ComputableInPolyTime
        (fun p : List α × α => (tuplesOfLen m p.1).map fun t => p.2 :: t)
        (encPair (encList encA) encA) (encList (encList encA)) :=
      ComputableInPolyTime.mapWith (ComputableInPolyTime.cons encA)
        (ComputableInPolyTime.snd (encList encA) encA)
        (ih.comp (ComputableInPolyTime.fst (encList encA) encA))
    exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hinner

/-- For every fixed constant `r : ℕ`, `tuplesUpTo r` is computable in polynomial time. -/
public theorem tuplesUpTo_polyTime {α : Type} (encA : α ↪ List Bool) (r : ℕ) :
    ComputableInPolyTime (tuplesUpTo r : List α → List (List α))
      (encList encA) (encList (encList encA)) := by
  induction r with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ r ih =>
    have hinner : ComputableInPolyTime
        (fun p : List α × α => (tuplesUpTo r p.1).map fun t => p.2 :: t)
        (encPair (encList encA) encA) (encList (encList encA)) :=
      ComputableInPolyTime.mapWith (ComputableInPolyTime.cons encA)
        (ComputableInPolyTime.snd (encList encA) encA)
        (ih.comp (ComputableInPolyTime.fst (encList encA) encA))
    have hstep := ComputableInPolyTime.flatMapWithInput
      (f := fun xs x => (tuplesUpTo r xs).map (fun t => x :: t)) ComputableInPolyTime.id' hinner
    exact ComputableInPolyTime.listAppend' ih hstep

/-- For every fixed constant `m : ℕ`, `dkkrCandidates m` is computable in polynomial time for
unary `dim`. -/
public theorem dkkrCandidates_polyTime (m : ℕ) :
    ComputableInPolyTime (fun p : List RatPoint × ℕ => dkkrCandidates m p.1 p.2)
      (encPair encRatPointList encUnary) encRatPointList := by
  have hc : ComputableInPolyTime
      (fun p : List RatPoint × ℕ => (tuplesOfLen m p.1).map fun t => ratCentroid t p.2)
      (encPair encRatPointList encUnary) encRatPointList :=
    ComputableInPolyTime.mapWith
      (ratCentroid_polyTime.comp
        (ComputableInPolyTime.pair (ComputableInPolyTime.snd encUnary encRatPointList)
          (ComputableInPolyTime.fst encUnary encRatPointList)))
      (ComputableInPolyTime.snd encRatPointList encUnary)
      ((tuplesOfLen_polyTime encRatPoint m).comp
        (ComputableInPolyTime.fst encRatPointList encUnary))
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.fst encRatPointList encUnary) hc

/-- `dedupRatPoints` is computable in polynomial time. -/
public theorem dedupRatPoints_polyTime :
    ComputableInPolyTime dedupRatPoints encRatPointList encRatPointList := by
  have hstep : ComputableInPolyTime
      (fun p : List RatPoint × RatPoint =>
        if p.1.any (fun y => decide (y = p.2)) then p.1 else p.1 ++ [p.2])
      (encPair encRatPointList encRatPoint) encRatPointList := by
    refine ComputableInPolyTime.ite (encC := encBool) ?_ (by fun_prop) (by fun_prop)
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _) ?_
    fun_prop
  refine (ComputableInPolyTime.foldl_spec
    (encIn := encRatPointList) (encA := encRatPoint) (encB := encRatPointList)
    (encL := encRatPointList)
    (step := fun acc x => if acc.any (fun y => decide (y = x)) then acc else acc ++ [x])
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
    (fun D consumed acc => acc.length ≤ consumed.length ∧ ∀ x ∈ acc, x ∈ D)
    (fun _ => ⟨le_rfl, fun _ h => nomatch h⟩)
    (fun D consumed acc x hpref ⟨hlen, hsub⟩ => by
      split_ifs
      · exact ⟨hlen.trans (by simp), hsub⟩
      · refine ⟨by simp; omega, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy' | hyx
        · exact hsub y hy'
        · rw [List.mem_singleton.mp hyx]; exact hpref.subset (by simp))
    (size := fun D => (encRatPointList D).length * ((encRatPointList D).length * 2 + 1))
    (PolyBounded.self.mul ((PolyBounded.self.mul (.const 2)).add (.const 1)))
    (fun D consumed acc hpref ⟨hlen, hsub⟩ => by
      have h1 := length_encList_le encRatPoint acc (b := (encRatPointList D).length)
        (fun x hx => SizedListEncoding.length_elem_le (encA := encRatPoint)
          (encL := encRatPointList) D x (hsub x hx))
      have h2 : acc.length ≤ (encRatPointList D).length :=
        (hlen.trans hpref.length_le).trans
          (SizedListEncoding.length_le (encA := encRatPoint) (encL := encRatPointList) D)
      have h3 : 2 * (encRatPointList D).length + 1 = (encRatPointList D).length * 2 + 1 := by omega
      rw [h3] at h1
      exact h1.trans (Nat.mul_le_mul_right _ h2))).1

/-! ### Cost Matrix and Distance Extremes -/

/-- `costMatrix` is computable in polynomial time. -/
public theorem costMatrix_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × List RatPoint => costMatrix p.1 p.2)
      (encPair encRatPointList encRatPointList) (encList (encList encRat)) := by
  have hrow : ComputableInPolyTime
      (fun p : List RatPoint × RatPoint => p.1.map fun y => ratSqDist p.2 y)
      (encPair encRatPointList encRatPoint) (encList encRat) :=
    ComputableInPolyTime.mapWith ratSqDist_polyTime
      (ComputableInPolyTime.snd encRatPointList encRatPoint)
      (ComputableInPolyTime.fst encRatPointList encRatPoint)
  exact ComputableInPolyTime.mapWith hrow
    (ComputableInPolyTime.snd encRatPointList encRatPointList)
    (ComputableInPolyTime.fst encRatPointList encRatPointList)

/-- `minPosPairwiseSqDist` is computable in polynomial time. -/
public theorem minPosPairwiseSqDist_polyTime :
    ComputableInPolyTime minPosPairwiseSqDist encRatPointList encRat := by
  have hrow : ComputableInPolyTime
      (fun p : List RatPoint × RatPoint => p.1.map fun y => ratSqDist p.2 y)
      (encPair encRatPointList encRatPoint) (encList encRat) :=
    ComputableInPolyTime.mapWith ratSqDist_polyTime
      (ComputableInPolyTime.snd encRatPointList encRatPoint)
      (ComputableInPolyTime.fst encRatPointList encRatPoint)
  have hall : ComputableInPolyTime
      (fun D : List RatPoint => D.flatMap fun x => D.map fun y => ratSqDist x y)
      encRatPointList (encList encRat) :=
    ComputableInPolyTime.flatMapWithInput (f := fun D x => D.map fun y => ratSqDist x y)
      ComputableInPolyTime.id' hrow
  have hfilt : ComputableInPolyTime
      (fun D : List RatPoint =>
        (D.flatMap fun x => D.map fun y => ratSqDist x y).filter fun q => decide (0 < q))
      encRatPointList (encList encRat) :=
    (ComputableInPolyTime.filter
      (ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))
        ComputableInPolyTime.id')).comp hall
  have h := listMinRat_polyTime.comp
    (ComputableInPolyTime.pair (enc₁ := encList encRat) (enc₂ := encRat)
      hfilt (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)))
  exact h.of_enc_eq fun _ => rfl

/-- `maxMatrixEntry` is computable in polynomial time. -/
public theorem maxMatrixEntry_polyTime :
    ComputableInPolyTime maxMatrixEntry (encList (encList encRat)) encRat := by
  have h := rat_foldl_max_polyTime.comp
    (ComputableInPolyTime.pair (enc₁ := encList encRat) (enc₂ := encRat)
      (ComputableInPolyTime.flatten encRat)
      (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ)))
  exact h.of_enc_eq fun _ => rfl

end Papers.arxiv_2107_07358
