module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.StringIsolationCircuit
public import CslibFrontier.Probability.BitString
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efficient String Isolation Lemma (Lemma 15)

This module completes the proof of Lemma 15 of *An Efficient Coding Theorem via Probabilistic
Representations and Its Applications* (`lipics-icalp-2021-94`, doi:10.4230/LIPIcs.ICALP.2021.94).

Building on `StringIsolationCircuit.lean`, we prove via the Expander Chernoff Bound (Theorem 13,
`theorem_13_expanderChernoff`) and the relative distance `≥ 1 / 10` of `explicitECC` (Theorem 11,
`explicitECC_relDist_ge`) that for any `W ⊆ {0, 1}^n` of size at most `ℓ`, a uniformly random seed
`u` of length `isoSeedLen n ℓ = O(log (n · ℓ))` makes the De Morgan circuit
`isolationCircuitCode n u` injective on `W` with probability at least `99 / 100`.

## Main results

* `Papers.lipics_icalp_2021_94.isolationCircuit_prob_ge`: a uniform seed `u` of length
  `isoSeedLen n ℓ` isolates every distinct pair in `W` with probability at least `99 / 100`.
* `Papers.lipics_icalp_2021_94.exists_isolation_seed`: existence of a concrete isolating seed.
* `Papers.lipics_icalp_2021_94.lemma_15_stringIsolation`: full statement of Lemma 15.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM Finset BigOperators

/-! ### Seed Bijection and Expander-Walk Distribution Comparison -/

/-- Bijection between length-`(b0 + 6 * s)` bitstrings and `Fin (2 ^ b0) × (Fin s → Label)`. -/
private noncomputable def seedEquiv (b0 s : ℕ) :
    (Fin (b0 + 6 * s) → Bool) ≃ Fin (2 ^ b0) × (Fin s → ExplicitExpanderLabel) := by
  let eBits (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    Equiv.ofBijective
      (fun r => ⟨binaryValue (List.ofFn r), by
        simpa [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn r)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r1 r2 h => by
        have hv : binaryValue (List.ofFn r1) = binaryValue (List.ofFn r2) := congrArg Fin.val h
        exact List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) hv),
        by simp⟩)
  let eSplit : (Fin (b0 + 6 * s) → Bool) ≃ (Fin b0 → Bool) × (Fin s → Fin 6 → Bool) :=
    { toFun := fun r =>
        (fun i => r ⟨i.val, by omega⟩,
         fun j c => r ⟨b0 + 6 * j.val + c.val, by omega⟩)
      invFun := fun p k =>
        if hk : k.val < b0 then p.1 ⟨k.val, hk⟩
        else p.2 ⟨(k.val - b0) / 6, by omega⟩ ⟨(k.val - b0) % 6, Nat.mod_lt _ (by omega)⟩
      left_inv := fun r => by
        funext k
        dsimp only
        split_ifs with hk
        · rfl
        · congr 1; ext; dsimp only; omega
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun c => ?_)
        · simp [i.isLt]
        · dsimp only
          have hnot : ¬ (b0 + 6 * j.val + c.val < b0) := by omega
          rw [dite_eq_right hnot]
          have hq : (b0 + 6 * j.val + c.val - b0) / 6 = j.val := by omega
          have hr : (b0 + 6 * j.val + c.val - b0) % 6 = c.val := by omega
          congr 1
          · exact Fin.ext hq
          · exact Fin.ext hr }
  exact eSplit.trans
    ((eBits b0).prodCongr (Equiv.piCongrRight fun _ => (eBits 6).trans labelEquivFin64.symm))

/-- Pointwise relation between `seedEquiv` and the walk decoded from `List.ofFn r`. -/
private theorem isoWalkVertices_ofFn {n s : ℕ} (hn : 1 ≤ n)
    (r : Fin (isoStartBits n + 6 * s) → Bool) :
    let m := eccConst * n
    let hm : 0 < m := Nat.mul_pos eccConst_pos hn
    let p := seedEquiv (isoStartBits n) s r
    let v0 : Fin m := ⟨p.1.val % m, Nat.mod_lt _ hm⟩
    isoWalkVertices n (List.ofFn r) = List.ofFn fun i : Fin (s + 1) =>
      ((stronglyExplicitExpander m).walkAt (v0, p.2) i.val).val := by
  have hlen : (List.ofFn r).length = isoStartBits n + 6 * s := List.length_ofFn
  have hsteps : ((List.ofFn r).length - isoStartBits n) / 6 = s := by rw [hlen]; omega
  have htake : (List.ofFn r).take (isoStartBits n) =
      List.ofFn (fun i : Fin (isoStartBits n) => r ⟨i.val, by omega⟩) := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  have hslice (j : Fin s) : ((List.ofFn r).drop (isoStartBits n + 6 * j.val)).take 6 =
      List.ofFn (fun c : Fin 6 => r ⟨isoStartBits n + 6 * j.val + c.val, by omega⟩) := by
    refine List.ext_getElem (by simp; omega) fun c hc _ => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hwalk := isoWalkVertices_eq_walkAt hn (List.ofFn r)
  dsimp only at hwalk ⊢
  rw [hwalk]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi_lt : i < s + 1 := by simpa using hi
  simp only [List.getElem_ofFn]
  have hdirs_eq : ∀ (k : ℕ) (hk : k ≤ s),
      (stronglyExplicitExpander (eccConst * n)).walkAt
        (⟨binaryValue ((List.ofFn r).take (isoStartBits n)) % (eccConst * n),
          Nat.mod_lt _ (Nat.mul_pos eccConst_pos hn)⟩,
         fun j : Fin (((List.ofFn r).length - isoStartBits n) / 6) =>
          labelOfNat6 (binaryValue (((List.ofFn r).drop (isoStartBits n + 6 * j.val)).take 6))) k =
      (stronglyExplicitExpander (eccConst * n)).walkAt
        (⟨(seedEquiv (isoStartBits n) s r).1.val % (eccConst * n),
          Nat.mod_lt _ (Nat.mul_pos eccConst_pos hn)⟩,
         (seedEquiv (isoStartBits n) s r).2) k := by
    intro k hk
    induction k with
    | zero =>
      simp only [RotationMap.walkAt_zero, Fin.ext_iff]
      dsimp only [seedEquiv]
      simp [htake]
    | succ k ihk =>
      rw [(stronglyExplicitExpander (eccConst * n)).walkAt_succ_of_lt _ (by omega),
        (stronglyExplicitExpander (eccConst * n)).walkAt_succ_of_lt _ (by omega),
        ihk (by omega)]
      congr 1
      dsimp only [seedEquiv]
      simp [labelEquivFin64_symm_apply, hslice ⟨k, by omega⟩]
  exact congrArg Fin.val (hdirs_eq i (by omega))

/-- Counting bound: the fraction of `b0 + 6 * s`-bit seeds hitting an expander-walk event `P` is at
most `2 * dens P`. -/
private theorem seed_event_card_le {n s : ℕ} (hn : 1 ≤ n)
    (P : Fin (eccConst * n) × (Fin s → ExplicitExpanderLabel) → Prop) [DecidablePred P] :
    ((#{r : Fin (isoStartBits n + 6 * s) → Bool |
        let p := seedEquiv (isoStartBits n) s r
        P (⟨p.1.val % (eccConst * n), Nat.mod_lt _ (Nat.mul_pos eccConst_pos hn)⟩, p.2)} : ℝ) /
      (2 ^ (isoStartBits n + 6 * s) : ℝ)) ≤
      2 * (dens {q : Fin (eccConst * n) × (Fin s → ExplicitExpanderLabel) | P q} : ℝ) := by
  let m := eccConst * n
  let b0 := isoStartBits n
  have hm : 0 < m := Nat.mul_pos eccConst_pos hn
  obtain ⟨hm_lt, hpow_le⟩ := isoStartBits_spec hn
  let S1 : Finset (Fin (b0 + 6 * s) → Bool) :=
    Finset.univ.filter fun r =>
      let p := seedEquiv b0 s r
      P (⟨p.1.val % m, Nat.mod_lt _ hm⟩, p.2)
  let S2 : Finset (Fin (2 ^ b0) × (Fin s → ExplicitExpanderLabel)) :=
    Finset.univ.filter fun p => P (⟨p.1.val % m, Nat.mod_lt _ hm⟩, p.2)
  let T : Finset (Fin m × (Fin s → ExplicitExpanderLabel)) := Finset.univ.filter P
  have hcard12 : S1.card = S2.card := by
    refine Finset.card_bij (fun r _ => seedEquiv b0 s r)
      (fun r hr => by simpa [S1, S2] using hr)
      (fun _ _ _ _ h => (seedEquiv b0 s).injective h)
      (fun p hp => ⟨(seedEquiv b0 s).symm p, by simpa [S1, S2] using hp,
        (seedEquiv b0 s).apply_symm_apply p⟩)
  have hcard2T : S2.card ≤ 2 * T.card := by
    let proj : Fin (2 ^ b0) × (Fin s → ExplicitExpanderLabel) →
        Fin m × (Fin s → ExplicitExpanderLabel) :=
      fun p => (⟨p.1.val % m, Nat.mod_lt _ hm⟩, p.2)
    have hmaps : ∀ p ∈ S2, proj p ∈ T := fun p hp => by simpa [S2, T, proj] using hp
    have hfiber : ∀ q ∈ T, (#{p ∈ S2 | proj p = q}) ≤ 2 := by
      intro q _
      let f : Fin (2 ^ b0) × (Fin s → ExplicitExpanderLabel) → Fin 2 :=
        fun p => ⟨p.1.val / m, by
          have : p.1.val < 2 * m := p.1.isLt.trans_le hpow_le
          exact Nat.div_lt_of_lt_mul (by omega)⟩
      have hinj : Set.InjOn f ({p ∈ S2 | proj p = q} : Finset _) := by
        intro p1 hp1 p2 hp2 hf
        have heq1 : proj p1 = q := (Finset.mem_filter.mp hp1).2
        have heq2 : proj p2 = q := (Finset.mem_filter.mp hp2).2
        have hdir : p1.2 = p2.2 := (congrArg Prod.snd heq1).trans (congrArg Prod.snd heq2).symm
        have hmod : p1.1.val % m = p2.1.val % m := by
          have h1 := congrArg (fun x => x.1.val) heq1
          have h2 := congrArg (fun x => x.1.val) heq2
          exact h1.trans h2.symm
        have hdiv : p1.1.val / m = p2.1.val / m := congrArg Fin.val hf
        have hval : p1.1.val = p2.1.val := by
          have d1 := Nat.div_add_mod p1.1.val m
          have d2 := Nat.div_add_mod p2.1.val m
          rw [← d1, ← d2, hdiv, hmod]
        exact Prod.ext (Fin.ext hval) hdir
      calc #{p ∈ S2 | proj p = q}
          = (({p ∈ S2 | proj p = q} : Finset _).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
        _ = 2 := by simp
    calc S2.card = ∑ q ∈ T, #{p ∈ S2 | proj p = q} := Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _q ∈ T, 2 := Finset.sum_le_sum hfiber
      _ = 2 * T.card := by simp [mul_comm]
  have hcard_prod : Fintype.card (Fin m × (Fin s → ExplicitExpanderLabel)) = m * 64 ^ s := by
    have hcardL : Fintype.card ExplicitExpanderLabel = 64 := by
      rw [Fintype.card_congr labelEquivFin64, Fintype.card_fin]
    simp [Fintype.card_prod, hcardL]
  have hdens_eq : (dens T : ℝ) = (T.card : ℝ) / ((m * 64 ^ s : ℕ) : ℝ) := by
    rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard_prod]
  change (S1.card : ℝ) / (2 ^ (b0 + 6 * s) : ℝ) ≤ 2 * (dens T : ℝ)
  rw [hdens_eq, hcard12]
  have hden1 : (0 : ℝ) < (2 ^ (b0 + 6 * s) : ℝ) := by positivity
  have hden2 : (0 : ℝ) < ((m * 64 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hden_le : ((m * 64 ^ s : ℕ) : ℝ) ≤ (2 ^ (b0 + 6 * s) : ℝ) := by
    have hnat : m * 64 ^ s ≤ 2 ^ (b0 + 6 * s) := by
      rw [pow_add, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
      exact Nat.mul_le_mul_right _ hm_lt.le
    exact_mod_cast hnat
  calc (S2.card : ℝ) / (2 ^ (b0 + 6 * s) : ℝ)
      ≤ (2 * (T.card : ℝ)) / (2 ^ (b0 + 6 * s) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard2T) hden1.le
    _ ≤ (2 * (T.card : ℝ)) / ((m * 64 ^ s : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hden2 hden_le
    _ = 2 * ((T.card : ℝ) / ((m * 64 ^ s : ℕ) : ℝ)) := by ring

/-! ### Pairwise Collision Bound and Lemma 15 -/

/-- Pairwise collision bound: for distinct `n`-bit strings `w ≠ w'` (`n ≥ 1`), the fraction of
length-`isoSeedLen n ℓ` seeds on which `isolationCircuitCode n u` collides on `w, w'` is at most
`1 / (128 * ℓ ^ 2)` (for `ℓ ≥ 1`). -/
private theorem pair_collision_prob_le {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    {w w' : List Bool} (hw : w.length = n) (hw' : w'.length = n) (hne : w ≠ w') :
    ((#{r : Fin (isoSeedLen n ℓ) → Bool |
        evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w =
          evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w'} : ℝ) /
      (2 ^ isoSeedLen n ℓ : ℝ)) ≤ 1 / (128 * (ℓ : ℝ) ^ 2) := by
  let m := eccConst * n
  let t := isoWalkLen ℓ
  let s := t - 1
  have ht_pos : 1 ≤ t := isoWalkLen_pos ℓ
  have ht_eq : s + 1 = t := by omega
  have hm : 0 < m := Nat.mul_pos eccConst_pos hn
  let f : Fin m → Bool := fun v => decide (eccBit n w v.val ≠ eccBit n w' v.val)
  have hμ : (1 / 10 : ℝ) ≤ 𝔼 v : Fin m, if f v then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole]
    have hcard : (#(Finset.univ.filter fun v : Fin m => f v = true) : ℕ) =
        #{v : Fin m | eccBit n w v.val ≠ eccBit n w' v.val} := by
      refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
      simp only [f, decide_eq_true_eq]
    rw [hcard]
    have hdist : ((m : ℕ) : ℝ) ≤
        10 * (#{v : Fin m | eccBit n w v.val ≠ eccBit n w' v.val} : ℝ) := by
      exact_mod_cast explicitECC_relDist_ge hn hw hw' hne
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hm)]
    linarith
  have hcher := theorem_13_expanderChernoff (stronglyExplicitExpander m) f
    ((isExpander_iff _ _ _ _).mp (isExpander_stronglyExplicitExpander m)).2.2
    explicitExpanderLambda_lt_one (by norm_num : (0 : ℝ) < 1 / 20) t ht_pos
  dsimp only at hcher
  let P_col : Fin m × (Fin s → ExplicitExpanderLabel) → Prop := fun q =>
    ∀ i : Fin t, f ((stronglyExplicitExpander m).walkAt q i.val) = false
  have hsub_cher :
      (dens {q : Fin m × (Fin s → ExplicitExpanderLabel) | P_col q} : ℝ) ≤
        Real.exp (-(1 - explicitExpanderLambda) * (1 / 20 : ℝ) ^ 2 * (t : ℝ) / 4) := by
    refine le_trans ?_ hcher
    have hsub :
        ({q : Fin m × (Fin s → ExplicitExpanderLabel) | P_col q} : Finset _) ⊆
        ({q : Fin m × (Fin s → ExplicitExpanderLabel) |
          (1 / (t : ℝ)) * ∑ i ∈ range t,
            (if f ((stronglyExplicitExpander m).walkAt q i) then (1 : ℝ) else 0) <
            (𝔼 v : Fin m, if f v then (1 : ℝ) else 0) - 1 / 20} : Finset _) := by
      refine Finset.monotone_filter_right _ fun q _ hq => ?_
      have hzero : ∑ i ∈ range t,
          (if f ((stronglyExplicitExpander m).walkAt q i) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hfi := hq ⟨i, Finset.mem_range.mp hi⟩
        simp [hfi]
      rw [hzero, mul_zero]
      linarith
    exact_mod_cast Finset.dens_le_dens hsub
  have hfilter_le :
      #{r : Fin (isoSeedLen n ℓ) → Bool |
          evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w'} ≤
      #{r : Fin (isoStartBits n + 6 * s) → Bool |
          let p := seedEquiv (isoStartBits n) s r
          P_col (⟨p.1.val % m, Nat.mod_lt _ hm⟩, p.2)} := by
    refine Finset.card_le_card (Finset.monotone_filter_right _ fun r _ hr => ?_)
    have hwalk_r := isoWalkVertices_ofFn (s := s) hn r
    dsimp only at hwalk_r
    rw [evalCircuitOutputs_isolationCircuitCode n _ w hw,
      evalCircuitOutputs_isolationCircuitCode n _ w' hw'] at hr
    change List.map (eccBit n w) (isoWalkVertices n (List.ofFn (n := isoStartBits n + 6 * s) r)) =
      List.map (eccBit n w') (isoWalkVertices n (List.ofFn (n := isoStartBits n + 6 * s) r)) at hr
    rw [hwalk_r] at hr
    dsimp only
    intro i
    have hi_lt : i.val < s + 1 := by omega
    have hbit := congrArg (fun l => l[i.val]?) hr
    simp only [List.getElem?_map, List.getElem?_ofFn, hi_lt, dite_true, Option.map_some,
      Option.some.injEq] at hbit
    simp only [f, decide_eq_false_iff_not, not_not]
    exact hbit
  have hstep1 :
      ((#{r : Fin (isoSeedLen n ℓ) → Bool |
          evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w'} : ℝ) /
        (2 ^ isoSeedLen n ℓ : ℝ)) ≤
        2 * Real.exp (-(1 - explicitExpanderLambda) * (1 / 20 : ℝ) ^ 2 * (t : ℝ) / 4) := by
    have h1 :
        ((#{r : Fin (isoSeedLen n ℓ) → Bool |
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w =
              evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w'} : ℝ) /
          (2 ^ isoSeedLen n ℓ : ℝ)) ≤
        ((#{r : Fin (isoStartBits n + 6 * s) → Bool |
            let p := seedEquiv (isoStartBits n) s r
            P_col (⟨p.1.val % m, Nat.mod_lt _ hm⟩, p.2)} : ℝ) /
          (2 ^ (isoStartBits n + 6 * s) : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hfilter_le) (by positivity)
    exact h1.trans ((seed_event_card_le hn P_col).trans (by linarith))
  have hexp_eq :
      -(1 - explicitExpanderLambda) * (1 / 20 : ℝ) ^ 2 * (t : ℝ) / 4 =
        -((2 * Nat.clog 2 ℓ + 8 : ℕ) : ℝ) := by
    dsimp only [t]
    rw [one_sub_explicitExpanderLambda, isoWalkLen_eq_mul_clog, isoWalkConst_eq_val]
    push_cast
    ring
  have hexp_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2e
  have hexp_bound :
      Real.exp (-((2 * Nat.clog 2 ℓ + 8 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ (2 * Nat.clog 2 ℓ + 8) := by
    have hneg : -((2 * Nat.clog 2 ℓ + 8 : ℕ) : ℝ) = ((2 * Nat.clog 2 ℓ + 8 : ℕ) : ℝ) * (-1) := by
      ring
    rw [hneg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half _
  have hℓ_le : (ℓ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ℓ := by
    exact_mod_cast Nat.le_pow_clog (by omega) ℓ
  have hpow_eq :
      2 * (1 / 2 : ℝ) ^ (2 * Nat.clog 2 ℓ + 8) =
        1 / (128 * ((2 : ℝ) ^ Nat.clog 2 ℓ) ^ 2) := by
    rw [pow_add, mul_comm 2 (Nat.clog 2 ℓ), pow_mul, one_div_pow, one_div_pow, one_div_pow]
    norm_num
    field_simp
    ring
  refine hstep1.trans ?_
  rw [hexp_eq]
  calc 2 * Real.exp (-((2 * Nat.clog 2 ℓ + 8 : ℕ) : ℝ))
      ≤ 2 * (1 / 2 : ℝ) ^ (2 * Nat.clog 2 ℓ + 8) :=
        mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
    _ = 1 / (128 * ((2 : ℝ) ^ Nat.clog 2 ℓ) ^ 2) := hpow_eq
    _ ≤ 1 / (128 * (ℓ : ℝ) ^ 2) := by
        have hℓpos : (0 : ℝ) < 128 * (ℓ : ℝ) ^ 2 := by
          have : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
          positivity
        refine one_div_le_one_div_of_le hℓpos ?_
        gcongr

/-- Decidable isolation predicate on a seed `u` for a finite set `W`. -/
private def isoGood (n : ℕ) (W : Finset (List Bool)) (u : List Bool) : Bool :=
  decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
    evalCircuitOutputs (isolationCircuitCode n u) w ≠
      evalCircuitOutputs (isolationCircuitCode n u) w')

private theorem isoGood_eq_false_iff (n : ℕ) (W : Finset (List Bool)) (u : List Bool) :
    isoGood n W u = false ↔
      ∃ w ∈ W, ∃ w' ∈ W, w ≠ w' ∧
        evalCircuitOutputs (isolationCircuitCode n u) w =
          evalCircuitOutputs (isolationCircuitCode n u) w' := by
  unfold isoGood
  simp only [decide_eq_false_iff_not, not_forall, not_not, exists_prop]

/-- Counting union bound generalized over an abstract seed length `k` (avoids unfolding `k`). -/
private theorem bad_isoGood_card_le (n k : ℕ) (W : Finset (List Bool)) :
    #{r : Fin k → Bool | isoGood n W (List.ofFn r) = false} ≤
      ∑ p ∈ (W ×ˢ W).filter (fun p => p.1 ≠ p.2),
        #{r : Fin k → Bool |
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
              evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2} := by
  let Pairs := (W ×ˢ W).filter fun p => p.1 ≠ p.2
  let Bad := Finset.univ.filter fun r : Fin k → Bool => isoGood n W (List.ofFn r) = false
  have hstep : ∀ r ∈ Bad, 1 ≤ ∑ p ∈ Pairs,
      if evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
        evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2 then 1 else 0 := by
    intro r hr
    have hbf : isoGood n W (List.ofFn r) = false := (Finset.mem_filter.mp hr).2
    obtain ⟨w, hw, w', hw', hne, heq⟩ := (isoGood_eq_false_iff n W _).mp hbf
    have hmem : (w, w') ∈ Pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hw'⟩, hne⟩
    calc 1 = (if evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w =
          evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w' then 1 else 0) := by
          rw [ite_eq_left heq]
      _ ≤ _ := Finset.single_le_sum (f := fun p : List Bool × List Bool =>
          if evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2 then 1 else 0)
          (fun _ _ => Nat.zero_le _) hmem
  calc Bad.card = ∑ _r ∈ Bad, 1 := by simp
    _ ≤ ∑ r ∈ Bad, ∑ p ∈ Pairs,
          if evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2 then 1 else 0 :=
        Finset.sum_le_sum hstep
    _ = ∑ p ∈ Pairs, ∑ r ∈ Bad,
          if evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2 then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ Pairs, ∑ r : Fin k → Bool,
          if evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2 then 1 else 0 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ p ∈ Pairs, #{r : Fin k → Bool |
          evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2} := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]

/-- **Random-seed isolation probability `≥ 99 / 100`**: for any `n, ℓ : ℕ` and any finite set
`W ⊆ {0, 1}^n` of size at most `ℓ`, a uniform random seed `u` of length `isoSeedLen n ℓ` makes
`isolationCircuitCode n u` injective on `W` with probability at least `99 / 100`. -/
theorem isolationCircuit_prob_ge (n ℓ : ℕ) (W : Finset (List Bool))
    (hW_len : ∀ w ∈ W, w.length = n) (hW_card : W.card ≤ ℓ) :
    (((BitString.uniformList (isoSeedLen n ℓ)).map fun u =>
        decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          evalCircuitOutputs (isolationCircuitCode n u) w ≠
            evalCircuitOutputs (isolationCircuitCode n u) w')) true).toReal ≥ 99 / 100 := by
  change (((BitString.uniformList (isoSeedLen n ℓ)).map (isoGood n W)) true).toReal ≥ 99 / 100
  rw [BitString.uniformList_map_apply]
  have h2pow_pos : (0 : ℝ) < (2 ^ isoSeedLen n ℓ : ℝ) := by positivity
  have htoReal :
      (((#(Finset.univ.filter fun r : Fin (isoSeedLen n ℓ) → Bool =>
            isoGood n W (List.ofFn r) = true) : ENNReal) / 2 ^ isoSeedLen n ℓ).toReal) =
        ((#(Finset.univ.filter fun r : Fin (isoSeedLen n ℓ) → Bool =>
            isoGood n W (List.ofFn r) = true) : ℝ) / (2 ^ isoSeedLen n ℓ : ℝ)) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [htoReal]
  by_cases htriv : n = 0 ∨ W.card ≤ 1
  · have hall : ∀ r : Fin (isoSeedLen n ℓ) → Bool, isoGood n W (List.ofFn r) = true := by
      intro r
      simp only [isoGood, decide_eq_true_eq]
      intro w hw w' hw' hne
      rcases htriv with rfl | hcard1
      · have h1 := List.eq_nil_of_length_eq_zero (hW_len w hw)
        have h2 := List.eq_nil_of_length_eq_zero (hW_len w' hw')
        exact absurd (h1.trans h2.symm) hne
      · exact absurd (Finset.card_le_one.mp hcard1 w hw w' hw') hne
    have hfilt : (Finset.univ.filter fun r : Fin (isoSeedLen n ℓ) → Bool =>
        isoGood n W (List.ofFn r) = true) = Finset.univ :=
      Finset.filter_true_of_mem fun r _ => hall r
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [div_self h2pow_pos.ne']
    norm_num
  push Not at htriv
  obtain ⟨hn0, hcard2⟩ := htriv
  have hn : 1 ≤ n := by omega
  have hℓ : 1 ≤ ℓ := by omega
  let Good : Finset (Fin (isoSeedLen n ℓ) → Bool) :=
    Finset.univ.filter fun r => isoGood n W (List.ofFn r) = true
  let Bad : Finset (Fin (isoSeedLen n ℓ) → Bool) :=
    Finset.univ.filter fun r => isoGood n W (List.ofFn r) = false
  have hcomp : (Good.card : ℝ) + (Bad.card : ℝ) = (2 ^ isoSeedLen n ℓ : ℝ) := by
    have hdisj : Disjoint Good Bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : Good ∪ Bad = Finset.univ := by
      ext r; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases isoGood n W (List.ofFn r) <;> simp
    have hnat : Good.card + Bad.card = 2 ^ isoSeedLen n ℓ := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hnat
  let Pairs := (W ×ˢ W).filter fun p => p.1 ≠ p.2
  have hbad_le : (Bad.card : ℝ) / (2 ^ isoSeedLen n ℓ : ℝ) ≤ 1 / 128 := by
    have hsum : (Bad.card : ℝ) / (2 ^ isoSeedLen n ℓ : ℝ) ≤
        ∑ p ∈ Pairs,
          ((#{r : Fin (isoSeedLen n ℓ) → Bool |
              evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
                evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2} : ℝ) /
            (2 ^ isoSeedLen n ℓ : ℝ)) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ h2pow_pos.le
      exact_mod_cast bad_isoGood_card_le n (isoSeedLen n ℓ) W
    refine hsum.trans ?_
    have hterm : ∀ p ∈ Pairs,
        ((#{r : Fin (isoSeedLen n ℓ) → Bool |
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
              evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2} : ℝ) /
          (2 ^ isoSeedLen n ℓ : ℝ)) ≤ 1 / (128 * (ℓ : ℝ) ^ 2) := by
      intro p hp
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hne := (Finset.mem_filter.mp hp).2
      exact pair_collision_prob_le hn hℓ (hW_len p.1 hmem.1) (hW_len p.2 hmem.2) hne
    have hpairs_le : (Pairs.card : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
      have h1 : Pairs.card ≤ (W ×ˢ W).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at h1
      have h2 : W.card * W.card ≤ ℓ * ℓ := Nat.mul_le_mul hW_card hW_card
      have h3 : (Pairs.card : ℝ) ≤ ((ℓ * ℓ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      simpa only [Nat.cast_mul, sq] using h3
    calc ∑ p ∈ Pairs,
            ((#{r : Fin (isoSeedLen n ℓ) → Bool |
                evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.1 =
                  evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) p.2} : ℝ) /
              (2 ^ isoSeedLen n ℓ : ℝ))
        ≤ ∑ _p ∈ Pairs, (1 / (128 * (ℓ : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (Pairs.card : ℝ) * (1 / (128 * (ℓ : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) ^ 2 * (1 / (128 * (ℓ : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hpairs_le (by positivity)
      _ = 1 / 128 := by
          have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hℓ_ne]
  have hgood_eq : (Good.card : ℝ) / (2 ^ isoSeedLen n ℓ : ℝ) =
      1 - (Bad.card : ℝ) / (2 ^ isoSeedLen n ℓ : ℝ) := by
    field_simp [h2pow_pos.ne']
    linarith
  linarith

/-- Existence of a good seed `u` of length `isoSeedLen n ℓ` isolating every distinct pair in `W`. -/
theorem exists_isolation_seed (n ℓ : ℕ) (W : Finset (List Bool))
    (hW_len : ∀ w ∈ W, w.length = n) (hW_card : W.card ≤ ℓ) :
    ∃ u : List Bool, u.length = isoSeedLen n ℓ ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        evalCircuitOutputs (isolationCircuitCode n u) w ≠
          evalCircuitOutputs (isolationCircuitCode n u) w' := by
  have hprob := isolationCircuit_prob_ge n ℓ W hW_len hW_card
  rw [BitString.uniformList_map_apply] at hprob
  by_contra hnone
  push Not at hnone
  have hempty :
      (Finset.univ.filter fun r : Fin (isoSeedLen n ℓ) → Bool =>
        decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w ≠
            evalCircuitOutputs (isolationCircuitCode n (List.ofFn r)) w') = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    simp only [decide_eq_true_eq]
    intro hall
    obtain ⟨w, hw, w', hw', hne, heq⟩ := hnone (List.ofFn r) List.length_ofFn
    exact hall w hw w' hw' hne heq
  rw [hempty] at hprob
  simp at hprob
  linarith

/-- **Lemma 15 (String Isolation Lemma)**: there exist a deterministic polynomial-time circuit
generator `M(1^n, u)` and seed/output length bounds `s(n, ℓ) = O(log (n · ℓ))`, `t(ℓ) = O(log ℓ)`
such that for every `n, ℓ` and every set `W ⊆ {0, 1}^n` of size at most `ℓ`, a uniform random seed
`u ∈ {0, 1}^{s(n, ℓ)}` (and hence at least one concrete `u`) makes `M(1^n, u)` output a valid
De Morgan Boolean circuit `H : Circuit Boolean.signature n (t ℓ)` separating every distinct pair
`w, w' ∈ W` with probability at least `99 / 100`. -/
theorem lemma_15_stringIsolation :
    ∃ (M : ℕ × List Bool → CircuitCode) (s : ℕ → ℕ → ℕ) (t : ℕ → ℕ) (C_s C_t : ℕ),
      ComputableInPolyTime M (encPair encUnary encBits) Boolean.encCode ∧
      (∀ n ℓ, s n ℓ ≤ C_s * (Nat.clog 2 (n + 1) + Nat.clog 2 ℓ + 1)) ∧
      (∀ ℓ, t ℓ ≤ C_t * (Nat.clog 2 ℓ + 1)) ∧
      (∀ n ℓ (u : List Bool), u.length = s n ℓ →
        ∃ c : Circuit Boolean.signature n (t ℓ),
          Circuit.ofCode n (t ℓ) (M (n, u)) = some c ∧
          ∀ w : List Bool, w.length = n →
            evalCircuitOutputs (M (n, u)) w =
              List.ofFn (c.eval Boolean.interpretation (BitString.ofList n w))) ∧
      (∀ n ℓ (W : Finset (List Bool)),
        (∀ w ∈ W, w.length = n) → W.card ≤ ℓ →
        (((BitString.uniformList (s n ℓ)).map fun u =>
            decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
              evalCircuitOutputs (M (n, u)) w ≠ evalCircuitOutputs (M (n, u)) w')) true).toReal ≥
          99 / 100 ∧
        ∃ u : List Bool, u.length = s n ℓ ∧
          ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
            evalCircuitOutputs (M (n, u)) w ≠ evalCircuitOutputs (M (n, u)) w') := by
  refine ⟨fun p => isolationCircuitCode p.1 p.2, isoSeedLen, isoWalkLen,
    48 * isoWalkConst + Nat.clog 2 eccConst + 10, 8 * isoWalkConst,
    computableInPolyTime_isolationCircuitCode, ?_, ?_, ?_, ?_⟩
  · intro n ℓ
    rw [isoSeedLen_eq_add, isoWalkLen_eq_mul_clog]
    have hb0 := isoStartBits_le_clog_const n
    have hw : 6 * (isoWalkConst * (2 * Nat.clog 2 ℓ + 8) - 1) ≤
        12 * isoWalkConst * Nat.clog 2 ℓ + 48 * isoWalkConst := by
      have hsub : isoWalkConst * (2 * Nat.clog 2 ℓ + 8) - 1 ≤
          isoWalkConst * (2 * Nat.clog 2 ℓ + 8) := Nat.sub_le _ _
      nlinarith
    nlinarith
  · intro ℓ
    rw [isoWalkLen_eq_mul_clog]
    nlinarith
  · intro n ℓ u hu
    have hlen_vs : (isoWalkVertices n u).length = isoWalkLen ℓ :=
      length_isoWalkVertices_of_seedLen n ℓ hu
    have hsome := isSome_ofCode_isolationCircuitCode n u
    rw [hlen_vs] at hsome
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨c, hc, fun w hw => ?_⟩
    have hcode : c.code = isolationCircuitCode n u := Circuit.code_of_ofCode_eq_some hc
    have hw_ofFn : List.ofFn (BitString.ofList n w) = w := by
      refine List.ext_getElem (by simp [hw]) fun i hi _ => ?_
      have hi_n : i < n := by simpa using hi
      simp only [List.getElem_ofFn, BitString.ofList]
      rw [List.getD_eq_getElem _ _ (by omega)]
    dsimp only
    conv_lhs => rw [← hcode, ← hw_ofFn]
    exact evalCircuitOutputs_code c (BitString.ofList n w)
  · intro n ℓ W hW_len hW_card
    exact ⟨isolationCircuit_prob_ge n ℓ W hW_len hW_card,
      exists_isolation_seed n ℓ W hW_len hW_card⟩

end Papers.lipics_icalp_2021_94
