module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Computability.RandomizedCost
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: One-Pass Space Lower Bound for Exact `MC` and `UC`

This file formalizes Section 5.1 of McGregor, Tench, and Vu (arXiv:2102.08476): any single-pass
randomized streaming algorithm solving exact `Max Coverage` (`MC`) or exact `Max Unique Coverage`
(`UC`) with probability at least `9 / 10` on streams of `d`-element sets requires `Ω(k ^ d)` bits
of space (explicitly `((k - 1) / d + 1) ^ d ≤ 2 * b`, hence `(k / d) ^ d ≤ 2 * b`).

We prove this unconditionally under standard Lean axioms in two stages:
1. `oneWay_index_lower_bound`: the information-theoretic `INDEX(N)` one-pass streaming lower bound
   `(1 - h₂(δ)) * N ≤ b` via Yao's averaging (`Cslib.RandomizedCost`), entropy additivity on
   independent coordinates (`Cslib.Probability.PMF.entropy_pi`), subadditivity, Fano's inequality
   (`Cslib.Probability.PMF.conditionalEntropy_map_le_binEntropy_add_mul_logb`), and concavity of
   binary entropy (`Real.strictConcave_binEntropy`), yielding `N ≤ 2 * b` at error `δ = 1 / 10`.
2. A `d`-partite hypergraph reduction from `INDEX(M ^ d)` with `M = (k - 1) / d + 1` to exact
   `k`-matching (`MC = d * k` and `UC = d * k` iff `x a* = true`) on `d`-uniform streams.

## Main results

* `Papers.arxiv_2102_08476.oneWay_index_lower_bound`: one-pass `INDEX(N)` space lower bound.
* `Papers.arxiv_2102_08476.theorem_lower_bound_exact_mc`: Section 5.1 exact `MC` lower bound.
* `Papers.arxiv_2102_08476.theorem_lower_bound_exact_uc`: Section 5.1 exact `UC` lower bound.
* `Papers.arxiv_2102_08476.theorem_lower_bound_exact_mc_val`,
  `Papers.arxiv_2102_08476.theorem_lower_bound_exact_uc_val`: value-estimation counterparts.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming Cslib.Probability

/-! ### One-Pass `INDEX(N)` Lower Bound via Fano's Inequality -/

section IndexLowerBound

private theorem entropy_subadd_fin {α : Type*} [Finite α] :
    ∀ {n : ℕ} (q : PMF (Fin n → α)),
      PMF.entropy q ≤ ∑ i : Fin n, PMF.entropy (q.map fun x => x i)
  | 0, q => by
      have hsub : q.support.Subsingleton := fun x _ y _ => Subsingleton.elim x y
      simp [PMF.entropy_eq_zero_of_subsingleton_support q hsub]
  | n + 1, q => by
      let e : (Fin (n + 1) → α) → α × (Fin n → α) := fun x => (x 0, fun j => x j.succ)
      have he : Function.Injective e := by
        intro x y hxy
        have h0 : x 0 = y 0 := congrArg Prod.fst hxy
        have hs : (fun j : Fin n => x j.succ) = (fun j : Fin n => y j.succ) :=
          congrArg Prod.snd hxy
        funext i
        refine Fin.cases h0 (fun j => congrFun hs j) i
      have h1 : PMF.entropy q = PMF.entropy (q.map e) :=
        (PMF.entropy_map_of_injective q he).symm
      have h2 := PMF.entropy_le_entropy_map_fst_add_entropy_map_snd (q.map e)
      have hfst : (q.map e).map Prod.fst = q.map fun x => x 0 := by rw [PMF.map_comp]; rfl
      have hsnd : (q.map e).map Prod.snd = q.map fun x => fun j => x j.succ := by
        rw [PMF.map_comp]; rfl
      have hih := entropy_subadd_fin (q.map fun x => fun j : Fin n => x j.succ)
      have hih' : (∑ j : Fin n, PMF.entropy ((q.map fun x => fun j : Fin n => x j.succ).map
          fun y => y j)) = ∑ j : Fin n, PMF.entropy (q.map fun x => x j.succ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PMF.map_comp]; rfl
      rw [hfst, hsnd] at h2
      rw [hih'] at hih
      rw [Fin.sum_univ_succ]
      linarith

private theorem conditionalEntropy_subadd_fin {β α : Type*} [Finite β] [Finite α] {N : ℕ}
    (pX : PMF (Fin N → α)) (M : (Fin N → α) → β) :
    PMF.conditionalEntropy (pX.map fun x => (M x, x)) ≤
      ∑ i : Fin N, PMF.conditionalEntropy (pX.map fun x => (M x, x i)) := by
  let := Fintype.ofFinite β
  let joint : PMF (β × (Fin N → α)) := pX.map fun x => (M x, x)
  rw [PMF.conditionalEntropy_eq_sum]
  calc ∑ w : β, ((joint.map Prod.fst) w).toReal * PMF.entropy (PMF.conditionalSnd joint w)
      ≤ ∑ w : β, ((joint.map Prod.fst) w).toReal *
          ∑ i : Fin N, PMF.entropy ((PMF.conditionalSnd joint w).map fun x => x i) := by
        refine Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (entropy_subadd_fin _) ENNReal.toReal_nonneg
    _ = ∑ i : Fin N, ∑ w : β, ((joint.map Prod.fst) w).toReal *
          PMF.entropy ((PMF.conditionalSnd joint w).map fun x => x i) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ i : Fin N, PMF.conditionalEntropy (pX.map fun x => (M x, x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← PMF.conditionalEntropy_bind_pair]
        congr 1
        have hrec := congrArg (PMF.map (Prod.map id (fun x : Fin N → α => x i)))
          (PMF.bind_conditionalSnd joint)
        have h1 : (joint.map Prod.fst).bind
            (fun w => ((PMF.conditionalSnd joint w).map fun x => x i).map (w, ·)) =
            ((joint.map Prod.fst).bind fun w => (PMF.conditionalSnd joint w).map (w, ·)).map
              (Prod.map id (fun x : Fin N → α => x i)) := by
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        rw [h1, hrec, PMF.map_comp]
        rfl

/-- **One-Pass `INDEX(N)` Streaming Lower Bound**: any one-pass randomized streaming algorithm
using at most `b` bits of memory on streams of length at most `m` that recovers any queried bit
`x i` of `x : Fin N → Bool` from `alice x ++ bob i` with error at most `δ ≤ 1 / 2` satisfies
`(1 - Real.binEntropy δ / Real.log 2) * N ≤ b`. -/
theorem oneWay_index_lower_bound {σ α β : Type*} {N m b : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (μ : Randomized σ α β) (hsp : μ.SpaceLE m b)
    (alice : (Fin N → Bool) → List α) (halice : ∀ x, (alice x).length ≤ m)
    (bob : Fin N → List α) (dec : β → Bool)
    (herr : ∀ (x : Fin N → Bool) (i : Fin N),
      (μ.toOuterMeasure {A | dec (A.run (alice x ++ bob i)) ≠ x i}).toReal ≤ δ) :
    (1 - Real.binEntropy δ / Real.log 2) * (N : ℝ) ≤ (b : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let pX : PMF (Fin N → Bool) := PMF.pi fun _ : Fin N => PMF.uniformOfFintype Bool
  let ν : PMF ((Fin N → Bool) × Fin N) :=
    pX.bind fun x => (PMF.uniformOfFintype (Fin N)).map (x, ·)
  let C : Cslib.RandomizedCost (Algorithm σ α β) ((Fin N → Bool) × Fin N) Bool :=
    { eval := fun A p => dec (A.run (alice p.1 ++ bob p.2)), cost := fun _ => 0 }
  have hSolves : C.Solves μ δ (fun p z => z = p.1 p.2) Set.univ := by
    rintro ⟨x, i⟩ _
    simpa [C, Cslib.RandomizedCost.errorProb, PMF.errorProb] using herr x i
  obtain ⟨A, hA_supp, hA_err⟩ := hSolves.exists_distributionalError_le ν (fun _ _ => trivial)
  obtain ⟨enc, henc⟩ := hsp A hA_supp
  have : Nonempty σ := ⟨A.init⟩
  let M : (Fin N → Bool) → Cslib.BitString b := fun x => enc (A.state (alice x))
  let inv : Cslib.BitString b → σ := Function.invFunOn enc (A.reachable m)
  let g : Fin N → Cslib.BitString b → Bool :=
    fun i w => dec (A.output (A.stateFrom (inv w) (bob i)))
  have hg_eq (x : Fin N → Bool) (i : Fin N) :
      g i (M x) = dec (A.run (alice x ++ bob i)) := by
    have hreach : A.state (alice x) ∈ A.reachable m := A.state_mem_reachable (halice x)
    have hinv : inv (M x) = A.state (alice x) := henc.leftInvOn_invFunOn hreach
    simp only [g, hinv, Algorithm.run, Algorithm.state_append]
  -- Average per-coordinate error `e i` is at most `δ`
  let e : Fin N → ℝ := fun i => (pX.toOuterMeasure {x | g i (M x) ≠ x i}).toReal
  have he_mem (i : Fin N) : e i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using PMF.toOuterMeasure_le_one pX _)
  have havg_eq : (∑ i : Fin N, e i) / (N : ℝ) =
      C.distributionalError A ν (fun p z => z = p.1 p.2) := by
    have herr_sum : C.distributionalError A ν (fun p z => z = p.1 p.2) =
        ∑ p : (Fin N → Bool) × Fin N,
          if dec (A.run (alice p.1 ++ bob p.2)) = p.1 p.2 then 0 else (ν p).toReal :=
      PMF.errorProb_eq_sum _ ν A
    rw [herr_sum, Fintype.sum_prod_type]
    have hν_apply (x : Fin N → Bool) (i : Fin N) :
        (ν (x, i)).toReal = (pX x).toReal * (N : ℝ)⁻¹ := by
      have h1 : ν (x, i) = pX x * (PMF.uniformOfFintype (Fin N)) i := by
        simpa [ν] using PMF.bind_map_prodMk_apply pX (fun _ => PMF.uniformOfFintype (Fin N)) (x, i)
      rw [h1, ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have he_sum (i : Fin N) : e i =
        ∑ x : Fin N → Bool, if g i (M x) = x i then 0 else (pX x).toReal := by
      dsimp only [e]
      rw [PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : g i (M x) = x i <;> simp [h]
    simp_rw [he_sum, Finset.sum_div, div_eq_mul_inv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hg_eq x i, hν_apply x i]
    split_ifs <;> simp
  have havg_le : (∑ i : Fin N, e i) / (N : ℝ) ≤ δ := havg_eq.symm ▸ hA_err
  -- Entropy accounting: `H(X) = N`, `H(M) ≤ b`, `H(X | M) ≤ ∑ i H(X_i | M)`
  have hHX : PMF.entropy pX = (N : ℝ) := by
    rw [PMF.entropy_pi]
    simp [PMF.entropy_uniform, Fintype.card_bool]
  have hHM : PMF.entropy (pX.map M) ≤ (b : ℝ) := by
    refine (PMF.entropy_le_log_card (pX.map M)).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hH_split : PMF.entropy pX =
      PMF.entropy (pX.map M) + PMF.conditionalEntropy (pX.map fun x => (M x, x)) := by
    have hinj : Function.Injective (fun x : Fin N → Bool => (M x, x)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hfst : (pX.map fun x => (M x, x)).map Prod.fst = pX.map M := by
      rw [PMF.map_comp]; rfl
    rw [PMF.conditionalEntropy, hfst, PMF.entropy_map_of_injective pX hinj]
    ring
  have hFano_i (i : Fin N) :
      PMF.conditionalEntropy (pX.map fun x => (M x, x i)) ≤ Real.binEntropy (e i) / Real.log 2 := by
    have hF := PMF.conditionalEntropy_map_le_binEntropy_add_mul_logb pX (fun x => x i) M (g i)
    have hcard : ((Fintype.card Bool : ℝ) - 1) = 1 := by norm_num
    rw [hcard, Real.logb_one, mul_zero, add_zero] at hF
    exact hF
  have hJ : (∑ i : Fin N, Real.binEntropy (e i)) / (N : ℝ) ≤
      Real.binEntropy ((∑ i : Fin N, e i) / (N : ℝ)) := by
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hconc := Real.strictConcave_binEntropy.concaveOn.le_map_sum
      (t := (Finset.univ : Finset (Fin N))) (w := fun _ => (N : ℝ)⁻¹) (p := e)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hNposR.ne'])
      (fun i _ => he_mem i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconc
    simpa only [div_eq_inv_mul] using hconc
  have havg_nn : 0 ≤ (∑ i : Fin N, e i) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => (he_mem i).1) (Nat.cast_nonneg _)
  have hmono : Real.binEntropy ((∑ i : Fin N, e i) / (N : ℝ)) ≤ Real.binEntropy δ :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨havg_nn, havg_le.trans (by linarith)⟩ ⟨hδ0, by linarith⟩ havg_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hcond_le : PMF.conditionalEntropy (pX.map fun x => (M x, x)) ≤
      (N : ℝ) * (Real.binEntropy δ / Real.log 2) := by
    calc PMF.conditionalEntropy (pX.map fun x => (M x, x))
        ≤ ∑ i : Fin N, PMF.conditionalEntropy (pX.map fun x => (M x, x i)) :=
          conditionalEntropy_subadd_fin pX M
      _ ≤ ∑ i : Fin N, Real.binEntropy (e i) / Real.log 2 :=
          Finset.sum_le_sum fun i _ => hFano_i i
      _ = (∑ i : Fin N, Real.binEntropy (e i)) / Real.log 2 := (Finset.sum_div _ _ _).symm
      _ = (N : ℝ) * (((∑ i : Fin N, Real.binEntropy (e i)) / (N : ℝ)) / Real.log 2) := by
          field_simp [hNposR.ne']
      _ ≤ (N : ℝ) * (Real.binEntropy δ / Real.log 2) := by
          gcongr
          exact hJ.trans hmono
  linarith

private theorem binEntropy_one_tenth_div_log_two_lt_half :
    Real.binEntropy (1 / 10 : ℝ) / Real.log 2 < 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_lt_iff₀ hlog2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  have h1 : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
  rw [h1]
  have hlog_eq : -(1 / 10 : ℝ) * Real.log (1 / 10) + -(9 / 10 : ℝ) * Real.log (9 / 10) =
      (1 / 10 : ℝ) * Real.log (10 * (10 / 9 : ℝ) ^ 9) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [hlog_eq]
  have hnum : (10 : ℝ) * (10 / 9 : ℝ) ^ 9 < (2 : ℝ) ^ 5 := by norm_num
  have hlog_lt : Real.log (10 * (10 / 9 : ℝ) ^ 9) < 5 * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hnum
    rwa [Real.log_pow] at this
  linarith

private theorem oneWay_index_lower_bound_one_tenth {σ α β : Type*} {N m b : ℕ}
    (μ : Randomized σ α β) (hsp : μ.SpaceLE m b)
    (alice : (Fin N → Bool) → List α) (halice : ∀ x, (alice x).length ≤ m)
    (bob : Fin N → List α) (dec : β → Bool)
    (herr : ∀ (x : Fin N → Bool) (i : Fin N),
      (μ.toOuterMeasure {A | dec (A.run (alice x ++ bob i)) ≠ x i}).toReal ≤ 1 / 10) :
    N ≤ 2 * b := by
  have h := oneWay_index_lower_bound (by norm_num) (by norm_num) μ hsp alice halice bob dec herr
  have hlt := binEntropy_one_tenth_div_log_two_lt_half
  have hN : (N : ℝ) ≤ 2 * (b : ℝ) := by
    have hhalf : (1 / 2 : ℝ) * (N : ℝ) ≤
        (1 - Real.binEntropy (1 / 10 : ℝ) / Real.log 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  exact_mod_cast hN

end IndexLowerBound

/-! ### `d`-Partite Hypergraph Matching Gadget -/

section MatchingGadget

/-- Universe for the `d`-partite hypergraph matching reduction (`d ≥ 2`). -/
private abbrev GadgetUniv (d k : ℕ) : Type :=
  let M := (k - 1) / d + 1
  (Fin d × Fin M) ⊕
    ((Fin (d * (M - 1)) × Fin (d - 1)) ⊕ (Fin ((k - 1) - d * (M - 1)) × Fin d))

private def skipFin {M : ℕ} (j0 : Fin M) (t : Fin (M - 1)) : Fin M :=
  ⟨if t.val < j0.val then t.val else t.val + 1, by split_ifs <;> omega⟩

private theorem skipFin_ne {M : ℕ} (j0 : Fin M) (t : Fin (M - 1)) : skipFin j0 t ≠ j0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipFin] at hv
  split_ifs at hv <;> omega

private theorem skipFin_injective {M : ℕ} (j0 : Fin M) : Function.Injective (skipFin j0) := by
  intro t1 t2 h
  have hv := congrArg Fin.val h
  simp only [skipFin] at hv
  ext
  split_ifs at hv <;> omega

private theorem exists_skipFin_eq {M : ℕ} {j0 j : Fin M} (hne : j ≠ j0) :
    ∃ t : Fin (M - 1), skipFin j0 t = j := by
  by_cases hlt : j.val < j0.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    ext; simp [skipFin, hlt]
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    have hgt : j0.val < j.val := by
      have : j.val ≠ j0.val := fun h => hne (Fin.ext h)
      omega
    ext; simp only [skipFin]
    rw [ite_eq_right (by omega : ¬(j.val - 1 < j0.val))]
    omega

private def aliceEdge (d k : ℕ) (a : Fin d → Fin ((k - 1) / d + 1)) : Finset (GadgetUniv d k) :=
  Finset.univ.image fun r : Fin d => Sum.inl (r, a r)

private theorem card_aliceEdge (d k : ℕ) (a : Fin d → Fin ((k - 1) / d + 1)) :
    (aliceEdge d k a).card = d := by
  rw [aliceEdge, card_image_of_injective]
  · simp
  · intro r1 r2 h
    exact (Prod.mk.inj (Sum.inl.inj h)).1

private def bobBlock (d k : ℕ) (a : Fin d → Fin ((k - 1) / d + 1))
    (r : Fin d) (t : Fin (((k - 1) / d + 1) - 1)) : Finset (GadgetUniv d k) :=
  let q := finProdFinEquiv (r, t)
  insert (Sum.inl (r, skipFin (a r) t))
    (Finset.univ.image fun s : Fin (d - 1) => Sum.inr (Sum.inl (q, s)))

private theorem card_bobBlock {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (a : Fin d → Fin ((k - 1) / d + 1))
    (r : Fin d) (t : Fin (((k - 1) / d + 1) - 1)) :
    (bobBlock d k a r t).card = d := by
  rw [bobBlock, card_insert_of_notMem, card_image_of_injective]
  · simp; omega
  · intro s1 s2 h
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
  · simp

private def bobPad (d k : ℕ) (u : Fin ((k - 1) - d * (((k - 1) / d + 1) - 1))) :
    Finset (GadgetUniv d k) :=
  Finset.univ.image fun s : Fin d => Sum.inr (Sum.inr (u, s))

private theorem card_bobPad (d k : ℕ) (u : Fin ((k - 1) - d * (((k - 1) / d + 1) - 1))) :
    (bobPad d k u).card = d := by
  rw [bobPad, card_image_of_injective]
  · simp
  · intro s1 s2 h
    exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2

private theorem pairwiseDisjoint_of_card_biUnion_eq_sum {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} (heq : (covered C).card = ∑ S ∈ C, S.card) :
    (C : Set (Finset α)).PairwiseDisjoint id := by
  intro S hS T hT hne
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hxS hxT
  have hSmem : S ∈ C := hS
  have hTmem : T ∈ C.erase S := mem_erase.mpr ⟨hne.symm, hT⟩
  have hcov : covered C = S ∪ (T ∪ covered ((C.erase S).erase T)) := by
    ext y
    simp only [mem_covered, mem_union, mem_erase]
    constructor
    · rintro ⟨U, hU, hyU⟩
      by_cases hUS : U = S
      · exact Or.inl (hUS ▸ hyU)
      · by_cases hUT : U = T
        · exact Or.inr (Or.inl (hUT ▸ hyU))
        · exact Or.inr (Or.inr ⟨U, ⟨hUT, hUS, hU⟩, hyU⟩)
    · rintro (hy | hy | ⟨U, ⟨_, _, hU⟩, hyU⟩)
      · exact ⟨S, hSmem, hy⟩
      · exact ⟨T, hT, hy⟩
      · exact ⟨U, hU, hyU⟩
  have h1 : (covered C).card ≤ (S ∪ T).card + (covered ((C.erase S).erase T)).card := by
    rw [hcov, ← union_assoc]; exact card_union_le _ _
  have h2 : (S ∪ T).card < S.card + T.card := by
    have hpos : 0 < (S ∩ T).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxS, hxT⟩⟩
    have hinc := card_union_add_card_inter S T
    omega
  have h3 : (covered ((C.erase S).erase T)).card ≤ ∑ U ∈ (C.erase S).erase T, U.card :=
    card_covered_le_sum_card _
  have hsum : ∑ U ∈ C, U.card = S.card + T.card + ∑ U ∈ (C.erase S).erase T, U.card := by
    rw [← add_sum_erase C (fun U => U.card) hSmem,
      ← add_sum_erase (C.erase S) (fun U => U.card) hTmem, add_assoc]
  omega

private theorem card_uniquelyCovered_of_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} (hpd : (C : Set (Finset α)).PairwiseDisjoint id) :
    (uniquelyCovered C).card = ∑ S ∈ C, S.card := by
  have huc : uniquelyCovered C = covered C := by
    ext x
    simp only [mem_uniquelyCovered_iff_existsUnique, mem_covered]
    constructor
    · rintro ⟨S, ⟨hS, hxS⟩, _⟩; exact ⟨S, hS, hxS⟩
    · rintro ⟨S, hS, hxS⟩
      refine ⟨S, ⟨hS, hxS⟩, fun T ⟨hT, hxT⟩ => ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hpd hT hS hne) hxT hxS
  rw [huc]
  clear huc
  induction C using Finset.induction_on with
  | empty => simp [covered_empty]
  | insert S D hSD ih =>
    have hpdD : (D : Set (Finset α)).PairwiseDisjoint id :=
      hpd.subset (by intro T hT; exact mem_insert_of_mem hT)
    have hdisj : Disjoint S (covered D) := by
      rw [Finset.disjoint_left]
      intro x hxS hxD
      obtain ⟨T, hTD, hxT⟩ := mem_covered.mp hxD
      have hne : S ≠ T := fun h => hSD (h ▸ hTD)
      exact Finset.disjoint_left.mp (hpd (mem_insert_self S D) (mem_insert_of_mem hTD) hne) hxS hxT
    rw [card_covered_insert_of_disjoint hdisj, ih hpdD, sum_insert hSD, add_comm]

private noncomputable def aliceStream2 (d k : ℕ)
    (x : (Fin d → Fin ((k - 1) / d + 1)) → Bool) : List (Finset (GadgetUniv d k)) :=
  (Finset.univ.filter fun a => x a = true).toList.map (aliceEdge d k)

private noncomputable def bobBlocksFinset (d k : ℕ)
    (a : Fin d → Fin ((k - 1) / d + 1)) : Finset (Finset (GadgetUniv d k)) :=
  (Finset.univ : Finset (Fin d × Fin (((k - 1) / d + 1) - 1))).image fun p =>
    bobBlock d k a p.1 p.2

private noncomputable def bobPadsFinset (d k : ℕ) : Finset (Finset (GadgetUniv d k)) :=
  (Finset.univ : Finset (Fin ((k - 1) - d * (((k - 1) / d + 1) - 1)))).image (bobPad d k)

private noncomputable def bobStream2 (d k : ℕ)
    (a : Fin d → Fin ((k - 1) / d + 1)) : List (Finset (GadgetUniv d k)) :=
  (bobBlocksFinset d k a ∪ bobPadsFinset d k).toList

private theorem bobBlock_inj {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (a : Fin d → Fin ((k - 1) / d + 1)) :
    Function.Injective (fun p : Fin d × Fin (((k - 1) / d + 1) - 1) => bobBlock d k a p.1 p.2) := by
  intro p1 p2 heq
  dsimp only at heq
  have hmem : Sum.inr (Sum.inl (finProdFinEquiv p1, (⟨0, by omega⟩ : Fin (d - 1)))) ∈
      bobBlock d k a p2.1 p2.2 := by
    rw [← heq, bobBlock]
    exact mem_insert_of_mem (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩)
  simp only [bobBlock, mem_insert, mem_image, mem_univ, true_and, reduceCtorEq, false_or] at hmem
  obtain ⟨_, hs⟩ := hmem
  exact finProdFinEquiv.injective (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hs))).1.symm

private theorem bobPad_inj {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Function.Injective (bobPad d k) := by
  intro u1 u2 heq
  have hmem : Sum.inr (Sum.inr (u1, (⟨0, by omega⟩ : Fin d))) ∈ bobPad d k u2 := by
    rw [← heq, bobPad]; exact mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
  simp only [bobPad, mem_image, mem_univ, true_and] at hmem
  obtain ⟨_, hs⟩ := hmem
  exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hs))).1.symm

private theorem card_bobStream2 {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (a : Fin d → Fin ((k - 1) / d + 1)) :
    (bobBlocksFinset d k a ∪ bobPadsFinset d k).card = k - 1 := by
  have hdisj : Disjoint (bobBlocksFinset d k a) (bobPadsFinset d k) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨p, -, rfl⟩ := mem_image.mp hS1
    obtain ⟨u, -, hu⟩ := mem_image.mp hS2
    have hmem : Sum.inl (p.1, skipFin (a p.1) p.2) ∈ bobPad d k u := by
      rw [hu, bobBlock]; exact mem_insert_self ..
    simp [bobPad] at hmem
  rw [card_union_of_disjoint hdisj, bobBlocksFinset,
    card_image_of_injective _ (bobBlock_inj hd k a),
    bobPadsFinset, card_image_of_injective _ (bobPad_inj (by omega) k)]
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel]
  have hle : d * ((k - 1) / d) ≤ k - 1 := Nat.mul_div_le (k - 1) d
  omega

private theorem gadget2_stream_sizeLE {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (x : (Fin d → Fin ((k - 1) / d + 1)) → Bool) (a : Fin d → Fin ((k - 1) / d + 1)) :
    StreamSizeLE d (aliceStream2 d k x ++ bobStream2 d k a) := by
  intro S hS
  rw [List.mem_append] at hS
  rcases hS with hA | hB
  · obtain ⟨a', -, rfl⟩ := List.mem_map.mp hA
    exact (card_aliceEdge d k a').le
  · rw [bobStream2, Finset.mem_toList, mem_union] at hB
    rcases hB with h1 | h2
    · obtain ⟨p, -, rfl⟩ := mem_image.mp h1
      exact (card_bobBlock (by omega) k a p.1 p.2).le
    · obtain ⟨u, -, rfl⟩ := mem_image.mp h2
      exact (card_bobPad d k u).le

private theorem gadget2_stream_card_eq {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (x : (Fin d → Fin ((k - 1) / d + 1)) → Bool) (a : Fin d → Fin ((k - 1) / d + 1))
    {S : Finset (GadgetUniv d k)} (hS : S ∈ (aliceStream2 d k x ++ bobStream2 d k a).toFinset) :
    S.card = d := by
  rw [List.mem_toFinset, List.mem_append] at hS
  rcases hS with hA | hB
  · obtain ⟨a', -, rfl⟩ := List.mem_map.mp hA; exact card_aliceEdge d k a'
  · rw [bobStream2, Finset.mem_toList, mem_union] at hB
    rcases hB with h1 | h2
    · obtain ⟨p, -, rfl⟩ := mem_image.mp h1; exact card_bobBlock (by omega) k a p.1 p.2
    · obtain ⟨u, -, rfl⟩ := mem_image.mp h2; exact card_bobPad d k u

private theorem gadget2_yes {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (x : (Fin d → Fin ((k - 1) / d + 1)) → Bool) (a : Fin d → Fin ((k - 1) / d + 1))
    (hxa : x a = true) :
    maxUniqueCoverage k (aliceStream2 d k x ++ bobStream2 d k a).toFinset = d * k ∧
    maxCoverage k (aliceStream2 d k x ++ bobStream2 d k a).toFinset = d * k := by
  set S_tot := (aliceStream2 d k x ++ bobStream2 d k a).toFinset
  have hub_mc : maxCoverage k S_tot ≤ d * k := by
    obtain ⟨C, hCsub, hCk, hCeq⟩ := exists_opt_maxCoverage k S_tot
    rw [← hCeq]
    calc (covered C).card ≤ ∑ S ∈ C, S.card := card_covered_le_sum_card C
      _ = ∑ _S ∈ C, d := sum_congr rfl fun S hS => gadget2_stream_card_eq hd k x a (hCsub hS)
      _ = C.card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ k * d := Nat.mul_le_mul_right d hCk
      _ = d * k := mul_comm _ _
  let B := bobBlocksFinset d k a ∪ bobPadsFinset d k
  let Cstar := insert (aliceEdge d k a) B
  have hAnotB : aliceEdge d k a ∉ B := by
    intro hmem
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨p, -, hp⟩ := mem_image.mp h1
      have h0 : Sum.inr (Sum.inl (finProdFinEquiv p, (⟨0, by omega⟩ : Fin (d - 1)))) ∈
          aliceEdge d k a := by
        rw [← hp, bobBlock]
        exact mem_insert_of_mem (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩)
      simp [aliceEdge] at h0
    · obtain ⟨u, -, hu⟩ := mem_image.mp h2
      have h0 : Sum.inr (Sum.inr (u, (⟨0, by omega⟩ : Fin d))) ∈ aliceEdge d k a := by
        rw [← hu, bobPad]; exact mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
      simp [aliceEdge] at h0
  have hCstar_sub : Cstar ⊆ S_tot := by
    intro S hS
    rw [List.mem_toFinset, List.mem_append]
    rcases mem_insert.mp hS with rfl | hB
    · left
      exact List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hxa⟩), rfl⟩
    · right; exact Finset.mem_toList.mpr hB
  have hCstar_card : Cstar.card = k := by
    rw [card_insert_of_notMem hAnotB, card_bobStream2 hd k a]; omega
  have hCstar_pd : (Cstar : Set (Finset (GadgetUniv d k))).PairwiseDisjoint id := by
    intro S1 hS1 S2 hS2 hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hcase (S : Finset (GadgetUniv d k)) (hS : S ∈ Cstar) :
        S = aliceEdge d k a ∨
        (∃ p : Fin d × Fin (((k - 1) / d + 1) - 1), S = bobBlock d k a p.1 p.2) ∨
        (∃ u, S = bobPad d k u) := by
      rcases mem_insert.mp hS with rfl | hB
      · exact Or.inl rfl
      · rcases mem_union.mp hB with h1 | h2
        · obtain ⟨p, -, rfl⟩ := mem_image.mp h1; exact Or.inr (Or.inl ⟨p, rfl⟩)
        · obtain ⟨u, -, rfl⟩ := mem_image.mp h2; exact Or.inr (Or.inr ⟨u, rfl⟩)
    rcases hcase S1 hS1 with rfl | ⟨p1, rfl⟩ | ⟨u1, rfl⟩ <;>
      rcases hcase S2 hS2 with rfl | ⟨p2, rfl⟩ | ⟨u2, rfl⟩
    · exact hne rfl
    · simp only [aliceEdge, mem_image, mem_univ, true_and] at hv1
      obtain ⟨r, rfl⟩ := hv1
      simp only [bobBlock, mem_insert, mem_image, mem_univ, true_and, reduceCtorEq, exists_false,
        or_false] at hv2
      obtain ⟨hr, hj⟩ := Prod.mk.inj (Sum.inl.inj hv2)
      subst hr; exact skipFin_ne (a p2.1) p2.2 hj.symm
    · simp only [aliceEdge, mem_image, mem_univ, true_and] at hv1
      obtain ⟨r, rfl⟩ := hv1; simp [bobPad] at hv2
    · simp only [aliceEdge, mem_image, mem_univ, true_and] at hv2
      obtain ⟨r, rfl⟩ := hv2
      simp only [bobBlock, mem_insert, mem_image, mem_univ, true_and, reduceCtorEq, exists_false,
        or_false] at hv1
      obtain ⟨hr, hj⟩ := Prod.mk.inj (Sum.inl.inj hv1)
      subst hr; exact skipFin_ne (a p1.1) p1.2 hj.symm
    · simp only [bobBlock, mem_insert, mem_image, mem_univ, true_and] at hv1 hv2
      rcases hv1 with rfl | ⟨s1, rfl⟩ <;> rcases hv2 with h2 | ⟨s2, h2⟩
      · obtain ⟨hr, hj⟩ := Prod.mk.inj (Sum.inl.inj h2)
        have ht : p1.2 = p2.2 := skipFin_injective (a p2.1) (hr ▸ hj)
        exact hne (by rw [hr, ht])
      · simp at h2
      · simp at h2
      · have hp : p1 = p2 :=
          finProdFinEquiv.injective (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h2))).1.symm
        exact hne (by rw [hp])
    · simp only [bobPad, mem_image, mem_univ, true_and] at hv2
      obtain ⟨s, rfl⟩ := hv2; simp [bobBlock] at hv1
    · simp only [aliceEdge, mem_image, mem_univ, true_and] at hv2
      obtain ⟨r, rfl⟩ := hv2; simp [bobPad] at hv1
    · simp only [bobPad, mem_image, mem_univ, true_and] at hv1
      obtain ⟨s, rfl⟩ := hv1; simp [bobBlock] at hv2
    · simp only [bobPad, mem_image, mem_univ, true_and] at hv1 hv2
      obtain ⟨s1, rfl⟩ := hv1; obtain ⟨s2, h2⟩ := hv2
      have hu : u1 = u2 := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h2))).1.symm
      exact hne (by rw [hu])
  have huc_ge : d * k ≤ maxUniqueCoverage k S_tot := by
    have hle := card_uniquelyCovered_le_maxUniqueCoverage hCstar_sub hCstar_card.le
    rw [card_uniquelyCovered_of_pairwiseDisjoint hCstar_pd] at hle
    have hsum : ∑ S ∈ Cstar, S.card = d * k := by
      rw [sum_congr rfl fun S hS => gadget2_stream_card_eq hd k x a (hCstar_sub hS),
        sum_const, smul_eq_mul, hCstar_card, mul_comm]
    omega
  have huc_le := maxUniqueCoverage_le_maxCoverage k S_tot
  exact ⟨by omega, by omega⟩

private theorem gadget2_no {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (x : (Fin d → Fin ((k - 1) / d + 1)) → Bool) (a : Fin d → Fin ((k - 1) / d + 1))
    (hxa : x a = false) :
    maxCoverage k (aliceStream2 d k x ++ bobStream2 d k a).toFinset < d * k := by
  classical
  set S_tot := (aliceStream2 d k x ++ bobStream2 d k a).toFinset
  by_contra hge
  push Not at hge
  obtain ⟨C, hCsub, hCk, hCeq⟩ := exists_opt_maxCoverage k S_tot
  have hCsum : ∑ S ∈ C, S.card = d * C.card := by
    rw [sum_congr rfl fun S hS => gadget2_stream_card_eq hd k x a (hCsub hS),
      sum_const, smul_eq_mul, mul_comm]
  have hcov_le : (covered C).card ≤ d * C.card := (card_covered_le_sum_card C).trans_eq hCsum
  have hge' : d * k ≤ (covered C).card := by omega
  have hCcard : C.card = k := by
    have h1 : d * k ≤ d * C.card := hge'.trans hcov_le
    have h2 : k ≤ C.card := Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  have hpd : (C : Set (Finset (GadgetUniv d k))).PairwiseDisjoint id :=
    pairwiseDisjoint_of_card_biUnion_eq_sum (by rw [hCsum, hCcard]; rw [hCcard] at hcov_le; omega)
  let B := bobBlocksFinset d k a ∪ bobPadsFinset d k
  set C_B := C.filter fun S => S ∈ B
  set C_A := C.filter fun S => S ∉ B
  have hCsplit : C_A.card + C_B.card = k := by
    have h1 : C_B.card + C_A.card = C.card :=
      card_filter_add_card_filter_not (s := C) (p := fun S => S ∈ B)
    omega
  have hCA_alice : ∀ S ∈ C_A, ∃ a' : Fin d → Fin ((k - 1) / d + 1),
      x a' = true ∧ S = aliceEdge d k a' := by
    intro S hS
    obtain ⟨hSC, hnotB⟩ := mem_filter.mp hS
    have hmem := hCsub hSC
    rw [List.mem_toFinset, List.mem_append] at hmem
    rcases hmem with hA | hB
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hA
      rw [Finset.mem_toList, mem_filter] at ha'
      exact ⟨a', ha'.2, rfl⟩
    · rw [bobStream2, Finset.mem_toList] at hB
      exact absurd hB hnotB
  have hCB_sub : C_B ⊆ B := fun S hS => (mem_filter.mp hS).2
  -- Blocked Bob sets: every `(r, t)` hit by some `S ∈ C_A` cannot appear in `C_B`
  let blocked : Finset (Finset (GadgetUniv d k)) :=
    (bobBlocksFinset d k a).filter fun T => ∃ S ∈ C_A, ¬Disjoint S T
  have hblocked_sub : blocked ⊆ B \ C_B := by
    intro T hT
    obtain ⟨hTb, S, hSA, hnd⟩ := mem_filter.mp hT
    refine mem_sdiff.mpr ⟨mem_union_left _ hTb, fun hTB => ?_⟩
    have hSC : S ∈ C := (mem_filter.mp hSA).1
    have hTC : T ∈ C := (mem_filter.mp hTB).1
    have hne : S ≠ T := fun h => (mem_filter.mp hSA).2 (h ▸ mem_union_left _ hTb)
    exact hnd (hpd hSC hTC hne)
  have hBcard : B.card = k - 1 := card_bobStream2 hd k a
  have hCB_le : C_B.card + blocked.card ≤ k - 1 := by
    have h1 := card_le_card hblocked_sub
    rw [card_sdiff_of_subset hCB_sub, hBcard] at h1
    have h2 : C_B.card ≤ k - 1 := (card_le_card hCB_sub).trans_eq hBcard
    omega
  rcases Nat.eq_zero_or_pos C_A.card with h0 | hpos
  · omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
    · -- `t = 1`: single Alice edge `a' ≠ a` collides with at least 1 Bob blocking set
      obtain ⟨S, hSCA⟩ := card_eq_one.mp h1.symm
      obtain ⟨a', hxa', rfl⟩ := hCA_alice S (hSCA ▸ mem_singleton_self S)
      have hne_a : a' ≠ a := fun h => by rw [h, hxa] at hxa'; cases hxa'
      have hex_r : ∃ r : Fin d, a' r ≠ a r := by
        by_contra hall; push Not at hall; exact hne_a (funext hall)
      obtain ⟨r, hr⟩ := hex_r
      obtain ⟨t, ht⟩ := exists_skipFin_eq hr
      have hbl_mem : bobBlock d k a r t ∈ blocked := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(r, t), mem_univ _, rfl⟩,
          aliceEdge d k a', hSCA ▸ mem_singleton_self _, ?_⟩
        rw [Finset.not_disjoint_iff]
        refine ⟨Sum.inl (r, a' r), ?_, ?_⟩
        · exact mem_image.mpr ⟨r, mem_univ _, rfl⟩
        · rw [bobBlock, ← ht]; exact mem_insert_self ..
      have hbl_pos : 1 ≤ blocked.card := card_pos.mpr ⟨_, hbl_mem⟩
      omega
    · -- `t ≥ 2`: every coordinate `r : Fin d` contributes `≥ t - 1` distinct blocked Bob sets
      let A_idx : Finset (Fin d → Fin ((k - 1) / d + 1)) :=
        Finset.univ.filter fun a' => aliceEdge d k a' ∈ C_A
      have hA_card : A_idx.card = C_A.card := by
        have himg : A_idx.image (aliceEdge d k) = C_A := by
          ext S; simp only [mem_image, A_idx, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨a', ha', rfl⟩; exact ha'
          · intro hS; obtain ⟨a', _, rfl⟩ := hCA_alice S hS; exact ⟨a', hS, rfl⟩
        have hinj : Function.Injective (aliceEdge d k) := by
          intro a1 a2 heq; funext r
          have hmem : Sum.inl (r, a1 r) ∈ aliceEdge d k a2 := by
            rw [← heq, aliceEdge]; exact mem_image.mpr ⟨r, mem_univ _, rfl⟩
          simp only [aliceEdge, mem_image, mem_univ, true_and] at hmem
          obtain ⟨r', hr'⟩ := hmem
          obtain ⟨hr1, hr2⟩ := Prod.mk.inj (Sum.inl.inj hr')
          subst hr1; exact hr2.symm
        rw [← himg, card_image_of_injective _ hinj]
      let hitPairs : Finset (Fin d × Fin (((k - 1) / d + 1) - 1)) :=
        Finset.univ.filter fun p => ∃ a' ∈ A_idx, a' p.1 = skipFin (a p.1) p.2
      have hhit_sub : (hitPairs.image fun p => bobBlock d k a p.1 p.2) ⊆ blocked := by
        intro T hT
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
        obtain ⟨a', ha', heq⟩ := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_image.mpr ⟨p, mem_univ _, rfl⟩,
          aliceEdge d k a', (mem_filter.mp ha').2, ?_⟩
        rw [Finset.not_disjoint_iff]
        refine ⟨Sum.inl (p.1, a' p.1), mem_image.mpr ⟨p.1, mem_univ _, rfl⟩, ?_⟩
        rw [bobBlock, heq]; exact mem_insert_self ..
      have hhit_card : d * (C_A.card - 1) ≤ hitPairs.card := by
        have hfib : hitPairs.card = ∑ r : Fin d,
            (Finset.univ.filter fun t : Fin (((k - 1) / d + 1) - 1) =>
              ∃ a' ∈ A_idx, a' r = skipFin (a r) t).card := by
          rw [card_filter, Fintype.sum_prod_type]
          simp_rw [card_filter]
        rw [hfib]
        have hper_r (r : Fin d) : C_A.card - 1 ≤
            (Finset.univ.filter fun t : Fin (((k - 1) / d + 1) - 1) =>
              ∃ a' ∈ A_idx, a' r = skipFin (a r) t).card := by
          let coords : Finset (Fin ((k - 1) / d + 1)) := A_idx.image fun a' => a' r
          have hcoord_inj : Set.InjOn (fun a' : Fin d → Fin ((k - 1) / d + 1) => a' r) A_idx := by
            intro a1 ha1 a2 ha2 heq
            by_contra hne
            have hS1 : aliceEdge d k a1 ∈ C := (mem_filter.mp (mem_filter.mp ha1).2).1
            have hS2 : aliceEdge d k a2 ∈ C := (mem_filter.mp (mem_filter.mp ha2).2).1
            have hSne : aliceEdge d k a1 ≠ aliceEdge d k a2 := fun h => by
              apply hne; funext r'
              have hmem : Sum.inl (r', a1 r') ∈ aliceEdge d k a2 := by
                rw [← h, aliceEdge]; exact mem_image.mpr ⟨r', mem_univ _, rfl⟩
              simp only [aliceEdge, mem_image, mem_univ, true_and] at hmem
              obtain ⟨r'', hr''⟩ := hmem
              obtain ⟨h1', h2'⟩ := Prod.mk.inj (Sum.inl.inj hr'')
              subst h1'; exact h2'.symm
            dsimp only at heq
            exact Finset.disjoint_left.mp (hpd hS1 hS2 hSne)
              (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
              (by rw [heq]; exact mem_image.mpr ⟨r, mem_univ _, rfl⟩)
          have hcoords_card : coords.card = C_A.card := by
            rw [card_image_of_injOn hcoord_inj, hA_card]
          have hsub_c : coords.erase (a r) ⊆
              (Finset.univ.filter fun t : Fin (((k - 1) / d + 1) - 1) =>
                ∃ a' ∈ A_idx, a' r = skipFin (a r) t).image (skipFin (a r)) := by
            intro j hj
            obtain ⟨hne, hjc⟩ := mem_erase.mp hj
            obtain ⟨a', ha', rfl⟩ := mem_image.mp hjc
            obtain ⟨t, ht⟩ := exists_skipFin_eq hne
            exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, a', ha', ht.symm⟩, ht⟩
          have hle1 : C_A.card - 1 ≤ (coords.erase (a r)).card := by
            rw [← hcoords_card]
            by_cases hmem : a r ∈ coords
            · rw [card_erase_of_mem hmem]
            · rw [erase_eq_of_notMem hmem]; omega
          exact hle1.trans ((card_le_card hsub_c).trans card_image_le)
        calc d * (C_A.card - 1) = ∑ _r : Fin d, (C_A.card - 1) := by
              rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
          _ ≤ _ := sum_le_sum fun r _ => hper_r r
      have hbl_ge : d * (C_A.card - 1) ≤ blocked.card := by
        have h1 := card_le_card hhit_sub
        rw [card_image_of_injective _ (bobBlock_inj hd k a)] at h1
        exact hhit_card.trans h1
      have hmul_ge : 2 * (C_A.card - 1) ≤ d * (C_A.card - 1) :=
        Nat.mul_le_mul_right _ hd
      omega

private theorem exact_lower_bound_of_distinguish {d k b : ℕ}
    (α : Type) [DecidableEq α]
    (hred : ∃ (alice : (Fin (((k - 1) / d + 1) ^ d) → Bool) → List (Finset α))
        (bob : Fin (((k - 1) / d + 1) ^ d) → List (Finset α)),
        (∀ x, (alice x).length ≤ ((k - 1) / d + 1) ^ d) ∧
        (∀ i, (bob i).length ≤ k - 1) ∧
        (∀ x i, StreamSizeLE d (alice x ++ bob i)) ∧
        (∀ x i, x i = true →
          maxUniqueCoverage k (alice x ++ bob i).toFinset = d * k ∧
          maxCoverage k (alice x ++ bob i).toFinset = d * k) ∧
        (∀ x i, x i = false →
          maxCoverage k (alice x ++ bob i).toFinset < d * k))
    {σ β : Type*} (μ : Randomized σ (Finset α) β)
    (hsp : μ.SpaceLE (((k - 1) / d + 1) ^ d + (k - 1)) b)
    (dec : β → Bool)
    (herr_yes : ∀ s : List (Finset α),
      s.length ≤ ((k - 1) / d + 1) ^ d + (k - 1) → StreamSizeLE d s →
      maxUniqueCoverage k s.toFinset = d * k → maxCoverage k s.toFinset = d * k →
      (μ.toOuterMeasure {A | dec (A.run s) ≠ true}).toReal ≤ 1 / 10)
    (herr_no : ∀ s : List (Finset α),
      s.length ≤ ((k - 1) / d + 1) ^ d + (k - 1) → StreamSizeLE d s →
      maxCoverage k s.toFinset < d * k →
      (μ.toOuterMeasure {A | dec (A.run s) ≠ false}).toReal ≤ 1 / 10) :
    ((k - 1) / d + 1) ^ d ≤ 2 * b := by
  obtain ⟨alice, bob, halice, hbob, hsz, hyes, hno⟩ := hred
  refine oneWay_index_lower_bound_one_tenth μ hsp alice
    (fun x => (halice x).trans (Nat.le_add_right _ _)) bob dec fun x i => ?_
  have hlen : (alice x ++ bob i).length ≤ ((k - 1) / d + 1) ^ d + (k - 1) := by
    rw [List.length_append]; exact Nat.add_le_add (halice x) (hbob i)
  cases hxi : x i
  · exact herr_no _ hlen (hsz x i) (hno x i hxi)
  · obtain ⟨huc, hmc⟩ := hyes x i hxi
    exact herr_yes _ hlen (hsz x i) huc hmc

private theorem exists_gadget_reduction (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (alice : (Fin (((k - 1) / d + 1) ^ d) → Bool) → List (Finset α))
      (bob : Fin (((k - 1) / d + 1) ^ d) → List (Finset α)),
      (∀ x, (alice x).length ≤ ((k - 1) / d + 1) ^ d) ∧
      (∀ i, (bob i).length ≤ k - 1) ∧
      (∀ x i, StreamSizeLE d (alice x ++ bob i)) ∧
      (∀ x i, x i = true →
        maxUniqueCoverage k (alice x ++ bob i).toFinset = d * k ∧
        maxCoverage k (alice x ++ bob i).toFinset = d * k) ∧
      (∀ x i, x i = false →
        maxCoverage k (alice x ++ bob i).toFinset < d * k) := by
  classical
  rcases eq_or_lt_of_le hd with rfl | hd2
  · -- `d = 1`: `((k - 1) / 1 + 1) ^ 1 = k`
    have hNk : ((k - 1) / 1 + 1) ^ 1 = k := by simp; omega
    let e : Fin (((k - 1) / 1 + 1) ^ 1) ≃ Fin k := finCongr hNk
    let alice : (Fin (((k - 1) / 1 + 1) ^ 1) → Bool) → List (Finset (Fin k)) :=
      fun x => (Finset.univ.filter fun i => x i = true).toList.map fun i => {e i}
    let bob : Fin (((k - 1) / 1 + 1) ^ 1) → List (Finset (Fin k)) :=
      fun i => (Finset.univ.erase (e i)).toList.map fun j => {j}
    refine ⟨Fin k, inferInstance, inferInstance, alice, bob, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [List.length_map, Finset.length_toList]
      exact (card_filter_le _ _).trans_eq (by simp)
    · intro i
      rw [List.length_map, Finset.length_toList, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]
    · intro x i S hS
      rw [List.mem_append] at hS
      rcases hS with hA | hB
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hA; simp
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB; simp
    · intro x i hxi
      set S_tot := (alice x ++ bob i).toFinset
      let Cstar : Finset (Finset (Fin k)) := Finset.univ.image fun j : Fin k => {j}
      have hCsub : Cstar ⊆ S_tot := by
        intro S hS
        obtain ⟨j, -, rfl⟩ := mem_image.mp hS
        rw [List.mem_toFinset, List.mem_append]
        by_cases hje : j = e i
        · left; subst hje
          exact List.mem_map.mpr
            ⟨i, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hxi⟩), rfl⟩
        · right
          exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (mem_erase.mpr ⟨hje, mem_univ _⟩), rfl⟩
      have hCcard : Cstar.card = k := by
        rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
      have hCpd : (Cstar : Set (Finset (Fin k))).PairwiseDisjoint id := by
        intro S1 hS1 S2 hS2 hne
        obtain ⟨j1, -, rfl⟩ := mem_image.mp hS1
        obtain ⟨j2, -, rfl⟩ := mem_image.mp hS2
        exact disjoint_singleton.mpr fun h => hne (by rw [h])
      have huc_ge : 1 * k ≤ maxUniqueCoverage k S_tot := by
        have hle := card_uniquelyCovered_le_maxUniqueCoverage hCsub hCcard.le
        rw [card_uniquelyCovered_of_pairwiseDisjoint hCpd] at hle
        have hsum : ∑ S ∈ Cstar, S.card = k := by
          rw [sum_image (fun _ _ _ _ h => singleton_injective h)]; simp
        omega
      have hub : maxCoverage k S_tot ≤ 1 * k := by
        obtain ⟨C, _, _, hCeq⟩ := exists_opt_maxCoverage k S_tot
        rw [← hCeq, one_mul]; exact (card_le_univ _).trans_eq (Fintype.card_fin k)
      have hle := maxUniqueCoverage_le_maxCoverage k S_tot
      exact ⟨by omega, by omega⟩
    · intro x i hxi
      set S_tot := (alice x ++ bob i).toFinset
      obtain ⟨C, hCsub, _, hCeq⟩ := exists_opt_maxCoverage k S_tot
      rw [← hCeq, one_mul]
      have hsub : covered C ⊆ Finset.univ.erase (e i) := by
        intro v hv
        obtain ⟨S, hSC, hvS⟩ := mem_covered.mp hv
        have hSt := hCsub hSC
        rw [List.mem_toFinset, List.mem_append] at hSt
        rcases hSt with hA | hB
        · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hA
          rw [Finset.mem_toList, mem_filter] at hi'
          rw [mem_singleton] at hvS; subst hvS
          refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
          have hii' : i' = i := e.injective h
          rw [hii', hxi] at hi'; cases hi'.2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
          rw [Finset.mem_toList] at hj
          rw [mem_singleton] at hvS; subst hvS; exact hj
      have hlt : (Finset.univ.erase (e i)).card < k := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      exact (card_le_card hsub).trans_lt hlt
  · -- `d ≥ 2`: `d`-partite hypergraph matching gadget
    have hd2' : 2 ≤ d := hd2
    let M := (k - 1) / d + 1
    let e : (Fin d → Fin M) ≃ Fin (M ^ d) :=
      (Fintype.equivFin (Fin d → Fin M)).trans
        (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))
    let alice : (Fin (M ^ d) → Bool) → List (Finset (GadgetUniv d k)) :=
      fun x => aliceStream2 d k (fun a => x (e a))
    let bob : Fin (M ^ d) → List (Finset (GadgetUniv d k)) :=
      fun i => bobStream2 d k (e.symm i)
    refine ⟨GadgetUniv d k, inferInstance, inferInstance, alice, bob, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only [alice, aliceStream2]
      rw [List.length_map, Finset.length_toList]
      exact (card_filter_le _ _).trans_eq (by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    · intro i
      dsimp only [bob, bobStream2]
      rw [Finset.length_toList, card_bobStream2 hd2' k]
    · intro x i
      exact gadget2_stream_sizeLE hd2' k (fun a => x (e a)) (e.symm i)
    · intro x i hxi
      exact gadget2_yes hd2' hk (fun a => x (e a)) (e.symm i) (by simpa using hxi)
    · intro x i hxi
      exact gadget2_no hd2' hk (fun a => x (e a)) (e.symm i) (by simpa using hxi)

end MatchingGadget

/-! ### Section 5.1 Main Theorems (`main.tex:509-511`) -/

private theorem div_pow_le_gadget_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((k : ℝ) / (d : ℝ)) ^ d ≤ ((((k - 1) / d + 1) ^ d : ℕ) : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnat : k ≤ ((k - 1) / d + 1) * d := by
    have hlt := Nat.lt_mul_div_succ (k - 1) hd
    rw [mul_comm] at hlt
    omega
  have hreal : (k : ℝ) / (d : ℝ) ≤ (((k - 1) / d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hdpos]
    exact_mod_cast hnat
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hreal d

private theorem exact_lower_bound_of_rel {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (β : Type → Type)
    (Rel : ∀ (α : Type) [DecidableEq α], List (Finset α) → β α → Prop)
    (dec : ∀ (α : Type) [DecidableEq α], β α → Bool)
    (hyes_rel : ∀ (α : Type) [DecidableEq α] (s : List (Finset α)) (out : β α),
      StreamSizeLE d s → maxUniqueCoverage k s.toFinset = d * k →
      maxCoverage k s.toFinset = d * k → Rel α s out → dec α out = true)
    (hno_rel : ∀ (α : Type) [DecidableEq α] (s : List (Finset α)) (out : β α),
      StreamSizeLE d s → maxCoverage k s.toFinset < d * k → Rel α s out → dec α out = false) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (m : ℕ),
      ∀ {σ : Type*} {b : ℕ} (μ : Randomized σ (Finset α) (β α)),
        μ.SpaceLE m b →
        μ.Solves (1 / 10) (Rel α) m →
        ((k - 1) / d + 1) ^ d ≤ 2 * b ∧ ((k : ℝ) / (d : ℝ)) ^ d ≤ 2 * (b : ℝ) := by
  obtain ⟨α, hfin, hdec, alice, bob, halice, hbob, hsz, hyes, hno⟩ :=
    exists_gadget_reduction d k hd hk
  refine ⟨α, hfin, hdec, ((k - 1) / d + 1) ^ d + (k - 1), fun {_σ b} μ hsp hsol => ?_⟩
  have hnat : ((k - 1) / d + 1) ^ d ≤ 2 * b := by
    refine exact_lower_bound_of_distinguish α ⟨alice, bob, halice, hbob, hsz, hyes, hno⟩
      μ hsp (dec α) ?_ ?_
    · intro s hlen hs huc hmc
      refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
      simp only [Set.mem_ofPred_eq] at hA ⊢
      exact fun hR => hA (hyes_rel α s (A.run s) hs huc hmc hR)
    · intro s hlen hs hlt
      refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
      simp only [Set.mem_ofPred_eq] at hA ⊢
      exact fun hR => hA (hno_rel α s (A.run s) hs hlt hR)
  exact ⟨hnat, (div_pow_le_gadget_pow hd hk).trans (by exact_mod_cast hnat)⟩

/-- **Section 5.1 Theorem (`main.tex:509-511`, Exact `MC` — Set Output)**: Any single-pass
randomized streaming algorithm solving exact `Max Coverage` on streams of `d`-element sets with
probability at least `9 / 10` requires `Ω(k ^ d)` bits of space — explicitly
`((k - 1) / d + 1) ^ d ≤ 2 * b` (hence `(k / d) ^ d ≤ 2 * b`). -/
theorem theorem_lower_bound_exact_mc {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (m : ℕ),
      ∀ {σ : Type*} {b : ℕ} (μ : Randomized σ (Finset α) (Finset (Finset α))),
        μ.SpaceLE m b →
        μ.Solves (1 / 10) (MaxCoverageExactRel k (StreamSizeLE d)) m →
        ((k - 1) / d + 1) ^ d ≤ 2 * b ∧ ((k : ℝ) / (d : ℝ)) ^ d ≤ 2 * (b : ℝ) :=
  exact_lower_bound_of_rel hd hk (fun α => Finset (Finset α))
    (fun _ _ => MaxCoverageExactRel k (StreamSizeLE d))
    (fun _ _ C => decide ((covered C).card = d * k))
    (fun _ _ _ _ hs _ hmc hR => by obtain ⟨_, _, hcov⟩ := hR hs; rw [hcov, hmc]; simp)
    (fun _ _ _ _ hs hlt hR => by
      obtain ⟨_, _, hcov⟩ := hR hs; exact decide_eq_false (by omega))

/-- **Section 5.1 Theorem (`main.tex:509-511`, Exact `UC` — Set Output)**: Any single-pass
randomized streaming algorithm solving exact `Max Unique Coverage` on streams of `d`-element sets
with probability at least `9 / 10` requires `Ω(k ^ d)` bits of space — explicitly
`((k - 1) / d + 1) ^ d ≤ 2 * b` (hence `(k / d) ^ d ≤ 2 * b`). -/
theorem theorem_lower_bound_exact_uc {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (m : ℕ),
      ∀ {σ : Type*} {b : ℕ} (μ : Randomized σ (Finset α) (Finset (Finset α))),
        μ.SpaceLE m b →
        μ.Solves (1 / 10) (MaxUniqueCoverageExactRel k (StreamSizeLE d)) m →
        ((k - 1) / d + 1) ^ d ≤ 2 * b ∧ ((k : ℝ) / (d : ℝ)) ^ d ≤ 2 * (b : ℝ) :=
  exact_lower_bound_of_rel hd hk (fun α => Finset (Finset α))
    (fun _ _ => MaxUniqueCoverageExactRel k (StreamSizeLE d))
    (fun _ _ C => decide ((uniquelyCovered C).card = d * k))
    (fun _ _ _ _ hs huc _ hR => by obtain ⟨_, _, hcov⟩ := hR hs; rw [hcov, huc]; simp)
    (fun _ _ s _ hs hlt hR => by
      obtain ⟨_, _, hcov⟩ := hR hs
      have hle := maxUniqueCoverage_le_maxCoverage k s.toFinset
      exact decide_eq_false (by omega))

/-- **Section 5.1 Theorem (`main.tex:509-511`, Exact `MC` — Value Estimation)**: Any single-pass
randomized streaming algorithm computing the exact value of `Max Coverage` on streams of
`d`-element sets with probability at least `9 / 10` requires `((k - 1) / d + 1) ^ d ≤ 2 * b` bits
of space. -/
theorem theorem_lower_bound_exact_mc_val {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (m : ℕ),
      ∀ {σ : Type*} {b : ℕ} (μ : Randomized σ (Finset α) ℝ),
        μ.SpaceLE m b →
        μ.Solves (1 / 10) (MaxCoverageValApproxRel k 1 (StreamSizeLE d)) m →
        ((k - 1) / d + 1) ^ d ≤ 2 * b ∧ ((k : ℝ) / (d : ℝ)) ^ d ≤ 2 * (b : ℝ) := by
  classical
  exact exact_lower_bound_of_rel hd hk (fun _ => ℝ)
    (fun _ _ => MaxCoverageValApproxRel k 1 (StreamSizeLE d))
    (fun _ _ v => decide (((d * k : ℕ) : ℝ) ≤ v))
    (fun _ _ _ _ hs _ hmc hR => by
      obtain ⟨hlo, _⟩ := hR hs; rw [hmc, one_mul] at hlo; exact decide_eq_true hlo)
    (fun _ _ s _ hs hlt hR => by
      obtain ⟨_, hhi⟩ := hR hs
      have hltR : (maxCoverage k s.toFinset : ℝ) < ((d * k : ℕ) : ℝ) := by exact_mod_cast hlt
      exact decide_eq_false (by linarith))

/-- **Section 5.1 Theorem (`main.tex:509-511`, Exact `UC` — Value Estimation)**: Any single-pass
randomized streaming algorithm computing the exact value of `Max Unique Coverage` on streams of
`d`-element sets with probability at least `9 / 10` requires `((k - 1) / d + 1) ^ d ≤ 2 * b` bits
of space. -/
theorem theorem_lower_bound_exact_uc_val {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (m : ℕ),
      ∀ {σ : Type*} {b : ℕ} (μ : Randomized σ (Finset α) ℝ),
        μ.SpaceLE m b →
        μ.Solves (1 / 10) (MaxUniqueCoverageValApproxRel k 1 (StreamSizeLE d)) m →
        ((k - 1) / d + 1) ^ d ≤ 2 * b ∧ ((k : ℝ) / (d : ℝ)) ^ d ≤ 2 * (b : ℝ) := by
  classical
  exact exact_lower_bound_of_rel hd hk (fun _ => ℝ)
    (fun _ _ => MaxUniqueCoverageValApproxRel k 1 (StreamSizeLE d))
    (fun _ _ v => decide (((d * k : ℕ) : ℝ) ≤ v))
    (fun _ _ _ _ hs huc _ hR => by
      obtain ⟨hlo, _⟩ := hR hs; rw [huc, one_mul] at hlo; exact decide_eq_true hlo)
    (fun _ _ s _ hs hlt hR => by
      obtain ⟨_, hhi⟩ := hR hs
      have hle := maxUniqueCoverage_le_maxCoverage k s.toFinset
      have hltR : (maxUniqueCoverage k s.toFinset : ℝ) < ((d * k : ℕ) : ℝ) := by
        exact_mod_cast hle.trans_lt hlt
      exact decide_eq_false (by linarith))

end Papers.arxiv_2102_08476

end
