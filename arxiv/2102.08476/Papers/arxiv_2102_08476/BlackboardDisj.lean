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

public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Analysis.SpecialFunctions.Exp
import Papers.arxiv_2102_08476.ProductHellinger
import CslibFrontier.Computability.RandomizedCost
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty Blackboard `DISJ(m, k)` Lower Bound and Multi-Pass Streaming Simulation

This module establishes the `Ω(m / k)` public-coin `k`-party blackboard communication lower bound
for unique set disjointness `DISJ(m, k)` and the `p`-pass streaming simulation into `k`-party
blackboard protocols of depth `≤ p * k * b`, supporting Section 5.2 (`thm:lower-bound-1`) of
McGregor, Tench, and Vu (arXiv:2102.08476).

## Main definitions

* `Papers.arxiv_2102_08476.BlackboardProtocol`: deterministic `k`-party blackboard protocols.
* `Papers.arxiv_2102_08476.DisjNO`, `Papers.arxiv_2102_08476.DisjYES`: `DISJ(m, k)` promise.

## Main results

* `Papers.arxiv_2102_08476.disj_blackboard_lower_bound`: `m ≤ 100 * k * C` for error `≤ 1 / 256`.
* `Papers.arxiv_2102_08476.multipass_disj_space_lower_bound`: `p`-pass streaming space bound
  via `DISJ(m, k)` reduction.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming Cslib.Probability
open scoped ENNReal

/-! ### `k`-Party Blackboard Protocols and `DISJ(m, k)` Lower Bound -/

section BlackboardDisj

/-- A deterministic `k`-party blackboard communication protocol over private input type `X` with
outputs in `Z`. At each internal node, one player writes a single bit to the shared blackboard
based solely on their private input. -/
inductive BlackboardProtocol (k : ℕ) (X Z : Type*)
  | output (z : Z)
  | send (player : Fin k) (msg : X → Bool) (branch : Bool → BlackboardProtocol k X Z)

namespace BlackboardProtocol

variable {k : ℕ} {X Z : Type*}

/-- Worst-case communication cost (tree depth in bits). -/
def depth : BlackboardProtocol k X Z → ℕ
  | .output _ => 0
  | .send _ _ br => 1 + max (br false).depth (br true).depth

/-- Output of the protocol on `k`-player input vector `x`. -/
def run : BlackboardProtocol k X Z → (Fin k → X) → Z
  | .output z, _ => z
  | .send p msg br, x => (br (msg (x p))).run x

/-- Leaf index type of a blackboard protocol tree. -/
@[expose] def Leaf : BlackboardProtocol k X Z → Type
  | .output _ => Unit
  | .send _ _ br => (br false).Leaf ⊕ (br true).Leaf

instance instFintypeLeaf (π : BlackboardProtocol k X Z) : Fintype π.Leaf :=
  match π with
  | .output _ => inferInstanceAs (Fintype Unit)
  | .send _ _ br =>
    let _ := instFintypeLeaf (br false)
    let _ := instFintypeLeaf (br true)
    inferInstanceAs (Fintype ((br false).Leaf ⊕ (br true).Leaf))

/-- Leaf reached by input `x`. -/
def leaf : (π : BlackboardProtocol k X Z) → (Fin k → X) → π.Leaf
  | .output _, _ => ()
  | .send p msg br, x =>
    match msg (x p) with
    | false => Sum.inl ((br false).leaf x)
    | true => Sum.inr ((br true).leaf x)

/-- Output label attached to each leaf. -/
def leafOutput : (π : BlackboardProtocol k X Z) → π.Leaf → Z
  | .output z, _ => z
  | .send _ _ br, Sum.inl ℓ => (br false).leafOutput ℓ
  | .send _ _ br, Sum.inr ℓ => (br true).leafOutput ℓ

theorem leafOutput_leaf (π : BlackboardProtocol k X Z) (x : Fin k → X) :
    π.leafOutput (π.leaf x) = π.run x := by
  induction π with
  | output z => rfl
  | send p msg br ih =>
    simp only [leaf, run]
    cases h : msg (x p) <;> simpa [leafOutput] using ih _

theorem card_leaf_le_two_pow_depth (π : BlackboardProtocol k X Z) :
    Fintype.card π.Leaf ≤ 2 ^ π.depth := by
  induction π with
  | output _ =>
    change Fintype.card Unit ≤ 2 ^ 0
    exact le_of_eq Fintype.card_unique
  | send p msg br ih =>
    have h0 := (ih false).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_left (br false).depth (br true).depth))
    have h1 := (ih true).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right (br false).depth (br true).depth))
    have hcard : Fintype.card (BlackboardProtocol.send p msg br).Leaf =
        Fintype.card (br false).Leaf + Fintype.card (br true).Leaf := Fintype.card_sum
    rw [hcard, depth, pow_add, pow_one]
    omega

/-- Combinatorial `k`-cylinder (product rectangle) associated with leaf `ℓ`. -/
def leafRect : (π : BlackboardProtocol k X Z) → π.Leaf → Fin k → Set X
  | .output _, _, _ => Set.univ
  | .send p msg br, Sum.inl ℓ, j =>
    if j = p then (br false).leafRect ℓ j ∩ {u | msg u = false} else (br false).leafRect ℓ j
  | .send p msg br, Sum.inr ℓ, j =>
    if j = p then (br true).leafRect ℓ j ∩ {u | msg u = true} else (br true).leafRect ℓ j

theorem leaf_eq_iff_mem_leafRect (π : BlackboardProtocol k X Z) (ℓ : π.Leaf) (x : Fin k → X) :
    π.leaf x = ℓ ↔ ∀ j : Fin k, x j ∈ π.leafRect ℓ j := by
  induction π with
  | output _ =>
    cases ℓ
    simp only [leaf, leafRect, Set.mem_univ, implies_true, iff_true]
    rfl
  | send p msg br ih =>
    cases ℓ with
    | inl ℓ =>
      cases h : msg (x p)
      · simp only [leaf, leafRect]; rw [h]; dsimp only
        constructor
        · intro he
          have hall := (ih false ℓ).mp (Sum.inl.inj he)
          intro j; split_ifs with hjp
          · subst hjp; exact ⟨hall j, h⟩
          · exact hall j
        · intro hall
          refine congrArg Sum.inl ((ih false ℓ).mpr fun j => ?_)
          have hj := hall j; split_ifs at hj with hjp
          · exact hj.1
          · exact hj
      · simp only [leaf, leafRect]; rw [h]; dsimp only
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hp := hall p
        simp only [ite_true, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp
        rw [h] at hp; cases hp.2
    | inr ℓ =>
      cases h : msg (x p)
      · simp only [leaf, leafRect]; rw [h]; dsimp only
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hp := hall p
        simp only [ite_true, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp
        rw [h] at hp; cases hp.2
      · simp only [leaf, leafRect]; rw [h]; dsimp only
        constructor
        · intro he
          have hall := (ih true ℓ).mp (Sum.inr.inj he)
          intro j; split_ifs with hjp
          · subst hjp; exact ⟨hall j, h⟩
          · exact hall j
        · intro hall
          refine congrArg Sum.inr ((ih true ℓ).mpr fun j => ?_)
          have hj := hall j; split_ifs at hj with hjp
          · exact hj.1
          · exact hj

/-- Helper: player `p` writes a `b`-bit message `f (x p)` to the blackboard and continues with
`cont (f (x p))`. -/
def sendBits (p : Fin k) : ∀ b : ℕ, (X → Cslib.BitString b) →
    (Cslib.BitString b → BlackboardProtocol k X Z) → BlackboardProtocol k X Z
  | 0, _, cont => cont (fun i => Fin.elim0 i)
  | b + 1, f, cont =>
    .send p (fun u => f u 0) fun bit =>
      sendBits p b (fun u j => f u j.succ) fun tail =>
        cont (Fin.cons bit tail)

theorem depth_sendBits_le (p : Fin k) (b : ℕ) (f : X → Cslib.BitString b)
    (cont : Cslib.BitString b → BlackboardProtocol k X Z) {d : ℕ}
    (hd : ∀ w, (cont w).depth ≤ d) :
    (sendBits p b f cont).depth ≤ b + d := by
  induction b with
  | zero => simpa [sendBits] using hd _
  | succ b ih =>
    simp only [sendBits, depth]
    have h0 := ih (fun u j => f u j.succ) (fun tail => cont (Fin.cons false tail))
      (fun tail => hd _)
    have h1 := ih (fun u j => f u j.succ) (fun tail => cont (Fin.cons true tail))
      (fun tail => hd _)
    omega

theorem run_sendBits (p : Fin k) (b : ℕ) (f : X → Cslib.BitString b)
    (cont : Cslib.BitString b → BlackboardProtocol k X Z) (x : Fin k → X) :
    (sendBits p b f cont).run x = (cont (f (x p))).run x := by
  induction b with
  | zero =>
    simp only [sendBits]
    congr 1; congr 1; funext i; exact Fin.elim0 i
  | succ b ih =>
    simp only [sendBits, run]
    rw [ih]
    congr 1; congr 1; funext i
    refine Fin.cases rfl (fun j => rfl) i

end BlackboardProtocol

/-- Promise NO instance of `k`-player set disjointness `DISJ(m, k)`: for every element `t : Fin m`,
at most one player holds `t`. -/
@[expose] def DisjNO {k m : ℕ} (x : Fin k → Fin m → Bool) : Prop :=
  ∀ t : Fin m, (Finset.univ.filter fun j : Fin k => x j t = true).card ≤ 1

/-- Promise YES instance of `k`-player set disjointness `DISJ(m, k)`: there is a unique common
element `tstar` held by all `k` players, and every other element belongs to at most one player. -/
@[expose] def DisjYES {k m : ℕ} (x : Fin k → Fin m → Bool) : Prop :=
  ∃ tstar : Fin m, (∀ j : Fin k, x j tstar = true) ∧
    ∀ t : Fin m, t ≠ tstar → (Finset.univ.filter fun j : Fin k => x j t = true).card ≤ 1

private theorem conditionalEntropy_subadd_fin_disj {β α : Type*} [Finite β] [Finite α] {m : ℕ}
    (pX : PMF (Fin m → α)) (M : (Fin m → α) → β) :
    PMF.conditionalEntropy (pX.map fun x => (M x, x)) ≤
      ∑ i : Fin m, PMF.conditionalEntropy (pX.map fun x => (M x, x i)) := by
  have hsub : ∀ {n : ℕ} (q : PMF (Fin n → α)),
      PMF.entropy q ≤ ∑ i : Fin n, PMF.entropy (q.map fun x => x i) := by
    intro n
    induction n with
    | zero =>
      intro q
      simp [PMF.entropy_eq_zero_of_subsingleton_support q (fun x _ y _ => Subsingleton.elim x y)]
    | succ n ih =>
      intro q
      let e : (Fin (n + 1) → α) → α × (Fin n → α) := fun x => (x 0, fun j => x j.succ)
      have he : Function.Injective e := by
        intro x y hxy
        funext i
        exact Fin.cases (congrArg Prod.fst hxy) (fun j => congrFun (congrArg Prod.snd hxy) j) i
      have h1 : PMF.entropy q = PMF.entropy (q.map e) :=
        (PMF.entropy_map_of_injective q he).symm
      have h2 := PMF.entropy_le_entropy_map_fst_add_entropy_map_snd (q.map e)
      have hfst : (q.map e).map Prod.fst = q.map fun x => x 0 := by rw [PMF.map_comp]; rfl
      have hsnd : (q.map e).map Prod.snd = q.map fun x => fun j : Fin n => x j.succ := by
        rw [PMF.map_comp]; rfl
      have hih := ih (q.map fun x => fun j : Fin n => x j.succ)
      have hih' : (∑ j : Fin n, PMF.entropy ((q.map fun x => fun j : Fin n => x j.succ).map
          fun y => y j)) = ∑ j : Fin n, PMF.entropy (q.map fun x => x j.succ) :=
        Finset.sum_congr rfl fun j _ => by rw [PMF.map_comp]; rfl
      rw [hfst, hsnd] at h2
      rw [hih'] at hih
      rw [Fin.sum_univ_succ]
      linarith
  let := Fintype.ofFinite β
  let joint : PMF (β × (Fin m → α)) := pX.map fun x => (M x, x)
  rw [PMF.conditionalEntropy_eq_sum]
  calc ∑ w : β, ((joint.map Prod.fst) w).toReal * PMF.entropy (PMF.conditionalSnd joint w)
      ≤ ∑ w : β, ((joint.map Prod.fst) w).toReal *
          ∑ i : Fin m, PMF.entropy ((PMF.conditionalSnd joint w).map fun x => x i) :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hsub _) ENNReal.toReal_nonneg
    _ = ∑ i : Fin m, ∑ w : β, ((joint.map Prod.fst) w).toReal *
          PMF.entropy ((PMF.conditionalSnd joint w).map fun x => x i) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ i : Fin m, PMF.conditionalEntropy (pX.map fun x => (M x, x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← PMF.conditionalEntropy_bind_pair]
        congr 1
        have hrec := congrArg (PMF.map (Prod.map id (fun x : Fin m → α => x i)))
          (PMF.bind_conditionalSnd joint)
        have h1 : (joint.map Prod.fst).bind
            (fun w => ((PMF.conditionalSnd joint w).map fun x => x i).map (w, ·)) =
            ((joint.map Prod.fst).bind fun w => (PMF.conditionalSnd joint w).map (w, ·)).map
              (Prod.map id (fun x : Fin m → α => x i)) := by
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        rw [h1, hrec, PMF.map_comp]
        rfl

/-- Collapsing embedding of `(d, b)` into a `k`-player NO instance of `DISJ(m, k)`: at coordinate
`t`, only player `d t` may hold bit `b t`; all other players hold `false`. -/
private def embedAll {k m : ℕ} (d : Fin m → Fin k) (b : Fin m → Bool) : Fin k → Fin m → Bool :=
  fun j t => if d t = j then b t else false

/-- Overwriting coordinate `tstar` of `embedAll d b` with a `k`-bit vector `x_t`. -/
private def embedAt {k m : ℕ} (d : Fin m → Fin k) (tstar : Fin m) (x_t : Fin k → Bool)
    (b_rest : {t : Fin m // t ≠ tstar} → Bool) : Fin k → Fin m → Bool :=
  fun j t => if h : t = tstar then x_t j else if d t = j then b_rest ⟨t, h⟩ else false

private theorem embedAll_disjNO {k m : ℕ} (d : Fin m → Fin k) (b : Fin m → Bool) :
    DisjNO (embedAll d b) := by
  intro t
  have hsub : (Finset.univ.filter fun j : Fin k => embedAll d b j t = true) ⊆ {d t} := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [embedAll] at h
    split_ifs at h with hdj
    exact mem_singleton.mpr hdj.symm
  exact (card_le_card hsub).trans_eq (card_singleton _)

private theorem embedAt_one_disjYES {k m : ℕ} (d : Fin m → Fin k) (tstar : Fin m)
    (b_rest : {t : Fin m // t ≠ tstar} → Bool) :
    DisjYES (embedAt d tstar (fun _ => true) b_rest) := by
  refine ⟨tstar, fun j => by simp [embedAt], fun t ht => ?_⟩
  have hsub : (Finset.univ.filter fun j : Fin k =>
      embedAt d tstar (fun _ => true) b_rest j t = true) ⊆ {d t} := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [embedAt, dite_eq_right ht] at h
    split_ifs at h with hdj
    exact mem_singleton.mpr hdj.symm
  exact (card_le_card hsub).trans_eq (card_singleton _)

/-- **Deterministic `DISJ(m, k)` Information-Complexity Lower Bound**: if a deterministic `k`-party
blackboard protocol `π` of depth `C` errs with average probability at most `2 * δ` on both the
collapsing NO distribution and the single-coordinate YES distribution, then
`m * (7 / 79) * (1 - 2 * √(2 * δ) - 4 / 7) / (2 * log 2 * k) ≤ C`. -/
private theorem disj_det_lower_bound {k m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin k)]
    (hm : 1 ≤ m) (hk : 1 ≤ k)
    (π : BlackboardProtocol k (Fin m → Bool) Bool)
    {ε0 ε1 : ℝ} (hε0_nn : 0 ≤ ε0) (hε1_nn : 0 ≤ ε1)
    (hno : (PMF.uniformOfFintype ((Fin m → Fin k) × (Fin m → Bool))).toOuterMeasure
        {p | π.run (embedAll p.1 p.2) = true} ≤ ENNReal.ofReal ε0)
    (hyes : (PMF.uniformOfFintype (Fin m × (Fin m → Fin k) × (Fin m → Bool))).toOuterMeasure
        {q | π.run (embedAt q.2.1 q.1 (fun _ => true) (fun t => q.2.2 t.1)) = false} ≤
          ENNReal.ofReal ε1) :
    ((m : ℝ) / (k : ℝ)) * ((7 / 79 : ℝ) * (1 - Real.sqrt (2 * ε0) - Real.sqrt ε1 - 4 / 7) /
      (2 * Real.log 2)) ≤ (π.depth : ℝ) := by
  classical
  let pB : PMF (Fin m → Bool) := PMF.pi fun _ : Fin m => PMF.uniformOfFintype Bool
  have hpB_unif : pB = PMF.uniformOfFintype (Fin m → Bool) := by
    ext b
    simp only [pB, PMF.pi_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
    rw [ENNReal.inv_pow]
  let pD : PMF (Fin m → Fin k) := PMF.uniformOfFintype (Fin m → Fin k)
  -- Step 1: For fixed `d : Fin m → Fin k`, direct sum `∑ t I(B_t; L | d) ≤ H(L | d) ≤ π.depth`
  have hdirect (d : Fin m → Fin k) :
      ∑ t : Fin m, PMF.mutualInfo (pB.map fun b => (b t, π.leaf (embedAll d b))) ≤
        (π.depth : ℝ) := by
    let M : (Fin m → Bool) → π.Leaf := fun b => π.leaf (embedAll d b)
    have hHB : PMF.entropy pB = (m : ℝ) := by
      rw [PMF.entropy_pi]; simp [PMF.entropy_uniform, Fintype.card_bool]
    have hHM : PMF.entropy (pB.map M) ≤ (π.depth : ℝ) := by
      refine (PMF.entropy_le_log_card (pB.map M)).trans ?_
      have hcard_pos : (0 : ℝ) < Fintype.card π.Leaf := by
        have : Nonempty π.Leaf := ⟨π.leaf (embedAll d (fun _ => false))⟩
        exact Nat.cast_pos.mpr Fintype.card_pos
      have hle : (Fintype.card π.Leaf : ℝ) ≤ (2 : ℝ) ^ π.depth := by
        exact_mod_cast π.card_leaf_le_two_pow_depth
      calc Real.logb 2 (Fintype.card π.Leaf)
          ≤ Real.logb 2 ((2 : ℝ) ^ π.depth) := Real.logb_le_logb_of_le one_lt_two hcard_pos hle
        _ = (π.depth : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hHsplit : PMF.entropy pB =
        PMF.entropy (pB.map M) + PMF.conditionalEntropy (pB.map fun b => (M b, b)) := by
      have hinj : Function.Injective (fun b : Fin m → Bool => (M b, b)) :=
        fun _ _ h => (Prod.mk.inj h).2
      have hfst : (pB.map fun b => (M b, b)).map Prod.fst = pB.map M := by rw [PMF.map_comp]; rfl
      rw [PMF.conditionalEntropy, hfst, PMF.entropy_map_of_injective pB hinj]; ring
    have hmi_t (t : Fin m) :
        PMF.mutualInfo (pB.map fun b => (b t, M b)) =
          1 - PMF.conditionalEntropy (pB.map fun b => (M b, b t)) := by
      have hswap : PMF.mutualInfo (pB.map fun b => (b t, M b)) =
          PMF.mutualInfo (pB.map fun b => (M b, b t)) := by
        rw [PMF.mutualInfo_map, PMF.mutualInfo_map,
          PMF.entropy_map_eq_of_comp pB (F := fun b => (M b, b t)) (G := fun b => (b t, M b))
            (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)]
        ring
      have hmarg : (pB.map fun b => (M b, b t)).map Prod.snd = PMF.uniformOfFintype Bool := by
        rw [PMF.map_comp]
        change pB.map (fun b => b t) = PMF.uniformOfFintype Bool
        ext c
        rw [PMF.map_apply, hpB_unif]
        simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfc : (Finset.univ.filter fun b : Fin m → Bool => c = b t).card = 2 ^ (m - 1) := by
          let e1 : {b : Fin m → Bool // c = b t} ≃ ({t' : Fin m // t' ≠ t} → Bool) :=
            { toFun := fun b t' => b.1 t'.1
              invFun := fun f =>
                ⟨fun t' => if h : t' = t then c else f ⟨t', h⟩, by simp⟩
              left_inv := fun ⟨b, hb⟩ => by
                ext t'; dsimp only; split_ifs with h
                · subst h; exact hb
                · rfl
              right_inv := fun f => by ext ⟨t', ht'⟩; simp [ht'] }
          have hcard_eq : (Finset.univ.filter fun b : Fin m → Bool => c = b t).card =
              Fintype.card {b : Fin m → Bool // c = b t} := by
            rw [Fintype.card_subtype]
          rw [hcard_eq, Fintype.card_congr e1, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hfc]
        have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp [pow_succ']
        rw [hm1, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
          mul_left_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
      rw [hswap, PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmarg,
        PMF.entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    calc ∑ t : Fin m, PMF.mutualInfo (pB.map fun b => (b t, M b))
        = ∑ t : Fin m, (1 - PMF.conditionalEntropy (pB.map fun b => (M b, b t))) :=
          Finset.sum_congr rfl fun t _ => hmi_t t
      _ = (m : ℝ) - ∑ t : Fin m, PMF.conditionalEntropy (pB.map fun b => (M b, b t)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
            mul_one]
      _ ≤ (m : ℝ) - PMF.conditionalEntropy (pB.map fun b => (M b, b)) :=
          sub_le_sub_left (conditionalEntropy_subadd_fin_disj pB M) _
      _ = PMF.entropy (pB.map M) := by linarith
      _ ≤ (π.depth : ℝ) := hHM
  -- Step 2: Single-coordinate leaf distributions `P_at d t x_t` factor as products
  let P_at (d : Fin m → Fin k) (t : Fin m) (x_t : Fin k → Bool) : PMF π.Leaf :=
    (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).map fun b_rest =>
      π.leaf (embedAt d t x_t b_rest)
  have hP_at_prod (d : Fin m → Fin k) (t : Fin m) :
      ∃ (a b : Fin k → π.Leaf → ℝ), (∀ j ℓ, 0 ≤ a j ℓ) ∧ (∀ j ℓ, 0 ≤ b j ℓ) ∧
        ∀ x_t ℓ, (P_at d t x_t ℓ).toReal = ∏ j : Fin k, if x_t j then b j ℓ else a j ℓ := by
    let Rj (j : Fin k) : Type := {t' : Fin m // t' ≠ t ∧ d t' = j} → Bool
    let eSplit : ({t' : Fin m // t' ≠ t} → Bool) ≃ (∀ j : Fin k, Rj j) :=
      { toFun := fun f j t' => f ⟨t'.1, t'.2.1⟩
        invFun := fun g t' => g (d t'.1) ⟨t'.1, t'.2, rfl⟩
        left_inv := fun f => by ext ⟨t', ht'⟩; rfl
        right_inv := fun g => by
          ext j ⟨t', ht', hdt'⟩; dsimp only; subst hdt'; rfl }
    let playerIn (j : Fin k) (bit : Bool) (r : Rj j) : Fin m → Bool :=
      fun t' => if h : t' = t then bit else if hd : d t' = j then r ⟨t', h, hd⟩ else false
    have hembed (x_t : Fin k → Bool) (f : {t' : Fin m // t' ≠ t} → Bool) (j : Fin k) :
        embedAt d t x_t f j = playerIn j (x_t j) (eSplit f j) := by
      funext t'
      simp only [embedAt, playerIn, eSplit]
      split_ifs <;> rfl
    let a (j : Fin k) (ℓ : π.Leaf) : ℝ :=
      ((PMF.uniformOfFintype (Rj j)).toOuterMeasure
        {r | playerIn j false r ∈ π.leafRect ℓ j}).toReal
    let b (j : Fin k) (ℓ : π.Leaf) : ℝ :=
      ((PMF.uniformOfFintype (Rj j)).toOuterMeasure
        {r | playerIn j true r ∈ π.leafRect ℓ j}).toReal
    refine ⟨a, b, fun _ _ => ENNReal.toReal_nonneg, fun _ _ => ENNReal.toReal_nonneg,
      fun x_t ℓ => ?_⟩
    have hunif_pi : (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).map eSplit =
        PMF.pi fun j : Fin k => PMF.uniformOfFintype (Rj j) := by
      ext g
      rw [PMF.map_apply, tsum_eq_single (eSplit.symm g)]
      · simp only [Equiv.apply_symm_apply, ite_true, PMF.uniformOfFintype_apply, PMF.pi_apply]
        rw [Fintype.card_congr eSplit, Fintype.card_pi, Nat.cast_prod,
          ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by simp))]
      · intro f hf
        rw [ite_eq_right]
        intro h
        exact hf (eSplit.injective (by simpa using h.symm))
    have hmap_eq : (P_at d t x_t ℓ).toReal =
        ((PMF.pi fun j : Fin k => PMF.uniformOfFintype (Rj j)).toOuterMeasure
          {g | ∀ j : Fin k, playerIn j (x_t j) (g j) ∈ π.leafRect ℓ j}).toReal := by
      have h1 : P_at d t x_t ℓ =
          (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).toOuterMeasure
            {f | π.leaf (embedAt d t x_t f) = ℓ} := by
        rw [PMF.toOuterMeasure_apply_fintype]
        simp only [P_at, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : π.leaf (embedAt d t x_t f) = ℓ
        · simp [hf]
        · simp [hf, Ne.symm hf]
      rw [h1, ← hunif_pi, PMF.toOuterMeasure_map_apply]
      congr 2; ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, π.leaf_eq_iff_mem_leafRect, hembed]
    rw [hmap_eq, PMF.toOuterMeasure_apply_toReal]
    have hfact : ∑ g : ∀ j : Fin k, Rj j,
          (if g ∈ {g | ∀ j : Fin k, playerIn j (x_t j) (g j) ∈ π.leafRect ℓ j} then
            ((PMF.pi fun j : Fin k => PMF.uniformOfFintype (Rj j)) g).toReal else 0) =
        ∏ j : Fin k, ∑ r : Rj j,
          (if playerIn j (x_t j) r ∈ π.leafRect ℓ j then
            (PMF.uniformOfFintype (Rj j) r).toReal else 0) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hall : ∀ j : Fin k, playerIn j (x_t j) (g j) ∈ π.leafRect ℓ j
      · have hm : g ∈ {g | ∀ j : Fin k, playerIn j (x_t j) (g j) ∈ π.leafRect ℓ j} := hall
        rw [ite_eq_left hm, PMF.pi_apply, ENNReal.toReal_prod]
        exact (Finset.prod_congr rfl fun j _ => ite_eq_left (hall j)).symm
      · have hm : g ∉ {g | ∀ j : Fin k, playerIn j (x_t j) (g j) ∈ π.leafRect ℓ j} := hall
        rw [ite_eq_right hm]
        push Not at hall
        obtain ⟨j0, hj0⟩ := hall
        exact (Finset.prod_eq_zero (mem_univ j0) (ite_eq_right hj0)).symm
    refine (Finset.sum_congr rfl fun g _ => ?_).trans (hfact.trans ?_)
    · by_cases hg : ∀ j : Fin k, playerIn j (x_t j) (g j) ∈ π.leafRect ℓ j <;> simp [hg]
    · refine Finset.prod_congr rfl fun j _ => ?_
      cases hx : x_t j
      · dsimp only [a]
        rw [PMF.toOuterMeasure_apply_toReal]
        simp only [Bool.false_eq_true, ite_false]
        exact Finset.sum_congr rfl fun r _ => by
          by_cases hr : playerIn j false r ∈ π.leafRect ℓ j <;> simp [hr]
      · dsimp only [b]
        rw [PMF.toOuterMeasure_apply_toReal]
        simp only [ite_true]
        exact Finset.sum_congr rfl fun r _ => by
          by_cases hr : playerIn j true r ∈ π.leafRect ℓ j <;> simp [hr]
  -- Step 3: `I(B_t; L | d)` is a binary mixture of `P_at d t 0^k` and `P_at d t e_{d t}`
  have hmi_eq_bin (d : Fin m → Fin k) (t : Fin m) :
      PMF.mutualInfo (pB.map fun b => (b t, π.leaf (embedAll d b))) =
        PMF.mutualInfo ((PMF.uniformOfFintype Bool).bind fun bit =>
          (if bit then P_at d t (fun i => decide (i = d t)) else P_at d t (fun _ => false)).map
            (bit, ·)) := by
    congr 1
    let eB : (Fin m → Bool) ≃ Bool × ({t' : Fin m // t' ≠ t} → Bool) :=
      { toFun := fun b => (b t, fun t' => b t'.1)
        invFun := fun p t' => if h : t' = t then p.1 else p.2 ⟨t', h⟩
        left_inv := fun b => by
          funext t'; dsimp only
          by_cases h : t' = t
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨c, f⟩ =>
          Prod.ext (by simp) (funext fun ⟨t', ht'⟩ => by simp [ht']) }
    have hpB_split : pB.map eB =
        (PMF.uniformOfFintype Bool).bind fun bit =>
          (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).map (bit, ·) := by
      ext ⟨bit, f⟩
      rw [hpB_unif, PMF.map_apply, tsum_eq_single (eB.symm (bit, f))]
      · simp only [Equiv.apply_symm_apply, ite_true, PMF.bind_map_prodMk_apply,
          PMF.uniformOfFintype_apply]
        rw [Fintype.card_congr eB, Fintype.card_prod, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
      · intro b hb
        rw [ite_eq_right]
        intro h
        exact hb (eB.injective (by simpa using h.symm))
    have hembed_eq (b : Fin m → Bool) :
        embedAll d b =
          embedAt d t (if b t then fun i => decide (i = d t) else fun _ => false)
            (fun t' => b t'.1) := by
      funext j t'
      simp only [embedAll, embedAt]
      by_cases ht : t' = t
      · subst t'
        simp only [dite_true]
        cases hbt : b t
        · simp only [Bool.false_eq_true, ite_false]
          split_ifs <;> rfl
        · simp only [ite_true]
          by_cases hdj : d t = j
          · subst hdj; simp
          · simp [hdj, Ne.symm hdj]
      · simp only [dite_eq_right ht]
    have hcomp : pB.map (fun b => (b t, π.leaf (embedAll d b))) =
        (pB.map eB).map fun p =>
          (p.1, π.leaf (embedAt d t
            (if p.1 then fun i => decide (i = d t) else fun _ => false) p.2)) := by
      rw [PMF.map_comp]
      exact congrArg (fun f => pB.map f) (funext fun b => by simp [eB, hembed_eq])
    rw [hcomp, hpB_split]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun bit => ?_)
    cases bit <;> simp [P_at, PMF.map_comp, Function.comp_def]
  -- Step 4: For each `(t, d)`, `P_at d t 0^k` and `P_at d t 1^k` do not depend on `d t`; average!
  let setD (d : Fin m → Fin k) (t : Fin m) (j : Fin k) : Fin m → Fin k := Function.update d t j
  have hP_at_update_0 (d : Fin m → Fin k) (t : Fin m) (j : Fin k) :
      P_at (setD d t j) t (fun _ => false) = P_at d t (fun _ => false) := by
    dsimp only [P_at]; congr 1; funext f; congr 1; funext i t'
    simp only [embedAt, setD]
    by_cases ht : t' = t
    · simp [ht]
    · simp [ht]
  have hP_at_update_1 (d : Fin m → Fin k) (t : Fin m) (j : Fin k) :
      P_at (setD d t j) t (fun _ => true) = P_at d t (fun _ => true) := by
    dsimp only [P_at]; congr 1; funext f; congr 1; funext i t'
    simp only [embedAt, setD]
    by_cases ht : t' = t
    · simp [ht]
    · simp [ht]
  have hP_at_update_ej (d : Fin m → Fin k) (t : Fin m) (j : Fin k) :
      P_at (setD d t j) t (fun i => decide (i = setD d t j t)) =
        P_at d t (fun i => decide (i = j)) := by
    dsimp only [P_at]; congr 1; funext f; congr 1; funext i t'
    simp only [embedAt, setD]
    by_cases ht : t' = t
    · simp [ht]
    · simp [ht]
  -- Step 5: Average `hdirect` over `d : Fin m → Fin k` and apply `product_hellingerSq_lower_bound`
  have hDcard : (0 : ℝ) < Fintype.card (Fin m → Fin k) := Nat.cast_pos.mpr Fintype.card_pos
  have havg_mi :
      (∑ d : Fin m → Fin k, ∑ t : Fin m,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = d t)))) /
        (2 * Real.log 2 * Fintype.card (Fin m → Fin k)) ≤ (π.depth : ℝ) := by
    have h1 : ∑ d : Fin m → Fin k, ∑ t : Fin m,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = d t))) / (2 * Real.log 2) ≤
        ∑ _d : Fin m → Fin k, (π.depth : ℝ) := by
      refine Finset.sum_le_sum fun d _ => (Finset.sum_le_sum fun t _ => ?_).trans (hdirect d)
      rw [hmi_eq_bin d t]
      exact hellingerSq_div_two_log_two_le_mutualInfo_binary _ _
    simp_rw [← Finset.sum_div] at h1
    rw [Finset.sum_const, nsmul_eq_mul, card_univ] at h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  -- Step 6: Re-index the average over `d` via cyclic shift `d t ↦ (d t + s) % k`
  have hreindex (t : Fin m) :
      (k : ℝ) * ∑ d : Fin m → Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = d t))) =
        ∑ d : Fin m → Fin k, ∑ j : Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = j))) := by
    let shiftFin (s : Fin k) : Fin k ≃ Fin k :=
      { toFun := fun j => ⟨(j.val + s.val) % k, Nat.mod_lt _ hk⟩
        invFun := fun j => ⟨(j.val + (k - s.val)) % k, Nat.mod_lt _ hk⟩
        left_inv := fun j => by
          ext; dsimp only
          rw [Nat.mod_add_mod, show j.val + s.val + (k - s.val) = j.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun j => by
          ext; dsimp only
          rw [Nat.mod_add_mod, show j.val + (k - s.val) + s.val = j.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    let shiftD (s : Fin k) : (Fin m → Fin k) ≃ (Fin m → Fin k) :=
      { toFun := fun d => setD d t (shiftFin s (d t))
        invFun := fun d => setD d t ((shiftFin s).symm (d t))
        left_inv := fun d => by
          funext t'; simp only [setD]
          by_cases ht : t' = t
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        right_inv := fun d => by
          funext t'; simp only [setD]
          by_cases ht : t' = t
          · subst ht; simp
          · simp [Function.update_of_ne ht] }
    have hper_s (s : Fin k) :
        ∑ d : Fin m → Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = d t))) =
        ∑ d : Fin m → Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = shiftFin s (d t)))) := by
      rw [← Fintype.sum_equiv (shiftD s) _ _ fun d => ?_]
      change PMF.hellingerSq (P_at d t (fun _ => false))
          (P_at d t (fun i => decide (i = shiftFin s (d t)))) =
        PMF.hellingerSq (P_at (setD d t (shiftFin s (d t))) t (fun _ => false))
          (P_at (setD d t (shiftFin s (d t))) t
            (fun i => decide (i = setD d t (shiftFin s (d t)) t)))
      rw [hP_at_update_0, hP_at_update_ej]
    calc (k : ℝ) * ∑ d : Fin m → Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = d t)))
        = ∑ _s : Fin k, ∑ d : Fin m → Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = d t))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      _ = ∑ s : Fin k, ∑ d : Fin m → Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = shiftFin s (d t)))) :=
          Finset.sum_congr rfl fun s _ => hper_s s
      _ = ∑ d : Fin m → Fin k, ∑ s : Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = shiftFin s (d t)))) := Finset.sum_comm
      _ = ∑ d : Fin m → Fin k, ∑ j : Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = j))) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          let eJ : Fin k ≃ Fin k :=
            { toFun := fun s => shiftFin s (d t)
              invFun := fun j => ⟨(j.val + (k - (d t).val)) % k, Nat.mod_lt _ hk⟩
              left_inv := fun s => by
                ext; simp only [shiftFin, Equiv.coe_fn_mk]
                rw [Nat.mod_add_mod,
                  show (d t).val + s.val + (k - (d t).val) = s.val + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
              right_inv := fun j => by
                ext; simp only [shiftFin, Equiv.coe_fn_mk]
                rw [Nat.add_mod_mod,
                  show (d t).val + (j.val + (k - (d t).val)) = j.val + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
          exact Fintype.sum_equiv eJ _ _ fun _ => rfl
  -- Step 7: Lower bound `h²(P_at d t 0^k, P_at d t 1^k)` from protocol error rates
  let α (d : Fin m → Fin k) (t : Fin m) : ℝ :=
    ((P_at d t (fun _ => false)).toOuterMeasure {ℓ | π.leafOutput ℓ = true}).toReal
  let β (d : Fin m → Fin k) (t : Fin m) : ℝ :=
    ((P_at d t (fun _ => true)).toOuterMeasure {ℓ | π.leafOutput ℓ = false}).toReal
  have hα_nn (d : Fin m → Fin k) (t : Fin m) : 0 ≤ α d t := ENNReal.toReal_nonneg
  have hβ_nn (d : Fin m → Fin k) (t : Fin m) : 0 ≤ β d t := ENNReal.toReal_nonneg
  have hhell_lb (d : Fin m → Fin k) (t : Fin m) :
      1 - Real.sqrt (α d t) - Real.sqrt (β d t) ≤
        PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun _ => true)) := by
    let p0 := P_at d t (fun _ => false)
    let p1 := P_at d t (fun _ => true)
    rw [PMF.hellingerSq_eq_one_sub_bhattacharyya, PMF.bhattacharyya_eq_sum]
    have hsplit : ∑ ℓ : π.Leaf, Real.sqrt ((p0 ℓ).toReal * (p1 ℓ).toReal) =
        (∑ ℓ ∈ Finset.univ.filter fun ℓ => π.leafOutput ℓ = true,
          Real.sqrt ((p0 ℓ).toReal * (p1 ℓ).toReal)) +
        (∑ ℓ ∈ Finset.univ.filter fun ℓ => ¬π.leafOutput ℓ = true,
          Real.sqrt ((p0 ℓ).toReal * (p1 ℓ).toReal)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcs_sub (S : Finset π.Leaf) :
        ∑ ℓ ∈ S, Real.sqrt ((p0 ℓ).toReal * (p1 ℓ).toReal) ≤
          Real.sqrt (∑ ℓ ∈ S, (p0 ℓ).toReal) * Real.sqrt (∑ ℓ ∈ S, (p1 ℓ).toReal) := by
      have h1 := Real.sum_sqrt_mul_sqrt_le S (f := fun ℓ => (p0 ℓ).toReal)
        (g := fun ℓ => (p1 ℓ).toReal)
        (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      simpa only [← Real.sqrt_mul (ENNReal.toReal_nonneg (a := p0 _))] using h1
    have hS1 : ∑ ℓ ∈ Finset.univ.filter fun ℓ => π.leafOutput ℓ = true, (p0 ℓ).toReal = α d t := by
      dsimp only [α, p0]; rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ℓ _ => by by_cases h : π.leafOutput ℓ = true <;> simp [h]
    have hS2 : ∑ ℓ ∈ Finset.univ.filter fun ℓ => ¬π.leafOutput ℓ = true, (p1 ℓ).toReal = β d t := by
      dsimp only [β, p1]; rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      cases h : π.leafOutput ℓ <;> simp [h]
    have hle1 : ∑ ℓ ∈ Finset.univ.filter fun ℓ => π.leafOutput ℓ = true, (p1 ℓ).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq (PMF.sum_toReal p1)
    have hle0 : ∑ ℓ ∈ Finset.univ.filter fun ℓ => ¬π.leafOutput ℓ = true, (p0 ℓ).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq (PMF.sum_toReal p0)
    have hb1 : ∑ ℓ ∈ Finset.univ.filter fun ℓ => π.leafOutput ℓ = true,
        Real.sqrt ((p0 ℓ).toReal * (p1 ℓ).toReal) ≤ Real.sqrt (α d t) := by
      refine (hcs_sub _).trans ?_
      rw [hS1]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hle1) (Real.sqrt_nonneg _)).trans_eq
        (mul_one _)
    have hb2 : ∑ ℓ ∈ Finset.univ.filter fun ℓ => ¬π.leafOutput ℓ = true,
        Real.sqrt ((p0 ℓ).toReal * (p1 ℓ).toReal) ≤ Real.sqrt (β d t) := by
      refine (hcs_sub _).trans ?_
      rw [hS2]
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hle0) (Real.sqrt_nonneg _)).trans_eq
        (one_mul _)
    linarith
  -- Average `α d t` and `β d t` bounds from `hno` and `hyes`
  have hα_avg : (∑ t : Fin m, ∑ d : Fin m → Fin k, α d t) /
      ((m : ℝ) * Fintype.card (Fin m → Fin k)) ≤ 2 * ε0 := by
    have hper_dt (d : Fin m → Fin k) (t : Fin m) :
        α d t ≤ 2 * (pB.toOuterMeasure {b | π.run (embedAll d b) = true}).toReal := by
      let eB : (Fin m → Bool) ≃ Bool × ({t' : Fin m // t' ≠ t} → Bool) :=
        { toFun := fun b => (b t, fun t' => b t'.1)
          invFun := fun p t' => if h : t' = t then p.1 else p.2 ⟨t', h⟩
          left_inv := fun b => by
            funext t'; dsimp only
            by_cases h : t' = t
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨c, f⟩ =>
            Prod.ext (by simp) (funext fun ⟨t', ht'⟩ => by simp [ht']) }
      have hα_eq : α d t =
          ((PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).toOuterMeasure
            {f | π.run (embedAt d t (fun _ => false) f) = true}).toReal := by
        dsimp only [α, P_at]
        rw [PMF.toOuterMeasure_map_apply]
        congr 2; ext f; simp [π.leafOutput_leaf]
      rw [hα_eq]
      have hge_false : ∑ f : {t' : Fin m // t' ≠ t} → Bool,
          (if π.run (embedAll d (eB.symm (false, f))) = true then
            (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (false, f))).toReal else 0) ≤
          (∑ f, if π.run (embedAll d (eB.symm (true, f))) = true then
            (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (true, f))).toReal else 0) +
          (∑ f, if π.run (embedAll d (eB.symm (false, f))) = true then
            (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (false, f))).toReal else 0) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      have heq_emb (f : {t' : Fin m // t' ≠ t} → Bool) :
          embedAll d (eB.symm (false, f)) = embedAt d t (fun _ => false) f := by
        funext j t'
        simp only [embedAll, embedAt, eB, Equiv.coe_fn_symm_mk]
        split_ifs <;> rfl
      have hcard_rel : (Fintype.card (Fin m → Bool) : ℝ) =
          2 * Fintype.card ({t' : Fin m // t' ≠ t} → Bool) := by
        rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
          Nat.cast_ofNat]
      have hhalf : ∑ f : {t' : Fin m // t' ≠ t} → Bool,
            (if π.run (embedAt d t (fun _ => false) f) = true then
              (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool) f).toReal else 0) =
          2 * ∑ f : {t' : Fin m // t' ≠ t} → Bool,
            (if π.run (embedAll d (eB.symm (false, f))) = true then
              (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (false, f))).toReal else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [heq_emb f]
        split_ifs
        · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            hcard_rel]
          have hpos : (0 : ℝ) < Fintype.card ({t' : Fin m // t' ≠ t} → Bool) :=
            Nat.cast_pos.mpr Fintype.card_pos
          field_simp [hpos.ne']
        · simp
      calc ((PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).toOuterMeasure
              {f | π.run (embedAt d t (fun _ => false) f) = true}).toReal
          = ∑ f : {t' : Fin m // t' ≠ t} → Bool,
              if π.run (embedAt d t (fun _ => false) f) = true then
                (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool) f).toReal else 0 := by
            rw [PMF.toOuterMeasure_apply_toReal]
            exact Finset.sum_congr rfl fun f _ => by
              by_cases h : π.run (embedAt d t (fun _ => false) f) = true <;> simp [h]
        _ ≤ 2 * ((∑ f, if π.run (embedAll d (eB.symm (true, f))) = true then
                (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (true, f))).toReal else 0) +
              (∑ f, if π.run (embedAll d (eB.symm (false, f))) = true then
                (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (false, f))).toReal else 0)) := by
            linarith
        _ = 2 * ∑ p : Bool × ({t' : Fin m // t' ≠ t} → Bool),
              if π.run (embedAll d (eB.symm p)) = true then
                (PMF.uniformOfFintype (Fin m → Bool) (eB.symm p)).toReal else 0 := by
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
        _ = 2 * (pB.toOuterMeasure {b | π.run (embedAll d b) = true}).toReal := by
            congr 1
            rw [hpB_unif, PMF.toOuterMeasure_apply_toReal]
            exact (Fintype.sum_equiv eB _ _ fun b => by
              by_cases h : π.run (embedAll d b) = true <;> simp [h]).symm
    have hno_real : (∑ d : Fin m → Fin k,
        (pB.toOuterMeasure {b | π.run (embedAll d b) = true}).toReal) /
          Fintype.card (Fin m → Fin k) ≤ ε0 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hno
      rw [ENNReal.toReal_ofReal hε0_nn, PMF.toOuterMeasure_apply_toReal,
        Fintype.sum_prod_type] at h1
      have hcard_prod : (Fintype.card ((Fin m → Fin k) × (Fin m → Bool)) : ℝ) =
          Fintype.card (Fin m → Fin k) * Fintype.card (Fin m → Bool) := by
        rw [Fintype.card_prod, Nat.cast_mul]
      have hlhs : (∑ d : Fin m → Fin k,
          (pB.toOuterMeasure {b | π.run (embedAll d b) = true}).toReal) /
            Fintype.card (Fin m → Fin k) =
          ∑ d : Fin m → Fin k, ∑ b : Fin m → Bool,
            if (d, b) ∈
                {p : (Fin m → Fin k) × (Fin m → Bool) | π.run (embedAll p.1 p.2) = true} then
              (PMF.uniformOfFintype ((Fin m → Fin k) × (Fin m → Bool)) (d, b)).toReal else 0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hpB_unif, PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs
        · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            hcard_prod]
          rw [mul_inv, div_eq_mul_inv, mul_comm]
        · simp
      have heq_h1 :
          (∑ d : Fin m → Fin k, ∑ b : Fin m → Bool,
            if (d, b) ∈
                {p : (Fin m → Fin k) × (Fin m → Bool) | π.run (embedAll p.1 p.2) = true} then
              (PMF.uniformOfFintype ((Fin m → Fin k) × (Fin m → Bool)) (d, b)).toReal else 0) ≤
            ε0 := by
        refine (le_of_eq ?_).trans h1
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : π.run (embedAll d b) = true <;> simp [h]
      linarith
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc (∑ t : Fin m, ∑ d : Fin m → Fin k, α d t) / ((m : ℝ) * Fintype.card (Fin m → Fin k))
        ≤ (∑ _t : Fin m, ∑ d : Fin m → Fin k,
            2 * (pB.toOuterMeasure {b | π.run (embedAll d b) = true}).toReal) /
              ((m : ℝ) * Fintype.card (Fin m → Fin k)) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun d _ => hper_dt d t) (by positivity)
      _ = 2 * ((∑ d : Fin m → Fin k,
            (pB.toOuterMeasure {b | π.run (embedAll d b) = true}).toReal) /
              Fintype.card (Fin m → Fin k)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← Finset.mul_sum]
          field_simp [hmpos.ne', hDcard.ne']
      _ ≤ 2 * ε0 := by linarith
  have hβ_avg : (∑ t : Fin m, ∑ d : Fin m → Fin k, β d t) /
      ((m : ℝ) * Fintype.card (Fin m → Fin k)) ≤ ε1 := by
    have hper_dt (d : Fin m → Fin k) (t : Fin m) :
        β d t = (pB.toOuterMeasure
          {b | π.run (embedAt d t (fun _ => true) (fun t' => b t'.1)) = false}).toReal := by
      let eB : (Fin m → Bool) ≃ Bool × ({t' : Fin m // t' ≠ t} → Bool) :=
        { toFun := fun b => (b t, fun t' => b t'.1)
          invFun := fun p t' => if h : t' = t then p.1 else p.2 ⟨t', h⟩
          left_inv := fun b => by
            funext t'; dsimp only
            by_cases h : t' = t
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨c, f⟩ =>
            Prod.ext (by simp) (funext fun ⟨t', ht'⟩ => by simp [ht']) }
      have hβ_eq : β d t =
          ((PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).toOuterMeasure
            {f | π.run (embedAt d t (fun _ => true) f) = false}).toReal := by
        dsimp only [β, P_at]
        rw [PMF.toOuterMeasure_map_apply]
        congr 2; ext f; simp [π.leafOutput_leaf]
      rw [hβ_eq]
      have hcard_rel : (Fintype.card (Fin m → Bool) : ℝ) =
          2 * Fintype.card ({t' : Fin m // t' ≠ t} → Bool) := by
        rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
          Nat.cast_ofNat]
      calc ((PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool)).toOuterMeasure
              {f | π.run (embedAt d t (fun _ => true) f) = false}).toReal
          = ∑ f : {t' : Fin m // t' ≠ t} → Bool,
              if π.run (embedAt d t (fun _ => true) f) = false then
                (PMF.uniformOfFintype ({t' : Fin m // t' ≠ t} → Bool) f).toReal else 0 := by
            rw [PMF.toOuterMeasure_apply_toReal]
            exact Finset.sum_congr rfl fun f _ => by
              by_cases h : π.run (embedAt d t (fun _ => true) f) = false <;> simp [h]
        _ = ∑ f : {t' : Fin m // t' ≠ t} → Bool,
              ((if π.run (embedAt d t (fun _ => true) f) = false then
                (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (true, f))).toReal else 0) +
              (if π.run (embedAt d t (fun _ => true) f) = false then
                (PMF.uniformOfFintype (Fin m → Bool) (eB.symm (false, f))).toReal else 0)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs
            · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
                hcard_rel]
              have hpos : (0 : ℝ) < Fintype.card ({t' : Fin m // t' ≠ t} → Bool) :=
                Nat.cast_pos.mpr Fintype.card_pos
              field_simp [hpos.ne']; ring
            · simp
        _ = ∑ p : Bool × ({t' : Fin m // t' ≠ t} → Bool),
              if π.run (embedAt d t (fun _ => true) p.2) = false then
                (PMF.uniformOfFintype (Fin m → Bool) (eB.symm p)).toReal else 0 := by
            rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        _ = (pB.toOuterMeasure
              {b | π.run (embedAt d t (fun _ => true) (fun t' => b t'.1)) = false}).toReal := by
            rw [hpB_unif, PMF.toOuterMeasure_apply_toReal]
            exact (Fintype.sum_equiv eB _ _ fun b => by
              have hb : (fun t' : {t' : Fin m // t' ≠ t} => b t'.1) = (eB b).2 := rfl
              simp [hb]).symm
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hyes
    rw [ENNReal.toReal_ofReal hε1_nn, PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type] at h1
    have hcard_prod : (Fintype.card (Fin m × (Fin m → Fin k) × (Fin m → Bool)) : ℝ) =
        (m : ℝ) * Fintype.card (Fin m → Fin k) * Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
        mul_assoc]
    have hlhs : (∑ t : Fin m, ∑ d : Fin m → Fin k, β d t) /
        ((m : ℝ) * Fintype.card (Fin m → Fin k)) =
        ∑ t : Fin m, ∑ p : (Fin m → Fin k) × (Fin m → Bool),
          if (t, p) ∈ {q : Fin m × (Fin m → Fin k) × (Fin m → Bool) |
              π.run (embedAt q.2.1 q.1 (fun _ => true) (fun t' => q.2.2 t'.1)) = false} then
            (PMF.uniformOfFintype (Fin m × (Fin m → Fin k) × (Fin m → Bool)) (t, p)).toReal
          else 0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_div, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hper_dt d t, hpB_unif, PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs
      · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          hcard_prod]
        rw [mul_inv, div_eq_mul_inv, mul_comm]
      · simp
    have heq_h1 :
        (∑ t : Fin m, ∑ p : (Fin m → Fin k) × (Fin m → Bool),
          if (t, p) ∈ {q : Fin m × (Fin m → Fin k) × (Fin m → Bool) |
              π.run (embedAt q.2.1 q.1 (fun _ => true) (fun t' => q.2.2 t'.1)) = false} then
            (PMF.uniformOfFintype (Fin m × (Fin m → Fin k) × (Fin m → Bool)) (t, p)).toReal
          else 0) ≤ ε1 := by
      refine (le_of_eq ?_).trans h1
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => ?_
      by_cases h : π.run (embedAt p.1 t (fun _ => true) (fun t' => p.2 t'.1)) = false <;> simp [h]
    linarith
  -- Cauchy-Schwarz average of `√α` and `√β`
  have hcs_avg (f : Fin m → (Fin m → Fin k) → ℝ) (hf : ∀ t d, 0 ≤ f t d) :
      (∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (f t d)) /
          ((m : ℝ) * Fintype.card (Fin m → Fin k)) ≤
        Real.sqrt ((∑ t : Fin m, ∑ d : Fin m → Fin k, f t d) /
          ((m : ℝ) * Fintype.card (Fin m → Fin k))) := by
    have hNpos : (0 : ℝ) < (m : ℝ) * Fintype.card (Fin m → Fin k) :=
      mul_pos (Nat.cast_pos.mpr hm) hDcard
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m × (Fin m → Fin k))) (fun _ => (1 : ℝ))
      (fun p => Real.sqrt (f p.1 p.2))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_univ,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hcs
    have hsq_eq : ∑ p : Fin m × (Fin m → Fin k), (Real.sqrt (f p.1 p.2)) ^ 2 =
        ∑ t : Fin m, ∑ d : Fin m → Fin k, f t d := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => Real.sq_sqrt (hf t d)
    have hsum_eq : ∑ p : Fin m × (Fin m → Fin k), Real.sqrt (f p.1 p.2) =
        ∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (f t d) := Fintype.sum_prod_type _
    rw [hsq_eq, hsum_eq] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
    nlinarith
  have hsqrt_α : (∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (α d t)) /
      ((m : ℝ) * Fintype.card (Fin m → Fin k)) ≤ Real.sqrt (2 * ε0) :=
    (hcs_avg (fun t d => α d t) (fun t d => hα_nn d t)).trans (Real.sqrt_le_sqrt hα_avg)
  have hsqrt_β : (∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (β d t)) /
      ((m : ℝ) * Fintype.card (Fin m → Fin k)) ≤ Real.sqrt ε1 :=
    (hcs_avg (fun t d => β d t) (fun t d => hβ_nn d t)).trans (Real.sqrt_le_sqrt hβ_avg)
  -- Final assembly
  have hprod_sum :
      ∑ t : Fin m, ∑ d : Fin m → Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun _ => true)) ≤
        (4 / 7 : ℝ) * ((m : ℝ) * Fintype.card (Fin m → Fin k)) +
        (79 / 7 : ℝ) * ((k : ℝ) * ∑ d : Fin m → Fin k, ∑ t : Fin m,
          PMF.hellingerSq (P_at d t (fun _ => false))
            (P_at d t (fun i => decide (i = d t)))) := by
    have hpt (t : Fin m) (d : Fin m → Fin k) :
        PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun _ => true)) ≤
          4 / 7 + (79 / 7) * ∑ j : Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = j))) := by
      obtain ⟨a, b, ha, hb, hP⟩ := hP_at_prod d t
      exact product_hellingerSq_lower_bound a b ha hb (P_at d t) hP
    calc ∑ t : Fin m, ∑ d : Fin m → Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun _ => true))
        ≤ ∑ t : Fin m, ∑ d : Fin m → Fin k,
            (4 / 7 + (79 / 7) * ∑ j : Fin k,
              PMF.hellingerSq (P_at d t (fun _ => false))
                (P_at d t (fun i => decide (i = j)))) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun d _ => hpt t d
      _ = (4 / 7 : ℝ) * ((m : ℝ) * Fintype.card (Fin m → Fin k)) +
          (79 / 7 : ℝ) * ∑ t : Fin m, ∑ d : Fin m → Fin k, ∑ j : Fin k,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = j))) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            card_univ, Fintype.card_fin]
          ring
      _ = (4 / 7 : ℝ) * ((m : ℝ) * Fintype.card (Fin m → Fin k)) +
          (79 / 7 : ℝ) * ((k : ℝ) * ∑ d : Fin m → Fin k, ∑ t : Fin m,
            PMF.hellingerSq (P_at d t (fun _ => false))
              (P_at d t (fun i => decide (i = d t)))) := by
          congr 2
          simp_rw [← hreindex, ← Finset.mul_sum]
          rw [Finset.sum_comm]
  have hhell_avg :
      1 - Real.sqrt (2 * ε0) - Real.sqrt ε1 ≤
        (∑ t : Fin m, ∑ d : Fin m → Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun _ => true))) /
            ((m : ℝ) * Fintype.card (Fin m → Fin k)) := by
    have hNpos : (0 : ℝ) < (m : ℝ) * Fintype.card (Fin m → Fin k) :=
      mul_pos (Nat.cast_pos.mpr hm) hDcard
    have hsum_lb : ∑ t : Fin m, ∑ d : Fin m → Fin k, (1 - Real.sqrt (α d t) - Real.sqrt (β d t)) ≤
        ∑ t : Fin m, ∑ d : Fin m → Fin k,
          PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun _ => true)) :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun d _ => hhell_lb d t
    have h1 := div_le_div_of_nonneg_right hsum_lb hNpos.le
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
      mul_one] at h1
    have hrew : ((m : ℝ) * Fintype.card (Fin m → Fin k) -
          ∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (α d t) -
          ∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (β d t)) /
          ((m : ℝ) * Fintype.card (Fin m → Fin k)) =
        1 - (∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (α d t)) /
              ((m : ℝ) * Fintype.card (Fin m → Fin k)) -
            (∑ t : Fin m, ∑ d : Fin m → Fin k, Real.sqrt (β d t)) /
              ((m : ℝ) * Fintype.card (Fin m → Fin k)) := by
      field_simp [hNpos.ne']
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNpos : (0 : ℝ) < (m : ℝ) * Fintype.card (Fin m → Fin k) := mul_pos hmpos hDcard
  have hprod_div := div_le_div_of_nonneg_right hprod_sum hNpos.le
  set S_mi := ∑ d : Fin m → Fin k, ∑ t : Fin m,
    PMF.hellingerSq (P_at d t (fun _ => false)) (P_at d t (fun i => decide (i = d t)))
  have hdiv_simp : ((4 / 7 : ℝ) * ((m : ℝ) * Fintype.card (Fin m → Fin k)) +
      (79 / 7 : ℝ) * ((k : ℝ) * S_mi)) / ((m : ℝ) * Fintype.card (Fin m → Fin k)) =
      4 / 7 + (79 / 7 : ℝ) * ((k : ℝ) / (m : ℝ)) * (S_mi / Fintype.card (Fin m → Fin k)) := by
    field_simp [hmpos.ne', hDcard.ne']
  have hS_bound : S_mi / Fintype.card (Fin m → Fin k) ≤ 2 * Real.log 2 * (π.depth : ℝ) := by
    rw [div_le_iff₀ hDcard]
    rw [div_le_iff₀ (by positivity)] at havg_mi
    linarith
  have h1 : 1 - Real.sqrt (2 * ε0) - Real.sqrt ε1 - 4 / 7 ≤
      (79 / 7 : ℝ) * ((k : ℝ) / (m : ℝ)) * (S_mi / Fintype.card (Fin m → Fin k)) := by linarith
  have h2 : (7 / 79 : ℝ) * (1 - Real.sqrt (2 * ε0) - Real.sqrt ε1 - 4 / 7) ≤
      ((k : ℝ) / (m : ℝ)) * (2 * Real.log 2 * (π.depth : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hS_bound (by positivity : (0 : ℝ) ≤ (k : ℝ) / (m : ℝ))
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (m : ℝ) / (k : ℝ))
  have hcancel : (m : ℝ) / (k : ℝ) * ((k : ℝ) / (m : ℝ) * (2 * Real.log 2 * (π.depth : ℝ))) =
      (2 * Real.log 2) * (π.depth : ℝ) := by field_simp [hmpos.ne', hkpos.ne']
  rw [hcancel, ← div_le_iff₀' (by positivity : (0 : ℝ) < 2 * Real.log 2)] at h3
  simpa [mul_div_assoc] using h3

/-- **Public-Coin `DISJ(m, k)` Blackboard Lower Bound (`main.tex:515`)**: any public-coin `k`-party
blackboard protocol of worst-case depth at most `C` that decides `DISJ(m, k)` with error at most
`1 / 256` on every NO and YES promise instance satisfies `m ≤ 100 * k * C`. -/
theorem disj_blackboard_lower_bound {k m C : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ρ : PMF (BlackboardProtocol k (Fin m → Bool) Bool))
    (hdepth : ∀ π ∈ ρ.support, π.depth ≤ C)
    (hno : ∀ x : Fin k → Fin m → Bool, DisjNO x →
      (ρ.toOuterMeasure {π | π.run x ≠ false}).toReal ≤ 1 / 256)
    (hyes : ∀ x : Fin k → Fin m → Bool, DisjYES x →
      (ρ.toOuterMeasure {π | π.run x ≠ true}).toReal ≤ 1 / 256) :
    (m : ℝ) ≤ 100 * (k : ℝ) * (C : ℝ) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- Yao averaging over the `1/2`-NO, `1/2`-YES test distribution
  let ν0 : PMF (Fin k → Fin m → Bool) :=
    (PMF.uniformOfFintype ((Fin m → Fin k) × (Fin m → Bool))).map fun p => embedAll p.1 p.2
  let ν1 : PMF (Fin k → Fin m → Bool) :=
    (PMF.uniformOfFintype (Fin m × (Fin m → Fin k) × (Fin m → Bool))).map fun q =>
      embedAt q.2.1 q.1 (fun _ => true) (fun t => q.2.2 t.1)
  let ν : PMF (Bool × (Fin k → Fin m → Bool)) :=
    (PMF.uniformOfFintype Bool).bind fun bit => (if bit then ν1 else ν0).map (bit, ·)
  let RC : Cslib.RandomizedCost (BlackboardProtocol k (Fin m → Bool) Bool)
      (Bool × (Fin k → Fin m → Bool)) Bool :=
    { eval := fun π p => π.run p.2, cost := fun _ => 0 }
  let Prom : Set (Bool × (Fin k → Fin m → Bool)) :=
    {p | (p.1 = false ∧ DisjNO p.2) ∨ (p.1 = true ∧ DisjYES p.2)}
  have hSolves : RC.Solves ρ (1 / 256) (fun p z => z = p.1) Prom := by
    rintro ⟨bit, x⟩ (⟨rfl, hN⟩ | ⟨rfl, hY⟩)
    · simpa [RC, Cslib.RandomizedCost.errorProb, PMF.errorProb] using hno x hN
    · simpa [RC, Cslib.RandomizedCost.errorProb, PMF.errorProb] using hyes x hY
  have hsupp : ∀ p ∈ ν.support, p ∈ Prom := by
    rintro ⟨bit, x⟩ hp
    simp only [ν, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨b, -, y, hy, hEq⟩ := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    cases b
    · left; refine ⟨rfl, ?_⟩
      simp only [Bool.false_eq_true, ite_false, ν0, PMF.mem_support_map_iff] at hy
      obtain ⟨p, -, rfl⟩ := hy; exact embedAll_disjNO p.1 p.2
    · right; refine ⟨rfl, ?_⟩
      simp only [ite_true, ν1, PMF.mem_support_map_iff] at hy
      obtain ⟨q, -, rfl⟩ := hy; exact embedAt_one_disjYES q.2.1 q.1 (fun t => q.2.2 t.1)
  obtain ⟨π, hπ_supp, hπ_err⟩ := hSolves.exists_distributionalError_le ν hsupp
  -- Extract individual NO and YES error bounds (`≤ 1 / 128` each)
  have herr_split : RC.distributionalError π ν (fun p z => z = p.1) =
      ((ν0.toOuterMeasure {x | π.run x = true}).toReal +
        (ν1.toOuterMeasure {x | π.run x = false}).toReal) / 2 := by
    rw [Cslib.RandomizedCost.distributionalError, PMF.errorProb_eq_sum,
      PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have happly (b : Bool) (x : Fin k → Fin m → Bool) :
        (ν (b, x)).toReal = (if b then (ν1 x).toReal else (ν0 x).toReal) / 2 := by
      have h1 : ν (b, x) = (PMF.uniformOfFintype Bool) b * (if b then ν1 else ν0) x := by
        simpa [ν] using PMF.bind_map_prodMk_apply (PMF.uniformOfFintype Bool)
          (fun bit => if bit then ν1 else ν0) (b, x)
      rw [h1, ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      cases b <;> simp [div_eq_inv_mul]
    simp only [happly, Bool.false_eq_true, ite_true, ite_false]
    dsimp only [RC]
    rw [add_div, add_comm]
    congr 1
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : π.run x = false <;> simp [h]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : π.run x = true <;> simp [h]
  have hno_bound : (PMF.uniformOfFintype ((Fin m → Fin k) × (Fin m → Bool))).toOuterMeasure
      {p | π.run (embedAll p.1 p.2) = true} ≤ ENNReal.ofReal (1 / 128) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num)]
    have hmap : (ν0.toOuterMeasure {x | π.run x = true}).toReal =
        ((PMF.uniformOfFintype ((Fin m → Fin k) × (Fin m → Bool))).toOuterMeasure
          {p | π.run (embedAll p.1 p.2) = true}).toReal := by
      simp only [ν0, PMF.toOuterMeasure_map_apply]; rfl
    linarith [ENNReal.toReal_nonneg (a := ν1.toOuterMeasure {x | π.run x = false})]
  have hyes_bound : (PMF.uniformOfFintype (Fin m × (Fin m → Fin k) × (Fin m → Bool))).toOuterMeasure
      {q | π.run (embedAt q.2.1 q.1 (fun _ => true) (fun t => q.2.2 t.1)) = false} ≤
        ENNReal.ofReal (1 / 128) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num)]
    have hmap : (ν1.toOuterMeasure {x | π.run x = false}).toReal =
        ((PMF.uniformOfFintype (Fin m × (Fin m → Fin k) × (Fin m → Bool))).toOuterMeasure
          {q | π.run (embedAt q.2.1 q.1 (fun _ => true) (fun t => q.2.2 t.1)) = false}).toReal := by
      simp only [ν1, PMF.toOuterMeasure_map_apply]; rfl
    linarith [ENNReal.toReal_nonneg (a := ν0.toOuterMeasure {x | π.run x = true})]
  have hdet := disj_det_lower_bound hm hk π (ε0 := 1 / 128) (ε1 := 1 / 128)
    (by norm_num) (by norm_num) hno_bound hyes_bound
  have hdepthC : (π.depth : ℝ) ≤ (C : ℝ) := by exact_mod_cast hdepth π hπ_supp
  have hsq1 : Real.sqrt (2 * (1 / 128 : ℝ)) = 1 / 8 := by
    rw [show (2 : ℝ) * (1 / 128) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (1 / 128 : ℝ) ≤ 1 / 8 := by
    have : (1 / 128 : ℝ) ≤ (1 / 8) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
  have hlog2_le : Real.log 2 ≤ 3 / 4 := by
    have hlt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h16 : (16 : ℝ) < (Real.exp 1) ^ 3 := by
        have : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith [sq_nonneg (Real.exp 1)]
      have hpos : 0 < Real.exp (3 / 4 : ℝ) := Real.exp_pos _
      by_contra hle; push Not at hle
      have h4 : (Real.exp (3 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ hpos.le hle 4
      norm_num at h4
      linarith
    have h := Real.log_lt_log (by norm_num) hlt
    rw [Real.log_exp] at h
    exact h.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcoeff : (1 / 100 : ℝ) ≤
      (7 / 79 : ℝ) * (1 - Real.sqrt (2 * (1 / 128 : ℝ)) - Real.sqrt (1 / 128 : ℝ) - 4 / 7) /
        (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmk_nn : 0 ≤ (m : ℝ) / (k : ℝ) := by positivity
  have hcomb : (m : ℝ) / (k : ℝ) * (1 / 100 : ℝ) ≤ (C : ℝ) :=
    (mul_le_mul_of_nonneg_left hcoeff hmk_nn).trans (hdet.trans hdepthC)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ))
  have hlhs : 100 * (k : ℝ) * ((m : ℝ) / (k : ℝ) * (1 / 100 : ℝ)) = (m : ℝ) := by
    field_simp [hkpos.ne']
  linarith

/-! ### Multi-Pass `k`-Player Streaming Simulation into Blackboard Protocols -/

/-- Concatenation of `k` players' streams `u 0 (x 0) ++ ⋯ ++ u (k - 1) (x (k - 1))`. -/
@[expose] def concatStreams {k : ℕ} {X α : Type*} (u : Fin k → X → List α) (x : Fin k → X) :
    List α :=
  (List.ofFn fun j : Fin k => u j (x j)).flatten

/-- Membership in `concatStreams u x`: an element belongs to the concatenated stream iff it belongs
to some player's stream `u j (x j)`. -/
theorem mem_concatStreams_iff {k : ℕ} {X α : Type*} (u : Fin k → X → List α) (x : Fin k → X)
    (a : α) :
    a ∈ concatStreams u x ↔ ∃ j : Fin k, a ∈ u j (x j) := by
  simp only [concatStreams, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and]

/-- Length of `concatStreams u x` equals the sum of the `k` players' stream lengths. -/
theorem length_concatStreams {k : ℕ} {X α : Type*} (u : Fin k → X → List α) (x : Fin k → X) :
    (concatStreams u x).length = ∑ j : Fin k, (u j (x j)).length := by
  rw [concatStreams, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

private def prefixStreams {k : ℕ} {X α : Type*} (u : Fin k → X → List α) (x : Fin k → X)
    (j : ℕ) : List α :=
  ((List.ofFn fun i : Fin k => u i (x i)).take j).flatten

private theorem prefixStreams_zero {k : ℕ} {X α : Type*} (u : Fin k → X → List α)
    (x : Fin k → X) : prefixStreams u x 0 = [] := rfl

private theorem prefixStreams_self {k : ℕ} {X α : Type*} (u : Fin k → X → List α)
    (x : Fin k → X) : prefixStreams u x k = concatStreams u x := by
  simp only [prefixStreams, concatStreams]
  rw [List.take_of_length_le (by simp)]

private theorem prefixStreams_succ {k : ℕ} {X α : Type*} (u : Fin k → X → List α)
    (x : Fin k → X) {j : ℕ} (hj : j < k) :
    prefixStreams u x (j + 1) = prefixStreams u x j ++ u ⟨j, hj⟩ (x ⟨j, hj⟩) := by
  simp only [prefixStreams]
  have hlen : j < (List.ofFn fun i : Fin k => u i (x i)).length := by simp [hj]
  rw [List.take_succ_eq_append_getElem hlen, List.flatten_append, List.flatten_singleton,
    List.getElem_ofFn]

private theorem prefixStreams_prefix {k : ℕ} {X α : Type*} (u : Fin k → X → List α)
    (x : Fin k → X) (j : ℕ) : prefixStreams u x j <+: concatStreams u x := by
  simp only [prefixStreams, concatStreams]
  refine ⟨((List.ofFn fun i : Fin k => u i (x i)).drop j).flatten, ?_⟩
  rw [← List.flatten_append, List.take_append_drop]

private noncomputable def simPlayers {σ α β X : Type*} {k : ℕ} (A : MultiPass σ α β)
    (p m_s b : ℕ) (enc : σ → Cslib.BitString b) (u : Fin k → X → List α)
    (dec : β → Bool) : ℕ → ℕ → σ → BlackboardProtocol k X Bool
  | 0, 0, q => .output (dec (A.output (A.endPass q)))
  | remPass + 1, 0, q => simPlayers A p m_s b enc u dec remPass k (A.endPass q)
  | remPass, remPl + 1, q =>
    if hlt : k - (remPl + 1) < k then
      let j : Fin k := ⟨k - (remPl + 1), hlt⟩
      BlackboardProtocol.sendBits j b (fun xj => enc (A.stateFrom q (u j xj))) fun w =>
        simPlayers A p m_s b enc u dec remPass remPl (A.decode p m_s b enc w)
    else .output false

private theorem depth_simPlayers_le {σ α β X : Type*} {k : ℕ} (A : MultiPass σ α β)
    (p m_s b : ℕ) (enc : σ → Cslib.BitString b) (u : Fin k → X → List α) (dec : β → Bool) :
    ∀ (remPass remPl : ℕ) (q : σ),
      (simPlayers A p m_s b enc u dec remPass remPl q).depth ≤ (remPass * k + remPl) * b := by
  intro remPass
  induction remPass with
  | zero =>
    intro remPl
    induction remPl with
    | zero => intro q; simp [simPlayers, BlackboardProtocol.depth]
    | succ remPl ih =>
      intro q; simp only [simPlayers]
      split_ifs with hlt
      · refine (BlackboardProtocol.depth_sendBits_le _ _ _ _ fun w => ih _).trans ?_
        have : b + (0 * k + remPl) * b = (0 * k + (remPl + 1)) * b := by ring
        omega
      · simp [BlackboardProtocol.depth]
  | succ remPass ihP =>
    intro remPl
    induction remPl with
    | zero =>
      intro q
      simp only [simPlayers]
      refine (ihP k (A.endPass q)).trans_eq ?_
      ring
    | succ remPl ih =>
      intro q; simp only [simPlayers]
      split_ifs with hlt
      · refine (BlackboardProtocol.depth_sendBits_le _ _ _ _ fun w => ih _).trans ?_
        have : b + ((remPass + 1) * k + remPl) * b = ((remPass + 1) * k + (remPl + 1)) * b := by
          ring
        omega
      · simp [BlackboardProtocol.depth]

private theorem run_simPlayers {σ α β X : Type*} {k : ℕ} (A : MultiPass σ α β)
    {p m_s b : ℕ} {enc : σ → Cslib.BitString b} (henc : Set.InjOn enc (A.reachable p m_s))
    (u : Fin k → X → List α) (dec : β → Bool) {x : Fin k → X}
    (hlen : (concatStreams u x).length ≤ m_s) :
    ∀ (remPass remPl passIdx : ℕ),
      passIdx + remPass + 1 ≤ p → remPl ≤ k →
      (simPlayers A p m_s b enc u dec remPass remPl
        (A.stateFrom (A.passes (concatStreams u x) passIdx)
          (prefixStreams u x (k - remPl)))).run x =
      dec (A.output (A.passes (concatStreams u x) (passIdx + remPass + 1))) := by
  intro remPass
  induction remPass with
  | zero =>
    intro remPl
    induction remPl with
    | zero =>
      intro passIdx _ _
      simp only [simPlayers, BlackboardProtocol.run, Nat.sub_zero, prefixStreams_self]
      change dec (A.output (A.pass (concatStreams u x) (A.passes (concatStreams u x) passIdx))) = _
      rw [← A.passes_succ]
    | succ remPl ih =>
      intro passIdx hpass hrem
      have hlt : k - (remPl + 1) < k := by omega
      simp only [simPlayers, dite_eq_left hlt, BlackboardProtocol.run_sendBits]
      rw [← A.stateFrom_append, ← prefixStreams_succ u x hlt]
      have hsub_eq : k - (remPl + 1) + 1 = k - remPl := by omega
      rw [hsub_eq]
      have hreach : A.stateFrom (A.passes (concatStreams u x) passIdx)
          (prefixStreams u x (k - remPl)) ∈ A.reachable p m_s :=
        A.stateFrom_mem_reachable hlen (by omega) (prefixStreams_prefix u x (k - remPl))
      rw [A.decode_enc henc hreach]
      exact ih passIdx hpass (by omega)
  | succ remPass ihP =>
    intro remPl
    induction remPl with
    | zero =>
      intro passIdx hpass _
      simp only [simPlayers, Nat.sub_zero, prefixStreams_self]
      have h1 : A.endPass (A.stateFrom (A.passes (concatStreams u x) passIdx) (concatStreams u x)) =
          A.stateFrom (A.passes (concatStreams u x) (passIdx + 1)) (prefixStreams u x (k - k)) := by
        rw [Nat.sub_self, prefixStreams_zero, Algorithm.stateFrom_nil, A.passes_succ]
        rfl
      rw [h1]
      have h2 := ihP k (passIdx + 1) (by omega) le_rfl
      rw [show passIdx + 1 + remPass + 1 = passIdx + (remPass + 1) + 1 by omega] at h2
      exact h2
    | succ remPl ih =>
      intro passIdx hpass hrem
      have hlt : k - (remPl + 1) < k := by omega
      simp only [simPlayers, dite_eq_left hlt, BlackboardProtocol.run_sendBits]
      rw [← A.stateFrom_append, ← prefixStreams_succ u x hlt]
      have hsub_eq : k - (remPl + 1) + 1 = k - remPl := by omega
      rw [hsub_eq]
      have hreach : A.stateFrom (A.passes (concatStreams u x) passIdx)
          (prefixStreams u x (k - remPl)) ∈ A.reachable p m_s :=
        A.stateFrom_mem_reachable hlen (by omega) (prefixStreams_prefix u x (k - remPl))
      rw [A.decode_enc henc hreach]
      exact ih passIdx hpass (by omega)

/-- **Randomized-Encoder Multi-Pass Streaming Simulation**: any `p`-pass `b`-bit randomized
streaming algorithm that solves `DISJ(m, k)` via a publicly sampled stream encoder
`u : ω → Fin k → _ → List α` drawn from `ν : PMF ω` with total joint error at most `1 / 256`
satisfies `m ≤ 100 * k * (p * k * b)`. -/
theorem multipass_disj_space_lower_bound_random {ω σ α β : Type*} {k m p m_s b : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (ν : PMF ω) (μ : MultiPass.Randomized σ α β) (hsp : μ.SpaceLE p m_s b)
    (u : ω → Fin k → (Fin m → Bool) → List α)
    (hlen : ∀ r ∈ ν.support, ∀ x, DisjNO x ∨ DisjYES x → (concatStreams (u r) x).length ≤ m_s)
    (dec : β → Bool)
    (hno : ∀ x, DisjNO x →
      ((ν.bind fun r => μ.map fun A => dec (A.run p (concatStreams (u r) x))).toOuterMeasure
        {b | b ≠ false}).toReal ≤ 1 / 256)
    (hyes : ∀ x, DisjYES x →
      ((ν.bind fun r => μ.map fun A => dec (A.run p (concatStreams (u r) x))).toOuterMeasure
        {b | b ≠ true}).toReal ≤ 1 / 256) :
    (m : ℝ) ≤ 100 * (k : ℝ) * ((p * k * b : ℕ) : ℝ) := by
  classical
  let toBB (r : ω) (A : MultiPass σ α β) : BlackboardProtocol k (Fin m → Bool) Bool :=
    if h : A.SpaceLE p m_s b then
      simPlayers A p m_s b (Classical.choose h) (u r) dec (p - 1) k A.init
    else .output false
  let ρ : PMF (BlackboardProtocol k (Fin m → Bool) Bool) := ν.bind fun r => μ.map (toBB r)
  have hdepth : ∀ π ∈ ρ.support, π.depth ≤ p * k * b := by
    intro π hπ
    rw [PMF.mem_support_bind_iff] at hπ
    obtain ⟨r, _, hπr⟩ := hπ
    rw [PMF.mem_support_map_iff] at hπr
    obtain ⟨A, hA, rfl⟩ := hπr
    have hspA : A.SpaceLE p m_s b := hsp A hA
    simp only [toBB, dite_eq_left hspA]
    refine (depth_simPlayers_le A p m_s b _ (u r) dec (p - 1) k A.init).trans_eq ?_
    have : (p - 1) * k + k = p * k := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.succ_mul]
    rw [this]
  have hrun_eq (r : ω) (hr : r ∈ ν.support) (A : MultiPass σ α β) (hA : A ∈ μ.support)
      (x : Fin k → Fin m → Bool) (hprom : DisjNO x ∨ DisjYES x) :
      (toBB r A).run x = dec (A.run p (concatStreams (u r) x)) := by
    have hspA : A.SpaceLE p m_s b := hsp A hA
    simp only [toBB, dite_eq_left hspA]
    have hinit : A.init =
        A.stateFrom (A.passes (concatStreams (u r) x) 0) (prefixStreams (u r) x (k - k)) := by
      simp [prefixStreams_zero]
    rw [hinit]
    have hrun := run_simPlayers A (Classical.choose_spec hspA) (u r) dec (hlen r hr x hprom)
      (p - 1) k 0 (by omega) le_rfl
    rw [show 0 + (p - 1) + 1 = p by omega] at hrun
    exact hrun
  have hmap_eq (x : Fin k → Fin m → Bool) (hprom : DisjNO x ∨ DisjYES x) :
      ρ.map (fun π => π.run x) =
        ν.bind fun r => μ.map fun A => dec (A.run p (concatStreams (u r) x)) := by
    simp only [ρ, PMF.map_bind, PMF.map_comp]
    ext y
    simp only [PMF.bind_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ ν.support
    · congr 1
      simp only [PMF.map_apply]
      refine tsum_congr fun A => ?_
      by_cases hA : A ∈ μ.support
      · simp only [Function.comp_apply, hrun_eq r hr A hA x hprom]
        by_cases hy : y = dec (A.run p (concatStreams (u r) x)) <;> simp [hy]
      · have hz : μ A = 0 := by simpa [PMF.mem_support_iff] using hA
        simp [hz]
    · have hz : ν r = 0 := by simpa [PMF.mem_support_iff] using hr
      simp [hz]
  refine disj_blackboard_lower_bound hm hk ρ hdepth ?_ ?_
  · intro x hN
    have heq : ρ.toOuterMeasure {π | π.run x ≠ false} =
        (ρ.map (fun π => π.run x)).toOuterMeasure {b | b ≠ false} := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [heq, hmap_eq x (Or.inl hN)]
    exact hno x hN
  · intro x hY
    have heq : ρ.toOuterMeasure {π | π.run x ≠ true} =
        (ρ.map (fun π => π.run x)).toOuterMeasure {b | b ≠ true} := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [heq, hmap_eq x (Or.inr hY)]
    exact hyes x hY

/-- **Multi-Pass Streaming Space Lower Bound via `DISJ(m, k)`**: deterministic-encoder
specialization of `multipass_disj_space_lower_bound_random`. -/
theorem multipass_disj_space_lower_bound {σ α β : Type*} {k m p m_s b : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (μ : MultiPass.Randomized σ α β) (hsp : μ.SpaceLE p m_s b)
    (u : Fin k → (Fin m → Bool) → List α)
    (hlen : ∀ x, DisjNO x ∨ DisjYES x → (concatStreams u x).length ≤ m_s)
    (dec : β → Bool)
    (hno : ∀ x, DisjNO x →
      (μ.toOuterMeasure {A | dec (A.run p (concatStreams u x)) ≠ false}).toReal ≤ 1 / 256)
    (hyes : ∀ x, DisjYES x →
      (μ.toOuterMeasure {A | dec (A.run p (concatStreams u x)) ≠ true}).toReal ≤ 1 / 256) :
    (m : ℝ) ≤ 100 * (k : ℝ) * ((p * k * b : ℕ) : ℝ) := by
  refine multipass_disj_space_lower_bound_random hm hk hp (PMF.pure ()) μ hsp (fun _ => u)
    (fun _ _ x hx => hlen x hx) dec ?_ ?_
  · intro x hN
    rw [PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    exact hno x hN
  · intro x hY
    rw [PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    exact hyes x hY

end BlackboardDisj

end Papers.arxiv_2102_08476

end
