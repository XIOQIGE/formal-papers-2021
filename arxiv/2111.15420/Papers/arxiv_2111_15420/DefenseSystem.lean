module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nondeterministic Defense Systems (`main.tex:500-604`)

This module formalizes nondeterministic defense systems (NDS) from Section 3 (`main.tex:500-604`)
of Vesa Halava, *Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
(`arXiv:2111.15420`), originally due to Lisovik (1991):

- General real-valued nondeterministic defense systems (`RealDefenseSystem`) over `ℤ` with `s`
  lines and attacking alphabet `{0, 1}`, integer configuration encoding `i * s + (j - 1)`, Markov
  configuration probabilities `p_w(k)`, critical words, unreliability, and reliability.
- Finitely presented rational defense systems (`DefenseSystem`) with `Primcodable` encoding,
  embedding `toReal : DefenseSystem → RealDefenseSystem`, and positive-probability support
  `supportTriples` (`D_a` in Section 4).
- Concrete non-vacuity witnesses (`trivialReliableNDS` and `shiftFalseNDS`).

## Main definitions

- `Papers.arxiv_2111_15420.Shift`: node shift `z ∈ {-1, 0, 1}`.
- `Papers.arxiv_2111_15420.RealDefenseSystem`: general real-valued NDS with Markov
  probabilities `configProb` (`p_w(k)`), `IsCritical`, `IsUnreliable`, and `IsReliable`.
- `Papers.arxiv_2111_15420.DefenseRule`, `Papers.arxiv_2111_15420.DefenseSystem`: finitely
  presented rational NDS with `Primcodable` encoding and `supportTriples`.

## Main results

- `Papers.arxiv_2111_15420.RealDefenseSystem.distAfter_sum_one`: total probability after any
  attacking word `w` equals `1`.
- `Papers.arxiv_2111_15420.RealDefenseSystem.configProb_pos_iff_exists_path`: `p_w(i*s + j) > 0`
  iff there is a positive-probability path from `(0, 0)` to `(i, j)`.
- `Papers.arxiv_2111_15420.RealDefenseSystem.isCritical_iff_no_path`: criticality via absence of
  paths ending at node `0`.
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### Shifts `z ∈ {-1, 0, 1}` -/

/-- Node shift `z ∈ {-1, 0, 1}` in a defense system transition (`main.tex:523`). -/
inductive Shift where
  /-- Move to node `i - 1` (`z = -1`). -/
  | left
  /-- Stay at node `i` (`z = 0`). -/
  | stay
  /-- Move to node `i + 1` (`z = 1`). -/
  | right
  deriving DecidableEq

namespace Shift

/-- Integer value `z ∈ {-1, 0, 1}` of a `Shift`. -/
def toInt : Shift → ℤ
  | left => -1
  | stay => 0
  | right => 1

/-- Shifted natural index `z + 1 ∈ {0, 1, 2}`. -/
def toNat : Shift → ℕ
  | left => 0
  | stay => 1
  | right => 2

/-- `left.toInt = -1`. -/
@[simp]
theorem toInt_left : left.toInt = -1 := by rfl

/-- `stay.toInt = 0`. -/
@[simp]
theorem toInt_stay : stay.toInt = 0 := by rfl

/-- `right.toInt = 1`. -/
@[simp]
theorem toInt_right : right.toInt = 1 := by rfl

/-- `left.toNat = 0`. -/
@[simp]
theorem toNat_left : left.toNat = 0 := by rfl

/-- `stay.toNat = 1`. -/
@[simp]
theorem toNat_stay : stay.toNat = 1 := by rfl

/-- `right.toNat = 2`. -/
@[simp]
theorem toNat_right : right.toNat = 2 := by rfl

/-- Relation `(z.toNat : ℤ) = z.toInt + 1`. -/
theorem coe_toNat (z : Shift) : (z.toNat : ℤ) = z.toInt + 1 := by
  cases z <;> decide

/-- `toInt` is injective. -/
theorem toInt_injective : Function.Injective toInt := by
  intro a b h
  cases a <;> cases b <;> simp at h <;> rfl

/-- Equivalence between `Shift` and `Fin 3`. -/
def equivFin3 : Shift ≃ Fin 3 where
  toFun
    | left => ⟨0, by decide⟩
    | stay => ⟨1, by decide⟩
    | right => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => left
    | ⟨1, _⟩ => stay
    | ⟨2, _⟩ => right
  left_inv z := by cases z <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Shift :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

instance : Primcodable Shift :=
  Primcodable.ofEquiv (Fin 3) equivFin3

/-- All three shifts listed explicitly. -/
def all : List Shift :=
  [left, stay, right]

/-- Every shift belongs to `Shift.all`. -/
theorem mem_all (z : Shift) : z ∈ all := by
  cases z <;> simp [all]

/-- Sum over `Shift` expands to the sum over `left`, `stay`, `right`. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Shift → M) :
    ∑ z : Shift, f z = f left + f stay + f right := by
  have huniv : (Finset.univ : Finset Shift) = {left, stay, right} := by
    ext z; cases z <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

end Shift

/-! ### General real-valued Nondeterministic Defense Systems (`main.tex:506-604`) -/

/-- A nondeterministic defense system (NDS) over `ℤ` with `numLines` lines (`1 .. s`, indexed by
`Fin numLines`) and attacking alphabet `{0, 1}` (`Bool`) (`main.tex:506-535`). -/
@[ext]
structure RealDefenseSystem where
  /-- Number of defense lines `s ≥ 1`. -/
  numLines : ℕ
  /-- Positivity of `s`. -/
  numLines_pos : 0 < numLines
  /-- Transition probabilities `p_{a, k, j}^z` from line `k` to line `j` with shift `z` on
  attacking symbol `a`. -/
  prob : Bool → Fin numLines → Fin numLines → Shift → ℝ
  /-- All transition probabilities are nonnegative. -/
  prob_nonneg : ∀ a k j z, 0 ≤ prob a k j z
  /-- Probabilities out of each `(a, k)` sum to `1` (`main.tex:529`). -/
  prob_sum_one : ∀ a k, ∑ j : Fin numLines, ∑ z : Shift, prob a k j z = 1

namespace RealDefenseSystem

/-- Configuration integer `i * s + j` encoding node `i ∈ ℤ` defended by line `j + 1`
(`main.tex:587-588`). -/
def encodeCfg (s : ℕ) (i : ℤ) (j : Fin s) : ℤ :=
  i * (s : ℤ) + (j.val : ℤ)

/-- `encodeCfg s` is injective for `0 < s`. -/
theorem encodeCfg_injective {s : ℕ} {i₁ i₂ : ℤ} {j₁ j₂ : Fin s}
    (h : encodeCfg s i₁ j₁ = encodeCfg s i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [encodeCfg] at h
  have hj1 : (j₁.val : ℤ) < s := Nat.cast_lt.mpr j₁.isLt
  have hj2 : (j₂.val : ℤ) < s := Nat.cast_lt.mpr j₂.isLt
  have hs : 0 < (s : ℤ) := by omega
  have hq : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (i₁ + 1) * (s : ℤ) ≤ i₂ * (s : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (le_of_lt hs)
      rw [Int.add_mul, one_mul] at hle; omega
    · have hle : (i₂ + 1) * (s : ℤ) ≤ i₁ * (s : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (le_of_lt hs)
      rw [Int.add_mul, one_mul] at hle; omega
  subst hq
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Initial probability distribution: probability `1` at node `0`, line `0` (`main.tex:589-590`). -/
noncomputable def initDist (V : RealDefenseSystem) (i : ℤ) (j : Fin V.numLines) : ℝ :=
  if i = 0 ∧ j.val = 0 then 1 else 0

/-- One-step Markov pushforward on attacking symbol `a`. -/
noncomputable def stepDist (V : RealDefenseSystem) (μ : ℤ → Fin V.numLines → ℝ) (a : Bool)
    (i : ℤ) (j : Fin V.numLines) : ℝ :=
  ∑ k : Fin V.numLines, ∑ z : Shift, μ (i - z.toInt) k * V.prob a k j z

/-- Joint distribution over `(node, line)` after attacking word `w`. -/
noncomputable def distAfter (V : RealDefenseSystem) (w : List Bool) :
    ℤ → Fin V.numLines → ℝ :=
  w.foldl (stepDist V) (initDist V)

/-- Configuration probability `p_w(cfg)` that `V` is in integer configuration `cfg ∈ ℤ` after
attacking word `w` (`main.tex:592-594`). -/
noncomputable def configProb (V : RealDefenseSystem) (w : List Bool) (cfg : ℤ) : ℝ :=
  let s : ℤ := (V.numLines : ℤ)
  have hs : 0 < s := Int.natCast_pos.mpr V.numLines_pos
  have hmod_nonneg : 0 ≤ cfg % s := Int.emod_nonneg cfg (ne_of_gt hs)
  have hmod_lt : (cfg % s).toNat < V.numLines := by
    have hlt : cfg % s < s := Int.emod_lt_of_pos cfg hs
    omega
  V.distAfter w (cfg / s) ⟨(cfg % s).toNat, hmod_lt⟩

/-- `configProb V w (encodeCfg V.numLines i j)` equals `distAfter V w i j`. -/
theorem configProb_encodeCfg (V : RealDefenseSystem) (w : List Bool) (i : ℤ)
    (j : Fin V.numLines) :
    V.configProb w (encodeCfg V.numLines i j) = V.distAfter w i j := by
  simp only [configProb, encodeCfg]
  have hs : (0 : ℤ) < V.numLines := Int.natCast_pos.mpr V.numLines_pos
  have hjlt : (j.val : ℤ) < V.numLines := Nat.cast_lt.mpr j.isLt
  have hdiv : (i * (V.numLines : ℤ) + (j.val : ℤ)) / (V.numLines : ℤ) = i := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hs),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hjlt, zero_add]
  have hmod : (i * (V.numLines : ℤ) + (j.val : ℤ)) % (V.numLines : ℤ) = (j.val : ℤ) := by
    rw [Int.add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hjlt]
  congr 1
  ext
  simp [hmod]

/-- On node `0`, `configProb V w j = distAfter V w 0 j`. -/
theorem configProb_nodeZero (V : RealDefenseSystem) (w : List Bool) (j : Fin V.numLines) :
    V.configProb w (j.val : ℤ) = V.distAfter w 0 j := by
  have h : (j.val : ℤ) = encodeCfg V.numLines 0 j := by simp [encodeCfg]
  rw [h, configProb_encodeCfg]

/-- `distAfter` at the empty word is `initDist`. -/
@[simp]
theorem distAfter_nil (V : RealDefenseSystem) : V.distAfter [] = V.initDist := by rfl

/-- `distAfter` on `w ++ [a]` is one Markov step from `distAfter V w`. -/
theorem distAfter_append_singleton (V : RealDefenseSystem) (w : List Bool) (a : Bool) :
    V.distAfter (w ++ [a]) = V.stepDist (V.distAfter w) a := by
  simp [distAfter]

/-- Every probability in `distAfter` is nonnegative. -/
theorem distAfter_nonneg (V : RealDefenseSystem) (w : List Bool) (i : ℤ) (j : Fin V.numLines) :
    0 ≤ V.distAfter w i j := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [distAfter_nil, initDist]
    split_ifs <;> norm_num
  | append_singleton w a ih =>
    rw [distAfter_append_singleton, stepDist]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (ih _ _) (V.prob_nonneg a k j z)

/-- Every configuration probability `p_w(cfg)` is nonnegative. -/
theorem configProb_nonneg (V : RealDefenseSystem) (w : List Bool) (cfg : ℤ) :
    0 ≤ V.configProb w cfg :=
  V.distAfter_nonneg w _ _

/-- `distAfter V w i j = 0` outside `[-|w|, |w|]`. -/
theorem distAfter_eq_zero_of_lt (V : RealDefenseSystem) (w : List Bool) (i : ℤ)
    (j : Fin V.numLines) (h : i < -(w.length : ℤ) ∨ (w.length : ℤ) < i) :
    V.distAfter w i j = 0 := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, neg_zero] at h
    have hi : i ≠ 0 := by omega
    simp [distAfter_nil, initDist, hi]
  | append_singleton w a ih =>
    rw [distAfter_append_singleton, stepDist]
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro z _
    have hlen : ((w ++ [a]).length : ℤ) = (w.length : ℤ) + 1 := by simp
    have hz : -1 ≤ z.toInt ∧ z.toInt ≤ 1 := by cases z <;> decide
    have hprev : i - z.toInt < -(w.length : ℤ) ∨ (w.length : ℤ) < i - z.toInt := by omega
    rw [ih _ k hprev, zero_mul]

/-- The probabilities after `w` sum to `1` over all reachable nodes `i ∈ [-|w|, |w|]` and lines. -/
theorem distAfter_sum_one (V : RealDefenseSystem) (w : List Bool) :
    ∑ i ∈ Finset.Icc (-(w.length : ℤ)) (w.length : ℤ),
      ∑ j : Fin V.numLines, V.distAfter w i j = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      distAfter_nil, initDist, true_and]
    rw [Finset.sum_eq_single ⟨0, V.numLines_pos⟩]
    · simp
    · intro j _ hne
      have : j.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  | append_singleton w a ih =>
    have hlen : ((w ++ [a]).length : ℤ) = (w.length : ℤ) + 1 := by simp
    simp only [distAfter_append_singleton, stepDist]
    calc
      ∑ i ∈ Finset.Icc (-((w ++ [a]).length : ℤ)) ((w ++ [a]).length : ℤ),
          ∑ j : Fin V.numLines, ∑ k : Fin V.numLines, ∑ z : Shift,
            V.distAfter w (i - z.toInt) k * V.prob a k j z
        = ∑ k : Fin V.numLines, ∑ j : Fin V.numLines, ∑ z : Shift,
            (∑ i ∈ Finset.Icc (-((w ++ [a]).length : ℤ)) ((w ++ [a]).length : ℤ),
              V.distAfter w (i - z.toInt) k) * V.prob a k j z := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          rw [Finset.sum_mul]
      _ = ∑ k : Fin V.numLines, ∑ j : Fin V.numLines, ∑ z : Shift,
            (∑ i' ∈ Finset.Icc (-(w.length : ℤ)) (w.length : ℤ),
              V.distAfter w i' k) * V.prob a k j z := by
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro z _
          congr 1
          have hsub : Finset.Icc (-(w.length : ℤ)) (w.length : ℤ) ⊆
              (Finset.Icc (-((w ++ [a]).length : ℤ)) ((w ++ [a]).length : ℤ)).image
                (fun i => i - z.toInt) := by
            intro i' hi'
            simp only [Finset.mem_Icc, Finset.mem_image] at hi' ⊢
            have hz : -1 ≤ z.toInt ∧ z.toInt ≤ 1 := by cases z <;> decide
            exact ⟨i' + z.toInt, ⟨by omega, by omega⟩, by omega⟩
          rw [← Finset.sum_image (f := fun x => V.distAfter w x k)
            (g := fun i => i - z.toInt) (fun x _ y _ hxy => sub_left_inj.mp hxy)]
          symm
          apply Finset.sum_subset hsub
          intro x _ hx
          simp only [Finset.mem_Icc, not_and_or, not_le] at hx
          exact V.distAfter_eq_zero_of_lt w x k hx
      _ = ∑ k : Fin V.numLines,
            (∑ i' ∈ Finset.Icc (-(w.length : ℤ)) (w.length : ℤ), V.distAfter w i' k) *
              (∑ j : Fin V.numLines, ∑ z : Shift, V.prob a k j z) := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
      _ = 1 := by
          simp_rw [V.prob_sum_one a, mul_one]
          rw [Finset.sum_comm]
          exact ih

/-- A positive-probability path in `V` from `(i₁, k₁)` to `(i₂, k₂)` along attacking word `w`. -/
inductive Path (V : RealDefenseSystem) :
    ℤ → Fin V.numLines → List Bool → ℤ → Fin V.numLines → Prop where
  | nil (i : ℤ) (k : Fin V.numLines) : Path V i k [] i k
  | cons {i₁ i₂ : ℤ} {k₁ k₂ k₃ : Fin V.numLines} {a : Bool} {z : Shift} {w : List Bool} :
      0 < V.prob a k₁ k₂ z →
      Path V (i₁ + z.toInt) k₂ w i₂ k₃ →
      Path V i₁ k₁ (a :: w) i₂ k₃

/-- Concatenation of two positive-probability paths. -/
theorem Path.append {V : RealDefenseSystem} {i₁ i₂ i₃ : ℤ} {k₁ k₂ k₃ : Fin V.numLines}
    {w₁ w₂ : List Bool} (h₁ : V.Path i₁ k₁ w₁ i₂ k₂) (h₂ : V.Path i₂ k₂ w₂ i₃ k₃) :
    V.Path i₁ k₁ (w₁ ++ w₂) i₃ k₃ := by
  induction h₁ with
  | nil _ _ => exact h₂
  | cons hp _ ih => exact Path.cons hp (ih h₂)

/-- Appending one positive-probability step to the end of a path. -/
theorem Path.snoc {V : RealDefenseSystem} {i₁ i₂ : ℤ} {k₁ k₂ k₃ : Fin V.numLines}
    {w : List Bool} {a : Bool} {z : Shift}
    (h : V.Path i₁ k₁ w i₂ k₂) (hp : 0 < V.prob a k₂ k₃ z) :
    V.Path i₁ k₁ (w ++ [a]) (i₂ + z.toInt) k₃ :=
  h.append (Path.cons hp (Path.nil _ _))

/-- Splitting a path along `w₁ ++ w₂`. -/
theorem Path.split {V : RealDefenseSystem} {i₁ i₃ : ℤ} {k₁ k₃ : Fin V.numLines}
    {w₁ w₂ : List Bool} (h : V.Path i₁ k₁ (w₁ ++ w₂) i₃ k₃) :
    ∃ (i₂ : ℤ) (k₂ : Fin V.numLines), V.Path i₁ k₁ w₁ i₂ k₂ ∧ V.Path i₂ k₂ w₂ i₃ k₃ := by
  induction w₁ generalizing i₁ k₁ with
  | nil => exact ⟨i₁, k₁, Path.nil i₁ k₁, h⟩
  | cons a w₁ ih =>
    cases h with
    | cons hp hrest =>
      rcases ih hrest with ⟨i₂, k₂, h₁, h₂⟩
      exact ⟨i₂, k₂, Path.cons hp h₁, h₂⟩

/-- Shifting the starting and ending nodes of a path by the same integer `d`. -/
theorem Path.shiftNode {V : RealDefenseSystem} {i₁ i₂ : ℤ} {k₁ k₂ : Fin V.numLines}
    {w : List Bool} (d : ℤ) (h : V.Path i₁ k₁ w i₂ k₂) :
    V.Path (i₁ + d) k₁ w (i₂ + d) k₂ := by
  induction h with
  | nil i k => exact Path.nil (i + d) k
  | @cons i₁' _ _ _ _ _ z _ hp _ ih =>
    have hadd : i₁' + d + z.toInt = (i₁' + z.toInt) + d := by omega
    rw [← hadd] at ih
    exact Path.cons hp ih

/-- Positivity of `distAfter V w i j` is equivalent to the existence of a positive-probability
path from initial configuration `(0, 0)` to `(i, j)` on `w`. -/
theorem distAfter_pos_iff_exists_path (V : RealDefenseSystem) (w : List Bool) (i : ℤ)
    (j : Fin V.numLines) :
    0 < V.distAfter w i j ↔ V.Path 0 ⟨0, V.numLines_pos⟩ w i j := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [distAfter_nil, initDist]
    constructor
    · intro h
      split_ifs at h with h0
      · obtain ⟨rfl, hj0⟩ := h0
        have hj : j = ⟨0, V.numLines_pos⟩ := Fin.ext hj0
        subst hj
        exact Path.nil 0 ⟨0, V.numLines_pos⟩
      · linarith
    · intro h
      cases h
      simp
  | append_singleton w a ih =>
    rw [distAfter_append_singleton, stepDist]
    have hterm_nonneg : ∀ k : Fin V.numLines, ∀ z : Shift,
        0 ≤ V.distAfter w (i - z.toInt) k * V.prob a k j z :=
      fun k z => mul_nonneg (V.distAfter_nonneg w _ k) (V.prob_nonneg a k j z)
    constructor
    · intro hpos
      have hne : ∃ k : Fin V.numLines, 0 < ∑ z : Shift,
          V.distAfter w (i - z.toInt) k * V.prob a k j z := by
        by_contra hall
        push Not at hall
        have hle : ∑ k : Fin V.numLines, ∑ z : Shift,
            V.distAfter w (i - z.toInt) k * V.prob a k j z ≤ 0 :=
          Finset.sum_nonpos fun k _ => hall k
        linarith
      rcases hne with ⟨k, hkpos⟩
      have hzex : ∃ z : Shift, 0 < V.distAfter w (i - z.toInt) k * V.prob a k j z := by
        by_contra hall
        push Not at hall
        have hle : ∑ z : Shift, V.distAfter w (i - z.toInt) k * V.prob a k j z ≤ 0 :=
          Finset.sum_nonpos fun z _ => hall z
        linarith
      rcases hzex with ⟨z, hzpos⟩
      have hdpos : 0 < V.distAfter w (i - z.toInt) k := by
        by_contra hdle
        push Not at hdle
        have hd0 : V.distAfter w (i - z.toInt) k = 0 :=
          le_antisymm hdle (V.distAfter_nonneg w _ k)
        rw [hd0, zero_mul] at hzpos
        exact lt_irrefl 0 hzpos
      have hppos : 0 < V.prob a k j z := by
        by_contra hple
        push Not at hple
        have hp0 : V.prob a k j z = 0 := le_antisymm hple (V.prob_nonneg a k j z)
        rw [hp0, mul_zero] at hzpos
        exact lt_irrefl 0 hzpos
      have hpath := (ih (i - z.toInt) k).mp hdpos
      have hsnoc := hpath.snoc hppos
      rwa [sub_add_cancel] at hsnoc
    · intro hpath
      rcases hpath.split with ⟨i', k', hpre, hlast⟩
      cases hlast with
      | cons hp hnil =>
        cases hnil
        rename_i z
        have hi' : i' = i' + z.toInt - z.toInt := by omega
        have hdpos : 0 < V.distAfter w (i' + z.toInt - z.toInt) k' :=
          (ih _ k').mpr (by rwa [← hi'])
        have hprod : 0 < V.distAfter w (i' + z.toInt - z.toInt) k' * V.prob a k' j z :=
          mul_pos hdpos hp
        have h2 : ∑ z' : Shift, V.distAfter w (i' + z.toInt - z'.toInt) k' * V.prob a k' j z' ≤
            ∑ k : Fin V.numLines, ∑ z' : Shift,
              V.distAfter w (i' + z.toInt - z'.toInt) k * V.prob a k j z' :=
          Finset.single_le_sum (f := fun k : Fin V.numLines =>
            ∑ z' : Shift, V.distAfter w (i' + z.toInt - z'.toInt) k * V.prob a k j z')
            (fun k _ => Finset.sum_nonneg fun z' _ => hterm_nonneg k z') (Finset.mem_univ k')
        have hterm : V.distAfter w (i' + z.toInt - z.toInt) k' * V.prob a k' j z ≤
            ∑ z' : Shift, V.distAfter w (i' + z.toInt - z'.toInt) k' * V.prob a k' j z' :=
          Finset.single_le_sum (f := fun z' : Shift =>
            V.distAfter w (i' + z.toInt - z'.toInt) k' * V.prob a k' j z')
            (fun z' _ => hterm_nonneg k' z') (Finset.mem_univ z)
        linarith

/-- Positivity of `configProb V w (encodeCfg V.numLines i j)` iff a path exists. -/
theorem configProb_pos_iff_exists_path (V : RealDefenseSystem) (w : List Bool) (i : ℤ)
    (j : Fin V.numLines) :
    0 < V.configProb w (encodeCfg V.numLines i j) ↔ V.Path 0 ⟨0, V.numLines_pos⟩ w i j := by
  rw [configProb_encodeCfg, distAfter_pos_iff_exists_path]

/-- A word `w ∈ {0, 1}^*` is critical for `V` if `p_w(j) = 0` for all `0 ≤ j ≤ s - 1`
(`main.tex:597-601`). -/
def IsCritical (V : RealDefenseSystem) (w : List Bool) : Prop :=
  ∀ j : Fin V.numLines, V.configProb w (j.val : ℤ) = 0

/-- `V` is unreliable if it admits a critical word (`main.tex:597-601`). -/
def IsUnreliable (V : RealDefenseSystem) : Prop :=
  ∃ w : List Bool, V.IsCritical w

/-- `V` is reliable if it has no critical word (`main.tex:601-603`). -/
def IsReliable (V : RealDefenseSystem) : Prop :=
  ¬ V.IsUnreliable

/-- Characterization of criticality via absence of paths ending at node `0`. -/
theorem isCritical_iff_no_path (V : RealDefenseSystem) (w : List Bool) :
    V.IsCritical w ↔ ∀ j : Fin V.numLines, ¬ V.Path 0 ⟨0, V.numLines_pos⟩ w 0 j := by
  simp only [IsCritical, configProb_nodeZero, ← distAfter_pos_iff_exists_path]
  constructor
  · intro h j hpos
    rw [h j] at hpos
    exact lt_irrefl 0 hpos
  · intro h j
    have hle : V.distAfter w 0 j ≤ 0 := not_lt.mp (h j)
    exact le_antisymm hle (V.distAfter_nonneg w 0 j)

end RealDefenseSystem

/-! ### Finitely presented rational NDS (`DefenseSystem`, `Primcodable`) -/

/-- A single rational transition rule `(k, a, j, z, num / den)` of a defense system
(`main.tex:522-523`). -/
@[ext]
structure DefenseRule where
  /-- Source line index `k ∈ {0, ..., numLines - 1}`. -/
  src : ℕ
  /-- Attacking symbol `a ∈ {0, 1}`. -/
  sym : Bool
  /-- Target line index `j ∈ {0, ..., numLines - 1}`. -/
  dst : ℕ
  /-- Node shift `z ∈ {-1, 0, 1}`. -/
  shift : Shift
  /-- Numerator of transition probability `probNum / probDen`. -/
  probNum : ℕ
  /-- Positive denominator of transition probability `probNum / probDen`. -/
  probDen : ℕ
  deriving DecidableEq

namespace DefenseRule

/-- Tuple equivalence for primitive-recursive coding of `DefenseRule`. -/
def equivProd : DefenseRule ≃ ℕ × Bool × ℕ × Shift × ℕ × ℕ where
  toFun r := (r.src, r.sym, r.dst, r.shift, r.probNum, r.probDen)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable DefenseRule :=
  Primcodable.ofEquiv _ equivProd

/-- `DefenseRule.src` is primitive recursive. -/
theorem primrec_src : Primrec DefenseRule.src :=
  Primrec.fst.comp Primrec.of_equiv

/-- `DefenseRule.sym` is primitive recursive. -/
theorem primrec_sym : Primrec DefenseRule.sym :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

/-- `DefenseRule.dst` is primitive recursive. -/
theorem primrec_dst : Primrec DefenseRule.dst :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- `DefenseRule.shift` is primitive recursive. -/
theorem primrec_shift : Primrec DefenseRule.shift :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)))

/-- `DefenseRule.probNum` is primitive recursive. -/
theorem primrec_probNum : Primrec DefenseRule.probNum :=
  Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))))

/-- `DefenseRule.probDen` is primitive recursive. -/
theorem primrec_probDen : Primrec DefenseRule.probDen :=
  Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))))

/-- Constructing a `DefenseRule` from primitive-recursive fields is primitive recursive. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {fsrc fdst fn fd : ι → ℕ} {fsym : ι → Bool} {fsh : ι → Shift}
    (hsrc : Primrec fsrc) (hsym : Primrec fsym) (hdst : Primrec fdst) (hsh : Primrec fsh)
    (hn : Primrec fn) (hd : Primrec fd) :
    Primrec fun x => (⟨fsrc x, fsym x, fdst x, fsh x, fn x, fd x⟩ : DefenseRule) :=
  (Primrec.of_equiv_symm.comp
    (hsrc.pair (hsym.pair (hdst.pair (hsh.pair (hn.pair hd)))))).of_eq fun _ => rfl

end DefenseRule

/-- Exact unreduced rational sum of a list of fractions `(num, den)`. -/
def ratSumList (l : List (ℕ × ℕ)) : ℕ × ℕ :=
  l.foldl (fun acc p => (acc.1 * p.2 + p.1 * acc.2, acc.2 * p.2)) (0, 1)

private theorem ratSumList_foldl_spec :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ), 0 < acc.2 → (∀ p ∈ l, 0 < p.2) →
      let res := l.foldl (fun a p => (a.1 * p.2 + p.1 * a.2, a.2 * p.2)) acc
      0 < res.2 ∧
      (res.1 : ℝ) / (res.2 : ℝ) =
        (acc.1 : ℝ) / (acc.2 : ℝ) + (l.map fun p => (p.1 : ℝ) / (p.2 : ℝ)).sum
  | [], acc, hacc, _ => by simp [hacc]
  | p :: l, acc, hacc, hl => by
    have hp : 0 < p.2 := hl p List.mem_cons_self
    have hacc' : 0 < acc.2 * p.2 := Nat.mul_pos hacc hp
    have ih := ratSumList_foldl_spec l (acc.1 * p.2 + p.1 * acc.2, acc.2 * p.2) hacc'
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    refine ⟨ih.1, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih.2]
    have ha : (acc.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hacc)
    have hb : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
    push_cast
    field_simp [ha, hb]
    ring

/-- Correctness of `ratSumList`: for positive denominators, `num / den` equals the real sum. -/
theorem ratSumList_spec {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, 0 < p.2) :
    0 < (ratSumList l).2 ∧
    ((ratSumList l).1 : ℝ) / ((ratSumList l).2 : ℝ) =
      (l.map fun p => (p.1 : ℝ) / (p.2 : ℝ)).sum := by
  have h := ratSumList_foldl_spec l (0, 1) (by decide) hl
  simpa [ratSumList] using h

/-- `ratSumList` equals `1` iff the real sum of fractions equals `1`. -/
theorem ratSumList_eq_one_iff {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, 0 < p.2) :
    (ratSumList l).1 = (ratSumList l).2 ↔
      (l.map fun p => (p.1 : ℝ) / (p.2 : ℝ)).sum = 1 := by
  obtain ⟨hden, hval⟩ := ratSumList_spec hl
  have hdenR : ((ratSumList l).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden)
  rw [← hval, div_eq_one_iff_eq hdenR, Nat.cast_inj]

/-- Raw (unvalidated) finitely presented rational defense system. -/
@[ext]
structure DefenseSystemRaw where
  /-- Number of defense lines `s`. -/
  numLines : ℕ
  /-- List of rational transition rules. -/
  rules : List DefenseRule
  deriving DecidableEq

namespace DefenseSystemRaw

/-- Tuple equivalence for primitive-recursive coding of `DefenseSystemRaw`. -/
def equivProd : DefenseSystemRaw ≃ ℕ × List DefenseRule where
  toFun R := (R.numLines, R.rules)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable DefenseSystemRaw :=
  Primcodable.ofEquiv _ equivProd

/-- `DefenseSystemRaw.numLines` is primitive recursive. -/
theorem primrec_numLines : Primrec DefenseSystemRaw.numLines :=
  Primrec.fst.comp Primrec.of_equiv

/-- `DefenseSystemRaw.rules` is primitive recursive. -/
theorem primrec_rules : Primrec DefenseSystemRaw.rules :=
  Primrec.snd.comp Primrec.of_equiv

/-- Constructing a `DefenseSystemRaw` is primitive recursive. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {fn : ι → ℕ} {fr : ι → List DefenseRule} (hn : Primrec fn) (hr : Primrec fr) :
    Primrec fun x => (⟨fn x, fr x⟩ : DefenseSystemRaw) :=
  (Primrec.of_equiv_symm.comp (hn.pair hr)).of_eq fun _ => rfl

/-- Rules outgoing from `(a, k)`. -/
def rulesFor (R : DefenseSystemRaw) (a : Bool) (k : ℕ) : List DefenseRule :=
  R.rules.filter fun r => r.sym == a && r.src == k

/-- `R.rulesFor a k` equals filtering `R.rules` on `sym = a` and `src = k`. -/
theorem rulesFor_eq_filter (R : DefenseSystemRaw) (a : Bool) (k : ℕ) :
    R.rulesFor a k = R.rules.filter fun r => r.sym == a && r.src == k := by
  rfl

/-- Validity of a raw rational defense system: `s > 0`, well-typed rules with positive denominators,
and transition probabilities summing to `1` for every `(a, k)`. -/
def IsValid (R : DefenseSystemRaw) : Prop :=
  0 < R.numLines ∧
  (∀ r ∈ R.rules, r.src < R.numLines ∧ r.dst < R.numLines ∧ 0 < r.probDen) ∧
  (∀ a : Bool, ∀ k ∈ List.range R.numLines,
    let s := ratSumList ((R.rulesFor a k).map fun r => (r.probNum, r.probDen))
    s.1 = s.2)

/-- Equivalence characterizing `DefenseSystemRaw.IsValid`. -/
theorem isValid_iff (R : DefenseSystemRaw) :
    R.IsValid ↔
      0 < R.numLines ∧
      (∀ r ∈ R.rules, r.src < R.numLines ∧ r.dst < R.numLines ∧ 0 < r.probDen) ∧
      (∀ a : Bool, ∀ k ∈ List.range R.numLines,
        let s := ratSumList ((R.rulesFor a k).map fun r => (r.probNum, r.probDen))
        s.1 = s.2) :=
  Iff.rfl

instance : DecidablePred IsValid := fun R =>
  decidable_of_iff _ (isValid_iff R).symm

/-- `DefenseSystemRaw.IsValid` is primitive recursive. -/
theorem primrecPred_isValid : PrimrecPred IsValid := by
  have hpos : PrimrecPred fun R : DefenseSystemRaw => 0 < R.numLines :=
    Primrec.nat_lt.comp (Primrec.const 0) primrec_numLines
  have hr : PrimrecRel fun (r : DefenseRule) (R : DefenseSystemRaw) =>
      r.src < R.numLines ∧ r.dst < R.numLines ∧ 0 < r.probDen :=
    (Primrec.nat_lt.comp (DefenseRule.primrec_src.comp Primrec.fst)
        (primrec_numLines.comp Primrec.snd)).and
      ((Primrec.nat_lt.comp (DefenseRule.primrec_dst.comp Primrec.fst)
          (primrec_numLines.comp Primrec.snd)).and
        (Primrec.nat_lt.comp (Primrec.const 0) (DefenseRule.primrec_probDen.comp Primrec.fst)))
  have hallR : PrimrecPred fun R : DefenseSystemRaw =>
      ∀ r ∈ R.rules, r.src < R.numLines ∧ r.dst < R.numLines ∧ 0 < r.probDen :=
    (PrimrecRel.forall_mem_list hr).comp primrec_rules Primrec.id
  have hratSum : Primrec ratSumList := by
    have hstep : Primrec fun x : List (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) =>
        (x.2.1.1 * x.2.2.2 + x.2.2.1 * x.2.1.2, x.2.1.2 * x.2.2.2) :=
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).pair
        (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact Primrec.list_foldl Primrec.id (Primrec.const (0, 1)) hstep.to₂
  have hfilt : Primrec fun p : (DefenseSystemRaw × Bool) × ℕ => p.1.1.rulesFor p.1.2 p.2 := by
    have hpred : PrimrecRel fun (r : DefenseRule) (p : (DefenseSystemRaw × Bool) × ℕ) =>
        r.sym = p.1.2 ∧ r.src = p.2 :=
      (Primrec.eq.comp (DefenseRule.primrec_sym.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).and
        (Primrec.eq.comp (DefenseRule.primrec_src.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd))
    exact ((PrimrecRel.listFilter hpred).comp
      (primrec_rules.comp (Primrec.fst.comp Primrec.fst)) Primrec.id).of_eq fun p => by
        simp only [rulesFor]
        apply List.filter_congr; intro r _
        cases h1 : (r.sym == p.1.2) <;> cases h2 : (r.src == p.2) <;> simp_all
  have hsumEq : PrimrecPred fun p : (DefenseSystemRaw × Bool) × ℕ =>
      let s := ratSumList ((p.1.1.rulesFor p.1.2 p.2).map fun r => (r.probNum, r.probDen))
      s.1 = s.2 := by
    have hmap : Primrec fun p : (DefenseSystemRaw × Bool) × ℕ =>
        (p.1.1.rulesFor p.1.2 p.2).map fun r => (r.probNum, r.probDen) :=
      Primrec.list_map hfilt
        ((DefenseRule.primrec_probNum.comp Primrec.snd).pair
          (DefenseRule.primrec_probDen.comp Primrec.snd)).to₂
    have hs := hratSum.comp hmap
    exact Primrec.eq.comp (Primrec.fst.comp hs) (Primrec.snd.comp hs)
  have hforA : ∀ a : Bool, PrimrecPred fun R : DefenseSystemRaw =>
      ∀ k ∈ List.range R.numLines,
        let s := ratSumList ((R.rulesFor a k).map fun r => (r.probNum, r.probDen))
        s.1 = s.2 := by
    intro a
    have hrel : PrimrecRel fun (k : ℕ) (R : DefenseSystemRaw) =>
        let s := ratSumList ((R.rulesFor a k).map fun r => (r.probNum, r.probDen))
        s.1 = s.2 :=
      hsumEq.comp ((Primrec.snd.pair (Primrec.const a)).pair Primrec.fst)
    exact (PrimrecRel.forall_mem_list hrel).comp (Primrec.list_range.comp primrec_numLines)
      Primrec.id
  exact (hpos.and (hallR.and ((hforA false).and (hforA true)))).of_eq fun R => by
    simp only [IsValid, Bool.forall_bool]

end DefenseSystemRaw

/-- A valid finitely presented rational nondeterministic defense system (`main.tex:506-535`). -/
@[ext]
structure DefenseSystem where
  /-- Underlying raw rational defense system. -/
  raw : DefenseSystemRaw
  /-- Validity witness (`s > 0`, well-typed rules, probabilities summing to `1`). -/
  valid : raw.IsValid

namespace DefenseSystem

/-- Equivalence with the subtype of valid raw defense systems. -/
def equivSubtype : DefenseSystem ≃ { R : DefenseSystemRaw // R.IsValid } where
  toFun V := ⟨V.raw, V.valid⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable DefenseSystem :=
  let _ : Primcodable { R : DefenseSystemRaw // R.IsValid } :=
    Primcodable.subtype DefenseSystemRaw.primrecPred_isValid
  Primcodable.ofEquiv _ equivSubtype

/-- Number of defense lines `s ≥ 1`. -/
def numLines (V : DefenseSystem) : ℕ :=
  V.raw.numLines

/-- `numLines` of `⟨R, h⟩`. -/
@[simp]
theorem numLines_mk (R : DefenseSystemRaw) (h : R.IsValid) :
    (⟨R, h⟩ : DefenseSystem).numLines = R.numLines := by rfl

/-- Positivity of `V.numLines`. -/
theorem numLines_pos (V : DefenseSystem) : 0 < V.numLines :=
  V.valid.1

/-- Transition rules of `V`. -/
def rules (V : DefenseSystem) : List DefenseRule :=
  V.raw.rules

/-- `rules` of `⟨R, h⟩`. -/
@[simp]
theorem rules_mk (R : DefenseSystemRaw) (h : R.IsValid) :
    (⟨R, h⟩ : DefenseSystem).rules = R.rules := by rfl

/-- Primitive recursiveness of constructing a `DefenseSystem`. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {f : ι → DefenseSystemRaw} (hf : Primrec f) (hv : ∀ x, (f x).IsValid) :
    Primrec fun x => (⟨f x, hv x⟩ : DefenseSystem) := by
  let _ : Primcodable { R : DefenseSystemRaw // R.IsValid } :=
    Primcodable.subtype DefenseSystemRaw.primrecPred_isValid
  exact (Primrec.of_equiv_symm (e := equivSubtype)).comp (Primrec.subtype_mk (h := hv) hf)

/-- `DefenseSystem.numLines` is primitive recursive. -/
theorem primrec_numLines : Primrec DefenseSystem.numLines := by
  let _ : Primcodable { R : DefenseSystemRaw // R.IsValid } :=
    Primcodable.subtype DefenseSystemRaw.primrecPred_isValid
  exact DefenseSystemRaw.primrec_numLines.comp (Primrec.subtype_val.comp Primrec.of_equiv)

/-- `DefenseSystem.rules` is primitive recursive. -/
theorem primrec_rules : Primrec DefenseSystem.rules := by
  let _ : Primcodable { R : DefenseSystemRaw // R.IsValid } :=
    Primcodable.subtype DefenseSystemRaw.primrecPred_isValid
  exact DefenseSystemRaw.primrec_rules.comp (Primrec.subtype_val.comp Primrec.of_equiv)

private theorem sum_filter_dst_shift (s : ℕ) (l : List DefenseRule)
    (hl : ∀ r ∈ l, r.dst < s) :
    ∑ j : Fin s, ∑ z : Shift,
      ((l.filter fun r => r.dst == j.val && r.shift == z).map
        fun r => (r.probNum : ℝ) / (r.probDen : ℝ)).sum =
      (l.map fun r => (r.probNum : ℝ) / (r.probDen : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr : r.dst < s := hl r List.mem_cons_self
    have ihl := ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hstep : ∀ j : Fin s, ∀ z : Shift,
        (((if (r.dst == j.val && r.shift == z) = true then
            r :: l.filter (fun r' => r'.dst == j.val && r'.shift == z)
          else l.filter (fun r' => r'.dst == j.val && r'.shift == z)).map
            fun r' => (r'.probNum : ℝ) / (r'.probDen : ℝ)).sum) =
        (if j = ⟨r.dst, hr⟩ ∧ z = r.shift then (r.probNum : ℝ) / (r.probDen : ℝ) else 0) +
        ((l.filter (fun r' => r'.dst == j.val && r'.shift == z)).map
          fun r' => (r'.probNum : ℝ) / (r'.probDen : ℝ)).sum := by
      intro j z
      by_cases h : j = ⟨r.dst, hr⟩ ∧ z = r.shift
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have hne : (r.dst == j.val && r.shift == z) = false := by
          cases h1 : (r.dst == j.val) <;> cases h2 : (r.shift == z) <;> simp_all [Fin.ext_iff]
        simp [hne, h]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [ihl]
    congr 1
    rw [Finset.sum_eq_single ⟨r.dst, hr⟩]
    · rw [Finset.sum_eq_single r.shift]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; apply Finset.sum_eq_zero; intro z _; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Underlying real-valued `RealDefenseSystem` of a rational `DefenseSystem`. -/
noncomputable def toReal (V : DefenseSystem) : RealDefenseSystem where
  numLines := V.numLines
  numLines_pos := V.numLines_pos
  prob a k j z :=
    (((V.raw.rulesFor a k.val).filter fun r => r.dst == j.val && r.shift == z).map
      fun r => (r.probNum : ℝ) / (r.probDen : ℝ)).sum
  prob_nonneg a k j z := by
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  prob_sum_one a k := by
    have hdst : ∀ r ∈ V.raw.rulesFor a k.val, r.dst < V.numLines := by
      intro r hr
      simp only [DefenseSystemRaw.rulesFor, List.mem_filter] at hr
      exact (V.valid.2.1 r hr.1).2.1
    rw [sum_filter_dst_shift V.numLines (V.raw.rulesFor a k.val) hdst]
    have hden : ∀ p ∈ (V.raw.rulesFor a k.val).map fun r => (r.probNum, r.probDen), 0 < p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
      simp only [DefenseSystemRaw.rulesFor, List.mem_filter] at hr
      exact (V.valid.2.1 r hr.1).2.2
    have heq := V.valid.2.2 a k.val (List.mem_range.mpr k.isLt)
    have h1 := (ratSumList_eq_one_iff hden).mp heq
    simpa [List.map_map, Function.comp_def] using h1

/-- `V.toReal.numLines = V.numLines`. -/
@[simp]
theorem toReal_numLines (V : DefenseSystem) : V.toReal.numLines = V.numLines := by rfl

/-- Positivity of a transition probability in `V.toReal` iff a positive-numerator rule exists. -/
theorem toReal_prob_pos_iff (V : DefenseSystem) (a : Bool) (k j : Fin V.toReal.numLines)
    (z : Shift) :
    0 < V.toReal.prob a k j z ↔
      ∃ r ∈ V.rules, r.sym = a ∧ r.src = k.val ∧ r.dst = j.val ∧ r.shift = z ∧ 0 < r.probNum := by
  dsimp only [toReal, DefenseSystemRaw.rulesFor, rules]
  have hnonneg : ∀ r ∈ (V.raw.rules.filter fun r => r.sym == a && r.src == k.val).filter
      (fun r => r.dst == j.val && r.shift == z), 0 ≤ (r.probNum : ℝ) / (r.probDen : ℝ) :=
    fun r _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum_pos : ∀ l : List DefenseRule,
      (∀ r ∈ l, 0 < r.probDen) →
      (0 < (l.map fun r => (r.probNum : ℝ) / (r.probDen : ℝ)).sum ↔
        ∃ r ∈ l, 0 < r.probNum) := by
    intro l hl
    induction l with
    | nil => simp
    | cons r l ih =>
      have hrden : 0 < (r.probDen : ℝ) := Nat.cast_pos.mpr (hl r List.mem_cons_self)
      have hrnn : 0 ≤ (r.probNum : ℝ) / (r.probDen : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hrden)
      have hlnn : 0 ≤ (l.map fun r' => (r'.probNum : ℝ) / (r'.probDen : ℝ)).sum :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨r', _, rfl⟩
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp]
      rw [← ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')]
      constructor
      · intro h
        by_cases hr0 : 0 < r.probNum
        · exact Or.inl hr0
        · have hrn : r.probNum = 0 := by omega
          rw [hrn] at h
          simp only [Nat.cast_zero, zero_div, zero_add] at h
          exact Or.inr h
      · rintro (hr0 | hlpos)
        · have : 0 < (r.probNum : ℝ) / (r.probDen : ℝ) := div_pos (Nat.cast_pos.mpr hr0) hrden
          linarith
        · linarith
  rw [hsum_pos]
  · simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨r, ⟨⟨hmem, hsym, hsrc⟩, hdst, hsh⟩, hpos⟩
      exact ⟨r, hmem, hsym, hsrc, hdst, hsh, hpos⟩
    · rintro ⟨r, hmem, hsym, hsrc, hdst, hsh, hpos⟩
      exact ⟨r, ⟨⟨hmem, hsym, hsrc⟩, hdst, hsh⟩, hpos⟩
  · intro r hr
    simp only [List.mem_filter] at hr
    exact (V.valid.2.1 r hr.1.1).2.2

/-- A rational NDS `V` is critical on `w` iff `V.toReal.IsCritical w`. -/
def IsCritical (V : DefenseSystem) (w : List Bool) : Prop :=
  V.toReal.IsCritical w

/-- Criticality of `V` equals criticality of `V.toReal`. -/
theorem isCritical_iff (V : DefenseSystem) (w : List Bool) :
    V.IsCritical w ↔ V.toReal.IsCritical w :=
  Iff.rfl

/-- A rational NDS `V` is unreliable iff `V.toReal.IsUnreliable`. -/
def IsUnreliable (V : DefenseSystem) : Prop :=
  V.toReal.IsUnreliable

/-- Unreliability of `V` equals existence of a critical word for `V`. -/
theorem isUnreliable_iff (V : DefenseSystem) :
    V.IsUnreliable ↔ ∃ w : List Bool, V.IsCritical w :=
  Iff.rfl

/-- A rational NDS `V` is reliable iff `V.toReal.IsReliable`. -/
def IsReliable (V : DefenseSystem) : Prop :=
  V.toReal.IsReliable

/-- `V.IsReliable ↔ ¬ V.IsUnreliable`. -/
theorem isReliable_iff_not_isUnreliable (V : DefenseSystem) :
    V.IsReliable ↔ ¬ V.IsUnreliable :=
  Iff.rfl

/-- Positive-probability support triples `(k, z, j)` for symbol `a`, matching `D_a` in
Section 4 (`main.tex:822`). -/
def supportTriples (V : DefenseSystem) (a : Bool) : List (ℕ × Shift × ℕ) :=
  (V.rules.filter fun r => r.sym == a && decide (0 < r.probNum)).map
    fun r => (r.src, r.shift, r.dst)

/-- Membership in `V.supportTriples a` characterizes positive transition probabilities. -/
theorem mem_supportTriples_iff (V : DefenseSystem) (a : Bool) (k j : Fin V.toReal.numLines)
    (z : Shift) :
    (k.val, z, j.val) ∈ V.supportTriples a ↔ 0 < V.toReal.prob a k j z := by
  rw [toReal_prob_pos_iff]
  simp only [supportTriples, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨r, ⟨hmem, hsym, hpos⟩, hsrc, hsh, hdst⟩
    exact ⟨r, hmem, hsym, hsrc, hdst, hsh, hpos⟩
  · rintro ⟨r, hmem, hsym, hsrc, hdst, hsh, hpos⟩
    exact ⟨r, ⟨hmem, hsym, hpos⟩, hsrc, hsh, hdst⟩

/-- Every triple `(k, z, j) ∈ V.supportTriples a` has valid line indices `k, j < V.numLines`. -/
theorem mem_supportTriples_lt {V : DefenseSystem} {a : Bool} {k j : ℕ} {z : Shift}
    (h : (k, z, j) ∈ V.supportTriples a) :
    k < V.numLines ∧ j < V.numLines := by
  simp only [supportTriples, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
  rcases h with ⟨r, ⟨hmem, -⟩, rfl, -, rfl⟩
  exact ⟨(V.valid.2.1 r hmem).1, (V.valid.2.1 r hmem).2.1⟩

/-- `DefenseSystem.supportTriples` is primitive recursive. -/
theorem primrec₂_supportTriples : Primrec₂ DefenseSystem.supportTriples := by
  have hpred : PrimrecRel fun (r : DefenseRule) (p : DefenseSystem × Bool) =>
      r.sym = p.2 ∧ 0 < r.probNum :=
    (Primrec.eq.comp (DefenseRule.primrec_sym.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)).and
      (Primrec.nat_lt.comp (Primrec.const 0) (DefenseRule.primrec_probNum.comp Primrec.fst))
  have hfilt : Primrec fun p : DefenseSystem × Bool =>
      p.1.rules.filter fun r => r.sym == p.2 && decide (0 < r.probNum) :=
    ((PrimrecRel.listFilter hpred).comp (primrec_rules.comp Primrec.fst) Primrec.id).of_eq
      fun p => by
        apply List.filter_congr; intro r _
        cases h1 : (r.sym == p.2) <;> cases h2 : decide (0 < r.probNum) <;> simp_all
  have hmap : Primrec fun x : (DefenseSystem × Bool) × DefenseRule =>
      (x.2.src, x.2.shift, x.2.dst) :=
    (DefenseRule.primrec_src.comp Primrec.snd).pair
      ((DefenseRule.primrec_shift.comp Primrec.snd).pair
        (DefenseRule.primrec_dst.comp Primrec.snd))
  exact (Primrec.list_map hfilt hmap.to₂).to₂

end DefenseSystem

/-! ### Non-vacuity witnesses: concrete reliable and unreliable NDS -/

/-- A 1-line defense system that always stays on node `0`: reliable witness. -/
def trivialReliableNDS : DefenseSystem :=
  ⟨⟨1, [⟨0, false, 0, Shift.stay, 1, 1⟩, ⟨0, true, 0, Shift.stay, 1, 1⟩]⟩, by
    rw [DefenseSystemRaw.isValid_iff]
    refine ⟨by decide, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide,
      fun a k hk => by
        simp only [List.mem_range] at hk
        have hk0 : k = 0 := by omega
        subst hk0; cases a <;> decide⟩⟩

/-- `trivialReliableNDS` is reliable (node `0` always has defense probability `1`). -/
theorem trivialReliableNDS_isReliable : trivialReliableNDS.IsReliable := by
  rintro ⟨w, hcrit⟩
  rw [RealDefenseSystem.isCritical_iff_no_path] at hcrit
  have hpath : ∀ u : List Bool,
      trivialReliableNDS.toReal.Path 0 ⟨0, trivialReliableNDS.toReal.numLines_pos⟩ u 0
        ⟨0, trivialReliableNDS.toReal.numLines_pos⟩ := by
    intro u
    induction u with
    | nil => exact RealDefenseSystem.Path.nil 0 _
    | cons a u ih =>
      have hp : 0 < trivialReliableNDS.toReal.prob a
          ⟨0, trivialReliableNDS.toReal.numLines_pos⟩
          ⟨0, trivialReliableNDS.toReal.numLines_pos⟩ Shift.stay := by
        rw [DefenseSystem.toReal_prob_pos_iff]
        cases a
        · exact ⟨⟨0, false, 0, Shift.stay, 1, 1⟩, by simp [trivialReliableNDS, DefenseSystem.rules],
            rfl, rfl, rfl, rfl, by decide⟩
        · exact ⟨⟨0, true, 0, Shift.stay, 1, 1⟩, by simp [trivialReliableNDS, DefenseSystem.rules],
            rfl, rfl, rfl, rfl, by decide⟩
      exact RealDefenseSystem.Path.cons hp (by simpa using ih)
  exact hcrit ⟨0, trivialReliableNDS.toReal.numLines_pos⟩ (hpath w)

/-- A 1-line defense system that shifts `+1` on `false` and stays on `true`: unreliable witness
(also used in Section 4 to demonstrate the set-image vs. pointwise equivalence distinction). -/
def shiftFalseNDS : DefenseSystem :=
  ⟨⟨1, [⟨0, false, 0, Shift.right, 1, 1⟩, ⟨0, true, 0, Shift.stay, 1, 1⟩]⟩, by
    rw [DefenseSystemRaw.isValid_iff]
    refine ⟨by decide, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide,
      fun a k hk => by
        simp only [List.mem_range] at hk
        have hk0 : k = 0 := by omega
        subst hk0; cases a <;> decide⟩⟩

/-- `shiftFalseNDS` has `1` defense line. -/
theorem shiftFalseNDS_numLines : shiftFalseNDS.numLines = 1 := by rfl

/-- Support triples of `shiftFalseNDS` on `false`. -/
theorem shiftFalseNDS_supportTriples_false :
    shiftFalseNDS.supportTriples false = [(0, Shift.right, 0)] := by rfl

/-- Support triples of `shiftFalseNDS` on `true`. -/
theorem shiftFalseNDS_supportTriples_true :
    shiftFalseNDS.supportTriples true = [(0, Shift.stay, 0)] := by rfl

/-- `shiftFalseNDS` is unreliable with critical word `[false]`. -/
theorem shiftFalseNDS_isCritical_false : shiftFalseNDS.IsCritical [false] := by
  rw [DefenseSystem.isCritical_iff, RealDefenseSystem.isCritical_iff_no_path]
  intro j hpath
  cases hpath with
  | cons hp hrest =>
    rename_i _ z
    generalize hi : (0 : ℤ) + z.toInt = i at hrest
    cases hrest
    rw [DefenseSystem.toReal_prob_pos_iff] at hp
    rcases hp with ⟨r, hr, hsym, -, -, hsh, -⟩
    simp only [shiftFalseNDS, DefenseSystem.rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · subst hsh; simp [Shift.toInt] at hi
    · simp at hsym

/-- `shiftFalseNDS` is unreliable. -/
theorem shiftFalseNDS_isUnreliable : shiftFalseNDS.IsUnreliable :=
  ⟨[false], shiftFalseNDS_isCritical_false⟩

end Papers.arxiv_2111_15420
