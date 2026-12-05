module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kumaraswamy, Srinivas Vivek,
   "Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE", arXiv:2111.05238,
   https://arxiv.org/abs/2111.05238, DOI: https://doi.org/10.1007/978-3-030-92518-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.StatisticalDistance
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2111_05238.Defs
public import Papers.arxiv_2111_05238.ProtocolCorrectness
import CslibFrontier.Probability.Uniform
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Analysis of the Modified TRACE Countermeasure and Refutation of Lemma 1

Formal analysis of the fresh-mask modification proposed in Section 3.1 of
Kumaraswamy and Vivek (`arXiv:2111.05238`, `main.tex:535–547`) and refutation of
Lemma 1 (`main.tex:541–543`).

In Section 3.1, the authors propose replacing the 24 shared `k₃`-bit masks
`a_{jh}` with `24 * m` fresh `k₃`-bit masks `a_{ijh}` so that Step 3 correctness
still holds (`step3_quadrant_test_fresh_iff`), and claim in Lemma 1 that this
modification provides information-theoretic security against any passive adversary
("similar to a one-time pad").

We formalize both sides of the mathematical picture:

1. **Refutation of Lemma 1 under TRACE's `k₃`-bit mask range**: Because every
   `EN_{ijh} = s (v_{ijh} α + a_{ijh}) mod p` shares the secret scalar `s ∈ Z_p*`
   while `a_{ijh} < A ≪ α` and `(M α + A)(M² α + A) < p` (which holds with wide
   margin for TRACE's recommended parameters `(512, 160, 75, 75)` and `M = 2²⁰ - 1`),
   cross-multiplying `(EN_{ij1}, EN_{ij5})` and `(EN_{ij2}, EN_{ij6})` eliminates
   `s` and recovers exact integer ratios modulo `α²`, making the ciphertext map
   deterministically injective on all positive-coordinate quadtrees. Distinct
   positive quadtrees therefore have disjoint ciphertext supports, maximal
   statistical distance `1`, and deterministic probability-1 recovery by an
   unbounded passive adversary — refuting both `PerfectlySecret` and
   `CiphertextIndist`.
2. **Sharp positive OTP counterpart**: If the fresh masks `a_{ijh}` are instead
   sampled uniformly over the entire field `ZMod p`, the resulting ciphertext
   distribution is uniform on `(Fin m → Fin 4 → MaskedVertex p)` and hence
   `PerfectlySecret` — but full-modulus masks violate Step 3's no-wraparound
   bound `r_{ij} α (x_V a_{ij4} + y_V a_{ij1} + a_{ij6}) < α²`.

## Main definitions

* `Papers.arxiv_2111_05238.PosQuadtree`: `m`-node quadtrees with integer
  coordinates in `[1, M]`.
* `Papers.arxiv_2111_05238.FreshSmallKey`, `modifiedTraceSmallMaskEnc`,
  `modifiedTraceSmallMaskScheme`: modified TRACE Step 1 with fresh `a_{ijh} < A`
  as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
* `Papers.arxiv_2111_05238.modifiedTraceFullModulusScheme`: full-modulus OTP
  variant with `a_{ijh} ~ Unif(ZMod p)`.

## Main results

* `Papers.arxiv_2111_05238.modifiedTrace_freshSmallMasks_injective`: exact
  deterministic injectivity of the modified TRACE ciphertext on positive quadtrees.
* `Papers.arxiv_2111_05238.modifiedTrace_freshSmallMasks_dist_eq_one`,
  `lemma1_refutation_not_perfectlySecret`, `lemma1_refutation_exact_recovery`:
  statistical distance `1`, failure of `PerfectlySecret`/`CiphertextIndist`, and
  probability-1 passive recovery (refuting Lemma 1, `main.tex:541–543`).
* `Papers.arxiv_2111_05238.lemma1_refutation_recommendedParams_nonvacuous` and
  `lemma1_refutation_concrete_witness`: standing-hypothesis non-vacuity witnesses
  at TRACE's recommended `(512, 160, 75, 75)` parameters and at concrete primes
  `(p = 524287, α = 67)`.
* `Papers.arxiv_2111_05238.modifiedTrace_fullModulus_perfectlySecret` and
  `modifiedTrace_fullModulus_breaks_step3`: positive OTP secrecy when masks are
  uniform in `ZMod p`, together with its incompatibility with `Step3Bounds`.
-/

public section

namespace Papers.arxiv_2111_05238

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### Positive-Coordinate Quadtrees and Modified TRACE Scheme (`a_{ijh} < A`) -/

/-- An `m`-node quadtree whose integer vertex coordinates lie in `[1, M]`. -/
@[ext]
structure PosQuadtree (m M : ℕ) where
  /-- Underlying `m`-node integer quadtree. -/
  quads : Quadtree m ℕ
  /-- Coordinate range bounds `1 ≤ x ≤ M` and `1 ≤ y ≤ M` on every vertex. -/
  bounds : ∀ (i : Fin m) (j : Fin 4),
    1 ≤ ((quads i).vertex j).x ∧ ((quads i).vertex j).x ≤ M ∧
    1 ≤ ((quads i).vertex j).y ∧ ((quads i).vertex j).y ≤ M
deriving DecidableEq

/-- Key space `(s, a)` for modified TRACE with `24 * m` fresh masks `a_{ijh} < A`. -/
abbrev FreshSmallKey (m p A : ℕ) := (ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → Fin A)

/-- Modified TRACE Step 1 encryption (`main.tex:536–539`) with fresh `a_{ijh} < A`. -/
@[expose] def modifiedTraceSmallMaskEnc (m p α A M : ℕ) (k : FreshSmallKey m p A)
    (N : PosQuadtree m M) : Fin m → Fin 4 → MaskedVertex p :=
  maskQuadtreeFresh p (α : ZMod p) (k.1 : ZMod p)
    (fun i ↦ (N.quads i).map Nat.cast)
    (fun i j h ↦ ((k.2 i j h : ℕ) : ZMod p))

private lemma cross_eq_of_small_masks {p α A u w u' w' au aw au' aw' : ℕ}
    [Fact (Nat.Prime p)] {s₁ s₂ : (ZMod p)ˣ}
    (heq₁ : (s₁ : ZMod p) * ((u : ZMod p) * (α : ZMod p) + (au : ZMod p)) =
      (s₂ : ZMod p) * ((u' : ZMod p) * (α : ZMod p) + (au' : ZMod p)))
    (heq₂ : (s₁ : ZMod p) * ((w : ZMod p) * (α : ZMod p) + (aw : ZMod p)) =
      (s₂ : ZMod p) * ((w' : ZMod p) * (α : ZMod p) + (aw' : ZMod p)))
    (hau : au < A) (haw : aw < A) (hau' : au' < A) (haw' : aw' < A)
    (hAα : A ≤ α)
    (hrem₁ : (u + w' + 1) * A ≤ α) (hrem₂ : (w + u' + 1) * A ≤ α)
    (hp₁ : (u * α + au) * (w' * α + aw') < p)
    (hp₂ : (w * α + aw) * (u' * α + au') < p) :
    u * w' = w * u' := by
  have hαpos : 0 < α := lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hau) hAα
  -- Step 1: Cross-multiply in ZMod p to eliminate s₁ and s₂.
  have hprod_zmod :
      ((s₁ : ZMod p) * (s₂ : ZMod p)) *
          ((((u * α + au) * (w' * α + aw') : ℕ) : ZMod p)) =
        ((s₁ : ZMod p) * (s₂ : ZMod p)) *
          ((((w * α + aw) * (u' * α + au') : ℕ) : ZMod p)) := by
    push_cast
    calc
      (s₁ : ZMod p) * (s₂ : ZMod p) * (((u : ZMod p) * α + au) * ((w' : ZMod p) * α + aw'))
          = ((s₁ : ZMod p) * ((u : ZMod p) * α + au)) *
              ((s₂ : ZMod p) * ((w' : ZMod p) * α + aw')) := by ring
      _ = ((s₂ : ZMod p) * ((u' : ZMod p) * α + au')) *
            ((s₁ : ZMod p) * ((w : ZMod p) * α + aw)) := by rw [heq₁, ← heq₂]
      _ = (s₁ : ZMod p) * (s₂ : ZMod p) *
            (((w : ZMod p) * α + aw) * ((u' : ZMod p) * α + au')) := by ring
  have hsne : (s₁ : ZMod p) * (s₂ : ZMod p) ≠ 0 := mul_ne_zero s₁.ne_zero s₂.ne_zero
  have hnat_zmod :
      (((u * α + au) * (w' * α + aw') : ℕ) : ZMod p) =
        (((w * α + aw) * (u' * α + au') : ℕ) : ZMod p) :=
    mul_left_cancel₀ hsne hprod_zmod
  -- Step 2: Lift ZMod p equality to exact equality in ℕ via both sides < p.
  have hnat : (u * α + au) * (w' * α + aw') = (w * α + aw) * (u' * α + au') := by
    have hv := congrArg ZMod.val hnat_zmod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp₁, Nat.mod_eq_of_lt hp₂] at hv
    exact hv
  -- Step 3: Show both lower-order remainders are strictly < α², then divide by α².
  have hlt_rem : ∀ x y ax ay : ℕ, ax < A → ay < A → (x + y + 1) * A ≤ α →
      (x * ay + y * ax) * α + ax * ay < α ^ 2 := by
    intro x y ax ay hax hay hxy
    have h1 : x * ay ≤ x * A := Nat.mul_le_mul_left x hay.le
    have h2 : y * ax ≤ y * A := Nat.mul_le_mul_left y hax.le
    have h3 : ax * ay < A * α := by
      calc
        ax * ay ≤ ax * α := Nat.mul_le_mul_left ax (lt_of_lt_of_le hay hAα).le
        _ < A * α := Nat.mul_lt_mul_of_pos_right hax hαpos
    have h4 : (x * ay + y * ax) * α ≤ (x * A + y * A) * α :=
      Nat.mul_le_mul_right α (Nat.add_le_add h1 h2)
    have h5 : (x * A + y * A) * α + A * α = (x + y + 1) * A * α := by ring
    have h6 : (x + y + 1) * A * α ≤ α ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right α hxy
    omega
  have hr1 := hlt_rem u w' au aw' hau haw' hrem₁
  have hr2 := hlt_rem w u' aw au' haw hau' hrem₂
  have hexp1 : (u * α + au) * (w' * α + aw') =
      α ^ 2 * (u * w') + ((u * aw' + w' * au) * α + au * aw') := by ring
  have hexp2 : (w * α + aw) * (u' * α + au') =
      α ^ 2 * (w * u') + ((w * au' + u' * aw) * α + aw * au') := by ring
  rw [hexp1, hexp2] at hnat
  have hdiv := congrArg (· / α ^ 2) hnat
  have hα2pos : 0 < α ^ 2 := pow_pos hαpos 2
  rw [Nat.mul_add_div hα2pos, Nat.div_eq_of_lt hr1, add_zero,
    Nat.mul_add_div hα2pos, Nat.div_eq_of_lt hr2, add_zero] at hdiv
  exact hdiv

/-- **Core injectivity theorem for modified TRACE**: under the TRACE parameter
bounds `(M α + A)(M² α + A) < p` and `(M² + M + 1) A ≤ α`, the modified TRACE
encryption map `(N, s, a) ↦ EN` with fresh `k₃`-bit masks `a_{ijh} < A`
determines the positive quadtree `N` uniquely (independent of keys `s, a`). -/
theorem modifiedTrace_freshSmallMasks_injective {m p α A M : ℕ} [Fact (Nat.Prime p)]
    (hAα : A ≤ α) (hrem : (M ^ 2 + M + 1) * A ≤ α)
    (hp : (M * α + A) * (M ^ 2 * α + A) < p)
    {k₁ k₂ : FreshSmallKey m p A} {N₁ N₂ : PosQuadtree m M}
    (heq : modifiedTraceSmallMaskEnc m p α A M k₁ N₁ =
      modifiedTraceSmallMaskEnc m p α A M k₂ N₂) :
    N₁ = N₂ := by
  ext i j
  · -- Recover x_{N,i,j} by applying cross_eq to (e2, e6) at vertex j - 1.
    set j₀ : Fin 4 := j - 1
    have hj₀ : j₀ + 1 = j := sub_add_cancel j 1
    have hv := congrFun (congrFun heq i) j₀
    have he2 : ((k₁.1 : ZMod p) *
        ((((N₁.quads i).vertex j₀).y : ZMod p) * (α : ZMod p) + ((k₁.2 i j₀ 1 : ℕ) : ZMod p))) =
        ((k₂.1 : ZMod p) *
        ((((N₂.quads i).vertex j₀).y : ZMod p) * (α : ZMod p) + ((k₂.2 i j₀ 1 : ℕ) : ZMod p))) :=
      congrArg MaskedVertex.e2 hv
    have he6 : ((k₁.1 : ZMod p) *
        (((((N₁.quads i).vertex j).x * ((N₁.quads i).vertex j₀).y : ℕ) : ZMod p) *
          (α : ZMod p) + ((k₁.2 i j₀ 5 : ℕ) : ZMod p))) =
        ((k₂.1 : ZMod p) *
        (((((N₂.quads i).vertex j).x * ((N₂.quads i).vertex j₀).y : ℕ) : ZMod p) *
          (α : ZMod p) + ((k₂.2 i j₀ 5 : ℕ) : ZMod p))) := by
      have hraw := congrArg MaskedVertex.e6 hv
      simpa [modifiedTraceSmallMaskEnc, maskQuadtreeFresh_node, maskQuadrant_e6, hj₀,
        Nat.cast_mul] using hraw
    have hb₁ := N₁.bounds i j₀
    have hb₁' := N₁.bounds i j
    have hb₂ := N₂.bounds i j₀
    have hb₂' := N₂.bounds i j
    have hprod₁_le : ((N₁.quads i).vertex j).x * ((N₁.quads i).vertex j₀).y ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hb₁'.2.1 hb₁.2.2.2
    have hprod₂_le : ((N₂.quads i).vertex j).x * ((N₂.quads i).vertex j₀).y ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hb₂'.2.1 hb₂.2.2.2
    have hp1 : (((N₁.quads i).vertex j₀).y * α + (k₁.2 i j₀ 1 : ℕ)) *
        (((N₂.quads i).vertex j).x * ((N₂.quads i).vertex j₀).y * α + (k₂.2 i j₀ 5 : ℕ)) < p := by
      refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) hp
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hb₁.2.2.2) (k₁.2 i j₀ 1).isLt.le
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hprod₂_le) (k₂.2 i j₀ 5).isLt.le
    have hp2 : (((N₁.quads i).vertex j).x * ((N₁.quads i).vertex j₀).y * α + (k₁.2 i j₀ 5 : ℕ)) *
        (((N₂.quads i).vertex j₀).y * α + (k₂.2 i j₀ 1 : ℕ)) < p := by
      rw [Nat.mul_comm]
      refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) hp
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hb₂.2.2.2) (k₂.2 i j₀ 1).isLt.le
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hprod₁_le) (k₁.2 i j₀ 5).isLt.le
    have hcross := cross_eq_of_small_masks he2 he6
      (k₁.2 i j₀ 1).isLt (k₁.2 i j₀ 5).isLt (k₂.2 i j₀ 1).isLt (k₂.2 i j₀ 5).isLt hAα
      (le_trans (Nat.mul_le_mul_right A (by omega)) hrem)
      (le_trans (Nat.mul_le_mul_right A (by omega)) hrem)
      hp1 hp2
    have hmul : (((N₁.quads i).vertex j₀).y * ((N₂.quads i).vertex j₀).y) *
        ((N₂.quads i).vertex j).x =
        (((N₁.quads i).vertex j₀).y * ((N₂.quads i).vertex j₀).y) *
        ((N₁.quads i).vertex j).x := by
      calc
        (((N₁.quads i).vertex j₀).y * ((N₂.quads i).vertex j₀).y) * ((N₂.quads i).vertex j).x
            = ((N₁.quads i).vertex j₀).y * (((N₂.quads i).vertex j).x *
                ((N₂.quads i).vertex j₀).y) := by ring
        _ = (((N₁.quads i).vertex j).x * ((N₁.quads i).vertex j₀).y) *
              ((N₂.quads i).vertex j₀).y := hcross
        _ = (((N₁.quads i).vertex j₀).y * ((N₂.quads i).vertex j₀).y) *
              ((N₁.quads i).vertex j).x := by ring
    have hpos : 0 < ((N₁.quads i).vertex j₀).y * ((N₂.quads i).vertex j₀).y :=
      Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb₁.2.2.1)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hb₂.2.2.1)
    exact (Nat.mul_left_cancel hpos hmul).symm
  · -- Recover y_{N,i,j} by applying cross_eq to (e1, e5) at vertex j - 1.
    set j₀ : Fin 4 := j - 1
    have hj₀ : j₀ + 1 = j := sub_add_cancel j 1
    have hv := congrFun (congrFun heq i) j₀
    have he1 : ((k₁.1 : ZMod p) *
        ((((N₁.quads i).vertex j₀).x : ZMod p) * (α : ZMod p) + ((k₁.2 i j₀ 0 : ℕ) : ZMod p))) =
        ((k₂.1 : ZMod p) *
        ((((N₂.quads i).vertex j₀).x : ZMod p) * (α : ZMod p) + ((k₂.2 i j₀ 0 : ℕ) : ZMod p))) :=
      congrArg MaskedVertex.e1 hv
    have he5 : ((k₁.1 : ZMod p) *
        (((((N₁.quads i).vertex j₀).x * ((N₁.quads i).vertex j).y : ℕ) : ZMod p) *
          (α : ZMod p) + ((k₁.2 i j₀ 4 : ℕ) : ZMod p))) =
        ((k₂.1 : ZMod p) *
        (((((N₂.quads i).vertex j₀).x * ((N₂.quads i).vertex j).y : ℕ) : ZMod p) *
          (α : ZMod p) + ((k₂.2 i j₀ 4 : ℕ) : ZMod p))) := by
      have hraw := congrArg MaskedVertex.e5 hv
      simpa [modifiedTraceSmallMaskEnc, maskQuadtreeFresh_node, maskQuadrant_e5, hj₀,
        Nat.cast_mul] using hraw
    have hb₁ := N₁.bounds i j₀
    have hb₁' := N₁.bounds i j
    have hb₂ := N₂.bounds i j₀
    have hb₂' := N₂.bounds i j
    have hprod₁_le : ((N₁.quads i).vertex j₀).x * ((N₁.quads i).vertex j).y ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hb₁.2.1 hb₁'.2.2.2
    have hprod₂_le : ((N₂.quads i).vertex j₀).x * ((N₂.quads i).vertex j).y ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hb₂.2.1 hb₂'.2.2.2
    have hp1 : (((N₁.quads i).vertex j₀).x * α + (k₁.2 i j₀ 0 : ℕ)) *
        (((N₂.quads i).vertex j₀).x * ((N₂.quads i).vertex j).y * α + (k₂.2 i j₀ 4 : ℕ)) < p := by
      refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) hp
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hb₁.2.1) (k₁.2 i j₀ 0).isLt.le
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hprod₂_le) (k₂.2 i j₀ 4).isLt.le
    have hp2 : (((N₁.quads i).vertex j₀).x * ((N₁.quads i).vertex j).y * α + (k₁.2 i j₀ 4 : ℕ)) *
        (((N₂.quads i).vertex j₀).x * α + (k₂.2 i j₀ 0 : ℕ)) < p := by
      rw [Nat.mul_comm]
      refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) hp
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hb₂.2.1) (k₂.2 i j₀ 0).isLt.le
      · exact Nat.add_le_add (Nat.mul_le_mul_right α hprod₁_le) (k₁.2 i j₀ 4).isLt.le
    have hcross := cross_eq_of_small_masks he1 he5
      (k₁.2 i j₀ 0).isLt (k₁.2 i j₀ 4).isLt (k₂.2 i j₀ 0).isLt (k₂.2 i j₀ 4).isLt hAα
      (le_trans (Nat.mul_le_mul_right A (by omega)) hrem)
      (le_trans (Nat.mul_le_mul_right A (by omega)) hrem)
      hp1 hp2
    have hmul : (((N₁.quads i).vertex j₀).x * ((N₂.quads i).vertex j₀).x) *
        ((N₂.quads i).vertex j).y =
        (((N₁.quads i).vertex j₀).x * ((N₂.quads i).vertex j₀).x) *
        ((N₁.quads i).vertex j).y := by
      calc
        (((N₁.quads i).vertex j₀).x * ((N₂.quads i).vertex j₀).x) * ((N₂.quads i).vertex j).y
            = ((N₁.quads i).vertex j₀).x * (((N₂.quads i).vertex j₀).x *
                ((N₂.quads i).vertex j).y) := by ring
        _ = (((N₁.quads i).vertex j₀).x * ((N₁.quads i).vertex j).y) *
              ((N₂.quads i).vertex j₀).x := hcross
        _ = (((N₁.quads i).vertex j₀).x * ((N₂.quads i).vertex j₀).x) *
              ((N₁.quads i).vertex j).y := by ring
    have hpos : 0 < ((N₁.quads i).vertex j₀).x * ((N₂.quads i).vertex j₀).x :=
      Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb₁.1)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hb₂.1)
    exact (Nat.mul_left_cancel hpos hmul).symm

/-- Modified TRACE with `24 * m` fresh `k₃`-bit masks `a_{ijh} ∈ Fin A` and
uniform `s ∈ (ZMod p)ˣ`, packaged as a `Cslib` private-key encryption scheme. -/
noncomputable def modifiedTraceSmallMaskScheme (m p α A M : ℕ) [Fact (Nat.Prime p)]
    [NeZero A] (hM : 1 ≤ M) (hAα : A ≤ α) (hrem : (M ^ 2 + M + 1) * A ≤ α)
    (hp : (M * α + A) * (M ^ 2 * α + A) < p) :
    EncScheme (PosQuadtree m M) (FreshSmallKey m p A) (Fin m → Fin 4 → MaskedVertex p) := by
  classical
  have hne : Nonempty (PosQuadtree m M) :=
    ⟨⟨fun _ ↦ ⟨fun _ ↦ ⟨1, 1⟩⟩, fun _ _ ↦ ⟨le_rfl, hM, le_rfl, hM⟩⟩⟩
  exact EncScheme.ofPure
    (uniformOfFintype (FreshSmallKey m p A))
    (modifiedTraceSmallMaskEnc m p α A M)
    (fun k c ↦ Function.invFun (modifiedTraceSmallMaskEnc m p α A M k) c)
    (fun k ↦ Function.leftInverse_invFun fun N₁ N₂ h ↦
      modifiedTrace_freshSmallMasks_injective hAα hrem hp h)

/-- Disjoint ciphertext supports for modified TRACE with fresh `k₃`-bit masks:
any two distinct positive quadtrees `N₁ ≠ N₂` produce disjoint ciphertext
supports. -/
theorem modifiedTrace_freshSmallMasks_disjoint_support {m p α A M : ℕ} [Fact (Nat.Prime p)]
    [NeZero A] (hM : 1 ≤ M) (hAα : A ≤ α) (hrem : (M ^ 2 + M + 1) * A ≤ α)
    (hp : (M * α + A) * (M ^ 2 * α + A) < p)
    {N₁ N₂ : PosQuadtree m M} (hne : N₁ ≠ N₂) :
    Disjoint
      ((modifiedTraceSmallMaskScheme m p α A M hM hAα hrem hp).ciphertextDist N₁).support
      ((modifiedTraceSmallMaskScheme m p α A M hM hAα hrem hp).ciphertextDist N₂).support := by
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  change c ∈ (PMF.bind _ _).support at hc₁ hc₂
  rw [PMF.mem_support_bind_iff] at hc₁ hc₂
  obtain ⟨k₁, _, hk₁⟩ := hc₁
  obtain ⟨k₂, _, hk₂⟩ := hc₂
  change c ∈ (PMF.pure (modifiedTraceSmallMaskEnc m p α A M k₁ N₁)).support at hk₁
  change c ∈ (PMF.pure (modifiedTraceSmallMaskEnc m p α A M k₂ N₂)).support at hk₂
  rw [PMF.mem_support_pure_iff] at hk₁ hk₂
  exact hne (modifiedTrace_freshSmallMasks_injective hAα hrem hp (hk₁.symm.trans hk₂))

/-- Maximal statistical distance `1` between any two distinct positive quadtrees
under modified TRACE with fresh `k₃`-bit masks. -/
theorem modifiedTrace_freshSmallMasks_dist_eq_one {m p α A M : ℕ} [Fact (Nat.Prime p)]
    [NeZero A] (hM : 1 ≤ M) (hAα : A ≤ α) (hrem : (M ^ 2 + M + 1) * A ≤ α)
    (hp : (M * α + A) * (M ^ 2 * α + A) < p)
    {N₁ N₂ : PosQuadtree m M} (hne : N₁ ≠ N₂) :
    dist ((modifiedTraceSmallMaskScheme m p α A M hM hAα hrem hp).ciphertextDist N₁)
      ((modifiedTraceSmallMaskScheme m p α A M hM hAα hrem hp).ciphertextDist N₂) = 1 :=
  dist_eq_one_of_disjoint_support
    (modifiedTrace_freshSmallMasks_disjoint_support hM hAα hrem hp hne)

/-- **Refutation of Lemma 1 (`main.tex:541–543`, `arXiv:2111.05238`)**: under the
TRACE `k₃`-bit mask range (`(M α + A)(M² α + A) < p`, `(M² + M + 1) A ≤ α`,
`1 ≤ m`, `2 ≤ M`), the modified TRACE quadtree masking with `24 * m` fresh masks
`a_{ijh} < A` does NOT satisfy information-theoretic security (`PerfectlySecret`
or `CiphertextIndist`). -/
theorem lemma1_refutation_not_perfectlySecret {m p α A M : ℕ} [Fact (Nat.Prime p)]
    [NeZero A] (hm : 1 ≤ m) (hM : 2 ≤ M) (hAα : A ≤ α) (hrem : (M ^ 2 + M + 1) * A ≤ α)
    (hp : (M * α + A) * (M ^ 2 * α + A) < p) :
    let hM1 : 1 ≤ M := le_trans (by omega) hM
    let scheme := modifiedTraceSmallMaskScheme m p α A M hM1 hAα hrem hp
    ¬ scheme.PerfectlySecret ∧ ¬ scheme.CiphertextIndist := by
  intro hM1 scheme
  let N₁ : PosQuadtree m M :=
    ⟨fun _ ↦ axisRect 1 1 2 2, fun _ j ↦ by fin_cases j <;> simp <;> omega⟩
  let N₂ : PosQuadtree m M :=
    ⟨fun _ ↦ axisRect 1 2 2 2, fun _ j ↦ by fin_cases j <;> simp <;> omega⟩
  have hne : N₁ ≠ N₂ := by
    intro h
    have hy := congrArg (fun N : PosQuadtree m M ↦ ((N.quads ⟨0, hm⟩).vertex 0).y) h
    simp only [N₁, N₂, axisRect_vertex_0] at hy
    omega
  have hdist : dist (scheme.ciphertextDist N₁) (scheme.ciphertextDist N₂) = 1 :=
    modifiedTrace_freshSmallMasks_dist_eq_one hM1 hAα hrem hp hne
  have hnci : ¬ scheme.CiphertextIndist := by
    intro hci
    rw [hci N₁ N₂, dist_self] at hdist
    exact zero_ne_one hdist
  exact ⟨fun hps ↦ hnci ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hps), hnci⟩

/-- **Exact probability-1 passive recovery (stronger refutation of Lemma 1)**:
there exists an unbounded passive adversary `R` that recovers the exact secret
quadtree `N` from the ciphertext `EN` alone for EVERY positive quadtree `N` and
EVERY ciphertext in the support of `ciphertextDist N`. -/
theorem lemma1_refutation_exact_recovery {m p α A M : ℕ} [Fact (Nat.Prime p)]
    [NeZero A] (hM : 1 ≤ M) (hAα : A ≤ α) (hrem : (M ^ 2 + M + 1) * A ≤ α)
    (hp : (M * α + A) * (M ^ 2 * α + A) < p) :
    ∃ R : (Fin m → Fin 4 → MaskedVertex p) → Option (PosQuadtree m M),
      ∀ (N : PosQuadtree m M) (c : Fin m → Fin 4 → MaskedVertex p),
        c ∈ ((modifiedTraceSmallMaskScheme m p α A M hM hAα hrem hp).ciphertextDist N).support →
        R c = some N := by
  classical
  refine ⟨fun c ↦
    if h : ∃ N : PosQuadtree m M, ∃ k : FreshSmallKey m p A,
        modifiedTraceSmallMaskEnc m p α A M k N = c then
      some h.choose
    else none, ?_⟩
  intro N c hc
  change c ∈ (PMF.bind _ _).support at hc
  rw [PMF.mem_support_bind_iff] at hc
  obtain ⟨k, _, hk⟩ := hc
  change c ∈ (PMF.pure (modifiedTraceSmallMaskEnc m p α A M k N)).support at hk
  rw [PMF.mem_support_pure_iff] at hk
  have hex : ∃ N' : PosQuadtree m M, ∃ k' : FreshSmallKey m p A,
      modifiedTraceSmallMaskEnc m p α A M k' N' = c := ⟨N, k, hk.symm⟩
  simp only [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨k', hk'⟩ := hex.choose_spec
  congr 1
  exact modifiedTrace_freshSmallMasks_injective hAα hrem hp (hk'.trans hk)

private lemma not_prime_two_pow {n : ℕ} (hn : 2 ≤ n) : ¬ Nat.Prime (2 ^ n) := by
  intro hpr
  have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hlt : 2 < 2 ^ n :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)
  rcases hpr.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

/-- Standing-hypothesis non-vacuity witness for the Lemma 1 refutation at TRACE's
exact recommended parameters `(k₁, k₂, k₃, k₄) = (512, 160, 75, 75)` and
coordinate bound `M = 2²⁰ - 1` (`main.tex:292, 638`): there exist a 512-bit prime
`p` and a 160-bit prime `α` satisfying Eq. (2) and all hypotheses of
`lemma1_refutation_not_perfectlySecret` (plus simultaneous Step 3 correctness
bounds for coordinates up to `M₀ = 250` where the `k₂ - k₃ - k₄ = 10` bits of
Step 3 headroom suffice). -/
theorem lemma1_refutation_recommendedParams_nonvacuous :
    ∃ p α : ℕ, Nat.Prime p ∧ Nat.Prime α ∧
      2 ^ 511 < p ∧ p < 2 ^ 512 ∧
      2 ^ 159 < α ∧ α < 2 ^ 160 ∧
      SecurityParamsValid 512 160 75 75 ∧
      2 ^ 75 * (2 * 250 + 1) * 2 ^ 75 ≤ α ∧
      2 ^ 75 * (3 * 250 ^ 2 + 1) * α ^ 2 ≤ p ∧
      ((2 ^ 20 - 1) * α + 2 ^ 75) * ((2 ^ 20 - 1) ^ 2 * α + 2 ^ 75) < p ∧
      ((2 ^ 20 - 1) ^ 2 + (2 ^ 20 - 1) + 1) * 2 ^ 75 ≤ α := by
  have h511_ne : 2 ^ 511 ≠ 0 := pow_ne_zero 511 (by decide)
  have h159_ne : 2 ^ 159 ≠ 0 := pow_ne_zero 159 (by decide)
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 511) h511_ne
  obtain ⟨α, hα_prime, hα_gt, hα_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 159) h159_ne
  have hp_lt : p < 2 ^ 512 := by
    have h2 : 2 * 2 ^ 511 = 2 ^ 512 := by rw [← pow_succ']
    rw [h2] at hp_le
    refine lt_of_le_of_ne hp_le fun heq ↦
      not_prime_two_pow (n := 512) (by decide) (heq ▸ hp_prime)
  have hα_lt : α < 2 ^ 160 := by
    have h2 : 2 * 2 ^ 159 = 2 ^ 160 := by rw [← pow_succ']
    rw [h2] at hα_le
    refine lt_of_le_of_ne hα_le fun heq ↦
      not_prime_two_pow (n := 160) (by decide) (heq ▸ hα_prime)
  refine ⟨p, α, hp_prime, hα_prime, hp_gt, hp_lt, hα_gt, hα_lt, recommendedParams_valid,
    ?_, ?_, ?_, ?_⟩
  · -- 2^75 * 501 * 2^75 ≤ 2^75 * 2^9 * 2^75 = 2^159 < α
    have h501 : 2 * 250 + 1 ≤ 2 ^ 9 := by norm_num
    have h1 : 2 ^ 75 * (2 * 250 + 1) * 2 ^ 75 ≤ 2 ^ 75 * 2 ^ 9 * 2 ^ 75 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h501)
    have h2 : 2 ^ 75 * 2 ^ 9 * 2 ^ 75 = 2 ^ 159 := by
      rw [← pow_add, ← pow_add]
    exact le_trans (h2 ▸ h1) hα_gt.le
  · -- 2^75 * (3 * 250^2 + 1) * α^2 ≤ 2^75 * 2^18 * 2^320 = 2^413 ≤ 2^511 < p
    have hc : 3 * 250 ^ 2 + 1 ≤ 2 ^ 18 := by norm_num
    have hα2 : α ^ 2 ≤ 2 ^ 320 := by
      calc
        α ^ 2 ≤ (2 ^ 160) ^ 2 := Nat.pow_le_pow_left hα_lt.le 2
        _ = 2 ^ 320 := by rw [← pow_mul]
    have h1 : 2 ^ 75 * (3 * 250 ^ 2 + 1) * α ^ 2 ≤ 2 ^ 75 * 2 ^ 18 * 2 ^ 320 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hα2
    have h2 : 2 ^ 75 * 2 ^ 18 * 2 ^ 320 = 2 ^ 413 := by
      rw [← pow_add, ← pow_add]
    have h3 : 2 ^ 413 ≤ 2 ^ 511 := pow_le_pow_right₀ (by decide) (by decide)
    exact le_trans (le_trans (h2 ▸ h1) h3) hp_gt.le
  · -- ((2^20 - 1) * α + 2^75) * ((2^20 - 1)^2 * α + 2^75) ≤ 2^181 * 2^201 = 2^382 < 2^511 < p
    have hA1 : (2 ^ 20 - 1) * α + 2 ^ 75 ≤ 2 ^ 181 := by
      have h1 : (2 ^ 20 - 1) * α ≤ 2 ^ 20 * 2 ^ 160 :=
        Nat.mul_le_mul (by norm_num) hα_lt.le
      have h2 : 2 ^ 20 * 2 ^ 160 = 2 ^ 180 := by rw [← pow_add]
      have h3 : 2 ^ 75 ≤ 2 ^ 180 := pow_le_pow_right₀ (by decide) (by decide)
      have h4 : 2 ^ 180 + 2 ^ 180 = 2 ^ 181 := by rw [← two_mul, ← pow_succ']
      exact le_trans (Nat.add_le_add (h2 ▸ h1) h3) h4.le
    have hA2 : (2 ^ 20 - 1) ^ 2 * α + 2 ^ 75 ≤ 2 ^ 201 := by
      have h1 : (2 ^ 20 - 1) ^ 2 * α ≤ 2 ^ 40 * 2 ^ 160 :=
        Nat.mul_le_mul (by norm_num) hα_lt.le
      have h2 : 2 ^ 40 * 2 ^ 160 = 2 ^ 200 := by rw [← pow_add]
      have h3 : 2 ^ 75 ≤ 2 ^ 200 := pow_le_pow_right₀ (by decide) (by decide)
      have h4 : 2 ^ 200 + 2 ^ 200 = 2 ^ 201 := by rw [← two_mul, ← pow_succ']
      exact le_trans (Nat.add_le_add (h2 ▸ h1) h3) h4.le
    have hprod : ((2 ^ 20 - 1) * α + 2 ^ 75) * ((2 ^ 20 - 1) ^ 2 * α + 2 ^ 75) ≤
        2 ^ 181 * 2 ^ 201 := Nat.mul_le_mul hA1 hA2
    have h382 : 2 ^ 181 * 2 ^ 201 = 2 ^ 382 := by rw [← pow_add]
    have hle : 2 ^ 382 ≤ 2 ^ 511 := pow_le_pow_right₀ (by decide) (by decide)
    exact lt_of_le_of_lt (le_trans (h382 ▸ hprod) hle) hp_gt
  · -- ((2^20 - 1)^2 + (2^20 - 1) + 1) * 2^75 ≤ 2^41 * 2^75 = 2^116 ≤ 2^159 < α
    have hc : (2 ^ 20 - 1) ^ 2 + (2 ^ 20 - 1) + 1 ≤ 2 ^ 41 := by norm_num
    have h1 : ((2 ^ 20 - 1) ^ 2 + (2 ^ 20 - 1) + 1) * 2 ^ 75 ≤ 2 ^ 41 * 2 ^ 75 :=
      Nat.mul_le_mul_right _ hc
    have h2 : 2 ^ 41 * 2 ^ 75 = 2 ^ 116 := by rw [← pow_add]
    have h3 : 2 ^ 116 ≤ 2 ^ 159 := pow_le_pow_right₀ (by decide) (by decide)
    exact le_trans (le_trans (h2 ▸ h1) h3) hα_gt.le

/-- Concrete verified prime witness (`p = 524287 = 2¹⁹ - 1`, `α = 83`,
`k₁ = 19, k₂ = 7, k₃ = 2, k₄ = 2`, `A = R = 4`, `M = 2`) where Eq. (2),
Step 3 bit-length sufficiency, and `lemma1_refutation_not_perfectlySecret` all
hold simultaneously. -/
theorem lemma1_refutation_concrete_witness :
    Nat.Prime 524287 ∧ Nat.Prime 83 ∧
    SecurityParamsValid 19 7 2 2 ∧
    4 * (2 * 2 + 1) * 4 ≤ 83 ∧
    4 * (3 * 2 ^ 2 + 1) * 83 ^ 2 ≤ 524287 ∧
    (2 * 83 + 4) * (2 ^ 2 * 83 + 4) < 524287 ∧
    (2 ^ 2 + 2 + 1) * 4 ≤ 83 := by
  refine ⟨by norm_num, by norm_num, (securityParamsValid_iff ..).mpr ⟨by omega, by omega, by omega⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Positive Counterpart: Full-Modulus Uniform `a_{ijh} ∈ ZMod p` Is Perfectly Secret -/

private def maskedVertexEquivFin6 (p : ℕ) : MaskedVertex p ≃ (Fin 6 → ZMod p) where
  toFun v
    | 0 => v.e1
    | 1 => v.e2
    | 2 => v.e3
    | 3 => v.e4
    | 4 => v.e5
    | 5 => v.e6
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
  left_inv _ := rfl
  right_inv f := by funext h; fin_cases h <;> rfl

private def maskedQuadtreeEquiv (m p : ℕ) :
    (Fin m → Fin 4 → MaskedVertex p) ≃ (Fin m → Fin 4 → Fin 6 → ZMod p) where
  toFun c i j := maskedVertexEquivFin6 p (c i j)
  invFun f i j := (maskedVertexEquivFin6 p).symm (f i j)
  left_inv c := by funext i j; exact (maskedVertexEquivFin6 p).left_inv (c i j)
  right_inv f := by funext i j; exact (maskedVertexEquivFin6 p).right_inv (f i j)

/-- Full-modulus OTP variant of modified TRACE (`a_{ijh} ~ Unif(ZMod p)`
independently for all `i, j, h`, and `s ~ Unif((ZMod p)ˣ)`). -/
noncomputable def modifiedTraceFullModulusScheme (m p : ℕ) [Fact (Nat.Prime p)]
    (α : ZMod p) (hα : α ≠ 0) :
    EncScheme (Quadtree m (ZMod p)) ((ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p))
      (Fin m → Fin 4 → MaskedVertex p) :=
  EncScheme.ofPure
    (uniformOfFintype ((ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p)))
    (fun k N ↦ maskQuadtreeFresh p α (k.1 : ZMod p) N k.2)
    (fun k c i ↦ ⟨fun j ↦
      ⟨((k.1 : ZMod p)⁻¹ * (c i j).e1 - k.2 i j 0) * α⁻¹,
       ((k.1 : ZMod p)⁻¹ * (c i j).e2 - k.2 i j 1) * α⁻¹⟩⟩)
    (fun k N ↦ by
      funext i
      ext j
      · simp only [maskQuadtreeFresh_node, maskQuadrant_e1]
        rw [← mul_assoc, inv_mul_cancel₀ k.1.ne_zero, one_mul, add_sub_cancel_right,
          mul_inv_cancel_right₀ hα]
      · simp only [maskQuadtreeFresh_node, maskQuadrant_e2]
        rw [← mul_assoc, inv_mul_cancel₀ k.1.ne_zero, one_mul, add_sub_cancel_right,
          mul_inv_cancel_right₀ hα])

/-- In the full-modulus OTP variant (`a_{ijh} ~ Unif(ZMod p)`), the ciphertext
distribution is uniform on `Fin m → Fin 4 → MaskedVertex p`, independent of the
secret quadtree `N`. -/
theorem modifiedTrace_fullModulus_ciphertextDist_uniform {m p : ℕ} [Fact (Nat.Prime p)]
    {α : ZMod p} (hα : α ≠ 0) (N : Quadtree m (ZMod p)) :
    (modifiedTraceFullModulusScheme m p α hα).ciphertextDist N =
      uniformOfFintype (Fin m → Fin 4 → MaskedVertex p) := by
  let eOut := maskedQuadtreeEquiv m p
  let f : ((ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p)) → (Fin m → Fin 4 → Fin 6 → ZMod p) :=
    fun k ↦ eOut (maskQuadtreeFresh p α (k.1 : ZMod p) N k.2)
  have hf_unif : (uniformOfFintype ((ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p))).map f =
      uniformOfFintype (Fin m → Fin 4 → Fin 6 → ZMod p) := by
    apply Cslib.Probability.PMF.uniformOfFintype_map_of_shift
    intro c
    let shift : Equiv.Perm ((ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p)) :=
      { toFun := fun k ↦ (k.1, fun i j h ↦ k.2 i j h + (k.1 : ZMod p)⁻¹ * c i j h)
        invFun := fun k ↦ (k.1, fun i j h ↦ k.2 i j h - (k.1 : ZMod p)⁻¹ * c i j h)
        left_inv := fun k ↦
          Prod.ext rfl (funext fun i ↦ funext fun j ↦ funext fun h ↦ add_sub_cancel_right _ _)
        right_inv := fun k ↦
          Prod.ext rfl (funext fun i ↦ funext fun j ↦ funext fun h ↦ sub_add_cancel _ _) }
    refine ⟨shift, fun k ↦ ?_⟩
    funext i j h
    have hmul : ∀ t : Fin 6, (k.1 : ZMod p) * ((k.1 : ZMod p)⁻¹ * c i j t) = c i j t := fun t ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ k.1.ne_zero, one_mul]
    match h with
    | 0 =>
      simp only [f, eOut, shift, maskedQuadtreeEquiv, maskedVertexEquivFin6,
        maskQuadtreeFresh_node, maskQuadrant_e1, Equiv.coe_fn_mk, Pi.add_apply]
      linear_combination hmul 0
    | 1 =>
      simp only [f, eOut, shift, maskedQuadtreeEquiv, maskedVertexEquivFin6,
        maskQuadtreeFresh_node, maskQuadrant_e2, Equiv.coe_fn_mk, Pi.add_apply]
      linear_combination hmul 1
    | 2 =>
      simp only [f, eOut, shift, maskedQuadtreeEquiv, maskedVertexEquivFin6,
        maskQuadtreeFresh_node, maskQuadrant_e3, Equiv.coe_fn_mk, Pi.add_apply]
      linear_combination hmul 2
    | 3 =>
      simp only [f, eOut, shift, maskedQuadtreeEquiv, maskedVertexEquivFin6,
        maskQuadtreeFresh_node, maskQuadrant_e4, Equiv.coe_fn_mk, Pi.add_apply]
      linear_combination hmul 3
    | 4 =>
      simp only [f, eOut, shift, maskedQuadtreeEquiv, maskedVertexEquivFin6,
        maskQuadtreeFresh_node, maskQuadrant_e5, Equiv.coe_fn_mk, Pi.add_apply]
      linear_combination hmul 4
    | 5 =>
      simp only [f, eOut, shift, maskedQuadtreeEquiv, maskedVertexEquivFin6,
        maskQuadtreeFresh_node, maskQuadrant_e6, Equiv.coe_fn_mk, Pi.add_apply]
      linear_combination hmul 5
  have hcomp : (fun k : (ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p) ↦
        maskQuadtreeFresh p α (k.1 : ZMod p) N k.2) = eOut.symm ∘ f := by
    funext k
    exact (eOut.left_inv _).symm
  change (uniformOfFintype ((ZMod p)ˣ × (Fin m → Fin 4 → Fin 6 → ZMod p))).bind
    (PMF.pure ∘ fun k ↦ maskQuadtreeFresh p α (k.1 : ZMod p) N k.2) = _
  rw [PMF.bind_pure_comp, hcomp, ← PMF.map_comp, hf_unif,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- Positive OTP counterpart to Lemma 1: if the fresh masks `a_{ijh}` are sampled
uniformly from the entire field `ZMod p` (rather than the `k₃`-bit range), then
modified TRACE Step 1 achieves exact `PerfectlySecret` (and `CiphertextIndist`). -/
theorem modifiedTrace_fullModulus_perfectlySecret {m p : ℕ} [Fact (Nat.Prime p)]
    {α : ZMod p} (hα : α ≠ 0) :
    (modifiedTraceFullModulusScheme m p α hα).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun N₁ N₂ ↦
    (modifiedTrace_fullModulus_ciphertextDist_uniform hα N₁).trans
      (modifiedTrace_fullModulus_ciphertextDist_uniform hα N₂).symm

/-- Incompatibility of full-modulus masks with Step 3 correctness: whenever
`α < p` and `1 ≤ r j`, a valid full-modulus mask value `a j 5 = α` (in `{0, ...,
p - 1}`) violates `Step3Bounds` (`r j * α * step3Noise1 P a j ≥ α²`). -/
theorem modifiedTrace_fullModulus_breaks_step3 {p α : ℕ} (hα : 0 < α) (hαp : α < p)
    (Q : Quadrant ℕ) (P : Point ℕ) (r : Fin 4 → ℕ) (j : Fin 4) (hr : 1 ≤ r j) :
    let a : Fin 4 → Fin 6 → ℕ := fun _ h ↦ if h = 5 then α else 0
    (∀ k h, a k h < p) ∧ ¬ Step3Bounds p α Q P a r j := by
  intro a
  refine ⟨fun k h ↦ ?_, ?_⟩
  · by_cases hh : h = 5
    · simp [a, hh, hαp]
    · simp [a, hh]; omega
  · intro hb
    rw [step3Bounds_iff] at hb
    have h3 : r j * α * step3Noise1 P a j < α ^ 2 := hb.2.2.1
    have hge_a : α ≤ step3Noise1 P a j := by
      simpa [a] using step3Noise1_ge_a5 P a j
    have hge : α ^ 2 ≤ r j * α * step3Noise1 P a j := by
      calc
        α ^ 2 = 1 * α * α := by ring
        _ ≤ r j * α * α := Nat.mul_le_mul_right α (Nat.mul_le_mul_right α hr)
        _ ≤ r j * α * step3Noise1 P a j := Nat.mul_le_mul_left _ hge_a
    omega

end Papers.arxiv_2111_05238
