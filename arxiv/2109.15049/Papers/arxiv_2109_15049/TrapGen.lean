module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2109_15049.SyndromeRegularity
public import Papers.arxiv_2109_15049.TrapGenGadget
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Trapdoor Generation (`TrapGen`, Lemma 1 Bullet 1)

This module formalizes **Lemma 1, Bullet 1** (`\label{SixLemma}`, `main.tex:225`, citing
Ajtai 1999 / Alwen–Peikert 2009 / Micciancio–Peikert EUROCRYPT 2012 `GenTrap`) unconditionally
under standard Lean axioms.

Given a prime modulus `q ≥ 2`, `n ≥ 1`, and `m ≥ 6 * n * ⌈log₂ q⌉`, the randomized algorithm
`trapGen` samples a public matrix `A ∈ ZMod q ^ (n × m)` together with a `ℤ`-basis
`T_A ∈ ℤ ^ (m × m)` of `Λ_q^⊥(A)` such that:
1. `(A, T_A)` always satisfies `IsLatticeBasis A T_A` and `A` is surjective onto `ZMod q ^ n`.
2. Every sample in the support has deterministic Gram–Schmidt norm
   `gramSchmidtNorm T_A ≤ 8 * √(n * ⌈log₂ q⌉) = O(√(n log q))`.
3. The marginal distribution of `A` is within statistical distance `2 ^ (-n)` of the uniform
   distribution over `ZMod q ^ (n × m)`.

## Main definitions

* `Papers.arxiv_2109_15049.trapGen`: Micciancio–Peikert trapdoor generator returning
  `PMF (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin m) (Fin m) ℤ)`.

## Main results

* `Papers.arxiv_2109_15049.trapGen_support_isLatticeBasis`: every output `(A, T_A)` in the
  support of `trapGen` is a valid `ℤ`-basis of `Λ_q^⊥(A)`.
* `Papers.arxiv_2109_15049.trapGen_support_surjective`: every output matrix `A` in the support
  of `trapGen` has nonempty syndrome cosets `Λ_q^u(A)` for all `u : Fin n → ZMod q`.
* `Papers.arxiv_2109_15049.trapGen_support_gramSchmidtNorm_le`: every output trapdoor `T_A` in
  the support of `trapGen` satisfies `gramSchmidtNorm T_A ≤ 8 * √(n * gadgetWidth q)`.
* `Papers.arxiv_2109_15049.trapGen_closeTo_uniform`: the marginal of `A` under `trapGen` is
  within statistical distance `2 ^ (-n)` of uniform.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Probability InnerProductSpace Real
open scoped BigOperators Cslib.Probability.PMF ENNReal Matrix RealInnerProductSpace

/-! ### Matrix Assembly and Trapdoor Basis Assembly -/

/-- Public matrix `A = [G - Ā R | Ā | A_pad]` indexed by `Fin m` via `splitFin3`. -/
private def assemblePublicMatrix {n m q : ℕ} (hm : 6 * n * gadgetWidth q ≤ m)
    (Abar : Matrix (Fin n) (Fin (5 * n * gadgetWidth q)) (ZMod q))
    (R : Matrix (Fin (5 * n * gadgetWidth q)) (Fin (n * gadgetWidth q)) ℤ)
    (Apad : Matrix (Fin n) (Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q))) (ZMod q)) :
    Matrix (Fin n) (Fin m) (ZMod q) :=
  let k := gadgetWidth q
  let e := splitFin3 (a := n * k) (b := 5 * n * k) (m := m) (nk_add_five_nk_le hm)
  let G := gadgetMatrix n k q
  let B := G - Abar * R.map (Int.cast : ℤ → ZMod q)
  fun i j =>
    match e.symm j with
    | Sum.inl c => B i c
    | Sum.inr (Sum.inl c) => Abar i c
    | Sum.inr (Sum.inr c) => Apad i c

/-- Trapdoor integer basis `T ∈ ℤ ^ (m × m)` for `A = [G - Ā R | Ā | A_pad]`. -/
private def assembleTrapdoorBasis {n m q : ℕ} (hm : 6 * n * gadgetWidth q ≤ m)
    (Abar : Matrix (Fin n) (Fin (5 * n * gadgetWidth q)) (ZMod q))
    (R : Matrix (Fin (5 * n * gadgetWidth q)) (Fin (n * gadgetWidth q)) ℤ)
    (Apad : Matrix (Fin n) (Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q))) (ZMod q)) :
    Matrix (Fin m) (Fin m) ℤ :=
  let k := gadgetWidth q
  let e := splitFin3 (a := n * k) (b := 5 * n * k) (m := m) (nk_add_five_nk_le hm)
  let S := gadgetBasis n k q
  let W := gadgetNegLift (k := k) Abar
  let Wp := gadgetNegLift (k := k) Apad
  fun r c =>
    match e.symm r, e.symm c with
    | Sum.inl r1, Sum.inl c1 => S r1 c1
    | Sum.inr (Sum.inl r2), Sum.inl c1 => (R * S) r2 c1
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inl r1, Sum.inr (Sum.inl c2) => W r1 c2
    | Sum.inr (Sum.inl r2), Sum.inr (Sum.inl c2) => (if r2 = c2 then 1 else 0) + (R * W) r2 c2
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inl r1, Sum.inr (Sum.inr c3) => Wp r1 c3
    | Sum.inr (Sum.inl r2), Sum.inr (Sum.inr c3) => (R * Wp) r2 c3
    | Sum.inr (Sum.inr r3), Sum.inr (Sum.inr c3) => if r3 = c3 then 1 else 0

/-- Deterministic verification that `assembleTrapdoorBasis` is a `ℤ`-basis of
`Λ_q^⊥(assemblePublicMatrix)` for every `Ā`, `R`, `A_pad`. -/
private theorem isLatticeBasis_assemble {n m q : ℕ} [Fact (Nat.Prime q)]
    (hm : 6 * n * gadgetWidth q ≤ m)
    (Abar : Matrix (Fin n) (Fin (5 * n * gadgetWidth q)) (ZMod q))
    (R : Matrix (Fin (5 * n * gadgetWidth q)) (Fin (n * gadgetWidth q)) ℤ)
    (Apad : Matrix (Fin n) (Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q))) (ZMod q)) :
    IsLatticeBasis (assemblePublicMatrix hm Abar R Apad)
      (assembleTrapdoorBasis hm Abar R Apad) := by
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hq : 0 < q := by omega
  have _ : NeZero q := ⟨by omega⟩
  have hk : 0 < gadgetWidth q := gadgetWidth_pos hq2
  have hqk : q ≤ 2 ^ gadgetWidth q := le_two_pow_gadgetWidth q
  let e := splitFin3 (a := n * gadgetWidth q) (b := 5 * n * gadgetWidth q) (m := m)
    (nk_add_five_nk_le hm)
  let G := gadgetMatrix n (gadgetWidth q) q
  let S := gadgetBasis n (gadgetWidth q) q
  let W := gadgetNegLift (k := gadgetWidth q) Abar
  let Wp := gadgetNegLift (k := gadgetWidth q) Apad
  let RZ : Matrix (Fin (5 * n * gadgetWidth q)) (Fin (n * gadgetWidth q)) (ZMod q) := R.map Int.cast
  have hGS_basis : IsLatticeBasis G S := isLatticeBasis_gadget hk hq hqk
  have hGW : G * W.map (Int.cast : ℤ → ZMod q) = -Abar := gadgetMatrix_mul_gadgetNegLift hk Abar
  have hGWp : G * Wp.map (Int.cast : ℤ → ZMod q) = -Apad := gadgetMatrix_mul_gadgetNegLift hk Apad
  have hA_mulVec : ∀ y : Fin m → ℤ,
      assemblePublicMatrix hm Abar R Apad *ᵥ (fun j => (y j : ZMod q)) =
        (G - Abar * RZ) *ᵥ (fun j => (y (e (Sum.inl j)) : ZMod q)) +
        Abar *ᵥ (fun j => (y (e (Sum.inr (Sum.inl j))) : ZMod q)) +
        Apad *ᵥ (fun j => (y (e (Sum.inr (Sum.inr j))) : ZMod q)) := by
    intro y
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [assemblePublicMatrix, e, Equiv.symm_apply_apply, G, RZ]
    abel
  refine isLatticeBasis_mk (fun c => ?_) (fun y hy => ?_)
  · rw [mem_qAryPerpLattice_iff, hA_mulVec]
    cases hc : e.symm c with
    | inl c1 =>
      have h1 : (fun j => (assembleTrapdoorBasis hm Abar R Apad (e (Sum.inl j)) c : ZMod q)) =
          fun j => (S j c1 : ZMod q) := by
        funext j; simp [assembleTrapdoorBasis, e, hc, S]
      have h2 : (fun j => (assembleTrapdoorBasis hm Abar R Apad
            (e (Sum.inr (Sum.inl j))) c : ZMod q)) =
          RZ *ᵥ (fun j => (S j c1 : ZMod q)) := by
        funext j
        simp only [assembleTrapdoorBasis, e, hc, S, RZ, Equiv.symm_apply_apply, Matrix.mul_apply,
          Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      have h3 : (fun j => (assembleTrapdoorBasis hm Abar R Apad
            (e (Sum.inr (Sum.inr j))) c : ZMod q)) = 0 := by
        funext j; simp [assembleTrapdoorBasis, e, hc]
      rw [h1, h2, h3, Matrix.mulVec_zero, add_zero, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        sub_add_cancel]
      exact (mem_qAryPerpLattice_iff).mp (isLatticeBasis_cols_mem hGS_basis c1)
    | inr c23 =>
      cases c23 with
      | inl c2 =>
        have h1 : (fun j => (assembleTrapdoorBasis hm Abar R Apad (e (Sum.inl j)) c : ZMod q)) =
            fun j => (W j c2 : ZMod q) := by
          funext j; simp [assembleTrapdoorBasis, e, hc, W]
        have h2 : (fun j => (assembleTrapdoorBasis hm Abar R Apad
              (e (Sum.inr (Sum.inl j))) c : ZMod q)) =
            (fun j => if j = c2 then (1 : ZMod q) else 0) +
              RZ *ᵥ (fun j => (W j c2 : ZMod q)) := by
          funext j
          simp only [assembleTrapdoorBasis, e, hc, W, RZ, Equiv.symm_apply_apply, Pi.add_apply,
            Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_add,
            Int.cast_sum, Int.cast_mul]
          split_ifs <;> simp
        have h3 : (fun j => (assembleTrapdoorBasis hm Abar R Apad
              (e (Sum.inr (Sum.inr j))) c : ZMod q)) = 0 := by
          funext j; simp [assembleTrapdoorBasis, e, hc]
        rw [h1, h2, h3, Matrix.mulVec_zero, add_zero, Matrix.sub_mulVec, Matrix.mulVec_add,
          ← Matrix.mulVec_mulVec]
        have hGWc : G *ᵥ (fun j => (W j c2 : ZMod q)) = fun i => -Abar i c2 := by
          funext i
          have := congrFun (congrFun hGW i) c2
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        have hAe : Abar *ᵥ (fun j => if j = c2 then (1 : ZMod q) else 0) = fun i => Abar i c2 := by
          funext i
          simp [Matrix.mulVec, dotProduct]
        rw [hGWc, hAe]
        funext i; simp
      | inr c3 =>
        have h1 : (fun j => (assembleTrapdoorBasis hm Abar R Apad (e (Sum.inl j)) c : ZMod q)) =
            fun j => (Wp j c3 : ZMod q) := by
          funext j; simp [assembleTrapdoorBasis, e, hc, Wp]
        have h2 : (fun j => (assembleTrapdoorBasis hm Abar R Apad
              (e (Sum.inr (Sum.inl j))) c : ZMod q)) =
            RZ *ᵥ (fun j => (Wp j c3 : ZMod q)) := by
          funext j
          simp only [assembleTrapdoorBasis, e, hc, Wp, RZ, Equiv.symm_apply_apply, Matrix.mul_apply,
            Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
        have h3 : (fun j => (assembleTrapdoorBasis hm Abar R Apad
              (e (Sum.inr (Sum.inr j))) c : ZMod q)) =
            fun j => if j = c3 then (1 : ZMod q) else 0 := by
          funext j
          simp only [assembleTrapdoorBasis, e, hc, Equiv.symm_apply_apply]
          split_ifs <;> simp
        rw [h1, h2, h3, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
        have hGWpc : G *ᵥ (fun j => (Wp j c3 : ZMod q)) = fun i => -Apad i c3 := by
          funext i
          have := congrFun (congrFun hGWp i) c3
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        have hApe : Apad *ᵥ (fun j => if j = c3 then (1 : ZMod q) else 0) = fun i => Apad i c3 := by
          funext i
          simp [Matrix.mulVec, dotProduct]
        rw [hGWpc, hApe]
        funext i; simp
  · rw [mem_qAryPerpLattice_iff, hA_mulVec] at hy
    let y1 : Fin (n * gadgetWidth q) → ℤ := fun j => y (e (Sum.inl j))
    let y2 : Fin (5 * n * gadgetWidth q) → ℤ := fun j => y (e (Sum.inr (Sum.inl j)))
    let y3 : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)) → ℤ :=
      fun j => y (e (Sum.inr (Sum.inr j)))
    let z3 := y3
    let z2 := y2 - R *ᵥ y1
    let rem : Fin (n * gadgetWidth q) → ℤ := y1 - W *ᵥ z2 - Wp *ᵥ z3
    have hrem_mem : rem ∈ qAryPerpLattice G := by
      rw [mem_qAryPerpLattice_iff]
      have hcast_rem : (fun j => (rem j : ZMod q)) =
          (fun j => (y1 j : ZMod q)) -
          W.map Int.cast *ᵥ (fun j => (z2 j : ZMod q)) -
          Wp.map Int.cast *ᵥ (fun j => (z3 j : ZMod q)) := by
        funext j
        simp [rem, Matrix.mulVec, dotProduct]
      have hcast_z2 : (fun j => (z2 j : ZMod q)) =
          (fun j => (y2 j : ZMod q)) - RZ *ᵥ (fun j => (y1 j : ZMod q)) := by
        funext j
        simp [z2, RZ, Matrix.mulVec, dotProduct]
      rw [hcast_rem, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hGW, hGWp, Matrix.neg_mulVec, Matrix.neg_mulVec,
        sub_neg_eq_add, sub_neg_eq_add, hcast_z2, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      have hhy : G *ᵥ (fun j => (y1 j : ZMod q)) - (Abar * RZ) *ᵥ (fun j => (y1 j : ZMod q)) +
          Abar *ᵥ (fun j => (y2 j : ZMod q)) + Apad *ᵥ (fun j => (y3 j : ZMod q)) = 0 := by
        simpa [Matrix.sub_mulVec, y1, y2, y3] using hy
      funext i
      have hi := congrFun hhy i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      linear_combination hi
    obtain ⟨z1, hz1_eq, hz1_uniq⟩ := isLatticeBasis_existsUnique hGS_basis hrem_mem
    let T := assembleTrapdoorBasis hm Abar R Apad
    let z : Fin m → ℤ := fun c =>
      match e.symm c with
      | Sum.inl c1 => z1 c1
      | Sum.inr (Sum.inl c2) => z2 c2
      | Sum.inr (Sum.inr c3) => z3 c3
    have hT_mulVec : ∀ w : Fin m → ℤ,
        let w1 : Fin (n * gadgetWidth q) → ℤ := fun c => w (e (Sum.inl c))
        let w2 : Fin (5 * n * gadgetWidth q) → ℤ := fun c => w (e (Sum.inr (Sum.inl c)))
        let w3 : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)) → ℤ :=
          fun c => w (e (Sum.inr (Sum.inr c)))
        (∀ r1, (T *ᵥ w) (e (Sum.inl r1)) = (S *ᵥ w1 + W *ᵥ w2 + Wp *ᵥ w3) r1) ∧
        (∀ r2, (T *ᵥ w) (e (Sum.inr (Sum.inl r2))) =
          (w2 + R *ᵥ (S *ᵥ w1 + W *ᵥ w2 + Wp *ᵥ w3)) r2) ∧
        (∀ r3, (T *ᵥ w) (e (Sum.inr (Sum.inr r3))) = w3 r3) := by
      intro w w1 w2 w3
      refine ⟨fun r1 => ?_, fun r2 => ?_, fun r3 => ?_⟩
      · simp only [Matrix.mulVec, dotProduct]
        rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [T, assembleTrapdoorBasis, e, Equiv.symm_apply_apply, S, W, Wp, w1, w2, w3,
          Pi.add_apply, Matrix.mulVec, dotProduct]
        ring
      · simp only [Matrix.mulVec, dotProduct]
        rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [T, assembleTrapdoorBasis, e, Equiv.symm_apply_apply, S, W, Wp]
        have h1 : (∑ x : Fin (n * gadgetWidth q), (R * S) r2 x * w (e (Sum.inl x))) =
            (R *ᵥ (S *ᵥ w1)) r2 := by
          rw [Matrix.mulVec_mulVec]; rfl
        have h2 : (∑ x : Fin (5 * n * gadgetWidth q),
            ((if r2 = x then (1 : ℤ) else 0) + (R * W) r2 x) * w (e (Sum.inr (Sum.inl x)))) =
            w2 r2 + (R *ᵥ (W *ᵥ w2)) r2 := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single r2]
            · simp [w2]
            · intro x _ hx; simp [hx.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Matrix.mulVec_mulVec]; rfl
        have h3 : (∑ x : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)),
            (R * Wp) r2 x * w (e (Sum.inr (Sum.inr x)))) = (R *ᵥ (Wp *ᵥ w3)) r2 := by
          rw [Matrix.mulVec_mulVec]; rfl
        rw [h1, h2, h3, Matrix.mulVec_add, Matrix.mulVec_add]
        simp only [Pi.add_apply]
        ring
      · simp only [Matrix.mulVec, dotProduct]
        rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [T, assembleTrapdoorBasis, e, Equiv.symm_apply_apply, zero_mul,
          Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single r3]
        · simp [w3, e]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
    refine ⟨z, ?_, ?_⟩
    · have hTz := hT_mulVec z
      funext r
      have hr : r = e (e.symm r) := (e.apply_symm_apply r).symm
      rw [hr]
      cases e.symm r with
      | inl r1 =>
        rw [hTz.1 r1]
        have hz1' : (fun c => z (e (Sum.inl c))) = z1 := by funext c; simp [z]
        have hz2' : (fun c => z (e (Sum.inr (Sum.inl c)))) = z2 := by funext c; simp [z]
        have hz3' : (fun c => z (e (Sum.inr (Sum.inr c)))) = z3 := by funext c; simp [z]
        rw [hz1', hz2', hz3', hz1_eq]
        simp only [Pi.add_apply, rem, Pi.sub_apply, y1]
        ring
      | inr r23 =>
        cases r23 with
        | inl r2 =>
          rw [hTz.2.1 r2]
          have hz1' : (fun c => z (e (Sum.inl c))) = z1 := by funext c; simp [z]
          have hz2' : (fun c => z (e (Sum.inr (Sum.inl c)))) = z2 := by funext c; simp [z]
          have hz3' : (fun c => z (e (Sum.inr (Sum.inr c)))) = z3 := by funext c; simp [z]
          rw [hz1', hz2', hz3', hz1_eq]
          have htop : rem + W *ᵥ z2 + Wp *ᵥ z3 = y1 := by
            funext i; simp only [Pi.add_apply, rem, Pi.sub_apply]; ring
          rw [htop]
          simp only [Pi.add_apply, z2, Pi.sub_apply, y2]
          ring
        | inr r3 =>
          rw [hTz.2.2 r3]
          simp [z, z3, y3]
    · intro w hw
      have hTw := hT_mulVec w
      let w1 : Fin (n * gadgetWidth q) → ℤ := fun c => w (e (Sum.inl c))
      let w2 : Fin (5 * n * gadgetWidth q) → ℤ := fun c => w (e (Sum.inr (Sum.inl c)))
      let w3 : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)) → ℤ :=
        fun c => w (e (Sum.inr (Sum.inr c)))
      have hw3 : w3 = z3 := by
        funext r3
        have := congrFun hw (e (Sum.inr (Sum.inr r3)))
        rw [hTw.2.2 r3] at this
        exact this
      have htop : S *ᵥ w1 + W *ᵥ w2 + Wp *ᵥ w3 = y1 := by
        funext r1
        have := congrFun hw (e (Sum.inl r1))
        rw [hTw.1 r1] at this
        exact this
      have hw2 : w2 = z2 := by
        funext r2
        have := congrFun hw (e (Sum.inr (Sum.inl r2)))
        rw [hTw.2.1 r2, htop] at this
        simp only [Pi.add_apply] at this
        dsimp [z2, y2]
        linarith
      have hw1 : w1 = z1 := by
        apply hz1_uniq w1
        funext r1
        have := congrFun htop r1
        rw [hw2, hw3] at this
        simp only [Pi.add_apply] at this
        dsimp [rem]
        linarith
      funext c
      have hc : c = e (e.symm c) := (e.apply_symm_apply c).symm
      rw [hc]
      cases e.symm c with
      | inl c1 => simpa [z, w1] using congrFun hw1 c1
      | inr c23 =>
        cases c23 with
        | inl c2 => simpa [z, w2] using congrFun hw2 c2
        | inr c3 => simpa [z, w3] using congrFun hw3 c3

/-- Surjectivity of `assemblePublicMatrix`: every syndrome `u : Fin n → ZMod q` has a preimage
in `Λ_q^u(A)` (supported on the `j = 0` entries of the gadget block). -/
private theorem assemblePublicMatrix_surjective {n m q : ℕ} [Fact (Nat.Prime q)]
    (hm : 6 * n * gadgetWidth q ≤ m)
    (Abar : Matrix (Fin n) (Fin (5 * n * gadgetWidth q)) (ZMod q))
    (R : Matrix (Fin (5 * n * gadgetWidth q)) (Fin (n * gadgetWidth q)) ℤ)
    (Apad : Matrix (Fin n) (Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q))) (ZMod q))
    (u : Fin n → ZMod q) :
    (qArySyndromeCoset (assemblePublicMatrix hm Abar R Apad) u).Nonempty := by
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have _ : NeZero q := ⟨by omega⟩
  have hk : 0 < gadgetWidth q := gadgetWidth_pos hq2
  let e := splitFin3 (a := n * gadgetWidth q) (b := 5 * n * gadgetWidth q) (m := m)
    (nk_add_five_nk_le hm)
  let v1 : Fin (n * gadgetWidth q) → ℤ := fun j =>
    let p := finProdFinEquiv.symm j
    if p.2.val = 0 then ((u p.1).val : ℤ) else 0
  let v2 : Fin (5 * n * gadgetWidth q) → ℤ := R *ᵥ v1
  let v : Fin m → ℤ := fun j =>
    match e.symm j with
    | Sum.inl c => v1 c
    | Sum.inr (Sum.inl c) => v2 c
    | Sum.inr (Sum.inr _) => 0
  refine ⟨v, ?_⟩
  rw [mem_qArySyndromeCoset_iff]
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [assemblePublicMatrix, e, v, Equiv.symm_apply_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero, add_zero, Matrix.sub_apply]
  have hcancel : (∑ x : Fin (n * gadgetWidth q),
        (gadgetMatrix n (gadgetWidth q) q i x -
          (Abar * R.map (Int.cast : ℤ → ZMod q)) i x) * (v1 x : ZMod q)) +
      (∑ x : Fin (5 * n * gadgetWidth q), Abar i x * (v2 x : ZMod q)) =
      ∑ x : Fin (n * gadgetWidth q), gadgetMatrix n (gadgetWidth q) q i x * (v1 x : ZMod q) := by
    have h2 : (∑ x : Fin (5 * n * gadgetWidth q), Abar i x * (v2 x : ZMod q)) =
        ∑ x : Fin (n * gadgetWidth q),
          (Abar * R.map (Int.cast : ℤ → ZMod q)) i x * (v1 x : ZMod q) := by
      simp only [v2, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hcancel, ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp only [gadgetMatrix_apply_equiv, ↓reduceIte, pow_zero, Nat.cast_one, one_mul,
        v1, Equiv.symm_apply_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp only [v1, Equiv.symm_apply_apply, hr0, ↓reduceIte, Int.cast_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : i ≠ i' := hi'.symm
    simp [gadgetMatrix_apply_equiv, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Deterministic Gram–Schmidt norm bound for `assembleTrapdoorBasis` whenever all entries of `R`
have absolute value at most `1`: `gramSchmidtNorm T ≤ 8 * √(n * gadgetWidth q)`. -/
private theorem gramSchmidtNorm_assemble_le {n m q : ℕ} [Fact (Nat.Prime q)]
    (hn : 0 < n) (hm : 6 * n * gadgetWidth q ≤ m)
    (Abar : Matrix (Fin n) (Fin (5 * n * gadgetWidth q)) (ZMod q))
    (R : Matrix (Fin (5 * n * gadgetWidth q)) (Fin (n * gadgetWidth q)) ℤ)
    (hR : ∀ r c, |R r c| ≤ 1)
    (Apad : Matrix (Fin n) (Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q))) (ZMod q)) :
    gramSchmidtNorm (assembleTrapdoorBasis hm Abar R Apad) ≤
      8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := by
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hq : 0 < q := by omega
  have hk : 0 < gadgetWidth q := gadgetWidth_pos hq2
  have hqk : q ≤ 2 ^ gadgetWidth q := le_two_pow_gadgetWidth q
  let T := assembleTrapdoorBasis hm Abar R Apad
  let e := splitFin3 (a := n * gadgetWidth q) (b := 5 * n * gadgetWidth q) (m := m)
    (nk_add_five_nk_le hm)
  let S := gadgetBasis n (gadgetWidth q) q
  let W := gadgetNegLift (k := gadgetWidth q) Abar
  let Wp := gadgetNegLift (k := gadgetWidth q) Apad
  have hbound_nn : 0 ≤ 8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := by positivity
  rw [gramSchmidtNorm_le_iff _ hbound_nn, gramSchmidtCols_eq]
  -- Helper: any vector in `ℝ^(n*k)` is a linear combination of the columns of `S`.
  have hS_li : LinearIndependent ℝ (colVecs S) :=
    colVecs_linearIndependent_of_isLatticeBasis hq (isLatticeBasis_gadget hk hq hqk)
  have hS_span : ∀ v : EuclideanSpace ℝ (Fin (n * gadgetWidth q)),
      ∃ α : Fin (n * gadgetWidth q) → ℝ, ∑ l : Fin (n * gadgetWidth q), α l • colVecs S l = v := by
    intro v
    have htop : Submodule.span ℝ (Set.range (colVecs S)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hS_li).trans (by simp))
    have hmem : v ∈ Submodule.span ℝ (Set.range (colVecs S)) := by rw [htop]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    refine ⟨fun l => f l, ?_⟩
    simpa [Finsupp.sum_fintype] using hf
  -- Helper: linear combination of first `n*k` columns of `T` maps `v` to `[v; R *ᵥ v; 0]`.
  have hT_comb : ∀ (α : Fin (n * gadgetWidth q) → ℝ) (v : Fin (n * gadgetWidth q) → ℝ),
      (∀ r1, ∑ l : Fin (n * gadgetWidth q), α l * (S r1 l : ℝ) = v r1) →
      ∀ r : Fin m, (∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l))).ofLp r =
        match e.symm r with
        | Sum.inl r1 => v r1
        | Sum.inr (Sum.inl r2) => ∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1
        | Sum.inr (Sum.inr _) => 0 := by
    intro α v hv r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      colVecs_apply]
    cases hr : e.symm r with
    | inl r1 =>
      calc ∑ l : Fin (n * gadgetWidth q), α l * (T r (e (Sum.inl l)) : ℝ)
          = ∑ l : Fin (n * gadgetWidth q), α l * (S r1 l : ℝ) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              simp [T, assembleTrapdoorBasis, e, hr, S]
        _ = v r1 := hv r1
    | inr r23 =>
      cases r23 with
      | inl r2 =>
        calc ∑ l : Fin (n * gadgetWidth q), α l * (T r (e (Sum.inl l)) : ℝ)
            = ∑ l : Fin (n * gadgetWidth q),
                α l * ∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * (S c1 l : ℝ) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                simp [T, assembleTrapdoorBasis, e, hr, S, Matrix.mul_apply]
          _ = ∑ c1 : Fin (n * gadgetWidth q),
                (R r2 c1 : ℝ) * ∑ l : Fin (n * gadgetWidth q), α l * (S c1 l : ℝ) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1 := by
                refine Finset.sum_congr rfl fun c1 _ => by rw [hv c1]
      | inr r3 =>
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [T, assembleTrapdoorBasis, e, hr]
  -- Helper: bound `‖w‖ ≤ 8 * √(n * k)` for `w = [v; R *ᵥ v; 0]` with `‖v‖₁ ≤ 3`, `‖v‖² ≤ 5`.
  have hnorm_of_l1_l2 : ∀ (w : EuclideanSpace ℝ (Fin m)) (v : Fin (n * gadgetWidth q) → ℝ),
      (∀ r : Fin m, w.ofLp r =
        match e.symm r with
        | Sum.inl r1 => v r1
        | Sum.inr (Sum.inl r2) => ∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1
        | Sum.inr (Sum.inr _) => 0) →
      (∑ c1 : Fin (n * gadgetWidth q), |v c1|) ≤ 3 →
      (∑ c1 : Fin (n * gadgetWidth q), (v c1) ^ 2) ≤ 5 →
      ‖w‖ ≤ 8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := by
    intro w v hw hl1 hl2
    have hsq : ‖w‖ ^ 2 ≤ (8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hw]
      rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, add_zero]
      have hmid : (∑ r2 : Fin (5 * n * gadgetWidth q),
            (∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1) ^ 2) ≤
          9 * ((5 * n * gadgetWidth q : ℕ) : ℝ) := by
        calc ∑ r2 : Fin (5 * n * gadgetWidth q),
              (∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1) ^ 2
            ≤ ∑ _r2 : Fin (5 * n * gadgetWidth q), (9 : ℝ) := by
              refine Finset.sum_le_sum fun r2 _ => ?_
              have habs : |∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1| ≤ 3 := by
                calc |∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1|
                    ≤ ∑ c1 : Fin (n * gadgetWidth q), |(R r2 c1 : ℝ) * v c1| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ c1 : Fin (n * gadgetWidth q), |v c1| := by
                      refine Finset.sum_le_sum fun c1 _ => ?_
                      rw [abs_mul]
                      have hRc : |(R r2 c1 : ℝ)| ≤ 1 := by exact_mod_cast hR r2 c1
                      nlinarith [abs_nonneg (v c1)]
                  _ ≤ 3 := hl1
              have hsq9 : (∑ c1 : Fin (n * gadgetWidth q), (R r2 c1 : ℝ) * v c1) ^ 2 ≤ 3 ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg _) habs 2
                simpa [sq_abs] using this
              linarith
          _ = 9 * ((5 * n * gadgetWidth q : ℕ) : ℝ) := by simp [mul_comm]
      have hnk1 : (1 : ℝ) ≤ ((n * gadgetWidth q : ℕ) : ℝ) := by
        have : 1 ≤ n * gadgetWidth q := Nat.mul_pos hn hk
        exact_mod_cast this
      have hrhs : (8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ)) ^ 2 =
          64 * ((n * gadgetWidth q : ℕ) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      have hcast5 : ((5 * n * gadgetWidth q : ℕ) : ℝ) = 5 * ((n * gadgetWidth q : ℕ) : ℝ) := by
        push_cast; ring
      rw [hrhs]
      rw [hcast5] at hmid
      linarith
    nlinarith [norm_nonneg w, hbound_nn]
  -- Now bound each column `j : Fin m` of `T`.
  intro j
  have h1_le : (1 : ℝ) ≤ 8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := by
    have hnk1 : (1 : ℝ) ≤ ((n * gadgetWidth q : ℕ) : ℝ) := by
      have : 1 ≤ n * gadgetWidth q := Nat.mul_pos hn hk
      exact_mod_cast this
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := Real.sqrt_le_sqrt hnk1
    linarith
  cases hj : e.symm j with
  | inl c1 =>
    rcases hc1 : finProdFinEquiv.symm c1 with ⟨ic, jc⟩
    have hc1_eq : c1 = finProdFinEquiv (ic, jc) := by
      rw [← hc1, finProdFinEquiv.apply_symm_apply]
    by_cases hclt : jc.val + 1 < gadgetWidth q
    · -- Gadget column `jc < k - 1`: `s_c = 2 e_c - e_{c+1}` has `‖s_c‖₁ = 3, ‖s_c‖² = 5`.
      have hle := norm_gramSchmidt_le_sub_sum (colVecs T) j 0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at hle
      refine hle.trans (hnorm_of_l1_l2 (colVecs T j) (fun r1 => (S r1 c1 : ℝ)) ?_ ?_ ?_)
      · intro r
        simp only [colVecs_apply]
        cases hr : e.symm r with
        | inl r1 => simp [T, assembleTrapdoorBasis, e, hr, hj, S]
        | inr r23 =>
          cases r23 with
          | inl r2 =>
            simp [T, assembleTrapdoorBasis, e, hr, hj, S, Matrix.mul_apply]
          | inr r3 => simp [T, assembleTrapdoorBasis, e, hr, hj]
      · -- `∑ |S r1 c1| = 3`
        rw [hc1_eq, ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ic]
        · let c1_next : Fin (gadgetWidth q) := ⟨jc.val + 1, hclt⟩
          have hne : c1_next ≠ jc := fun h => by
            have := congrArg Fin.val h; dsimp [c1_next] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jc),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1_next⟩)]
          have hrest : ∑ r ∈ (Finset.univ.erase jc).erase c1_next,
              |(S (finProdFinEquiv (ic, r)) (finProdFinEquiv (ic, jc)) : ℝ)| = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hr1 : r ≠ c1_next := Finset.ne_of_mem_erase hr
            have hr0 : r ≠ jc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            have hv0 : r.val ≠ jc.val := fun h => hr0 (Fin.ext h)
            have hv1 : r.val ≠ jc.val + 1 := fun h => hr1 (Fin.ext h)
            simp [S, gadgetBasis_apply_equiv, gadgetBasis1D_apply, hclt, hv0, hv1]
          rw [hrest, add_zero]
          have heq_val : c1_next.val = jc.val + 1 := rfl
          simp [S, gadgetBasis_apply_equiv, gadgetBasis1D_apply, hclt, heq_val]
          norm_num
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [S, gadgetBasis_apply_equiv, hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · -- `∑ (S r1 c1)^2 = 5`
        rw [hc1_eq, ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ic]
        · let c1_next : Fin (gadgetWidth q) := ⟨jc.val + 1, hclt⟩
          have hne : c1_next ≠ jc := fun h => by
            have := congrArg Fin.val h; dsimp [c1_next] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jc),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1_next⟩)]
          have hrest : ∑ r ∈ (Finset.univ.erase jc).erase c1_next,
              (S (finProdFinEquiv (ic, r)) (finProdFinEquiv (ic, jc)) : ℝ) ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hr1 : r ≠ c1_next := Finset.ne_of_mem_erase hr
            have hr0 : r ≠ jc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            have hv0 : r.val ≠ jc.val := fun h => hr0 (Fin.ext h)
            have hv1 : r.val ≠ jc.val + 1 := fun h => hr1 (Fin.ext h)
            simp [S, gadgetBasis_apply_equiv, gadgetBasis1D_apply, hclt, hv0, hv1]
          rw [hrest, add_zero]
          have heq_val : c1_next.val = jc.val + 1 := rfl
          simp [S, gadgetBasis_apply_equiv, gadgetBasis1D_apply, hclt, heq_val]
          norm_num
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [S, gadgetBasis_apply_equiv, hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
    · -- Last column `jc = k - 1` of block `ic`: project onto `(q / ‖g‖²) • g` in block `ic`.
      let gNormSq : ℝ := ((4 : ℝ) ^ gadgetWidth q - 1) / 3
      have hgNormSq_eq : (∑ r : Fin (gadgetWidth q), ((2 : ℝ) ^ r.val) ^ 2) = gNormSq :=
        sum_pow_four_real (gadgetWidth q)
      have h4k_ge : (4 : ℝ) ^ (gadgetWidth q - 1) ≤ gNormSq := by
        dsimp [gNormSq]
        have h4k : (4 : ℝ) ^ gadgetWidth q = 4 * (4 : ℝ) ^ (gadgetWidth q - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        have h1le : (1 : ℝ) ≤ (4 : ℝ) ^ (gadgetWidth q - 1) := one_le_pow₀ (by norm_num)
        linarith
      have hgNormSq_pos : 0 < gNormSq := lt_of_lt_of_le (by positivity) h4k_ge
      let w1D : Fin (gadgetWidth q) → ℝ := fun r =>
        (gadgetBasis1D (gadgetWidth q) q r jc : ℝ) - ((q : ℝ) / gNormSq) * (2 : ℝ) ^ r.val
      have hw1D_orth : (∑ r : Fin (gadgetWidth q), (2 : ℝ) ^ r.val * w1D r) = 0 := by
        simp_rw [w1D, mul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ r : Fin (gadgetWidth q),
            (2 : ℝ) ^ r.val * (gadgetBasis1D (gadgetWidth q) q r jc : ℝ)) = (q : ℝ) := by
          have hint := gadgetVec_dot_gadgetBasis1D hk hqk jc
          simp only [hclt, ↓reduceIte] at hint
          have hcast := congrArg (Int.cast (R := ℝ)) hint
          simpa using hcast
        have h2 : (∑ r : Fin (gadgetWidth q),
            (2 : ℝ) ^ r.val * (((q : ℝ) / gNormSq) * (2 : ℝ) ^ r.val)) = (q : ℝ) := by
          have hpull : (∑ r : Fin (gadgetWidth q),
                (2 : ℝ) ^ r.val * (((q : ℝ) / gNormSq) * (2 : ℝ) ^ r.val)) =
              ((q : ℝ) / gNormSq) * ∑ r : Fin (gadgetWidth q), ((2 : ℝ) ^ r.val) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hpull, hgNormSq_eq, div_mul_cancel₀ _ hgNormSq_pos.ne']
        rw [h1, h2, sub_self]
      let coords1D := gadgetKernelCoords (R := ℝ) (gadgetWidth q) w1D
      let coeffFull : Fin m → ℝ := fun l =>
        match e.symm l with
        | Sum.inl cl =>
          let pl := finProdFinEquiv.symm cl
          if pl.1 = ic then coords1D pl.2 else 0
        | _ => 0
      have hle := norm_gramSchmidt_le_sub_sum (colVecs T) j coeffFull
      let vTarget : Fin (n * gadgetWidth q) → ℝ := fun r1 =>
        let pr := finProdFinEquiv.symm r1
        if pr.1 = ic then ((q : ℝ) / gNormSq) * (2 : ℝ) ^ pr.2.val else 0
      have hsum_all_eq_Iio :
          (∑ l ∈ Finset.Iio j, coeffFull l • colVecs T l) =
            ∑ l : Fin (n * gadgetWidth q),
              (coeffFull (e (Sum.inl l))) • colVecs T (e (Sum.inl l)) := by
        have h1 : (∑ l : Fin m, if l < j then coeffFull l • colVecs T l else 0) =
            ∑ l : Fin m, coeffFull l • colVecs T l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hlj : l < j
          · simp [hlj]
          · simp only [hlj, ↓reduceIte]
            suffices h0 : coeffFull l = 0 by simp [h0]
            cases hl : e.symm l with
            | inl cl =>
              simp only [coeffFull, hl]
              rcases hcl : finProdFinEquiv.symm cl with ⟨il, jl⟩
              simp only
              split_ifs with hp
              · by_cases hlt : jl.val + 1 < gadgetWidth q
                · exfalso
                  apply hlj
                  have hl_val : l.val = cl.val := by
                    have := congrArg Fin.val (e.apply_symm_apply l)
                    rw [hl] at this
                    rw [← this]; exact splitFin3_inl_val _ cl
                  have hj_val : j.val = c1.val := by
                    have := congrArg Fin.val (e.apply_symm_apply j)
                    rw [hj] at this
                    rw [← this]; exact splitFin3_inl_val _ c1
                  have hcl_eq : cl = finProdFinEquiv (il, jl) := by
                    rw [← hcl, finProdFinEquiv.apply_symm_apply]
                  have hcl_val : cl.val = il.val * gadgetWidth q + jl.val := by
                    rw [hcl_eq]; simp [finProdFinEquiv]; ring
                  have hc1_val : c1.val = ic.val * gadgetWidth q + jc.val := by
                    rw [hc1_eq]; simp [finProdFinEquiv]; ring
                  have hlt' : jl.val < jc.val := by have := jc.isLt; omega
                  change l.val < j.val
                  rw [hl_val, hj_val, hcl_val, hc1_val, hp]
                  omega
                · exact gadgetKernelCoords_eq_zero_of_not_lt w1D hlt
              · rfl
            | inr _ => simp [coeffFull, hl]
        rw [← Finset.sum_filter, show Finset.univ.filter (fun l : Fin m => l < j) = Finset.Iio j by
          ext l; simp] at h1
        rw [h1, ← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hz2 : (∑ x : Fin (5 * n * gadgetWidth q),
            coeffFull (e (Sum.inr (Sum.inl x))) • colVecs T (e (Sum.inr (Sum.inl x)))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [coeffFull]
        have hz3 : (∑ x : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)),
            coeffFull (e (Sum.inr (Sum.inr x))) • colVecs T (e (Sum.inr (Sum.inr x)))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [coeffFull]
        rw [hz2, hz3, add_zero, add_zero]
      have hcomb_v : ∀ r1 : Fin (n * gadgetWidth q),
          (∑ l : Fin (n * gadgetWidth q), coeffFull (e (Sum.inl l)) * (S r1 l : ℝ)) =
            (S r1 c1 : ℝ) - vTarget r1 := by
        intro r1
        rcases hr1 : finProdFinEquiv.symm r1 with ⟨ir, jr⟩
        have hr1_eq : r1 = finProdFinEquiv (ir, jr) := by
          rw [← hr1, finProdFinEquiv.apply_symm_apply]
        rw [hr1_eq, hc1_eq, ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ic]
        · by_cases hrp : ir = ic
          · subst hrp
            have hkern := gadgetBasis1D_mulVec_kernel (R := ℝ) (q := q) w1D hw1D_orth jr
            have heq : (∑ c : Fin (gadgetWidth q),
                coeffFull (e (Sum.inl (finProdFinEquiv (ir, c)))) *
                (S (finProdFinEquiv (ir, jr)) (finProdFinEquiv (ir, c)) : ℝ)) =
                ∑ c : Fin (gadgetWidth q), (gadgetBasis1D (gadgetWidth q) q jr c : ℝ) *
                  coords1D c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [coeffFull, Equiv.symm_apply_apply, ↓reduceIte, S,
                gadgetBasis_apply_equiv, mul_comm]
            rw [heq, hkern]
            simp only [w1D, S, gadgetBasis_apply_equiv, ↓reduceIte, vTarget,
              Equiv.symm_apply_apply]
          · have h0 : (∑ c : Fin (gadgetWidth q),
                coeffFull (e (Sum.inl (finProdFinEquiv (ic, c)))) *
                (S (finProdFinEquiv (ir, jr)) (finProdFinEquiv (ic, c)) : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun c _ => ?_
              simp only [S, gadgetBasis_apply_equiv, hrp, ↓reduceIte, Int.cast_zero, mul_zero]
            rw [h0]
            simp only [S, gadgetBasis_apply_equiv, hrp, ↓reduceIte, Int.cast_zero, vTarget,
              Equiv.symm_apply_apply, sub_zero]
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun c _ => ?_
          simp only [coeffFull, Equiv.symm_apply_apply, hi', ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_all_eq_Iio] at hle
      refine hle.trans (hnorm_of_l1_l2 _ vTarget ?_ ?_ ?_)
      · intro r
        simp only [WithLp.ofLp_sub, Pi.sub_apply, colVecs_apply]
        rw [hT_comb (fun l => coeffFull (e (Sum.inl l))) (fun r1 => (S r1 c1 : ℝ) - vTarget r1)
          hcomb_v r]
        cases hr : e.symm r with
        | inl r1 =>
          simp only [T, assembleTrapdoorBasis, e, hr, hj, S]
          ring
        | inr r23 =>
          cases r23 with
          | inl r2 =>
            simp only [T, assembleTrapdoorBasis, e, hr, hj, S, Matrix.mul_apply, Int.cast_sum,
              Int.cast_mul, mul_sub, Finset.sum_sub_distrib]
            ring
          | inr r3 =>
            simp [T, assembleTrapdoorBasis, e, hr, hj]
      · -- `‖vTarget‖₁ = 3 * q / (2^k + 1) ≤ 3`
        rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ic]
        · have hsum : (∑ r : Fin (gadgetWidth q), |vTarget (finProdFinEquiv (ic, r))|) =
              ((q : ℝ) / gNormSq) * ((2 : ℝ) ^ gadgetWidth q - 1) := by
            calc ∑ r : Fin (gadgetWidth q), |vTarget (finProdFinEquiv (ic, r))|
                = ∑ r : Fin (gadgetWidth q), ((q : ℝ) / gNormSq) * (2 : ℝ) ^ r.val := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    simp only [vTarget, Equiv.symm_apply_apply, ↓reduceIte]
                    exact abs_of_nonneg (by positivity)
              _ = ((q : ℝ) / gNormSq) * ∑ r : Fin (gadgetWidth q), (2 : ℝ) ^ r.val :=
                  (Finset.mul_sum _ _ _).symm
              _ = ((q : ℝ) / gNormSq) * ((2 : ℝ) ^ gadgetWidth q - 1) := by rw [sum_pow_two_real]
          rw [hsum]
          have hfact : (4 : ℝ) ^ gadgetWidth q - 1 =
              ((2 : ℝ) ^ gadgetWidth q - 1) * ((2 : ℝ) ^ gadgetWidth q + 1) := by
            have h4 : (4 : ℝ) ^ gadgetWidth q = ((2 : ℝ) ^ gadgetWidth q) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4]; ring
          have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ gadgetWidth q := by
            have : 2 ≤ 2 ^ gadgetWidth q := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ gadgetWidth q := Nat.pow_le_pow_right (by norm_num) hk
            have : (2 : ℝ) ≤ (2 : ℝ) ^ gadgetWidth q := by exact_mod_cast this
            linarith
          have hqR : (q : ℝ) ≤ (2 : ℝ) ^ gadgetWidth q := by exact_mod_cast hqk
          have hsimp : ((q : ℝ) / gNormSq) * ((2 : ℝ) ^ gadgetWidth q - 1) =
              3 * (q : ℝ) / ((2 : ℝ) ^ gadgetWidth q + 1) := by
            dsimp [gNormSq]
            rw [hfact]
            have hne1 : (2 : ℝ) ^ gadgetWidth q - 1 ≠ 0 := by linarith
            have hne2 : (2 : ℝ) ^ gadgetWidth q + 1 ≠ 0 := by linarith
            field_simp
          rw [hsimp, div_le_iff₀ (by linarith)]
          linarith
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [vTarget, Equiv.symm_apply_apply, hi', ↓reduceIte, abs_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · -- `‖vTarget‖² = q² / gNormSq ≤ 4 ≤ 5`
        rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ic]
        · have hsum : (∑ r : Fin (gadgetWidth q), (vTarget (finProdFinEquiv (ic, r))) ^ 2) =
              (q : ℝ) ^ 2 / gNormSq := by
            calc ∑ r : Fin (gadgetWidth q), (vTarget (finProdFinEquiv (ic, r))) ^ 2
                = ((q : ℝ) / gNormSq) ^ 2 * ∑ r : Fin (gadgetWidth q), ((2 : ℝ) ^ r.val) ^ 2 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    simp only [vTarget, Equiv.symm_apply_apply, ↓reduceIte]
                    ring
              _ = ((q : ℝ) / gNormSq) ^ 2 * gNormSq := by rw [hgNormSq_eq]
              _ = (q : ℝ) ^ 2 / gNormSq := by field_simp [hgNormSq_pos.ne']
          rw [hsum, div_le_iff₀ hgNormSq_pos]
          have hqR : (q : ℝ) ≤ (2 : ℝ) ^ gadgetWidth q := by exact_mod_cast hqk
          have hq2_le : (q : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ (gadgetWidth q - 1) := by
            calc (q : ℝ) ^ 2 ≤ ((2 : ℝ) ^ gadgetWidth q) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hqR 2
              _ = (4 : ℝ) ^ gadgetWidth q := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
              _ = 4 * (4 : ℝ) ^ (gadgetWidth q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
          linarith
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [vTarget, Equiv.symm_apply_apply, hi', ↓reduceIte,
            zero_pow (by norm_num : 2 ≠ 0)]
        · intro h; exact (h (Finset.mem_univ _)).elim
  | inr c23 =>
    cases c23 with
    | inl c2 =>
      obtain ⟨α, hα⟩ := hS_span (intVecToEuclidean (fun r1 => W r1 c2))
      have hα_coord : ∀ r1 : Fin (n * gadgetWidth q),
          ∑ l : Fin (n * gadgetWidth q), α l * (S r1 l : ℝ) = (W r1 c2 : ℝ) := by
        intro r1
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (n * gadgetWidth q)) => v.ofLp r1) hα
        simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          colVecs_apply, intVecToEuclidean_apply] using this
      let coeffFull : Fin m → ℝ := fun l =>
        match e.symm l with
        | Sum.inl cl => α cl
        | _ => 0
      have hle := norm_gramSchmidt_le_sub_sum (colVecs T) j coeffFull
      have hsum_eq : (∑ l ∈ Finset.Iio j, coeffFull l • colVecs T l) =
          ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l)) := by
        have h1 : (∑ l : Fin m, if l < j then coeffFull l • colVecs T l else 0) =
            ∑ l : Fin m, coeffFull l • colVecs T l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hlj : l < j
          · simp [hlj]
          · simp only [hlj, ↓reduceIte]
            suffices h0 : coeffFull l = 0 by simp [h0]
            cases hl : e.symm l with
            | inl cl =>
              exfalso
              apply hlj
              have hl_val : l.val = cl.val := by
                have := congrArg Fin.val (e.apply_symm_apply l)
                rw [hl] at this; rw [← this]; exact splitFin3_inl_val _ cl
              have hj_val : j.val = n * gadgetWidth q + c2.val := by
                have := congrArg Fin.val (e.apply_symm_apply j)
                rw [hj] at this; rw [← this]; exact splitFin3_inr_inl_val _ c2
              change l.val < j.val
              omega
            | inr _ => simp [coeffFull, hl]
        rw [← Finset.sum_filter, show Finset.univ.filter (fun l : Fin m => l < j) = Finset.Iio j by
          ext l; simp] at h1
        rw [h1, ← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hz2 : (∑ x : Fin (5 * n * gadgetWidth q),
            coeffFull (e (Sum.inr (Sum.inl x))) • colVecs T (e (Sum.inr (Sum.inl x)))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [coeffFull]
        have hz3 : (∑ x : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)),
            coeffFull (e (Sum.inr (Sum.inr x))) • colVecs T (e (Sum.inr (Sum.inr x)))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [coeffFull]
        rw [hz2, hz3, add_zero, add_zero]
        refine Finset.sum_congr rfl fun l _ => by simp [coeffFull]
      rw [hsum_eq] at hle
      have hnorm1 :
          ‖colVecs T j - ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l))‖ = 1 := by
        have hsq :
            ‖colVecs T j -
              ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single j]
          · simp only [WithLp.ofLp_sub, Pi.sub_apply, colVecs_apply]
            rw [hT_comb α (fun r1 => (W r1 c2 : ℝ)) hα_coord j]
            simp [T, assembleTrapdoorBasis, e, hj, W, Matrix.mul_apply]
          · intro r _ hrj
            simp only [WithLp.ofLp_sub, Pi.sub_apply, colVecs_apply]
            rw [hT_comb α (fun r1 => (W r1 c2 : ℝ)) hα_coord r]
            cases hr : e.symm r with
            | inl r1 => simp [T, assembleTrapdoorBasis, e, hr, hj, W]
            | inr r23 =>
              cases r23 with
              | inl r2 =>
                have hne : r2 ≠ c2 := fun h => hrj (e.symm.injective (by rw [hr, hj, h]))
                simp [T, assembleTrapdoorBasis, e, hr, hj, W, hne, Matrix.mul_apply]
              | inr r3 => simp [T, assembleTrapdoorBasis, e, hr, hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        nlinarith [norm_nonneg (colVecs T j -
          ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l)))]
      rw [hnorm1] at hle
      exact hle.trans h1_le
    | inr c3 =>
      obtain ⟨α, hα⟩ := hS_span (intVecToEuclidean (fun r1 => Wp r1 c3))
      have hα_coord : ∀ r1 : Fin (n * gadgetWidth q),
          ∑ l : Fin (n * gadgetWidth q), α l * (S r1 l : ℝ) = (Wp r1 c3 : ℝ) := by
        intro r1
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (n * gadgetWidth q)) => v.ofLp r1) hα
        simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          colVecs_apply, intVecToEuclidean_apply] using this
      let coeffFull : Fin m → ℝ := fun l =>
        match e.symm l with
        | Sum.inl cl => α cl
        | _ => 0
      have hle := norm_gramSchmidt_le_sub_sum (colVecs T) j coeffFull
      have hsum_eq : (∑ l ∈ Finset.Iio j, coeffFull l • colVecs T l) =
          ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l)) := by
        have h1 : (∑ l : Fin m, if l < j then coeffFull l • colVecs T l else 0) =
            ∑ l : Fin m, coeffFull l • colVecs T l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hlj : l < j
          · simp [hlj]
          · simp only [hlj, ↓reduceIte]
            suffices h0 : coeffFull l = 0 by simp [h0]
            cases hl : e.symm l with
            | inl cl =>
              exfalso
              apply hlj
              have hl_val : l.val = cl.val := by
                have := congrArg Fin.val (e.apply_symm_apply l)
                rw [hl] at this; rw [← this]; exact splitFin3_inl_val _ cl
              have hj_val : j.val = n * gadgetWidth q + 5 * n * gadgetWidth q + c3.val := by
                have := congrArg Fin.val (e.apply_symm_apply j)
                rw [hj] at this; rw [← this]; exact splitFin3_inr_inr_val _ c3
              change l.val < j.val
              omega
            | inr _ => simp [coeffFull, hl]
        rw [← Finset.sum_filter, show Finset.univ.filter (fun l : Fin m => l < j) = Finset.Iio j by
          ext l; simp] at h1
        rw [h1, ← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hz2 : (∑ x : Fin (5 * n * gadgetWidth q),
            coeffFull (e (Sum.inr (Sum.inl x))) • colVecs T (e (Sum.inr (Sum.inl x)))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [coeffFull]
        have hz3 : (∑ x : Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q)),
            coeffFull (e (Sum.inr (Sum.inr x))) • colVecs T (e (Sum.inr (Sum.inr x)))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [coeffFull]
        rw [hz2, hz3, add_zero, add_zero]
        refine Finset.sum_congr rfl fun l _ => by simp [coeffFull]
      rw [hsum_eq] at hle
      have hnorm1 :
          ‖colVecs T j - ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l))‖ = 1 := by
        have hsq :
            ‖colVecs T j -
              ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single j]
          · simp only [WithLp.ofLp_sub, Pi.sub_apply, colVecs_apply]
            rw [hT_comb α (fun r1 => (Wp r1 c3 : ℝ)) hα_coord j]
            simp [T, assembleTrapdoorBasis, e, hj]
          · intro r _ hrj
            simp only [WithLp.ofLp_sub, Pi.sub_apply, colVecs_apply]
            rw [hT_comb α (fun r1 => (Wp r1 c3 : ℝ)) hα_coord r]
            cases hr : e.symm r with
            | inl r1 => simp [T, assembleTrapdoorBasis, e, hr, hj, Wp]
            | inr r23 =>
              cases r23 with
              | inl r2 =>
                simp [T, assembleTrapdoorBasis, e, hr, hj, Wp, Matrix.mul_apply]
              | inr r3 =>
                have hne : r3 ≠ c3 := fun h => hrj (e.symm.injective (by rw [hr, hj, h]))
                simp [T, assembleTrapdoorBasis, e, hr, hj, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        nlinarith [norm_nonneg (colVecs T j -
          ∑ l : Fin (n * gadgetWidth q), α l • colVecs T (e (Sum.inl l)))]
      rw [hnorm1] at hle
      exact hle.trans h1_le

/-! ### `TrapGen` Algorithm and Statistical Closeness to Uniform -/

/-- **Micciancio–Peikert / Alwen–Peikert `TrapGen` algorithm (`Lemma 1`, bullet 1,
`main.tex:225`)**: samples `Ā ← U`, `R ← ternary`, `A_pad ← U`, and outputs `(A, T_A)` where `A`
is statistically within `2 ^ (-n)` of uniform and `T_A` is a `ℤ`-basis of `Λ_q^⊥(A)` with
`gramSchmidtNorm T_A ≤ 8 * √(n * gadgetWidth q)`. -/
noncomputable def trapGen (n m q : ℕ) [Fact (Nat.Prime q)]
    (hm : 6 * n * gadgetWidth q ≤ m) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin m) (Fin m) ℤ) :=
  (PMF.uniformOfFintype (Matrix (Fin n) (Fin (5 * n * gadgetWidth q)) (ZMod q))).bind fun Abar =>
    (sampleTernaryMatrix (5 * n * gadgetWidth q) (n * gadgetWidth q)).bind fun R =>
      (PMF.uniformOfFintype
          (Matrix (Fin n) (Fin (m - (n * gadgetWidth q + 5 * n * gadgetWidth q))) (ZMod q))).map
        fun Apad =>
          (assemblePublicMatrix hm Abar R Apad, assembleTrapdoorBasis hm Abar R Apad)

/-- Every `(A, T_A)` in the support of `trapGen` is a `ℤ`-basis of `Λ_q^⊥(A)`. -/
theorem trapGen_support_isLatticeBasis {n m q : ℕ} [Fact (Nat.Prime q)]
    (hm : 6 * n * gadgetWidth q ≤ m)
    {p : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin m) (Fin m) ℤ}
    (hp : p ∈ (trapGen n m q hm).support) :
    IsLatticeBasis p.1 p.2 := by
  simp only [trapGen, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨Abar, _, R, _, Apad, _, rfl⟩ := hp
  exact isLatticeBasis_assemble hm Abar R Apad

/-- Every public matrix `A` in the support of `trapGen` is surjective onto `ZMod q ^ n`
(so every syndrome coset `Λ_q^u(A)` is nonempty). -/
theorem trapGen_support_surjective {n m q : ℕ} [Fact (Nat.Prime q)]
    (hm : 6 * n * gadgetWidth q ≤ m)
    {p : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin m) (Fin m) ℤ}
    (hp : p ∈ (trapGen n m q hm).support) (u : Fin n → ZMod q) :
    (qArySyndromeCoset p.1 u).Nonempty := by
  simp only [trapGen, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨Abar, _, R, _, Apad, _, rfl⟩ := hp
  exact assemblePublicMatrix_surjective hm Abar R Apad u

/-- Every trapdoor basis `T_A` in the support of `trapGen` has Gram–Schmidt norm at most
`8 * √(n * gadgetWidth q) = O(√(n log q))`. -/
theorem trapGen_support_gramSchmidtNorm_le {n m q : ℕ} [Fact (Nat.Prime q)]
    (hn : 0 < n) (hm : 6 * n * gadgetWidth q ≤ m)
    {p : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin m) (Fin m) ℤ}
    (hp : p ∈ (trapGen n m q hm).support) :
    gramSchmidtNorm p.2 ≤ 8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) := by
  simp only [trapGen, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨Abar, _, R, hR, Apad, _, rfl⟩ := hp
  exact gramSchmidtNorm_assemble_le hn hm Abar R
    (abs_entry_le_one_of_mem_support_sampleTernaryMatrix hR) Apad

/-- **Lemma 1, Bullet 1 (`TrapGen` uniformity, `main.tex:225`)**: for any prime `q ≥ 2`, `n : ℕ`,
and `m ≥ 6 * n * ⌈log₂ q⌉`, the public matrix `A` output by `trapGen` is within statistical
distance `2 ^ (-n)` of the uniform distribution over `Matrix (Fin n) (Fin m) (ZMod q)`. -/
theorem trapGen_closeTo_uniform {n m q : ℕ} [Fact (Nat.Prime q)]
    (hm : 6 * n * gadgetWidth q ≤ m) :
    CloseTo ((trapGen n m q hm).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)))) := by
  classical
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  let k := gadgetWidth q
  have hk : 0 < k := gadgetWidth_pos hq2
  have hqk : q ≤ 2 ^ k := le_two_pow_gadgetWidth q
  let mbar := 5 * n * k
  let L := n * k
  let p := m - (L + mbar)
  let colSrc : PMF (Fin mbar → ZMod q) :=
    (PMF.uniformOfFintype (Fin mbar → Fin 4)).map fun c i => (ternaryCoin (c i) : ZMod q)
  have hcol_dist : dist
      (seededHash (PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))) colSrc
        (fun A x => A *ᵥ x))
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).map (A, ·)) ≤
      (2 : ℝ) ^ (-(2 * (L : ℝ))) / 2 := by
    have hlhl := (isTwoUniversal_matrixMulVec n mbar q).leftover_hash_of_mass_le colSrc
      ternaryCol_mod_mass_le
    have hcard : (Fintype.card (Fin n → ZMod q) : ℝ) = (q : ℝ) ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard] at hlhl
    have hrad : (q : ℝ) ^ n * (1 / 2 : ℝ) ^ mbar ≤ ((2 : ℝ) ^ (-(2 * (L : ℝ)))) ^ 2 := by
      have hqn : (q : ℝ) ^ n ≤ (2 : ℝ) ^ L := by
        have hqR : (q : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hqk
        calc (q : ℝ) ^ n ≤ ((2 : ℝ) ^ k) ^ n := pow_le_pow_left₀ (by positivity) hqR n
          _ = (2 : ℝ) ^ L := by rw [← pow_mul, mul_comm]
      have hmbar : (1 / 2 : ℝ) ^ mbar = (2 : ℝ) ^ (-(5 * (L : ℝ))) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        congr 1
        dsimp [mbar, L]
        push_cast
        ring
      calc (q : ℝ) ^ n * (1 / 2 : ℝ) ^ mbar
          ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(5 * (L : ℝ))) := by
              rw [hmbar]; gcongr
        _ = (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(5 * (L : ℝ))) := by rw [Real.rpow_natCast]
        _ = (2 : ℝ) ^ (-(4 * (L : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1; ring
        _ = ((2 : ℝ) ^ (-(2 * (L : ℝ)))) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
    have hsqrt : Real.sqrt ((q : ℝ) ^ n * (1 / 2 : ℝ) ^ mbar) ≤ (2 : ℝ) ^ (-(2 * (L : ℝ))) := by
      calc Real.sqrt ((q : ℝ) ^ n * (1 / 2 : ℝ) ^ mbar)
          ≤ Real.sqrt (((2 : ℝ) ^ (-(2 * (L : ℝ)))) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = (2 : ℝ) ^ (-(2 * (L : ℝ))) := Real.sqrt_sq (by positivity)
    exact hlhl.trans (div_le_div_of_nonneg_right hsqrt (by norm_num))
  have hcol_close : CloseTo
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
        colSrc.map fun r => (Abar, Abar *ᵥ r))
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).map (Abar, ·))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2)) :=
    closeTo_of_dist_le_ofReal hcol_dist
  let colReal (Abar : Matrix (Fin n) (Fin mbar) (ZMod q)) (c : Fin L) : PMF (Fin n → ZMod q) :=
    colSrc.map fun r i => gadgetMatrix n k q i c - (Abar *ᵥ r) i
  let colUnif : PMF (Fin n → ZMod q) := PMF.uniformOfFintype (Fin n → ZMod q)
  have hcolReal_close : ∀ c : Fin L, CloseTo
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
        (colReal Abar c).map (Abar, ·))
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
        colUnif.map (Abar, ·))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2)) := by
    intro c
    let shift : Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin n → ZMod q) →
        Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin n → ZMod q) :=
      fun ⟨Abar, v⟩ => (Abar, fun i => gadgetMatrix n k q i c - v i)
    have hL : ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
          colSrc.map fun r => (Abar, Abar *ᵥ r)).map shift =
        (PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
          (colReal Abar c).map (Abar, ·) := by
      rw [PMF.map_bind]
      congr 1; funext Abar
      simp only [colReal, colSrc, PMF.map_comp]
      rfl
    have hR : ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).map (Abar, ·)).map shift =
        (PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
          colUnif.map (Abar, ·) := by
      rw [PMF.map_bind]
      congr 1; funext Abar
      rw [PMF.map_comp]
      let f_bij : (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
        { toFun := fun v i => gadgetMatrix n k q i c - v i
          invFun := fun v i => gadgetMatrix n k q i c - v i
          left_inv := fun v => by funext i; simp
          right_inv := fun v => by funext i; simp }
      have hmap_unif : (PMF.uniformOfFintype (Fin n → ZMod q)).map f_bij =
          PMF.uniformOfFintype (Fin n → ZMod q) := by
        ext v
        rw [PMF.map_apply, tsum_eq_single (f_bij.symm v)]
        · simp [PMF.uniformOfFintype_apply]
        · intro w hw
          have hne : v ≠ f_bij w := fun h => hw (f_bij.symm_apply_eq.mpr h).symm
          simp [hne]
      have hcomp : (shift ∘ fun v => (Abar, v)) = (fun v => (Abar, v)) ∘ f_bij := rfl
      rw [hcomp, ← PMF.map_comp, hmap_unif]
    rw [← hL, ← hR]
    exact hcol_close.map shift
  let hybrid (t : ℕ) :
      PMF (Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q)) :=
    (PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
      (Cslib.Probability.PMF.pi fun c : Fin L =>
        if c.val < t then colReal Abar c else colUnif).map (Abar, ·)
  have hhybrid_step : ∀ (t : ℕ) (ht : t < L),
      CloseTo (hybrid (t + 1)) (hybrid t)
        (ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2)) := by
    intro t ht
    let ct : Fin L := ⟨t, ht⟩
    let mkRest (Abar : Matrix (Fin n) (Fin mbar) (ZMod q)) :
        PMF ({c : Fin L // c ≠ ct} → Fin n → ZMod q) :=
      Cslib.Probability.PMF.pi fun c => if c.1.val < t then colReal Abar c.1 else colUnif
    let merge (v : Fin n → ZMod q) (rest : {c : Fin L // c ≠ ct} → Fin n → ZMod q) :
        Fin L → Fin n → ZMod q :=
      fun c => if h : c = ct then v else rest ⟨c, h⟩
    have hfactor : ∀ (b : Bool),
        (if b then hybrid (t + 1) else hybrid t) =
          ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
            (if b then colReal Abar ct else colUnif).map (Abar, ·)).bind fun ⟨Abar, v⟩ =>
            (mkRest Abar).map fun rest => (Abar, merge v rest) := by
      intro b
      have hinner : ∀ (Abar : Matrix (Fin n) (Fin mbar) (ZMod q)),
          (Cslib.Probability.PMF.pi fun c : Fin L =>
            if c.val < (if b then t + 1 else t) then colReal Abar c else colUnif) =
          (if b then colReal Abar ct else colUnif).bind fun v =>
            (mkRest Abar).map fun rest => merge v rest := by
        intro Abar
        ext cols
        rw [Cslib.Probability.PMF.pi_apply, PMF.bind_apply]
        let rest0 : {c : Fin L // c ≠ ct} → Fin n → ZMod q := fun c => cols c.1
        rw [tsum_eq_single (cols ct)]
        · rw [PMF.map_apply, tsum_eq_single rest0]
          · have hmerge : merge (cols ct) rest0 = cols := by
              funext c; by_cases h : c = ct <;> simp [merge, rest0, h]
            simp only [hmerge, ↓reduceIte, mkRest, Cslib.Probability.PMF.pi_apply]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ct)]
            congr 1
            · cases b <;> simp [ct]
            · rw [← Finset.prod_subtype (Finset.univ.erase ct) (p := (· ≠ ct))
                (by intro x; simp)
                (f := fun x => (if x.val < t then colReal Abar x else colUnif) (cols x))]
              refine Finset.prod_congr rfl fun c hc => ?_
              have hne : c.val ≠ t := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
              have hiff : c.val < t + 1 ↔ c.val < t := by omega
              cases b <;> simp [hiff]
          · intro rest' hne
            have hne' : cols ≠ merge (cols ct) rest' := by
              intro h; apply hne; funext c
              have := congrFun h c.1; simp [merge, c.2] at this; exact this.symm
            simp [hne']
        · intro v hv
          have h0 : ((mkRest Abar).map fun rest => merge v rest) cols = 0 := by
            rw [PMF.map_apply]
            refine (tsum_congr fun rest => ?_).trans tsum_zero
            have hne : cols ≠ merge v rest := fun h => hv (by
              have := congrFun h ct; simp [merge] at this; exact this.symm)
            simp [hne]
          rw [h0, mul_zero]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hybrid, PMF.bind_bind, PMF.bind_map,
          Function.comp_def]
        congr 1; funext Abar
        have hi := hinner Abar
        simp only [Bool.false_eq_true, ↓reduceIte] at hi
        rw [hi]
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
      · simp only [↓reduceIte, hybrid, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        congr 1; funext Abar
        have hi := hinner Abar
        simp only [↓reduceIte] at hi
        rw [hi]
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hL := hfactor true
    have hR := hfactor false
    simp only [↓reduceIte, Bool.false_eq_true] at hL hR
    rw [hL, hR]
    exact (hcolReal_close ct).bind_left _
  have hhybrid_all : CloseTo (hybrid L) (hybrid 0)
      (ENNReal.ofReal ((L : ℝ) * ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2))) := by
    have hind : ∀ t ≤ L, CloseTo (hybrid t) (hybrid 0)
        (ENNReal.ofReal ((t : ℝ) * ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2))) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := hhybrid_step t ht
        have h2 := ih (Nat.le_of_lt ht)
        have hsum := h1.trans h2
        refine hsum.mono (le_of_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; push_cast; ring
    exact hind L le_rfl
  let e := splitFin3 (a := L) (b := mbar) (m := m) (nk_add_five_nk_le hm)
  let buildMat (Abar : Matrix (Fin n) (Fin mbar) (ZMod q)) (Bcols : Fin L → Fin n → ZMod q)
      (Apad : Matrix (Fin n) (Fin p) (ZMod q)) : Matrix (Fin n) (Fin m) (ZMod q) :=
    fun i j =>
      match e.symm j with
      | Sum.inl c => Bcols c i
      | Sum.inr (Sum.inl c) => Abar i c
      | Sum.inr (Sum.inr c) => Apad i c
  let liftApad (H : PMF (Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q))) :
      PMF (Matrix (Fin n) (Fin m) (ZMod q)) :=
    H.bind fun ⟨Abar, Bcols⟩ =>
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin p) (ZMod q))).map fun Apad =>
        buildMat Abar Bcols Apad
  have hreal_eq : (trapGen n m q hm).map Prod.fst = liftApad (hybrid L) := by
    simp only [trapGen, liftApad, hybrid, PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map,
      Function.comp_def]
    congr 1; funext Abar
    have hcols_eq : (sampleTernaryMatrix mbar L).map
          (fun R (c : Fin L) (i : Fin n) =>
            gadgetMatrix n k q i c - (Abar * R.map (Int.cast : ℤ → ZMod q)) i c) =
        Cslib.Probability.PMF.pi (fun c : Fin L => colReal Abar c) := by
      let transp : Matrix (Fin mbar) (Fin L) (Fin 4) ≃ (Fin L → Fin mbar → Fin 4) :=
        { toFun := fun C c r => C r c
          invFun := fun f r c => f c r
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hunif_t : (PMF.uniformOfFintype (Matrix (Fin mbar) (Fin L) (Fin 4))).map transp =
          Cslib.Probability.PMF.pi (fun _ : Fin L => PMF.uniformOfFintype (Fin mbar → Fin 4)) := by
        ext f
        rw [PMF.map_apply, tsum_eq_single (transp.symm f)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.uniformOfFintype_apply,
            Cslib.Probability.PMF.pi_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.inv_pow, Fintype.card_congr transp]
          simp [Fintype.card_pi]
        · intro C hC
          have hne : f ≠ transp C := fun h => hC (transp.symm_apply_eq.mpr h).symm
          simp [hne]
      rw [sampleTernaryMatrix_eq, PMF.map_comp]
      let gCol (c : Fin L) (col : Fin mbar → Fin 4) : Fin n → ZMod q :=
        fun i => gadgetMatrix n k q i c - (Abar *ᵥ fun r => (ternaryCoin (col r) : ZMod q)) i
      have hfactor_comp :
          ((fun (R : Matrix (Fin mbar) (Fin L) ℤ) (c : Fin L) (i : Fin n) =>
              gadgetMatrix n k q i c - (Abar * R.map (Int.cast : ℤ → ZMod q)) i c) ∘
            fun (C : Matrix (Fin mbar) (Fin L) (Fin 4)) =>
              Matrix.of fun r c => ternaryCoin (C r c)) =
          (fun (f : Fin L → Fin mbar → Fin 4) c => gCol c (f c)) ∘ transp := by
        funext C c i
        simp only [Function.comp_apply, gCol, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.mulVec, dotProduct]
        rfl
      rw [hfactor_comp, ← PMF.map_comp, hunif_t]
      ext Bcols
      rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
      have hprod : (∑ f : Fin L → Fin mbar → Fin 4,
          if Bcols = (fun c => gCol c (f c)) then
            ∏ c : Fin L, PMF.uniformOfFintype (Fin mbar → Fin 4) (f c)
          else 0) =
          ∏ c : Fin L, ∑ col : Fin mbar → Fin 4,
            if Bcols c = gCol c col then PMF.uniformOfFintype (Fin mbar → Fin 4) col else 0 := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hB : Bcols = fun c => gCol c (f c)
        · subst hB; simp
        · simp only [hB, ↓reduceIte]
          have hex : ∃ c, Bcols c ≠ gCol c (f c) := by
            by_contra hall; push Not at hall; exact hB (funext hall)
          obtain ⟨c₀, hc₀⟩ := hex
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [hc₀])
      trans (∑ f : Fin L → Fin mbar → Fin 4,
        if Bcols = (fun c => gCol c (f c)) then
          ∏ c : Fin L, PMF.uniformOfFintype (Fin mbar → Fin 4) (f c)
        else 0)
      · exact Finset.sum_congr rfl fun f _ => by simp [Cslib.Probability.PMF.pi_apply]
      · rw [hprod]
        refine Finset.prod_congr rfl fun c _ => ?_
        dsimp only [colReal, colSrc]
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun col _ => ?_
        simp only [gCol, Function.comp_apply]
        split_ifs <;> rfl
    have hpi_L : (Cslib.Probability.PMF.pi fun c : Fin L =>
        if c.val < L then colReal Abar c else colUnif) =
        Cslib.Probability.PMF.pi fun c : Fin L => colReal Abar c := by
      congr 1; funext c; simp [c.isLt]
    rw [hpi_L, ← hcols_eq, PMF.bind_map]
    congr 1; funext R
    congr 1; funext Apad
    ext i j
    simp only [buildMat, assemblePublicMatrix, e]
    cases e.symm j with
    | inl c => rfl
    | inr c23 => cases c23 <;> rfl
  have hunif_eq : liftApad (hybrid 0) =
      PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
    let equivMat : (Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q)) ×
        Matrix (Fin n) (Fin p) (ZMod q) ≃ Matrix (Fin n) (Fin m) (ZMod q) :=
      { toFun := fun ⟨⟨Abar, Bcols⟩, Apad⟩ => buildMat Abar Bcols Apad
        invFun := fun A =>
          ((fun i c => A i (e (Sum.inr (Sum.inl c))),
            fun c i => A i (e (Sum.inl c))),
            fun i c => A i (e (Sum.inr (Sum.inr c))))
        left_inv := fun ⟨⟨Abar, Bcols⟩, Apad⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · ext i c; simp [buildMat]
            · funext c i; simp [buildMat]
          · ext i c; simp [buildMat]
        right_inv := fun A => by
          ext i j
          simp only [buildMat]
          have hj : e (e.symm j) = j := e.apply_symm_apply j
          cases h : e.symm j with
          | inl c => dsimp only; rw [h] at hj; rw [hj]
          | inr c23 =>
            cases c23 with
            | inl c => dsimp only; rw [h] at hj; rw [hj]
            | inr c => dsimp only; rw [h] at hj; rw [hj] }
    have hprod_unif : liftApad (hybrid 0) =
        (PMF.uniformOfFintype
          ((Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q)) ×
            Matrix (Fin n) (Fin p) (ZMod q))).map equivMat := by
      ext A
      rw [PMF.map_apply, tsum_eq_single (equivMat.symm A)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.uniformOfFintype_apply]
        dsimp only [liftApad]
        rw [PMF.bind_apply]
        have hstep1 : ∀ ab : Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q),
            (hybrid 0 ab *
              ((PMF.uniformOfFintype (Matrix (Fin n) (Fin p) (ZMod q))).map
                fun Apad => buildMat ab.1 ab.2 Apad) A) =
            if ab = (equivMat.symm A).1 then
              (Fintype.card ((Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q)) ×
                Matrix (Fin n) (Fin p) (ZMod q)) : ℝ≥0∞)⁻¹
            else 0 := by
          intro ab
          by_cases hab : ab = (equivMat.symm A).1
          · subst hab
            simp only [↓reduceIte]
            have hAp : ((PMF.uniformOfFintype (Matrix (Fin n) (Fin p) (ZMod q))).map
                  fun Apad => buildMat (equivMat.symm A).1.1 (equivMat.symm A).1.2 Apad) A =
                (Fintype.card (Matrix (Fin n) (Fin p) (ZMod q)) : ℝ≥0∞)⁻¹ := by
              rw [PMF.map_apply, tsum_eq_single (equivMat.symm A).2]
              · have heq :
                    buildMat (equivMat.symm A).1.1 (equivMat.symm A).1.2 (equivMat.symm A).2 =
                    A := equivMat.apply_symm_apply A
                simp [heq, PMF.uniformOfFintype_apply]
              · intro Apad hne
                have hneA : A ≠ buildMat (equivMat.symm A).1.1 (equivMat.symm A).1.2 Apad := by
                  intro h
                  apply hne
                  have hsym := equivMat.symm_apply_apply ((equivMat.symm A).1, Apad)
                  change equivMat.symm (buildMat (equivMat.symm A).1.1
                    (equivMat.symm A).1.2 Apad) = _ at hsym
                  rw [← h] at hsym
                  exact (congrArg Prod.snd hsym).symm
                simp [hneA]
            have hAB : hybrid 0 (equivMat.symm A).1 =
                (Fintype.card (Matrix (Fin n) (Fin mbar) (ZMod q)) : ℝ≥0∞)⁻¹ *
                  (Fintype.card (Fin L → Fin n → ZMod q) : ℝ≥0∞)⁻¹ := by
              dsimp only [hybrid]
              rw [PMF.bind_apply, tsum_eq_single (equivMat.symm A).1.1]
              · simp only [PMF.uniformOfFintype_apply]
                congr 1
                rw [PMF.map_apply, tsum_eq_single (equivMat.symm A).1.2]
                · simp [Cslib.Probability.PMF.pi_apply, colUnif, PMF.uniformOfFintype_apply,
                    Fintype.card_pi, ENNReal.inv_pow]
                · intro B' hB'
                  have hne : (equivMat.symm A).1 ≠ ((equivMat.symm A).1.1, B') :=
                    fun h => hB' (congrArg Prod.snd h).symm
                  simp [hne]
              · intro Abar' hA'
                have h0 : ((Cslib.Probability.PMF.pi fun c : Fin L =>
                    if c.val < 0 then colReal Abar' c else colUnif).map (Abar', ·))
                    (equivMat.symm A).1 = 0 := by
                  rw [PMF.map_apply]
                  refine (tsum_congr fun B' => ?_).trans tsum_zero
                  have hne : (equivMat.symm A).1 ≠ (Abar', B') :=
                    fun h => hA' (congrArg Prod.fst h).symm
                  simp [hne]
                rw [h0, mul_zero]
            rw [hAB, hAp, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
            rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
              ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
          · simp only [hab, ↓reduceIte]
            have h0 : ((PMF.uniformOfFintype (Matrix (Fin n) (Fin p) (ZMod q))).map
                  fun Apad => buildMat ab.1 ab.2 Apad) A = 0 := by
              rw [PMF.map_apply]
              refine (tsum_congr fun Apad => ?_).trans tsum_zero
              have hne : A ≠ buildMat ab.1 ab.2 Apad := by
                intro h
                apply hab
                have hsym := equivMat.symm_apply_apply (ab, Apad)
                change equivMat.symm (buildMat ab.1 ab.2 Apad) = _ at hsym
                rw [← h] at hsym
                exact (congrArg Prod.fst hsym).symm
              simp [hne]
            rw [h0, mul_zero]
        trans (∑' ab : Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q),
          if ab = (equivMat.symm A).1 then
            (Fintype.card ((Matrix (Fin n) (Fin mbar) (ZMod q) × (Fin L → Fin n → ZMod q)) ×
              Matrix (Fin n) (Fin p) (ZMod q)) : ℝ≥0∞)⁻¹
          else 0)
        · exact tsum_congr fun ⟨Abar, Bcols⟩ => hstep1 (Abar, Bcols)
        · rw [tsum_ite_eq]
      · intro x hx
        have hne : A ≠ equivMat x := fun h => hx (equivMat.symm_apply_eq.mpr h).symm
        simp [hne]
    rw [hprod_unif]
    ext A
    rw [PMF.map_apply, tsum_eq_single (equivMat.symm A)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr equivMat]
    · intro x hx
      have hne : A ≠ equivMat x := fun h => hx (equivMat.symm_apply_eq.mpr h).symm
      simp [hne]
  have hclose_mat : CloseTo (liftApad (hybrid L)) (liftApad (hybrid 0))
      (ENNReal.ofReal ((L : ℝ) * ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2))) :=
    hhybrid_all.bind_left _
  rw [← hreal_eq, hunif_eq] at hclose_mat
  refine hclose_mat.mono (ENNReal.ofReal_le_ofReal ?_)
  have hL_ge_n : (n : ℝ) ≤ (L : ℝ) := by
    have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
    exact_mod_cast this
  have hL_le_pow : (L : ℝ) / 2 ≤ (2 : ℝ) ^ (L : ℝ) := by
    have hnat : L ≤ 2 ^ L := (Nat.lt_two_pow_self (n := L)).le
    have hR : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    rw [Real.rpow_natCast]
    linarith
  calc (L : ℝ) * ((2 : ℝ) ^ (-(2 * (L : ℝ))) / 2)
      = ((L : ℝ) / 2) * (2 : ℝ) ^ (-(2 * (L : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(2 * (L : ℝ))) := by gcongr
    _ = (2 : ℝ) ^ (-(L : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Papers.arxiv_2109_15049
