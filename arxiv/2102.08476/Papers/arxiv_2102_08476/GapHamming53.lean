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

public import Papers.arxiv_2102_08476.GapHammingInfo53
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.Information
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct-Sum Communication Lower Bound for `OR_m(GHD_d)` (Section 5.3)

This module proves an `Ω(m * d)` randomized two-party communication lower bound for the `m`-fold
OR of two-sided Gap-Hamming Distance `OR_m(GHD_d)` used in Section 5.3 of McGregor, Tench, and Vu
(arXiv:2102.08476):
* **Internal-information-cost direct sum (`internalInfoCost_directSum_le`)** for deterministic
  protocols on product distributions `ν_0^m`.
* **Deterministic distributional bound (`or_twoSidedGHD_det_lower_bound`)**: combines
  `factorized_transcript_bound` with the internal-IC direct sum.
* **Amplified public-coin lower bound (`or_twoSidedGHD_pub_lower_bound`)**: via Yao's minimax and
  `Cslib.Communication.PublicCoin.amplify`, any public-coin protocol solving two-sided
  `OR_m(GHD_d)` (`m ≥ 1`, `d ≥ 1000000`) with error at most `1 / 3` requires depth
  `m * d ≤ 8000000 * C`.

## Main results

* `Papers.arxiv_2102_08476.or_twoSidedGHD_det_lower_bound`: deterministic distributional bound.
* `Papers.arxiv_2102_08476.or_twoSidedGHD_pub_lower_bound`: `Ω(m * d)` public-coin bound.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Communication Cslib.Probability
open scoped ENNReal

/-! ### Internal-IC Direct Sum and `OR_m(GHD_d)` Communication Lower Bound -/

section DirectSumAndGHD

/-- Conditioning on an extra random variable `M` that is conditionally independent of `A` given `C`
cannot decrease `I(A; B | C)`: `I(A; B | C) ≤ I(A; B | C, M)`. -/
private theorem condMutualInfo_le_of_condIndep {Ω γ δ α β : Type*}
    [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (M : Ω → δ) (A : Ω → α) (B : Ω → β)
    (hindep : PMF.condMutualInfo (ν.map fun ω => (C ω, A ω, M ω)) = 0) :
    PMF.condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      PMF.condMutualInfo (ν.map fun ω => ((C ω, M ω), A ω, B ω)) := by
  have h1 := PMF.condMutualInfo_map_prodMk_right_eq_add ν C A M B
  have h2 := PMF.condMutualInfo_map_prodMk_right_eq_add ν C A B M
  have hswap : PMF.condMutualInfo (ν.map fun ω => (C ω, A ω, (M ω, B ω))) =
      PMF.condMutualInfo (ν.map fun ω => (C ω, A ω, (B ω, M ω))) :=
    PMF.condMutualInfo_map_congr ν C A Prod.swap_injective fun _ _ => rfl
  have hnn := PMF.condMutualInfo_nonneg (ν.map fun ω => ((C ω, B ω), A ω, M ω))
  linarith

/-- Helper for `sum_internalInfoCost_conditionalSnd`: averaging a single conditional mutual
information over `R` adds `R` to the conditioning variable. -/
private theorem sum_condMutualInfo_conditionalSnd {Ω γ α β τ : Type*}
    [Fintype γ] [Finite α] [Finite β] [Finite τ]
    (ν : PMF Ω) (R : Ω → γ) (U : Ω → α) (V : Ω → β) (T : Ω → τ) :
    ∑ r : γ, ((ν.map R) r).toReal *
        PMF.condMutualInfo ((PMF.conditionalSnd (ν.map fun ω => (R ω, ω)) r).map fun ω =>
          (U ω, V ω, T ω)) =
      PMF.condMutualInfo (ν.map fun ω => ((R ω, U ω), V ω, T ω)) := by
  have h1 := PMF.entropy_map_prodMk_eq_add_sum ν R (fun ω => (U ω, V ω))
  have h2 := PMF.entropy_map_prodMk_eq_add_sum ν R (fun ω => (U ω, T ω))
  have h3 := PMF.entropy_map_prodMk_eq_add_sum ν R (fun ω => (U ω, V ω, T ω))
  have h4 := PMF.entropy_map_prodMk_eq_add_sum ν R U
  have he1 : PMF.entropy (ν.map fun ω => ((R ω, U ω), V ω)) =
      PMF.entropy (ν.map fun ω => (R ω, (U ω, V ω))) :=
    PMF.entropy_map_eq_of_comp ν (F := fun ω => (R ω, (U ω, V ω)))
      (G := fun ω => ((R ω, U ω), V ω)) (e := (Equiv.prodAssoc γ α β).symm)
      (Equiv.prodAssoc γ α β).symm.injective fun _ _ => rfl
  have he2 : PMF.entropy (ν.map fun ω => ((R ω, U ω), T ω)) =
      PMF.entropy (ν.map fun ω => (R ω, (U ω, T ω))) :=
    PMF.entropy_map_eq_of_comp ν (F := fun ω => (R ω, (U ω, T ω)))
      (G := fun ω => ((R ω, U ω), T ω)) (e := (Equiv.prodAssoc γ α τ).symm)
      (Equiv.prodAssoc γ α τ).symm.injective fun _ _ => rfl
  have he3 : PMF.entropy (ν.map fun ω => ((R ω, U ω), V ω, T ω)) =
      PMF.entropy (ν.map fun ω => (R ω, (U ω, V ω, T ω))) :=
    PMF.entropy_map_eq_of_comp ν (F := fun ω => (R ω, (U ω, V ω, T ω)))
      (G := fun ω => ((R ω, U ω), V ω, T ω)) (e := (Equiv.prodAssoc γ α (β × τ)).symm)
      (Equiv.prodAssoc γ α (β × τ)).symm.injective fun _ _ => rfl
  rw [PMF.condMutualInfo_map, he1, he2, he3, h1, h2, h3, h4]
  simp_rw [PMF.condMutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- Average of conditional internal information cost over `R` equals the conditioned sum
`I(A; T | R, B) + I(B; T | R, A)`. -/
private theorem sum_internalInfoCost_conditionalSnd {Ω γ α β τ : Type*}
    [Fintype γ] [Finite α] [Finite β] [Finite τ]
    (ν : PMF Ω) (R : Ω → γ) (A : Ω → α) (B : Ω → β) (T : Ω → τ) :
    ∑ r : γ, ((ν.map R) r).toReal *
        internalInfoCost ((PMF.conditionalSnd (ν.map fun ω => (R ω, ω)) r).map fun ω =>
          (A ω, B ω, T ω)) =
      PMF.condMutualInfo (ν.map fun ω => ((R ω, B ω), A ω, T ω)) +
      PMF.condMutualInfo (ν.map fun ω => ((R ω, A ω), B ω, T ω)) := by
  simp_rw [internalInfoCost_map, mul_add, Finset.sum_add_distrib]
  rw [sum_condMutualInfo_conditionalSnd ν R B A T, sum_condMutualInfo_conditionalSnd ν R A B T]

/-- Under a product law `P0 = PMF.pi (fun _ : Fin m => ν0)`, coordinate `i` is conditionally
independent of functions of coordinates `≠ i` given any pair `(C0 (rest), g_i (ω i))`. -/
private theorem condMutualInfo_coord_indep_rest {X Y A B δ : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Finite δ] {m : ℕ} (ν0 : PMF (X × Y)) (i : Fin m)
    (C0 : ({j : Fin m // j ≠ i} → X × Y) → δ)
    (M0 : ({j : Fin m // j ≠ i} → X × Y) → ({j : Fin m // j ≠ i} → X × Y))
    (f_i : X × Y → A) (g_i : X × Y → B) :
    let P0 : PMF (Fin m → X × Y) := PMF.pi fun _ : Fin m => ν0
    PMF.condMutualInfo (P0.map fun ω =>
      ((C0 (fun j => ω j.1), g_i (ω i)), f_i (ω i), M0 (fun j => ω j.1))) = 0 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  intro P0
  let e : (Fin m → X × Y) ≃ (X × Y) × ({j : Fin m // j ≠ i} → X × Y) :=
    { toFun := fun ω => (ω i, fun j => ω j.1)
      invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun ω => by funext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨p, r⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  let P_rest : PMF ({j : Fin m // j ≠ i} → X × Y) := PMF.pi fun _ => ν0
  have hP0_eq : P0.map e = ν0.bind fun p => P_rest.map (p, ·) := by
    ext ⟨p, r⟩
    have hlhs : (P0.map e) (p, r) = P0 (e.symm (p, r)) := by
      rw [PMF.map_apply, tsum_eq_single (e.symm (p, r))]
      · simp
      · intro ω hω
        have hne : (p, r) ≠ e ω := fun h => hω (by rw [← e.symm_apply_apply ω, ← h])
        simp [hne]
    have hrhs : (ν0.bind fun a => P_rest.map (a, ·)) (p, r) = ν0 p * P_rest r := by
      rw [PMF.bind_apply, tsum_eq_single p]
      · rw [PMF.map_apply, tsum_eq_single r]
        · simp
        · intro r' hr'; simp [Ne.symm hr']
      · intro a ha
        have hzero : (P_rest.map (a, ·)) (p, r) = 0 := by
          rw [PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun r' => by simp [Ne.symm ha]
        rw [hzero, mul_zero]
    rw [hlhs, hrhs]
    simp only [P0, P_rest, PMF.pi_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun j hj => ⟨j, (mem_erase.mp hj).1⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, mem_erase.mpr ⟨j.2, mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [e, (mem_erase.mp hj).1])
  let joint := P0.map fun ω =>
    ((C0 (fun j => ω j.1), g_i (ω i)), f_i (ω i), M0 (fun j => ω j.1))
  have hjoint_eq : joint = (ν0.bind fun p => P_rest.map (p, ·)).map fun q =>
      ((C0 q.2, g_i q.1), f_i q.1, M0 q.2) := by
    rw [← hP0_eq, PMF.map_comp]; rfl
  refine PMF.condMutualInfo_eq_zero_of_apply_eq_mul joint
    (fun c a => ∑ p : X × Y, if g_i p = c.2 ∧ f_i p = a then ν0 p else 0)
    (fun c b => ∑ r : {j : Fin m // j ≠ i} → X × Y,
      if C0 r = c.1 ∧ M0 r = b then P_rest r else 0)
    (fun c a b => ?_)
  rw [hjoint_eq, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.mul_sum]
  by_cases hp : g_i p = c.2 ∧ f_i p = a
  · simp only [hp, and_self, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Function.comp_def]
    by_cases hr : C0 r = c.1 ∧ M0 r = b
    · simp [hp.1, hp.2, hr.1, hr.2]
    · have hne : ¬((c, a, b) = ((C0 r, g_i p), f_i p, M0 r)) := by
        intro h; apply hr
        exact ⟨(congrArg (fun q => q.1.1) h).symm, (congrArg (fun q => q.2.2) h).symm⟩
      simp [hr, hne]
  · simp only [hp, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    dsimp only [Function.comp_def]
    have hne : ¬((c, a, b) = ((C0 r, g_i p), f_i p, M0 r)) := by
      intro h; apply hp
      exact ⟨(congrArg (fun q => q.1.2) h).symm, (congrArg (fun q => q.2.1) h).symm⟩
    simp [hne]

/-- **Internal-IC Direct Sum** on a product distribution `P_0 = PMF.pi (fun _ : Fin m => ν_0)`. -/
private theorem internalInfoCost_directSum_le {X Y Z : Type*} [Finite X] [Finite Y]
    {m : ℕ} (ν0 : PMF (X × Y)) (π : Protocol (Fin m → X) (Fin m → Y) Z) :
    let P0 : PMF (Fin m → X × Y) := PMF.pi fun _ : Fin m => ν0
    let R (i : Fin m) (ω : Fin m → X × Y) :
        ({j : Fin m // j.val < i.val} → X) × ({j : Fin m // i.val < j.val} → Y) :=
      (fun j => (ω j.1).1, fun j => (ω j.1).2)
    ∑ i : Fin m,
        (PMF.condMutualInfo (P0.map fun ω =>
            ((R i ω, (ω i).2), (ω i).1, π.leaf (fun j => (ω j).1) (fun j => (ω j).2))) +
         PMF.condMutualInfo (P0.map fun ω =>
            ((R i ω, (ω i).1), (ω i).2, π.leaf (fun j => (ω j).1) (fun j => (ω j).2)))) ≤
      (π.depth : ℝ) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  intro P0 R
  let Xall (ω : Fin m → X × Y) : Fin m → X := fun j => (ω j).1
  let Yall (ω : Fin m → X × Y) : Fin m → Y := fun j => (ω j).2
  let T (ω : Fin m → X × Y) : Fin π.leafCount := π.leaf (Xall ω) (Yall ω)
  let μXY : PMF ((Fin m → X) × (Fin m → Y)) := P0.map fun ω => (Xall ω, Yall ω)
  have hdepth := π.internalInfoCost_le_depth μXY
  have hic_eq : internalInfoCost (π.transcriptLaw μXY) =
      PMF.condMutualInfo (P0.map fun ω => (Yall ω, Xall ω, T ω)) +
      PMF.condMutualInfo (P0.map fun ω => (Xall ω, Yall ω, T ω)) := by
    have hlaw : π.transcriptLaw μXY = P0.map fun ω => (Xall ω, Yall ω, T ω) := by
      rw [Protocol.transcriptLaw_eq]; dsimp only [μXY]; rw [PMF.map_comp]; rfl
    rw [hlaw, internalInfoCost_map]
  -- Term 1: `∑_i I(X_i ; T | R_i, Y_i) ≤ I(X_all ; T | Y_all)`
  have hterm1 : ∑ i : Fin m, PMF.condMutualInfo (P0.map fun ω =>
        ((R i ω, (ω i).2), (ω i).1, T ω)) ≤
      PMF.condMutualInfo (P0.map fun ω => (Yall ω, Xall ω, T ω)) := by
    let prefX (k : ℕ) (ω : Fin m → X × Y) : {j : Fin m // j.val < k} → X := fun j => (ω j.1).1
    have htele : ∀ k : ℕ, (hk : k ≤ m) →
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k),
          PMF.condMutualInfo (P0.map fun ω => ((Yall ω, prefX i.val ω), (ω i).1, T ω)) =
        PMF.condMutualInfo (P0.map fun ω => (Yall ω, prefX k ω, T ω)) := by
      intro k hk
      induction k with
      | zero =>
        have hf : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < 0) = ∅ := by
          ext i; simp
        rw [hf, Finset.sum_empty]
        symm
        have hdet : ∀ ω ∈ P0.support,
            prefX 0 ω = fun j => False.elim (Nat.not_lt_zero j.1.val j.2) :=
          fun ω _ => funext fun j => False.elim (Nat.not_lt_zero j.1.val j.2)
        rw [PMF.condMutualInfo_map_swap]
        exact PMF.condMutualInfo_map_eq_zero_of_determined P0 Yall T (prefX 0)
          (fun _ j => False.elim (Nat.not_lt_zero j.1.val j.2)) hdet
      | succ k ih =>
        let ik : Fin m := ⟨k, hk⟩
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k + 1) =
            insert ik ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < k)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, ik]; omega
        have hnot : ik ∉ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k) := by
          simp [ik]
        rw [hfilt, Finset.sum_insert hnot, ih (by omega), add_comm]
        let eP : ({j : Fin m // j.val < k + 1} → X) ≃ ({j : Fin m // j.val < k} → X) × X :=
          { toFun := fun f => (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩, f ⟨ik, Nat.lt_succ_self k⟩)
            invFun := fun p j => if h : j.1.val < k then p.1 ⟨j.1, h⟩ else p.2
            left_inv := fun f => by
              funext ⟨j, hj⟩
              by_cases h : j.val < k
              · simp [h]
              · have hjk : j = ik := Fin.ext (by dsimp only [ik]; omega)
                subst hjk; simp [ik]
            right_inv := fun ⟨g, a⟩ => Prod.ext (funext fun j => by simp [j.2]) (by simp [ik]) }
        have hcongr : PMF.condMutualInfo (P0.map fun ω => (Yall ω, prefX (k + 1) ω, T ω)) =
            PMF.condMutualInfo (P0.map fun ω => (Yall ω, (prefX k ω, (ω ik).1), T ω)) := by
          rw [PMF.condMutualInfo_map_swap P0 Yall (prefX (k + 1)) T,
            PMF.condMutualInfo_map_swap P0 Yall (fun ω => (prefX k ω, (ω ik).1)) T]
          exact (PMF.condMutualInfo_map_congr P0 Yall T (T := prefX (k + 1))
            (T' := fun ω => (prefX k ω, (ω ik).1)) eP.injective fun _ _ => rfl).symm
        rw [hcongr, PMF.condMutualInfo_map_prodMk_left_eq_add]
    have hm_eq : PMF.condMutualInfo (P0.map fun ω => (Yall ω, prefX m ω, T ω)) =
        PMF.condMutualInfo (P0.map fun ω => (Yall ω, Xall ω, T ω)) := by
      let eM : ({j : Fin m // j.val < m} → X) ≃ (Fin m → X) :=
        { toFun := fun f j => f ⟨j, j.isLt⟩
          invFun := fun f j => f j.1
          left_inv := fun f => by funext ⟨j, _⟩; rfl
          right_inv := fun f => by funext j; rfl }
      rw [PMF.condMutualInfo_map_swap P0 Yall (prefX m) T,
        PMF.condMutualInfo_map_swap P0 Yall Xall T]
      exact (PMF.condMutualInfo_map_congr P0 Yall T (T := prefX m) (T' := Xall)
        eM.injective fun _ _ => rfl).symm
    have hall : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m) = Finset.univ := by
      ext i; simp
    rw [← hm_eq, ← htele m le_rfl, hall]
    refine Finset.sum_le_sum fun i _ => ?_
    let prefY (ω : Fin m → X × Y) : {j : Fin m // j.val < i.val} → Y := fun j => (ω j.1).2
    let eC : ((({j : Fin m // j.val < i.val} → X) × ({j : Fin m // i.val < j.val} → Y)) × Y) ×
        ({j : Fin m // j.val < i.val} → Y) ≃ (Fin m → Y) × ({j : Fin m // j.val < i.val} → X) :=
      { toFun := fun q =>
          (fun j => if h1 : j.val < i.val then q.2 ⟨j, h1⟩
            else if h2 : i.val < j.val then q.1.1.2 ⟨j, h2⟩ else q.1.2,
           q.1.1.1)
        invFun := fun p => (((p.2, fun j => p.1 j.1), p.1 i), fun j => p.1 j.1)
        left_inv := fun ⟨⟨⟨xlt, ygt⟩, yi⟩, ylt⟩ => by
          refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun j => ?_)) ?_) (funext fun j => ?_)
          · have h1 : ¬(j.1.val < i.val) := by omega
            simp [h1, j.2]
          · simp
          · simp [j.2]
        right_inv := fun ⟨yall, xlt⟩ => Prod.ext (funext fun j => by
          dsimp only
          split_ifs with h1 h2
          · rfl
          · rfl
          · have : j = i := Fin.ext (by omega); subst this; rfl) rfl }
    have hcongr_c : PMF.condMutualInfo (P0.map fun ω => ((Yall ω, prefX i.val ω), (ω i).1, T ω)) =
        PMF.condMutualInfo (P0.map fun ω => (((R i ω, (ω i).2), prefY ω), (ω i).1, T ω)) := by
      refine PMF.condMutualInfo_map_congr_cond P0
        (C := fun ω => ((R i ω, (ω i).2), prefY ω))
        (C' := fun ω => (Yall ω, prefX i.val ω))
        (fun ω => (ω i).1) T eC.injective fun ω _ => ?_
      refine Prod.ext (funext fun j => ?_) rfl
      dsimp only [eC, Equiv.coe_fn_mk, Yall, R, prefY]
      split_ifs with h1 h2
      · rfl
      · rfl
      · have : j = i := Fin.ext (by omega); subst this; rfl
    rw [hcongr_c]
    refine condMutualInfo_le_of_condIndep P0 (fun ω => (R i ω, (ω i).2)) prefY
      (fun ω => (ω i).1) T ?_
    have h0 := condMutualInfo_coord_indep_rest ν0 i
      (fun rest => (fun j : {j : Fin m // j.val < i.val} => (rest ⟨j.1, Fin.ne_of_lt j.2⟩).1,
        fun j : {j : Fin m // i.val < j.val} => (rest ⟨j.1, Fin.ne_of_gt j.2⟩).2))
      id Prod.fst Prod.snd
    have hle := PMF.condMutualInfo_map_le_of_comp P0 (fun ω => (R i ω, (ω i).2))
      (fun ω => (ω i).1) (fun ω => (ω i).1) (fun ω => fun j : {j : Fin m // j ≠ i} => ω j.1)
      prefY id (fun _ _ => rfl) (fun rest j => (rest ⟨j.1, Fin.ne_of_lt j.2⟩).2) (fun _ _ => rfl)
    exact le_antisymm (hle.trans_eq h0) (PMF.condMutualInfo_nonneg _)
  -- Term 2: `∑_i I(Y_i ; T | R_i, X_i) ≤ I(Y_all ; T | X_all)` (symmetric backward telescoping)
  have hterm2 : ∑ i : Fin m, PMF.condMutualInfo (P0.map fun ω =>
        ((R i ω, (ω i).1), (ω i).2, T ω)) ≤
      PMF.condMutualInfo (P0.map fun ω => (Xall ω, Yall ω, T ω)) := by
    let suffY (k : ℕ) (ω : Fin m → X × Y) : {j : Fin m // m - k ≤ j.val} → Y := fun j => (ω j.1).2
    have htele : ∀ k : ℕ, (hk : k ≤ m) →
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => m - k ≤ i.val),
          PMF.condMutualInfo (P0.map fun ω =>
            ((Xall ω, fun j : {j : Fin m // i.val < j.val} => (ω j.1).2), (ω i).2, T ω)) =
        PMF.condMutualInfo (P0.map fun ω => (Xall ω, suffY k ω, T ω)) := by
      intro k hk
      induction k with
      | zero =>
        have hf : (Finset.univ : Finset (Fin m)).filter (fun i => m - 0 ≤ i.val) = ∅ := by
          ext i; simp only [mem_filter, mem_univ, true_and, Nat.sub_zero, notMem_empty, iff_false]
          exact not_le.mpr i.isLt
        rw [hf, Finset.sum_empty]
        symm
        have hdet : ∀ ω ∈ P0.support, suffY 0 ω = fun j => False.elim (by omega) :=
          fun ω _ => funext fun j => False.elim (by have := j.1.isLt; have := j.2; omega)
        rw [PMF.condMutualInfo_map_swap]
        exact PMF.condMutualInfo_map_eq_zero_of_determined P0 Xall T (suffY 0)
          (fun _ j => False.elim (by have := j.1.isLt; have := j.2; omega)) hdet
      | succ k ih =>
        let ik : Fin m := ⟨m - (k + 1), by omega⟩
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => m - (k + 1) ≤ i.val) =
            insert ik ((Finset.univ : Finset (Fin m)).filter (fun i => m - k ≤ i.val)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, ik]; omega
        have hnot : ik ∉ (Finset.univ : Finset (Fin m)).filter (fun i => m - k ≤ i.val) := by
          simp only [mem_filter, mem_univ, true_and, not_le, ik]; omega
        rw [hfilt, Finset.sum_insert hnot, ih (by omega), add_comm]
        let eS : ({j : Fin m // m - (k + 1) ≤ j.val} → Y) ≃
            ({j : Fin m // m - k ≤ j.val} → Y) × Y :=
          { toFun := fun f => (fun j => f ⟨j.1, by have := j.2; omega⟩, f ⟨ik, by simp [ik]⟩)
            invFun := fun p j => if h : m - k ≤ j.1.val then p.1 ⟨j.1, h⟩ else p.2
            left_inv := fun f => by
              funext ⟨j, hj⟩
              by_cases h : m - k ≤ j.val
              · simp [h]
              · have hjk : j = ik := Fin.ext (by dsimp only [ik]; omega)
                subst hjk; simp [ik, show ¬(m - k ≤ m - (k + 1)) by omega]
            right_inv := fun ⟨g, a⟩ => Prod.ext (funext fun j => by simp [j.2])
              (by simp [ik, show ¬(m - k ≤ m - (k + 1)) by omega]) }
        have hcongr : PMF.condMutualInfo (P0.map fun ω => (Xall ω, suffY (k + 1) ω, T ω)) =
            PMF.condMutualInfo (P0.map fun ω => (Xall ω, (suffY k ω, (ω ik).2), T ω)) := by
          rw [PMF.condMutualInfo_map_swap P0 Xall (suffY (k + 1)) T,
            PMF.condMutualInfo_map_swap P0 Xall (fun ω => (suffY k ω, (ω ik).2)) T]
          exact (PMF.condMutualInfo_map_congr P0 Xall T (T := suffY (k + 1))
            (T' := fun ω => (suffY k ω, (ω ik).2)) eS.injective fun _ _ => rfl).symm
        rw [hcongr, PMF.condMutualInfo_map_prodMk_left_eq_add]
        congr 1
        let eC2 : (Fin m → X) × ({j : Fin m // ik.val < j.val} → Y) ≃
            (Fin m → X) × ({j : Fin m // m - k ≤ j.val} → Y) :=
          { toFun := fun p => (p.1, fun j => p.2 ⟨j.1, by dsimp only [ik]; have := j.2; omega⟩)
            invFun := fun p =>
              (p.1, fun j => p.2 ⟨j.1, by dsimp only [ik] at j; have := j.2; omega⟩)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact (PMF.condMutualInfo_map_congr_cond P0
          (C := fun ω => (Xall ω, fun j : {j : Fin m // ik.val < j.val} => (ω j.1).2))
          (C' := fun ω => (Xall ω, suffY k ω))
          (fun ω => (ω ik).2) T eC2.injective fun _ _ => rfl).symm
    have hm_eq : PMF.condMutualInfo (P0.map fun ω => (Xall ω, suffY m ω, T ω)) =
        PMF.condMutualInfo (P0.map fun ω => (Xall ω, Yall ω, T ω)) := by
      let eM : ({j : Fin m // m - m ≤ j.val} → Y) ≃ (Fin m → Y) :=
        { toFun := fun f j => f ⟨j, by simp⟩
          invFun := fun f j => f j.1
          left_inv := fun f => by funext ⟨j, _⟩; rfl
          right_inv := fun f => by funext j; rfl }
      rw [PMF.condMutualInfo_map_swap P0 Xall (suffY m) T,
        PMF.condMutualInfo_map_swap P0 Xall Yall T]
      exact (PMF.condMutualInfo_map_congr P0 Xall T (T := suffY m) (T' := Yall)
        eM.injective fun _ _ => rfl).symm
    have hall : (Finset.univ : Finset (Fin m)).filter (fun i => m - m ≤ i.val) = Finset.univ := by
      ext i; simp
    rw [← hm_eq, ← htele m le_rfl, hall]
    refine Finset.sum_le_sum fun i _ => ?_
    let suffX (ω : Fin m → X × Y) : {j : Fin m // i.val < j.val} → X := fun j => (ω j.1).1
    let eC : ((({j : Fin m // j.val < i.val} → X) × ({j : Fin m // i.val < j.val} → Y)) × X) ×
        ({j : Fin m // i.val < j.val} → X) ≃ (Fin m → X) × ({j : Fin m // i.val < j.val} → Y) :=
      { toFun := fun q =>
          (fun j => if h1 : j.val < i.val then q.1.1.1 ⟨j, h1⟩
            else if h2 : i.val < j.val then q.2 ⟨j, h2⟩ else q.1.2,
           q.1.1.2)
        invFun := fun p => (((fun j => p.1 j.1, p.2), p.1 i), fun j => p.1 j.1)
        left_inv := fun ⟨⟨⟨xlt, ygt⟩, xi⟩, xgt⟩ => by
          refine Prod.ext (Prod.ext (Prod.ext (funext fun j => ?_) rfl) ?_) (funext fun j => ?_)
          · simp [j.2]
          · simp
          · have h1 : ¬(j.1.val < i.val) := by omega
            simp [h1, j.2]
        right_inv := fun ⟨xall, ygt⟩ => Prod.ext (funext fun j => by
          dsimp only
          split_ifs with h1 h2
          · rfl
          · rfl
          · have : j = i := Fin.ext (by omega); subst this; rfl) rfl }
    have hcongr_c : PMF.condMutualInfo (P0.map fun ω =>
          ((Xall ω, fun j : {j : Fin m // i.val < j.val} => (ω j.1).2), (ω i).2, T ω)) =
        PMF.condMutualInfo (P0.map fun ω => (((R i ω, (ω i).1), suffX ω), (ω i).2, T ω)) := by
      refine PMF.condMutualInfo_map_congr_cond P0
        (C := fun ω => ((R i ω, (ω i).1), suffX ω))
        (C' := fun ω => (Xall ω, fun j : {j : Fin m // i.val < j.val} => (ω j.1).2))
        (fun ω => (ω i).2) T eC.injective fun ω _ => ?_
      refine Prod.ext (funext fun j => ?_) rfl
      dsimp only [eC, Equiv.coe_fn_mk, Xall, R, suffX]
      split_ifs with h1 h2
      · rfl
      · rfl
      · have : j = i := Fin.ext (by omega); subst this; rfl
    rw [hcongr_c]
    refine condMutualInfo_le_of_condIndep P0 (fun ω => (R i ω, (ω i).1)) suffX
      (fun ω => (ω i).2) T ?_
    have h0 := condMutualInfo_coord_indep_rest ν0 i
      (fun rest => (fun j : {j : Fin m // j.val < i.val} => (rest ⟨j.1, Fin.ne_of_lt j.2⟩).1,
        fun j : {j : Fin m // i.val < j.val} => (rest ⟨j.1, Fin.ne_of_gt j.2⟩).2))
      id Prod.snd Prod.fst
    have hle := PMF.condMutualInfo_map_le_of_comp P0 (fun ω => (R i ω, (ω i).1))
      (fun ω => (ω i).2) (fun ω => (ω i).2) (fun ω => fun j : {j : Fin m // j ≠ i} => ω j.1)
      suffX id (fun _ _ => rfl) (fun rest j => (rest ⟨j.1, Fin.ne_of_gt j.2⟩).1) (fun _ _ => rfl)
    exact le_antisymm (hle.trans_eq h0) (PMF.condMutualInfo_nonneg _)
  rw [Finset.sum_add_distrib]
  linarith

/-- **Deterministic Distributional Lower Bound for Two-Sided `OR_m(GHD_d)`**: for `m ≥ 1` and
`d ≥ 1000000`, any deterministic 2-party protocol `π` with error at most `1 / 160000000` on both
`P_NO = ν_0^m` and the uniform 1-planted-YES mixture `P_YES` satisfies `m * d ≤ 20000 * π.depth`. -/
theorem or_twoSidedGHD_det_lower_bound {m d : ℕ} (hm : 1 ≤ m) (hd : 1000000 ≤ d)
    (π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool)
    (hno : ((PMF.pi fun _ : Fin m => ghdNoDist (by omega : 100000 ≤ d)).toOuterMeasure
      {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}).toReal ≤ 1 / 160000000)
    (hyes : (∑ i : Fin m,
      ((PMF.pi fun j : Fin m => if j = i then ghdYesDist (by omega : 100000 ≤ d)
        else ghdNoDist (by omega : 100000 ≤ d)).toOuterMeasure
        {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal) / (m : ℝ) ≤
      1 / 160000000) :
    (m : ℝ) * (d : ℝ) ≤ 20000 * (π.depth : ℝ) := by
  classical
  have hd100 : 100000 ≤ d := by omega
  let ν0 := ghdNoDist hd100
  let ν1 := ghdYesDist hd100
  let P0 : PMF (Fin m → (Fin d → Bool) × (Fin d → Bool)) := PMF.pi fun _ : Fin m => ν0
  let P1 (i : Fin m) : PMF (Fin m → (Fin d → Bool) × (Fin d → Bool)) :=
    PMF.pi fun j : Fin m => if j = i then ν1 else ν0
  let L0 : Finset (Fin π.leafCount) := Finset.univ.filter fun ℓ => π.leafOutput ℓ = false
  let R (i : Fin m) (ω : Fin m → (Fin d → Bool) × (Fin d → Bool)) :
      ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
      ({j : Fin m // i.val < j.val} → Fin d → Bool) :=
    (fun j => (ω j.1).1, fun j => (ω j.1).2)
  -- For each coordinate `i : Fin m`, decompose by `R i ω = r` and apply
  -- `factorized_transcript_bound`
  have hper_i (i : Fin m) :
      (P0.toOuterMeasure {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal ≤
        (20000000 : ℝ) *
          ((P1 i).toOuterMeasure {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal +
        (2 / ((d : ℝ) / 5000)) *
          ((PMF.condMutualInfo (P0.map fun ω =>
              ((R i ω, (ω i).2), (ω i).1, π.leaf (fun j => (ω j).1) (fun j => (ω j).2))) +
            PMF.condMutualInfo (P0.map fun ω =>
              ((R i ω, (ω i).1), (ω i).2,
                π.leaf (fun j => (ω j).1) (fun j => (ω j).2)))) + 21) := by
    let T (ω : Fin m → (Fin d → Bool) × (Fin d → Bool)) : Fin π.leafCount :=
      π.leaf (fun j => (ω j).1) (fun j => (ω j).2)
    -- Splice functions reconstructing full Alice / Bob vectors from `r = (x_lt, y_gt)` and
    -- private suffixes/prefixes
    let spliceX (xlt : {j : Fin m // j.val < i.val} → Fin d → Bool) (x : Fin d → Bool)
        (xgt : {j : Fin m // i.val < j.val} → Fin d → Bool) : Fin m → Fin d → Bool :=
      fun j => if h1 : j.val < i.val then xlt ⟨j, h1⟩
        else if h2 : i.val < j.val then xgt ⟨j, h2⟩ else x
    let spliceY (ylt : {j : Fin m // j.val < i.val} → Fin d → Bool) (y : Fin d → Bool)
        (ygt : {j : Fin m // i.val < j.val} → Fin d → Bool) : Fin m → Fin d → Bool :=
      fun j => if h1 : j.val < i.val then ylt ⟨j, h1⟩
        else if h2 : i.val < j.val then ygt ⟨j, h2⟩ else y
    let eΩ : (Fin m → (Fin d → Bool) × (Fin d → Bool)) ≃
        (({j : Fin m // j.val < i.val} → Fin d → Bool) ×
         ({j : Fin m // i.val < j.val} → Fin d → Bool)) ×
        ((Fin d → Bool) × (Fin d → Bool)) ×
        (({j : Fin m // i.val < j.val} → Fin d → Bool) ×
         ({j : Fin m // j.val < i.val} → Fin d → Bool)) :=
      { toFun := fun ω => (R i ω, ω i, (fun j => (ω j.1).1, fun j => (ω j.1).2))
        invFun := fun q j =>
          (spliceX q.1.1 q.2.1.1 q.2.2.1 j, spliceY q.2.2.2 q.2.1.2 q.1.2 j)
        left_inv := fun ω => by
          funext j
          dsimp only [spliceX, spliceY, R]
          split_ifs with h1 h2
          · rfl
          · rfl
          · have : j = i := Fin.ext (by omega); subst this; rfl
        right_inv := fun ⟨⟨xlt, ygt⟩, ⟨xi, yi⟩, ⟨xgt, ylt⟩⟩ => by
          refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
            (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
          · dsimp only [R, spliceX]; rw [dite_eq_left j.2]
          · have h1 : ¬(j.1.val < i.val) := by have := j.2; omega
            dsimp only [R, spliceY]; rw [dite_eq_right h1, dite_eq_left j.2]
          · dsimp only [spliceX]; rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]
          · dsimp only [spliceY]; rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]
          · have h1 : ¬(j.1.val < i.val) := by have := j.2; omega
            dsimp only [spliceX]; rw [dite_eq_right h1, dite_eq_left j.2]
          · dsimp only [spliceY]; rw [dite_eq_left j.2] }
    -- Weight factors for `r = (xlt, ygt)`
    let wA_tot (ygt : {j : Fin m // i.val < j.val} → Fin d → Bool) : ℝ≥0∞ :=
      ∑ xgt : {j : Fin m // i.val < j.val} → Fin d → Bool,
        ∏ j : {j : Fin m // i.val < j.val}, ν0 (xgt j, ygt j)
    let wB_tot (xlt : {j : Fin m // j.val < i.val} → Fin d → Bool) : ℝ≥0∞ :=
      ∑ ylt : {j : Fin m // j.val < i.val} → Fin d → Bool,
        ∏ j : {j : Fin m // j.val < i.val}, ν0 (xlt j, ylt j)
    have hP_factor (ν_i : PMF ((Fin d → Bool) × (Fin d → Bool)))
        (r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
             ({j : Fin m // i.val < j.val} → Fin d → Bool))
        (p : (Fin d → Bool) × (Fin d → Bool))
        (xgt : {j : Fin m // i.val < j.val} → Fin d → Bool)
        (ylt : {j : Fin m // j.val < i.val} → Fin d → Bool) :
        (PMF.pi fun j : Fin m => if j = i then ν_i else ν0) (eΩ.symm (r, p, (xgt, ylt))) =
          ν_i p *
            (∏ j : {j : Fin m // i.val < j.val}, ν0 (xgt j, r.2 j)) *
            (∏ j : {j : Fin m // j.val < i.val}, ν0 (r.1 j, ylt j)) := by
      rw [PMF.pi_apply]
      let ltS : Finset (Fin m) := Finset.univ.filter fun j => j.val < i.val
      let gtS : Finset (Fin m) := Finset.univ.filter fun j => i.val < j.val
      have huniv : (Finset.univ : Finset (Fin m)) = insert i (gtS ∪ ltS) := by
        ext j; simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff,
          gtS, ltS, Fin.ext_iff]; omega
      have hni : i ∉ gtS ∪ ltS := by simp [gtS, ltS]
      have hdisj : Disjoint gtS ltS := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [gtS, ltS, mem_filter] at h1 h2; omega
      conv_lhs => rw [huniv]
      rw [Finset.prod_insert hni, Finset.prod_union hdisj, ← mul_assoc]
      congr 1
      · congr 1
        · simp [eΩ, spliceX, spliceY]
        · refine Finset.prod_bij (fun j hj => ⟨j, (mem_filter.mp hj).2⟩)
            (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
            (fun j hj => ?_)
          have hgt : i.val < j.val := (mem_filter.mp hj).2
          have hne : j ≠ i := Fin.ne_of_gt hgt
          have hnotlt : ¬(j.val < i.val) := by omega
          dsimp only [eΩ, Equiv.coe_fn_symm_mk, spliceX, spliceY]
          rw [ite_eq_right hne, dite_eq_right hnotlt, dite_eq_left hgt, dite_eq_right hnotlt,
            dite_eq_left hgt]
      · refine Finset.prod_bij (fun j hj => ⟨j, (mem_filter.mp hj).2⟩)
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
          (fun j hj => ?_)
        have hlt : j.val < i.val := (mem_filter.mp hj).2
        have hne : j ≠ i := Fin.ne_of_lt hlt
        dsimp only [eΩ, Equiv.coe_fn_symm_mk, spliceX, spliceY]
        rw [ite_eq_right hne, dite_eq_left hlt, dite_eq_left hlt]
    have hR_mass (r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
        ({j : Fin m // i.val < j.val} → Fin d → Bool)) :
        (P0.map (R i)) r = wA_tot r.2 * wB_tot r.1 := by
      rw [PMF.map_apply, tsum_fintype]
      trans (∑ q, if r = q.1 then P0 (eΩ.symm q) else 0)
      · exact Fintype.sum_equiv eΩ _ _ fun ω => by
          rw [eΩ.symm_apply_apply]; by_cases h : r = R i ω <;> simp [h, eΩ]
      rw [Fintype.sum_prod_type]
      have hpull (r' : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
          ({j : Fin m // i.val < j.val} → Fin d → Bool)) :
          (∑ q2, if r = r' then P0 (eΩ.symm (r', q2)) else 0) =
            if r = r' then ∑ q2, P0 (eΩ.symm (r', q2)) else 0 := by
        by_cases h : r = r' <;> simp [h]
      simp_rw [hpull]
      rw [Finset.sum_ite_eq, ite_eq_left (mem_univ r), Fintype.sum_prod_type]
      conv_lhs => arg 2; ext p; rw [Fintype.sum_prod_type]
      have hP0_eq (p : (Fin d → Bool) × (Fin d → Bool))
          (xgt : {j : Fin m // i.val < j.val} → Fin d → Bool)
          (ylt : {j : Fin m // j.val < i.val} → Fin d → Bool) :
          P0 (eΩ.symm (r, p, (xgt, ylt))) =
            ν0 p * (∏ j : {j : Fin m // i.val < j.val}, ν0 (xgt j, r.2 j)) *
              (∏ j : {j : Fin m // j.val < i.val}, ν0 (r.1 j, ylt j)) := by
        simpa [P0] using hP_factor ν0 r p xgt ylt
      simp_rw [hP0_eq, ← Finset.mul_sum, ← Finset.sum_mul]
      have hν0_sum : ∑ p : (Fin d → Bool) × (Fin d → Bool), ν0 p = 1 :=
        (tsum_fintype (f := fun p => ν0 p)).symm.trans ν0.tsum_coe
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hν0_sum, one_mul]
      rfl
    -- Per-`r` factorized bound
    have hper_r (r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
        ({j : Fin m // i.val < j.val} → Fin d → Bool))
        (hr : (P0.map (R i)) r ≠ 0) :
        let cond_r := PMF.conditionalSnd (P0.map fun ω => (R i ω, ω)) r
        let joint_r := cond_r.map fun ω => ((ω i).1, (ω i).2, T ω)
        ((P0.map (R i)) r).toReal *
            (∑ p : (Fin d → Bool) × (Fin d → Bool), ∑ ℓ ∈ L0,
              (ν0 p).toReal *
                (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                    ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
                 ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                    ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal)) ≤
          ((P0.map (R i)) r).toReal *
            ((20000000 : ℝ) * (∑ p : (Fin d → Bool) × (Fin d → Bool), ∑ ℓ ∈ L0,
              (ν1 p).toReal *
                (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                    ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
                 ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                    ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal)) +
             (2 / ((d : ℝ) / 5000)) * (internalInfoCost joint_r + 21)) := by
      intro cond_r joint_r
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hwA_ne : wA_tot r.2 ≠ 0 := by
        intro hz; rw [hR_mass r, hz, zero_mul] at hr; exact hr rfl
      have hwB_ne : wB_tot r.1 ≠ 0 := by
        intro hz; rw [hR_mass r, hz, mul_zero] at hr; exact hr rfl
      have hwA_top : wA_tot r.2 ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
      have hwB_top : wB_tot r.1 ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
      let a (ℓ : Fin π.leafCount) (x : Fin d → Bool) : ℝ :=
        ((∑ xgt : {j : Fin m // i.val < j.val} → Fin d → Bool,
            if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
              ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal
      let b (ℓ : Fin π.leafCount) (y : Fin d → Bool) : ℝ :=
        ((∑ ylt : {j : Fin m // j.val < i.val} → Fin d → Bool,
            if spliceY ylt y r.2 ∈ π.leafBob ℓ then
              ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal
      have hfactor_enn (x y : Fin d → Bool) (ℓ : Fin π.leafCount) :
          joint_r (x, y, ℓ) = ν0 (x, y) * ENNReal.ofReal (a ℓ x * b ℓ y) := by
        have hcond_pt (ω : Fin m → (Fin d → Bool) × (Fin d → Bool)) :
            cond_r ω = (if R i ω = r then P0 ω else 0) / (P0.map (R i)) r :=
          PMF.conditionalSnd_map_prodMk_apply P0 (R i) hr ω
        have h1 : joint_r (x, y, ℓ) =
            (∑ ω : Fin m → (Fin d → Bool) × (Fin d → Bool),
              if (x, y, ℓ) = ((ω i).1, (ω i).2, T ω) then
                if R i ω = r then P0 ω else 0 else 0) / (P0.map (R i)) r := by
          dsimp only [joint_r]
          rw [PMF.map_apply, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hcond_pt, div_eq_mul_inv]; split_ifs <;> simp
        rw [h1]
        have heq_sum := Fintype.sum_equiv eΩ
          (fun ω => if (x, y, ℓ) = ((ω i).1, (ω i).2, T ω) then
            if R i ω = r then P0 ω else 0 else 0)
          (fun q => if (x, y, ℓ) = (q.2.1.1, q.2.1.2,
              π.leaf (spliceX q.1.1 q.2.1.1 q.2.2.1) (spliceY q.2.2.2 q.2.1.2 q.1.2)) then
            if q.1 = r then P0 (eΩ.symm q) else 0 else 0)
          (fun ω => by
            have hT : T ω = π.leaf (spliceX (R i ω).1 (ω i).1 (fun j => (ω j.1).1))
                (spliceY (fun j => (ω j.1).2) (ω i).2 (R i ω).2) := by
              dsimp only [T]
              congr 1 <;> funext j <;> dsimp only [spliceX, spliceY, R] <;>
                split_ifs with h1 h2 <;> try rfl
              · have : j = i := Fin.ext (by omega); subst this; rfl
              · have : j = i := Fin.ext (by omega); subst this; rfl
            rw [eΩ.symm_apply_apply]
            dsimp only [eΩ, Equiv.coe_fn_mk]
            rw [hT])
        rw [heq_sum, Fintype.sum_prod_type]
        have hr_only : ∑ r' : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
              ({j : Fin m // i.val < j.val} → Fin d → Bool),
            ∑ q2 : ((Fin d → Bool) × (Fin d → Bool)) ×
              (({j : Fin m // i.val < j.val} → Fin d → Bool) ×
               ({j : Fin m // j.val < i.val} → Fin d → Bool)),
            (if (x, y, ℓ) = (q2.1.1, q2.1.2,
                π.leaf (spliceX r'.1 q2.1.1 q2.2.1) (spliceY q2.2.2 q2.1.2 r'.2)) then
              if r' = r then P0 (eΩ.symm (r', q2)) else 0 else 0) =
            ∑ xgt : {j : Fin m // i.val < j.val} → Fin d → Bool,
            ∑ ylt : {j : Fin m // j.val < i.val} → Fin d → Bool,
              if spliceX r.1 x xgt ∈ π.leafAlice ℓ ∧ spliceY ylt y r.2 ∈ π.leafBob ℓ then
                P0 (eΩ.symm (r, (x, y), (xgt, ylt))) else 0 := by
          have h1 (r' : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
              ({j : Fin m // i.val < j.val} → Fin d → Bool)) :
              (∑ q2 : ((Fin d → Bool) × (Fin d → Bool)) ×
                (({j : Fin m // i.val < j.val} → Fin d → Bool) ×
                 ({j : Fin m // j.val < i.val} → Fin d → Bool)),
                if (x, y, ℓ) = (q2.1.1, q2.1.2,
                  π.leaf (spliceX r'.1 q2.1.1 q2.2.1) (spliceY q2.2.2 q2.1.2 r'.2)) then
                  if r' = r then P0 (eΩ.symm (r', q2)) else 0 else 0) =
              if r' = r then
                ∑ xgt, ∑ ylt,
                  if spliceX r.1 x xgt ∈ π.leafAlice ℓ ∧ spliceY ylt y r.2 ∈ π.leafBob ℓ then
                    P0 (eΩ.symm (r, (x, y), (xgt, ylt))) else 0
              else 0 := by
            by_cases hrr : r' = r
            · rcases hrr with rfl
              simp only [ite_true]
              rw [Fintype.sum_prod_type]
              conv_lhs => arg 2; ext p; rw [Fintype.sum_prod_type]
              have hxy (p : (Fin d → Bool) × (Fin d → Bool)) :
                  (∑ xgt, ∑ ylt, if (x, y, ℓ) = (p.1, p.2,
                      π.leaf (spliceX r'.1 p.1 xgt) (spliceY ylt p.2 r'.2)) then
                    P0 (eΩ.symm (r', p, (xgt, ylt))) else 0) =
                  if p = (x, y) then
                    ∑ xgt, ∑ ylt,
                      if spliceX r'.1 x xgt ∈ π.leafAlice ℓ ∧ spliceY ylt y r'.2 ∈ π.leafBob ℓ then
                        P0 (eΩ.symm (r', (x, y), (xgt, ylt))) else 0
                  else 0 := by
                by_cases hp : p = (x, y)
                · rcases hp with rfl
                  simp only [ite_true, Prod.mk.injEq, true_and]
                  refine Finset.sum_congr rfl fun xgt _ => Finset.sum_congr rfl fun ylt _ => ?_
                  simp_rw [eq_comm (a := ℓ), Protocol.leaf_eq_iff]
                · simp only [hp, ite_false]
                  refine Finset.sum_eq_zero fun xgt _ => Finset.sum_eq_zero fun ylt _ => ?_
                  have hne : ¬((x, y, ℓ) = (p.1, p.2,
                      π.leaf (spliceX r'.1 p.1 xgt) (spliceY ylt p.2 r'.2))) := by
                    intro h; apply hp
                    exact Prod.ext (congrArg Prod.fst h).symm
                      (congrArg (fun q => q.2.1) h).symm
                  simp [hne]
              simp_rw [hxy]
              simp
            · simp [hrr]
          simp_rw [h1]
          simp
        rw [hr_only, hR_mass r]
        have hP0_eq (xgt : {j : Fin m // i.val < j.val} → Fin d → Bool)
            (ylt : {j : Fin m // j.val < i.val} → Fin d → Bool) :
            P0 (eΩ.symm (r, (x, y), (xgt, ylt))) =
              ν0 (x, y) * (∏ j, ν0 (xgt j, r.2 j)) * (∏ j, ν0 (r.1 j, ylt j)) := by
          simpa [P0] using hP_factor ν0 r (x, y) xgt ylt
        have hnum : (∑ xgt, ∑ ylt,
              if spliceX r.1 x xgt ∈ π.leafAlice ℓ ∧ spliceY ylt y r.2 ∈ π.leafBob ℓ then
                P0 (eΩ.symm (r, (x, y), (xgt, ylt))) else 0) =
            ν0 (x, y) *
              (∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
                ∏ j, ν0 (xgt j, r.2 j) else 0) *
              (∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then
                ∏ j, ν0 (r.1 j, ylt j) else 0) := by
          simp_rw [hP0_eq]
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xgt _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          by_cases hxA : spliceX r.1 x xgt ∈ π.leafAlice ℓ
          · simp only [hxA, true_and, ite_true]
            refine Finset.sum_congr rfl fun ylt _ => by
              by_cases hyB : spliceY ylt y r.2 ∈ π.leafBob ℓ <;> simp [hyB, mul_assoc]
          · simp [hxA]
        rw [hnum]
        have hdiv_eq :
            ν0 (x, y) *
              (∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then ∏ j, ν0 (xgt j, r.2 j) else 0) *
              (∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then ∏ j, ν0 (r.1 j, ylt j) else 0) /
              (wA_tot r.2 * wB_tot r.1) =
            ν0 (x, y) *
              (((∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
                  ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2) *
               ((∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then
                  ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1)) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hwA_ne) (Or.inl hwA_top),
            div_eq_mul_inv, div_eq_mul_inv]
          ring
        rw [hdiv_eq]
        congr 1
        have htopA : (∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
            ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2 ≠ ⊤ :=
          ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => by
            split_ifs
            · exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
            · exact ENNReal.zero_ne_top) hwA_ne
        have htopB : (∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then
            ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1 ≠ ⊤ :=
          ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => by
            split_ifs
            · exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
            · exact ENNReal.zero_ne_top) hwB_ne
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htopA,
          ENNReal.ofReal_toReal htopB]
      have hsum1 (x y : Fin d → Bool) : ∑ ℓ : Fin π.leafCount, a ℓ x * b ℓ y = 1 := by
        have h1 : ∑ ℓ : Fin π.leafCount,
            ((∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
                ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2) *
            ((∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then
                ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1) = 1 := by
          have hmul_div (ℓ : Fin π.leafCount) :
              ((∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
                  ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2) *
              ((∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then
                  ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1) =
              (∑ xgt, ∑ ylt, if π.leaf (spliceX r.1 x xgt) (spliceY ylt y r.2) = ℓ then
                  (∏ j, ν0 (xgt j, r.2 j)) * (∏ j, ν0 (r.1 j, ylt j)) else 0) /
                (wA_tot r.2 * wB_tot r.1) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hwA_ne) (Or.inl hwA_top)]
            have hnum : (∑ xgt, if spliceX r.1 x xgt ∈ π.leafAlice ℓ then
                  ∏ j, ν0 (xgt j, r.2 j) else 0) *
                (∑ ylt, if spliceY ylt y r.2 ∈ π.leafBob ℓ then
                  ∏ j, ν0 (r.1 j, ylt j) else 0) =
                ∑ xgt, ∑ ylt, if π.leaf (spliceX r.1 x xgt) (spliceY ylt y r.2) = ℓ then
                  (∏ j, ν0 (xgt j, r.2 j)) * (∏ j, ν0 (r.1 j, ylt j)) else 0 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun xgt _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ylt _ => ?_
              simp_rw [Protocol.leaf_eq_iff]
              by_cases h1 : spliceX r.1 x xgt ∈ π.leafAlice ℓ <;>
                by_cases h2 : spliceY ylt y r.2 ∈ π.leafBob ℓ <;> simp [h1, h2]
            rw [← hnum]; ring
          simp_rw [hmul_div, div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_comm]
          have hswap : (∑ xgt, ∑ ℓ : Fin π.leafCount, ∑ ylt,
                if π.leaf (spliceX r.1 x xgt) (spliceY ylt y r.2) = ℓ then
                  (∏ j, ν0 (xgt j, r.2 j)) * (∏ j, ν0 (r.1 j, ylt j)) else 0) =
              wA_tot r.2 * wB_tot r.1 := by
            dsimp only [wA_tot, wB_tot]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xgt _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ylt _ => by simp
          rw [hswap, ENNReal.div_self (mul_ne_zero hwA_ne hwB_ne)
            (ENNReal.mul_ne_top hwA_top hwB_top)]
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_one, ENNReal.toReal_sum fun ℓ _ => ENNReal.mul_ne_top
          (ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => by
            split_ifs
            · exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
            · exact ENNReal.zero_ne_top) hwA_ne)
          (ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => by
            split_ifs
            · exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
            · exact ENNReal.zero_ne_top) hwB_ne)] at h2
        simpa only [a, b, ENNReal.toReal_mul] using h2
      have hft := factorized_transcript_bound hd100 L0 a b
        (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) hsum1 joint_r
        hfactor_enn
      simpa only [Finset.sum_comm (s := L0)] using hft
    -- Sum `hper_r` over all `r`!
    have hprob_sum (ν_i : PMF ((Fin d → Bool) × (Fin d → Bool))) :
        ((PMF.pi fun j : Fin m => if j = i then ν_i else ν0).toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal =
        ∑ r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
            ({j : Fin m // i.val < j.val} → Fin d → Bool),
          ((P0.map (R i)) r).toReal *
            ∑ p : (Fin d → Bool) × (Fin d → Bool), ∑ ℓ ∈ L0,
              (ν_i p).toReal *
                (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                    ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
                 ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                    ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal) := by
      rw [PMF.toOuterMeasure_apply_toReal]
      trans (∑ q,
        if π.run (spliceX q.1.1 q.2.1.1 q.2.2.1) (spliceY q.2.2.2 q.2.1.2 q.1.2) = false
        then ((PMF.pi fun j : Fin m => if j = i then ν_i else ν0) (eΩ.symm q)).toReal else 0)
      · exact Fintype.sum_equiv eΩ _ _ fun ω => by
          have hrun : π.run (fun j => (ω j).1) (fun j => (ω j).2) =
              π.run (spliceX (R i ω).1 (ω i).1 (fun j => (ω j.1).1))
                (spliceY (fun j => (ω j.1).2) (ω i).2 (R i ω).2) := by
            congr 1 <;> funext j <;> dsimp only [spliceX, spliceY, R] <;>
              split_ifs with h1 h2 <;> try rfl
            · have : j = i := Fin.ext (by omega); subst this; rfl
            · have : j = i := Fin.ext (by omega); subst this; rfl
          rw [eΩ.symm_apply_apply]
          simp only [Set.mem_ofPred_eq, eΩ, Equiv.coe_fn_mk, hrun]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      by_cases hr : (P0.map (R i)) r = 0
      · rw [hr, ENNReal.toReal_zero, zero_mul]
        have hw0 : wA_tot r.2 = 0 ∨ wB_tot r.1 = 0 := mul_eq_zero.mp (hR_mass r ▸ hr)
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun xgt _ => Finset.sum_eq_zero fun ylt _ => ?_
        split_ifs
        · rw [hP_factor ν_i r p xgt ylt]
          rcases hw0 with hA0 | hB0
          · have hx0 : (∏ j, ν0 (xgt j, r.2 j)) = 0 :=
              Finset.sum_eq_zero_iff.mp hA0 xgt (mem_univ _)
            simp [hx0]
          · have hy0 : (∏ j, ν0 (r.1 j, ylt j)) = 0 :=
              Finset.sum_eq_zero_iff.mp hB0 ylt (mem_univ _)
            simp [hy0]
        · rfl
      · have hwA_ne : wA_tot r.2 ≠ 0 := fun hz => hr (by rw [hR_mass r, hz, zero_mul])
        have hwB_ne : wB_tot r.1 ≠ 0 := fun hz => hr (by rw [hR_mass r, hz, mul_zero])
        have hwA_top : wA_tot r.2 ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
        have hwB_top : wB_tot r.1 ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
        rw [hR_mass r, ENNReal.toReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hleaf (xgt : {j : Fin m // i.val < j.val} → Fin d → Bool)
            (ylt : {j : Fin m // j.val < i.val} → Fin d → Bool) :
            (if π.run (spliceX r.1 p.1 xgt) (spliceY ylt p.2 r.2) = false then
              ((PMF.pi fun j : Fin m => if j = i then ν_i else ν0)
                (eΩ.symm (r, p, (xgt, ylt)))).toReal else 0) =
            ∑ ℓ ∈ L0, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ ∧
                spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
              (ν_i p).toReal * ((∏ j, ν0 (xgt j, r.2 j)).toReal *
                (∏ j, ν0 (r.1 j, ylt j)).toReal) else 0 := by
          let ℓ0 := π.leaf (spliceX r.1 p.1 xgt) (spliceY ylt p.2 r.2)
          have hrun_eq : π.run (spliceX r.1 p.1 xgt) (spliceY ylt p.2 r.2) = π.leafOutput ℓ0 :=
            π.run_eq_leafOutput_leaf _ _
          have hpt (ℓ : Fin π.leafCount) :
              (spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ ∧ spliceY ylt p.2 r.2 ∈ π.leafBob ℓ) ↔
                ℓ0 = ℓ := Protocol.leaf_eq_iff.symm
          simp_rw [hpt]
          rw [hrun_eq]
          by_cases h0 : π.leafOutput ℓ0 = false
          · have hmem : ℓ0 ∈ L0 := mem_filter.mpr ⟨mem_univ _, h0⟩
            simp only [h0, ite_true, Finset.sum_ite_eq, hmem, hP_factor ν_i r p xgt ylt,
              ENNReal.toReal_mul, mul_assoc]
          · have hnot : ℓ0 ∉ L0 := by simp [L0, h0]
            simp [h0, hnot]
        simp_rw [hleaf]
        rw [Finset.sum_comm]
        have hswap : (∑ xgt, ∑ ℓ ∈ L0, ∑ ylt,
              if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ ∧ spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                (ν_i p).toReal * ((∏ j, ν0 (xgt j, r.2 j)).toReal *
                  (∏ j, ν0 (r.1 j, ylt j)).toReal) else 0) =
            ∑ ℓ ∈ L0, (ν_i p).toReal *
              ((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                  (∏ j, ν0 (xgt j, r.2 j)).toReal else 0) *
               (∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                  (∏ j, ν0 (r.1 j, ylt j)).toReal else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xgt _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          by_cases hxA : spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ
          · simp only [hxA, true_and, ite_true]
            refine Finset.sum_congr rfl fun ylt _ => by
              by_cases hyB : spliceY ylt p.2 r.2 ∈ π.leafBob ℓ <;> simp [hyB]
          · simp [hxA]
        rw [← Finset.sum_comm]
        have h2 : ∑ xgt, ∑ ylt, ∑ ℓ ∈ L0,
              (if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ ∧ spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                (ν_i p).toReal * ((∏ j, ν0 (xgt j, r.2 j)).toReal *
                  (∏ j, ν0 (r.1 j, ylt j)).toReal) else 0) =
            ∑ xgt, ∑ ℓ ∈ L0, ∑ ylt,
              if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ ∧ spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                (ν_i p).toReal * ((∏ j, ν0 (xgt j, r.2 j)).toReal *
                  (∏ j, ν0 (r.1 j, ylt j)).toReal) else 0 :=
          Finset.sum_congr rfl fun xgt _ => Finset.sum_comm
        rw [h2, hswap]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hwA_pos : 0 < (wA_tot r.2).toReal := ENNReal.toReal_pos hwA_ne hwA_top
        have hwB_pos : 0 < (wB_tot r.1).toReal := ENNReal.toReal_pos hwB_ne hwB_top
        have hsumA : ((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
            ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal =
          (∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
            (∏ j, ν0 (xgt j, r.2 j)).toReal else 0) / (wA_tot r.2).toReal := by
          rw [ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => by
            split_ifs
            · exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
            · exact ENNReal.zero_ne_top]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        have hsumB : ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
            ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal =
          (∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
            (∏ j, ν0 (r.1 j, ylt j)).toReal else 0) / (wB_tot r.1).toReal := by
          rw [ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => by
            split_ifs
            · exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top ν0 _
            · exact ENNReal.zero_ne_top]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        rw [hsumA, hsumB]
        field_simp [hwA_pos.ne', hwB_pos.ne']
    have hP0_eq : P0 = PMF.pi fun j : Fin m => if j = i then ν0 else ν0 := by
      dsimp only [P0]; congr 1; funext j; split_ifs <;> rfl
    rw [hP0_eq, hprob_sum ν0]
    have hP1_eq := hprob_sum ν1
    dsimp only [P1]
    rw [hP1_eq]
    have hsum_r : ∑ r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
          ({j : Fin m // i.val < j.val} → Fin d → Bool),
        ((P0.map (R i)) r).toReal *
          (∑ p, ∑ ℓ ∈ L0, (ν0 p).toReal *
            (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
             ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal)) ≤
        ∑ r, ((P0.map (R i)) r).toReal *
          ((20000000 : ℝ) * (∑ p, ∑ ℓ ∈ L0, (ν1 p).toReal *
            (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
             ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal)) +
           (2 / ((d : ℝ) / 5000)) *
            (internalInfoCost ((PMF.conditionalSnd (P0.map fun ω => (R i ω, ω)) r).map fun ω =>
              ((ω i).1, (ω i).2, T ω)) + 21)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : (P0.map (R i)) r = 0
      · simp [hr]
      · exact hper_r r hr
    have havg_ic := sum_internalInfoCost_conditionalSnd P0 (R i)
      (fun ω => (ω i).1) (fun ω => (ω i).2) T
    have hr_sum1 : ∑ r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
        ({j : Fin m // i.val < j.val} → Fin d → Bool), ((P0.map (R i)) r).toReal = 1 :=
      PMF.sum_toReal (P0.map (R i))
    refine hsum_r.trans_eq ?_
    have hrhs_split :
        ∑ r : ({j : Fin m // j.val < i.val} → Fin d → Bool) ×
            ({j : Fin m // i.val < j.val} → Fin d → Bool),
          ((P0.map (R i)) r).toReal *
            ((20000000 : ℝ) * (∑ p, ∑ ℓ ∈ L0, (ν1 p).toReal *
              (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                  ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
               ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                  ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal)) +
             (2 / ((d : ℝ) / 5000)) *
              (internalInfoCost ((PMF.conditionalSnd (P0.map fun ω => (R i ω, ω)) r).map fun ω =>
                ((ω i).1, (ω i).2, T ω)) + 21)) =
        (∑ r, ((P0.map (R i)) r).toReal *
          ((20000000 : ℝ) * (∑ p, ∑ ℓ ∈ L0, (ν1 p).toReal *
            (((∑ xgt, if spliceX r.1 p.1 xgt ∈ π.leafAlice ℓ then
                ∏ j, ν0 (xgt j, r.2 j) else 0) / wA_tot r.2).toReal *
             ((∑ ylt, if spliceY ylt p.2 r.2 ∈ π.leafBob ℓ then
                ∏ j, ν0 (r.1 j, ylt j) else 0) / wB_tot r.1).toReal)))) +
        (∑ r, ((P0.map (R i)) r).toReal *
          ((2 / ((d : ℝ) / 5000)) *
            (internalInfoCost ((PMF.conditionalSnd (P0.map fun ω => (R i ω, ω)) r).map fun ω =>
              ((ω i).1, (ω i).2, T ω)) + 21))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => mul_add _ _ _
    rw [hrhs_split]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    · calc ∑ r, ((P0.map (R i)) r).toReal *
              ((2 / ((d : ℝ) / 5000)) *
                (internalInfoCost ((PMF.conditionalSnd (P0.map fun ω => (R i ω, ω)) r).map fun ω =>
                  ((ω i).1, (ω i).2, T ω)) + 21))
          = (2 / ((d : ℝ) / 5000)) *
              ((∑ r, ((P0.map (R i)) r).toReal *
                internalInfoCost ((PMF.conditionalSnd (P0.map fun ω => (R i ω, ω)) r).map fun ω =>
                  ((ω i).1, (ω i).2, T ω))) + 21 * ∑ r, ((P0.map (R i)) r).toReal) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = (2 / ((d : ℝ) / 5000)) *
              ((PMF.condMutualInfo (P0.map fun ω => ((R i ω, (ω i).2), (ω i).1, T ω)) +
                PMF.condMutualInfo (P0.map fun ω => ((R i ω, (ω i).1), (ω i).2, T ω))) + 21) := by
            rw [havg_ic, hr_sum1, mul_one]
        _ = _ := by rw [← hP0_eq]
  -- Average `hper_i` over `i : Fin m` and apply `internalInfoCost_directSum_le`
  have hP0_false : 1 - 1 / 160000000 ≤
      (P0.toOuterMeasure {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal := by
    have hadd : (P0.toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal +
        (P0.toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}).toReal = 1 := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib, ← PMF.sum_toReal P0]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [Set.mem_ofPred_eq]
      by_cases h : π.run (fun j => (ω j).1) (fun j => (ω j).2) = false <;> simp [h]
    linarith
  have hds := internalInfoCost_directSum_le ν0 π
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum_all
  have hrhs_bound :
      (m : ℝ) * (1 - 1 / 160000000) ≤
        (20000000 : ℝ) * ((m : ℝ) * (1 / 160000000)) +
        (2 / ((d : ℝ) / 5000)) * ((π.depth : ℝ) + 21 * (m : ℝ)) := by
    have h1 : (m : ℝ) * (1 - 1 / 160000000) ≤
        (m : ℝ) * (P0.toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal :=
      mul_le_mul_of_nonneg_left hP0_false (Nat.cast_nonneg m)
    have h2 : ∑ i : Fin m, ((P1 i).toOuterMeasure
        {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal ≤
        (m : ℝ) * (1 / 160000000) := by
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have := (div_le_iff₀ hmpos).mp hyes
      linarith
    have h3 : ∑ i : Fin m, ((20000000 : ℝ) * ((P1 i).toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal +
        (2 / ((d : ℝ) / 5000)) *
          ((PMF.condMutualInfo (P0.map fun ω =>
              ((R i ω, (ω i).2), (ω i).1, π.leaf (fun j => (ω j).1) (fun j => (ω j).2))) +
            PMF.condMutualInfo (P0.map fun ω =>
              ((R i ω, (ω i).1), (ω i).2, π.leaf (fun j => (ω j).1) (fun j => (ω j).2)))) + 21)) ≤
        (20000000 : ℝ) * ((m : ℝ) * (1 / 160000000)) +
        (2 / ((d : ℝ) / 5000)) * ((π.depth : ℝ) + 21 * (m : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hmul1 : (20000000 : ℝ) * ∑ i : Fin m, ((P1 i).toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal ≤
          (20000000 : ℝ) * ((m : ℝ) * (1 / 160000000)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hmul2 : (2 / ((d : ℝ) / 5000)) *
          ((∑ i : Fin m, (PMF.condMutualInfo (P0.map fun ω =>
              ((R i ω, (ω i).2), (ω i).1, π.leaf (fun j => (ω j).1) (fun j => (ω j).2))) +
            PMF.condMutualInfo (P0.map fun ω =>
              ((R i ω, (ω i).1), (ω i).2, π.leaf (fun j => (ω j).1) (fun j => (ω j).2))))) +
            (m : ℝ) * 21) ≤
          (2 / ((d : ℝ) / 5000)) * ((π.depth : ℝ) + 21 * (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      linarith
    exact h1.trans (hsum_all.trans h3)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR : (1000000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul_d := mul_le_mul_of_nonneg_right hrhs_bound hdpos.le
  have hsimp : (2 / ((d : ℝ) / 5000)) * ((π.depth : ℝ) + 21 * (m : ℝ)) * (d : ℝ) =
      10000 * ((π.depth : ℝ) + 21 * (m : ℝ)) := by field_simp [hdpos.ne']; ring
  rw [add_mul, hsimp] at hmul_d
  nlinarith

/-- Swapping a `tsum` and a finite `Finset.sum` in `ℝ≥0∞`. -/
private theorem tsum_finset_sum_ennreal {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, tsum_add, ih]

/-- **Public-Coin Communication Lower Bound for Two-Sided `OR_m(GHD_d)`**: for `m ≥ 1` and
`d ≥ 1000000`, any public-coin protocol `ρ` of depth at most `C` that decides two-sided
`OR_m(GHD_d)` with error at most `1 / 3` on every promise NO and YES instance satisfies
`m * d ≤ 8000000 * C`. -/
theorem or_twoSidedGHD_pub_lower_bound {m d C : ℕ} (hm : 1 ≤ m) (hd : 1000000 ≤ d)
    (ρ : PublicCoin (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool)
    (hdepth : ρ.depth ≤ C)
    (hno : ∀ x y, TwoSidedGHD_NO x y →
      (ρ.toOuterMeasure {π | π.run x y ≠ false}).toReal ≤ 1 / 3)
    (hyes : ∀ x y, TwoSidedGHD_YES x y →
      (ρ.toOuterMeasure {π | π.run x y ≠ true}).toReal ≤ 1 / 3) :
    (m : ℝ) * (d : ℝ) ≤ 8000000 * (C : ℝ) := by
  classical
  have hd100 : 100000 ≤ d := by omega
  let ρ' := ρ.amplify 200
  have hdepth' : ρ'.depth ≤ 400 * C := by
    have h := PublicCoin.depth_amplify_le hdepth 200
    have h400 : (2 : ℕ∞) * (200 : ℕ) * (C : ℕ∞) = 400 * (C : ℕ∞) := by norm_cast
    simpa only [ρ', h400] using h
  have herr_pow : ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 200) ≤ 1 / 320000000 := by
    have hbase : 4 * (1 / 3 : ℝ) * (1 - 1 / 3) = 8 / 9 := by norm_num
    rw [hbase]
    have h20 : (8 / 9 : ℝ) ^ 20 ≤ 1 / 10 := by norm_num
    have h200 : (8 / 9 : ℝ) ^ 200 = ((8 / 9 : ℝ) ^ 20) ^ 10 := by rw [← pow_mul]
    rw [h200]
    calc ((8 / 9 : ℝ) ^ 20) ^ 10 ≤ (1 / 10 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h20 10
      _ ≤ 1 / 320000000 := by norm_num
  have hno' (x y : Fin m → Fin d → Bool) (hN : TwoSidedGHD_NO x y) :
      (ρ'.toOuterMeasure {π | π.run x y = true}).toReal ≤ 1 / 320000000 := by
    have hsol : ρ.Solves (1 / 3) (fun _ _ b => false = b) {x} {y} := by
      intro x' hx' y' hy'
      rw [Set.mem_singleton_iff] at hx' hy'
      rcases hx' with rfl; rcases hy' with rfl
      have hset : {π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool |
            ¬false = π.run x' y'} = {π | π.run x' y' ≠ false} := by
        ext π; exact ne_comm
      rw [PublicCoin.errorProb, PMF.errorProb, hset]
      exact hno x' y' hN
    have hamp := (hsol.amplify (by norm_num) 200) x rfl y rfl
    have hset : {π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool |
          π.run x y = true} = {π | ¬false = π.run x y} := by
      ext π; cases π.run x y <;> simp
    rw [hset]
    exact hamp.trans herr_pow
  have hyes' (x y : Fin m → Fin d → Bool) (hY : TwoSidedGHD_YES x y) :
      (ρ'.toOuterMeasure {π | π.run x y = false}).toReal ≤ 1 / 320000000 := by
    have hsol : ρ.Solves (1 / 3) (fun _ _ b => true = b) {x} {y} := by
      intro x' hx' y' hy'
      rw [Set.mem_singleton_iff] at hx' hy'
      rcases hx' with rfl; rcases hy' with rfl
      have hset : {π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool |
            ¬true = π.run x' y'} = {π | π.run x' y' ≠ true} := by
        ext π; exact ne_comm
      rw [PublicCoin.errorProb, PMF.errorProb, hset]
      exact hyes x' y' hY
    have hamp := (hsol.amplify (by norm_num) 200) x rfl y rfl
    have hset : {π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool |
          π.run x y = false} = {π | ¬true = π.run x y} := by
      ext π; cases π.run x y <;> simp
    rw [hset]
    exact hamp.trans herr_pow
  -- Yao's minimax: extract a single deterministic protocol `π ∈ ρ'.support`
  let P0 : PMF (Fin m → (Fin d → Bool) × (Fin d → Bool)) := PMF.pi fun _ : Fin m => ghdNoDist hd100
  let P1 (i : Fin m) : PMF (Fin m → (Fin d → Bool) × (Fin d → Bool)) :=
    PMF.pi fun j : Fin m => if j = i then ghdYesDist hd100 else ghdNoDist hd100
  let err (π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool) : ℝ :=
    (P0.toOuterMeasure {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}).toReal +
    (∑ i : Fin m, ((P1 i).toOuterMeasure
      {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal) / (m : ℝ)
  have hP0_supp (ω : Fin m → (Fin d → Bool) × (Fin d → Bool)) (hω : ω ∈ P0.support) :
      TwoSidedGHD_NO (fun j => (ω j).1) (fun j => (ω j).2) := by
    intro j
    rw [PMF.mem_support_iff] at hω
    have hj : ghdNoDist hd100 (ω j) ≠ 0 := by
      intro hz; apply hω
      simp only [P0, PMF.pi_apply]
      exact Finset.prod_eq_zero (mem_univ j) hz
    exact mem_bandSet_of_ghdNoDist_ne_zero hd100 hj
  have hP1_supp (i : Fin m) (ω : Fin m → (Fin d → Bool) × (Fin d → Bool))
      (hω : ω ∈ (P1 i).support) :
      TwoSidedGHD_YES (fun j => (ω j).1) (fun j => (ω j).2) := by
    refine ⟨i, ?_⟩
    rw [PMF.mem_support_iff] at hω
    have hi : ghdYesDist hd100 (ω i) ≠ 0 := by
      intro hz; apply hω
      simp only [P1, PMF.pi_apply]
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hz])
    exact mem_farSet_of_ghdYesDist_ne_zero hd100 hi
  -- Compute expected `err π` over `π ~ ρ'` via Fubini (countable `ρ'` × finite `Ω`)
  have hex_det : ∃ π ∈ ρ'.support, err π ≤ 1 / 160000000 := by
    by_contra hall; push Not at hall
    have hE0 : (∑' π, ρ' π * P0.toOuterMeasure
        {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}) ≤
        ENNReal.ofReal (1 / 320000000) := by
      have hfub : (∑' π, ρ' π * P0.toOuterMeasure
            {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}) =
          ∑ ω, P0 ω * ρ'.toOuterMeasure
            {π | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true} := by
        simp_rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum, tsum_finset_sum_ennreal,
          Set.indicator, Set.mem_ofPred_eq]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun π => by split_ifs <;> simp [mul_comm]
      rw [hfub]
      calc ∑ ω, P0 ω * ρ'.toOuterMeasure {π | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}
          ≤ ∑ ω, P0 ω * ENNReal.ofReal (1 / 320000000) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hω : ω ∈ P0.support
            · refine mul_le_mul_of_nonneg_left ?_ zero_le
              rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top ρ' _)]
              exact ENNReal.ofReal_le_ofReal (hno' _ _ (hP0_supp ω hω))
            · have hz : P0 ω = 0 := by simpa [PMF.mem_support_iff] using hω
              simp [hz]
        _ = ENNReal.ofReal (1 / 320000000) := by
            have hsum1 : ∑ ω, P0 ω = 1 := (tsum_fintype (f := fun ω => P0 ω)).symm.trans P0.tsum_coe
            rw [← Finset.sum_mul, hsum1, one_mul]
    have hE1 (i : Fin m) : (∑' π, ρ' π * (P1 i).toOuterMeasure
        {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}) ≤
        ENNReal.ofReal (1 / 320000000) := by
      have hfub : (∑' π, ρ' π * (P1 i).toOuterMeasure
            {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}) =
          ∑ ω, P1 i ω * ρ'.toOuterMeasure
            {π | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false} := by
        simp_rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum, tsum_finset_sum_ennreal,
          Set.indicator, Set.mem_ofPred_eq]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun π => by split_ifs <;> simp [mul_comm]
      rw [hfub]
      calc ∑ ω, P1 i ω * ρ'.toOuterMeasure
              {π | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}
          ≤ ∑ ω, P1 i ω * ENNReal.ofReal (1 / 320000000) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hω : ω ∈ (P1 i).support
            · refine mul_le_mul_of_nonneg_left ?_ zero_le
              rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top ρ' _)]
              exact ENNReal.ofReal_le_ofReal (hyes' _ _ (hP1_supp i ω hω))
            · have hz : P1 i ω = 0 := by simpa [PMF.mem_support_iff] using hω
              simp [hz]
        _ = ENNReal.ofReal (1 / 320000000) := by
            have hsum1 : ∑ ω, P1 i ω = 1 :=
              (tsum_fintype (f := fun ω => P1 i ω)).symm.trans (P1 i).tsum_coe
            rw [← Finset.sum_mul, hsum1, one_mul]
    have htotal_le : ∑' π, ρ' π * ENNReal.ofReal (err π) ≤ ENNReal.ofReal (1 / 160000000) := by
      have hterm (π : Protocol (Fin m → Fin d → Bool) (Fin m → Fin d → Bool) Bool) :
          ENNReal.ofReal (err π) =
            P0.toOuterMeasure {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true} +
            (∑ i : Fin m, (P1 i).toOuterMeasure
              {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}) / (m : ℝ≥0∞) := by
        dsimp only [err]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top P0 _),
          ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hm), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        congr 2
        exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)
      simp_rw [hterm, mul_add, tsum_add, div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right,
        Finset.mul_sum, tsum_finset_sum_ennreal, ← div_eq_mul_inv]
      have hsumE1 : (∑ i : Fin m, ∑' π, ρ' π * (P1 i).toOuterMeasure
          {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}) / (m : ℝ≥0∞) ≤
          ENNReal.ofReal (1 / 320000000) := by
        calc (∑ i : Fin m, ∑' π, ρ' π * (P1 i).toOuterMeasure
                {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}) / (m : ℝ≥0∞)
            ≤ (∑ _i : Fin m, ENNReal.ofReal (1 / 320000000)) / (m : ℝ≥0∞) :=
              ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => hE1 i) _
          _ = ((m : ℝ≥0∞) * ENNReal.ofReal (1 / 320000000)) / (m : ℝ≥0∞) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          _ = ENNReal.ofReal (1 / 320000000) := by
              rw [div_eq_mul_inv, mul_comm (m : ℝ≥0∞), mul_assoc,
                ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
                  (ENNReal.natCast_ne_top m), mul_one]
      calc (∑' π, ρ' π * P0.toOuterMeasure
              {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}) +
              (∑ i : Fin m, ∑' π, ρ' π * (P1 i).toOuterMeasure
                {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}) / (m : ℝ≥0∞)
          ≤ ENNReal.ofReal (1 / 320000000) + ENNReal.ofReal (1 / 320000000) :=
            add_le_add hE0 hsumE1
        _ = ENNReal.ofReal (1 / 160000000) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    -- Contradict `∀ π ∈ ρ'.support, 1 / 160000000 < err π`
    obtain ⟨π0, hπ0⟩ := ρ'.support_nonempty
    have hlt_one : ENNReal.ofReal (1 / 160000000) < ∑' π, ρ' π * ENNReal.ofReal (err π) := by
      have h1 : ENNReal.ofReal (1 / 160000000) = ∑' π, ρ' π * ENNReal.ofReal (1 / 160000000) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [h1]
      have hle : ∀ π, ρ' π * ENNReal.ofReal (1 / 160000000) ≤ ρ' π * ENNReal.ofReal (err π) := by
        intro π
        by_cases hπ : π ∈ ρ'.support
        · exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hall π hπ).le) zero_le
        · have hz : ρ' π = 0 := by simpa [PMF.mem_support_iff] using hπ
          simp [hz]
      have hstrict : ρ' π0 * ENNReal.ofReal (1 / 160000000) < ρ' π0 * ENNReal.ofReal (err π0) := by
        rw [mul_comm (ρ' π0), mul_comm (ρ' π0)]
        exact ENNReal.mul_lt_mul_left ((PMF.mem_support_iff ρ' π0).mp hπ0) (PMF.apply_ne_top ρ' π0)
          ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) (hall π0 hπ0))).mpr (hall π0 hπ0))
      have hne_top : (∑' π, ρ' π * ENNReal.ofReal (1 / 160000000)) ≠ ⊤ := by
        rw [← h1]; exact ENNReal.ofReal_ne_top
      exact ENNReal.tsum_lt_tsum hne_top hle hstrict
    exact hlt_one.not_ge htotal_le
  obtain ⟨π, hπ_supp, hπ_err⟩ := hex_det
  have hπ_depth : π.depth ≤ 400 * C := by
    have h1 := PublicCoin.depth_le_depth hπ_supp
    have h2 : (π.depth : ℕ∞) ≤ ((400 * C : ℕ) : ℕ∞) := h1.trans hdepth'
    exact_mod_cast h2
  have hno_det : (P0.toOuterMeasure
      {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}).toReal ≤ 1 / 160000000 := by
    have hnn : 0 ≤ (∑ i : Fin m, ((P1 i).toOuterMeasure
        {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg m)
    dsimp only [err] at hπ_err
    linarith
  have hyes_det : (∑ i : Fin m, ((P1 i).toOuterMeasure
      {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = false}).toReal) / (m : ℝ) ≤
      1 / 160000000 := by
    have hnn : 0 ≤ (P0.toOuterMeasure
        {ω | π.run (fun j => (ω j).1) (fun j => (ω j).2) = true}).toReal := ENNReal.toReal_nonneg
    dsimp only [err] at hπ_err
    linarith
  have hdet := or_twoSidedGHD_det_lower_bound hm hd π hno_det hyes_det
  have hC : (π.depth : ℝ) ≤ 400 * (C : ℝ) := by exact_mod_cast hπ_depth
  linarith

end DirectSumAndGHD

end Papers.arxiv_2102_08476

end
