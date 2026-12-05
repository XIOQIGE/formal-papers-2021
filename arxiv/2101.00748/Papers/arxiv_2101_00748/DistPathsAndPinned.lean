module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2101_00748.Defs

import Papers.arxiv_2101_00748.DotProductPaths
import Papers.arxiv_2101_00748.SphereFourier

/-!
# Distance-Path Asymptotics and Pinned-Path Moment Calculations over $F^d$

Odd/even distance-path asymptotics (`[BCCHIP]` / ), pinned-path $\ell^2$ and
marginal-norm calculations, and path-count product error bounds from `arXiv:2101.00748v1`
(without `[DecidableEq F]`).

## Main declarations
- Distance-path asymptotics (`[BCCHIP]`): `abs_distPathCount_{odd,even}_sub_le`,
  `distPathCount_le_card_mul_pow`, `abs_distPathCount_sub_le{_of_le}`,
  `{dist,prod}PathCount_le_two_mul_of_le`, `distPathCount_two_mul_le_{four,two}_mul`,
  `prodPathCount_two_mul_le_two_mul`.
- Pinned moments & product bounds: `l2Norm_uncurry_{dist,prod}PinnedPathCount`,
  `l2Norm_{fst,snd}Marginal_{dist,prod}PinnedPathCount{_le}`,
  `{dist,prod}CycleCount_two_eq_{dist,prod}PathCount_one`, `{dist,prod}_pinned_calculation`,
  `abs_mul_{dist,prod}PathCount_div_sq_sub_le`.

## Source correspondence & errata
`main.tex` (`287-420`, `653-681`). Errata: None.
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2101_00748

/-! ### 1. General starting-vertex path counts and cycle-to-pinned-path bijection -/
section GeneralPathMachinery
private noncomputable def startPathFn {α : Type*} [Fintype α] (E : Finset α)
    (K : α → α → ℝ) : ℕ → α → ℝ
  | 0, x => setIndicator E x
  | m + 1, x => setIndicator E x * ∑ y : α, K x y * startPathFn E K m y
private lemma startPathFn_nonneg {α : Type*} [Fintype α] (E : Finset α) {K : α → α → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) : ∀ (m : ℕ) (x : α), 0 ≤ startPathFn E K m x
  | 0, x => setIndicator_nonneg E x
  | m + 1, x => mul_nonneg (setIndicator_nonneg E x)
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hK x y) (startPathFn_nonneg E hK m y))
private lemma setIndicator_mul_startPathFn {α : Type*} [Fintype α] (E : Finset α)
    (K : α → α → ℝ) : ∀ (m : ℕ) (x : α), setIndicator E x * startPathFn E K m x =
    startPathFn E K m x
  | 0, x => by rw [startPathFn, ← sq, setIndicator_sq_eq_self]
  | m + 1, x => by rw [startPathFn, ← mul_assoc, ← sq, setIndicator_sq_eq_self]
private noncomputable def pathKernelSum {α : Type*} [Fintype α] (E : Finset α)
    (K : α → α → ℝ) (m : ℕ) : ℝ := ∑ z : Fin (m + 1) → α,
  (∏ i : Fin (m + 1), setIndicator E (z i)) * ∏ i : Fin m, K (z i.castSucc) (z i.succ)
private lemma sum_head_mul_path_eq {α : Type*} [Fintype α] (E : Finset α) (K : α → α → ℝ) :
    ∀ (m : ℕ) (g : α → ℝ), (∑ z : Fin (m + 1) → α, g (z 0) * ((∏ i : Fin (m + 1),
      setIndicator E (z i)) * ∏ i : Fin m, K (z i.castSucc) (z i.succ))) =
      ∑ x : α, g x * startPathFn E K m x
  | 0, g => by
    let e1 : α ≃ (Fin 1 → α) :=
      ⟨fun x _ ↦ x, fun z ↦ z 0, fun _ ↦ rfl, fun z ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
    rw [← e1.sum_comp]; exact Finset.sum_congr rfl fun x _ ↦ by simp [e1, startPathFn]
  | m + 1, g => by
    let e := Fin.consEquiv (fun _ : Fin (m + 2) ↦ α)
    rw [← e.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsplit : ∀ z' : Fin (m + 1) → α, g (e (x, z') 0) * ((∏ i : Fin (m + 2),
        setIndicator E (e (x, z') i)) * ∏ i : Fin (m + 1), K (e (x, z') i.castSucc)
          (e (x, z') i.succ)) = (g x * setIndicator E x) * (K x (z' 0) * ((∏ i : Fin (m + 1),
        setIndicator E (z' i)) * ∏ i : Fin m, K (z' i.castSucc) (z' i.succ))) := fun z' ↦ by
      simp only [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.castSucc_zero,
        ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ]; ring
    simp_rw [hsplit, ← Finset.mul_sum, sum_head_mul_path_eq E K m (K x), startPathFn]; ring
private lemma sum_startPathFn_eq {α : Type*} [Fintype α] (E : Finset α) (K : α → α → ℝ)
    (m : ℕ) : (∑ x : α, startPathFn E K m x) = pathKernelSum E K m := by
  dsimp only [pathKernelSum]
  simpa only [one_mul] using (sum_head_mul_path_eq E K m (fun _ ↦ 1)).symm
private lemma sum_startPathFn_mul_eq {α : Type*} [Fintype α] (E : Finset α) {K : α → α → ℝ}
    (hSymm : ∀ x y, K x y = K y x) : ∀ a b : ℕ,
    (∑ x : α, startPathFn E K a x * startPathFn E K b x) = pathKernelSum E K (a + b)
  | 0, b => by
    rw [zero_add, ← sum_startPathFn_eq E K b]
    exact Finset.sum_congr rfl fun x _ ↦ setIndicator_mul_startPathFn E K b x
  | a + 1, b => by
    have hlhs : ∀ x, startPathFn E K (a + 1) x * startPathFn E K b x =
        ∑ y, startPathFn E K a y * (K y x * startPathFn E K b x) := fun x ↦ by
      rw [startPathFn, mul_comm (setIndicator E x), mul_assoc, setIndicator_mul_startPathFn,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hSymm x y]; ring
    have hshift : (∑ x, startPathFn E K (a + 1) x * startPathFn E K b x) =
        ∑ y, startPathFn E K a y * startPathFn E K (b + 1) y := by
      simp_rw [hlhs]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, startPathFn, ← mul_assoc,
        mul_comm (startPathFn E K a y) (setIndicator E y), setIndicator_mul_startPathFn]
    rw [hshift, sum_startPathFn_mul_eq E hSymm a (b + 1)]; congr 1; omega
private lemma sum_startPathFn_kernel_eq {α : Type*} [Fintype α] (E : Finset α) {K : α → α → ℝ}
    (hSymm : ∀ x y, K x y = K y x) (a b : ℕ) :
    (∑ x : α, ∑ y : α, startPathFn E K a x * startPathFn E K b y * K x y) =
      pathKernelSum E K (a + b + 1) := by
  have hinner : ∀ x : α, (∑ y : α, startPathFn E K a x * startPathFn E K b y * K x y) =
      startPathFn E K a x * startPathFn E K (b + 1) x := fun x ↦ by
    rw [startPathFn, ← mul_assoc, mul_comm (startPathFn E K a x) (setIndicator E x),
      setIndicator_mul_startPathFn, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hinner]; exact sum_startPathFn_mul_eq E hSymm a (b + 1)
private lemma sum_pinned_ncard_snd_eq_startPathFn {α : Type*} [Fintype α] (E : Finset α)
    (R : α → α → Prop) (K : α → α → ℝ) (h1 : ∀ x y, R x y → K x y = 1)
    (h0 : ∀ x y, ¬R x y → K x y = 0) (m : ℕ) (x : α) :
    (∑ y : α, ({z : Fin (m + 1) → α | ((∀ i, z i ∈ E) ∧
      ∀ i : Fin m, R (z i.castSucc) (z i.succ)) ∧ z 0 = x ∧ z (Fin.last m) = y}.ncard : ℝ)) =
      startPathFn E K m x := by
  classical
  let P (z : Fin (m + 1) → α) := (∀ i, z i ∈ E) ∧ ∀ i : Fin m, R (z i.castSucc) (z i.succ)
  let S := Finset.univ.filter fun z : Fin (m + 1) → α ↦ P z ∧ z 0 = x
  have hcard : (∑ y : α, ({z : Fin (m + 1) → α |
      P z ∧ z 0 = x ∧ z (Fin.last m) = y}.ncard : ℝ)) = (S.card : ℝ) := by
    simp_rw [fun y ↦ show {z : Fin (m + 1) → α | P z ∧ z 0 = x ∧ z (Fin.last m) = y}.ncard =
        (S.filter fun z ↦ z (Fin.last m) = y).card by
      rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [S, P, and_assoc]]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun z : Fin (m + 1) → α ↦
      z (Fin.last m)) (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  trans ∑ z : Fin (m + 1) → α, (if z 0 = x then (1 : ℝ) else 0) * ((∏ i : Fin (m + 1),
      setIndicator E (z i)) * ∏ i : Fin m, K (z i.castSucc) (z i.succ))
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz0 : z 0 = x <;> by_cases hzP : P z <;> simp only [hz0, hzP, and_self, and_false,
      false_and, ↓reduceIte, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
    · rw [Finset.prod_eq_one (fun i _ ↦ setIndicator_of_mem (hzP.1 i)),
        Finset.prod_eq_one (fun i _ ↦ h1 _ _ (hzP.2 i)), one_mul]
    · by_cases hzE : ∀ i, z i ∈ E
      · obtain ⟨i, hi⟩ := not_forall.mp fun hR ↦ hzP ⟨hzE, hR⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ _ hi), mul_zero]
      · obtain ⟨i, hi⟩ := not_forall.mp hzE
        rw [Finset.prod_eq_zero (f := fun j ↦ setIndicator E (z j)) (Finset.mem_univ i)
          (setIndicator_of_notMem (E := E) hi), zero_mul]
  · rw [sum_head_mul_path_eq E K m (fun u ↦ if u = x then (1 : ℝ) else 0)]; simp
private def splitCycle {α : Type*} {k : ℕ} (z₁ z₂ : Fin (k + 1) → α) (m : Fin (2 * k)) : α :=
  if hm : m.1 < k then z₁ ⟨m.1, by omega⟩ else z₂ ⟨2 * k - m.1, by have := m.2; omega⟩
private lemma splitCycle_lt {α : Type*} {k : ℕ} (z₁ z₂ : Fin (k + 1) → α) {m : Fin (2 * k)}
    (hm : m.1 < k) : splitCycle z₁ z₂ m = z₁ ⟨m.1, by omega⟩ := by simp [splitCycle, hm]
private lemma splitCycle_ge {α : Type*} {k : ℕ} (z₁ z₂ : Fin (k + 1) → α) {m : Fin (2 * k)}
    (hm : k ≤ m.1) : splitCycle z₁ z₂ m = z₂ ⟨2 * k - m.1, by have := m.2; omega⟩ := by
  have hnot : ¬m.1 < k := Nat.not_lt.mpr hm; simp only [splitCycle, hnot, ↓reduceDIte]
private lemma sum_sq_pinned_ncard_eq_cycle_ncard {α : Type*} [Fintype α] (E : Finset α)
    (R : α → α → Prop) (hsymm : ∀ a b, R a b → R b a) {k : ℕ} (hk : 1 ≤ k) :
    (∑ p : α × α, ({z : Fin (k + 1) → α | ((∀ i, z i ∈ E) ∧
      ∀ i : Fin k, R (z i.castSucc) (z i.succ)) ∧ z 0 = p.1 ∧ z (Fin.last k) = p.2}.ncard : ℝ)
        ^ 2) = ({c : Fin (2 * k) → α |
      (∀ i, c i ∈ E) ∧ ∀ i : Fin (2 * k), R (c i) (c (cycSucc i))}.ncard : ℝ) := by
  classical
  let PathP (z : Fin (k + 1) → α) := (∀ i, z i ∈ E) ∧ ∀ i : Fin k, R (z i.castSucc) (z i.succ)
  let CycleP (c : Fin (2 * k) → α) :=
    (∀ i, c i ∈ E) ∧ ∀ i : Fin (2 * k), R (c i) (c (cycSucc i))
  let Fp (p : α × α) := Finset.univ.filter fun z ↦ PathP z ∧ z 0 = p.1 ∧ z (Fin.last k) = p.2
  let Pairs := Finset.univ.filter fun q : (Fin (k + 1) → α) × (Fin (k + 1) → α) ↦
    PathP q.1 ∧ PathP q.2 ∧ q.1 0 = q.2 0 ∧ q.1 (Fin.last k) = q.2 (Fin.last k)
  let Cycles := Finset.univ.filter CycleP
  have hLHS : (∑ p : α × α, ({z : Fin (k + 1) → α | PathP z ∧ z 0 = p.1 ∧
      z (Fin.last k) = p.2}.ncard : ℝ) ^ 2) = (Pairs.card : ℝ) := by
    have hfib (p : α × α) : ({z : Fin (k + 1) → α | PathP z ∧ z 0 = p.1 ∧
        z (Fin.last k) = p.2}.ncard : ℝ) ^ 2 =
        ((Pairs.filter fun q ↦ (q.1 0, q.1 (Fin.last k)) = p).card : ℝ) := by
      have heq : Fp p ×ˢ Fp p = Pairs.filter fun q ↦ (q.1 0, q.1 (Fin.last k)) = p := by
        ext q; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          Fp, Pairs, Prod.ext_iff]
        exact ⟨fun ⟨⟨h1, h0, hl⟩, h2, h20, h2l⟩ ↦ ⟨⟨h1, h2, h0.trans h20.symm,
            hl.trans h2l.symm⟩, h0, hl⟩, fun ⟨⟨h1, h2, h0, hl⟩, hp0, hpl⟩ ↦
            ⟨⟨h1, hp0, hpl⟩, h2, h0.symm.trans hp0, hl.symm.trans hpl⟩⟩
      rw [← show (Fp p : Set (Fin (k + 1) → α)) = {z | PathP z ∧ z 0 = p.1 ∧
          z (Fin.last k) = p.2} by ext z; simp [Fp], Set.ncard_coe_finset, sq, ← Nat.cast_mul,
        ← Finset.card_product, heq]
    simp_rw [hfib, ← Nat.cast_sum]; exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := fun q : (Fin (k + 1) → α) × (Fin (k + 1) → α) ↦ (q.1 0, q.1 (Fin.last k)))
      (s := Pairs) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hbij : Pairs.card = Cycles.card := by
    rw [← Fintype.card_coe Pairs, ← Fintype.card_coe Cycles]
    refine Fintype.card_congr
      { toFun := fun q ↦ ⟨splitCycle q.1.1 q.1.2, ?_⟩
        invFun := fun c ↦ ⟨(fun i ↦ c.1 ⟨i.1, by omega⟩,
          fun j ↦ c.1 ⟨(2 * k - j.1) % (2 * k), Nat.mod_lt _ (by omega)⟩), ?_⟩
        left_inv := ?_, right_inv := ?_ }
    · have hq := (Finset.mem_filter.mp q.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ ?_, fun m ↦ ?_⟩
      · dsimp only [splitCycle]; split_ifs <;> [exact hq.1.1 _; exact hq.2.1.1 _]
      · have hm2 := m.2; by_cases hm : m.1 < k
        · rw [splitCycle_lt _ _ hm, show cycSucc m = ⟨m.1 + 1, by omega⟩ from
            Fin.ext (val_cycSucc_of_lt (by omega))]
          by_cases hm1 : m.1 + 1 < k
          · rw [splitCycle_lt _ _ (by dsimp; omega)]; exact hq.1.2 ⟨m.1, hm⟩
          · have hmk : m.1 + 1 = k := by omega
            rw [splitCycle_ge _ _ (by dsimp; omega)]; dsimp only
            rw [show (⟨2 * k - (m.1 + 1), by omega⟩ : Fin (k + 1)) = Fin.last k from
              Fin.ext (by simp [hmk]; omega), ← hq.2.2.2,
              show Fin.last k = (⟨m.1, hm⟩ : Fin k).succ from Fin.ext (by simp [hmk])]
            exact hq.1.2 ⟨m.1, hm⟩
        · have hge : k ≤ m.1 := Nat.not_lt.mp hm; rw [splitCycle_ge _ _ hge]
          rw [show (⟨2 * k - m.1, by omega⟩ : Fin (k + 1)) =
            Fin.succ ⟨2 * k - (m.1 + 1), by omega⟩ from Fin.ext (by simp; omega)]
          by_cases hm3 : m.1 + 1 < 2 * k
          · rw [show cycSucc m = ⟨m.1 + 1, hm3⟩ from Fin.ext (val_cycSucc_of_lt hm3),
              splitCycle_ge _ _ (by dsimp; omega)]
            exact hsymm _ _ (hq.2.1.2 ⟨2 * k - (m.1 + 1), by omega⟩)
          · have hm2eq : m.1 + 1 = 2 * k := by omega
            rw [show cycSucc m = ⟨0, by omega⟩ from Fin.ext (val_cycSucc_of_eq hm2eq),
              splitCycle_lt _ _ (by dsimp; exact hk)]; dsimp only
            rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hq.2.2.1,
              show (0 : Fin (k + 1)) = (⟨2 * k - (m.1 + 1), by omega⟩ : Fin k).castSucc from
                Fin.ext (by simp [hm2eq])]
            exact hsymm _ _ (hq.2.1.2 ⟨2 * k - (m.1 + 1), by omega⟩)
    · have hc := (Finset.mem_filter.mp c.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i ↦ hc.1 _, fun i ↦ ?_⟩,
        ⟨fun j ↦ hc.1 _, fun j ↦ ?_⟩, congrArg c.1 (Fin.ext (by simp)), congrArg c.1
        (Fin.ext (by dsimp; rw [show 2 * k - k = k by omega, Nat.mod_eq_of_lt (by omega)]))⟩
      · have hcyc : cycSucc (⟨i.1, by omega⟩ : Fin (2 * k)) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (val_cycSucc_of_lt (by dsimp; omega))
        simpa only [Fin.val_castSucc, Fin.val_succ, hcyc] using hc.2 ⟨i.1, by omega⟩
      · let m : Fin (2 * k) := ⟨2 * k - (j.1 + 1), by omega⟩
        have hcyc : cycSucc m = ⟨(2 * k - j.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by rw [val_cycSucc]; exact congrArg (· % (2 * k)) (by dsimp [m]; omega))
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega :
          2 * k - (j.1 + 1) < 2 * k), hcyc] using hsymm _ _ (hc.2 m)
    · intro q; have hq := (Finset.mem_filter.mp q.2).2
      refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) <;> dsimp only
      · by_cases hik : i.1 < k
        · exact splitCycle_lt _ _ hik
        · obtain rfl : i = Fin.last k := Fin.ext (by have := i.2; simp; omega)
          exact (splitCycle_ge _ _ (by dsimp; omega)).trans <|
            (congrArg q.1.2 (Fin.ext (by simp; omega))).trans hq.2.2.2.symm
      · by_cases hj0 : j.1 = 0
        · obtain rfl : j = 0 := Fin.ext hj0
          exact (splitCycle_lt _ _ (by dsimp; rw [Nat.mod_self]; exact hk)).trans <|
            (congrArg q.1.1 (Fin.ext (by simp))).trans hq.2.2.1
        · have hm : (2 * k - j.1) % (2 * k) = 2 * k - j.1 :=
            Nat.mod_eq_of_lt (by have := j.2; omega)
          exact (splitCycle_ge _ _ (by dsimp; rw [hm]; have := j.2; omega)).trans <|
            congrArg q.1.2 (Fin.ext (by dsimp; rw [hm]; have := j.2; omega))
    · intro c; refine Subtype.ext (funext fun m ↦ ?_); dsimp only
      by_cases hm : m.1 < k
      · exact splitCycle_lt _ _ hm
      · have hmod : (2 * k - (2 * k - m.1)) % (2 * k) = m.1 := by
          rw [show 2 * k - (2 * k - m.1) = m.1 by have := m.2; omega, Nat.mod_eq_of_lt m.2]
        exact (splitCycle_ge _ _ (Nat.not_lt.mp hm)).trans (congrArg c.1 (Fin.ext hmod))
  rw [hLHS, hbij, ← Set.ncard_coe_finset Cycles]; congr 2; ext c; simp [Cycles, CycleP]
end GeneralPathMachinery

/-! ### 2. Distance-path recursive decompositions and asymptotic (`[BCCHIP]`) -/
section RealAsymptoticHelpers
private lemma rpow_sub_one_div_two_eq {q : ℝ} (hq : 0 < q) (d : ℕ) :
    2 * q ^ (((d : ℝ) - 1) / 2) = 2 * q ^ (((d : ℝ) + 1) / 2) / q := eq_div_of_mul_eq hq.ne' <| by
  rw [show 2 * q ^ (((d : ℝ) - 1) / 2) * q = 2 * (q ^ (((d : ℝ) - 1) / 2) * q ^ (1 : ℝ)) by
    rw [Real.rpow_one]; ring, ← Real.rpow_add hq]; congr 2; ring
private lemma one_add_mul_pow_sub_one_le :
    ∀ (k : ℕ) {t c : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ c → (1 + t * c) ^ k - 1 ≤ t * ((1 + c) ^ k - 1)
  | 0, _, _, _, _, _ => by simp
  | k + 1, t, c, ht0, ht1, hc0 => by
    have ih := one_add_mul_pow_sub_one_le k ht0 ht1 hc0
    have hp : 0 ≤ (1 + c) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hm := (mul_le_mul_of_nonneg_right ih (by nlinarith : 0 ≤ 1 + t * c)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : 1 + t * c ≤ 1 + c) (mul_nonneg ht0 hp))
    rw [pow_succ, pow_succ]; linarith
private lemma one_add_pow_le_two {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : (k : ℝ) * x ≤ Real.log 2) : (1 + x) ^ k ≤ 2 :=
  (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) k).trans_eq
    (Real.exp_nat_mul x k).symm |>.trans <| (Real.exp_le_exp.mpr hx).trans_eq
      (Real.exp_log zero_lt_two)
private lemma one_add_pow_sub_one_le_div_log_two {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ Real.log 2 / (k : ℝ)) : (1 + x) ^ k - 1 ≤ ((k : ℝ) / Real.log 2) * x := by
  have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := Real.log 2 / k; have hc : 0 < c := div_pos hl2 hkp
  have h2 := one_add_pow_le_two hc.le (by simp only [c]; rw [mul_div_cancel₀ _ hkp.ne'])
  calc (1 + x) ^ k - 1 = (1 + (x / c) * c) ^ k - 1 := by rw [div_mul_cancel₀ x hc.ne']
    _ ≤ (x / c) * ((1 + c) ^ k - 1) :=
        one_add_mul_pow_sub_one_le k (div_nonneg hx0 hc.le) ((div_le_one hc).mpr hx) hc.le
    _ ≤ (x / c) * 1 := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hx0 hc.le)
    _ = ((k : ℝ) / Real.log 2) * x := by simp only [c]; field_simp [hl2.ne', hkp.ne']
private lemma dist_threshold_div_le {k : ℕ} {q Q M : ℝ} (hk : (0 : ℝ) < k) (hM : 0 < M)
    (hQ : Q = 2 * q) (hE : (2 * (k : ℝ) / Real.log 2) * q ≤ M) :
    Q / M ≤ Real.log 2 / (k : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two; rw [div_le_div_iff₀ hM hk]
  linarith [mul_le_mul_of_nonneg_right hE hl.le,
    show (2 * (k : ℝ) / Real.log 2) * q * Real.log 2 = Q * k by rw [hQ]; field_simp [hl.ne']]
private lemma path_le_two_mul_of_sub_le {P M q err : ℝ} {k : ℕ} (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hsub : |P - M ^ (k + 1) / q ^ k| ≤ err * (M ^ k / q ^ k)) (herr : err ≤ M) :
    P ≤ 2 * M ^ (k + 1) / q ^ k := by
  have := mul_le_mul_of_nonneg_right herr (div_nonneg (pow_nonneg hM k) (pow_nonneg hq k))
  rw [show M * (M ^ k / q ^ k) = M ^ (k + 1) / q ^ k by rw [pow_succ']; ring] at this
  linarith [(abs_le.mp hsub).2,
    show M ^ (k + 1) / q ^ k + M ^ (k + 1) / q ^ k = 2 * M ^ (k + 1) / q ^ k by ring]
end RealAsymptoticHelpers

section DistPathAsymptotic
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
private lemma l1Norm_startDistPathFn (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l1Norm (startPathFn E (distKernel t) k) = (distPathCount E t k : ℝ) := by
  rw [l1Norm_of_nonneg (startPathFn_nonneg E (distKernel_nonneg t) k), sum_startPathFn_eq,
    pathKernelSum, ← distPathCount_eq_sum_distKernel]
private lemma l2Norm_startDistPathFn (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l2Norm (startPathFn E (distKernel t) k) = Real.sqrt (distPathCount E t (2 * k) : ℝ) := by
  rw [l2Norm_def, two_mul]; simp_rw [sq]; rw [sum_startPathFn_mul_eq E (distKernel_comm t) k k,
    pathKernelSum, ← distPathCount_eq_sum_distKernel]

/-- Odd-length distance path decomposition estimate (`[BCCHIP]`). -/
theorem abs_distPathCount_odd_sub_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    (E : Finset (Fin d → F)) (k : ℕ) :
    |(distPathCount E t (2 * k + 1) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (distPathCount E t k : ℝ) ^ 2| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (distPathCount E t (2 * k) : ℝ) := by
  have hm := abs_sum_distKernel_sub_le hchar hd ht (startPathFn_nonneg E (distKernel_nonneg t) k)
    (startPathFn_nonneg E (distKernel_nonneg t) k)
  rw [sum_startPathFn_kernel_eq E (distKernel_comm t), ← two_mul, pathKernelSum,
    ← distPathCount_eq_sum_distKernel, l1Norm_startDistPathFn, l2Norm_startDistPathFn,
    mul_assoc (Fintype.card F : ℝ)⁻¹, ← sq, mul_assoc (2 * (Fintype.card F : ℝ) ^ _),
    Real.mul_self_sqrt (Nat.cast_nonneg _)] at hm; exact hm
/-- Even-length distance path decomposition estimate for `1 ≤ k` (`[BCCHIP]`). -/
theorem abs_distPathCount_even_sub_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    (E : Finset (Fin d → F)) {k : ℕ} (hk : 1 ≤ k) :
    |(distPathCount E t (2 * k) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (distPathCount E t k : ℝ) * (distPathCount E t (k - 1) : ℝ)| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) *
        Real.sqrt ((distPathCount E t (2 * k) : ℝ) * (distPathCount E t (2 * k - 2) : ℝ)) := by
  have hm := abs_sum_distKernel_sub_le hchar hd ht (startPathFn_nonneg E (distKernel_nonneg t) k)
    (startPathFn_nonneg E (distKernel_nonneg t) (k - 1))
  rw [sum_startPathFn_kernel_eq E (distKernel_comm t), show k + (k - 1) + 1 = 2 * k by omega,
    pathKernelSum, ← distPathCount_eq_sum_distKernel, l1Norm_startDistPathFn,
    l1Norm_startDistPathFn, l2Norm_startDistPathFn, l2Norm_startDistPathFn,
    show 2 * (k - 1) = 2 * k - 2 by omega, mul_assoc (2 * (Fintype.card F : ℝ) ^ _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)] at hm; exact hm
/-- Inductive upper bound $\mathcal{P}_k^{\mathrm{dist}}(E) \le
|E| ((|E| + 2 |F|^{(d + 1)/2}) / |F|)^k$. -/
theorem distPathCount_le_card_mul_pow {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    (E : Finset (Fin d → F)) (k : ℕ) :
    (distPathCount E t k : ℝ) ≤ (E.card : ℝ) * (((E.card : ℝ) + 2 * (Fintype.card F : ℝ) ^
      (((d : ℝ) + 1) / 2)) / (Fintype.card F : ℝ)) ^ k := by
  set q : ℝ := (Fintype.card F : ℝ); set M : ℝ := (E.card : ℝ)
  set Q : ℝ := 2 * q ^ (((d : ℝ) + 1) / 2); set r : ℝ := 2 * q ^ (((d : ℝ) - 1) / 2)
  set X : ℝ := (M + Q) / q; have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hM0 : 0 ≤ M := Nat.cast_nonneg E.card
  have hr_eq : r = Q / q := rpow_sub_one_div_two_eq hq_pos d; have hr_pos : 0 < r := by positivity
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [M]
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        rw [show m + m = 2 * m from (two_mul m).symm]; by_contra! hAY
        set A : ℝ := (distPathCount E t (2 * m) : ℝ); set Y : ℝ := M * X ^ (2 * m)
        set B : ℝ := (distPathCount E t (2 * m - 2) : ℝ)
        set C : ℝ := (distPathCount E t m : ℝ) * (distPathCount E t (m - 1) : ℝ)
        have hB_le : B ≤ M * X ^ (2 * m - 2) := ih (2 * m - 2) (by omega)
        have hC_le : C ≤ M ^ 2 * X ^ (2 * m - 1) := (mul_le_mul (ih m (by omega))
          (ih (m - 1) (by omega)) (Nat.cast_nonneg _) (by positivity)).trans_eq
            (by rw [← show m + (m - 1) = 2 * m - 1 by omega, pow_add]; ring)
        have hw_le : r * Real.sqrt B ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le <| by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact (mul_le_mul (pow_le_pow_left₀ hr_pos.le (hr_eq ▸ div_le_div_of_nonneg_right
            (le_add_of_nonneg_left hM0) hq_pos.le) 2) hB_le (Nat.cast_nonneg _)
            (by positivity)).trans_eq (by rw [← mul_assoc, mul_comm (X ^ 2) M, mul_assoc,
              ← pow_add, show 2 + (2 * m - 2) = 2 * m by omega])
        have hYB : Real.sqrt (Y * B) ≤ M * X ^ (2 * m - 1) := Real.sqrt_le_iff.mpr ⟨by positivity,
          (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_eq <| by
            rw [show M * X ^ (2 * m) * (M * X ^ (2 * m - 2)) = (M * X ^ (2 * m - 1)) ^ 2 by
              rw [mul_pow, ← pow_mul, show (2 * m - 1) * 2 = 2 * m + (2 * m - 2) by omega,
                pow_add]; ring]⟩
        have hdiff : Y - r * Real.sqrt (Y * B) < A - r * Real.sqrt (A * B) := by
          have hpos : 0 < (Real.sqrt A - Real.sqrt Y) *
              (Real.sqrt A + Real.sqrt Y - r * Real.sqrt B) :=
            mul_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) hAY))
              (by linarith [Real.sqrt_nonneg Y, Real.sqrt_lt_sqrt (by positivity) hAY])
          rw [Real.sqrt_mul (show 0 ≤ A by positivity) B,
            Real.sqrt_mul (show 0 ≤ Y by positivity) B]
          nlinarith [Real.sq_sqrt (show 0 ≤ Y by positivity),
            Real.sq_sqrt (show 0 ≤ A by positivity)]
        have hsub : A - q⁻¹ * C ≤ r * Real.sqrt (A * B) := by
          simpa only [A, B, C, q, r, mul_assoc] using
            (abs_le.mp (abs_distPathCount_even_sub_le hchar hd ht E hm1)).2
        have hqC := mul_le_mul_of_nonneg_left hC_le (inv_nonneg.mpr hq_pos.le)
        have hY_eq : Y - q⁻¹ * (M ^ 2 * X ^ (2 * m - 1)) = r * (M * X ^ (2 * m - 1)) := by
          dsimp only [Y, X]
          rw [show ((M + Q) / q) ^ (2 * m) = ((M + Q) / q) ^ (2 * m - 1) * ((M + Q) / q) by
            rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega], hr_eq]; ring
        linarith [mul_le_mul_of_nonneg_left hYB hr_pos.le]
      · have hPm_sq : (distPathCount E t m : ℝ) ^ 2 ≤ M ^ 2 * X ^ (2 * m) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (ih m (by omega)) 2).trans_eq
            (by rw [mul_pow, ← pow_mul, mul_comm m 2])
        have h_rhs : q⁻¹ * (M ^ 2 * X ^ (2 * m)) + r * (M * X ^ (2 * m)) =
            M * X ^ (2 * m + 1) := by
          rw [pow_succ X (2 * m), hr_eq]; dsimp only [X]; field_simp [hq_pos.ne']
        linarith [(abs_le.mp (abs_distPathCount_odd_sub_le hchar hd ht E m)).2,
          mul_le_mul_of_nonneg_left hPm_sq (inv_nonneg.mpr hq_pos.le),
          mul_le_mul_of_nonneg_left (ih (2 * m) (by omega)) hr_pos.le]
/-- Asymptotic count of distance paths of length `k` under
$(2 k / \log 2) |F|^{(d + 1)/2} \le |E|$. -/
theorem abs_distPathCount_sub_le_of_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    {E : Finset (Fin d → F)} {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(distPathCount E t k : ℝ) - (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k| ≤
      (2 * (k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
        ((E.card : ℝ) ^ k / (Fintype.card F : ℝ) ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hlog2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two
      (by linarith [Real.add_one_le_exp 1])).trans_eq (Real.log_exp 1)
    set q : ℝ := (Fintype.card F : ℝ); set M : ℝ := (E.card : ℝ)
    set Q : ℝ := 2 * q ^ (((d : ℝ) + 1) / 2); set x : ℝ := Q / M
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hE
    have hx_le : x ≤ Real.log 2 / (k : ℝ) := dist_threshold_div_le hk_pos hM_pos rfl hE
    have hupper : (distPathCount E t k : ℝ) - M ^ (k + 1) / q ^ k ≤
        ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := by
      have h1 : M * ((M + Q) / q) ^ k - M ^ (k + 1) / q ^ k =
          (M ^ (k + 1) / q ^ k) * ((1 + x) ^ k - 1) := by
        rw [show (M + Q) / q = (M / q) * (1 + x) by
          simp only [x]; field_simp [hM_pos.ne', hq_pos.ne'], mul_pow, div_pow, pow_succ']; ring
      have h2 : (M ^ (k + 1) / q ^ k) * ((1 + x) ^ k - 1) ≤
          ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) :=
        (mul_le_mul_of_nonneg_left (one_add_pow_sub_one_le_div_log_two hk
          (show 0 ≤ x by positivity) hx_le) (div_nonneg (pow_nonneg hM_pos.le (k + 1))
            (pow_nonneg hq_pos.le k))).trans_eq
            (by simp only [x, pow_succ]; field_simp [hM_pos.ne', hq_pos.ne'])
      linarith [distPathCount_le_card_mul_pow hchar hd ht E k]
    have hlower : M ^ (k + 1) / q ^ k - (distPathCount E t k : ℝ) ≤
        ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := by
      have hx1 : x ≤ 1 :=
        hx_le.trans ((div_le_one hk_pos).mpr (hlog2_le.trans (by exact_mod_cast hk)))
      have hP1 := rpow_sub_one_div_two_eq hq_pos d ▸
        (abs_le.mp (abs_distPathCount_one_sub_le hchar hd ht E)).1
      have hP1_ge : (M ^ 2 / q) * (1 - x) ≤ (distPathCount E t 1 : ℝ) := by
        linarith [show (M ^ 2 / q) * (1 - x) = M ^ 2 * q⁻¹ - (Q / q) * M by
          simp only [x]; field_simp [hM_pos.ne', hq_pos.ne']]
      have hpow_ge : (M ^ (k + 1) / q ^ k) * (1 - x) ^ k ≤ (distPathCount E t k : ℝ) := by
        have hfac : ((M ^ 2 / q) * (1 - x)) ^ k / M ^ (k - 1) =
            (M ^ (k + 1) / q ^ k) * (1 - x) ^ k := by
          rw [mul_pow, div_pow, ← pow_mul, show 2 * k = (k + 1) + (k - 1) by omega, pow_add]
          field_simp [hM_pos.ne', hq_pos.ne']
        exact hfac ▸ (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by positivity)
          (sub_nonneg.mpr hx1)) hP1_ge k) (by positivity)).trans
            (distPathCount_ge_pow_one_div (Finset.card_pos.mp (Nat.cast_pos.mp hM_pos)) t hk)
      have hbern : 1 - ((k : ℝ) / Real.log 2) * x ≤ (1 - x) ^ k := by
        have hb1 : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
          simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) k
        linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hlog2).mpr
          (mul_le_of_le_one_right hk_pos.le hlog2_le)) (show 0 ≤ x by positivity)]
      linarith [(mul_le_mul_of_nonneg_left hbern (by positivity :
        0 ≤ M ^ (k + 1) / q ^ k)).trans hpow_ge,
        show (M ^ (k + 1) / q ^ k) * (1 - ((k : ℝ) / Real.log 2) * x) = M ^ (k + 1) / q ^ k -
          ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) by
            simp only [x, pow_succ]; field_simp [hM_pos.ne', hq_pos.ne']]
    exact (abs_sub_le_iff.mpr ⟨hupper, hlower⟩).trans_eq (by dsimp only [Q]; ring)
/-- Strict-threshold version of `abs_distPathCount_sub_le_of_le`. -/
theorem abs_distPathCount_sub_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    {E : Finset (Fin d → F)} {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) < (E.card : ℝ)) :
    |(distPathCount E t k : ℝ) - (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k| ≤
      (2 * (k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
        ((E.card : ℝ) ^ k / (Fintype.card F : ℝ) ^ k) :=
  abs_distPathCount_sub_le_of_le hchar hd ht hE.le
/-- Doubled-main-term upper bound $\mathcal{P}_k^{\mathrm{dist}}(E) \le 2 |E|^{k+1} / |F|^k$. -/
theorem distPathCount_le_two_mul_of_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    {E : Finset (Fin d → F)} {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (distPathCount E t k : ℝ) ≤ 2 * (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k :=
  path_le_two_mul_of_sub_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (abs_distPathCount_sub_le_of_le hchar hd ht hE) hE
/-- Doubled-main-term upper bound $\mathcal{P}_k^{\mathrm{prod}}(E) \le 2 |E|^{k+1} / |F|^k$. -/
theorem prodPathCount_le_two_mul_of_le {t : F} (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ}
    (hE : ((k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (prodPathCount E t k : ℝ) ≤ 2 * (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k :=
  path_le_two_mul_of_sub_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (abs_prodPathCount_sub_le_of_le ht hE) hE
/-- Quadruple-main-term bound $\mathcal{P}_{2k}^{\mathrm{dist}}(E) \le 4 |E|^{2k+1}/|F|^{2k}$. -/
theorem distPathCount_two_mul_le_four_mul {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (distPathCount E t (2 * k) : ℝ) ≤
      4 * (E.card : ℝ) ^ (2 * k + 1) / (Fintype.card F : ℝ) ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp; linarith [Nat.cast_nonneg (α := ℝ) E.card]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hk0)
    set q : ℝ := (Fintype.card F : ℝ); set M : ℝ := (E.card : ℝ)
    set Q : ℝ := 2 * q ^ (((d : ℝ) + 1) / 2)
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hE
    have hexp : (1 + Q / M) ^ (2 * k) ≤ 4 := by
      rw [mul_comm 2 k, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) (one_add_pow_le_two (by positivity)
        ((mul_le_mul_of_nonneg_left (dist_threshold_div_le hk_pos hM_pos rfl hE)
          hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne'))) 2).trans_eq (by norm_num)
    refine (distPathCount_le_card_mul_pow hchar hd ht E (2 * k)).trans ?_
    rw [show M * ((M + Q) / q) ^ (2 * k) = (M ^ (2 * k + 1) / q ^ (2 * k)) * (1 + Q / M) ^ (2 * k)
      by rw [show (M + Q) / q = (M / q) * (1 + Q / M) by field_simp [hM_pos.ne', hq_pos.ne'],
        mul_pow, div_pow, pow_succ']; ring]
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
/-- Doubled-main-term bound $\mathcal{P}_{2k}^{\mathrm{dist}}(E) \le 2 |E|^{2k+1}/|F|^{2k}$. -/
theorem distPathCount_two_mul_le_two_mul {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ} (hE : (4 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (distPathCount E t (2 * k) : ℝ) ≤
      2 * (E.card : ℝ) ^ (2 * k + 1) / (Fintype.card F : ℝ) ^ (2 * k) :=
  distPathCount_le_two_mul_of_le hchar hd ht <| by
    simpa only [Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (2 * (k : ℝ)) = 4 * (k : ℝ) by ring] using hE
/-- Doubled-main-term bound $\mathcal{P}_{2k}^{\mathrm{prod}}(E) \le 2 |E|^{2k+1}/|F|^{2k}$. -/
theorem prodPathCount_two_mul_le_two_mul {t : F} (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ}
    (hE : (2 * (k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ)) :
    (prodPathCount E t (2 * k) : ℝ) ≤
      2 * (E.card : ℝ) ^ (2 * k + 1) / (Fintype.card F : ℝ) ^ (2 * k) :=
  prodPathCount_le_two_mul_of_le ht <| by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hE
end DistPathAsymptotic

/-! ### 3. Pinned-path $\ell^2$ and marginal-norm calculations -/
section PinnedCalculation
/-- $\ell^2$ norm of `Function.uncurry (distPinnedPathCount E t k)` for `1 ≤ k`. -/
theorem l2Norm_uncurry_distPinnedPathCount {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) {k : ℕ} (hk : 1 ≤ k) :
    l2Norm (Function.uncurry (distPinnedPathCount E t k)) =
      Real.sqrt (distCycleCount E t (2 * k) : ℝ) := by
  rw [l2Norm_def]; simp_rw [Function.uncurry_def, distPinnedPathCount_def, isDistPathTuple_def]
  rw [sum_sq_pinned_ncard_eq_cycle_ncard E (fun a b ↦ sqDist a b = t)
    (fun _ _ h ↦ by rwa [sqDist_comm]) hk, distCycleCount_def]; simp_rw [isDistCycleTuple_def]
/-- $\ell^2$ norm of `Function.uncurry (prodPinnedPathCount E t k)` for `1 ≤ k`. -/
theorem l2Norm_uncurry_prodPinnedPathCount {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) {k : ℕ} (hk : 1 ≤ k) :
    l2Norm (Function.uncurry (prodPinnedPathCount E t k)) =
      Real.sqrt (prodCycleCount E t (2 * k) : ℝ) := by
  rw [l2Norm_def]; simp_rw [Function.uncurry_def, prodPinnedPathCount_def, isProdPathTuple_def]
  rw [sum_sq_pinned_ncard_eq_cycle_ncard E (fun a b ↦ a ⬝ᵥ b = t)
    (fun _ _ h ↦ by rwa [dotProduct_comm]) hk, prodCycleCount_def]; simp_rw [isProdCycleTuple_def]
private lemma l2Norm_fstMarginal_pinned_eq {α : Type*} [Fintype α] (E : Finset α)
    (R : α → α → Prop) (K : α → α → ℝ) (h1 : ∀ x y, R x y → K x y = 1)
    (h0 : ∀ x y, ¬R x y → K x y = 0) (hSymm : ∀ x y, K x y = K y x) (k : ℕ) :
    l2Norm (fun x ↦ ∑ y : α, ({z : Fin (k + 1) → α | ((∀ i, z i ∈ E) ∧
      ∀ i : Fin k, R (z i.castSucc) (z i.succ)) ∧ z 0 = x ∧ z (Fin.last k) = y}.ncard : ℝ)) =
      Real.sqrt (pathKernelSum E K (2 * k)) := by
  simp_rw [sum_pinned_ncard_snd_eq_startPathFn E R K h1 h0 k, l2Norm_def, two_mul, sq,
    sum_startPathFn_mul_eq E hSymm k k]
/-- First-marginal $\ell^2$ norm of `distPinnedPathCount E t k`. -/
theorem l2Norm_fstMarginal_distPinnedPathCount {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l2Norm (fun x ↦ ∑ y : Fin d → F, distPinnedPathCount E t k x y) =
      Real.sqrt (distPathCount E t (2 * k) : ℝ) := by
  simp_rw [distPinnedPathCount_def, isDistPathTuple_def]
  rw [l2Norm_fstMarginal_pinned_eq E _ (distKernel t) (fun _ _ ↦ distKernel_of_eq)
    (fun _ _ ↦ distKernel_of_ne) (distKernel_comm t) k, pathKernelSum,
    ← distPathCount_eq_sum_distKernel]
/-- Second-marginal $\ell^2$ norm of `distPinnedPathCount E t k`. -/
theorem l2Norm_sndMarginal_distPinnedPathCount {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l2Norm (fun y ↦ ∑ x : Fin d → F, distPinnedPathCount E t k x y) =
      Real.sqrt (distPathCount E t (2 * k) : ℝ) := by
  simp_rw [distPinnedPathCount_comm E t k]; exact l2Norm_fstMarginal_distPinnedPathCount E t k
/-- First-marginal $\ell^2$ norm of `prodPinnedPathCount E t k`. -/
theorem l2Norm_fstMarginal_prodPinnedPathCount {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l2Norm (fun x ↦ ∑ y : Fin d → F, prodPinnedPathCount E t k x y) =
      Real.sqrt (prodPathCount E t (2 * k) : ℝ) := by
  simp_rw [prodPinnedPathCount_def, isProdPathTuple_def]
  rw [l2Norm_fstMarginal_pinned_eq E _ (prodKernel t) (fun _ _ ↦ prodKernel_of_eq)
    (fun _ _ ↦ prodKernel_of_ne) (prodKernel_comm t) k, pathKernelSum,
    ← prodPathCount_eq_sum_prodKernel]
/-- Second-marginal $\ell^2$ norm of `prodPinnedPathCount E t k`. -/
theorem l2Norm_sndMarginal_prodPinnedPathCount {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l2Norm (fun y ↦ ∑ x : Fin d → F, prodPinnedPathCount E t k x y) =
      Real.sqrt (prodPathCount E t (2 * k) : ℝ) := by
  simp_rw [prodPinnedPathCount_comm E t k]; exact l2Norm_fstMarginal_prodPinnedPathCount E t k
private lemma l2Norm_marginal_le_of_bound {α : Type*} [Fintype α] {f : α → ℝ} {p M q : ℝ}
    {k : ℕ} (hM : 0 ≤ M) (hq : 0 < q) (hl2 : l2Norm f = Real.sqrt p)
    (hp : p ≤ 4 * M ^ (2 * k + 1) / q ^ (2 * k)) :
    l2Norm f ≤ 2 * M ^ ((k : ℝ) + 1 / 2) / q ^ k := by
  rw [hl2, Real.sqrt_le_iff]; refine ⟨by positivity, hp.trans_eq ?_⟩
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [Real.zero_rpow (by positivity)]; ring
  · rw [div_pow, mul_pow, ← Real.rpow_natCast (M ^ _), ← Real.rpow_mul hM_pos.le,
      show ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_mul, mul_comm k 2]; norm_num
private lemma cycle2_ncard_eq_path1_ncard {α : Type*} (E : Finset α) (R : α → α → Prop)
    (hsymm : ∀ a b, R a b → R b a) :
    {x : Fin 2 → α | (∀ i, x i ∈ E) ∧ ∀ i : Fin 2, R (x i) (x (cycSucc i))}.ncard =
      {x : Fin 2 → α | (∀ i, x i ∈ E) ∧ ∀ i : Fin 1, R (x i.castSucc) (x i.succ)}.ncard := by
  have hc0 : cycSucc (0 : Fin 2) = 1 := Fin.ext (val_cycSucc_of_lt (by decide))
  have hc1 : cycSucc (1 : Fin 2) = 0 := Fin.ext (val_cycSucc_of_eq (by decide))
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hE, h⟩ ↦ ⟨hE, fun i ↦ by rw [Fin.eq_zero i]; simpa [hc0] using h 0⟩,
    fun ⟨hE, h⟩ ↦ ⟨hE, fun i ↦ by
      fin_cases i <;> [simpa [hc0] using h 0; simpa [hc1] using hsymm _ _ (h 0)]⟩⟩
/-- Closed walks of length `2` in the distance graph match edges. -/
theorem distCycleCount_two_eq_distPathCount_one {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) : distCycleCount E t 2 = distPathCount E t 1 := by
  rw [distCycleCount_def, distPathCount_def]; simp_rw [isDistCycleTuple_def, isDistPathTuple_def]
  exact cycle2_ncard_eq_path1_ncard E (fun a b ↦ sqDist a b = t)
    (fun _ _ h ↦ by rwa [sqDist_comm])
/-- Closed walks of length `2` in the dot-product graph match edges. -/
theorem prodCycleCount_two_eq_prodPathCount_one {F : Type*} [CommSemiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) : prodCycleCount E t 2 = prodPathCount E t 1 := by
  rw [prodCycleCount_def, prodPathCount_def]; simp_rw [isProdCycleTuple_def, isProdPathTuple_def]
  exact cycle2_ncard_eq_path1_ncard E (fun a b ↦ a ⬝ᵥ b = t)
    (fun _ _ h ↦ by rwa [dotProduct_comm])
private lemma half_threshold_le {k : ℕ} {Q M : ℝ} (hQ : 0 ≤ Q)
    (hE : (2 * (k : ℝ) / Real.log 2) * Q ≤ M) : ((k : ℝ) / Real.log 2) * Q ≤ M :=
  (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ 2 * k)
    (Real.log_pos one_lt_two).le) hQ).trans hE
section PinnedFieldBounds
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
/-- First-marginal $\ell^2$ upper bound for `distPinnedPathCount`. -/
theorem l2Norm_fstMarginal_distPinnedPathCount_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    l2Norm (fun x ↦ ∑ y : Fin d → F, distPinnedPathCount E t k x y) ≤
      2 * (E.card : ℝ) ^ ((k : ℝ) + 1 / 2) / (Fintype.card F : ℝ) ^ k :=
  l2Norm_marginal_le_of_bound (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos)
    (l2Norm_fstMarginal_distPinnedPathCount E t k)
    (distPathCount_two_mul_le_four_mul hchar hd ht hE)
/-- Second-marginal $\ell^2$ upper bound for `distPinnedPathCount`. -/
theorem l2Norm_sndMarginal_distPinnedPathCount_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    l2Norm (fun y ↦ ∑ x : Fin d → F, distPinnedPathCount E t k x y) ≤
      2 * (E.card : ℝ) ^ ((k : ℝ) + 1 / 2) / (Fintype.card F : ℝ) ^ k := by
  simp_rw [distPinnedPathCount_comm E t k]
  exact l2Norm_fstMarginal_distPinnedPathCount_le hchar hd ht hE
/-- First-marginal $\ell^2$ upper bound for `prodPinnedPathCount`. -/
theorem l2Norm_fstMarginal_prodPinnedPathCount_le {t : F} (ht : t ≠ 0) {E : Finset (Fin d → F)}
    {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ)) :
    l2Norm (fun x ↦ ∑ y : Fin d → F, prodPinnedPathCount E t k x y) ≤
      2 * (E.card : ℝ) ^ ((k : ℝ) + 1 / 2) / (Fintype.card F : ℝ) ^ k :=
  l2Norm_marginal_le_of_bound (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos)
    (l2Norm_fstMarginal_prodPinnedPathCount E t k) <| (prodPathCount_two_mul_le_two_mul ht hE).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (by positivity))
/-- Second-marginal $\ell^2$ upper bound for `prodPinnedPathCount`. -/
theorem l2Norm_sndMarginal_prodPinnedPathCount_le {t : F} (ht : t ≠ 0) {E : Finset (Fin d → F)}
    {k : ℕ} (hE : (2 * (k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ)) :
    l2Norm (fun y ↦ ∑ x : Fin d → F, prodPinnedPathCount E t k x y) ≤
      2 * (E.card : ℝ) ^ ((k : ℝ) + 1 / 2) / (Fintype.card F : ℝ) ^ k := by
  simp_rw [prodPinnedPathCount_comm E t k]; exact l2Norm_fstMarginal_prodPinnedPathCount_le ht hE
/-- Combined pinned-path calculation for the distance graph. -/
theorem dist_pinned_calculation {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    {E : Finset (Fin d → F)} {k : ℕ} (hk : 1 ≤ k) (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    l1Norm (Function.uncurry (distPinnedPathCount E t k)) = (distPathCount E t k : ℝ) ∧
      |(distPathCount E t k : ℝ) - (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k| ≤
        (2 * (k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
          ((E.card : ℝ) ^ k / (Fintype.card F : ℝ) ^ k) ∧
      l2Norm (Function.uncurry (distPinnedPathCount E t k)) =
        Real.sqrt (distCycleCount E t (2 * k) : ℝ) ∧
      l2Norm (fun x ↦ ∑ y : Fin d → F, distPinnedPathCount E t k x y) =
        Real.sqrt (distPathCount E t (2 * k) : ℝ) ∧
      l2Norm (fun y ↦ ∑ x : Fin d → F, distPinnedPathCount E t k x y) =
        Real.sqrt (distPathCount E t (2 * k) : ℝ) ∧
      Real.sqrt (distPathCount E t (2 * k) : ℝ) ≤
        2 * (E.card : ℝ) ^ ((k : ℝ) + 1 / 2) / (Fintype.card F : ℝ) ^ k :=
  ⟨l1Norm_uncurry_distPinnedPathCount E t k, abs_distPathCount_sub_le_of_le hchar hd ht hE,
    l2Norm_uncurry_distPinnedPathCount E t hk, l2Norm_fstMarginal_distPinnedPathCount E t k,
    l2Norm_sndMarginal_distPinnedPathCount E t k, (l2Norm_fstMarginal_distPinnedPathCount E t
      k).symm.trans_le (l2Norm_fstMarginal_distPinnedPathCount_le hchar hd ht hE)⟩
/-- Combined pinned-path calculation for the dot-product graph. -/
theorem prod_pinned_calculation {t : F} (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ}
    (hk : 1 ≤ k) (hE : (2 * (k : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    l1Norm (Function.uncurry (prodPinnedPathCount E t k)) = (prodPathCount E t k : ℝ) ∧
      |(prodPathCount E t k : ℝ) - (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k| ≤
        ((k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
          ((E.card : ℝ) ^ k / (Fintype.card F : ℝ) ^ k) ∧
      l2Norm (Function.uncurry (prodPinnedPathCount E t k)) =
        Real.sqrt (prodCycleCount E t (2 * k) : ℝ) ∧
      l2Norm (fun x ↦ ∑ y : Fin d → F, prodPinnedPathCount E t k x y) =
        Real.sqrt (prodPathCount E t (2 * k) : ℝ) ∧
      l2Norm (fun y ↦ ∑ x : Fin d → F, prodPinnedPathCount E t k x y) =
        Real.sqrt (prodPathCount E t (2 * k) : ℝ) ∧
      Real.sqrt (prodPathCount E t (2 * k) : ℝ) ≤
        2 * (E.card : ℝ) ^ ((k : ℝ) + 1 / 2) / (Fintype.card F : ℝ) ^ k :=
  ⟨l1Norm_uncurry_prodPinnedPathCount E t k,
    abs_prodPathCount_sub_le_of_le ht (half_threshold_le (by positivity) hE),
    l2Norm_uncurry_prodPinnedPathCount E t hk, l2Norm_fstMarginal_prodPinnedPathCount E t k,
    l2Norm_sndMarginal_prodPinnedPathCount E t k, (l2Norm_fstMarginal_prodPinnedPathCount E t
      k).symm.trans_le (l2Norm_fstMarginal_prodPinnedPathCount_le ht hE)⟩
end PinnedFieldBounds
end PinnedCalculation

/-! ### 4. Product of path counts error estimate -/
section Calculation2
private lemma two_div_log_two_lt_four : 2 / Real.log 2 < 4 := by
  have hsq : (9 / 16 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg, show -(1 / 2 : ℝ) = (2 : ℕ) * -(1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2) ▸ pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) 2
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [hsq, Real.exp_pos (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
  rw [div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith [(Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp]
private lemma abs_mul_pathCount_div_sq_sub_le {q Q M c : ℝ} (P : ℕ → ℝ) {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hq : 0 < q) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hc0 : 0 ≤ c)
    (hc2 : c ≤ 2) (hE : (2 * (l : ℝ) / Real.log 2) * Q ≤ M)
    (hP : ∀ m : ℕ, (c * (m : ℝ) / Real.log 2) * Q ≤ M →
      |P m - M ^ (m + 1) / q ^ m| ≤ (c * (m : ℝ) / Real.log 2) * Q * (M ^ m / q ^ m)) :
    |P k * P l / q ^ 2 - M ^ (k + l + 2) / q ^ (k + l + 2)| ≤
      (8 * (k : ℝ) + 4 * (l : ℝ)) * Q * M ^ (k + l + 1) / q ^ (k + l + 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two; set c' : ℝ := c / Real.log 2
  have hc'0 : 0 ≤ c' := div_nonneg hc0 hl2.le
  have hc'4 : c' ≤ 4 := (div_le_div_of_nonneg_right hc2 hl2.le).trans two_div_log_two_lt_four.le
  have hEc : c' * (l : ℝ) * Q ≤ M := by
    simpa only [c', div_mul_eq_mul_div] using (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _)) hl2.le)
      hQ).trans hE
  have hEk : c' * (k : ℝ) * Q ≤ M := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkl) hc'0) hQ).trans hEc
  set A : ℝ := M ^ (k + 1) / q ^ k; set B : ℝ := M ^ (l + 1) / q ^ l
  set eA : ℝ := P k - A; set eB : ℝ := P l - B
  have hP_bd (m : ℕ) (hm : c' * (m : ℝ) * Q ≤ M) :
      |P m - M ^ (m + 1) / q ^ m| ≤ c' * (m : ℝ) * Q * (M ^ m / q ^ m) := by
    simpa only [c', div_mul_eq_mul_div] using hP m (by simpa only [c', div_mul_eq_mul_div] using hm)
  have hPk : |eA| ≤ c' * (k : ℝ) * Q * (M ^ k / q ^ k) := hP_bd k hEk
  have hPl : |eB| ≤ c' * (l : ℝ) * Q * (M ^ l / q ^ l) := hP_bd l hEc
  have hA : 0 ≤ A := div_nonneg (pow_nonneg hM _) (pow_nonneg hq.le _)
  have hB : 0 ≤ B := div_nonneg (pow_nonneg hM _) (pow_nonneg hq.le _)
  have htri : |P k * P l / q ^ 2 - M ^ (k + l + 2) / q ^ (k + l + 2)| ≤
      (A * |eB| + B * |eA| + |eA| * |eB|) / q ^ 2 := by
    rw [show P k * P l / q ^ 2 - M ^ (k + l + 2) / q ^ (k + l + 2) =
      (A * eB + B * eA + eA * eB) / q ^ 2 by
        dsimp only [eA, eB, A, B]
        rw [show M ^ (k + l + 2) = M ^ (k + 1) * M ^ (l + 1) by
          rw [← pow_add, show k + 1 + (l + 1) = k + l + 2 by omega],
          show q ^ (k + l + 2) = q ^ k * q ^ l * q ^ 2 by rw [← pow_add, ← pow_add]]
        field_simp [hq.ne']; ring, abs_div, abs_of_pos (sq_pos_of_pos hq)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      le_rfl) |>.trans_eq (by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hA,
      abs_of_nonneg hB])) (sq_nonneg q)
  have h1 : A * |eB| ≤ c' * (l : ℝ) * Q * M ^ (k + l + 1) / q ^ (k + l) :=
    (mul_le_mul_of_nonneg_left hPl hA).trans_eq <| by
      dsimp only [A]; rw [show k + l + 1 = (k + 1) + l by omega, pow_add M, pow_add q]; ring
  have h2 : B * |eA| ≤ c' * (k : ℝ) * Q * M ^ (k + l + 1) / q ^ (k + l) :=
    (mul_le_mul_of_nonneg_left hPk hB).trans_eq <| by
      dsimp only [B]; rw [show k + l + 1 = (l + 1) + k by omega, pow_add M, pow_add q]; ring
  have h3 : |eA| * |eB| ≤ c' * (k : ℝ) * Q * M ^ (k + l + 1) / q ^ (k + l) :=
    ((mul_le_mul hPk hPl (abs_nonneg _) (by positivity)).trans_eq
      (by rw [pow_add M, pow_add q]; ring)).trans <|
      (mul_le_mul_of_nonneg_right hEc (show 0 ≤ c' * (k : ℝ) * Q *
        (M ^ (k + l) / q ^ (k + l)) by positivity)).trans_eq (by rw [pow_succ' M]; ring)
  have hcoef : 2 * c' * (k : ℝ) + c' * (l : ℝ) ≤ 8 * (k : ℝ) + 4 * (l : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hk.trans hkl
    clear * - hc'0 hc'4 hk1 hl1; nlinarith
  have hnum := (add_le_add (add_le_add h1 h2) h3).trans <|
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hcoef hQ) (pow_nonneg hM (k + l + 1))) (pow_nonneg hq.le (k + l))).trans_eq' (by ring)
  exact htri.trans <| (div_le_div_of_nonneg_right hnum (sq_nonneg q)).trans_eq <| by
    rw [div_div, ← pow_add]
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
/-- Product of two distance path counts error estimate. -/
theorem abs_mul_distPathCount_div_sq_sub_le {t : F} (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (hE : (2 * (l : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ)) :
    |(distPathCount E t k : ℝ) * (distPathCount E t l : ℝ) / (Fintype.card F : ℝ) ^ 2 -
        (E.card : ℝ) ^ (k + l + 2) / (Fintype.card F : ℝ) ^ (k + l + 2)| ≤
      (8 * (k : ℝ) + 4 * (l : ℝ)) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
        (E.card : ℝ) ^ (k + l + 1) / (Fintype.card F : ℝ) ^ (k + l + 2) :=
  abs_mul_pathCount_div_sq_sub_le (fun m ↦ (distPathCount E t m : ℝ)) hk hkl
    (Nat.cast_pos.mpr Fintype.card_pos) (by positivity) (Nat.cast_nonneg _) zero_le_two le_rfl
    hE fun _ hm ↦ abs_distPathCount_sub_le_of_le hchar hd ht hm
/-- Product of two dot-product path counts error estimate. -/
theorem abs_mul_prodPathCount_div_sq_sub_le {t : F} (ht : t ≠ 0) {E : Finset (Fin d → F)}
    {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (hE : (2 * (l : ℝ) / Real.log 2) *
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(prodPathCount E t k : ℝ) * (prodPathCount E t l : ℝ) / (Fintype.card F : ℝ) ^ 2 -
        (E.card : ℝ) ^ (k + l + 2) / (Fintype.card F : ℝ) ^ (k + l + 2)| ≤
      (8 * (k : ℝ) + 4 * (l : ℝ)) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
        (E.card : ℝ) ^ (k + l + 1) / (Fintype.card F : ℝ) ^ (k + l + 2) :=
  abs_mul_pathCount_div_sq_sub_le (fun m ↦ (prodPathCount E t m : ℝ)) hk hkl
    (Nat.cast_pos.mpr Fintype.card_pos) (by positivity) (Nat.cast_nonneg _) zero_le_one one_le_two
    hE fun _ hm ↦ by simpa only [one_mul] using
      abs_prodPathCount_sub_le_of_le ht (by simpa only [one_mul] using hm)
end Calculation2
end Papers.arxiv_2101_00748
