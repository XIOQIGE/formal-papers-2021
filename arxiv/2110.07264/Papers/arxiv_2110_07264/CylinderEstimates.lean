module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic
public import Papers.arxiv_2110_07264.TriangleEstimates

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cylinder coordinate and diameter bounds for the Rauzy gasket

This module establishes the cylinder coordinate and diameter bounds of Section 3 of
Pollicott–Sewell (`arXiv:2110.07264`):

* `numCyl`: the cylinder sets $A_{n, k} = \{\underline{i} \in \{0,1,2\}^n :
  i_0 = \cdots = i_{k-1} \neq i_k\}$.
* `iterRauzyZero_apply` and `wordDiam_const_le`: closed-form iteration of $T_0^k$ and the
  $O(k^{-1})$ diameter bound on $\Delta_{(j^k)}$.
* `wordDiam_le_max_of_block`: uniform block-wise diameter decay bound for arbitrary words.
* **Lemma 3.4 (`numCyl_inv_le_first`, `numCyl_inv_le_other`, `numCyl_sum_rpow_le`)**: explicit
  coordinate bounds on $\Delta_{\underline{i}}$ for $\underline{i} \in A_{n, k}$.

## Source correspondence

* Section 3 (`Rauzypaper-rev-6-rerev.tex`, lines 498–631): Lemma 3.4.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset

/-- The cylinder sets $A_{n, k} = \{\underline{i} \in \{0,1,2\}^n :
i_0 = \cdots = i_{k-1} \neq i_k\}$ for $1 \le k < n$. -/
def numCyl (n k : ℕ) : Set (Fin n → Fin 3) :=
  {w | ∃ hk : k < n,
    (∀ m : Fin n, m.val < k → w m = w ⟨0, by omega⟩) ∧ w ⟨k, hk⟩ ≠ w ⟨0, by omega⟩}

/-- Closed-form formula for the $k$-fold iterate $T_0^k(x)$ on $\Delta$. -/
theorem iterRauzyZero_apply (k : ℕ) {x : Vec3} (hx : x ∈ stdSimplex3) :
    wordMap (fun _ : Fin k ↦ (0 : Fin 3)) x =
      mkVec3 fun i : Fin 3 ↦
        if i = 0 then (k - ((k : ℝ) - 1) * x 0) / ((k + 1 : ℝ) - k * x 0)
        else x i / ((k + 1 : ℝ) - k * x 0) := by
  induction k with
  | zero =>
    refine mkVec3_ext fun i ↦ ?_
    fin_cases i <;> simp
  | succ k ih =>
    have hcons : (fun _ : Fin (k + 1) ↦ (0 : Fin 3)) =
        Fin.cons 0 (fun _ : Fin k ↦ (0 : Fin 3)) := by
      ext m; refine Fin.cases rfl (fun _ ↦ rfl) m
    rw [hcons, wordMap_cons, ih]
    have hx0_1 : x 0 ≤ 1 := stdSimplex3_coord_le_one hx 0
    have hdk : 0 < (k + 1 : ℝ) - k * x 0 := by
      have : (k : ℝ) * x 0 ≤ k * 1 := mul_le_mul_of_nonneg_left hx0_1 (Nat.cast_nonneg k)
      linarith
    have hdk1 : 0 < ((k + 1 : ℕ) + 1 : ℝ) - ((k + 1 : ℕ) : ℝ) * x 0 := by
      have : ((k + 1 : ℕ) : ℝ) * x 0 ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hx0_1 (Nat.cast_nonneg _)
      push_cast; linarith
    refine mkVec3_ext fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rauzyMap_apply_self, mkVec3_apply, ↓reduceIte]
      push_cast
      field_simp [hdk.ne', hdk1.ne']
      ring
    · simp only [Fin.mk_one, Fin.isValue, rauzyMap_apply_of_ne (by decide : (1 : Fin 3) ≠ 0),
        mkVec3_apply, ↓reduceIte, Fin.reduceEq]
      push_cast
      field_simp [hdk.ne', hdk1.ne']
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, rauzyMap_apply_of_ne (by decide : (2 : Fin 3) ≠ 0),
        mkVec3_apply, ↓reduceIte, Fin.reduceEq]
      push_cast
      field_simp [hdk.ne', hdk1.ne']
      ring

/-- Diameter of a constant-letter cylinder triangle $\Delta_{(j^k)}$ is at most
$\sqrt{2} / (k + 1)$. -/
theorem wordDiam_const_le (k : ℕ) (j : Fin 3) :
    wordDiam (fun _ : Fin k ↦ j) ≤ Real.sqrt 2 / (k + 1 : ℝ) := by
  suffices h0 : wordDiam (fun _ : Fin k ↦ (0 : Fin 3)) ≤ Real.sqrt 2 / (k + 1 : ℝ) by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
    have heq : (fun m : Fin k ↦ σ ((fun _ : Fin k ↦ j) m)) = (fun _ : Fin k ↦ (0 : Fin 3)) := by
      ext m; simp [σ]
    calc wordDiam (fun _ : Fin k ↦ j)
        = wordDiam (fun m : Fin k ↦ σ ((fun _ : Fin k ↦ j) m)) := (wordDiam_perm σ _).symm
      _ = wordDiam (fun _ : Fin k ↦ (0 : Fin 3)) := by rw [heq]
      _ ≤ Real.sqrt 2 / (k + 1 : ℝ) := h0
  refine wordDiam_le_of_vertex_dist _ (D := Real.sqrt 2 / (k + 1 : ℝ)) (by positivity)
    fun a b ↦ ?_
  have hka : wordMap (fun _ : Fin k ↦ (0 : Fin 3)) (simplexVertex a) =
      mkVec3 fun i : Fin 3 ↦
        if i = 0 then
          (k - ((k : ℝ) - 1) * simplexVertex a 0) /
            ((k + 1 : ℝ) - k * simplexVertex a 0)
        else simplexVertex a i / ((k + 1 : ℝ) - k * simplexVertex a 0) :=
    iterRauzyZero_apply k (simplexVertex_mem_stdSimplex3 a)
  have hkb : wordMap (fun _ : Fin k ↦ (0 : Fin 3)) (simplexVertex b) =
      mkVec3 fun i : Fin 3 ↦
        if i = 0 then
          (k - ((k : ℝ) - 1) * simplexVertex b 0) /
            ((k + 1 : ℝ) - k * simplexVertex b 0)
        else simplexVertex b i / ((k + 1 : ℝ) - k * simplexVertex b 0) :=
    iterRauzyZero_apply k (simplexVertex_mem_stdSimplex3 b)
  rw [hka, hkb, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt 2 / (k + 1 : ℝ) = Real.sqrt (2 / (k + 1 : ℝ) ^ 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ k + 1)]
  rw [h2]
  refine Real.sqrt_le_sqrt ?_
  have hsub1 : (k + 1 : ℝ) - k * 1 = 1 := by ring
  have hsub0 : (k + 1 : ℝ) - k * 0 = k + 1 := by ring
  have hv00 : (simplexVertex (0 : Fin 3)).ofLp 0 = 1 := simplexVertex_apply_self 0
  have hv01 : (simplexVertex (0 : Fin 3)).ofLp 1 = 0 :=
    simplexVertex_apply_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hv02 : (simplexVertex (0 : Fin 3)).ofLp 2 = 0 :=
    simplexVertex_apply_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hv10 : (simplexVertex (1 : Fin 3)).ofLp 0 = 0 :=
    simplexVertex_apply_of_ne (by decide : (0 : Fin 3) ≠ 1)
  have hv11 : (simplexVertex (1 : Fin 3)).ofLp 1 = 1 := simplexVertex_apply_self 1
  have hv12 : (simplexVertex (1 : Fin 3)).ofLp 2 = 0 :=
    simplexVertex_apply_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hv20 : (simplexVertex (2 : Fin 3)).ofLp 0 = 0 :=
    simplexVertex_apply_of_ne (by decide : (0 : Fin 3) ≠ 2)
  have hv21 : (simplexVertex (2 : Fin 3)).ofLp 1 = 0 :=
    simplexVertex_apply_of_ne (by decide : (1 : Fin 3) ≠ 2)
  have hv22 : (simplexVertex (2 : Fin 3)).ofLp 2 = 1 := simplexVertex_apply_self 2
  fin_cases a <;> fin_cases b <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [WithLp.ofLp_sub, Pi.sub_apply, mkVec3_apply,
      hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22,
      ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs, sq_abs] <;>
    (try rw [hsub1]) <;>
    (try rw [hsub0]) <;>
    field_simp [hk1] <;>
    ring_nf <;>
    nlinarith

private lemma wordMap_congr_eq {a b : ℕ} (hab : a = b) (u : Fin a → Fin 3) (v : Fin b → Fin 3)
    (huv : ∀ i : Fin b, u ⟨i.val, by omega⟩ = v i) (z : Vec3) :
    wordMap u z = wordMap v z := by
  subst hab
  congr 1
  funext i
  exact huv i

private lemma wordDiam_congr_eq {a b : ℕ} (hab : a = b) (u : Fin a → Fin 3) (v : Fin b → Fin 3)
    (huv : ∀ i : Fin b, u ⟨i.val, by omega⟩ = v i) :
    wordDiam u = wordDiam v := by
  subst hab
  congr 1
  funext i
  exact huv i

private lemma wordSimplex_const_prefix_subset {s n : ℕ} (hsn : s ≤ n) (c : Fin 3)
    (w : Fin n → Fin 3) (hw : ∀ i : Fin s, w ⟨i.val, by omega⟩ = c) :
    wordSimplex w ⊆ wordSimplex (fun _ : Fin s ↦ c) := by
  induction s generalizing n with
  | zero =>
    intro x hx
    rw [wordSimplex_zero]
    exact wordSimplex_subset_stdSimplex3 w hx
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro x hx
      rw [wordSimplex_succ] at hx ⊢
      have hw0 : w 0 = c := hw 0
      rw [hw0] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨y, ih (by omega) (Fin.tail w) (fun i ↦ ?_) hy, rfl⟩
      simpa [Fin.tail] using hw i.succ

private lemma wordDiam_drop_le : ∀ (t : ℕ) {n : ℕ} (htn : t ≤ n) (w : Fin n → Fin 3),
    wordDiam w ≤ wordDiam (fun i : Fin (n - t) ↦ w ⟨t + i.val, by omega⟩)
  | 0, n, _, w => by
    exact (wordDiam_congr_eq (Nat.sub_zero n).symm w _ (fun i ↦ by simp)).le
  | t + 1, n, htn, w => by
    cases n with
    | zero => omega
    | succ n =>
      have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
      calc wordDiam w = wordDiam (Fin.cons (w 0) (Fin.tail w)) := by rw [← hw]
        _ ≤ wordDiam (Fin.tail w) := wordDiam_cons_le _ _
        _ ≤ wordDiam (fun i : Fin (n - t) ↦ (Fin.tail w) ⟨t + i.val, by omega⟩) :=
            wordDiam_drop_le t (by omega) (Fin.tail w)
        _ = wordDiam (fun i : Fin ((n + 1) - (t + 1)) ↦ w ⟨t + 1 + i.val, by omega⟩) :=
            wordDiam_congr_eq (by omega) _ _ fun i ↦ by
              simp only [Fin.tail]; congr 1; ext; dsimp; omega

/-- Uniform upper bound on $\mathrm{diam}(\Delta_w)$ for any word $w$ of length $n$:
for every $s \ge 1$, $\mathrm{diam}(\Delta_w) \le \max\!\big(\frac{\sqrt{2}}{s+1},\,
\sqrt{2}\big((2/3)^\lambda\big)^{\lfloor n / s \rfloor}\big)$. -/
theorem wordDiam_le_max_of_block (s : ℕ) (hs : 1 ≤ s) :
    ∀ (n : ℕ) (w : Fin n → Fin 3),
      wordDiam w ≤ max (Real.sqrt 2 / (s + 1 : ℝ))
        (Real.sqrt 2 * ((2 / 3 : ℝ) ^ lambdaConst) ^ (n / s)) := by
  let r : ℝ := (2 / 3 : ℝ) ^ lambdaConst
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_le_one : r ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) lambdaConst_pos.le
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w
    by_cases hns : n < s
    · have hdiv : n / s = 0 := Nat.div_eq_of_lt hns
      rw [hdiv, pow_zero, mul_one]
      exact (wordDiam_le_sqrt_two w).trans (le_max_right _ _)
    · have hsn : s ≤ n := Nat.le_of_not_lt hns
      by_cases hconst : ∀ i : Fin s, w ⟨i.val, by omega⟩ = w ⟨0, by omega⟩
      · have hsub := wordSimplex_const_prefix_subset hsn (w ⟨0, by omega⟩) w hconst
        have hdiam_le : wordDiam w ≤ wordDiam (fun _ : Fin s ↦ w ⟨0, by omega⟩) :=
          Metric.diam_mono hsub (isCompact_wordSimplex _).isBounded
        exact (hdiam_le.trans (wordDiam_const_le s _)).trans (le_max_left _ _)
      · have hex_diff : ∃ (k : ℕ) (hk_lt : k + 1 < s),
            w ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk_lt) hsn⟩ ≠
              w ⟨k + 1, Nat.lt_of_lt_of_le hk_lt hsn⟩ := by
          by_contra hall
          apply hconst
          rintro ⟨iv, hiv⟩
          induction iv with
          | zero => rfl
          | succ iv ihiv =>
            have h1 := ihiv (Nat.lt_of_succ_lt hiv)
            have h2 : w ⟨iv, by omega⟩ = w ⟨iv + 1, by omega⟩ := by
              by_contra hne
              exact hall ⟨iv, hiv, hne⟩
            exact h2.symm.trans h1
        obtain ⟨k, hk_lt, hdiff⟩ := hex_diff
        have hkn : k + 2 ≤ n := by omega
        set m : ℕ := n - (k + 2)
        let w_k : Fin ((m + 1) + 1) → Fin 3 := fun i ↦ w ⟨k + i.val, by omega⟩
        have hwk_cons : w_k = Fin.cons (w_k 0) (Fin.tail w_k) := (Fin.cons_self_tail w_k).symm
        have hne_step : w_k 0 ≠ (Fin.tail w_k) 0 := by
          have h0 : w_k 0 = w ⟨k, by omega⟩ := by dsimp [w_k]
          have h1 : (Fin.tail w_k) 0 = w ⟨k + 1, by omega⟩ := by
            dsimp [Fin.tail, w_k]
            congr 1
          rw [h0, h1]
          exact hdiff
        have hstep : wordDiam w_k ≤ r * wordDiam (Fin.tail w_k) := by
          rw [hwk_cons]
          exact wordDiam_cons_ne_le (Fin.tail w_k) hne_step
        have hdrop : wordDiam w ≤ wordDiam w_k :=
          (wordDiam_drop_le k (by omega : k ≤ n) w).trans_eq
            (wordDiam_congr_eq (by omega) _ w_k fun i ↦ by dsimp [w_k])
        have hih := ih (m + 1) (by omega) (Fin.tail w_k)
        have hdiv_le : n / s ≤ (m + 1) / s + 1 := by
          have h1 : n ≤ (m + 1) + s := by omega
          calc n / s ≤ ((m + 1) + s) / s := Nat.div_le_div_right h1
            _ = (m + 1) / s + 1 := Nat.add_div_right (m + 1) hs
        rcases le_max_iff.1 hih with hleft | hright
        · refine le_trans ?_ (le_max_left _ _)
          calc wordDiam w ≤ wordDiam w_k := hdrop
            _ ≤ r * wordDiam (Fin.tail w_k) := hstep
            _ ≤ r * (Real.sqrt 2 / (s + 1 : ℝ)) := mul_le_mul_of_nonneg_left hleft hr_nonneg
            _ ≤ 1 * (Real.sqrt 2 / (s + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hr_le_one (by positivity)
            _ = Real.sqrt 2 / (s + 1 : ℝ) := one_mul _
        · refine le_trans ?_ (le_max_right _ _)
          calc wordDiam w ≤ wordDiam w_k := hdrop
            _ ≤ r * wordDiam (Fin.tail w_k) := hstep
            _ ≤ r * (Real.sqrt 2 * r ^ ((m + 1) / s)) :=
                mul_le_mul_of_nonneg_left hright hr_nonneg
            _ = Real.sqrt 2 * r ^ ((m + 1) / s + 1) := by rw [pow_succ]; ring
            _ ≤ Real.sqrt 2 * r ^ (n / s) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hr_nonneg hr_le_one hdiv_le) (Real.sqrt_nonneg _)

/-- Coordinate bounds on $T_0^k(T_1(v))$ for any $v \in \Delta$. -/
private lemma iterRauzyZero_rauzyOne_bounds (k : ℕ) {v : Vec3} (hv : v ∈ stdSimplex3) :
    let y := wordMap (fun _ : Fin k ↦ (0 : Fin 3)) (rauzyMap 1 v)
    (k : ℝ) / (k + 1) ≤ y 0 ∧ y 0 ≤ (k + 1 : ℝ) / (k + 2) ∧
      y 1 + y 2 ≤ 1 / (k + 1 : ℝ) := by
  set z := rauzyMap 1 v
  have hz : z ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 1 hv
  have hz1_ge : (1 / 2 : ℝ) ≤ z 1 := by
    simp only [z, rauzyMap_apply_self]
    rw [one_div]
    exact inv_anti₀ (two_sub_coord_pos hv 1) (two_sub_coord_le_two hv 1)
  have hz0_nonneg : 0 ≤ z 0 := hz.1 0
  have hz0_le_half : z 0 ≤ 1 / 2 := by
    have hsum : z 0 + z 1 + z 2 = 1 := by simpa [Fin.sum_univ_three] using hz.2
    linarith [hz.1 2]
  have hden : 0 < (k + 1 : ℝ) - k * z 0 := by
    have : (k : ℝ) * z 0 ≤ k * (1 / 2) := mul_le_mul_of_nonneg_left hz0_le_half (Nat.cast_nonneg k)
    linarith
  have hy := iterRauzyZero_apply k hz
  dsimp only
  rw [hy]
  simp only [mkVec3_apply, ↓reduceIte, Fin.reduceEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  · have hsum_z : z 0 + z 1 + z 2 = 1 := by simpa [Fin.sum_univ_three] using hz.2
    rw [← add_div, div_le_div_iff₀ hden (by positivity)]
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]

/-- Coordinate bounds for $x \in \Delta_{\underline{i}}$ when $\underline{i} \in A_{n, k}$
with $i_0 = i$. -/
theorem numCyl_coord_bounds {n k : ℕ} (_hk1 : 1 ≤ k) {w : Fin n → Fin 3} (hw : w ∈ numCyl n k)
    {x : Vec3} (hx : x ∈ wordSimplex w) :
    let i₀ := w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩
    (k : ℝ) / (k + 1) ≤ x i₀ ∧ x i₀ ≤ (k + 1 : ℝ) / (k + 2) ∧
      (∑ j : Fin 3, if j = i₀ then 0 else x j) ≤ 1 / (k + 1 : ℝ) := by
  obtain ⟨hk, hprefix, hdiff⟩ := hw
  let i₀ := w ⟨0, by omega⟩
  let i₁ := w ⟨k, hk⟩
  have hi01 : i₁ ≠ i₀ := hdiff
  let σ : Equiv.Perm (Fin 3) :=
    (Equiv.swap 0 i₀).trans (Equiv.swap (Equiv.swap 0 i₀ i₁) 1)
  have hσ0 : σ i₀ = 0 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_right]
    have hne : (0 : Fin 3) ≠ Equiv.swap 0 i₀ i₁ := by
      intro heq
      have h1 : Equiv.swap 0 i₀ (0 : Fin 3) = Equiv.swap 0 i₀ (Equiv.swap 0 i₀ i₁) :=
        congrArg (Equiv.swap 0 i₀) heq
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
      exact hi01 h1.symm
    exact Equiv.swap_apply_of_ne_of_ne hne (by decide)
  have hσ1 : σ i₁ = 1 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
  let u : Fin n → Fin 3 := fun m ↦ σ (w m)
  have hu_pref : ∀ m : Fin n, m.val < k → u m = 0 := by
    intro m hm
    simp only [u, hprefix m hm]
    exact hσ0
  have hu_k : u ⟨k, hk⟩ = 1 := by
    simp only [u, i₁, hσ1]
  have hxu : permVec σ x ∈ wordSimplex u := by
    rw [wordSimplex_perm]
    exact ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzeq⟩ := hxu
  have hfactor : ∀ (s m : ℕ) (hs : s < m) (v : Fin m → Fin 3)
      (_hv_pref : ∀ r : Fin m, r.val < s → v r = 0)
      (_hv_s : v ⟨s, hs⟩ = 1) (y' : Vec3),
      wordMap v y' = wordMap (fun _ : Fin s ↦ (0 : Fin 3))
        (rauzyMap 1 (wordMap (fun r : Fin (m - s - 1) ↦ v ⟨s + 1 + r.val, by omega⟩) y')) := by
    intro s
    induction s with
    | zero =>
      intro m hs v _ hv_s y'
      cases m with
      | zero => omega
      | succ m =>
        rw [wordMap_succ]
        have hv0 : v 0 = 1 := hv_s
        rw [hv0]
        simp only [Nat.sub_zero, wordMap_zero]
        congr 1
        exact wordMap_congr_eq (by omega) _ _
          (fun a ↦ by simp only [Fin.tail]; congr 1; ext; dsimp; omega) y'
    | succ s ihs =>
      intro m hs v hv_pref hv_s y'
      cases m with
      | zero => omega
      | succ m =>
        rw [wordMap_succ]
        have hv0 : v 0 = 0 := hv_pref 0 (Nat.zero_lt_succ s)
        rw [hv0]
        have hcons0 : (fun _ : Fin (s + 1) ↦ (0 : Fin 3)) =
            Fin.cons 0 (fun _ : Fin s ↦ (0 : Fin 3)) := by
          ext a; refine Fin.cases rfl (fun _ ↦ rfl) a
        rw [hcons0, wordMap_cons]
        congr 1
        have htail_pref : ∀ a : Fin m, a.val < s → Fin.tail v a = 0 := fun a ha ↦
          hv_pref a.succ (Nat.succ_lt_succ ha)
        have htail_s : Fin.tail v ⟨s, Nat.lt_of_succ_lt_succ hs⟩ = 1 := hv_s
        rw [ihs m (Nat.lt_of_succ_lt_succ hs) (Fin.tail v) htail_pref htail_s y']
        congr 2
        exact wordMap_congr_eq (by omega) _ _ (fun a ↦ by
          simp only [Fin.tail]; congr 1; ext; dsimp; omega) y'
  have hwm := hfactor k n hk u hu_pref hu_k z
  have hb := iterRauzyZero_rauzyOne_bounds k
    (wordMap_mem_stdSimplex3 (fun r : Fin (n - k - 1) ↦ u ⟨k + 1 + r.val, by omega⟩) hz)
  have h0 : σ.symm 0 = i₀ := σ.symm_apply_eq.mpr hσ0.symm
  have hx_i0 : permVec σ x 0 = x i₀ := by
    rw [permVec_apply, h0]
  have hx_sum : permVec σ x 1 + permVec σ x 2 = ∑ j : Fin 3, if j = i₀ then 0 else x j := by
    have hsum_perm : ∑ r : Fin 3, x (σ.symm r) = ∑ j : Fin 3, x j :=
      Equiv.sum_comp σ.symm (fun j : Fin 3 ↦ x j)
    have hsub_i0 : (∑ j : Fin 3, if j = i₀ then 0 else x j) = (∑ j : Fin 3, x j) - x i₀ := by
      simp only [Fin.sum_univ_three]
      generalize hi0_gen : i₀ = a0
      fin_cases a0 <;> simp <;> ring
    rw [Fin.sum_univ_three] at hsum_perm
    simp only [permVec_apply]
    rw [h0] at hsum_perm
    linarith
  dsimp only at hb ⊢
  rw [← hx_i0, ← hx_sum, ← hzeq, hwm]
  exact ⟨hb.1, hb.2.1, hb.2.2⟩

/-- **Lemma 3.4 (Part 1)**: if $\underline{i} \in A_{n, k}$ with $i_0 = i$, then
$\max_{x \in \Delta_{\underline{i}}} (2 - x_i)^{-1} \le \frac{k + 2}{k + 3}$. -/
theorem numCyl_inv_le_first {n k : ℕ} (hk1 : 1 ≤ k) {w : Fin n → Fin 3} (hw : w ∈ numCyl n k)
    {x : Vec3} (hx : x ∈ wordSimplex w) :
    (2 - x (w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩))⁻¹ ≤ (k + 2 : ℝ) / (k + 3) := by
  have hb := numCyl_coord_bounds hk1 hw hx
  dsimp only at hb
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : (k + 2 : ℝ) ≠ 0 := by linarith
  have hk3 : (k + 3 : ℝ) ≠ 0 := by linarith
  have hval : 2 - (k + 1 : ℝ) / (k + 2) = (k + 3 : ℝ) / (k + 2) := by
    field_simp [hk2]; ring
  calc (2 - x (w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩))⁻¹
      ≤ (2 - (k + 1 : ℝ) / (k + 2))⁻¹ := by
        rw [hval]
        exact inv_anti₀ (by positivity) (by linarith [hb.2.1])
    _ = (k + 2 : ℝ) / (k + 3) := by
        rw [hval, inv_div]

/-- **Lemma 3.4 (Part 2)**: if $\underline{i} \in A_{n, k}$ and $j \neq i_0$, then
$\max_{x \in \Delta_{\underline{i}}} (2 - x_j)^{-1} \le \frac{k + 1}{2k + 1}$. -/
theorem numCyl_inv_le_other {n k : ℕ} (hk1 : 1 ≤ k) {w : Fin n → Fin 3} (hw : w ∈ numCyl n k)
    {j : Fin 3} (hj : j ≠ w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩)
    {x : Vec3} (hx : x ∈ wordSimplex w) :
    (2 - x j)⁻¹ ≤ (k + 1 : ℝ) / (2 * k + 1) := by
  have hb := numCyl_coord_bounds hk1 hw hx
  dsimp only at hb
  have hx_mem := wordSimplex_subset_stdSimplex3 w hx
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hxj_le : x j ≤ 1 / (k + 1 : ℝ) := by
    have hle : x j ≤ ∑ r : Fin 3, if r = w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩ then 0 else x r := by
      have hterm := Finset.single_le_sum
        (f := fun r : Fin 3 ↦ if r = w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩ then 0 else x r)
        (fun r _ ↦ by split_ifs <;> simp [hx_mem.1 r]) (Finset.mem_univ j)
      simpa [hj] using hterm
    linarith [hb.2.2]
  have hk1' : (k + 1 : ℝ) ≠ 0 := by linarith
  have hval : 2 - 1 / (k + 1 : ℝ) = (2 * k + 1 : ℝ) / (k + 1) := by
    field_simp [hk1']; ring
  calc (2 - x j)⁻¹
      ≤ (2 - 1 / (k + 1 : ℝ))⁻¹ := by
        rw [hval]
        exact inv_anti₀ (by positivity) (by linarith)
    _ = (k + 1 : ℝ) / (2 * k + 1) := by
        rw [hval, inv_div]

private lemma hasDerivAt_two_sub (r : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1) r := by
  convert (hasDerivAt_const r (2 : ℝ)).sub (hasDerivAt_id r) using 1
  · ext u; simp
  · norm_num

/-- 1D convexity inequality: for $\delta > 0$ and $s, t \ge 0$ with $s + t \le c \le 1$,
$(2 - s)^{-3\delta} + (2 - t)^{-3\delta} \le (2 - c)^{-3\delta} + 2^{-3\delta}$. -/
private lemma rpow_two_sub_sum_le {δ s t c : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ c) (hc : c ≤ 1) :
    (2 - s)⁻¹ ^ (3 * δ) + (2 - t)⁻¹ ^ (3 * δ) ≤ (2 - c)⁻¹ ^ (3 * δ) + 2⁻¹ ^ (3 * δ) := by
  let p : ℝ := 3 * δ
  have hp : 0 < p := by positivity
  have hd1_at : ∀ r : ℝ, r < 1 →
      HasDerivAt (fun u : ℝ ↦ (2 - u) ^ (-p)) (p * (2 - r) ^ (-p - 1)) r := by
    intro r hr
    convert (hasDerivAt_two_sub r).rpow_const (p := -p)
      (Or.inl (by linarith : 2 - r ≠ 0)) using 1
    ring
  have hd2_at : ∀ r : ℝ, r < 1 →
      HasDerivAt (fun u : ℝ ↦ p * (2 - u) ^ (-p - 1)) (p * (p + 1) * (2 - r) ^ (-p - 2)) r := by
    intro r hr
    have h := ((hasDerivAt_two_sub r).rpow_const (p := -p - 1)
      (Or.inl (by linarith : 2 - r ≠ 0))).const_mul p
    convert h using 1
    rw [show -p - 1 - 1 = -p - 2 by ring]
    ring
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun r : ℝ ↦ (2 - r) ^ (-p)) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact ((continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by dsimp; linarith [hr.2]))
    · intro r hr
      rw [interior_Icc] at hr
      exact (hd1_at r hr.2).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hev : deriv (fun u : ℝ ↦ (2 - u) ^ (-p)) =ᶠ[nhds r]
          fun u : ℝ ↦ p * (2 - u) ^ (-p - 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        exact (hd1_at u hu.2).deriv
      exact (hev.differentiableAt_iff.2 (hd2_at r hr.2).differentiableAt).differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hev : deriv (fun u : ℝ ↦ (2 - u) ^ (-p)) =ᶠ[nhds r]
          fun u : ℝ ↦ p * (2 - u) ^ (-p - 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        exact (hd1_at u hu.2).deriv
      change 0 ≤ deriv (deriv (fun u : ℝ ↦ (2 - u) ^ (-p))) r
      rw [hev.deriv_eq, (hd2_at r hr.2).deriv]
      have h2r : 0 < 2 - r := by linarith [hr.2]
      have hpow : 0 < (2 - r) ^ (-p - 2) := Real.rpow_pos_of_pos h2r _
      positivity
  have hst_1 : s + t ≤ 1 := hst.trans hc
  have hbase : (2 - s) ^ (-p) + (2 - t) ^ (-p) ≤ (2 - (s + t)) ^ (-p) + (2 - 0) ^ (-p) := by
    by_cases hst0 : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simp [hs0, ht0]
    · have hst_pos : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hst0)
      let α : ℝ := s / (s + t)
      let β : ℝ := t / (s + t)
      have hα0 : 0 ≤ α := div_nonneg hs hst_pos.le
      have hβ0 : 0 ≤ β := div_nonneg ht hst_pos.le
      have hαβ : α + β = 1 := by
        unfold α β
        rw [← add_div, div_self hst_pos.ne']
      have hmem0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have hmemst : s + t ∈ Set.Icc (0 : ℝ) 1 := ⟨hst_pos.le, hst_1⟩
      have hs_eq : α * (s + t) + β * 0 = s := by
        unfold α β; field_simp [hst_pos.ne']; ring
      have ht_eq : β * (s + t) + α * 0 = t := by
        unfold α β; field_simp [hst_pos.ne']; ring
      have h1 := hconv.2 hmemst hmem0 hα0 hβ0 hαβ
      have h2 := hconv.2 hmemst hmem0 hβ0 hα0 (by linarith)
      simp only [smul_eq_mul] at h1 h2
      rw [hs_eq] at h1
      rw [ht_eq] at h2
      have hab_st : (α + β) * (2 - (s + t)) ^ (-p) = (2 - (s + t)) ^ (-p) := by rw [hαβ, one_mul]
      have hab_0 : (α + β) * (2 - 0) ^ (-p) = (2 - 0) ^ (-p) := by rw [hαβ, one_mul]
      linarith
  have hmono_c : (2 - (s + t)) ^ (-p) ≤ (2 - c) ^ (-p) := by
    have h2c : 0 < 2 - c := by linarith
    have h2st : 0 < 2 - (s + t) := by linarith
    rw [Real.rpow_neg h2st.le, Real.rpow_neg h2c.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h2c _) (Real.rpow_le_rpow h2c.le (by linarith) hp.le)
  have hrewrite : ∀ u : ℝ, u ≤ 1 → (2 - u)⁻¹ ^ (3 * δ) = (2 - u) ^ (-p) := by
    intro u hu
    rw [Real.inv_rpow (by linarith : 0 ≤ 2 - u), ← Real.rpow_neg (by linarith : 0 ≤ 2 - u)]
  have h0_eq : (2 : ℝ) ^ (-p) = 2⁻¹ ^ (3 * δ) := by
    have h0 := hrewrite 0 zero_le_one
    simpa only [sub_zero] using h0.symm
  rw [hrewrite s (by linarith), hrewrite t (by linarith), hrewrite c hc]
  simp only [sub_zero] at hbase
  linarith

/-- **Lemma 3.4 (Part 3)**: if $\underline{i} \in A_{n, k}$ and $i_0, j, l \in \{0, 1, 2\}$ are
distinct, then for any $\delta > 0$,
$\max_{x \in \Delta_{\underline{i}}} \big((2 - x_j)^{-3\delta} + (2 - x_l)^{-3\delta}\big) \le
\left(\frac{k+1}{2k+1}\right)^{3\delta} + \frac{1}{8^\delta}$. -/
theorem numCyl_sum_rpow_le {n k : ℕ} (hk1 : 1 ≤ k) {w : Fin n → Fin 3} (hw : w ∈ numCyl n k)
    {j l : Fin 3} (hj : j ≠ w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩)
    (hl : l ≠ w ⟨0, by obtain ⟨hk, _⟩ := hw; omega⟩) (hjl : j ≠ l)
    {δ : ℝ} (hδ : 0 < δ) {x : Vec3} (hx : x ∈ wordSimplex w) :
    (2 - x j)⁻¹ ^ (3 * δ) + (2 - x l)⁻¹ ^ (3 * δ) ≤
      ((k + 1 : ℝ) / (2 * k + 1)) ^ (3 * δ) + 1 / (8 : ℝ) ^ δ := by
  have hb := numCyl_coord_bounds hk1 hw hx
  dsimp only at hb
  have hx_mem := wordSimplex_subset_stdSimplex3 w hx
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsum_jl : x j + x l ≤ 1 / (k + 1 : ℝ) := by
    have hk0 : 0 < n := by obtain ⟨hk, _⟩ := hw; omega
    generalize hw0 : w ⟨0, hk0⟩ = a
    rw [hw0] at hj hl
    have hsub_all : (∑ r : Fin 3, if r = a then 0 else x r) =
        (∑ r : Fin 3, x r) - x a := by
      simp only [Fin.sum_univ_three]
      fin_cases a <;> simp <;> ring
    have huniv : ∑ r : Fin 3, x r = x a + x j + x l := by
      rw [Fin.sum_univ_three]
      fin_cases a <;> fin_cases j <;> fin_cases l <;> simp at hj hl hjl ⊢ <;> ring
    have hb22 : (∑ r : Fin 3, if r = a then 0 else x r) ≤ 1 / (k + 1 : ℝ) := by
      simpa only [hw0] using hb.2.2
    linarith [hb22]
  have hc1 : 1 / (k + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hmain := rpow_two_sub_sum_le hδ (hx_mem.1 j) (hx_mem.1 l) hsum_jl hc1
  have hfrac : (2 - 1 / (k + 1 : ℝ))⁻¹ = (k + 1 : ℝ) / (2 * k + 1) := by
    have hk1' : (k + 1 : ℝ) ≠ 0 := by linarith
    have hk2' : (2 * k + 1 : ℝ) ≠ 0 := by linarith
    rw [inv_eq_iff_eq_inv, inv_div]
    field_simp [hk1', hk2']
    ring
  have h8 : (2 : ℝ)⁻¹ ^ (3 * δ) = 1 / (8 : ℝ) ^ δ := by
    rw [one_div, ← Real.inv_rpow (by norm_num),
      show (3 * δ : ℝ) = (3 : ℕ) * δ by norm_num, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_num
  rw [hfrac, h8] at hmain
  exact hmain

end Papers.arxiv_2110_07264
