module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Defs
public import Papers.arxiv_2107_05886.HypergraphSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Existence of Sparse Non-Homomorphic Hypergraphs

Formalizes the Chernoff-like tail bound and Lemmas 3–5 (`le:nohomomorphic`, `le:lowdensity`,
`le:largev`, plus the linear-edge-count strengthening for Corollary 2) from Section 4.1–4.2 of
Albert Atserias and Víctor Dalmau, *Promise Constraint Satisfaction and Width* (`arXiv:2107.05886`,
`main.tex:1267–1407`).
-/

public section

namespace Papers.arxiv_2107_05886

/-! ### Elementary Combinatorial and Chernoff-Like Inequalities -/

/-- Upper bound `C(v, r) < (v e / r)^r` for `1 ≤ r ≤ v` (used in Lemma 4, `main.tex:1367`). -/
theorem choose_lt_pow_div {v r : ℕ} (hr : 1 ≤ r) (hrv : r ≤ v) :
    (v.choose r : ℝ) < ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hfact_lt : (r : ℝ) ^ r / (r.factorial : ℝ) < Real.exp (r : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
    have hsplit : ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) =
        (∑ i ∈ Finset.range r, (r : ℝ) ^ i / (i.factorial : ℝ)) +
          (r : ℝ) ^ r / (r.factorial : ℝ) := Finset.sum_range_succ _ r
    have h0 : (0 : ℝ) < ∑ i ∈ Finset.range r, (r : ℝ) ^ i / (i.factorial : ℝ) := by
      have h0mem : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
      calc
        (0 : ℝ) < (r : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) := by norm_num
        _ ≤ ∑ i ∈ Finset.range r, (r : ℝ) ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i ↦ (r : ℝ) ^ i / (i.factorial : ℝ))
              (fun i _ ↦ by positivity) h0mem
    linarith
  have hfact : ((r : ℝ) / Real.exp 1) ^ r < (r.factorial : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    have hfactpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have h1 := (div_lt_iff₀ hfactpos).mp hfact_lt
    linarith
  have hchoose_le : (v.choose r : ℝ) ≤ (v : ℝ) ^ r / (r.factorial : ℝ) := by
    have hnat : v.choose r * r.factorial ≤ v ^ r := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow v r
    have hfactpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [le_div_iff₀ hfactpos]
    exact_mod_cast hnat
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrv)
  have hfactpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hpow_pos : (0 : ℝ) < ((r : ℝ) / Real.exp 1) ^ r := by positivity
  calc
    (v.choose r : ℝ) ≤ (v : ℝ) ^ r / (r.factorial : ℝ) := hchoose_le
    _ < (v : ℝ) ^ r / ((r : ℝ) / Real.exp 1) ^ r := by
        exact div_lt_div_of_pos_left (pow_pos hvpos r) hpow_pos hfact
    _ = ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r := by
        rw [← div_pow]
        congr 1
        field_simp [hrpos.ne', (Real.exp_pos 1).ne']

/-- Non-strict upper bound `C(n, v) ≤ (n e / v)^v` for `1 ≤ v`. -/
theorem choose_le_pow_div {n v : ℕ} (hv : 1 ≤ v) :
    (n.choose v : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (v : ℝ)) ^ v := by
  by_cases hvn : v ≤ n
  · exact (choose_lt_pow_div hv hvn).le
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hvn), Nat.cast_zero]
    positivity

/-- Lower bound `(k / r)^r ≤ C(k, r)` for integers `1 ≤ r ≤ k`. -/
private theorem div_pow_le_choose {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    ((k : ℝ) / (r : ℝ)) ^ r ≤ (k.choose r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hfactpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hprod : ∏ j ∈ Finset.range r, ((k : ℝ) / (r : ℝ)) ≤
      ∏ j ∈ Finset.range r, (((k - j : ℕ) : ℝ) / ((r - j : ℕ) : ℝ)) := by
    have hstep : ∀ s : Finset ℕ, (∀ j ∈ s, j < r) →
        ∏ j ∈ s, ((k : ℝ) / (r : ℝ)) ≤
          ∏ j ∈ s, (((k - j : ℕ) : ℝ) / ((r - j : ℕ) : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hjs ih =>
        intro hall
        rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
        have hjr : j < r := hall j (Finset.mem_insert_self _ _)
        have hrj_pos : (0 : ℝ) < ((r - j : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hjr)
        have hterm : (k : ℝ) / (r : ℝ) ≤ ((k - j : ℕ) : ℝ) / ((r - j : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hrpos hrj_pos]
          have hkj : j ≤ k := le_trans hjr.le hrk
          rw [Nat.cast_sub hkj, Nat.cast_sub hjr.le]
          have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith
        exact mul_le_mul hterm (ih fun a ha ↦ hall a (Finset.mem_insert_of_mem ha))
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    exact hstep (Finset.range r) fun j hj ↦ Finset.mem_range.mp hj
  have hlhs : ∏ _j ∈ Finset.range r, ((k : ℝ) / (r : ℝ)) = ((k : ℝ) / (r : ℝ)) ^ r := by
    rw [Finset.prod_const, Finset.card_range]
  have hrhs : ∏ j ∈ Finset.range r, (((k - j : ℕ) : ℝ) / ((r - j : ℕ) : ℝ)) =
      (k.choose r : ℝ) := by
    rw [Finset.prod_div_distrib]
    have hnum : (∏ j ∈ Finset.range r, ((k - j : ℕ) : ℝ)) = (k.descFactorial r : ℝ) := by
      have hnat : ∏ j ∈ Finset.range r, (k - j) = k.descFactorial r := by
        clear hprod hlhs hr hrk hrpos hfactpos
        induction r with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.mul_comm]
      exact_mod_cast hnat
    have hden : (∏ j ∈ Finset.range r, ((r - j : ℕ) : ℝ)) = (r.factorial : ℝ) := by
      have hnat : ∏ j ∈ Finset.range r, (r - j) = r.factorial := by
        have h := Nat.descFactorial_self r
        rw [← h]
        clear hprod hlhs hnum hrk hr hrpos hfactpos h
        generalize r = m
        suffices ∀ t ≤ m, ∏ j ∈ Finset.range t, (m - j) = m.descFactorial t from this m le_rfl
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.mul_comm]
      exact_mod_cast hnat
    rw [hnum, hden, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp [hfactpos.ne']
  rw [← hlhs, ← hrhs]
  exact hprod

/-- Discrete convexity of `∑_i C(n_i, r)`: for `1 ≤ r`, `1 ≤ q`, and `r * q ≤ n`, any partition
`n₁ + … + n_q = n` satisfies `n^r / (r^r q^{r-1}) ≤ ∑_i C(n_i, r)`. -/
theorem sum_choose_ge_div_pow {r q n : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) (hn : r * q ≤ n)
    (x : Fin q → ℕ) (hsum : ∑ i : Fin q, x i = n) :
    (n : ℝ) ^ r / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) ≤ ∑ i : Fin q, ((x i).choose r : ℝ) := by
  classical
  -- Minimize `∑ i, (x i).choose r` over all `y : Fin q → ℕ` with `∑ i, y i = n`,
  -- breaking ties by minimizing `∑ i, (y i)^2`.
  let S : Finset (Fin q → ℕ) :=
    (Fintype.piFinset fun _ : Fin q ↦ Finset.range (n + 1)).filter fun y ↦ ∑ i, y i = n
  have hxS : x ∈ S := by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i ↦ ?_, hsum⟩
    have hle : x i ≤ ∑ j : Fin q, x j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hSne : S.Nonempty := ⟨x, hxS⟩
  -- Pick `y ∈ S` minimizing `∑ i, (y i)^2` among minimizers of `∑ i, (y i).choose r`.
  let mChoose := S.inf' hSne fun y ↦ ∑ i, (y i).choose r
  let Smin := S.filter fun y ↦ ∑ i, (y i).choose r = mChoose
  have hSmin_ne : Smin.Nonempty := by
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_inf' hSne (fun y ↦ ∑ i, (y i).choose r)
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyeq.symm⟩⟩
  obtain ⟨y, hymin, hysq⟩ := Finset.exists_min_image Smin (fun y ↦ ∑ i, y i * y i) hSmin_ne
  have hyS : y ∈ S := (Finset.mem_filter.mp hymin).1
  have hyChoose : ∑ i, (y i).choose r ≤ ∑ i, (x i).choose r := by
    rw [(Finset.mem_filter.mp hymin).2]
    exact Finset.inf'_le (f := fun y ↦ ∑ i, (y i).choose r) hxS
  have hySum : ∑ i, y i = n := (Finset.mem_filter.mp hyS).2
  -- Show `y` is balanced: `∀ i j, y i ≤ y j + 1`.
  have hbal : ∀ i j : Fin q, y i ≤ y j + 1 := by
    intro i j
    by_contra hgt
    push Not at hgt
    have hij : i ≠ j := by intro h; subst h; omega
    let y' : Fin q → ℕ := Function.update (Function.update y i (y i - 1)) j (y j + 1)
    have hsplit : ∀ (f : ℕ → ℕ),
        ∑ k : Fin q, f (y' k) + f (y i) + f (y j) =
          ∑ k : Fin q, f (y k) + f (y i - 1) + f (y j + 1) := by
      intro f
      have hj_in : j ∈ (Finset.univ : Finset (Fin q)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hsum_y' : ∑ k : Fin q, f (y' k) =
          f (y i - 1) + f (y j + 1) +
            ∑ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j, f (y' k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_in]
        simp only [y', Function.update_self, Function.update_of_ne hij]
        omega
      have hsum_y : ∑ k : Fin q, f (y k) =
          f (y i) + f (y j) +
            ∑ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j, f (y k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_in]
        omega
      have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j, f (y' k) =
          ∑ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j, f (y k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [y', Function.update_of_ne hkj, Function.update_of_ne hki]
      rw [hsum_y', hsum_y, hrest]
      omega
    have hy'Sum : ∑ k : Fin q, y' k = n := by
      have h := hsplit id
      simp only [id_eq] at h
      omega
    have hy'S : y' ∈ S := by
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun k ↦ ?_, hy'Sum⟩
      have hle : y' k ≤ ∑ l : Fin q, y' l :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hch_step : (y i - 1).choose r + (y j + 1).choose r ≤ (y i).choose r + (y j).choose r := by
      have hi1 : y i = (y i - 1) + 1 := by omega
      have hr1 : r = (r - 1) + 1 := by omega
      have hci : (y i).choose r = (y i - 1).choose (r - 1) + (y i - 1).choose r := by
        have h := Nat.choose_succ_succ (y i - 1) (r - 1)
        simpa only [Nat.succ_eq_add_one, ← hi1, ← hr1] using h
      have hcj : (y j + 1).choose r = (y j).choose (r - 1) + (y j).choose r := by
        have h := Nat.choose_succ_succ (y j) (r - 1)
        simpa only [Nat.succ_eq_add_one, ← hr1] using h
      have hmono : (y j).choose (r - 1) ≤ (y i - 1).choose (r - 1) :=
        Nat.choose_le_choose (r - 1) (by omega)
      omega
    have hy'Choose_le : ∑ k : Fin q, (y' k).choose r ≤ ∑ k : Fin q, (y k).choose r := by
      have h := hsplit (fun t ↦ t.choose r)
      omega
    have hy'Min : y' ∈ Smin := by
      refine Finset.mem_filter.mpr ⟨hy'S, ?_⟩
      have hge : mChoose ≤ ∑ k : Fin q, (y' k).choose r :=
        Finset.inf'_le (f := fun z ↦ ∑ k, (z k).choose r) hy'S
      have hle : ∑ k : Fin q, (y' k).choose r ≤ mChoose := by
        rw [← (Finset.mem_filter.mp hymin).2]
        exact hy'Choose_le
      omega
    have hsq_lt : ∑ k : Fin q, y' k * y' k < ∑ k : Fin q, y k * y k := by
      have h := hsplit (fun t ↦ t * t)
      have hpair : (y i - 1) * (y i - 1) + (y j + 1) * (y j + 1) < y i * y i + y j * y j := by
        have h1 : y i ≥ 2 := by omega
        zify [show 1 ≤ y i by omega]
        nlinarith
      omega
    have hsq_ge := hysq y' hy'Min
    omega
  -- Since `y` is balanced and `∑ y_i = n ≥ r * q`, every `y i ≥ r`.
  have hy_ge_r : ∀ i : Fin q, r ≤ y i := by
    intro i
    by_contra hlt
    push Not at hlt
    have hall : ∀ j : Fin q, y j ≤ r := fun j ↦ by
      have := hbal j i
      omega
    have hlt_sum : ∑ j : Fin q, y j < ∑ _j : Fin q, r :=
      Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    rw [hySum] at hlt_sum
    nlinarith
  -- Apply `div_pow_le_choose` pointwise and convexity of `t ↦ t^r` on `[0, ∞)`.
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hconv : ((n : ℝ) / ((r : ℝ) * (q : ℝ))) ^ r ≤
      (1 / (q : ℝ)) * ∑ i : Fin q, ((y i : ℝ) / (r : ℝ)) ^ r := by
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin q)), (0 : ℝ) ≤ 1 / (q : ℝ) := fun _ _ ↦ by
      positivity
    have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin q)), (1 / (q : ℝ)) = 1 := by
      simp [hqpos.ne']
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin q)), (y i : ℝ) / (r : ℝ) ∈ Set.Ici (0 : ℝ) :=
      fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hrpos.le
    have hj := ConvexOn.map_sum_le (convexOn_pow (𝕜 := ℝ) r) hw0 hwsum hmem
    simp only [smul_eq_mul] at hj
    have havg : ∑ i : Fin q, 1 / (q : ℝ) * ((y i : ℝ) / (r : ℝ)) =
        (n : ℝ) / ((r : ℝ) * (q : ℝ)) := by
      have h1 : ∑ i : Fin q, (y i : ℝ) / (r : ℝ) = (n : ℝ) / (r : ℝ) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, hySum]
      rw [← Finset.mul_sum, h1]
      field_simp [hqpos.ne', hrpos.ne']
    rw [havg, ← Finset.mul_sum] at hj
    exact hj
  have hlhs_eq : (n : ℝ) ^ r / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) =
      (q : ℝ) * ((n : ℝ) / ((r : ℝ) * (q : ℝ))) ^ r := by
    rw [div_pow, mul_pow]
    have hqr : (q : ℝ) ^ r = (q : ℝ) ^ (r - 1) * (q : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [hqr]
    field_simp [hrpos.ne', hqpos.ne']
  rw [hlhs_eq]
  calc
    (q : ℝ) * ((n : ℝ) / ((r : ℝ) * (q : ℝ))) ^ r
        ≤ (q : ℝ) * ((1 / (q : ℝ)) * ∑ i : Fin q, ((y i : ℝ) / (r : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left hconv hqpos.le
    _ = ∑ i : Fin q, ((y i : ℝ) / (r : ℝ)) ^ r := by field_simp [hqpos.ne']
    _ ≤ ∑ i : Fin q, ((y i).choose r : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ div_pow_le_choose hr (hy_ge_r i)
    _ ≤ ∑ i : Fin q, ((x i).choose r : ℝ) := by
          exact_mod_cast hyChoose

/-- **Chernoff-like tail bound (`main.tex:1347–1351`)**: For every integer `m ≥ 1`, real
`γ ∈ [0, 1]`, and real `t ∈ (γ, 1]`,
`∑_{i = ⌈tm⌉}^m C(m, i) γ^i (1 - γ)^{m - i} ≤ (e γ / t)^{t m}`. -/
theorem chernoff_like_bound {m : ℕ} (hm : 1 ≤ m) {γ t : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγt : γ < t) (ht1 : t ≤ 1) :
    ∑ i ∈ Finset.Icc ⌈t * (m : ℝ)⌉₊ m, (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i) ≤
      (Real.exp 1 * γ / t) ^ (t * (m : ℝ)) := by
  have htpos : 0 < t := lt_of_le_of_lt hγ0 hγt
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htmpos : 0 < t * (m : ℝ) := mul_pos htpos hmpos
  rcases eq_or_lt_of_le hγ0 with rfl | hγpos
  · -- Case `γ = 0`: every `i ≥ ⌈t m⌉₊ ≥ 1` has `0^i = 0`, and RHS is `0^(t m) = 0`.
    have hceil_pos : 1 ≤ ⌈t * (m : ℝ)⌉₊ := Nat.ceil_pos.mpr htmpos
    have hzero : ∑ i ∈ Finset.Icc ⌈t * (m : ℝ)⌉₊ m,
        (m.choose i : ℝ) * (0 : ℝ) ^ i * (1 - 0) ^ (m - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : 1 ≤ i := le_trans hceil_pos (Finset.mem_Icc.mp hi).1
      rw [zero_pow (by omega), mul_zero, zero_mul]
    rw [hzero, mul_zero, zero_div, Real.zero_rpow htmpos.ne']
  · -- Case `γ > 0`: multiply each term `i ≥ t m` by `(t / γ)^(i - t m) ≥ 1`.
    have hratio_gt : 1 < t / γ := (one_lt_div hγpos).mpr hγt
    have hratio_pos : 0 < t / γ := lt_trans zero_lt_one hratio_gt
    have hterm_le : ∀ i ∈ Finset.Icc ⌈t * (m : ℝ)⌉₊ m,
        (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i) ≤
          (γ / t) ^ (t * (m : ℝ)) * ((m.choose i : ℝ) * t ^ i * (1 - γ) ^ (m - i)) := by
      intro i hi
      have hge : t * (m : ℝ) ≤ (i : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
      have hone_le : (1 : ℝ) ≤ (t / γ) ^ ((i : ℝ) - t * (m : ℝ)) :=
        Real.one_le_rpow hratio_gt.le (sub_nonneg.mpr hge)
      have hpow_eq : (γ / t) ^ (t * (m : ℝ)) * (t ^ i) =
          γ ^ i * (t / γ) ^ ((i : ℝ) - t * (m : ℝ)) := by
        rw [Real.rpow_sub hratio_pos, Real.rpow_natCast, div_pow,
          show (γ / t) ^ (t * (m : ℝ)) = ((t / γ) ^ (t * (m : ℝ)))⁻¹ by
            rw [← Real.inv_rpow hratio_pos.le, inv_div]]
        field_simp [hγpos.ne', htpos.ne', (Real.rpow_pos_of_pos hratio_pos _).ne']
      have hnonneg : 0 ≤ (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i) := by
        have : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
        positivity
      calc
        (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i)
            ≤ (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i) *
                (t / γ) ^ ((i : ℝ) - t * (m : ℝ)) := le_mul_of_one_le_right hnonneg hone_le
        _ = (γ / t) ^ (t * (m : ℝ)) * ((m.choose i : ℝ) * t ^ i * (1 - γ) ^ (m - i)) := by
            have h1 : γ ^ i * (t / γ) ^ ((i : ℝ) - t * (m : ℝ)) =
                (γ / t) ^ (t * (m : ℝ)) * t ^ i := hpow_eq.symm
            calc
              (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i) * (t / γ) ^ ((i : ℝ) - t * (m : ℝ))
                  = (m.choose i : ℝ) * (γ ^ i * (t / γ) ^ ((i : ℝ) - t * (m : ℝ))) *
                      (1 - γ) ^ (m - i) := by ring
              _ = (m.choose i : ℝ) * ((γ / t) ^ (t * (m : ℝ)) * t ^ i) * (1 - γ) ^ (m - i) := by
                    rw [h1]
              _ = (γ / t) ^ (t * (m : ℝ)) * ((m.choose i : ℝ) * t ^ i * (1 - γ) ^ (m - i)) := by
                    ring
    calc
      ∑ i ∈ Finset.Icc ⌈t * (m : ℝ)⌉₊ m, (m.choose i : ℝ) * γ ^ i * (1 - γ) ^ (m - i)
          ≤ ∑ i ∈ Finset.Icc ⌈t * (m : ℝ)⌉₊ m,
              (γ / t) ^ (t * (m : ℝ)) * ((m.choose i : ℝ) * t ^ i * (1 - γ) ^ (m - i)) :=
            Finset.sum_le_sum hterm_le
      _ = (γ / t) ^ (t * (m : ℝ)) *
            ∑ i ∈ Finset.Icc ⌈t * (m : ℝ)⌉₊ m, (m.choose i : ℝ) * t ^ i * (1 - γ) ^ (m - i) := by
            rw [← Finset.mul_sum]
      _ ≤ (γ / t) ^ (t * (m : ℝ)) *
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * t ^ i * (1 - γ) ^ (m - i) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hγ0 htpos.le) _)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ by
              have : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
              positivity
            intro i hi
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
      _ = (γ / t) ^ (t * (m : ℝ)) * (t + (1 - γ)) ^ m := by
            congr 1
            rw [add_pow]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (γ / t) ^ (t * (m : ℝ)) * (1 + t) ^ m := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hγ0 htpos.le) _)
            exact pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ (γ / t) ^ (t * (m : ℝ)) * (Real.exp t) ^ m := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hγ0 htpos.le) _)
            exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
      _ = (Real.exp 1 * γ / t) ^ (t * (m : ℝ)) := by
            rw [← Real.exp_nat_mul, mul_comm (m : ℝ) t,
              show Real.exp (t * (m : ℝ)) = (Real.exp 1) ^ (t * (m : ℝ)) by
                rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]]
            rw [mul_comm, ← Real.mul_rpow (Real.exp_pos 1).le (div_nonneg hγ0 htpos.le)]
            congr 1
            ring

/-! ### Lemma 3 (`le:nohomomorphic`), Lemma 4 (`le:lowdensity`), and Lemma 5 (`le:largev`) -/

/-- **Lemma 3 (`le:nohomomorphic`, `main.tex:1310–1334`)**: Assuming `T` has no reflexive tuple
(Assumption A2), domain size `q = |T| ≥ 2`, `r ≥ 2`, and `1 ≤ d ≤ n^{r-1}`, the probability that
`I(H)` admits a homomorphism to `T` is at most `p₁(r, d, n, q)`. -/
theorem prob_homomorphic_le_p1 {r n : ℕ} {D : Type*} [Fintype D]
    (T : RelStructure (singleRelSig r) D) (hA2 : ¬ T.IsReflexive)
    (hr : 2 ≤ r) (hq : 2 ≤ Fintype.card D) (hn : 1 ≤ n)
    {d : ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ (n : ℝ) ^ (r - 1)) :
    erProb n r (d / (n : ℝ) ^ (r - 1)) {H | HasHom (hypergraphStruct H) T} ≤
      p1 r d n (Fintype.card D) := by
  classical
  set q := Fintype.card D
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  set p0 : ℝ := d / (n : ℝ) ^ (r - 1)
  have hp0_nonneg : 0 ≤ p0 := by positivity
  have hp0_le_one : p0 ≤ 1 := (div_le_one (pow_pos hnpos (r - 1))).mpr hdn
  -- Case 1: `n < r * q`. Then `p₁(r, d, n, q) > 1 ≥ erProb`.
  by_cases hnrq : n < r * q
  · refine (erProb_le_one hp0_nonneg hp0_le_one _).trans ?_
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-((1 : ℝ) / 2)) := by
        linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))]
      rw [Real.exp_neg] at h1
      have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        have hpos := Real.exp_pos ((1 : ℝ) / 2)
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      calc
        (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
    have hlogq : (1 : ℝ) / 2 ≤ Real.log (q : ℝ) :=
      le_trans hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
    have hratio : ((n : ℝ) / (q : ℝ)) ^ (r - 1) / (r : ℝ) ^ r ≤ 1 / 2 := by
      have hlt : (n : ℝ) / (q : ℝ) ≤ (r : ℝ) := by
        rw [div_le_iff₀ hqpos]
        exact_mod_cast hnrq.le
      calc
        ((n : ℝ) / (q : ℝ)) ^ (r - 1) / (r : ℝ) ^ r
            ≤ (r : ℝ) ^ (r - 1) / (r : ℝ) ^ r := by
              gcongr
        _ = 1 / (r : ℝ) := by
              have hrr : (r : ℝ) ^ r = (r : ℝ) ^ (r - 1) * (r : ℝ) := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              rw [hrr]
              field_simp [hrpos.ne']
        _ ≤ 1 / 2 := by
              have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              exact one_div_le_one_div_of_le (by norm_num) hr2
    have hexp_ge : 0 ≤ (n : ℝ) * Real.log (q : ℝ) -
        d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) := by
      have hdn_div : d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) ≤
          (n : ℝ) * (((n : ℝ) / (q : ℝ)) ^ (r - 1) / (r : ℝ) ^ r) := by
        have h1 : d * (n : ℝ) ≤ (n : ℝ) ^ (r - 1) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hdn hnpos.le
        calc
          d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1))
              ≤ (n : ℝ) ^ (r - 1) * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) := by
                gcongr
          _ = (n : ℝ) * (((n : ℝ) / (q : ℝ)) ^ (r - 1) / (r : ℝ) ^ r) := by
                rw [div_pow]
                field_simp [hrpos.ne', hqpos.ne']
      nlinarith
    have hp1_eq : p1 r d n q = Real.exp ((n : ℝ) * Real.log (q : ℝ) -
        d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1))) := by
      rw [p1_eq_pow, mul_pow, show (q : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (q : ℝ)) by
            rw [Real.exp_nat_mul, Real.exp_log hqpos], ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hp1_eq]
    exact Real.one_le_exp hexp_ge
  -- Case 2: `r * q ≤ n`. Union bound over all maps `h : Fin n → D`.
  have hrq_le : r * q ≤ n := Nat.le_of_not_lt hnrq
  have hsub : {H : HypergraphState n r | HasHom (hypergraphStruct H) T} ⊆
      ⋃ h ∈ (Finset.univ : Finset (Fin n → D)),
        {H | ∀ e : EdgeType n r, H e = true → (h ∘ edgeOrderTuple e) ∈ T.rel ()} := by
    rintro H ⟨f⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq]
    exact ⟨f.toFun, fun e he ↦ f.map_rel () (edgeOrderTuple e) ⟨e, he, rfl⟩⟩
  calc
    erProb n r p0 {H | HasHom (hypergraphStruct H) T}
        ≤ erProb n r p0 (⋃ h ∈ (Finset.univ : Finset (Fin n → D)),
            {H | ∀ e : EdgeType n r, H e = true → (h ∘ edgeOrderTuple e) ∈ T.rel ()}) :=
          erProb_mono hp0_nonneg hp0_le_one hsub
    _ ≤ ∑ h : Fin n → D, erProb n r p0
          {H | ∀ e : EdgeType n r, H e = true → (h ∘ edgeOrderTuple e) ∈ T.rel ()} :=
          erProb_biUnion_le hp0_nonneg hp0_le_one Finset.univ _
    _ ≤ ∑ _h : Fin n → D, Real.exp (-d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1))) := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          -- Collect all monochromatic `r`-element subsets under `h`.
          let mono : Finset (EdgeType n r) :=
            Finset.univ.filter fun e ↦ ∃ a : D, ∀ x ∈ e.1, h x = a
          have hsub_mono : {H : HypergraphState n r |
              ∀ e : EdgeType n r, H e = true → (h ∘ edgeOrderTuple e) ∈ T.rel ()} ⊆
              {H | ∀ e ∈ mono, H e = false} := by
            intro H hH e he
            simp only [mono, Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases he with ⟨a, ha⟩
            cases hHe : H e with
            | false => rfl
            | true =>
              exfalso
              apply hA2
              refine ⟨a, fun ⟨⟩ ↦ ?_⟩
              have hmem := hH e hHe
              have hconst : h ∘ edgeOrderTuple e = fun _ ↦ a := by
                ext i
                exact ha (edgeOrderTuple e i) (Finset.orderEmbOfFin_mem e.1 e.2 i)
              rw [hconst] at hmem
              exact hmem
          -- Count `mono.card = ∑ a : D, (fiber a).card.choose r`.
          let fiber (a : D) : Finset (Fin n) := Finset.univ.filter fun x ↦ h x = a
          have hmono_card : mono.card = ∑ a : D, (fiber a).card.choose r := by
            have hbiU : mono = Finset.univ.biUnion (fun a : D ↦
                Finset.univ.filter fun e : EdgeType n r ↦ e.1 ⊆ fiber a) := by
              ext e
              simp only [mono, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
              constructor
              · rintro ⟨a, ha⟩
                exact ⟨a, fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha x hx⟩⟩
              · rintro ⟨a, ha⟩
                exact ⟨a, fun x hx ↦ (Finset.mem_filter.mp (ha hx)).2⟩
            rw [hbiU, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hbij : (Finset.univ.filter fun e : EdgeType n r ↦ e.1 ⊆ fiber a).card =
                  (Finset.powersetCard r (fiber a)).card := by
                refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
                · intro e he
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
                  exact Finset.mem_powersetCard.mpr ⟨he, e.2⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro s hs
                  rw [Finset.mem_powersetCard] at hs
                  exact ⟨⟨s, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, rfl⟩
              rw [hbij, Finset.card_powersetCard]
            · intro a _ b _ hab
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro e hea heb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hea heb
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [e.2]; omega : 0 < e.1.card)
              have hxa := (Finset.mem_filter.mp (hea hx)).2
              have hxb := (Finset.mem_filter.mp (heb hx)).2
              exact hab (hxa.symm.trans hxb)
          have hsum_fib : ∑ i : Fin q, (fiber ((Fintype.equivFin D).symm i)).card = n := by
            rw [Fintype.sum_equiv (Fintype.equivFin D).symm _
              (fun a ↦ (fiber a).card) (fun _ ↦ rfl)]
            have hpart : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fiber := by
              ext x; simp [fiber]
            have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset D)) fiber := by
              intro a _ b _ hab
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hxa hxb
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
              exact hab (hxa.symm.trans hxb)
            have hcard := Finset.card_biUnion (s := (Finset.univ : Finset D)) (t := fiber)
              (fun a ha b hb hab ↦ hdisj ha hb hab)
            rw [← hpart, Finset.card_univ, Fintype.card_fin] at hcard
            exact hcard.symm
          have hN_ge : (n : ℝ) ^ r / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) ≤ (mono.card : ℝ) := by
            have hge := sum_choose_ge_div_pow (by omega) (by omega) hrq_le
              (fun i : Fin q ↦ (fiber ((Fintype.equivFin D).symm i)).card) hsum_fib
            rw [hmono_card, Nat.cast_sum]
            simpa only [← Fintype.sum_equiv (Fintype.equivFin D).symm
              (fun i ↦ (((fiber ((Fintype.equivFin D).symm i)).card).choose r : ℝ))
              (fun a ↦ (((fiber a).card).choose r : ℝ)) (fun _ ↦ rfl)] using hge
          calc
            erProb n r p0 {H | ∀ e : EdgeType n r, H e = true → (h ∘ edgeOrderTuple e) ∈ T.rel ()}
                ≤ erProb n r p0 {H | ∀ e ∈ mono, H e = false} :=
                  erProb_mono hp0_nonneg hp0_le_one hsub_mono
            _ = (1 - p0) ^ mono.card := erProb_all_false p0 mono
            _ ≤ (Real.exp (-p0)) ^ mono.card := by
                  exact pow_le_pow_left₀ (sub_nonneg.mpr hp0_le_one)
                    (by linarith [Real.add_one_le_exp (-p0)]) mono.card
            _ = Real.exp (-(p0 * (mono.card : ℝ))) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1))) := by
                  apply Real.exp_le_exp.mpr
                  have hpN : d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) ≤
                      p0 * (mono.card : ℝ) := by
                    calc
                      d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1))
                          = p0 * ((n : ℝ) ^ r / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1))) := by
                            dsimp only [p0]
                            have hnr : (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) := by
                              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                            rw [hnr]
                            field_simp [hnpos.ne', hrpos.ne', hqpos.ne']
                      _ ≤ p0 * (mono.card : ℝ) := mul_le_mul_of_nonneg_left hN_ge hp0_nonneg
                  rw [neg_mul, neg_div]
                  exact neg_le_neg hpN
    _ = p1 r d n q := by
          rw [p1_eq_pow, mul_pow, ← Real.exp_nat_mul]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, q]
          congr 2
          ring

/-- `(α, β)`-sparsity of a single-relation structure `I` on `Fin n` (`main.tex:1336–1341`):
every substructure `J` of `I` with `1 ≤ |J| ≤ α n` has strictly fewer than `β |J|` tuples. -/
@[expose] def IsSparse {n r : ℕ} (α β : ℝ) (I : RelStructure (singleRelSig r) (Fin n)) : Prop :=
  ∀ (J : Substructure I),
    1 ≤ Nat.card J.dom → (Nat.card J.dom : ℝ) ≤ α * (n : ℝ) →
      (Nat.card (J.rel ()) : ℝ) < β * (Nat.card J.dom : ℝ)

/-- **Lemma 4 (`le:lowdensity`, `main.tex:1353–1384`)**: Under `r ≥ 2`, `β > 0`, `α > 0`,
Condition C3 (`α ≤ (β/d)^{1/(r-1)} (r/e)^{r/(r-1)}`), and Condition C6 (`1 ≤ d ≤ n^{r-1}`), the
probability that `I(H)` is not `(α, β)`-sparse is at most `p₂(r, d, n, α, β)`. -/
theorem prob_not_sparse_le_p2 {r n : ℕ} {d α β : ℝ}
    (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hβ : 0 < β) (hα : 0 < α)
    (hC3 : α ≤ (β / d) ^ (1 / ((r - 1 : ℕ) : ℝ)) *
      ((r : ℝ) / Real.exp 1) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)))
    (hd1 : 1 ≤ d) (hdn : d ≤ (n : ℝ) ^ (r - 1)) :
    erProb n r (d / (n : ℝ) ^ (r - 1)) {H | ¬ IsSparse α β (hypergraphStruct H)} ≤
      p2 r d n α β := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
  set p0 : ℝ := d / (n : ℝ) ^ (r - 1)
  have hp0_nonneg : 0 ≤ p0 := by positivity
  have hp0_le_one : p0 ≤ 1 := (div_le_one (pow_pos hnpos (r - 1))).mpr hdn
  -- If `I(H)` is not `(α, β)`-sparse, some subset `U ⊆ Fin n` with `r ≤ |U| ≤ ⌊α n⌋` spans at
  -- least `⌈β |U|⌉` edges of `H`.
  let edgesIn (U : Finset (Fin n)) : Finset (EdgeType n r) :=
    Finset.univ.filter fun e ↦ e.1 ⊆ U
  have hcard_edgesIn : ∀ U : Finset (Fin n), (edgesIn U).card = U.card.choose r := fun U ↦ by
    have hbij : (edgesIn U).card = (Finset.powersetCard r U).card := by
      refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
      · intro e he
        simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_powersetCard.mpr ⟨he, e.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        exact ⟨⟨s, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard]
  have hbad_sub : {H : HypergraphState n r | ¬ IsSparse α β (hypergraphStruct H)} ⊆
      ⋃ v ∈ Finset.Icc r ⌊α * (n : ℝ)⌋₊,
        ⋃ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
          {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card} := by
    intro H hnot
    simp only [Set.mem_ofPred_eq, IsSparse] at hnot
    push Not at hnot
    rcases hnot with ⟨J, hJ1, hJα, hJbad⟩
    let U : Finset (Fin n) := J.dom.toFinset
    have hUcard : U.card = Nat.card J.dom := by
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]
    have hJrel_le : Nat.card (J.rel ()) ≤ ((edgesIn U).filter fun e ↦ H e = true).card := by
      rw [Nat.card_eq_fintype_card]
      let f : J.rel () → {e : EdgeType n r // e ∈ (edgesIn U).filter fun e ↦ H e = true} :=
        fun t ↦ by
          have htI : t.1 ∈ (hypergraphStruct H).rel () := J.rel_subset () t.2
          rw [mem_hypergraphStruct_rel] at htI
          refine ⟨htI.choose, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, htI.choose_spec.1⟩⟩
          intro x hx
          rw [← edgeOrderTuple_range htI.choose, Finset.mem_image] at hx
          rcases hx with ⟨i, _, rfl⟩
          rw [← htI.choose_spec.2]
          exact Set.mem_toFinset.mpr (J.rel_mem_dom () t.1 t.2 i)
      have hfinj : Function.Injective f := by
        intro t₁ t₂ hEq
        apply Subtype.ext
        have hch := congrArg Subtype.val hEq
        have ht₁ := (J.rel_subset () t₁.2).choose_spec.2
        have ht₂ := (J.rel_subset () t₂.2).choose_spec.2
        rw [ht₁, ht₂]
        exact congrArg edgeOrderTuple hch
      have hle := Fintype.card_le_of_injective f hfinj
      rwa [Fintype.card_coe] at hle
    have hUge_r : r ≤ U.card := by
      have hpos : 0 < Nat.card (J.rel ()) := by
        have hβpos : 0 < β * (Nat.card J.dom : ℝ) := mul_pos hβ (by exact_mod_cast hJ1)
        have : (0 : ℝ) < (Nat.card (J.rel ()) : ℝ) := lt_of_lt_of_le hβpos hJbad
        exact_mod_cast this
      have hne : (edgesIn U).Nonempty := by
        have : 0 < ((edgesIn U).filter fun e ↦ H e = true).card := lt_of_lt_of_le hpos hJrel_le
        obtain ⟨e, he⟩ := Finset.card_pos.mp this
        exact ⟨e, (Finset.mem_filter.mp he).1⟩
      rcases hne with ⟨e, he⟩
      simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [← e.2]
      exact Finset.card_le_card he
    have hUle : U.card ≤ ⌊α * (n : ℝ)⌋₊ := Nat.le_floor (hUcard.symm ▸ hJα)
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq]
    refine ⟨U.card, ⟨hUge_r, hUle⟩, U, rfl, ?_⟩
    have hceil : ⌈β * (U.card : ℝ)⌉₊ ≤ Nat.card (J.rel ()) :=
      Nat.ceil_le.mpr (by rw [hUcard]; exact hJbad)
    exact hceil.trans hJrel_le
  -- Bound each `v ∈ [r, ⌊α n⌋]` term by `p2Term r d n β v`.
  have hC3_pow : α ^ (r - 1) ≤ (β / d) * ((r : ℝ) / Real.exp 1) ^ r := by
    have h1 : α ^ (r - 1) = (α ^ (1 : ℝ)) ^ (r - 1) := by simp
    have hnonneg_rhs : 0 ≤ (β / d) ^ (1 / ((r - 1 : ℕ) : ℝ)) *
        ((r : ℝ) / Real.exp 1) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) := by positivity
    have hpow := Real.rpow_le_rpow hα.le hC3 hr1pos.le
    rw [Real.rpow_natCast] at hpow
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hpow
    have h1r : 1 / ((r - 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) = 1 := one_div_mul_cancel hr1pos.ne'
    have hrr : (r : ℝ) / ((r - 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) = (r : ℝ) :=
      div_mul_cancel₀ _ hr1pos.ne'
    rw [h1r, hrr, Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hv_bound : ∀ v ∈ Finset.Icc r ⌊α * (n : ℝ)⌋₊,
      ∑ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
        erProb n r p0 {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card} ≤
        p2Term r d n β v := by
    intro v hv
    have hvr : r ≤ v := (Finset.mem_Icc.mp hv).1
    have hvα : (v : ℝ) ≤ α * (n : ℝ) :=
      (Nat.le_floor_iff (mul_nonneg hα.le hnpos.le)).mp (Finset.mem_Icc.mp hv).2
    have hv1 : 1 ≤ v := by omega
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    set mv := v.choose r
    have hmv1 : 1 ≤ mv := Nat.choose_pos hvr
    have hmvpos : (0 : ℝ) < (mv : ℝ) := by exact_mod_cast hmv1
    have hmv_lt : (mv : ℝ) < ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r :=
      choose_lt_pow_div (by omega) hvr
    set tv : ℝ := β * (v : ℝ) / (mv : ℝ)
    have htv_gt : p0 < tv := by
      have h1 : β * (v : ℝ) / ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r < tv :=
        div_lt_div_of_pos_left (mul_pos hβ hvpos) hmvpos hmv_lt
      have h2 : p0 ≤ β * (v : ℝ) / ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r := by
        have hstep1 : β * (v : ℝ) / ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r =
            β * ((r : ℝ) / Real.exp 1) ^ r / (v : ℝ) ^ (r - 1) := by
          rw [div_pow, mul_pow, div_pow]
          have hvr_eq : (v : ℝ) ^ r = (v : ℝ) ^ (r - 1) * (v : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hvr_eq]
          field_simp [hvpos.ne', hrpos.ne', (Real.exp_pos 1).ne']
        rw [hstep1]
        have hvpow : (v : ℝ) ^ (r - 1) ≤ (α * (n : ℝ)) ^ (r - 1) :=
          pow_le_pow_left₀ hvpos.le hvα (r - 1)
        have hden_le : d * (v : ℝ) ^ (r - 1) ≤
            (n : ℝ) ^ (r - 1) * (β * ((r : ℝ) / Real.exp 1) ^ r) := by
          calc
            d * (v : ℝ) ^ (r - 1) ≤ d * (α * (n : ℝ)) ^ (r - 1) :=
              mul_le_mul_of_nonneg_left hvpow hdpos.le
            _ = (n : ℝ) ^ (r - 1) * (d * α ^ (r - 1)) := by rw [mul_pow]; ring
            _ ≤ (n : ℝ) ^ (r - 1) * (d * ((β / d) * ((r : ℝ) / Real.exp 1) ^ r)) := by
              gcongr
            _ = (n : ℝ) ^ (r - 1) * (β * ((r : ℝ) / Real.exp 1) ^ r) := by
              field_simp [hdpos.ne']
        dsimp only [p0]
        rw [div_le_div_iff₀ (pow_pos hnpos (r - 1)) (pow_pos hvpos (r - 1))]
        linarith [hden_le]
      exact lt_of_le_of_lt h2 h1
    have hUprob : ∀ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
        erProb n r p0 {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card} ≤
          if tv ≤ 1 then (Real.exp 1 * p0 / tv) ^ (β * (v : ℝ)) else 0 := by
      intro U hU
      have hUcard : U.card = v := (Finset.mem_powersetCard.mp hU).2
      rw [erProb_count_ge p0 (edgesIn U) ⌈β * (v : ℝ)⌉₊, hcard_edgesIn U, hUcard]
      split_ifs with htv1
      · have htm : tv * (mv : ℝ) = β * (v : ℝ) := div_mul_cancel₀ _ hmvpos.ne'
        rw [← htm]
        exact chernoff_like_bound hmv1 hp0_nonneg hp0_le_one htv_gt htv1
      · push Not at htv1
        have hlt : (mv : ℝ) < β * (v : ℝ) := by
          have := (one_lt_div hmvpos).mp htv1
          exact this
        have hceil_gt : mv < ⌈β * (v : ℝ)⌉₊ := Nat.lt_ceil.mpr hlt
        have hemp : Finset.Icc ⌈β * (v : ℝ)⌉₊ mv = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
    calc
      ∑ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
          erProb n r p0 {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card}
          ≤ ∑ _U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
              (if tv ≤ 1 then (Real.exp 1 * p0 / tv) ^ (β * (v : ℝ)) else 0) :=
            Finset.sum_le_sum hUprob
      _ = (n.choose v : ℝ) * (if tv ≤ 1 then (Real.exp 1 * p0 / tv) ^ (β * (v : ℝ)) else 0) := by
            simp [Finset.card_powersetCard]
      _ ≤ p2Term r d n β v := by
            split_ifs with htv1
            · -- Substitute `C(n, v) ≤ (ne/v)^v` and `mv ≤ (ve/r)^r` and simplify to `p2Term`.
              have hnv : (n.choose v : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (v : ℝ)) ^ v :=
                choose_le_pow_div hv1
              have htv_pos : 0 < tv := by positivity
              have hbase : Real.exp 1 * p0 / tv ≤
                  ((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ)) * d *
                    Real.exp ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(r : ℝ)) * β⁻¹ := by
                have hmv_le : (mv : ℝ) ≤ ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r := hmv_lt.le
                have hrewrite : Real.exp 1 * p0 / tv =
                    Real.exp 1 * d * (mv : ℝ) / ((n : ℝ) ^ (r - 1) * β * (v : ℝ)) := by
                  dsimp only [p0, tv]
                  field_simp [hnpos.ne', hmvpos.ne', hβ.ne', hvpos.ne']
                rw [hrewrite]
                calc
                  Real.exp 1 * d * (mv : ℝ) / ((n : ℝ) ^ (r - 1) * β * (v : ℝ))
                      ≤ Real.exp 1 * d * ((v : ℝ) * Real.exp 1 / (r : ℝ)) ^ r /
                          ((n : ℝ) ^ (r - 1) * β * (v : ℝ)) := by gcongr
                  _ = ((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ)) * d *
                        Real.exp ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(r : ℝ)) * β⁻¹ := by
                        rw [Real.rpow_neg (div_nonneg hnpos.le hvpos.le), Real.rpow_natCast,
                          Real.rpow_neg hrpos.le, Real.rpow_natCast, div_pow, mul_pow, div_pow,
                          show (v : ℝ) ^ r = (v : ℝ) ^ (r - 1) * (v : ℝ) by
                            rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                          show Real.exp ((r + 1 : ℕ) : ℝ) = Real.exp 1 * (Real.exp 1) ^ r by
                            rw [Nat.cast_add, Nat.cast_one, Real.exp_add, ← Real.exp_nat_mul,
                              mul_one, mul_comm]]
                        field_simp [hnpos.ne', hvpos.ne', hrpos.ne', hβ.ne']
              have hrpow_le : (Real.exp 1 * p0 / tv) ^ (β * (v : ℝ)) ≤
                  ((((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ)) * d *
                    Real.exp ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(r : ℝ)) * β⁻¹) ^ β) ^ v := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
              calc
                (n.choose v : ℝ) * (Real.exp 1 * p0 / tv) ^ (β * (v : ℝ))
                    ≤ ((n : ℝ) * Real.exp 1 / (v : ℝ)) ^ v *
                        ((((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ)) * d *
                          Real.exp ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(r : ℝ)) * β⁻¹) ^ β) ^ v := by
                      exact mul_le_mul hnv hrpow_le (by positivity) (by positivity)
                _ ≤ p2Term r d n β v := by
                      rw [← mul_pow]
                      refine pow_le_p2Term (by positivity) (le_of_eq ?_)
                      have hsplit : (((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ)) * d *
                            Real.exp ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(r : ℝ)) * β⁻¹) ^ β =
                          ((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) * β) * d ^ β *
                            Real.exp (((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) *
                            β ^ (-β) := by
                        rw [Real.mul_rpow (by positivity) (by positivity),
                          Real.mul_rpow (by positivity) (by positivity),
                          Real.mul_rpow (by positivity) (by positivity),
                          Real.mul_rpow (by positivity) (by positivity),
                          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hrpos.le,
                          Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le,
                          show (Real.exp ((r + 1 : ℕ) : ℝ)) ^ β =
                            Real.exp (((r + 1 : ℕ) : ℝ) * β) by
                            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]]
                      rw [hsplit]
                      have hnv_rpow : (n : ℝ) / (v : ℝ) *
                          ((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) * β) =
                          ((n : ℝ) / (v : ℝ)) ^ (1 - ((r - 1 : ℕ) : ℝ) * β) := by
                        rw [sub_eq_add_neg, Real.rpow_add (div_pos hnpos hvpos), Real.rpow_one,
                          neg_mul]
                      have hexp_mul : Real.exp 1 * Real.exp (((r + 1 : ℕ) : ℝ) * β) =
                          Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) := (Real.exp_add _ _).symm
                      calc
                        (n : ℝ) * Real.exp 1 / (v : ℝ) *
                            (((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) * β) * d ^ β *
                              Real.exp (((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) *
                              β ^ (-β))
                            = ((n : ℝ) / (v : ℝ) *
                                ((n : ℝ) / (v : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) * β)) *
                              d ^ β * (Real.exp 1 * Real.exp (((r + 1 : ℕ) : ℝ) * β)) *
                              (r : ℝ) ^ (-(r : ℝ) * β) * β ^ (-β) := by ring
                        _ = ((n : ℝ) / (v : ℝ)) ^ (1 - ((r - 1 : ℕ) : ℝ) * β) * d ^ β *
                              Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) *
                              β ^ (-β) := by rw [hnv_rpow, hexp_mul]
            · rw [mul_zero]
              exact p2Term_nonneg hdpos.le hβ.le
  calc
    erProb n r p0 {H | ¬ IsSparse α β (hypergraphStruct H)}
        ≤ erProb n r p0 (⋃ v ∈ Finset.Icc r ⌊α * (n : ℝ)⌋₊,
            ⋃ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
              {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card}) :=
          erProb_mono hp0_nonneg hp0_le_one hbad_sub
    _ ≤ ∑ v ∈ Finset.Icc r ⌊α * (n : ℝ)⌋₊,
          erProb n r p0 (⋃ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
            {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card}) :=
          erProb_biUnion_le hp0_nonneg hp0_le_one _ _
    _ ≤ ∑ v ∈ Finset.Icc r ⌊α * (n : ℝ)⌋₊,
          ∑ U ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
            erProb n r p0 {H | ⌈β * (v : ℝ)⌉₊ ≤ ((edgesIn U).filter fun e ↦ H e = true).card} :=
          Finset.sum_le_sum fun v _ ↦ erProb_biUnion_le hp0_nonneg hp0_le_one _ _
    _ ≤ ∑ v ∈ Finset.Icc r ⌊α * (n : ℝ)⌋₊, p2Term r d n β v :=
          Finset.sum_le_sum hv_bound
    _ ≤ p2 r d n α β := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ ↦ p2Term_nonneg hdpos.le hβ.le)
          intro v hv
          simp only [Finset.mem_Icc] at hv ⊢
          exact ⟨by omega, hv.2⟩

/-- Second part of **Lemma 5 (`le:largev`, `main.tex:1390–1407`)**: in an `(α, β)`-sparse structure
satisfying Conditions C2 and C5, every substructure `J` with `m ≤ c` tuples satisfies
`|J| ≥ (r - 1) m / (1 + δ)` (and strictly `>` whenever `m ≥ 1` or `J.dom.Nonempty`). -/
theorem sparse_card_dom_gt {n r : ℕ} {α β δ c : ℝ}
    {I : RelStructure (singleRelSig r) (Fin n)}
    (hsparse : IsSparse α β I)
    (hδ : 0 < δ) (hβpos : 0 < β) (hC2 : β ≤ (1 + δ) / ((r - 1 : ℕ) : ℝ))
    (hC5 : c / (α * β) ≤ (n : ℝ)) (hα : 0 < α)
    (J : Substructure I) (hmc : (Nat.card (J.rel ()) : ℝ) ≤ c) :
    (((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J.dom : ℝ)) ∧
    (1 ≤ Nat.card J.dom →
      ((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) / (1 + δ) < (Nat.card J.dom : ℝ)) := by
  have h1δ : 0 < 1 + δ := by linarith
  have hstrict : 1 ≤ Nat.card J.dom →
      ((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) / (1 + δ) < (Nat.card J.dom : ℝ) := by
    intro hJ1
    by_contra hle
    push Not at hle
    have hv_le_mβ : (Nat.card J.dom : ℝ) ≤ (Nat.card (J.rel ()) : ℝ) / β := by
      have h1 : β * (Nat.card J.dom : ℝ) ≤ (Nat.card (J.rel ()) : ℝ) := by
        have hmul : (Nat.card J.dom : ℝ) * (1 + δ) ≤
            ((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) :=
          (le_div_iff₀ h1δ).mp hle
        have hβr : β * ((r - 1 : ℕ) : ℝ) ≤ 1 + δ := by
          rcases eq_or_ne (r - 1) 0 with h0 | hne
          · rw [h0, Nat.cast_zero, mul_zero]; linarith
          · have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
            exact (le_div_iff₀ hr1pos).mp hC2
        rcases eq_or_ne (r - 1) 0 with h0 | hne
        · rw [h0, Nat.cast_zero, zero_mul] at hmul
          have hJpos : (0 : ℝ) < (Nat.card J.dom : ℝ) := by exact_mod_cast hJ1
          nlinarith
        · have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          have hstep : β * ((r - 1 : ℕ) : ℝ) * (Nat.card J.dom : ℝ) ≤
              ((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) := by
            calc
              β * ((r - 1 : ℕ) : ℝ) * (Nat.card J.dom : ℝ)
                  ≤ (1 + δ) * (Nat.card J.dom : ℝ) :=
                    mul_le_mul_of_nonneg_right hβr (Nat.cast_nonneg _)
              _ ≤ ((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) := by linarith
          nlinarith
      exact (le_div_iff₀ hβpos).mpr (by linarith)
    have hv_le_αn : (Nat.card J.dom : ℝ) ≤ α * (n : ℝ) := by
      calc
        (Nat.card J.dom : ℝ) ≤ (Nat.card (J.rel ()) : ℝ) / β := hv_le_mβ
        _ ≤ c / β := div_le_div_of_nonneg_right hmc hβpos.le
        _ ≤ α * (n : ℝ) := by
            have h1 := (div_le_iff₀ (mul_pos hα hβpos)).mp hC5
            rw [div_le_iff₀ hβpos]
            linarith
    have hlt := hsparse J hJ1 hv_le_αn
    have hge : β * (Nat.card J.dom : ℝ) ≤ (Nat.card (J.rel ()) : ℝ) := by
      have := (le_div_iff₀ hβpos).mp hv_le_mβ
      linarith
    linarith
  refine ⟨?_, hstrict⟩
  rcases Nat.eq_zero_or_pos (Nat.card J.dom) with h0 | hpos
  · rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have hm0 : Nat.card (J.rel ()) = 0 := by
        by_contra hne
        have hposR : 0 < Nat.card (J.rel ()) := Nat.pos_of_ne_zero hne
        rcases (Nat.card_pos_iff.mp hposR).1 with ⟨t, ht⟩
        have hx : t ⟨0, hrpos⟩ ∈ J.dom := J.rel_mem_dom () t ht ⟨0, hrpos⟩
        have hposD : 0 < Nat.card J.dom := Nat.card_pos_iff.mpr ⟨⟨_, hx⟩, Set.toFinite _⟩
        omega
      rw [h0, hm0, Nat.cast_zero, mul_zero, zero_div]
  · exact (hstrict hpos).le

/-- **Lemma 5 (`le:largev`, `main.tex:1386–1407`)**: Under Conditions C2, C3, C5, C6, C7 (plus
`r ≥ 2`, `q ≥ 2`, `δ > 0`, and Assumption A2), there exists an `r`-uniform hypergraph `H` on
`Fin n` whose structure `I = I(H)` is not homomorphic to `T` and is `(α, β)`-sparse (and hence
satisfies the substructure expansion bound for all `m ≤ c`). -/
theorem exists_sparse_nonhomomorphic {r n : ℕ} {D : Type*} [Fintype D]
    (T : RelStructure (singleRelSig r) D) (hA2 : ¬ T.IsReflexive)
    (hr : 2 ≤ r) (hq : 2 ≤ Fintype.card D) (hn : 1 ≤ n)
    {δ β α c d : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hC2 : β ≤ (1 + δ) / ((r - 1 : ℕ) : ℝ))
    (hα : 0 < α)
    (hC3 : α ≤ (β / d) ^ (1 / ((r - 1 : ℕ) : ℝ)) *
      ((r : ℝ) / Real.exp 1) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)))
    (hC5 : c / (α * β) ≤ (n : ℝ))
    (hd1 : 1 ≤ d) (hdn : d ≤ (n : ℝ) ^ (r - 1))
    (hC7 : p1 r d n (Fintype.card D) + p2 r d n α β < 1) :
    ∃ H : HypergraphState n r,
      ¬ HasHom (hypergraphStruct H) T ∧
      IsSparse α β (hypergraphStruct H) ∧
      ∀ (J : Substructure (hypergraphStruct H)),
        (Nat.card (J.rel ()) : ℝ) ≤ c →
          (((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J.dom : ℝ)) ∧
          (1 ≤ Nat.card J.dom →
            ((r - 1 : ℕ) : ℝ) * (Nat.card (J.rel ()) : ℝ) / (1 + δ) < (Nat.card J.dom : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  set p0 : ℝ := d / (n : ℝ) ^ (r - 1)
  have hp0_nonneg : 0 ≤ p0 := by positivity
  have hp0_le_one : p0 ≤ 1 := (div_le_one (pow_pos hnpos (r - 1))).mpr hdn
  let E₁ : Set (HypergraphState n r) := {H | HasHom (hypergraphStruct H) T}
  let E₂ : Set (HypergraphState n r) := {H | ¬ IsSparse α β (hypergraphStruct H)}
  have hprob : erProb n r p0 (E₁ ∪ E₂) < 1 := by
    calc
      erProb n r p0 (E₁ ∪ E₂) ≤ erProb n r p0 E₁ + erProb n r p0 E₂ :=
        erProb_union_le hp0_nonneg hp0_le_one E₁ E₂
      _ ≤ p1 r d n (Fintype.card D) + p2 r d n α β :=
        add_le_add (prob_homomorphic_le_p1 T hA2 hr hq hn hd1 hdn)
          (prob_not_sparse_le_p2 hr hn hβ hα hC3 hd1 hdn)
      _ < 1 := hC7
  have hne : (E₁ ∪ E₂)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, erProb_univ] at hprob
    exact lt_irrefl 1 hprob
  rcases hne with ⟨H, hH⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, E₁, E₂, Set.mem_ofPred_eq, not_not] at hH
  exact ⟨H, hH.1, hH.2, fun J hmc ↦ sparse_card_dom_gt hH.2 hδ hβ hC2 hC5 hα J hmc⟩

/-- Strengthened Lemma 5 with a linear upper bound on the total number of tuples of `I(H)`
(used to connect Section 4 with the BBKO linear-density transfer in Corollary 2 `cor:wnus`). -/
theorem exists_sparse_nonhomomorphic_linearEdges {r n : ℕ} {D : Type*} [Fintype D]
    (T : RelStructure (singleRelSig r) D) (hA2 : ¬ T.IsReflexive)
    (hr : 2 ≤ r) (hq : 2 ≤ Fintype.card D) (hn : 1 ≤ n)
    {β α d : ℝ}
    (hβ : 0 < β) (hα : 0 < α)
    (hC3 : α ≤ (β / d) ^ (1 / ((r - 1 : ℕ) : ℝ)) *
      ((r : ℝ) / Real.exp 1) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)))
    (hd1 : 1 ≤ d) (hdn : d ≤ (n : ℝ) ^ (r - 1))
    (hC7' : p1 r d n (Fintype.card D) + p2 r d n α β + 1 / 4 < 1) :
    ∃ H : HypergraphState n r,
      ¬ HasHom (hypergraphStruct H) T ∧
      IsSparse α β (hypergraphStruct H) ∧
      (Nat.card ((hypergraphStruct H).rel ()) : ℝ) ≤ 4 * d * (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  set p0 : ℝ := d / (n : ℝ) ^ (r - 1)
  have hp0_nonneg : 0 ≤ p0 := by positivity
  have hp0_le_one : p0 ≤ 1 := (div_le_one (pow_pos hnpos (r - 1))).mpr hdn
  let E₁ : Set (HypergraphState n r) := {H | HasHom (hypergraphStruct H) T}
  let E₂ : Set (HypergraphState n r) := {H | ¬ IsSparse α β (hypergraphStruct H)}
  let E₃ : Set (HypergraphState n r) :=
    {H | 4 * d * (n : ℝ) < ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ)}
  have hE3 : erProb n r p0 E₃ ≤ 1 / 4 := by
    have hMpos : 0 < 4 * d * (n : ℝ) := by positivity
    refine (erProb_total_edges_gt_le hp0_nonneg hp0_le_one hMpos).trans ?_
    have hchoose : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
      have hnat : n.choose r ≤ n ^ r := by
        calc
          n.choose r ≤ n.choose r * r.factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
          _ = n.descFactorial r := by rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ n ^ r := Nat.descFactorial_le_pow n r
      exact_mod_cast hnat
    have hnr : (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      (n.choose r : ℝ) * p0 / (4 * d * (n : ℝ))
          ≤ (n : ℝ) ^ r * p0 / (4 * d * (n : ℝ)) := by gcongr
      _ = 1 / 4 := by
          dsimp only [p0]
          rw [hnr]
          field_simp [hnpos.ne', hdpos.ne']
  have hprob : erProb n r p0 ((E₁ ∪ E₂) ∪ E₃) < 1 := by
    have hu1 : erProb n r p0 ((E₁ ∪ E₂) ∪ E₃) ≤ erProb n r p0 (E₁ ∪ E₂) + erProb n r p0 E₃ :=
      erProb_union_le hp0_nonneg hp0_le_one (E₁ ∪ E₂) E₃
    have hu2 : erProb n r p0 (E₁ ∪ E₂) ≤ erProb n r p0 E₁ + erProb n r p0 E₂ :=
      erProb_union_le hp0_nonneg hp0_le_one E₁ E₂
    have hb1 : erProb n r p0 E₁ ≤ p1 r d n (Fintype.card D) :=
      prob_homomorphic_le_p1 T hA2 hr hq hn hd1 hdn
    have hb2 : erProb n r p0 E₂ ≤ p2 r d n α β :=
      prob_not_sparse_le_p2 hr hn hβ hα hC3 hd1 hdn
    linarith
  have hne : ((E₁ ∪ E₂) ∪ E₃)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, erProb_univ] at hprob
    exact lt_irrefl 1 hprob
  rcases hne with ⟨H, hH⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, E₁, E₂, E₃, Set.mem_ofPred_eq, not_not,
    not_lt] at hH
  refine ⟨H, hH.1.1, hH.1.2, ?_⟩
  rw [card_hypergraphStruct_rel H]
  exact hH.2

end Papers.arxiv_2107_05886
