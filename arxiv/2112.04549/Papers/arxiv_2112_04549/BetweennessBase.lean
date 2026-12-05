module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations for Las Vegas Betweenness-to-All-Distances Simulation

Provides the reusable combinatorial, probabilistic, and `Cslib.FreeM` query-batching foundations
for the self-contained proof of Abrahamsen et al. Lemma 16 (`main.tex:755`) in `Betweenness.lean`:

* `askBetweenList`, `filterByBetween`, `filterBetweenLeft`: batched `BetweennessQuery` combinators.
* `avg_split_coord`: finite-tape coordinate-independence averaging identity.
* `chernoff_upper`, `chernoff_lower`, `exp_neg_third_le`, `exp_quarter_le`, `exp_eighth_le`:
  multiplicative Chernoff tail bounds for uniform sampling `Fin t → Fin m`.
* `DownClosed`, `descSet`, `distFromTable`, `distFromTable_eq_dist`,
  `exists_balanced_descendant`: downward-closed shortest-path decomposition and exact DP recovery.
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2112_04549

/-! ### `FreeM` query batching and finite-tape coordinate independence -/

section FreeMBatching

/-- Issue a list of betweenness queries in order and return their Boolean answers. -/
def askBetweenList {V : Type} :
    List (V × V × V) → Cslib.FreeM (BetweennessQuery V) (List Bool)
  | [] => pure []
  | (u, w, v) :: qs => do
    let b ← BetweennessQuery.ask u w v
    let rest ← askBetweenList qs
    pure (b :: rest)

theorem eval_askBetweenList {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) :
    ∀ qs : List (V × V × V),
      (askBetweenList qs).eval oracle = qs.map fun q ↦ oracle (.between q.1 q.2.1 q.2.2)
  | [] => by rfl
  | (u, w, v) :: qs => by
    simp only [askBetweenList, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
      BetweennessQuery.eval_ask, eval_askBetweenList oracle qs, List.map_cons]

theorem countQueries_askBetweenList {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) :
    ∀ qs : List (V × V × V), (askBetweenList qs).countQueries oracle = qs.length
  | [] => by simp [askBetweenList]
  | (u, w, v) :: qs => by
    simp only [askBetweenList, Cslib.FreeM.countQueries_bind, BetweennessQuery.countQueries_ask,
      Cslib.FreeM.countQueries_pure, countQueries_askBetweenList oracle qs, List.length_cons]
    omega

/-- Query `(r, y, x)` for every `x ∈ xs`, returning the sublist of `xs` that answered `true`. -/
def filterByBetween {V : Type} (r y : V) (xs : List V) :
    Cslib.FreeM (BetweennessQuery V) (List V) := do
  let bs ← askBetweenList (xs.map fun x ↦ (r, y, x))
  pure ((xs.zip bs).filterMap fun p ↦ if p.2 then some p.1 else none)

theorem eval_filterByBetween {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) (r y : V) (xs : List V) :
    (filterByBetween r y xs).eval oracle =
      xs.filter fun x ↦ oracle (.between r y x) := by
  simp only [filterByBetween, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, eval_askBetweenList,
    List.map_map]
  exact filterMap_zip_map xs (fun x ↦ oracle (.between r y x)) id

theorem countQueries_filterByBetween {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) (r y : V) (xs : List V) :
    (filterByBetween r y xs).countQueries oracle = xs.length := by
  simp [filterByBetween, countQueries_askBetweenList]

/-- Query `(r, y, p)` for every `y ∈ ys`, returning the sublist of `ys` that answered `true`. -/
def filterBetweenLeft {V : Type} (r p : V) (ys : List V) :
    Cslib.FreeM (BetweennessQuery V) (List V) := do
  let bs ← askBetweenList (ys.map fun y ↦ (r, y, p))
  pure ((ys.zip bs).filterMap fun q ↦ if q.2 then some q.1 else none)

theorem eval_filterBetweenLeft {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) (r p : V) (ys : List V) :
    (filterBetweenLeft r p ys).eval oracle =
      ys.filter fun y ↦ oracle (.between r y p) := by
  simp only [filterBetweenLeft, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, eval_askBetweenList,
    List.map_map]
  exact filterMap_zip_map ys (fun y ↦ oracle (.between r y p)) id

theorem countQueries_filterBetweenLeft {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) (r p : V) (ys : List V) :
    (filterBetweenLeft r p ys).countQueries oracle = ys.length := by
  simp [filterBetweenLeft, countQueries_askBetweenList]

private theorem sum_fiber_eq_of_indep_coord {M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (k : Fin M) (s : α) (f : (Fin M → α) → ℝ)
    (hindep : ∀ ω ω' : Fin M → α, (∀ j ≠ k, ω j = ω' j) → f ω = f ω') :
    (∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s, f ω) * (Fintype.card α : ℝ) =
      ∑ ω : Fin M → α, f ω := by
  have hpart : ∀ s' : α,
      ∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s', f ω =
      ∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s, f ω := by
    intro s'
    refine Finset.sum_bij (fun ω _ ↦ Function.update ω k s) ?_ ?_ ?_ ?_
    · intro ω _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
    · intro ω₁ hω₁ ω₂ hω₂ hEq
      have hk1 : ω₁ k = s' := (Finset.mem_filter.mp hω₁).2
      have hk2 : ω₂ k = s' := (Finset.mem_filter.mp hω₂).2
      funext j
      by_cases hj : j = k
      · rw [hj, hk1, hk2]
      · have := congrFun hEq j
        rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
    · intro ω hω
      refine ⟨Function.update ω k s', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
      · funext j
        by_cases hj : j = k
        · rw [hj, Function.update_self, (Finset.mem_filter.mp hω).2]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · intro ω _
      exact hindep ω (Function.update ω k s) fun j hj ↦ (Function.update_of_ne hj _ _).symm
  have hfib : ∑ ω : Fin M → α, f ω =
      ∑ s' : α, ∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s', f ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin M → α ↦ ω k)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfib]
  simp_rw [hpart]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Averaging decomposition for a function splitting on coordinate `k` whose branches do not depend
on coordinate `k`. -/
theorem avg_split_coord {M : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (k : Fin M) (h : α → ℝ) (g : α → (Fin M → α) → ℝ)
    (hindep : ∀ s : α, ∀ ω ω' : Fin M → α, (∀ j ≠ k, ω j = ω' j) → g s ω = g s ω') :
    (∑ ω : Fin M → α, (h (ω k) + g (ω k) ω)) / (Fintype.card (Fin M → α) : ℝ) =
      (∑ s : α, (h s + (∑ ω : Fin M → α, g s ω) / (Fintype.card (Fin M → α) : ℝ))) /
        (Fintype.card α : ℝ) := by
  classical
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card (Fin M → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfib_card : ∀ s : α,
      ((Finset.univ.filter fun ω : Fin M → α ↦ ω k = s).card : ℝ) * (Fintype.card α : ℝ) =
        (Fintype.card (Fin M → α) : ℝ) := by
    intro s
    have h1 := sum_fiber_eq_of_indep_coord k s (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hfib_sum : ∑ ω : Fin M → α, (h (ω k) + g (ω k) ω) =
      ∑ s : α, ∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s, (h s + g s ω) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin M → α ↦ ω k)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [(Finset.mem_filter.mp hω).2]
  rw [hfib_sum]
  have hterm : ∀ s : α,
      (∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s, (h s + g s ω)) /
          (Fintype.card (Fin M → α) : ℝ) =
      (h s + (∑ ω : Fin M → α, g s ω) / (Fintype.card (Fin M → α) : ℝ)) /
          (Fintype.card α : ℝ) := by
    intro s
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hg := sum_fiber_eq_of_indep_coord k s (g s) (hindep s)
    have hc := hfib_card s
    have hc' : ((Finset.univ.filter fun ω : Fin M → α ↦ ω k = s).card : ℝ) =
        (Fintype.card (Fin M → α) : ℝ) / (Fintype.card α : ℝ) :=
      (eq_div_iff hα_pos.ne').mpr hc
    have hg' : (∑ ω ∈ Finset.univ.filter fun ω : Fin M → α ↦ ω k = s, g s ω) =
        (∑ ω : Fin M → α, g s ω) / (Fintype.card α : ℝ) :=
      (eq_div_iff hα_pos.ne').mpr hg
    rw [hc', hg']
    field_simp [hα_pos.ne', hΩ_pos.ne']
  rw [Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ ↦ hterm s

end FreeMBatching

/-! ### Multiplicative Chernoff bounds for uniform finite sampling -/

section MultiplicativeChernoff

private theorem sum_exp_mul_hits {m t : ℕ} (S : Finset (Fin m)) (lam : ℝ) :
    (∑ w : Fin t → Fin m,
        Real.exp (lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ))) =
      ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp lam) ^ t := by
  have hprod : ∀ w : Fin t → Fin m,
      Real.exp (lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) =
      ∏ j : Fin t, (if w j ∈ S then Real.exp lam else 1) := by
    intro w
    have hcard : ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) =
        ∑ j : Fin t, if w j ∈ S then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum
    (fun (_ : Fin t) (x : Fin m) ↦ if x ∈ S then Real.exp lam else (1 : ℝ))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsplit : ∑ x : Fin m, (if x ∈ S then Real.exp lam else (1 : ℝ)) =
      (∑ _x ∈ S, Real.exp lam) + (∑ _x ∈ Sᶜ, (1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin m ↦ x ∈ S)]
    congr 1
    · have h1 : Finset.univ.filter (fun x : Fin m ↦ x ∈ S) = S := by ext x; simp
      rw [h1]
      exact Finset.sum_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte]
    · have h2 : Finset.univ.filter (fun x : Fin m ↦ x ∉ S) = Sᶜ := by ext x; simp
      rw [h2]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp only [Finset.mem_compl.mp hx, ↓reduceIte]
  rw [hsplit, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))]
  ring

/-- Upper multiplicative Chernoff bound for uniform sampling `Fin t → Fin m`. -/
theorem chernoff_upper {m t : ℕ} (hm : 0 < m) (S : Finset (Fin m))
    {lam q : ℝ} (hlam : 0 < lam) :
    ((Finset.univ.filter fun w : Fin t → Fin m ↦
        q * (t : ℝ) ≤ ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)).card : ℝ) /
      (Fintype.card (Fin t → Fin m) : ℝ) ≤
    Real.exp ((t : ℝ) * (((S.card : ℝ) / (m : ℝ)) * (Real.exp lam - 1) - lam * q)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard_fn : (Fintype.card (Fin t → Fin m) : ℝ) = (m : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  set p : ℝ := (S.card : ℝ) / (m : ℝ)
  have hmgf_le : ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp lam) / (m : ℝ) ≤
      Real.exp (p * (Real.exp lam - 1)) := by
    have heq : ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp lam) / (m : ℝ) =
        1 + p * (Real.exp lam - 1) := by
      dsimp only [p]; field_simp [hm_pos.ne']; ring
    rw [heq]
    linarith [Real.add_one_le_exp (p * (Real.exp lam - 1))]
  have hmarkov :
      ((Finset.univ.filter fun w : Fin t → Fin m ↦
          q * (t : ℝ) ≤ ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)).card : ℝ) *
        Real.exp (lam * (q * (t : ℝ))) ≤
      ∑ w : Fin t → Fin m,
        Real.exp (lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) := by
    calc _ = ∑ _w ∈ Finset.univ.filter (fun w : Fin t → Fin m ↦
              q * (t : ℝ) ≤ ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)),
              Real.exp (lam * (q * (t : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin m ↦
              q * (t : ℝ) ≤ ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)),
              Real.exp (lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) := by
            refine Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 hlam.le
      _ ≤ ∑ w : Fin t → Fin m,
              Real.exp (lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [sum_exp_mul_hits] at hmarkov
  have hdiv : (((m - S.card : ℝ) + (S.card : ℝ) * Real.exp lam) ^ t) / (m : ℝ) ^ t ≤
      Real.exp ((t : ℝ) * (p * (Real.exp lam - 1))) := by
    rw [← div_pow]
    have hbase_nn : 0 ≤ ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp lam) / (m : ℝ) := by
      have hSle : (S.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      have h1 : 0 ≤ (m : ℝ) - (S.card : ℝ) := sub_nonneg.mpr hSle
      have h2 : 0 ≤ (S.card : ℝ) * Real.exp lam := by positivity
      exact div_nonneg (by linarith) hm_pos.le
    calc (((m - S.card : ℝ) + (S.card : ℝ) * Real.exp lam) / (m : ℝ)) ^ t
        ≤ (Real.exp (p * (Real.exp lam - 1))) ^ t := pow_le_pow_left₀ hbase_nn hmgf_le t
      _ = Real.exp ((t : ℝ) * (p * (Real.exp lam - 1))) := (Real.exp_nat_mul _ t).symm
  rw [hcard_fn]
  have h1 : ((Finset.univ.filter fun w : Fin t → Fin m ↦
      q * (t : ℝ) ≤ ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)).card : ℝ) /
      (m : ℝ) ^ t ≤
      Real.exp ((t : ℝ) * (p * (Real.exp lam - 1))) / Real.exp (lam * (q * (t : ℝ))) := by
    rw [le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hm_pos t)]
    exact hmarkov.trans ((div_le_iff₀ (pow_pos hm_pos t)).mp hdiv)
  refine h1.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1; ring

/-- Lower multiplicative Chernoff bound for uniform sampling `Fin t → Fin m`. -/
theorem chernoff_lower {m t : ℕ} (hm : 0 < m) (S : Finset (Fin m))
    {lam q : ℝ} (hlam : 0 < lam) :
    ((Finset.univ.filter fun w : Fin t → Fin m ↦
        ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) ≤ q * (t : ℝ)).card : ℝ) /
      (Fintype.card (Fin t → Fin m) : ℝ) ≤
    Real.exp ((t : ℝ) * (((S.card : ℝ) / (m : ℝ)) * (Real.exp (-lam) - 1) + lam * q)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard_fn : (Fintype.card (Fin t → Fin m) : ℝ) = (m : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  set p : ℝ := (S.card : ℝ) / (m : ℝ)
  have hmgf_le : ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp (-lam)) / (m : ℝ) ≤
      Real.exp (p * (Real.exp (-lam) - 1)) := by
    have heq : ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp (-lam)) / (m : ℝ) =
        1 + p * (Real.exp (-lam) - 1) := by
      dsimp only [p]; field_simp [hm_pos.ne']; ring
    rw [heq]
    linarith [Real.add_one_le_exp (p * (Real.exp (-lam) - 1))]
  have hmarkov :
      ((Finset.univ.filter fun w : Fin t → Fin m ↦
          ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) ≤ q * (t : ℝ)).card : ℝ) *
        Real.exp (-lam * (q * (t : ℝ))) ≤
      ∑ w : Fin t → Fin m,
        Real.exp (-lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) := by
    calc _ = ∑ _w ∈ Finset.univ.filter (fun w : Fin t → Fin m ↦
              ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) ≤ q * (t : ℝ)),
              Real.exp (-lam * (q * (t : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin m ↦
              ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) ≤ q * (t : ℝ)),
              Real.exp (-lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) := by
            refine Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr ?_
            nlinarith [(Finset.mem_filter.mp hw).2]
      _ ≤ ∑ w : Fin t → Fin m,
              Real.exp (-lam * ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [sum_exp_mul_hits] at hmarkov
  have hdiv : (((m - S.card : ℝ) + (S.card : ℝ) * Real.exp (-lam)) ^ t) / (m : ℝ) ^ t ≤
      Real.exp ((t : ℝ) * (p * (Real.exp (-lam) - 1))) := by
    rw [← div_pow]
    have hbase_nn : 0 ≤ ((m - S.card : ℝ) + (S.card : ℝ) * Real.exp (-lam)) / (m : ℝ) := by
      have hSle : (S.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      have h1 : 0 ≤ (m : ℝ) - (S.card : ℝ) := sub_nonneg.mpr hSle
      have h2 : 0 ≤ (S.card : ℝ) * Real.exp (-lam) := by positivity
      exact div_nonneg (by linarith) hm_pos.le
    calc (((m - S.card : ℝ) + (S.card : ℝ) * Real.exp (-lam)) / (m : ℝ)) ^ t
        ≤ (Real.exp (p * (Real.exp (-lam) - 1))) ^ t := pow_le_pow_left₀ hbase_nn hmgf_le t
      _ = Real.exp ((t : ℝ) * (p * (Real.exp (-lam) - 1))) := (Real.exp_nat_mul _ t).symm
  rw [hcard_fn]
  have h1 : ((Finset.univ.filter fun w : Fin t → Fin m ↦
      ((Finset.univ.filter fun j : Fin t ↦ w j ∈ S).card : ℝ) ≤ q * (t : ℝ)).card : ℝ) /
      (m : ℝ) ^ t ≤
      Real.exp ((t : ℝ) * (p * (Real.exp (-lam) - 1))) / Real.exp (-lam * (q * (t : ℝ))) := by
    rw [le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hm_pos t)]
    exact hmarkov.trans ((div_le_iff₀ (pow_pos hm_pos t)).mp hdiv)
  refine h1.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1; ring

theorem exp_neg_third_le : Real.exp (-(1 / 3 : ℝ)) ≤ 74 / 100 := by
  have h := Real.exp_bound (x := -(1 / 3 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

theorem exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 129 / 100 := by
  have h := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

theorem exp_eighth_le : Real.exp (1 / 8 : ℝ) ≤ 1134 / 1000 := by
  have h := Real.exp_bound (x := (1 / 8 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

end MultiplicativeChernoff

/-! ### Downward-closed subproblems, balanced separator, and exact distance DP -/

section DownwardClosedTheory

/-- `U ⊆ Fin n` is downward-closed from `r` in `G` if `r ∈ U` and every vertex on any shortest
`r`-to-`x` path (`x ∈ U`) lies in `U`. -/
def DownClosed {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (U : Finset (Fin n)) : Prop :=
  r ∈ U ∧ ∀ x ∈ U, ∀ y : Fin n, G.dist r y + G.dist y x = G.dist r x → y ∈ U

theorem downClosed_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {U : Finset (Fin n)} :
    DownClosed G r U ↔
      r ∈ U ∧ ∀ x ∈ U, ∀ y : Fin n, G.dist r y + G.dist y x = G.dist r x → y ∈ U := by
  rfl

/-- Descendants of `p` inside `U` relative to root `r`. -/
noncomputable def descSet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (U : Finset (Fin n))
    (p : Fin n) : Finset (Fin n) := by
  classical
  exact U.filter fun x ↦ G.dist r p + G.dist p x = G.dist r x

theorem mem_descSet {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {U : Finset (Fin n)}
    {p x : Fin n} :
    x ∈ descSet G r U p ↔ x ∈ U ∧ G.dist r p + G.dist p x = G.dist r x := by
  classical
  simp [descSet]

theorem dist_eq_zero_iff_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {u v : Fin n} : G.dist u v = 0 ↔ u = v :=
  (hconn u v).dist_eq_zero_iff

theorem dist_triangle_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (u v w : Fin n) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h1 : (G.dist u w : ℕ∞) ≤ (G.dist u v : ℕ∞) + (G.dist v w : ℕ∞) := by
    rw [(hconn u w).coe_dist_eq_edist, (hconn u v).coe_dist_eq_edist,
      (hconn v w).coe_dist_eq_edist]
    exact SimpleGraph.edist_triangle
  exact_mod_cast h1

theorem downClosed_descSet {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) {p : Fin n} (hp : p ∈ U) :
    DownClosed G p (descSet G r U p) := by
  classical
  refine ⟨mem_descSet.mpr ⟨hp, by simp⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxU, hpx⟩ := mem_descSet.mp hx
  have h1 := dist_triangle_of_connected hconn r p y
  have h2 := dist_triangle_of_connected hconn r y x
  have hryx : G.dist r y + G.dist y x = G.dist r x := by omega
  have hrpy : G.dist r p + G.dist p y = G.dist r y := by omega
  exact mem_descSet.mpr ⟨hDC.2 x hxU y hryx, hrpy⟩

theorem downClosed_sdiff_descSet {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) {p : Fin n} (hp : p ≠ r) :
    DownClosed G r (U \ descSet G r U p) := by
  classical
  refine ⟨Finset.mem_sdiff.mpr ⟨hDC.1, ?_⟩, fun x hx y hy ↦ ?_⟩
  · intro hrA
    have h1 := (mem_descSet.mp hrA).2
    rw [SimpleGraph.dist_self] at h1
    exact hp ((dist_eq_zero_iff_of_connected hconn).mp (by omega)).symm
  · obtain ⟨hxU, hxNA⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hDC.2 x hxU y hy, fun hyA ↦ hxNA ?_⟩
    have hpy := (mem_descSet.mp hyA).2
    have h1 := dist_triangle_of_connected hconn p y x
    have h2 := dist_triangle_of_connected hconn r p x
    exact mem_descSet.mpr ⟨hxU, by omega⟩

theorem exists_pred_in_downClosed {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) {x : Fin n} (hx : x ∈ U)
    (hxr : x ≠ r) :
    ∃ y ∈ U, y ≠ x ∧ G.dist r y + 1 = G.dist r x ∧ G.dist r y + G.dist y x = G.dist r x := by
  have hpos : 0 < G.dist r x := Nat.pos_of_ne_zero fun h0 ↦
    hxr ((dist_eq_zero_iff_of_connected hconn).mp h0).symm
  have hed : G.edist r x = (((G.dist r x - 1) + 1 : ℕ) : ℕ∞) := by
    rw [Nat.sub_add_cancel hpos, ← (hconn r x).coe_dist_eq_edist]
  obtain ⟨y, hyx, hry⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
  have hry_nat : G.dist r y = G.dist r x - 1 := by
    have h1 : (G.dist r y : ℕ∞) = ((G.dist r x - 1 : ℕ) : ℕ∞) := by
      rw [(hconn r y).coe_dist_eq_edist, hry]
    exact ENat.natCast_inj.mp h1
  have hyx_nat : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hyx
  have hsum : G.dist r y + G.dist y x = G.dist r x := by omega
  refine ⟨y, hDC.2 x hx y hsum, SimpleGraph.Adj.ne hyx, by omega, hsum⟩

theorem dist_lt_card_of_downClosed {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) :
    ∀ x ∈ U, G.dist r x < U.card := by
  intro x hx
  obtain ⟨p, hp⟩ := (hconn r x).exists_walk_length_eq_dist
  let f : Fin (G.dist r x + 1) → Fin n := fun i ↦ p.getVert i.1
  have hf_dist : ∀ i : Fin (G.dist r x + 1), G.dist r (f i) = i.1 ∧
      G.dist (f i) x = G.dist r x - i.1 := by
    have hle1 : ∀ i : Fin (G.dist r x + 1), G.dist r (f i) ≤ i.1 := by
      rintro ⟨k, hk⟩
      induction k with
      | zero => simp [f]
      | succ k ih =>
        have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
        have htri := dist_triangle_of_connected hconn r (p.getVert k) (p.getVert (k + 1))
        have h1 : G.dist (p.getVert k) (p.getVert (k + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have h2 := ih (by omega)
        dsimp only [f] at h2 ⊢
        omega
    have hle2 : ∀ i : Fin (G.dist r x + 1), G.dist (f i) x ≤ G.dist r x - i.1 := by
      intro ⟨k, hk⟩
      have hdesc : ∀ t : ℕ, t ≤ G.dist r x → G.dist (p.getVert (G.dist r x - t)) x ≤ t := by
        intro t
        induction t with
        | zero => intro _; simp [← hp]
        | succ t ih =>
          intro ht
          have hadj : G.Adj (p.getVert (G.dist r x - (t + 1))) (p.getVert (G.dist r x - t)) := by
            have := p.adj_getVert_succ (i := G.dist r x - (t + 1)) (by omega)
            have heq : G.dist r x - (t + 1) + 1 = G.dist r x - t := by omega
            rwa [heq] at this
          have htri := dist_triangle_of_connected hconn (p.getVert (G.dist r x - (t + 1)))
            (p.getVert (G.dist r x - t)) x
          have h1 : G.dist (p.getVert (G.dist r x - (t + 1))) (p.getVert (G.dist r x - t)) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          have h2 := ih (by omega)
          omega
      have := hdesc (G.dist r x - k) (by omega)
      have heq : G.dist r x - (G.dist r x - k) = k := by omega
      simpa [f, heq] using this
    intro i
    have htri := dist_triangle_of_connected hconn r (f i) x
    have h1 := hle1 i
    have h2 := hle2 i
    have hi : i.1 ≤ G.dist r x := Nat.le_of_lt_succ i.2
    omega
  have hf_mem : ∀ i : Fin (G.dist r x + 1), f i ∈ U := fun i ↦ by
    refine hDC.2 x hx (f i) ?_
    have := hf_dist i
    have hi : i.1 ≤ G.dist r x := Nat.le_of_lt_succ i.2
    omega
  have hf_inj : Function.Injective f := fun i j hEq ↦ by
    apply Fin.ext
    have h1 := (hf_dist i).1
    have h2 := (hf_dist j).1
    rw [hEq] at h1
    omega
  have hle : G.dist r x + 1 ≤ U.card := by
    have hsub : Finset.univ.image f ⊆ U := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hf_mem i
    calc G.dist r x + 1 = Fintype.card (Fin (G.dist r x + 1)) := (Fintype.card_fin _).symm
      _ = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      _ ≤ U.card := Finset.card_le_card hsub
  omega

/-- Exact distance recovery DP from the all-pairs betweenness table on `U`. -/
def distFromTable {n : ℕ} (U : Finset (Fin n)) (prec : Fin n → Fin n → Bool) :
    ℕ → Fin n → ℕ
  | 0, _ => 0
  | k + 1, x => (U.filter fun y ↦ y ≠ x ∧ prec y x = true).sup fun y ↦ distFromTable U prec k y + 1

theorem distFromTable_eq_dist {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) (prec : Fin n → Fin n → Bool)
    (hprec : ∀ y ∈ U, ∀ x ∈ U,
      prec y x = true ↔ G.dist r y + G.dist y x = G.dist r x) :
    ∀ k : ℕ, ∀ x ∈ U, G.dist r x ≤ k → distFromTable U prec k x = G.dist r x := by
  intro k
  induction k with
  | zero =>
    intro x _ hx0
    simp only [distFromTable]; omega
  | succ k ih =>
    intro x hx hxk
    simp only [distFromTable]
    by_cases hxr : x = r
    · subst hxr
      rw [SimpleGraph.dist_self]
      have hemp : U.filter (fun y ↦ y ≠ x ∧ prec y x = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy
        rintro ⟨hne, hpy⟩
        have hsum := (hprec y hy x hx).mp hpy
        rw [SimpleGraph.dist_self] at hsum
        exact hne ((dist_eq_zero_iff_of_connected hconn).mp (by omega)).symm
      rw [hemp, Finset.sup_empty]
      rfl
    · refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun y hy ↦ ?_
        obtain ⟨hyU, hyne, hpy⟩ := Finset.mem_filter.mp hy
        have hsum := (hprec y hyU x hx).mp hpy
        have hyx_pos : 0 < G.dist y x := Nat.pos_of_ne_zero fun h0 ↦
          hyne ((dist_eq_zero_iff_of_connected hconn).mp h0)
        have hyle : G.dist r y ≤ k := by omega
        rw [ih y hyU hyle]
        omega
      · obtain ⟨y, hyU, hyne, hy1, hsum⟩ := exists_pred_in_downClosed hconn hDC hx hxr
        have hy_mem : y ∈ U.filter fun y ↦ y ≠ x ∧ prec y x = true :=
          Finset.mem_filter.mpr ⟨hyU, hyne, (hprec y hyU x hx).mpr hsum⟩
        have hle := Finset.le_sup (f := fun y ↦ distFromTable U prec k y + 1) hy_mem
        rw [ih y hyU (by omega)] at hle
        omega

/-- **Deterministic balanced separator existence**: on any connected graph of max degree `≤ Δ`
and any downward-closed `U` with `U.card > 6 * Δ`, there exists `p* ∈ U` with
`(5 / 12) * |U| / Δ ≤ |A(p*)| ≤ |U| / 2`. -/
theorem exists_balanced_descendant {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) [DecidableRel G.Adj] (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    {r : Fin n} {U : Finset (Fin n)} (hDC : DownClosed G r U) (hbig : 6 * Δ < U.card) :
    ∃ pStar ∈ U,
      (5 / 12 : ℝ) * (U.card : ℝ) / (Δ : ℝ) ≤ ((descSet G r U pStar).card : ℝ) ∧
      ((descSet G r U pStar).card : ℝ) ≤ (1 / 2 : ℝ) * (U.card : ℝ) := by
  classical
  let Big : Finset (Fin n) := U.filter fun v ↦ U.card / 2 < (descSet G r U v).card
  have hr_big : r ∈ Big := by
    refine Finset.mem_filter.mpr ⟨hDC.1, ?_⟩
    have hAr : descSet G r U r = U := by ext x; simp [descSet]
    rw [hAr]; omega
  obtain ⟨w, hw_big, hw_max⟩ := Finset.exists_max_image Big (fun v ↦ G.dist r v) ⟨r, hr_big⟩
  obtain ⟨hwU, hw_gt⟩ := Finset.mem_filter.mp hw_big
  let ChildW : Finset (Fin n) :=
    (G.neighborFinset w).filter fun c ↦ c ∈ U ∧ G.dist r c = G.dist r w + 1
  have hChildW_card : ChildW.card ≤ Δ :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg w)
  have hcover : (descSet G r U w).erase w ⊆ ChildW.biUnion fun c ↦ descSet G r U c := by
    intro x hx
    obtain ⟨hxw, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxU, hwx⟩ := mem_descSet.mp hxA
    have hpos : 0 < G.dist w x := Nat.pos_of_ne_zero fun h0 ↦
      hxw ((dist_eq_zero_iff_of_connected hconn).mp h0).symm
    have hed : G.edist x w = (((G.dist w x - 1) + 1 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.edist_comm, Nat.sub_add_cancel hpos, ← (hconn w x).coe_dist_eq_edist]
    obtain ⟨c, hcw, hxc⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
    have hcx_nat : G.dist c x = G.dist w x - 1 := by
      have h1 : (G.dist c x : ℕ∞) = ((G.dist w x - 1 : ℕ) : ℕ∞) := by
        rw [(hconn c x).coe_dist_eq_edist, SimpleGraph.edist_comm, hxc]
      exact ENat.natCast_inj.mp h1
    have hwc_nat : G.dist w c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcw.symm
    have htri1 := dist_triangle_of_connected hconn r w c
    have htri2 := dist_triangle_of_connected hconn r c x
    have hrc_eq : G.dist r c = G.dist r w + 1 := by omega
    have hrcx_eq : G.dist r c + G.dist c x = G.dist r x := by omega
    have hcU : c ∈ U := hDC.2 x hxU c hrcx_eq
    exact Finset.mem_biUnion.mpr ⟨c,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w c).mpr hcw.symm, hcU, hrc_eq⟩,
      mem_descSet.mpr ⟨hxU, hrcx_eq⟩⟩
  have hne_Aw : ((descSet G r U w).erase w).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hw_mem : w ∈ descSet G r U w := mem_descSet.mpr ⟨hwU, by simp⟩
    have hc := Finset.card_erase_of_mem hw_mem
    rw [hemp, Finset.card_empty] at hc
    omega
  have hChildW_ne : ChildW.Nonempty := by
    obtain ⟨x, hx⟩ := hne_Aw
    obtain ⟨c, hc, _⟩ := Finset.mem_biUnion.mp (hcover hx)
    exact ⟨c, hc⟩
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ :=
    Finset.exists_max_image ChildW (fun c ↦ (descSet G r U c).card) hChildW_ne
  obtain ⟨_, hpStar_U, hpStar_dist⟩ := Finset.mem_filter.mp hpStar_mem
  have hpStar_le_half : (descSet G r U pStar).card ≤ U.card / 2 := by
    by_contra hgt
    push Not at hgt
    have hpStar_big : pStar ∈ Big := Finset.mem_filter.mpr ⟨hpStar_U, hgt⟩
    have hle := hw_max pStar hpStar_big
    omega
  have hpStar_ge_nat : U.card / 2 ≤ Δ * (descSet G r U pStar).card := by
    have hw_mem : w ∈ descSet G r U w := mem_descSet.mpr ⟨hwU, by simp⟩
    calc U.card / 2
        ≤ (descSet G r U w).card - 1 := by omega
      _ = ((descSet G r U w).erase w).card := (Finset.card_erase_of_mem hw_mem).symm
      _ ≤ (ChildW.biUnion fun c ↦ descSet G r U c).card := Finset.card_le_card hcover
      _ ≤ ∑ c ∈ ChildW, (descSet G r U c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ ChildW, (descSet G r U pStar).card := Finset.sum_le_sum hpStar_max
      _ = ChildW.card * (descSet G r U pStar).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * (descSet G r U pStar).card := Nat.mul_le_mul_right _ hChildW_card
  refine ⟨pStar, hpStar_U, ?_, ?_⟩
  · have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    rw [div_le_iff₀ hΔ_pos]
    have h1 : (5 / 12 : ℝ) * (U.card : ℝ) ≤ (U.card / 2 : ℕ) := by
      have hdiv : U.card ≤ 2 * (U.card / 2) + 1 := by omega
      have h6 : (6 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : 6 ≤ U.card)
      have hdivR : (U.card : ℝ) ≤ 2 * ((U.card / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    have h2 : ((U.card / 2 : ℕ) : ℝ) ≤ ((descSet G r U pStar).card : ℝ) * (Δ : ℝ) := by
      rw [mul_comm]; exact_mod_cast hpStar_ge_nat
    exact h1.trans h2
  · have hdiv : 2 * (U.card / 2) ≤ U.card := by omega
    have h1 : ((descSet G r U pStar).card : ℝ) ≤ ((U.card / 2 : ℕ) : ℝ) := by
      exact_mod_cast hpStar_le_half
    have h2 : 2 * ((U.card / 2 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hdiv
    linarith

end DownwardClosedTheory

end Papers.arxiv_2112_04549
