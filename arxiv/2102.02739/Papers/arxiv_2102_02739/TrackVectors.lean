module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02739.DivisorsAndConjOne

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Reduction Map $\phi$ and Track Vectors

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
first part of Section 6 of Niccolò Castronuovo, *On the number of fixed points of the map
$\gamma$* (`arXiv:2102.02739`).

## Main declarations

* `phiMap`, `phiMap_eq_iff_exists_pow_S_G`, `phiMap_iterate_eq_diag_iff`: backward reduction map
  $\phi(n, k)$, its characterization via $S^i G$, and exact $\phi^l(n, k) = (m, m)$ equivalence.
* `trackWord`, `trackWord_injOn`, `trackPoint`, `trackPoint_injOn`,
  `exists_trackVector_of_F_eq_one`, `trackBreadth`, `phiMap_iterate_trackPoint`,
  `phiMap_iterate_trackPoint_ne_diag`: track vectors $(i_0 + 1, \dots, i_l + 1)$, injectivity,
  unique existence for `F n k = 1` (`n ≥ 1`), and exact minimality of breadth $l$.
* `track_a_ones_b_iff`, `track_a_ones_b_iff_col`, `track_ones_a_ones_point`,
  `track_ones_a_ones_point_int`: Theorem 6.1 (Part 1) and Lemma 8 of Cori–Castronuovo.

## Source correspondence

* Section 6:
  * `\phi(n, k)` and `\phi^l`: `phiMap`, `phiMap_eq_iff_exists_pow_S_G`,
    `phiMap_iterate_eq_diag_iff`.
  * Track vector & breadth: `trackWord`, `trackWord_injOn`, `trackPoint`, `trackPoint_injOn`,
    `exists_trackVector_of_F_eq_one`, `trackBreadth`, `phiMap_iterate_trackPoint`,
    `phiMap_iterate_trackPoint_ne_diag`.
  * Theorem 6.1 (Part 1) & Lemma 8: `track_a_ones_b_iff`, `track_a_ones_b_iff_col`,
    `track_ones_a_ones_point`, `track_ones_a_ones_point_int`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-! ### 1. Backward Map $\phi$ and Track Vectors (Section 6) -/

/-- Backward reduction map `\phi(n, k) = (n - k, k % (2 * n - 2 * k + 1))`. -/
def phiMap (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - p.2, p.2 % (2 * p.1 - 2 * p.2 + 1))
theorem phiMap_def (p : ℕ × ℕ) :
    phiMap p = (p.1 - p.2, p.2 % (2 * p.1 - 2 * p.2 + 1)) := rfl
@[simp] theorem phiMap_mk (n k : ℕ) :
    phiMap (n, k) = (n - k, k % (2 * n - 2 * k + 1)) := rfl

/-- For `k ≤ n` and `h ≤ 2 * (n - k)`, `phiMap (n, k) = (x, h)` iff `(n, k) = S^i G (x, h)`
for some `i : ℕ`. -/
theorem phiMap_eq_iff_exists_pow_S_G {n k x h : ℕ} (hkn : k ≤ n) (hh : h ≤ 2 * x) :
    phiMap (n, k) = (x, h) ↔
      ∃ i : ℕ, evalWord (FreeMonoid.of true ^ i * FreeMonoid.of false) ((x : ℤ), (h : ℤ)) =
        ((n : ℤ), (k : ℤ)) := by
  constructor
  · intro hphi
    rw [phiMap_mk, Prod.mk.injEq] at hphi
    rcases hphi with ⟨rfl, rfl⟩
    refine ⟨k / (2 * (n - k) + 1), ?_⟩
    rw [evalWord_of_true_pow_mul_of_false]
    have hdiv : (2 * (n - k) + 1) * (k / (2 * (n - k) + 1)) + k % (2 * (n - k) + 1) = k :=
      Nat.div_add_mod k (2 * (n - k) + 1)
    have hdivZ : ((2 * (n - k) + 1 : ℕ) : ℤ) * ((k / (2 * (n - k) + 1) : ℕ) : ℤ) +
        ((k % (2 * (n - k) + 1) : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast hdiv
    have hnkZ : ((n - k : ℕ) : ℤ) + (k : ℤ) = (n : ℤ) := by
      have : n - k + k = n := by omega
      exact_mod_cast this
    have h2nk : 2 * n - 2 * k = 2 * (n - k) := by omega
    rw [h2nk]; ext <;> dsimp <;> push_cast at hdivZ ⊢ <;> linarith
  · rintro ⟨i, hi⟩
    rw [evalWord_of_true_pow_mul_of_false, Prod.mk.injEq] at hi
    rcases hi with ⟨h1, h2⟩
    have hx_eq : n - k = x := by
      have : ((n - k : ℕ) : ℤ) = (x : ℤ) := by
        have : (n : ℤ) - (k : ℤ) = (x : ℤ) := by
          calc (n : ℤ) - (k : ℤ) =
                ((2 * (i : ℤ) + 1) * (x : ℤ) + (h : ℤ) + (i : ℤ)) -
                  (2 * (i : ℤ) * (x : ℤ) + (h : ℤ) + (i : ℤ)) := by rw [← h1, ← h2]
            _ = (x : ℤ) := by ring
        omega
      exact_mod_cast this
    subst hx_eq
    have hk_eq : k = (2 * (n - k) + 1) * i + h := by
      have : (k : ℤ) = (((2 * (n - k) + 1) * i + h : ℕ) : ℤ) := by
        push_cast
        calc (k : ℤ) = 2 * (i : ℤ) * ((n - k : ℕ) : ℤ) + (h : ℤ) + (i : ℤ) := h2.symm
          _ = (2 * ((n - k : ℕ) : ℤ) + 1) * (i : ℤ) + (h : ℤ) := by ring
      exact_mod_cast this
    rw [phiMap_mk, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    have h2nk : 2 * n - 2 * k = 2 * (n - k) := by omega
    rw [h2nk]; conv_lhs => arg 1; rw [hk_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : h < 2 * (n - k) + 1)]

/-- Word in `FreeMonoid Bool` associated to a track vector `(v₀, v₁, ..., v_l)` with `v_r ≥ 1`,
representing `S^(v_l - 1) G ... S^(v_1 - 1) G S^(v_0 - 1)`. -/
def trackWord : List ℕ → FreeMonoid Bool
  | [] => 1
  | [c] => FreeMonoid.of true ^ (c - 1)
  | c :: rest => trackWord rest * FreeMonoid.of false * FreeMonoid.of true ^ (c - 1)

@[simp] theorem trackWord_nil : trackWord [] = 1 := rfl
@[simp] theorem trackWord_singleton (c : ℕ) : trackWord [c] = FreeMonoid.of true ^ (c - 1) := rfl
theorem trackWord_cons_cons (c d : ℕ) (rest : List ℕ) :
    trackWord (c :: d :: rest) =
      trackWord (d :: rest) * FreeMonoid.of false * FreeMonoid.of true ^ (c - 1) := rfl

theorem trackWord_append {v₁ v₂ : List ℕ} (hv₁ : v₁ ≠ []) (hv₂ : v₂ ≠ []) :
    trackWord (v₁ ++ v₂) = trackWord v₂ * FreeMonoid.of false * trackWord v₁ := by
  induction v₁ with
  | nil => exact absurd rfl hv₁
  | cons c rest ih =>
    cases rest with
    | nil =>
      cases v₂ with
      | nil => exact absurd rfl hv₂
      | cons d r₂ => rfl
    | cons d r₁ =>
      have hne : d :: r₁ ≠ [] := List.cons_ne_nil d r₁
      change trackWord (c :: d :: (r₁ ++ v₂)) = _
      rw [trackWord_cons_cons, ← List.cons_append, ih hne, trackWord_cons_cons]
      simp only [mul_assoc]

private lemma toList_of_true_pow (k : ℕ) :
    (FreeMonoid.of true ^ k).toList = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', FreeMonoid.toList_mul, ih, List.replicate_succ]; rfl

private lemma false_notMem_toList_of_true_pow (k : ℕ) :
    false ∉ (FreeMonoid.of true ^ k).toList := by
  rw [toList_of_true_pow]; simp

/-- Distinct valid track vectors (nonempty lists of positive integers) induce distinct words. -/
theorem trackWord_injOn :
    Set.InjOn trackWord {v : List ℕ | v ≠ [] ∧ ∀ c ∈ v, 1 ≤ c} := by
  intro v₁ hv₁ v₂ hv₂ heq
  induction v₁ generalizing v₂ with
  | nil => exact absurd rfl hv₁.1
  | cons c₁ r₁ ih =>
    cases v₂ with
    | nil => exact absurd rfl hv₂.1
    | cons c₂ r₂ =>
      have hc₁ : 1 ≤ c₁ := hv₁.2 c₁ (List.mem_cons_self ..)
      have hc₂ : 1 ≤ c₂ := hv₂.2 c₂ (List.mem_cons_self ..)
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil =>
          simp only [trackWord_singleton] at heq
          have hlen := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) heq
          simp only [toList_of_true_pow, List.length_replicate] at hlen
          congr 1; omega
        | cons d₂ s₂ =>
          exfalso
          have hmem : false ∈ (trackWord [c₁]).toList := by
            rw [heq, trackWord_cons_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
            simp
          exact false_notMem_toList_of_true_pow (c₁ - 1) hmem
      | cons d₁ s₁ =>
        cases r₂ with
        | nil =>
          exfalso
          have hmem : false ∈ (trackWord [c₂]).toList := by
            rw [← heq, trackWord_cons_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
            simp
          exact false_notMem_toList_of_true_pow (c₂ - 1) hmem
        | cons d₂ s₂ =>
          rw [trackWord_cons_cons, trackWord_cons_cons] at heq
          have hlists := congrArg FreeMonoid.toList heq
          simp only [FreeMonoid.toList_mul, toList_of_true_pow] at hlists
          have hlen_eq : c₁ - 1 = c₂ - 1 := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
              rw [hm, show (c₁ - 1) + m + 1 = (m + 1) + (c₁ - 1) by omega,
                List.replicate_add, ← List.append_assoc] at hlists
              have hrev := congrArg List.reverse (List.append_cancel_right hlists)
              simp [List.replicate_succ'] at hrev
            · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hgt
              rw [hm, show (c₂ - 1) + m + 1 = (m + 1) + (c₂ - 1) by omega,
                List.replicate_add, ← List.append_assoc] at hlists
              have hrev := congrArg List.reverse (List.append_cancel_right hlists)
              simp [List.replicate_succ'] at hrev
          have hc_eq : c₁ = c₂ := by omega
          subst hc_eq
          have hrest_eq : trackWord (d₁ :: s₁) = trackWord (d₂ :: s₂) :=
            FreeMonoid.ext (List.append_cancel_right (List.append_cancel_right hlists))
          have hr_eq := ih ⟨List.cons_ne_nil _ _, fun c hc ↦ hv₁.2 c (List.mem_cons_of_mem _ hc)⟩
            ⟨List.cons_ne_nil _ _, fun c hc ↦ hv₂.2 c (List.mem_cons_of_mem _ hc)⟩ hrest_eq
          exact congrArg (c₁ :: ·) hr_eq

/-- Lattice entry `(n, k)` generated by a track vector `v`. -/
def trackPoint (v : List ℕ) : ℕ × ℕ :=
  ((evalWord (trackWord v) (1, 1)).1.toNat, (evalWord (trackWord v) (1, 1)).2.toNat)
theorem trackPoint_def (v : List ℕ) :
    trackPoint v = ((evalWord (trackWord v) (1, 1)).1.toNat,
      (evalWord (trackWord v) (1, 1)).2.toNat) := rfl

/-- Breadth `l = v.length - 1` of a track vector `v = (i₀ + 1, ..., i_l + 1)`. -/
def trackBreadth (v : List ℕ) : ℕ := v.length - 1
theorem trackBreadth_def (v : List ℕ) : trackBreadth v = v.length - 1 := rfl

theorem evalWord_trackWord_eq_trackPoint (v : List ℕ) :
    evalWord (trackWord v) (1, 1) = (((trackPoint v).1 : ℤ), ((trackPoint v).2 : ℤ)) := by
  obtain ⟨hb, hba⟩ := evalWord_one_one_bounds (trackWord v)
  dsimp [trackPoint]
  ext <;> simp <;> omega

private lemma phiMap_trackPoint_append_singleton (d : ℕ) (s : List ℕ) (c : ℕ) :
    phiMap (trackPoint (d :: (s ++ [c]))) = trackPoint (d :: s) := by
  have hw : evalWord (FreeMonoid.of true ^ (c - 1) * FreeMonoid.of false)
      (((trackPoint (d :: s)).1 : ℤ), ((trackPoint (d :: s)).2 : ℤ)) =
      (((trackPoint (d :: (s ++ [c]))).1 : ℤ),
        ((trackPoint (d :: (s ++ [c]))).2 : ℤ)) := by
    rw [← evalWord_trackWord_eq_trackPoint, ← evalWord_trackWord_eq_trackPoint]
    have happ : d :: (s ++ [c]) = (d :: s) ++ [c] := rfl
    rw [happ, trackWord_append (List.cons_ne_nil d s) (List.cons_ne_nil c []),
      trackWord_singleton]
    simp only [evalWord_mul]
  obtain ⟨hb1, hb2⟩ := evalWord_one_one_bounds (trackWord (d :: s))
  obtain ⟨hc1, hc2⟩ := evalWord_one_one_bounds (trackWord (d :: (s ++ [c])))
  have hle1 : (trackPoint (d :: s)).2 ≤ 2 * (trackPoint (d :: s)).1 := by
    dsimp [trackPoint]; omega
  have hle2 : (trackPoint (d :: (s ++ [c]))).2 ≤ (trackPoint (d :: (s ++ [c]))).1 := by
    dsimp [trackPoint]; omega
  exact (phiMap_eq_iff_exists_pow_S_G hle2 hle1).mpr ⟨c - 1, hw⟩

private lemma phiMap_iterate_trackPoint_prefix (d : ℕ) (s r : List ℕ) :
    (phiMap^[r.length]) (trackPoint (d :: (s ++ r))) = trackPoint (d :: s) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r c ih =>
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
      ← List.append_assoc, phiMap_trackPoint_append_singleton]
    exact ih

/-- Applying `phiMap` `trackBreadth v` times to `trackPoint v` reduces `(n, k)` to the diagonal
entry `(d, d)` where `d ≥ 1` is the initial entry of `v`. -/
theorem phiMap_iterate_trackPoint {d : ℕ} (hd1 : 1 ≤ d) (rest : List ℕ) :
    (phiMap^[rest.length]) (trackPoint (d :: rest)) = (d, d) := by
  have hpref := phiMap_iterate_trackPoint_prefix d [] rest
  rw [List.nil_append] at hpref
  rw [hpref]
  have hw : evalWord (trackWord [d]) (1, 1) = ((d : ℤ), (d : ℤ)) := by
    rw [trackWord_singleton, evalWord_of_true_pow]
    have hd : (1 : ℤ) + ((d - 1 : ℕ) : ℤ) = (d : ℤ) := by omega
    ext <;> dsimp <;> linarith
  dsimp [trackPoint]
  change ((evalWord (trackWord [d]) (1, 1)).1.toNat,
    (evalWord (trackWord [d]) (1, 1)).2.toNat) = (d, d)
  rw [hw]; simp

private lemma trackPoint_snd_lt_fst_of_ne_nil (d : ℕ) {s : List ℕ} (hs : s ≠ []) :
    (trackPoint (d :: s)).2 < (trackPoint (d :: s)).1 := by
  induction s using List.reverseRecOn with
  | nil => exact absurd rfl hs
  | append_singleton s₀ c _ =>
    have happ : d :: (s₀ ++ [c]) = (d :: s₀) ++ [c] := rfl
    have hev : evalWord (trackWord (d :: (s₀ ++ [c]))) (1, 1) =
        evalWord (FreeMonoid.of true ^ (c - 1) * FreeMonoid.of false)
          (evalWord (trackWord (d :: s₀)) (1, 1)) := by
      rw [happ, trackWord_append (List.cons_ne_nil d s₀) (List.cons_ne_nil c []),
        trackWord_singleton, evalWord_mul]
    obtain ⟨hb1, hb2⟩ := evalWord_one_one_bounds (trackWord (d :: s₀))
    have hdiff : ((trackPoint (d :: (s₀ ++ [c]))).1 : ℤ) -
        ((trackPoint (d :: (s₀ ++ [c]))).2 : ℤ) = (evalWord (trackWord (d :: s₀)) (1, 1)).1 := by
      have h1 := congrArg Prod.fst hev
      have h2 := congrArg Prod.snd hev
      rw [evalWord_trackWord_eq_trackPoint] at h1 h2
      rw [evalWord_of_true_pow_mul_of_false] at h1 h2
      dsimp at h1 h2; linarith
    omega

/-- Before `trackBreadth (d :: rest)` steps, `phiMap^[t] (trackPoint (d :: rest))` stays strictly
below the diagonal. -/
theorem phiMap_iterate_trackPoint_ne_diag_of_lt {d : ℕ} (_hd1 : 1 ≤ d) (rest : List ℕ)
    {t : ℕ} (ht : t < rest.length) :
    ((phiMap^[t]) (trackPoint (d :: rest))).2 < ((phiMap^[t]) (trackPoint (d :: rest))).1 := by
  let k := rest.length - t
  have hk1 : 1 ≤ k := by omega
  have ht_eq : t = (rest.drop k).length := by simp [k]; omega
  have hrest : rest = rest.take k ++ rest.drop k := (List.take_append_drop k rest).symm
  have htake_ne : rest.take k ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [k] at hlen; omega
  have hphi_eq : (phiMap^[t]) (trackPoint (d :: rest)) = trackPoint (d :: rest.take k) := by
    rw [ht_eq]
    have hpre := phiMap_iterate_trackPoint_prefix d (rest.take k) (rest.drop k)
    rwa [← hrest] at hpre
  rw [hphi_eq]
  exact trackPoint_snd_lt_fst_of_ne_nil d htake_ne

/-- `trackBreadth (d :: rest)` is the exact minimum number of `phiMap` applications needed to hit
the diagonal: for every `t < rest.length`, `phiMap^[t] (trackPoint (d :: rest)) ≠ (m, m)`. -/
theorem phiMap_iterate_trackPoint_ne_diag {d : ℕ} (hd1 : 1 ≤ d) (rest : List ℕ)
    {t : ℕ} (ht : t < rest.length) (m : ℕ) :
    (phiMap^[t]) (trackPoint (d :: rest)) ≠ (m, m) := by
  intro heq
  have hlt := phiMap_iterate_trackPoint_ne_diag_of_lt hd1 rest ht
  rw [heq] at hlt
  exact Nat.lt_irrefl m hlt

private lemma phiMap_iterate_zero (t : ℕ) : (phiMap^[t]) (0, 0) = (0, 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, phiMap_mk]; simp [ih]

/-- Iterating `phiMap` `l` times reaches `(m, m)` (`1 ≤ m`) iff `(n, k)` has a track vector
`m :: v` of breadth `l` (`v.length = l` with positive entries). -/
theorem phiMap_iterate_eq_diag_iff {n k l m : ℕ} (hm : 1 ≤ m) :
    (phiMap^[l]) (n, k) = (m, m) ↔
      ∃ v : List ℕ, v.length = l ∧ (∀ c ∈ v, 1 ≤ c) ∧ trackPoint (m :: v) = (n, k) := by
  constructor
  · induction l generalizing n k with
    | zero =>
      intro h
      simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨[], rfl, by simp, ?_⟩
      simpa using phiMap_iterate_trackPoint hm []
    | succ l ih =>
      intro h
      rw [Function.iterate_succ_apply] at h
      have hkn : k ≤ n := by
        by_contra hlt
        have hphi0 : phiMap (n, k) = (0, 0) := by
          rw [phiMap_mk, Nat.sub_eq_zero_of_le (by omega),
            show 2 * n - 2 * k + 1 = 1 by omega, Nat.mod_one]
        rw [hphi0, phiMap_iterate_zero, Prod.mk.injEq] at h
        omega
      set x := (phiMap (n, k)).1
      set y := (phiMap (n, k)).2
      have hxy : phiMap (n, k) = (x, y) := rfl
      have hy : y ≤ 2 * x := by
        dsimp [x, y, phiMap]
        have hpos : 0 < 2 * n - 2 * k + 1 := by omega
        have hlt := Nat.mod_lt k hpos
        omega
      obtain ⟨i, hi⟩ := (phiMap_eq_iff_exists_pow_S_G hkn hy).mp hxy
      obtain ⟨v', hv'_len, hv'_pos, hv'_pt⟩ := ih (n := x) (k := y) h
      refine ⟨v' ++ [i + 1], by simp [hv'_len], ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl <;> [exact hv'_pos c hc; omega]
      · obtain ⟨hb, hba⟩ := evalWord_one_one_bounds (trackWord (m :: v'))
        have hv'_eval : evalWord (trackWord (m :: v')) (1, 1) = ((x : ℤ), (y : ℤ)) := by
          have h1 : (trackPoint (m :: v')).1 = x := congrArg Prod.fst hv'_pt
          have h2 : (trackPoint (m :: v')).2 = y := congrArg Prod.snd hv'_pt
          dsimp [trackPoint] at h1 h2; ext <;> dsimp <;> omega
        have hhapp : m :: (v' ++ [i + 1]) = (m :: v') ++ [i + 1] := rfl
        have hword :
            evalWord (trackWord (m :: (v' ++ [i + 1]))) (1, 1) = ((n : ℤ), (k : ℤ)) := by
          rw [hhapp, trackWord_append (List.cons_ne_nil m v') (List.cons_ne_nil (i + 1) []),
            trackWord_singleton, Nat.add_sub_cancel, mul_assoc, evalWord_mul, evalWord_mul,
            hv'_eval, ← evalWord_mul]
          exact hi
        rw [trackPoint_def, hword]; ext <;> simp
  · rintro ⟨v, rfl, _, hpt⟩
    rw [← hpt]; exact phiMap_iterate_trackPoint hm v

/-- Distinct valid track vectors (nonempty lists of positive integers) produce distinct
lattice entries. -/
theorem trackPoint_injOn :
    Set.InjOn trackPoint {v : List ℕ | v ≠ [] ∧ ∀ c ∈ v, 1 ≤ c} := by
  intro v₁ hv₁ v₂ hv₂ heq
  apply trackWord_injOn hv₁ hv₂
  apply evalWord_one_one_injective
  dsimp only
  rw [evalWord_trackWord_eq_trackPoint, evalWord_trackWord_eq_trackPoint, heq]

private lemma freeMonoid_eq_pow_or_pow_mul_false (w : FreeMonoid Bool) :
    (∃ r : ℕ, w = FreeMonoid.of true ^ r) ∨
      ∃ (i : ℕ) (u : FreeMonoid Bool), w = FreeMonoid.of true ^ i * FreeMonoid.of false * u := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact Or.inl ⟨0, rfl⟩
  | of_mul b v ih =>
    cases b
    · exact Or.inr ⟨0, v, by simp⟩
    · rcases ih with ⟨r, rfl⟩ | ⟨i, u, rfl⟩
      · exact Or.inl ⟨r + 1, by rw [pow_succ']⟩
      · exact Or.inr ⟨i + 1, u, by rw [pow_succ', ← mul_assoc, ← mul_assoc]⟩

private lemma exists_trackWord_eq (w : FreeMonoid Bool) :
    ∃ v : List ℕ, v ≠ [] ∧ (∀ c ∈ v, 1 ≤ c) ∧ trackWord v = w := by
  suffices h : ∀ N : ℕ, ∀ u : FreeMonoid Bool, u.toList.length = N →
      ∃ v : List ℕ, v ≠ [] ∧ (∀ c ∈ v, 1 ≤ c) ∧ trackWord v = u from
    h w.toList.length w rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u hlen
    rcases freeMonoid_eq_pow_or_pow_mul_false u with ⟨r, rfl⟩ | ⟨i, u', rfl⟩
    · refine ⟨[r + 1], List.cons_ne_nil _ _, ?_, by simp⟩
      intro c hc; rw [List.mem_singleton] at hc; omega
    · have hulen : u'.toList.length < N := by
        rw [← hlen, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
        simp [List.length_append]
        omega
      obtain ⟨v_u, hv_ne, hv_pos, hv_w⟩ := ih u'.toList.length hulen u' rfl
      refine ⟨v_u ++ [i + 1], List.append_ne_nil_of_right_ne_nil v_u (List.cons_ne_nil _ _), ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl <;> [exact hv_pos c hc; omega]
      · rw [trackWord_append hv_ne (List.cons_ne_nil _ _), trackWord_singleton,
          Nat.add_sub_cancel, hv_w, mul_assoc]

/-- Every positive entry `(n, k)` of `F` with `1 ≤ n` has a unique valid track vector. -/
theorem exists_trackVector_of_F_eq_one {n k : ℕ} (hn : 1 ≤ n) (hF : F n k = 1) :
    ∃! v : List ℕ, (v ≠ [] ∧ ∀ c ∈ v, 1 ≤ c) ∧ trackPoint v = (n, k) := by
  have hk : 1 ≤ k := by
    rcases pos_of_F_pos (by omega : 0 < F n k) with ⟨rfl, _⟩ | ⟨hk1, _⟩ <;> omega
  obtain ⟨w, hw⟩ := (F_pos_iff_mem_orbit (by omega) (by omega)).mp (by omega : 0 < F n k)
  obtain ⟨v, hv_ne, hv_pos, hv_w⟩ := exists_trackWord_eq w
  have hv_pt : trackPoint v = (n, k) := by rw [trackPoint_def, hv_w, hw]; ext <;> simp
  exact ⟨v, ⟨⟨hv_ne, hv_pos⟩, hv_pt⟩,
    fun v' ⟨hv'_valid, hv'_pt⟩ ↦
      trackPoint_injOn hv'_valid ⟨hv_ne, hv_pos⟩ (hv'_pt.trans hv_pt.symm)⟩

/-! ### 2. Track-Vector Characterization of Divisor Entries (Theorem 6.1 & Corollary 6.2) -/

private lemma trackWord_replicate_one (k : ℕ) :
    trackWord (List.replicate (k + 1) 1) = FreeMonoid.of false ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, trackWord_cons_cons, ← List.replicate_succ,
      ih, Nat.sub_self, pow_zero, mul_one, pow_succ]

private lemma trackWord_a_ones_b (a b p : ℕ) :
    trackWord ([a] ++ List.replicate p 1 ++ [b]) =
      FreeMonoid.of true ^ (b - 1) * FreeMonoid.of false ^ (p + 1) *
        FreeMonoid.of true ^ (a - 1) := by
  cases p with
  | zero => simp [trackWord_cons_cons, mul_assoc]
  | succ p =>
    have h1 : [a] ++ List.replicate (p + 1) 1 ≠ [] := List.cons_ne_nil _ _
    have hcons : trackWord ([a] ++ List.replicate (p + 1) 1) =
        FreeMonoid.of false ^ p * FreeMonoid.of false * FreeMonoid.of true ^ (a - 1) := by
      change trackWord (a :: 1 :: List.replicate p 1) = _
      rw [trackWord_cons_cons, ← List.replicate_succ, trackWord_replicate_one p]
    rw [trackWord_append h1 (List.cons_ne_nil _ _), hcons, trackWord_singleton]
    have hp1 : FreeMonoid.of false * FreeMonoid.of false ^ p = FreeMonoid.of false ^ (p + 1) := by
      rw [pow_succ']
    calc FreeMonoid.of true ^ (b - 1) * FreeMonoid.of false *
          (FreeMonoid.of false ^ p * FreeMonoid.of false * FreeMonoid.of true ^ (a - 1))
      _ = FreeMonoid.of true ^ (b - 1) * (FreeMonoid.of false * FreeMonoid.of false ^ p) *
            FreeMonoid.of false * FreeMonoid.of true ^ (a - 1) := by simp only [mul_assoc]
      _ = FreeMonoid.of true ^ (b - 1) * (FreeMonoid.of false ^ (p + 1) *
            FreeMonoid.of false) * FreeMonoid.of true ^ (a - 1) := by
          rw [hp1]; simp only [mul_assoc]
      _ = FreeMonoid.of true ^ (b - 1) * FreeMonoid.of false ^ (p + 2) *
            FreeMonoid.of true ^ (a - 1) := by rw [← pow_succ]

private lemma trackWord_ones_a_ones (p a q : ℕ) :
    trackWord (List.replicate p 1 ++ [a] ++ List.replicate q 1) =
      FreeMonoid.of false ^ q * FreeMonoid.of true ^ (a - 1) * FreeMonoid.of false ^ p := by
  cases p with
  | zero =>
    cases q with
    | zero => simp
    | succ q =>
      change trackWord (a :: 1 :: List.replicate q 1) = _
      rw [trackWord_cons_cons, ← List.replicate_succ, trackWord_replicate_one q,
        pow_zero, mul_one, pow_succ]
  | succ p =>
    cases q with
    | zero =>
      rw [List.replicate_zero, List.append_nil,
        trackWord_append (by simp) (List.cons_ne_nil _ _), trackWord_replicate_one p,
        trackWord_singleton, pow_zero, one_mul, pow_succ']
      simp only [mul_assoc]
    | succ q =>
      rw [trackWord_append (by simp) (by simp),
        trackWord_append (by simp) (List.cons_ne_nil _ _), trackWord_replicate_one p,
        trackWord_replicate_one q, trackWord_singleton]
      have hq : FreeMonoid.of false ^ q * FreeMonoid.of false = FreeMonoid.of false ^ (q + 1) := by
        rw [pow_succ]
      have hp : FreeMonoid.of false * FreeMonoid.of false ^ p = FreeMonoid.of false ^ (p + 1) := by
        rw [pow_succ']
      calc FreeMonoid.of false ^ q * FreeMonoid.of false *
            (FreeMonoid.of true ^ (a - 1) * FreeMonoid.of false * FreeMonoid.of false ^ p)
        _ = (FreeMonoid.of false ^ q * FreeMonoid.of false) * FreeMonoid.of true ^ (a - 1) *
              (FreeMonoid.of false * FreeMonoid.of false ^ p) := by simp only [mul_assoc]
        _ = FreeMonoid.of false ^ (q + 1) * FreeMonoid.of true ^ (a - 1) *
              FreeMonoid.of false ^ (p + 1) := by rw [hq, hp]

private lemma evalWord_of_true_pow_pair (k : ℕ) (p : ℤ × ℤ) :
    evalWord (FreeMonoid.of true ^ k) p =
      ((2 * (k : ℤ) + 1) * p.1 - 2 * (k : ℤ) * p.2 + (k : ℤ),
       2 * (k : ℤ) * p.1 - (2 * (k : ℤ) - 1) * p.2 + (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', evalWord_mul, ih, evalWord_of_true, affS_mk]
    ext <;> dsimp <;> ring

theorem evalWord_track_a_ones_b {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalWord (trackWord ([a] ++ List.replicate p 1 ++ [b])) (1, 1) =
      ((2 * (a : ℤ) * (b - 1 : ℤ) * (p + 1 : ℤ) + (a : ℤ) * (p + 2 : ℤ) + (b - 1 : ℤ)),
       ((a : ℤ) * (2 * (b - 1 : ℤ) * (p + 1 : ℤ) + 1) + (b - 1 : ℤ))) := by
  rw [trackWord_a_ones_b, evalWord_mul, evalWord_mul, evalWord_of_true_pow, evalWord_of_false_pow,
    evalWord_of_true_pow_pair]
  have haZ : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Int.ofNat_sub ha
  have hbZ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb
  ext <;> dsimp <;> push_cast [haZ, hbZ] <;> ring

theorem evalWord_track_ones_a_ones {p a q : ℕ} (ha : 1 ≤ a) :
    evalWord (trackWord (List.replicate p 1 ++ [a] ++ List.replicate q 1)) (1, 1) =
      (((a : ℤ) * (p : ℤ) * (2 * (q : ℤ) + 2) + (a : ℤ) * ((q : ℤ) + 1) -
          (p : ℤ) * (2 * (q : ℤ) + 1)),
       ((a : ℤ) * (2 * (p : ℤ) + 1) - 2 * (p : ℤ))) := by
  rw [trackWord_ones_a_ones, evalWord_mul, evalWord_mul, evalWord_of_false_pow,
    evalWord_of_true_pow_pair, evalWord_of_false_pow]
  have haZ : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Int.ofNat_sub ha
  ext <;> dsimp <;> push_cast [haZ] <;> ring

/-- Theorem 6.1 (Part 1): for `1 ≤ x < n`, the entry `(n, n - x)` satisfies the divisor
condition of Theorem `\label{sdiv}` iff `(n, n - x)` has track vector `(a, (1)^p, b)` for
some `a, b ≥ 1` and `p ≥ 0`. -/
theorem track_a_ones_b_iff {n x : ℕ} (hx1 : 1 ≤ x) (hxn : x < n) :
    (∃ h : ℕ, h ∣ x ∧ (2 * x + 1) ∣ (2 * n - 2 * h + 1)) ↔
      ∃ a b p : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ trackPoint ([a] ++ List.replicate p 1 ++ [b]) = (n, n - x) := by
  constructor
  · rintro ⟨h, ⟨k, rfl⟩, ⟨j, hj⟩⟩
    have hh1 : 1 ≤ h := by rcases h with _ | h <;> [simp at hx1; omega]
    have hk1 : 1 ≤ k := by rcases k with _ | k <;> [simp at hx1; omega]
    have hj_odd : Odd j := by
      rw [Nat.odd_iff]; by_contra hne
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : j % 2 = 0)
      ring_nf at hj; omega
    obtain ⟨j', rfl⟩ := hj_odd
    refine ⟨h, j' + 1, k - 1, hh1, by omega, ?_⟩
    have hev := evalWord_track_a_ones_b (p := k - 1) hh1 (by omega : 1 ≤ j' + 1)
    have hkZ : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk1
    have hhk : h ≤ h * k := by simpa using Nat.mul_le_mul_left h hk1
    have hnZ : 2 * (n : ℤ) + 1 =
        2 * (h : ℤ) + (2 * (j' : ℤ) + 1) * (2 * ((h : ℤ) * (k : ℤ)) + 1) := by
      have hn_nat : 2 * n + 1 = 2 * h + (2 * (h * k) + 1) * (2 * j' + 1) := by omega
      have hnZ' : 2 * (n : ℤ) + 1 =
          2 * (h : ℤ) + (2 * ((h : ℤ) * (k : ℤ)) + 1) * (2 * (j' : ℤ) + 1) := by
        exact_mod_cast hn_nat
      linarith
    have h_eq_n : 2 * (h : ℤ) * ((j' + 1 : ℕ) - 1 : ℤ) * ((k - 1 : ℕ) + 1 : ℤ) +
        (h : ℤ) * ((k - 1 : ℕ) + 2 : ℤ) + ((j' + 1 : ℕ) - 1 : ℤ) = (n : ℤ) := by
      push_cast [hkZ]; linarith
    have h_eq_sub : (h : ℤ) * (2 * ((j' + 1 : ℕ) - 1 : ℤ) * ((k - 1 : ℕ) + 1 : ℤ) + 1) +
        ((j' + 1 : ℕ) - 1 : ℤ) = ((n - h * k : ℕ) : ℤ) := by
      have hsubZ : ((n - h * k : ℕ) : ℤ) = (n : ℤ) - (h : ℤ) * (k : ℤ) := by
        have : n - h * k + h * k = n := by omega
        have : ((n - h * k : ℕ) : ℤ) + ((h * k : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast this
        push_cast at this; linarith
      push_cast [hkZ] at h_eq_n ⊢; linarith
    rw [trackPoint_def, hev, h_eq_n, h_eq_sub]; ext <;> simp
  · rintro ⟨a, b, p, ha, hb, hpt⟩
    have hev := evalWord_track_a_ones_b (p := p) ha hb
    have hbZ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb
    rw [trackPoint_def, hev, Prod.mk.injEq] at hpt
    have hn_nat : n = 2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) := by
      have h1 : ((2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) : ℕ) : ℤ) = (n : ℤ) := by
        have := hpt.1; push_cast [hbZ] at this ⊢; omega
      exact_mod_cast h1.symm
    have hsub_nat : n - x = a * (2 * (b - 1) * (p + 1) + 1) + (b - 1) := by
      have h2 : ((a * (2 * (b - 1) * (p + 1) + 1) + (b - 1) : ℕ) : ℤ) = ((n - x : ℕ) : ℤ) := by
        have := hpt.2; push_cast [hbZ] at this ⊢; omega
      exact_mod_cast h2.symm
    have hx_eq : x = a * (p + 1) := by
      have hnxZ : (n : ℤ) = ((n - x : ℕ) : ℤ) + (x : ℤ) := by
        have : n = (n - x) + x := by omega
        exact_mod_cast this
      rw [hsub_nat, hn_nat] at hnxZ
      push_cast [hbZ] at hnxZ
      have : (x : ℤ) = ((a * (p + 1) : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨a, hx_eq ▸ dvd_mul_right a (p + 1), 2 * b - 1, ?_⟩
    rw [hn_nat, hx_eq]
    have h1 : 2 * (2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1)) - 2 * a + 1 =
        4 * a * (b - 1) * (p + 1) + 2 * a * (p + 1) + 2 * (b - 1) + 1 := by
      have hmul : 2 * (2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1)) =
          4 * a * (b - 1) * (p + 1) + 2 * a * (p + 1) + 2 * a + 2 * (b - 1) := by ring
      rw [hmul]; omega
    have h2 : 2 * b - 1 = 2 * (b - 1) + 1 := by omega
    rw [h1, h2]; ring

/-- Column-coordinate reformulation of Theorem 6.1 (Part 1) for row `n ≥ 1`. -/
theorem track_a_ones_b_iff_col {n k : ℕ} (_hn : 1 ≤ n) :
    (∃ x : ℕ, 1 ≤ x ∧ x < n ∧ k = n - x ∧
      ∃ h : ℕ, h ∣ x ∧ (2 * x + 1) ∣ (2 * n - 2 * h + 1)) ↔
      ∃ a b p : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ trackPoint ([a] ++ List.replicate p 1 ++ [b]) = (n, k) := by
  constructor
  · rintro ⟨x, hx1, hxn, rfl, h, hhx, hdvd⟩
    exact (track_a_ones_b_iff hx1 hxn).mp ⟨h, hhx, hdvd⟩
  · rintro ⟨a, b, p, ha, hb, hpt⟩
    have hev := evalWord_track_a_ones_b (p := p) ha hb
    have hbZ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb
    rw [trackPoint_def, hev, Prod.mk.injEq] at hpt
    have hnn1 : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) +
        (a : ℤ) * ((p : ℤ) + 2) + ((b : ℤ) - 1) := by
      have hb0 : (0 : ℤ) ≤ (b : ℤ) - 1 := by
        have : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
        linarith
      have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
      have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      have hprod : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (by linarith)
      nlinarith
    have hnn2 : (0 : ℤ) ≤ (a : ℤ) * (2 * ((b : ℤ) - 1) * ((p : ℤ) + 1) + 1) +
        ((b : ℤ) - 1) := by
      have hb0 : (0 : ℤ) ≤ (b : ℤ) - 1 := by
        have : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
        linarith
      have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
      have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      have hprod : (0 : ℤ) ≤ 2 * ((b : ℤ) - 1) * ((p : ℤ) + 1) :=
        mul_nonneg (mul_nonneg (by norm_num) hb0) (by linarith)
      nlinarith
    have hn_nat : n = 2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) := by
      have h1 : ((2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) : ℕ) : ℤ) = (n : ℤ) := by
        have hp1 : (((2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) + (a : ℤ) * ((p : ℤ) + 2) +
            ((b : ℤ) - 1)).toNat : ℤ)) = (n : ℤ) := by exact_mod_cast hpt.1
        rw [Int.toNat_of_nonneg hnn1] at hp1
        push_cast [hbZ]
        exact hp1
      exact_mod_cast h1.symm
    have hk_nat : k = a * (2 * (b - 1) * (p + 1) + 1) + (b - 1) := by
      have h2 : ((a * (2 * (b - 1) * (p + 1) + 1) + (b - 1) : ℕ) : ℤ) = (k : ℤ) := by
        have hp2 : (((a : ℤ) * (2 * ((b : ℤ) - 1) * ((p : ℤ) + 1) + 1) +
            ((b : ℤ) - 1)).toNat : ℤ) = (k : ℤ) := by exact_mod_cast hpt.2
        rw [Int.toNat_of_nonneg hnn2] at hp2
        push_cast [hbZ]
        exact hp2
      exact_mod_cast h2.symm
    have hkn : k < n := by
      have hap : 1 ≤ a * (p + 1) := Nat.mul_pos ha (Nat.succ_pos p)
      have hmul : n = k + a * (p + 1) := by rw [hn_nat, hk_nat]; ring
      omega
    have hk1 : 1 ≤ k := by
      have : 1 ≤ a * (2 * (b - 1) * (p + 1) + 1) := Nat.mul_pos ha (Nat.succ_pos _)
      omega
    refine ⟨n - k, by omega, by omega, by omega, ?_⟩
    have hpt' : trackPoint ([a] ++ List.replicate p 1 ++ [b]) = (n, n - (n - k)) := by
      rw [Nat.sub_sub_self (le_of_lt hkn), trackPoint_def, hev, Prod.mk.injEq]
      exact hpt
    exact (track_a_ones_b_iff (by omega) (by omega)).mpr ⟨a, b, p, ha, hb, hpt'⟩

/-- Integer form of the polynomial row formula (Lemma 8 of Cori–Castronuovo). -/
theorem track_ones_a_ones_point_int {p a q : ℕ} (ha : 1 ≤ a) :
    ((trackPoint (List.replicate p 1 ++ [a] ++ List.replicate q 1)).1 : ℤ) =
      (a : ℤ) * (p : ℤ) * (2 * (q : ℤ) + 2) + (a : ℤ) * ((q : ℤ) + 1) -
        (p : ℤ) * (2 * (q : ℤ) + 1) := by
  have hev := evalWord_track_ones_a_ones (p := p) (a := a) (q := q) ha
  have hpt := congrArg Prod.fst
    (evalWord_trackWord_eq_trackPoint (List.replicate p 1 ++ [a] ++ List.replicate q 1))
  rw [hev] at hpt
  exact hpt.symm

/-- Polynomial row formula (Lemma 8 of Cori–Castronuovo) for track vectors `((1)^p, a, (1)^q)`:
for `p, q ≥ 0` and `a ≥ 1`, the first coordinate of `trackPoint ((1)^p, a, (1)^q)` satisfies
`n + p * (2 * q + 1) = a * p * (2 * q + 2) + a * (q + 1)`. -/
theorem track_ones_a_ones_point {p a q : ℕ} (ha : 1 ≤ a) :
    (trackPoint (List.replicate p 1 ++ [a] ++ List.replicate q 1)).1 + p * (2 * q + 1) =
      a * p * (2 * q + 2) + a * (q + 1) := by
  have h := track_ones_a_ones_point_int (p := p) (q := q) ha
  zify; linarith

end Papers.arxiv_2102_02739
