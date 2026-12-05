module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Permutations of counters on
   a table", arXiv:2112.04965, https://arxiv.org/abs/2112.04965. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04965.Game

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Impossibility Results and Move Lower Bound

Impossibility criteria and the general move-count lower bound for the counter-permutation game on a
table, from Sections 2, 3, and 5 of Samuel Korsky's "Permutations of counters on a table"
(`arXiv:2112.04965`).

## Main declarations

- `Papers.arxiv_2112_04965.isHomogeneous_of_forall_rotation_add`: if every table rotation
  followed by adding a fixed move `y` produces a homogeneous configuration over `ZMod q` with
  distinct primes `p ≠ q`, then the original configuration `x` is already homogeneous.
- `Papers.arxiv_2112_04965.lemma_2_1`: impossibility of the rotating-table game when `(n, m) =
  (p, q)` for distinct primes `p ≠ q`.
- `Papers.arxiv_2112_04965.lemma_3_1`: reduction of impossibility from `(a, b)` to `(a * k, b)`
  for positive `a`, `k`.
- `Papers.arxiv_2112_04965.lemma_3_2`: reduction of impossibility from `(a, b)` to `(a, b * k)`.
- `Papers.arxiv_2112_04965.corollary_3_3`: necessary prime-power condition on winnable rotating
  tables: `n = 1`, `m = 1`, or `n = p ^ a` and `m = p ^ b` for a common prime `p`.
- `Papers.arxiv_2112_04965.theorem_5_1_lower_bound`: any winning move sequence for an
  `(S, m)`-game with `1 ∈ S` and `0 < m` has length at least `m ^ n - 1`.

## Source correspondence

- Section 2 (`main.tex`): `isHomogeneous_of_forall_rotation_add` and `lemma_2_1`.
- Section 3 (`main.tex`): `lemma_3_1`, `lemma_3_2`, and `corollary_3_3`.
- Section 5 (`main.tex`): `theorem_5_1_lower_bound` (Theorem 5.1 lower bound).
-/

@[expose] public section

namespace Papers.arxiv_2112_04965

section PrimeImpossibility

/-- If every table rotation of `x : Fin p → ZMod q` shifted by a fixed move `y` yields a
homogeneous configuration, where `p` and `q` are distinct primes, then `x` is already
homogeneous. -/
theorem isHomogeneous_of_forall_rotation_add {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) {x y : Fin p → ZMod q}
    (h : ∀ s ∈ rotationSet p, IsHomogeneous (permAct s x + y)) : IsHomogeneous x := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have h1 : IsHomogeneous (permAct 1 x + y) := h 1 (one_mem_rotationSet p)
  have hrot : IsHomogeneous (permAct (rotateStep p)⁻¹ x + y) := by
    have hmem : ((rotateStep p) ^ 1)⁻¹ ∈ rotationSet p :=
      inv_rotateStep_pow_mem_rotationSet p 1
    rw [pow_one] at hmem
    exact h _ hmem
  have hstep : ∀ i : Fin p,
      x (rotateStep p i) - x ((rotateStep p ^ 2) i) = x i - x (rotateStep p i) := by
    intro i
    have e1 := h1 i (rotateStep p i)
    have e2 := hrot i (rotateStep p i)
    simp only [Pi.add_apply, permAct_one, permAct_inv_apply] at e1 e2
    have e3 : x i - x (rotateStep p i) = y (rotateStep p i) - y i :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [e1, add_comm])
    have e4 : x (rotateStep p i) - x (rotateStep p (rotateStep p i)) = y (rotateStep p i) - y i :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [e2, add_comm])
    have hsq : (rotateStep p ^ 2) i = rotateStep p (rotateStep p i) := by
      rw [sq, Equiv.Perm.mul_apply]
    rw [hsq, e4, ← e3]
  let i0 : Fin p := ⟨0, hp.pos⟩
  have hdiff : ∀ k : ℕ,
      x ((rotateStep p ^ k) i0) - x ((rotateStep p ^ (k + 1)) i0) = x i0 - x (rotateStep p i0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : (rotateStep p ^ (k + 1)) i0 = rotateStep p ((rotateStep p ^ k) i0) := by
        rw [show k + 1 = 1 + k by omega, pow_add, pow_one, Equiv.Perm.mul_apply]
      have hk2 : (rotateStep p ^ (k + 1 + 1)) i0 =
          (rotateStep p ^ 2) ((rotateStep p ^ k) i0) := by
        rw [show k + 1 + 1 = 2 + k by omega, pow_add, Equiv.Perm.mul_apply]
      rw [hk1, hk2, hstep ((rotateStep p ^ k) i0), ← hk1, ih]
  have hsum : (∑ k ∈ Finset.range p,
      (x ((rotateStep p ^ k) i0) - x ((rotateStep p ^ (k + 1)) i0))) = 0 := by
    rw [Finset.sum_range_sub' (fun k ↦ x ((rotateStep p ^ k) i0)) p]
    rw [pow_zero, Equiv.Perm.one_apply, rotateStep_pow_eq_one hp.pos, Equiv.Perm.one_apply,
      sub_self]
  have hconst : (∑ k ∈ Finset.range p,
      (x ((rotateStep p ^ k) i0) - x ((rotateStep p ^ (k + 1)) i0))) =
      (p : ZMod q) * (x i0 - x (rotateStep p i0)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hdiff k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmul : (p : ZMod q) * (x i0 - x (rotateStep p i0)) = 0 := by
    rw [← hconst, hsum]
  have hp_ne : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqp
    · exact hq.ne_one hq1
    · exact hpq hqp.symm
  have h0 : x i0 - x (rotateStep p i0) = 0 := (mul_eq_zero.mp hmul).resolve_left hp_ne
  have hpow : ∀ k : ℕ, x ((rotateStep p ^ k) i0) = x i0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hdiff k
      rw [h0, sub_eq_zero] at hk
      exact hk.symm.trans ih
  have hx_eq : ∀ i : Fin p, x i = x i0 := by
    intro i
    have hi : (rotateStep p ^ i.1) i0 = i := by
      apply Fin.ext
      rw [rotateStep_pow_apply hp.pos]
      simpa [i0] using Nat.mod_eq_of_lt i.2
    rw [← hi]
    exact hpow i.1
  intro i j
  exact (hx_eq i).trans (hx_eq j).symm

private lemma exists_rotation_not_winsFrom_of_not_isHomogeneous {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    ∀ (rest : List (Fin p → ZMod q)) (w : Fin p → ZMod q),
      ¬ IsHomogeneous w → ∃ s ∈ rotationSet p, ¬ WinsFrom (rotationSet p) (permAct s w) rest
  | [], w, hw => by
    refine ⟨1, one_mem_rotationSet p, fun hwin ↦ hw ?_⟩
    rw [winsFrom_nil, permAct_one] at hwin
    subst hwin
    exact isHomogeneous_zero
  | y :: rest', w, hw => by
    have hnot : ¬ ∀ s ∈ rotationSet p, IsHomogeneous (permAct s w + y) :=
      fun hall ↦ hw (isHomogeneous_of_forall_rotation_add hp hq hpq hall)
    push Not at hnot
    rcases hnot with ⟨s, hs, hns⟩
    obtain ⟨s', hs', hnowin⟩ :=
      exists_rotation_not_winsFrom_of_not_isHomogeneous hp hq hpq rest' (permAct s w + y) hns
    refine ⟨s, hs, fun hwin ↦ ?_⟩
    rw [winsFrom_cons] at hwin
    rcases hwin with hzero | hrest
    · rw [permAct_eq_zero_iff] at hzero
      subst hzero
      exact hw isHomogeneous_zero
    · exact hnowin (hrest s' hs')

/-- For distinct primes `p` and `q`, the player cannot win the rotating-table game with `p`
counters modulo `q`. -/
theorem lemma_2_1 {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    ¬ CanWinRotating p q := by
  rintro ⟨moves, hmoves⟩
  have : Fact (Nat.Prime q) := ⟨hq⟩
  let u0 : Fin p → ZMod q := fun i ↦ if i.1 = 0 then 1 else 0
  have hu0_nh : ¬ IsHomogeneous u0 := by
    intro h
    have heq := h ⟨0, hp.pos⟩ ⟨1, hp.two_le⟩
    simp [u0] at heq
  cases moves with
  | nil =>
    have h0 : u0 = 0 := (winsFrom_nil _ u0).mp (hmoves u0)
    have h0' := congrFun h0 ⟨0, hp.pos⟩
    simp [u0] at h0'
  | cons y rest =>
    let u1 : Fin p → ZMod q := fun i ↦ if i.1 = 1 then 1 else 0
    have hu1_nh : ¬ IsHomogeneous u1 := by
      intro h
      have heq := h ⟨1, hp.two_le⟩ ⟨0, hp.pos⟩
      simp [u1] at heq
    by_cases h0 : u0 - y = 0
    · have hx : u1 - y ≠ 0 := by
        intro h1
        have h01 : u0 = u1 := (sub_eq_zero.mp h0).trans (sub_eq_zero.mp h1).symm
        have hval := congrFun h01 ⟨0, hp.pos⟩
        simp [u0, u1] at hval
      have hwin := hmoves (u1 - y)
      rw [winsFrom_cons] at hwin
      have hrest := hwin.resolve_left hx
      obtain ⟨s, hs, hns⟩ :=
        exists_rotation_not_winsFrom_of_not_isHomogeneous hp hq hpq rest u1 hu1_nh
      have hsub : u1 - y + y = u1 := sub_add_cancel u1 y
      rw [← hsub] at hns
      exact hns (hrest s hs)
    · have hwin := hmoves (u0 - y)
      rw [winsFrom_cons] at hwin
      have hrest := hwin.resolve_left h0
      obtain ⟨s, hs, hns⟩ :=
        exists_rotation_not_winsFrom_of_not_isHomogeneous hp hq hpq rest u0 hu0_nh
      have hsub : u0 - y + y = u0 := sub_add_cancel u0 y
      rw [← hsub] at hns
      exact hns (hrest s hs)

end PrimeImpossibility

section CompositeReductions

private def projConfig {a b k : ℕ} (hk : 0 < k)
    (x : Fin (a * k) → ZMod b) : Fin a → ZMod b :=
  fun j ↦ x ⟨k * j.1, Nat.mul_comm k a ▸ Nat.mul_lt_mul_of_pos_left j.2 hk⟩

private def embedConfig {a b k : ℕ} (ha : 0 < a)
    (x : Fin a → ZMod b) : Fin (a * k) → ZMod b :=
  fun i ↦ x ⟨(i.1 / k) % a, Nat.mod_lt _ ha⟩

private lemma projConfig_embedConfig {a b k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (x : Fin a → ZMod b) : projConfig hk (embedConfig ha x) = x := by
  ext j
  simp only [projConfig, embedConfig, Nat.mul_div_right _ hk, Nat.mod_eq_of_lt j.2]

private lemma projConfig_add {a b k : ℕ} (hk : 0 < k)
    (x y : Fin (a * k) → ZMod b) :
    projConfig hk (x + y) = projConfig hk x + projConfig hk y := rfl

private lemma projConfig_zero {a b k : ℕ} (hk : 0 < k) :
    projConfig hk (0 : Fin (a * k) → ZMod b) = 0 := rfl

private lemma projConfig_permAct_rotateStep {a b k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (r : Fin a) (z : Fin (a * k) → ZMod b) :
    projConfig hk (permAct ((rotateStep (a * k) ^ (k * r.1))⁻¹) z) =
      permAct ((rotateStep a ^ r.1)⁻¹) (projConfig hk z) := by
  ext j
  simp only [projConfig, permAct_inv_apply]
  rw [rotateStep_pow_apply (mul_pos ha hk), rotateStep_pow_apply ha]
  congr 1
  apply Fin.ext
  dsimp
  rw [← mul_add, mul_comm a k, Nat.mul_mod_mul_left]

private lemma winsFrom_projConfig {a b k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    ∀ (ms : List (Fin (a * k) → ZMod b)) (z : Fin (a * k) → ZMod b),
      WinsFrom (rotationSet (a * k)) z ms →
        WinsFrom (rotationSet a) (projConfig hk z) (ms.map (projConfig hk))
  | [], z, hz => by
    rw [winsFrom_nil] at hz
    subst hz
    simp [projConfig_zero]
  | y :: rest, z, hz => by
    rw [List.map_cons, winsFrom_cons]
    rw [winsFrom_cons] at hz
    rcases hz with rfl | hrest
    · exact Or.inl (projConfig_zero hk)
    · refine Or.inr fun s' hs' ↦ ?_
      obtain ⟨r, rfl⟩ := (mem_rotationSet_iff_exists_pow ha s').mp hs'
      have hs : ((rotateStep (a * k)) ^ (k * r.1))⁻¹ ∈ rotationSet (a * k) :=
        inv_rotateStep_pow_mem_rotationSet (a * k) (k * r.1)
      have hsub := winsFrom_projConfig ha hk rest _ (hrest _ hs)
      rwa [projConfig_permAct_rotateStep ha hk, projConfig_add] at hsub

/-- If the rotating-table game is unwinnable for `(a, b)`, then it is also unwinnable for
`(a * k, b)` when `a` and `k` are positive. -/
theorem lemma_3_1 {a b k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (h : ¬ CanWinRotating a b) : ¬ CanWinRotating (a * k) b := by
  rintro ⟨moves, hmoves⟩
  apply h
  refine ⟨moves.map (projConfig hk), fun x' ↦ ?_⟩
  have hx := winsFrom_projConfig ha hk moves (embedConfig ha x') (hmoves (embedConfig ha x'))
  rwa [projConfig_embedConfig ha hk x'] at hx

/-- If the rotating-table game is unwinnable for `(a, b)`, then it is also unwinnable for
`(a, b * k)`. -/
theorem lemma_3_2 {a b k : ℕ}
    (h : ¬ CanWinRotating a b) : ¬ CanWinRotating a (b * k) := by
  rintro ⟨moves, hmoves⟩
  apply h
  let φ : ZMod (b * k) →+ ZMod b := (ZMod.castHom (dvd_mul_right b k) (ZMod b)).toAddMonoidHom
  have hsurj : Function.Surjective φ := ZMod.castHom_surjective (dvd_mul_right b k)
  exact ⟨moves.map (fun y i ↦ φ (y i)), hmoves.map_addMonoidHom φ hsurj⟩

/-- Whenever the rotating-table game with `n` counters modulo `m` (`0 < n`, `0 < m`) is winnable,
either `n = 1`, `m = 1`, or `n` and `m` are powers of a single common prime `p`. -/
theorem corollary_3_3 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hw : CanWinRotating n m) :
    n = 1 ∨ m = 1 ∨ ∃ p a b, Nat.Prime p ∧ n = p ^ a ∧ m = p ^ b := by
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  by_cases hm1 : m = 1
  · exact Or.inr (Or.inl hm1)
  have h_eq : ∀ {r q : ℕ}, Nat.Prime r → r ∣ n → Nat.Prime q → q ∣ m → r = q := by
    intro r q hr hrn hq hqm
    by_contra hrq
    have hk1 : 0 < n / r := Nat.div_pos (Nat.le_of_dvd hn hrn) hr.pos
    have hnot : ¬ CanWinRotating n m := by
      have h1 := lemma_2_1 hr hq hrq
      have h2 := lemma_3_1 hr.pos hk1 h1
      rw [Nat.mul_div_cancel' hrn] at h2
      have h3 := lemma_3_2 (k := m / q) h2
      rwa [Nat.mul_div_cancel' hqm] at h3
    exact hnot hw
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  let q := m.minFac
  have hq : Nat.Prime q := Nat.minFac_prime hm1
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p = q := h_eq hp hpn hq hqm
  have hpm : p ∣ m := hpq ▸ hqm
  have hn_pf : n.primeFactors = {p} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, fun r hr ↦ ?_⟩
    have hr' := Nat.mem_primeFactors.mp hr
    exact h_eq hr'.1 hr'.2.1 hp hpm
  have hm_pf : m.primeFactors = {p} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩, fun q' hq' ↦ ?_⟩
    have hq'' := Nat.mem_primeFactors.mp hq'
    exact (h_eq hp hpn hq''.1 hq''.2.1).symm
  refine Or.inr (Or.inr ⟨p, n.factorization p, m.factorization p, hp, ?_, ?_⟩)
  · calc
      n = ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
        Nat.prod_primeFactors_pow_factorization hn.ne'
      _ = p ^ n.factorization p := by rw [hn_pf, Finset.prod_singleton]
  · calc
      m = ∏ r ∈ m.primeFactors, r ^ m.factorization r :=
        Nat.prod_primeFactors_pow_factorization hm.ne'
      _ = p ^ m.factorization p := by rw [hm_pf, Finset.prod_singleton]

end CompositeReductions

section LowerBound

private lemma mem_runStates_replicate_one {n m : ℕ} :
    ∀ (ms : List (Fin n → ZMod m)) (x u : Fin n → ZMod m),
      u ∈ runStates x ms (List.replicate ms.length 1) →
        ∃ k : Fin (ms.length + 1), u = x + (ms.take k.1).sum
  | [], x, u, hu => by
    simp only [List.length_nil, List.replicate_zero, runStates_nil_left, List.mem_singleton] at hu
    exact ⟨⟨0, Nat.zero_lt_succ 0⟩, by simp [hu]⟩
  | y :: rest, x, u, hu => by
    simp only [List.length_cons, List.replicate_succ, runStates_cons_cons, permAct_one,
      List.mem_cons] at hu
    rcases hu with rfl | hrest
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp⟩
    · obtain ⟨k, hk⟩ := mem_runStates_replicate_one rest (x + y) u hrest
      refine ⟨k.succ, ?_⟩
      simpa [add_assoc] using hk

/-- Any winning move sequence for the `(S, m)`-game with `1 ∈ S` and `0 < m` has length at least
`m ^ n - 1`. -/
theorem theorem_5_1_lower_bound {n m : ℕ} (hm : 0 < m) {S : Set (Equiv.Perm (Fin n))}
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ S) (moves : List (Fin n → ZMod m)) (hw : Wins S moves) :
    m ^ n - 1 ≤ moves.length := by
  have : NeZero m := ⟨hm.ne'⟩
  let f : Fin (moves.length + 1) → (Fin n → ZMod m) := fun k ↦ -(moves.take k.1).sum
  have hsurj : Function.Surjective f := by
    intro x
    have hrun := (winsFrom_iff_forall_runStates S x moves).mp (hw x)
      (List.replicate moves.length 1) List.length_replicate
      (fun s hs ↦ (List.mem_replicate.mp hs).2 ▸ h1)
    obtain ⟨k, hk⟩ := mem_runStates_replicate_one moves x 0 hrun
    refine ⟨k, ?_⟩
    exact (eq_neg_of_add_eq_zero_left hk.symm).symm
  have hcard := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  omega

end LowerBound

end Papers.arxiv_2112_04965

end
