module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Papers.arxiv_2102_10876.CoprimeCRT

/-!
# Small-Factor Search and One-Residue Contiguous Interval Prime Sieve

Bounded finite-domain component constructors ($L < 59$) and the contiguous interval one-residue
prime-sieve theorem ($L \ge 59$) supporting the unit-scaling theorem for four-valent normal
edge-transitive Cayley graphs of dihedral groups $D_{2n}$ from Behnam Khosravi and
Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like subgroups*
(`arXiv:2102.10876v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_10876.typeA_small`: pairwise coprime CRT component triples in the Type A
  small-factor regime ($g_3 < 59$).
* `Papers.arxiv_2102_10876.typeB_small`: pairwise coprime CRT component triples in the Type B
  small-factor regime ($\max(G_1, F_b) < 59$).
* `Papers.arxiv_2102_10876.exists_int_in_interval_avoiding_residues`: contiguous interval
  one-residue prime sieve showing that for $L \ge 59$, every integer interval $[z_0, z_0 + W)$ of
  length $W \ge \lfloor (L + 1) / 2 \rfloor$ avoids one prescribed residue class modulo each prime
  $p \in P$ whenever $2 \prod_{p \in P} p < L^3$.

## Source correspondence

* `main.tex`, Example 4.5 (``, lines 700–712),
  Remark 4.6 (``, lines 714–719), and Theorem 1.4 Case (iii)
  (``, lines 801–821).

## Formalization Notes

Supplies the small-factor constructors and prime sieve used to resolve the intermediate
$\gcd(i, j, n) = 1$ vs. $\gcd(i, j) = 1$ step in the proof of Theorem 1.4 Case (iii)
(`main.tex`, lines 802–803; see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2102_10876

/-! ### Section 1: Small-Factor Regime ($L < 59$) via Bounded `Fin` Verification -/

private def signTerm (neg : Bool) (c X n : ℕ) : ℕ :=
  if neg then n - (c * X) % n else (c * X) % n

private theorem signTerm_dvd {neg : Bool} {c X n : ℕ} (hX : X ∣ n) :
    X ∣ signTerm neg c X n := by
  have hd : X ∣ (c * X) % n := (Nat.dvd_mod_iff hX).mpr (dvd_mul_left X c)
  unfold signTerm
  cases neg
  · exact hd
  · exact Nat.dvd_sub hX hd

private theorem signTerm_coprime {neg : Bool} {c X g n : ℕ} (hg : 1 < g) (hX_pos : 0 < X)
    (hn : n = g * X) (hc : Nat.Coprime c g) (hXg : Nat.Coprime X g) :
    Nat.Coprime (signTerm neg c X n) g := by
  have hg_n : g ∣ n := ⟨X, hn⟩
  have hn_pos : 0 < n := hn ▸ Nat.mul_pos (by omega) hX_pos
  have hmod_cop : Nat.Coprime ((c * X) % n) g := by
    have hm : (c * X) % n ≡ c * X [MOD g] := (Nat.mod_modEq (c * X) n).of_dvd hg_n
    unfold Nat.Coprime; rw [hm.gcd_eq]; exact hc.mul_left hXg
  unfold signTerm
  cases neg
  · exact hmod_cop
  · refine Nat.coprime_of_dvd fun p hp hp_sub hp_g => ?_
    have hsum : (n - (c * X) % n) + (c * X) % n = n :=
      Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hn_pos))
    have hp_mod : p ∣ (c * X) % n := (Nat.dvd_add_right hp_sub).mp (hsum.symm ▸ hp_g.trans hg_n)
    have hp1 : p ∣ Nat.gcd ((c * X) % n) g := Nat.dvd_gcd hp_mod hp_g
    rw [hmod_cop.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1

private def candsANat : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
  [((true, 1), (true, 1), (true, 1)), ((true, 1), (true, 1), (false, 1)),
   ((true, 1), (false, 1), (true, 7)), ((true, 1), (false, 1), (true, 5)),
   ((true, 1), (true, 3), (true, 1)), ((false, 1), (false, 2), (false, 3))]

private def validCandA (g₁ g₂ g₃ : ℕ) (cand : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) : Bool :=
  let n := g₁ * g₂ * g₃; let (p1, p2, p3) := cand
  ((Nat.gcd p1.2 g₁ == 1 && Nat.gcd p2.2 g₂ == 1) && Nat.gcd p3.2 g₃ == 1) &&
    let a := signTerm p1.1 p1.2 (g₂ * g₃) n
    let b := signTerm p2.1 p2.2 (g₁ * g₃) n
    let c := signTerm p3.1 p3.2 (g₁ * g₂) n
    let x := (b + c) % n; let y := (a + c) % n; let z := (a + b) % n
    (Nat.gcd x y == 1 && Nat.gcd x z == 1) && Nat.gcd y z == 1

private def checkAG3 (g₃ : ℕ) : Bool :=
  (List.range g₃).all fun g₂ =>
    !(2 ≤ g₂ && Nat.gcd g₂ g₃ == 1) ||
      (List.range g₂).all fun g₁ =>
        !(2 ≤ g₁ && Nat.gcd g₁ g₂ == 1 && Nat.gcd g₁ g₃ == 1) ||
          candsANat.any (validCandA g₁ g₂ g₃)

private theorem checkAG3_lo : ∀ g₃ : Fin 30, checkAG3 g₃.1 = true := by decide

private theorem checkAG3_hi : ∀ d : Fin 29, checkAG3 (d.1 + 30) = true := by decide

/-- Existence of pairwise coprime Type A Chinese Remainder Theorem components `(a, b, c)` when
`2 ≤ g₁ < g₂ < g₃ < 59` are pairwise coprime. -/
theorem typeA_small {g₁ g₂ g₃ : ℕ} (hg1 : 2 ≤ g₁) (hg12 : g₁ < g₂) (hg23 : g₂ < g₃)
    (hg3_lt : g₃ < 59) (hc12 : Nat.Coprime g₁ g₂) (hc13 : Nat.Coprime g₁ g₃)
    (hc23 : Nat.Coprime g₂ g₃) :
    let n := g₁ * g₂ * g₃
    ∃ a b c : ℕ,
      (g₂ * g₃ ∣ a ∧ Nat.Coprime a g₁) ∧ (g₁ * g₃ ∣ b ∧ Nat.Coprime b g₂) ∧
      (g₁ * g₂ ∣ c ∧ Nat.Coprime c g₃) ∧
      Nat.Coprime ((b + c) % n) ((a + c) % n) ∧
      Nat.Coprime ((b + c) % n) ((a + b) % n) ∧
      Nat.Coprime ((a + c) % n) ((a + b) % n) := by
  have hchk : checkAG3 g₃ = true := by
    by_cases h30 : g₃ < 30
    · exact checkAG3_lo ⟨g₃, h30⟩
    · simpa [Nat.sub_add_cancel (by omega : 30 ≤ g₃)] using checkAG3_hi ⟨g₃ - 30, by omega⟩
  unfold checkAG3 at hchk; rw [List.all_eq_true] at hchk
  have hg2_step := hchk g₂ (List.mem_range.mpr hg23)
  have hg2_cond : (2 ≤ g₂ && Nat.gcd g₂ g₃ == 1) = true := by
    simp [show 2 ≤ g₂ by omega, hc23.gcd_eq_one]
  rw [hg2_cond, Bool.not_true, Bool.false_or, List.all_eq_true] at hg2_step
  have hg1_step := hg2_step g₁ (List.mem_range.mpr hg12)
  have hg1_cond : (2 ≤ g₁ && Nat.gcd g₁ g₂ == 1 && Nat.gcd g₁ g₃ == 1) = true := by
    simp [hg1, hc12.gcd_eq_one, hc13.gcd_eq_one]
  rw [hg1_cond, Bool.not_true, Bool.false_or, List.any_eq_true] at hg1_step
  rcases hg1_step with ⟨⟨p1, p2, p3⟩, _, hv⟩
  unfold validCandA at hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hp1, hp2⟩, hp3⟩, ⟨⟨hxy, hxz⟩, hyz⟩⟩
  set n := g₁ * g₂ * g₃
  refine ⟨signTerm p1.1 p1.2 (g₂ * g₃) n, signTerm p2.1 p2.2 (g₁ * g₃) n,
    signTerm p3.1 p3.2 (g₁ * g₂) n, ?_, ?_, ?_, hxy, hxz, hyz⟩
  · exact ⟨signTerm_dvd ⟨g₁, by ring⟩,
      signTerm_coprime (by omega) (Nat.mul_pos (by omega) (by omega)) (by ring) hp1
        (hc12.symm.mul_left hc13.symm)⟩
  · exact ⟨signTerm_dvd ⟨g₂, by ring⟩,
      signTerm_coprime (by omega) (Nat.mul_pos (by omega) (by omega)) (by ring) hp2
        (hc12.mul_left hc23.symm)⟩
  · exact ⟨signTerm_dvd ⟨g₃, by ring⟩,
      signTerm_coprime (by omega) (Nat.mul_pos (by omega) (by omega)) (by ring) hp3
        (hc13.mul_left hc23)⟩

private def candsBNat : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
  [((true, 1), (true, 1), (true, 1)), ((true, 1), (true, 2), (true, 2)),
   ((true, 1), (true, 2), (true, 1)), ((false, 1), (false, 2), (true, 5)),
   ((false, 1), (false, 1), (false, 1))]

private def validCandB (G₁ Fa Fb : ℕ) (cand : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) : Bool :=
  let n := G₁ * Fa * Fb; let h := n / 2; let (p1, pa, pb) := cand
  ((Nat.gcd p1.2 G₁ == 1 && Nat.gcd pa.2 Fa == 1) && Nat.gcd pb.2 Fb == 1) &&
    let a := signTerm p1.1 p1.2 (Fa * Fb) n
    let b := signTerm pa.1 pa.2 (G₁ * Fb) n
    let c := signTerm pb.1 pb.2 (G₁ * Fa) n
    let x := (h + b + c) % n; let y := (a + c) % n; let z := (a + h + b) % n
    (Nat.gcd x y == 1 && Nat.gcd x z == 1) && Nat.gcd y z == 1

private def checkBG1 (G₁ : ℕ) : Bool :=
  (List.range 28).all fun qb =>
    let Fb := 2 * qb + 3
    !(Nat.gcd G₁ Fb == 1) ||
      (List.range qb).all fun qa =>
        let Fa := 2 * qa + 3
        !(Nat.gcd G₁ Fa == 1 && Nat.gcd Fa Fb == 1) || candsBNat.any (validCandB G₁ Fa Fb)

private theorem checkBG1_all : ∀ q : Fin 14, checkBG1 (4 * (q.1 + 1)) = true := by decide

/-- Existence of pairwise coprime Type B Chinese Remainder Theorem components `(a, b, c)` when
`4 ∣ G₁`, `4 ≤ G₁ < 59`, and `3 ≤ Fa < Fb < 59` are odd and pairwise coprime with `G₁`. -/
theorem typeB_small {G₁ Fa Fb : ℕ} (h4 : 4 ∣ G₁) (hG1_pos : 4 ≤ G₁) (hG1_lt : G₁ < 59)
    (hFa_ge : 3 ≤ Fa) (hFa_odd : Fa % 2 = 1) (hFab : Fa < Fb) (hFb_odd : Fb % 2 = 1)
    (hFb_lt : Fb < 59)
    (hc1a : Nat.Coprime G₁ Fa) (hc1b : Nat.Coprime G₁ Fb) (hcab : Nat.Coprime Fa Fb) :
    let n := G₁ * Fa * Fb
    ∃ a b c : ℕ,
      (Fa * Fb ∣ a ∧ Nat.Coprime a G₁) ∧ (G₁ * Fb ∣ b ∧ Nat.Coprime b Fa) ∧
      (G₁ * Fa ∣ c ∧ Nat.Coprime c Fb) ∧
      Nat.Coprime ((n / 2 + b + c) % n) ((a + c) % n) ∧
      Nat.Coprime ((n / 2 + b + c) % n) ((a + n / 2 + b) % n) ∧
      Nat.Coprime ((a + c) % n) ((a + n / 2 + b) % n) := by
  rcases h4 with ⟨q1, rfl⟩
  have hchk : checkBG1 (4 * q1) = true := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ q1)] using checkBG1_all ⟨q1 - 1, by omega⟩
  unfold checkBG1 at hchk; rw [List.all_eq_true] at hchk
  set qb := (Fb - 3) / 2; set qa := (Fa - 3) / 2
  have hFb_eq : Fb = 2 * qb + 3 := by omega
  have hFa_eq : Fa = 2 * qa + 3 := by omega
  have hstep1 := hchk qb (List.mem_range.mpr (by omega))
  change (!(Nat.gcd (4 * q1) (2 * qb + 3) == 1) || _) = true at hstep1
  rw [← hFb_eq] at hstep1
  have hcond1 : (Nat.gcd (4 * q1) Fb == 1) = true := by simp [hc1b.gcd_eq_one]
  rw [hcond1, Bool.not_true, Bool.false_or, List.all_eq_true] at hstep1
  have hstep2 := hstep1 qa (List.mem_range.mpr (by omega))
  change (!(Nat.gcd (4 * q1) (2 * qa + 3) == 1 && Nat.gcd (2 * qa + 3) Fb == 1) || _) = true
    at hstep2
  rw [← hFa_eq] at hstep2
  have hcond2 : (Nat.gcd (4 * q1) Fa == 1 && Nat.gcd Fa Fb == 1) = true := by
    simp [hc1a.gcd_eq_one, hcab.gcd_eq_one]
  rw [hcond2, Bool.not_true, Bool.false_or, List.any_eq_true] at hstep2
  rcases hstep2 with ⟨⟨p1, pa, pb⟩, _, hv⟩
  unfold validCandB at hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hp1, hpa⟩, hpb⟩, ⟨⟨hxy, hxz⟩, hyz⟩⟩
  set n := 4 * q1 * Fa * Fb
  refine ⟨signTerm p1.1 p1.2 (Fa * Fb) n, signTerm pa.1 pa.2 (4 * q1 * Fb) n,
    signTerm pb.1 pb.2 (4 * q1 * Fa) n, ?_, ?_, ?_, hxy, hxz, hyz⟩
  · exact ⟨signTerm_dvd ⟨4 * q1, by ring⟩,
      signTerm_coprime (by omega) (Nat.mul_pos (by omega) (by omega)) (by ring) hp1
        (hc1a.symm.mul_left hc1b.symm)⟩
  · exact ⟨signTerm_dvd ⟨Fa, by ring⟩,
      signTerm_coprime (by omega) (Nat.mul_pos (by omega) (by omega)) (by ring) hpa
        (hc1a.mul_left hcab.symm)⟩
  · exact ⟨signTerm_dvd ⟨Fb, by ring⟩,
      signTerm_coprime (by omega) (Nat.mul_pos (by omega) (by omega)) (by ring) hpb
        (hc1b.mul_left hcab)⟩

/-! ### Section 2: One-Residue Contiguous Interval Sieve ($L \ge 59$) -/

private def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || !decide (d ∣ n)

private theorem isPrimeBool_of_prime {q : ℕ} (hq : q.Prime) : isPrimeBool q = true := by
  unfold isPrimeBool
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hq.two_le, fun d hd => ?_⟩
  rw [List.mem_range] at hd
  by_cases hd2 : d < 2
  · simp [hd2]
  · have hnd : ¬ d ∣ q := fun hdvd => by
      rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    simp [hd2, hnd]

private def pList10 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def pkBound (k : ℕ) : ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].getD k 41

private def skFinset (k : ℕ) : Finset ℕ := (pList10.take k).toFinset

private theorem skFinset_card : ∀ k : Fin 11, (skFinset k.1).card = k.1 := by decide

private theorem skFinset_lt_bound :
    ∀ k : Fin 11, ∀ r ∈ skFinset k.1, r < pkBound k.1 := by decide

private theorem skFinset_pos : ∀ k : Fin 11, ∀ r ∈ skFinset k.1, 0 < r := by decide

private theorem pkBound_le_41 : ∀ k : Fin 11, pkBound k.1 ≤ 41 := by decide

private theorem pkBound_pos : ∀ k : Fin 11, 0 < pkBound k.1 := by decide

private theorem skFinset_cover_small :
    ∀ q : Fin 41,
      ((List.range 11).all fun k =>
        !(decide (5 ≤ q.1) && isPrimeBool q.1 && decide (q.1 < pkBound k)) ||
          decide (q.1 ∈ skFinset k)) = true := by
  decide

private def checkSubcaseASmall (z : Fin 43) : Bool :=
  [1, 2, 3, 6].all fun Q0 =>
    (List.range 11).all fun k =>
      let maxL := 2 * Q0 * (z.1 + 1) - 2
      !(59 ≤ maxL && 2 * Q0 * ((pList10.take k).foldl (· * ·) 1) < maxL ^ 3) ||
        ((pList10.take k).map fun r => (z.1 + r - 1) / r).sum < z.1

private theorem checkSubcaseASmall_all : ∀ z : Fin 43, checkSubcaseASmall z = true := by
  decide

private theorem skFinset_prod_eq_foldl :
    ∀ k : Fin 11, (∏ r ∈ skFinset k.1, r) = (pList10.take k.1).foldl (· * ·) 1 := by decide

private theorem skFinset_sum_eq_map (Z : ℕ) :
    ∀ k : Fin 11,
      (∑ r ∈ skFinset k.1, (Z + r - 1) / r) =
        ((pList10.take k.1).map fun r => (Z + r - 1) / r).sum := by
  intro k
  have h10 : pList10.Nodup := by decide
  exact List.sum_toFinset (fun r => (Z + r - 1) / r) h10.take

private def s11Finset : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}

private theorem s11_card : s11Finset.card = 11 := by decide

private theorem s11_cover_lt43 :
    ∀ q : Fin 43, (decide (5 ≤ q.1) && isPrimeBool q.1) = true → q.1 ∈ s11Finset := by decide

private theorem s11_upper_each : ∀ r ∈ s11Finset, (r - 1) ^ 3 ≤ 40 * r ^ 2 := by decide

private theorem s11_prod_cube_gt :
    486 * 8 ^ 11 * (∏ r ∈ s11Finset, r ^ 2) < ∏ r ∈ s11Finset, (r - 1) ^ 3 := by
  unfold s11Finset
  norm_num [Finset.prod_insert]

private theorem sk10_eq_explicit :
    skFinset 10 = ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by decide

private theorem sk10_sum_lt_of_ge43 {Z : ℕ} (hZ : 43 ≤ Z) :
    (∑ r ∈ skFinset 10, (Z + r - 1) / r) < Z := by
  rw [sk10_eq_explicit]
  have hdiv_le : ∀ q : ℕ, 0 < q → (((Z + q - 1) / q : ℕ) : ℚ) ≤ (Z - 1 : ℚ) / q + 1 := by
    intro q hq
    have h1 : Z + q - 1 = (Z - 1) + q := by omega
    rw [h1, Nat.add_div_right _ hq, Nat.cast_add, Nat.cast_one]
    have hmul : ((Z - 1) / q) * q ≤ Z - 1 := Nat.div_mul_le_self (Z - 1) q
    have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq
    have hmul_q : (((Z - 1) / q : ℕ) : ℚ) * q ≤ ((Z - 1 : ℕ) : ℚ) := by exact_mod_cast hmul
    have hsub : ((Z - 1 : ℕ) : ℚ) = (Z : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Z), Nat.cast_one]
    rw [hsub] at hmul_q
    have hdiv := (le_div_iff₀ hq_rat).mpr hmul_q
    linarith
  have h5 := hdiv_le 5 (by decide); have h7 := hdiv_le 7 (by decide)
  have h11 := hdiv_le 11 (by decide); have h13 := hdiv_le 13 (by decide)
  have h17 := hdiv_le 17 (by decide); have h19 := hdiv_le 19 (by decide)
  have h23 := hdiv_le 23 (by decide); have h29 := hdiv_le 29 (by decide)
  have h31 := hdiv_le 31 (by decide); have h37 := hdiv_le 37 (by decide)
  have hZ_rat : (43 : ℚ) ≤ Z := by exact_mod_cast hZ
  have hlt_rat :
      ((∑ r ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (Z + r - 1) / r : ℕ) : ℚ) <
        Z := by
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Nat.cast_add]
    linarith
  exact_mod_cast hlt_rat

private theorem prod_one_sub_eq_sum_powerset (s : Finset ℕ) (f : ℕ → ℚ) :
    (∏ q ∈ s, (1 - f q)) = ∑ T ∈ s.powerset, (-1 : ℚ) ^ T.card * ∏ q ∈ T, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun T hT1 hT2 => by
        rcases Finset.mem_image.mp hT2 with ⟨U, hU, rfl⟩
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))),
      Finset.sum_image fun U hU V hV hUV => by
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
        simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
          congrArg (Finset.erase · a) hUV]
    have hinsert :
        (∑ U ∈ s.powerset, (-1 : ℚ) ^ (insert a U).card * ∏ q ∈ insert a U, f q) =
          -f a * ∑ U ∈ s.powerset, (-1 : ℚ) ^ U.card * ∏ q ∈ U, f q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU, pow_succ]
      ring
    rw [hinsert]; ring

private theorem filter_mod_card_bounds (Z : ℕ) {d R : ℕ} (hd : 0 < d) (hR : R < d) :
    Z / d ≤ ((Finset.range Z).filter (fun t => t % d = R)).card ∧
      ((Finset.range Z).filter (fun t => t % d = R)).card ≤ Z / d + 1 ∧
      (1 ≤ Z → ((Finset.range Z).filter (fun t => t % d = R)).card ≤ (Z + d - 1) / d) := by
  set F := (Finset.range Z).filter (fun t => t % d = R)
  have hlo : Z / d ≤ F.card := by
    have := Finset.card_le_card_of_injOn (s := Finset.range (Z / d)) (t := F) (fun m => R + d * m)
      (fun m hm => by
        dsimp only
        have hm_lt : m < Z / d := Finset.mem_range.mp hm
        have hdm : d * (m + 1) ≤ Z :=
          le_trans (Nat.mul_le_mul_left d hm_lt) (Nat.mul_div_le Z d)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [mul_add, mul_one] at hdm; omega
        · rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hR])
      (fun m1 _ m2 _ heq => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq))
    simpa using this
  have hhi_general : ∀ B : ℕ, (∀ t ∈ F, t / d < B) → F.card ≤ B := fun B hB => by
    have := Finset.card_le_card_of_injOn (s := F) (t := Finset.range B) (fun t => t / d)
      (fun t ht => Finset.mem_range.mpr (hB t ht))
      (fun t1 ht1 t2 ht2 hdiv => by
        dsimp only at hdiv
        have hr1 := (Finset.mem_filter.mp ht1).2
        have hr2 := (Finset.mem_filter.mp ht2).2
        calc t1 = d * (t1 / d) + t1 % d := (Nat.div_add_mod t1 d).symm
          _ = d * (t2 / d) + t2 % d := by rw [hdiv, hr1, hr2]
          _ = t2 := Nat.div_add_mod t2 d)
    simpa using this
  refine ⟨hlo, hhi_general (Z / d + 1) fun t ht => ?_, fun hZ1 => hhi_general ((Z + d - 1) / d)
    fun t ht => ?_⟩
  · have htZ : t < Z := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt htZ))
  · have htZ : t ≤ Z - 1 := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega
    rw [show Z + d - 1 = (Z - 1) + d by omega, Nat.add_div_right _ hd]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right htZ)

private theorem crt_finset_primes {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) (b : ℕ → ℕ)
    (hb : ∀ q ∈ T, b q < q) :
    ∃ R < ∏ q ∈ T, q, ∀ t : ℕ, (∀ q ∈ T, t % q = b q) ↔ t % (∏ q ∈ T, q) = R := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun t => by simp; omega⟩
  | @insert p s hp ih =>
    have hp_pr : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨R₀, hR₀_lt, hR₀_iff⟩ := ih hs_pr fun q hq => hb q (Finset.mem_insert_of_mem hq)
    set D := ∏ q ∈ s, q
    have hD_pos : 0 < D := Finset.prod_pos fun q hq => (hs_pr q hq).pos
    have hcop : Nat.Coprime p D := Nat.Coprime.prod_right fun q hq =>
      (hp_pr.coprime_iff_not_dvd).mpr fun hd => by
        rcases (hs_pr q hq).eq_one_or_self_of_dvd p hd with h1 | rfl
        · exact hp_pr.ne_one h1
        · exact hp hq
    obtain ⟨k, hk_p, hk_D⟩ := Nat.chineseRemainder hcop (b p) R₀
    set R := k % (p * D)
    have hR_lt : R < p * D := Nat.mod_lt k (Nat.mul_pos hp_pr.pos hD_pos)
    have hbp_lt : b p < p := hb p (Finset.mem_insert_self p s)
    have hRp : R % p = b p := by
      have hm : R ≡ b p [MOD p] :=
        (Nat.mod_modEq k (p * D)).of_dvd (dvd_mul_right p D) |>.trans hk_p
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hbp_lt] using hm
    have hRD : R % D = R₀ := by
      have hm : R ≡ R₀ [MOD D] := (Nat.mod_modEq k (p * D)).of_dvd (dvd_mul_left D p) |>.trans hk_D
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hR₀_lt] using hm
    refine ⟨R, by rw [Finset.prod_insert hp]; exact hR_lt, fun t => ?_⟩
    rw [Finset.forall_mem_insert, hR₀_iff, Finset.prod_insert hp]
    constructor
    · rintro ⟨htp, htD⟩
      have hm : t ≡ R [MOD p * D] :=
        modEq_mul_of_coprime hcop (htp.trans hRp.symm) (htD.trans hRD.symm)
      exact hm.trans (Nat.mod_eq_of_lt hR_lt)
    · intro ht_pD
      have hm_pD : t ≡ R [MOD p * D] := ht_pD.trans (Nat.mod_eq_of_lt hR_lt).symm
      have hmp : t % p = R % p := hm_pD.of_dvd (dvd_mul_right p D)
      have hmD : t % D = R % D := hm_pD.of_dvd (dvd_mul_left D p)
      exact ⟨hmp.trans hRp, hmD.trans hRD⟩

private theorem inter_sdiff_partition (X Y : Finset ℕ) :
    X = (X ∩ Y) ∪ (X \ Y) ∧ Y = (X ∩ Y) ∪ (Y \ X) ∧
      Disjoint (X ∩ Y) (X \ Y) ∧ Disjoint (X ∩ Y) (Y \ X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.union_comm]; exact (Finset.sdiff_union_inter X Y).symm
  · rw [Finset.inter_comm, Finset.union_comm]; exact (Finset.sdiff_union_inter Y X).symm
  · exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  · exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1

/-- Contiguous interval one-residue prime sieve: for `L ≥ 59`, any interval `[z₀, z₀ + W)` of
length `W ≥ (L + 1) / 2`, any finite set `P` of primes with `2 * ∏ p ∈ P, p < L ^ 3`, and any map
`r : ℕ → ℤ` of single forbidden residues, there exists an integer `z ∈ [z₀, z₀ + W)` avoiding
`z ≡ r p (mod p)` for every `p ∈ P`. -/
theorem exists_int_in_interval_avoiding_residues {L W : ℕ} (z₀ : ℤ)
    (P : Finset ℕ) (r : ℕ → ℤ)
    (hL : 59 ≤ L) (hW : (L + 1) / 2 ≤ W) (hP : ∀ p ∈ P, p.Prime)
    (hprod : 2 * ∏ p ∈ P, p < L ^ 3) :
    ∃ z : ℤ, z₀ ≤ z ∧ z < z₀ + W ∧ ∀ p ∈ P, ¬ ((p : ℤ) ∣ z - r p) := by
  classical
  set P₀ := P.filter (· ≤ 3)
  set P₁ := P.filter (5 ≤ ·)
  have hdisj : Disjoint P₀ P₁ :=
    Finset.disjoint_left.mpr fun p hp0 hp1 => by
      dsimp [P₀, P₁] at hp0 hp1
      rw [Finset.mem_filter] at hp0 hp1
      omega
  have hP_union : P = P₀ ∪ P₁ := by
    ext p
    dsimp [P₀, P₁]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hpr := hP p hp
      have hp2 := hpr.two_le
      have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hpr; exact absurd hpr (by decide)
      rcases (show p ≤ 3 ∨ 5 ≤ p by omega) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  have hprod_split : (∏ p ∈ P, p) = (∏ p ∈ P₀, p) * (∏ q ∈ P₁, q) := by
    rw [hP_union, Finset.prod_union hdisj]
  set Q₀ := ∏ p ∈ P₀, p
  have hP₀_two_three : ∀ p ∈ P₀, p = 2 ∨ p = 3 := fun p hp => by
    dsimp [P₀] at hp
    have hpr := hP p (Finset.mem_filter.mp hp).1
    have hle := (Finset.mem_filter.mp hp).2
    have hp2 := hpr.two_le
    omega
  -- Choose initial offset d₀ < Q₀ avoiding P₀ ⊆ {2, 3}
  have hQ₀_step : Q₀ ∈ ([1, 2, 3, 6] : List ℕ) ∧
      ∃ d₀ < Q₀, ∀ p ∈ P₀, ¬ ((p : ℤ) ∣ (z₀ + d₀) - r p) := by
    by_cases h2 : 2 ∈ P₀ <;> by_cases h3 : 3 ∈ P₀
    · have hP₀_eq : P₀ = {2, 3} := by
        ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hP₀_two_three p, by rintro (rfl | rfl) <;> assumption⟩
      have hQ₀_eq : Q₀ = 6 := by dsimp [Q₀]; rw [hP₀_eq]; decide
      refine ⟨by simp [hQ₀_eq], ?_⟩
      rw [hP₀_eq, hQ₀_eq]
      set e : ℕ := if (2 : ℤ) ∣ z₀ - r 2 then 1 else 0
      have he_lt : e < 2 := by dsimp [e]; split_ifs <;> omega
      have he_2 : ¬ ((2 : ℤ) ∣ (z₀ + e) - r 2) := by dsimp [e]; split_ifs with hd <;> omega
      set d₀ : ℕ := if (3 : ℤ) ∣ (z₀ + e) - r 3 then e + 2 else e
      refine ⟨d₀, by dsimp [d₀]; split_ifs <;> omega, fun p hp => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · dsimp [d₀]; split_ifs <;> omega
      · dsimp [d₀]; split_ifs with hd <;> omega
    · have hP₀_eq : P₀ = {2} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp => (hP₀_two_three p hp).resolve_right fun h => h3 (h ▸ hp),
          fun h => h ▸ h2⟩
      have hQ₀_eq : Q₀ = 2 := by dsimp [Q₀]; rw [hP₀_eq]; decide
      refine ⟨by simp [hQ₀_eq], ?_⟩
      rw [hP₀_eq, hQ₀_eq]
      refine ⟨if (2 : ℤ) ∣ z₀ - r 2 then 1 else 0, by split_ifs <;> omega, fun p hp => ?_⟩
      rw [Finset.mem_singleton.mp hp]; split_ifs <;> omega
    · have hP₀_eq : P₀ = {3} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp => (hP₀_two_three p hp).resolve_left fun h => h2 (h ▸ hp),
          fun h => h ▸ h3⟩
      have hQ₀_eq : Q₀ = 3 := by dsimp [Q₀]; rw [hP₀_eq]; decide
      refine ⟨by simp [hQ₀_eq], ?_⟩
      rw [hP₀_eq, hQ₀_eq]
      refine ⟨if (3 : ℤ) ∣ z₀ - r 3 then 1 else 0, by split_ifs <;> omega, fun p hp => ?_⟩
      rw [Finset.mem_singleton.mp hp]; split_ifs <;> omega
    · have hP₀_eq : P₀ = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
        (hP₀_two_three p hp).elim (fun h => h2 (h ▸ hp)) (fun h => h3 (h ▸ hp))
      have hQ₀_eq : Q₀ = 1 := by dsimp [Q₀]; rw [hP₀_eq]; rfl
      exact ⟨by simp [hQ₀_eq], 0, by omega, fun p hp => by rw [hP₀_eq] at hp; simp at hp⟩
  rcases hQ₀_step with ⟨hQ₀_mem, d₀, hd₀_lt, hd₀_avoid⟩
  have hQ₀_bounds : 1 ≤ Q₀ ∧ Q₀ ≤ 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ₀_mem
    rcases hQ₀_mem with h | h | h | h <;> omega
  set s₀ : ℤ := z₀ + d₀
  set Z : ℕ := W / Q₀
  have hZ_ge5 : 5 ≤ Z := by
    have hW30 : 30 ≤ W := by omega
    have : 5 * Q₀ ≤ W := by omega
    exact (Nat.le_div_iff_mul_le hQ₀_bounds.1).mpr this
  have hW_lt_QZ1 : W < Q₀ * (Z + 1) := by
    have hdiv : Q₀ * Z + W % Q₀ = W := Nat.div_add_mod W Q₀
    have hrem : W % Q₀ < Q₀ := Nat.mod_lt W hQ₀_bounds.1
    rw [mul_add, mul_one]; omega
  -- Map each q ∈ P₁ to its unique forbidden residue badRes q < q
  have hP₁_info : ∀ q ∈ P₁, q.Prime ∧ 5 ≤ q ∧ Nat.Coprime Q₀ q := fun q hq => by
    dsimp [P₁] at hq
    have hpr := hP q (Finset.mem_filter.mp hq).1
    have hge5 := (Finset.mem_filter.mp hq).2
    have hcop : Nat.Coprime Q₀ q := ((hpr.coprime_iff_not_dvd).mpr fun hd => by
      have hmem := hQ₀_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · rw [h] at hd; have := Nat.le_of_dvd (by decide) hd; omega
      · rw [h] at hd; have := Nat.le_of_dvd (by decide) hd; omega
      · rw [h] at hd; have := Nat.le_of_dvd (by decide) hd; omega
      · rw [h] at hd; have := Nat.le_of_dvd (by decide) hd
        rcases (show q = 5 ∨ q = 6 by omega) with rfl | rfl
        · norm_num at hd
        · exact absurd hpr (by decide)).symm
    exact ⟨hpr, hge5, hcop⟩
  let invOf : ℕ → ℕ := fun q =>
    if h : 0 < q ∧ Nat.Coprime Q₀ q then (exists_mul_modEq_one h.1 h.2).choose else 0
  let badRes : ℕ → ℕ := fun q =>
    (((r q - s₀) * (invOf q : ℤ)) % (q : ℤ)).toNat
  have hbad_lt : ∀ q ∈ P₁, badRes q < q := fun q hq => by
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast (hP₁_info q hq).1.pos
    have hnonneg := Int.emod_nonneg ((r q - s₀) * (invOf q : ℤ)) hq_pos.ne'
    have hlt := Int.emod_lt_of_pos ((r q - s₀) * (invOf q : ℤ)) hq_pos
    have hcast : (badRes q : ℤ) = ((r q - s₀) * (invOf q : ℤ)) % (q : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    omega
  have hbad_sound : ∀ t : ℕ, ∀ q ∈ P₁, t % q ≠ badRes q →
      ¬ ((q : ℤ) ∣ (s₀ + (Q₀ : ℤ) * t) - r q) := by
    intro t q hq hne hdvd
    apply hne
    have hcond : 0 < q ∧ Nat.Coprime Q₀ q := ⟨(hP₁_info q hq).1.pos, (hP₁_info q hq).2.2⟩
    have hinv_eq : invOf q = (exists_mul_modEq_one hcond.1 hcond.2).choose := by
      dsimp only [invOf]; split_ifs; rfl
    have hinv_spec : Q₀ * invOf q ≡ 1 [MOD q] := by
      rw [hinv_eq]
      exact (exists_mul_modEq_one hcond.1 hcond.2).choose_spec.1
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast hcond.1
    have hm1 : (Q₀ : ℤ) * t ≡ r q - s₀ [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by convert hdvd.neg_right using 1; ring)
    have hm2 : ((Q₀ * invOf q : ℕ) : ℤ) * t ≡ (r q - s₀) * invOf q [ZMOD (q : ℤ)] := by
      simpa [Nat.cast_mul, mul_right_comm (Q₀ : ℤ) (t : ℤ) (invOf q : ℤ)] using
        hm1.mul_right (invOf q : ℤ)
    have hm_inv : ((Q₀ * invOf q : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD (q : ℤ)] :=
      Int.natCast_modEq_iff.mpr hinv_spec
    have hm3 : (t : ℤ) ≡ (r q - s₀) * invOf q [ZMOD (q : ℤ)] := by
      simpa using (hm_inv.symm.mul_right (t : ℤ)).trans hm2
    have ht_mod : ((t % q : ℕ) : ℤ) = (t : ℤ) % (q : ℤ) := by
      calc ((t % q : ℕ) : ℤ)
          = ((t % q : ℕ) : ℤ) % (q : ℤ) :=
              (Int.emod_eq_of_lt (by positivity)
                (by exact_mod_cast Nat.mod_lt t hcond.1)).symm
        _ = (((t % q : ℕ) : ℤ) + (q : ℤ) * (t / q : ℕ)) % (q : ℤ) :=
              (Int.add_mul_emod_self_left _ _ _).symm
        _ = (t : ℤ) % (q : ℤ) := by congr 1; exact_mod_cast Nat.mod_add_div t q
    have hnonneg := Int.emod_nonneg ((r q - s₀) * (invOf q : ℤ)) hq_pos.ne'
    have heq_z : ((t % q : ℕ) : ℤ) = (badRes q : ℤ) := by
      rw [ht_mod, show (badRes q : ℤ) = ((r q - s₀) * (invOf q : ℤ)) % (q : ℤ) from
        Int.toNat_of_nonneg hnonneg]
      exact hm3
    exact_mod_cast heq_z
  -- Suffices to find t ∈ range Z avoiding badRes q for all q ∈ P₁
  suffices hex : ∃ t ∈ Finset.range Z, ∀ q ∈ P₁, t % q ≠ badRes q by
    rcases hex with ⟨t, ht_mem, ht_good⟩
    have ht_lt : t < Z := Finset.mem_range.mp ht_mem
    refine ⟨s₀ + (Q₀ : ℤ) * t, ?_, ?_, fun p hp => ?_⟩
    · have : 0 ≤ (Q₀ : ℤ) * t := by positivity
      dsimp [s₀]; omega
    · have hQZ : Q₀ * Z ≤ W := Nat.mul_div_le W Q₀
      have hdt : d₀ + Q₀ * t < Q₀ * Z := by
        have : Q₀ * (t + 1) ≤ Q₀ * Z := Nat.mul_le_mul_left Q₀ ht_lt
        linarith
      dsimp [s₀]; omega
    · rw [hP_union, Finset.mem_union] at hp
      rcases hp with hp0 | hp1
      · intro hd
        have hpQ : (p : ℤ) ∣ (Q₀ : ℤ) * t :=
          dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hp0)) _
        have : (p : ℤ) ∣ s₀ - r p := by
          convert dvd_sub hd hpQ using 1; ring
        exact hd₀_avoid p hp0 this
      · exact hbad_sound t p hp1 (ht_good p hp1)
  -- Split on P₁.card ≤ 10 vs 11 ≤ P₁.card
  by_cases hk10 : P₁.card ≤ 10
  · -- Subcase A: P₁.card ≤ 10
    set k := P₁.card
    have hk_lt11 : k < 11 := by omega
    have hSk_card : (skFinset k).card = k := skFinset_card ⟨k, hk_lt11⟩
    set A := P₁ ∩ skFinset k
    set B := P₁ \ skFinset k
    set C := skFinset k \ P₁
    obtain ⟨hP₁_part, hSk_part, hdisj_AB, hdisj_AC⟩ := inter_sdiff_partition P₁ (skFinset k)
    have hcard_BC : B.card = C.card := by
      have h1 : A.card + B.card = k := by rw [← Finset.card_union_of_disjoint hdisj_AB, ← hP₁_part]
      have h2 : A.card + C.card = k := by
        rw [← Finset.card_union_of_disjoint hdisj_AC, ← hSk_part, hSk_card]
      omega
    have hB_ge : ∀ q ∈ B, pkBound k ≤ q := fun q hq => by
      have hqP₁ := (Finset.mem_sdiff.mp hq).1
      have hq_not := (Finset.mem_sdiff.mp hq).2
      obtain ⟨hq_pr, hq_ge5, _⟩ := hP₁_info q hqP₁
      by_contra hlt
      push Not at hlt
      have hlt41 : q < 41 := lt_of_lt_of_le hlt (pkBound_le_41 ⟨k, hk_lt11⟩)
      have hcov := skFinset_cover_small ⟨q, hlt41⟩
      rw [List.all_eq_true] at hcov
      have hstep := hcov k (List.mem_range.mpr hk_lt11)
      have hpb : isPrimeBool q = true := isPrimeBool_of_prime hq_pr
      dsimp only at hstep
      exact hq_not (by simpa [hq_ge5, hpb, hlt] using hstep)
    have hC_lt : ∀ r ∈ C, r ≤ pkBound k := fun r hr =>
      le_of_lt (skFinset_lt_bound ⟨k, hk_lt11⟩ r (Finset.mem_sdiff.mp hr).1)
    have hprod_Sk_le : (∏ r ∈ skFinset k, r) ≤ ∏ q ∈ P₁, q := by
      have hp1 : (∏ r ∈ skFinset k, r) = (∏ r ∈ A, r) * ∏ r ∈ C, r := by
        rw [hSk_part, Finset.prod_union hdisj_AC]
      have hp2 : (∏ q ∈ P₁, q) = (∏ q ∈ A, q) * ∏ q ∈ B, q := by
        rw [hP₁_part, Finset.prod_union hdisj_AB]
      rw [hp1, hp2]
      refine Nat.mul_le_mul_left _ ?_
      calc (∏ r ∈ C, r) ≤ ∏ _ ∈ C, pkBound k := Finset.prod_le_prod hC_lt
        _ = (pkBound k) ^ B.card := by rw [Finset.prod_const, hcard_BC]
        _ = ∏ _ ∈ B, pkBound k := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ B, q := Finset.prod_le_prod hB_ge
    have hsum_P₁_le : (∑ q ∈ P₁, (Z + q - 1) / q) ≤ ∑ r ∈ skFinset k, (Z + r - 1) / r := by
      have hanti : ∀ x y : ℕ, 0 < x → x ≤ y → (Z + y - 1) / y ≤ (Z + x - 1) / x := by
        intro x y hx hxy
        have hy : 0 < y := by omega
        rw [show Z + y - 1 = (Z - 1) + y by omega, show Z + x - 1 = (Z - 1) + x by omega,
          Nat.add_div_right _ hy, Nat.add_div_right _ hx]
        exact Nat.add_le_add_right (Nat.div_le_div_left hxy hx) 1
      have hpk_pos : 0 < pkBound k := pkBound_pos ⟨k, hk_lt11⟩
      have hC_pos : ∀ r ∈ C, 0 < r := fun r hr =>
        skFinset_pos ⟨k, hk_lt11⟩ r (Finset.mem_sdiff.mp hr).1
      have hs1 : (∑ q ∈ P₁, (Z + q - 1) / q) =
          (∑ q ∈ A, (Z + q - 1) / q) + ∑ q ∈ B, (Z + q - 1) / q := by
        rw [hP₁_part, Finset.sum_union hdisj_AB]
      have hs2 : (∑ r ∈ skFinset k, (Z + r - 1) / r) =
          (∑ r ∈ A, (Z + r - 1) / r) + ∑ r ∈ C, (Z + r - 1) / r := by
        rw [hSk_part, Finset.sum_union hdisj_AC]
      rw [hs1, hs2]
      refine Nat.add_le_add_left ?_ _
      calc (∑ q ∈ B, (Z + q - 1) / q)
          ≤ ∑ _ ∈ B, (Z + pkBound k - 1) / pkBound k :=
            Finset.sum_le_sum fun q hq => hanti (pkBound k) q hpk_pos (hB_ge q hq)
        _ = C.card • ((Z + pkBound k - 1) / pkBound k) := by rw [Finset.sum_const, hcard_BC]
        _ = ∑ _ ∈ C, (Z + pkBound k - 1) / pkBound k := (Finset.sum_const _).symm
        _ ≤ ∑ r ∈ C, (Z + r - 1) / r :=
            Finset.sum_le_sum fun r hr => hanti r (pkBound k) (hC_pos r hr) (hC_lt r hr)
    have hsum_Sk_lt : (∑ r ∈ skFinset k, (Z + r - 1) / r) < Z := by
      by_cases hZ43 : 43 ≤ Z
      · have hsub10 : skFinset k ⊆ skFinset 10 := fun r hr => by
          unfold skFinset at hr ⊢
          rw [List.mem_toFinset] at hr ⊢
          have hm := List.mem_of_mem_take hr
          simpa [show pList10.take 10 = pList10 by rfl] using hm
        exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub10) (sk10_sum_lt_of_ge43 hZ43)
      · push Not at hZ43
        have h2W : 2 * (W + 1) ≤ 2 * Q₀ * (Z + 1) := by
          calc 2 * (W + 1) ≤ 2 * (Q₀ * (Z + 1)) := Nat.mul_le_mul_left 2 hW_lt_QZ1
            _ = 2 * Q₀ * (Z + 1) := (mul_assoc _ _ _).symm
        have hL_le : L ≤ 2 * Q₀ * (Z + 1) - 2 := by omega
        have h59_maxL : 59 ≤ 2 * Q₀ * (Z + 1) - 2 := by omega
        have h2Q_lt : 2 * Q₀ * ((pList10.take k).foldl (· * ·) 1) <
            (2 * Q₀ * (Z + 1) - 2) ^ 3 := by
          rw [← skFinset_prod_eq_foldl ⟨k, hk_lt11⟩]
          calc 2 * Q₀ * ∏ r ∈ skFinset k, r
              ≤ 2 * Q₀ * ∏ q ∈ P₁, q := Nat.mul_le_mul_left _ hprod_Sk_le
            _ = 2 * ∏ p ∈ P, p := by rw [hprod_split]; ring
            _ < L ^ 3 := hprod
            _ ≤ (2 * Q₀ * (Z + 1) - 2) ^ 3 := Nat.pow_le_pow_left hL_le 3
        have hchk := checkSubcaseASmall_all ⟨Z, hZ43⟩
        unfold checkSubcaseASmall at hchk
        rw [List.all_eq_true] at hchk
        have hs1 := hchk Q₀ hQ₀_mem
        rw [List.all_eq_true] at hs1
        have hs2 := hs1 k (List.mem_range.mpr hk_lt11)
        dsimp only at hs2
        have hcond : (decide (59 ≤ 2 * Q₀ * (Z + 1) - 2) &&
            decide (2 * Q₀ * (List.foldl (· * ·) 1 (List.take k pList10)) <
              (2 * Q₀ * (Z + 1) - 2) ^ 3)) = true := by
          simp [h59_maxL, h2Q_lt]
        rw [hcond] at hs2
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hs2
        rwa [skFinset_sum_eq_map Z ⟨k, hk_lt11⟩]
    have hbad_union_lt :
        (P₁.biUnion fun q => (Finset.range Z).filter (fun t => t % q = badRes q)).card < Z := by
      calc (P₁.biUnion fun q => (Finset.range Z).filter (fun t => t % q = badRes q)).card
          ≤ ∑ q ∈ P₁, ((Finset.range Z).filter (fun t => t % q = badRes q)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ P₁, (Z + q - 1) / q := Finset.sum_le_sum fun q hq =>
            (filter_mod_card_bounds Z (hP₁_info q hq).1.pos (hbad_lt q hq)).2.2 (by omega)
        _ ≤ ∑ r ∈ skFinset k, (Z + r - 1) / r := hsum_P₁_le
        _ < Z := hsum_Sk_lt
    have hsdiff_pos :
        0 < ((Finset.range Z) \
          (P₁.biUnion fun q => (Finset.range Z).filter (fun t => t % q = badRes q))).card := by
      have := Finset.card_sdiff_add_card_eq_card
        (show (P₁.biUnion fun q => (Finset.range Z).filter (fun t => t % q = badRes q)) ⊆
          Finset.range Z from Finset.biUnion_subset.mpr fun q _ => Finset.filter_subset _ _)
      rw [Finset.card_range] at this; omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hsdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at ht
    push Not at ht
    exact ⟨t, ht.1, fun q hq heq => ht.2 q hq (Finset.mem_filter.mpr ⟨ht.1, heq⟩)⟩
  · -- Subcase B: 11 ≤ P₁.card (Inclusion-Exclusion + Cubing Inequality)
    push Not at hk10
    set good := (Finset.range Z).filter (fun t => ∀ q ∈ P₁, t % q ≠ badRes q)
    set countT : Finset ℕ → ℕ := fun T =>
      ((Finset.range Z).filter (fun t => ∀ q ∈ T, t % q = badRes q)).card
    -- 1. Inclusion-Exclusion identity over ℚ
    have hie : (good.card : ℚ) = ∑ T ∈ P₁.powerset, (-1 : ℚ) ^ T.card * (countT T : ℚ) := by
      have hpt : ∀ t : ℕ,
          (if ∀ q ∈ P₁, t % q ≠ badRes q then (1 : ℚ) else 0) =
            ∑ T ∈ P₁.powerset, (-1 : ℚ) ^ T.card *
              (if ∀ q ∈ T, t % q = badRes q then (1 : ℚ) else 0) := by
        intro t
        have h1 : (if ∀ q ∈ P₁, t % q ≠ badRes q then (1 : ℚ) else 0) =
            ∏ q ∈ P₁, (1 - if t % q = badRes q then (1 : ℚ) else 0) := by
          by_cases hall : ∀ q ∈ P₁, t % q ≠ badRes q
          · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
            exact (Finset.prod_eq_one fun q hq => by
              rw [ite_eq_right_iff.mpr fun h => absurd h (hall q hq), sub_zero]).symm
          · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
            push Not at hall; rcases hall with ⟨q, hq, heq⟩
            exact (Finset.prod_eq_zero hq
              (by rw [ite_eq_left_iff.mpr fun h => absurd heq h, sub_self])).symm
        rw [h1, prod_one_sub_eq_sum_powerset]
        refine Finset.sum_congr rfl fun T _ => congrArg _ ?_
        by_cases hall : ∀ q ∈ T, t % q = badRes q
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          exact Finset.prod_eq_one fun q hq => ite_eq_left_iff.mpr fun h => absurd (hall q hq) h
        · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
          push Not at hall; rcases hall with ⟨q, hq, hne⟩
          exact Finset.prod_eq_zero hq (ite_eq_right_iff.mpr fun h => absurd h hne)
      calc (good.card : ℚ)
          = ∑ t ∈ Finset.range Z, (if ∀ q ∈ P₁, t % q ≠ badRes q then (1 : ℚ) else 0) := by
              simp [good, Finset.sum_boole]
        _ = ∑ t ∈ Finset.range Z, ∑ T ∈ P₁.powerset, (-1 : ℚ) ^ T.card *
              (if ∀ q ∈ T, t % q = badRes q then (1 : ℚ) else 0) :=
              Finset.sum_congr rfl fun t _ => hpt t
        _ = ∑ T ∈ P₁.powerset, ∑ t ∈ Finset.range Z, (-1 : ℚ) ^ T.card *
              (if ∀ q ∈ T, t % q = badRes q then (1 : ℚ) else 0) := Finset.sum_comm
        _ = ∑ T ∈ P₁.powerset, (-1 : ℚ) ^ T.card * (countT T : ℚ) := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [← Finset.mul_sum]; simp [countT, Finset.sum_boole]
    -- 2. CRT residue bound for every T ⊆ P₁
    have hT_bound : ∀ T ∈ P₁.powerset,
        (-1 : ℚ) ^ T.card * ((Z : ℚ) * ∏ q ∈ T, ((1 : ℚ) / q)) -
          (if T = ∅ then 0 else 1) ≤ (-1 : ℚ) ^ T.card * (countT T : ℚ) := by
      intro T hT
      have hT_sub : T ⊆ P₁ := Finset.mem_powerset.mp hT
      rcases eq_or_ne T ∅ with rfl | hT_ne
      · simp [countT]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hT_ne]
        obtain ⟨R, hR_lt, hR_iff⟩ := crt_finset_primes
          (fun q hq => (hP₁_info q (hT_sub hq)).1) badRes (fun q hq => hbad_lt q (hT_sub hq))
        set d := ∏ q ∈ T, q
        have hd_pos : 0 < d := Finset.prod_pos fun q hq => (hP₁_info q (hT_sub hq)).1.pos
        have hcount_eq : countT T = ((Finset.range Z).filter (fun t => t % d = R)).card := by
          dsimp [countT]; congr 1; ext t; simp [hR_iff t]
        obtain ⟨hlo, hhi, _⟩ := filter_mod_card_bounds Z hd_pos hR_lt
        rw [← hcount_eq] at hlo hhi
        have hprod_inv : (∏ q ∈ T, ((1 : ℚ) / q)) = 1 / (d : ℚ) := by
          dsimp [d]; rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hprod_inv, mul_one_div]
        have hd_rat : (0 : ℚ) < d := by exact_mod_cast hd_pos
        have hlo_q : (Z : ℚ) / d - 1 ≤ (countT T : ℚ) := by
          have hdiv_mod : d * (Z / d) + Z % d = Z := Nat.div_add_mod Z d
          have hmod_lt : Z % d < d := Nat.mod_lt Z hd_pos
          have h1 : (Z : ℚ) - d ≤ (d : ℚ) * (Z / d : ℕ) := by
            have : Z ≤ d * (Z / d) + d := by omega
            have hq : (Z : ℚ) ≤ ((d * (Z / d) + d : ℕ) : ℚ) := by exact_mod_cast this
            push_cast at hq; linarith
          have h2 : (Z : ℚ) / d - 1 ≤ ((Z / d : ℕ) : ℚ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hd_rat]; linarith
          exact le_trans h2 (by exact_mod_cast hlo)
        have hhi_q : (countT T : ℚ) ≤ (Z : ℚ) / d + 1 := by
          have h1 : (d : ℚ) * (Z / d : ℕ) ≤ Z := by
            exact_mod_cast Nat.mul_div_le Z d
          have h2 : ((Z / d : ℕ) : ℚ) ≤ (Z : ℚ) / d := (le_div_iff₀ hd_rat).mpr (by linarith)
          have h3 : (countT T : ℚ) ≤ ((Z / d : ℕ) : ℚ) + 1 := by exact_mod_cast hhi
          linarith
        rcases Nat.even_or_odd T.card with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hsign : (-1 : ℚ) ^ T.card = 1 := by rw [hm, pow_add, ← mul_pow]; norm_num
          rw [hsign]; linarith
        · have hsign : (-1 : ℚ) ^ T.card = -1 := by rw [hm, pow_add, pow_mul]; norm_num
          rw [hsign]; linarith
    have hsum_ie :
        (Z : ℚ) * (∏ q ∈ P₁, (1 - (1 : ℚ) / q)) - ((2 ^ P₁.card : ℕ) - 1) ≤ (good.card : ℚ) := by
      have hsum_err :
          (∑ T ∈ P₁.powerset, (if T = ∅ then (0 : ℚ) else 1)) = (2 ^ P₁.card : ℕ) - 1 := by
        have hmem_emp : (∅ : Finset ℕ) ∈ P₁.powerset := Finset.empty_mem_powerset P₁
        rw [← Finset.add_sum_erase _ _ hmem_emp, ite_eq_left_iff.mpr fun h => absurd rfl h,
          zero_add,
          Finset.sum_congr rfl fun T hT =>
            ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hT),
          Finset.sum_const, Finset.card_erase_of_mem hmem_emp, Finset.card_powerset, nsmul_one,
          Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_one]
      have hmain :
          (∑ T ∈ P₁.powerset, (-1 : ℚ) ^ T.card * ((Z : ℚ) * ∏ q ∈ T, ((1 : ℚ) / q))) =
            (Z : ℚ) * ∏ q ∈ P₁, (1 - (1 : ℚ) / q) := by
        rw [prod_one_sub_eq_sum_powerset, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
      rw [hie, ← hmain, ← hsum_err, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hT_bound
    -- 3. Cubing inequality: 2^|P₁| * ∏ q < Z * ∏ (q - 1)
    set A := P₁ ∩ s11Finset
    set B := P₁ \ s11Finset
    set C := s11Finset \ P₁
    obtain ⟨hP₁_part, hS11_part, hdisj_AB, hdisj_AC⟩ := inter_sdiff_partition P₁ s11Finset
    have hcard_CB : C.card ≤ B.card := by
      have h1 : A.card + B.card = P₁.card := by
        rw [← Finset.card_union_of_disjoint hdisj_AB, ← hP₁_part]
      have h2 : A.card + C.card = 11 := by
        rw [← Finset.card_union_of_disjoint hdisj_AC, ← hS11_part, s11_card]
      omega
    have hB_each : ∀ q ∈ B, 40 * q ^ 2 ≤ (q - 1) ^ 3 := fun q hq => by
      have hqP₁ := (Finset.mem_sdiff.mp hq).1
      have hq_not := (Finset.mem_sdiff.mp hq).2
      obtain ⟨hq_pr, hq_ge5, _⟩ := hP₁_info q hqP₁
      have hq43 : 43 ≤ q := by
        by_contra hlt; push Not at hlt
        have hpb := isPrimeBool_of_prime hq_pr
        exact hq_not (s11_cover_lt43 ⟨q, hlt⟩ (by simp [hq_ge5, hpb]))
      set d := q - 43
      have hq_eq : q = 43 + d := by omega
      have hq1_eq : q - 1 = 42 + d := by omega
      have hid : (42 + d) ^ 3 = 40 * (43 + d) ^ 2 + (128 + 1852 * d + 86 * d ^ 2 + d ^ 3) := by
        ring
      rw [hq1_eq, hq_eq, hid]; omega
    have hC_each : ∀ r ∈ C, (r - 1) ^ 3 ≤ 40 * r ^ 2 := fun r hr =>
      s11_upper_each r (Finset.mem_sdiff.mp hr).1
    have hcube_P₁ : 486 * 8 ^ P₁.card * (∏ q ∈ P₁, q ^ 2) < ∏ q ∈ P₁, (q - 1) ^ 3 := by
      have hS11_ub : (∏ r ∈ s11Finset, (r - 1) ^ 3) ≤
          (∏ q ∈ A, (q - 1) ^ 3) * (5 ^ C.card * 8 ^ C.card * ∏ r ∈ C, r ^ 2) := by
        rw [hS11_part, Finset.prod_union hdisj_AC]
        refine Nat.mul_le_mul_left _ ?_
        calc (∏ r ∈ C, (r - 1) ^ 3) ≤ ∏ r ∈ C, (40 * r ^ 2) := Finset.prod_le_prod hC_each
          _ = 40 ^ C.card * ∏ r ∈ C, r ^ 2 := by rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = 5 ^ C.card * 8 ^ C.card * ∏ r ∈ C, r ^ 2 := by rw [← mul_pow]; norm_num
      have hS11_lb :
          486 * 8 ^ A.card * (∏ q ∈ A, q ^ 2) * (8 ^ C.card * ∏ r ∈ C, r ^ 2) <
            (∏ q ∈ A, (q - 1) ^ 3) * 5 ^ C.card * (8 ^ C.card * ∏ r ∈ C, r ^ 2) := by
        have h11 : 11 = A.card + C.card := by
          rw [← s11_card, hS11_part, Finset.card_union_of_disjoint hdisj_AC]
        calc 486 * 8 ^ A.card * (∏ q ∈ A, q ^ 2) * (8 ^ C.card * ∏ r ∈ C, r ^ 2)
            = 486 * 8 ^ 11 * ∏ r ∈ s11Finset, r ^ 2 := by
                rw [h11, pow_add, hS11_part, Finset.prod_union hdisj_AC]; ring
          _ < ∏ r ∈ s11Finset, (r - 1) ^ 3 := s11_prod_cube_gt
          _ ≤ (∏ q ∈ A, (q - 1) ^ 3) * (5 ^ C.card * 8 ^ C.card * ∏ r ∈ C, r ^ 2) := hS11_ub
          _ = (∏ q ∈ A, (q - 1) ^ 3) * 5 ^ C.card * (8 ^ C.card * ∏ r ∈ C, r ^ 2) := by ring
      have hA_step : 486 * 8 ^ A.card * (∏ q ∈ A, q ^ 2) < (∏ q ∈ A, (q - 1) ^ 3) * 5 ^ C.card :=
        Nat.lt_of_mul_lt_mul_right hS11_lb
      have hB_pos : 0 < 8 ^ B.card * ∏ q ∈ B, q ^ 2 :=
        Nat.mul_pos (pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
          (Finset.prod_pos fun q hq => by
            have := (hP₁_info q (Finset.mem_sdiff.mp hq).1).1.pos; positivity)
      have hB_lb : 5 ^ B.card * (8 ^ B.card * ∏ q ∈ B, q ^ 2) ≤ ∏ q ∈ B, (q - 1) ^ 3 := by
        calc 5 ^ B.card * (8 ^ B.card * ∏ q ∈ B, q ^ 2)
            = 40 ^ B.card * ∏ q ∈ B, q ^ 2 := by rw [← mul_assoc, ← mul_pow]; norm_num
          _ = ∏ q ∈ B, (40 * q ^ 2) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ ∏ q ∈ B, (q - 1) ^ 3 := Finset.prod_le_prod hB_each
      have hP1_card_eq : P₁.card = A.card + B.card := by
        rw [hP₁_part, Finset.card_union_of_disjoint hdisj_AB]
      calc 486 * 8 ^ P₁.card * ∏ q ∈ P₁, q ^ 2
          = (486 * 8 ^ A.card * ∏ q ∈ A, q ^ 2) * (8 ^ B.card * ∏ q ∈ B, q ^ 2) := by
              rw [hP1_card_eq, pow_add, hP₁_part, Finset.prod_union hdisj_AB]; ring
        _ < ((∏ q ∈ A, (q - 1) ^ 3) * 5 ^ C.card) * (8 ^ B.card * ∏ q ∈ B, q ^ 2) :=
              Nat.mul_lt_mul_of_pos_right hA_step hB_pos
        _ ≤ ((∏ q ∈ A, (q - 1) ^ 3) * 5 ^ B.card) * (8 ^ B.card * ∏ q ∈ B, q ^ 2) :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcard_CB))
        _ = (∏ q ∈ A, (q - 1) ^ 3) * (5 ^ B.card * (8 ^ B.card * ∏ q ∈ B, q ^ 2)) := by ring
        _ ≤ (∏ q ∈ A, (q - 1) ^ 3) * ∏ q ∈ B, (q - 1) ^ 3 := Nat.mul_le_mul_left _ hB_lb
        _ = ∏ q ∈ P₁, (q - 1) ^ 3 := by rw [hP₁_part, Finset.prod_union hdisj_AB]
    have hprod_lt_486Z3 : (∏ q ∈ P₁, q) < 486 * Z ^ 3 := by
      have hL_lt : L < 3 * Q₀ * Z := by
        have h1 : L ≤ 2 * W := by omega
        have h2W : 2 * W < 2 * (Q₀ * (Z + 1)) := Nat.mul_lt_mul_of_pos_left hW_lt_QZ1 (by decide)
        have h2 : 2 * (Z + 1) ≤ 3 * Z := by omega
        have h3 : 2 * (Q₀ * (Z + 1)) ≤ 3 * Q₀ * Z := by
          calc 2 * (Q₀ * (Z + 1)) = Q₀ * (2 * (Z + 1)) := by ring
            _ ≤ Q₀ * (3 * Z) := Nat.mul_le_mul_left Q₀ h2
            _ = 3 * Q₀ * Z := by ring
        omega
      have hcube_L : L ^ 3 < 27 * Q₀ ^ 3 * Z ^ 3 := by
        calc L ^ 3 < (3 * Q₀ * Z) ^ 3 := Nat.pow_lt_pow_left hL_lt (by decide)
          _ = 27 * Q₀ ^ 3 * Z ^ 3 := by ring
      have h2Q_lt : 2 * Q₀ * (∏ q ∈ P₁, q) < 2 * Q₀ * (486 * Z ^ 3) := by
        have hQ2 : 27 * Q₀ ^ 2 ≤ 972 := by
          have hmem := hQ₀_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h <;> (rw [h]; norm_num)
        calc 2 * Q₀ * ∏ q ∈ P₁, q = 2 * ∏ p ∈ P, p := by rw [hprod_split]; ring
          _ < L ^ 3 := hprod
          _ < 27 * Q₀ ^ 3 * Z ^ 3 := hcube_L
          _ = Q₀ * (27 * Q₀ ^ 2) * Z ^ 3 := by ring
          _ ≤ Q₀ * 972 * Z ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Q₀ hQ2)
          _ = 2 * Q₀ * (486 * Z ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2Q_lt
    have hnat_ineq : 2 ^ P₁.card * (∏ q ∈ P₁, q) < Z * ∏ q ∈ P₁, (q - 1) := by
      have hcube_both :
          486 * (2 ^ P₁.card * ∏ q ∈ P₁, q) ^ 3 < 486 * (Z * ∏ q ∈ P₁, (q - 1)) ^ 3 := by
        have hpos_lhs : 0 < 486 * 8 ^ P₁.card * ∏ q ∈ P₁, q ^ 2 :=
          Nat.mul_pos (Nat.mul_pos (by decide) (pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide))))
            (Finset.prod_pos fun q hq => pow_pos (hP₁_info q hq).1.pos 2)
        calc 486 * (2 ^ P₁.card * ∏ q ∈ P₁, q) ^ 3
            = (486 * 8 ^ P₁.card * ∏ q ∈ P₁, q ^ 2) * ∏ q ∈ P₁, q := by
                rw [mul_pow, ← pow_mul, show 2 ^ (P₁.card * 3) = 8 ^ P₁.card by
                  rw [mul_comm, pow_mul]; norm_num, Finset.prod_pow]
                ring
          _ < (486 * 8 ^ P₁.card * ∏ q ∈ P₁, q ^ 2) * (486 * Z ^ 3) :=
                Nat.mul_lt_mul_of_pos_left hprod_lt_486Z3 hpos_lhs
          _ < (∏ q ∈ P₁, (q - 1) ^ 3) * (486 * Z ^ 3) :=
                Nat.mul_lt_mul_of_pos_right hcube_P₁ (by positivity)
          _ = 486 * (Z * ∏ q ∈ P₁, (q - 1)) ^ 3 := by
                rw [mul_pow, Finset.prod_pow]; ring
      have hcube_lt := Nat.lt_of_mul_lt_mul_left hcube_both
      by_contra hle; push Not at hle
      exact absurd (Nat.pow_le_pow_left hle 3) (not_le_of_gt hcube_lt)
    have hgood_pos : (0 : ℚ) < (good.card : ℚ) := by
      have hprod_q_pos : (0 : ℚ) < ∏ q ∈ P₁, (q : ℚ) :=
        Finset.prod_pos fun q hq => by exact_mod_cast (hP₁_info q hq).1.pos
      have hprod_sub :
          (∏ q ∈ P₁, (1 - (1 : ℚ) / q)) = (∏ q ∈ P₁, ((q - 1 : ℕ) : ℚ)) / ∏ q ∈ P₁, (q : ℚ) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq1 : 1 ≤ q := (hP₁_info q hq).1.pos
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hP₁_info q hq).1.ne_zero
        rw [Nat.cast_sub hq1, Nat.cast_one, sub_div, div_self hq0]
      have hrat_gt : ((2 ^ P₁.card : ℕ) : ℚ) < (Z : ℚ) * ∏ q ∈ P₁, (1 - (1 : ℚ) / q) := by
        rw [hprod_sub, ← mul_div_assoc, lt_div_iff₀ hprod_q_pos]
        have hcast : ((2 ^ P₁.card * ∏ q ∈ P₁, q : ℕ) : ℚ) <
            ((Z * ∏ q ∈ P₁, (q - 1) : ℕ) : ℚ) := by exact_mod_cast hnat_ineq
        simpa [Nat.cast_mul, Nat.cast_prod] using hcast
      linarith
    have hcard_pos : 0 < good.card := by exact_mod_cast hgood_pos
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩

end Papers.arxiv_2102_10876
