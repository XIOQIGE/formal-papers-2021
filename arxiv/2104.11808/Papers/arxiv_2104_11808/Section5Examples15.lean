module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Defs
public import Papers.arxiv_2104_11808.Section5MajClone

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 & Appendix C Examples (Part 3): Example 5.15 (`example:noEZmajority`)

This module formalizes Example 5.15 (`Sec5-MinimalTaylor.tex:366-383`, `AppC-Sec5.tex:1030-1046`):
the 4-element minimal Taylor algebra `(ZMod 4; g)` with congruence `α` (`{0, 2}, {1, 3}`) where
every pair in distinct `α`-blocks is a minimal majority edge witnessed by `α` (not equality).

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

public section

/-! ### Shared `ZMod 4` Coordinates -/

/-- Parity map `ZMod 4 → Bool` with fibers `{0, 2}` (`false`) and `{1, 3}` (`true`). -/
@[expose] def zmod4Parity (z : ZMod 4) : Bool := decide (z = 1 ∨ z = 3)

/-- High bit `ZMod 4 → ZMod 2` separating `{0, 1}` (`0`) from `{2, 3}` (`1`). -/
@[expose] def zmod4HighBit (z : ZMod 4) : ZMod 2 := if z = 0 ∨ z = 1 then 0 else 1

theorem zmod4_eq_of_parity_highBit {x y : ZMod 4}
    (hp : zmod4Parity x = zmod4Parity y) (hb : zmod4HighBit x = zmod4HighBit y) : x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; revert hp hb; decide)

/-- Every 5-ary cyclic operation `g ∈ majClone.ops 5` returns `true` on 3 trues and 2 falses. -/
private theorem majClone_cyclic5_three {g : (Fin 5 → Bool) → Bool}
    (hg : g ∈ majClone.ops 5) (hcyc : IsCyclic g) :
    g ![true, true, true, false, false] = true := by
  obtain ⟨_, hmono, hsd⟩ := mem_majClone_iff.mp hg
  by_contra hne
  have hf : g ![true, true, true, false, false] = false := by
    cases h : g ![true, true, true, false, false] <;> simp_all
  have hdual : g ![false, false, false, true, true] = true := by
    have h1 := hsd ![true, true, true, false, false]
    have harg : (fun i : Fin 5 => !((![true, true, true, false, false] : Fin 5 → Bool) i)) =
        ![false, false, false, true, true] := by ext i; fin_cases i <;> rfl
    rw [harg, hf] at h1; exact h1
  have hshift1 := hcyc ![false, false, false, true, true]
  have hshift2 := hcyc (fun i => (![false, false, false, true, true] : Fin 5 → Bool) (cycShift i))
  have hshift3 := hcyc (fun i =>
    (![false, false, false, true, true] : Fin 5 → Bool) (cycShift (cycShift i)))
  have h2t : g ![true, true, false, false, false] = true := by
    have harg : (fun i : Fin 5 =>
        (![false, false, false, true, true] : Fin 5 → Bool)
          (cycShift (cycShift (cycShift i)))) = ![true, true, false, false, false] := by
      ext i; fin_cases i <;> decide
    rw [← harg, ← hshift3, ← hshift2, ← hshift1]; exact hdual
  have hle : g ![true, true, true, false, false] = true :=
    hmono ![true, true, false, false, false] ![true, true, true, false, false]
      (fun i hi => by fin_cases i <;> simp_all) h2t
  rw [hf] at hle; exact Bool.noConfusion hle

/-- For any 5-ary cyclic `g ∈ majClone.ops 5`, the minor `g(x, x, y, y, z)` is `majBoolOp`. -/
theorem majClone_cyclic5_minor_maj {g : (Fin 5 → Bool) → Bool}
    (hg : g ∈ majClone.ops 5) (hcyc : IsCyclic g) :
    ∀ u : Fin 3 → Bool, g (u ∘ ![0, 0, 1, 1, 2]) = FinAlg.majBoolOp u := by
  obtain ⟨_, hmono, hsd⟩ := mem_majClone_iff.mp hg
  have h3 := majClone_cyclic5_three hg hcyc
  have hshift : ∀ (x : Fin 5 → Bool) (k : ℕ),
      g (fun j : Fin 5 => x ⟨(j.1 + k) % 5, Nat.mod_lt _ (by decide)⟩) = g x := by
    intro x k
    induction k with
    | zero => congr 1; funext j; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
    | succ k ih =>
      rw [← ih]; conv_rhs => rw [hcyc]
      congr 1; funext j; congr 1; apply Fin.ext
      dsimp only; rw [cycShift_val]; symm
      calc ((j.1 + 1) % 5 + k) % 5
          = ((j.1 + 1) % 5 % 5 + k % 5) % 5 := Nat.add_mod _ _ _
        _ = ((j.1 + 1) % 5 + k % 5) % 5 := by rw [Nat.mod_mod]
        _ = (j.1 + 1 + k) % 5 := (Nat.add_mod _ _ _).symm
        _ = (j.1 + (k + 1)) % 5 := by congr 1; omega
  have hTTFT : g ![true, true, false, false, true] = true := by
    have h1 := hshift ![true, true, true, false, false] 1
    have harg : (fun j : Fin 5 => (![true, true, true, false, false] : Fin 5 → Bool)
        ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) = ![true, true, false, false, true] := by
      ext j; fin_cases j <;> decide
    rw [harg, h3] at h1; exact h1
  have hFFTT : g ![false, false, true, true, true] = true := by
    have h1 := hshift ![true, true, true, false, false] 3
    have harg : (fun j : Fin 5 => (![true, true, true, false, false] : Fin 5 → Bool)
        ⟨(j.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩) = ![false, false, true, true, true] := by
      ext j; fin_cases j <;> decide
    rw [harg, h3] at h1; exact h1
  have hTTTTF : g ![true, true, true, true, false] = true :=
    hmono ![true, true, true, false, false] ![true, true, true, true, false]
      (fun i hi => by fin_cases i <;> simp_all) h3
  have hTTT : g (fun _ => true) = true := isIdempotent_of_monotone_selfDual hmono hsd true
  have hFFF : g (fun _ => false) = false := isIdempotent_of_monotone_selfDual hmono hsd false
  have hdual_eq : ∀ x : Fin 5 → Bool, g (fun i => !(x i)) = true → g x = false := fun x h => by
    have h1 := hsd x; rw [h] at h1
    cases hv : g x
    · rfl
    · rw [hv] at h1; exact Bool.noConfusion h1
  intro u
  have hu : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
  rw [hu]
  cases ha : u 0 <;> cases hb : u 1 <;> cases hc : u 2
  · change g _ = false; convert hFFF using 1; congr 1; ext i; fin_cases i <;> rfl
  · change g _ = false
    exact hdual_eq _ (by convert hTTTTF using 1; congr 1; ext i; fin_cases i <;> decide)
  · change g _ = false
    exact hdual_eq _ (by convert hTTFT using 1; congr 1; ext i; fin_cases i <;> decide)
  · change g _ = true; convert hFFTT using 1; congr 1; ext i; fin_cases i <;> rfl
  · change g _ = false
    exact hdual_eq _ (by convert hFFTT using 1; congr 1; ext i; fin_cases i <;> decide)
  · change g _ = true; convert hTTFT using 1; congr 1; ext i; fin_cases i <;> rfl
  · change g _ = true; convert hTTTTF using 1; congr 1; ext i; fin_cases i <;> rfl
  · change g _ = true; convert hTTT using 1; congr 1; ext i; fin_cases i <;> rfl

/-- Any 5-ary cyclic affine combination over `ZMod m` (`m = 2` or `4`) has all coefficients `1`. -/
theorem zmod_cyclic5_all_one {m : ℕ} (hm : m = 2 ∨ m = 4) (c : Fin 5 → ZMod m)
    (hsum : (∑ i, c i) = 1) (hrot : ∀ i : Fin 5, c i = c (cycShift i)) :
    ∀ i : Fin 5, c i = 1 := by
  have hall : ∀ i : Fin 5, c i = c 0 := fun i => by
    fin_cases i
    · rfl
    · exact (hrot 0).symm
    · exact (hrot 1).symm.trans (hrot 0).symm
    · exact (hrot 2).symm.trans ((hrot 1).symm.trans (hrot 0).symm)
    · exact (hrot 3).symm.trans ((hrot 2).symm.trans ((hrot 1).symm.trans (hrot 0).symm))
  have h5 : 5 * c 0 = 1 := by
    have := hsum; simp_rw [hall] at this
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rcases hm with rfl | rfl
  · have hc0 : c 0 = 1 := by
      generalize hv : c 0 = z at h5 ⊢
      fin_cases z <;> first | rfl | (exfalso; revert h5; decide)
    intro i; rw [hall i, hc0]
  · have hc0 : c 0 = 1 := by
      generalize hv : c 0 = z at h5 ⊢
      fin_cases z <;> first | rfl | (exfalso; revert h5; decide)
    intro i; rw [hall i, hc0]

/-! ### Example 5.15 (`Sec5-MinimalTaylor.tex:366-383`, `AppC-Sec5.tex:1030-1046`) -/

/-- Symmetric ternary operation `g` on `ZMod 4` from Example 5.15. -/
@[expose] def ex515_g (x : Fin 3 → ZMod 4) : ZMod 4 :=
  if x 0 = x 1 then
    if x 2 = x 0 ∨ x 2 = x 0 + 1 then x 0 else x 0 + 2
  else if x 0 = x 2 then
    if x 1 = x 0 ∨ x 1 = x 0 + 1 then x 0 else x 0 + 2
  else if x 1 = x 2 then
    if x 0 = x 1 ∨ x 0 = x 1 + 1 then x 1 else x 1 + 2
  else
    1 - (x 0 + x 1 + x 2)

/-- Four-element algebra `(ZMod 4; g)` from Example 5.15. -/
@[expose] def ex515_alg : FinAlg (AlgSignature.single 3 (by decide)) (ZMod 4) :=
  FinAlg.ofOp (by decide : 0 < 3) ex515_g

/-- Direction bit on `S = {(x, y) | y = x ± 1}`: `0` for `y = x + 1`, `1` for `y = x + 3`. -/
private def ex515_dir (p : ZMod 4 × ZMod 4) : ZMod 2 :=
  if p.2 = p.1 + 1 then 0 else 1

/-- Conjugate operation `f'(x, y, z) = -g(-x, -y, -z)` of Example 5.15. -/
private def ex515_g' (x : Fin 3 → ZMod 4) : ZMod 4 := -ex515_g (fun i => -(x i))

private theorem ex515_idempotent : ex515_alg.IsIdempotent := fun s a => by
  cases s; change ex515_g (fun _ => a) = a; revert a; decide

private theorem ex515_isTaylor : ex515_alg.IsTaylor := by
  have hg_cyc : IsCyclic ex515_g := fun x => by
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    have hxs : (fun i : Fin 3 => x (cycShift i)) = ![x 1, x 2, x 0] := by
      ext i; fin_cases i <;> rfl
    rw [hxs]; conv_lhs => rw [hx]
    have h : ∀ a b c : ZMod 4, ex515_g ![a, b, c] = ex515_g ![b, c, a] := by decide
    exact h (x 0) (x 1) (x 2)
  exact (thm_cyclic ex515_idempotent).1.mpr
    ⟨3, by decide, ex515_g, ex515_alg.interp_mem_clone PUnit.unit, hg_cyc⟩

private theorem ex515_g_shift (x : Fin 3 → ZMod 4) (k : ZMod 4) :
    ex515_g (fun i => x i + k) = ex515_g x + k := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h : ∀ a b c k : ZMod 4, ex515_g (fun i => (![a, b, c] : Fin 3 → ZMod 4) i + k) =
      ex515_g ![a, b, c] + k := by decide
  exact h (x 0) (x 1) (x 2) k

private theorem ex515_g_par (x : Fin 3 → ZMod 4) :
    zmod4Parity (ex515_g x) = FinAlg.majBoolOp (fun i => zmod4Parity (x i)) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h : ∀ a b c : ZMod 4, zmod4Parity (ex515_g ![a, b, c]) =
      FinAlg.majBoolOp (fun i => zmod4Parity ((![a, b, c] : Fin 3 → ZMod 4) i)) := by decide
  exact h (x 0) (x 1) (x 2)

private theorem ex515_g_blk (x : Fin 3 → ZMod 4) (p : Bool) (hp : ∀ i, zmod4Parity (x i) = p) :
    zmod4HighBit (ex515_g x) =
      zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  rw [hx]
  have h : ∀ (p : Bool) (a b c : ZMod 4),
      zmod4Parity a = p → zmod4Parity b = p → zmod4Parity c = p →
      zmod4HighBit (ex515_g ![a, b, c]) =
        zmod4HighBit a + zmod4HighBit b + zmod4HighBit c := by decide
  exact h p (x 0) (x 1) (x 2) h0 h1 h2

private theorem ex515_g_S_aux : ∀ (a1 a2 : ZMod 4) (d0 d1 d2 : Bool),
    let x : Fin 3 → ZMod 4 := ![0, a1, a2]
    let y : Fin 3 → ZMod 4 :=
      ![if d0 then 1 else 3, a1 + if d1 then 1 else 3, a2 + if d2 then 1 else 3]
    (ex515_g y = ex515_g x + 1 ∨ ex515_g y = ex515_g x + 3) ∧
    ex515_dir (ex515_g x, ex515_g y) =
      ex515_dir (x 0, y 0) + ex515_dir (x 1, y 1) + ex515_dir (x 2, y 2) := by
  decide

private theorem ex515_g_S (x y : Fin 3 → ZMod 4) (hxy : ∀ i, y i = x i + 1 ∨ y i = x i + 3) :
    (ex515_g y = ex515_g x + 1 ∨ ex515_g y = ex515_g x + 3) ∧
    ex515_dir (ex515_g x, ex515_g y) =
      ex515_dir (x 0, y 0) + ex515_dir (x 1, y 1) + ex515_dir (x 2, y 2) := by
  let x' : Fin 3 → ZMod 4 := fun i => x i + (-x 0)
  let y' : Fin 3 → ZMod 4 := fun i => y i + (-x 0)
  have hdir_sh : ∀ a b k : ZMod 4, ex515_dir (a + k, b + k) = ex515_dir (a, b) := by decide
  have hx' : x' = ![0, x' 1, x' 2] := by
    ext i; fin_cases i
    · change x 0 + -x 0 = 0; simp
    · rfl
    · rfl
  have hxy' : ∀ i : Fin 3, y' i = x' i + 1 ∨ y' i = x' i + 3 := fun i => by
    rcases hxy i with h | h <;> [left; right] <;> (dsimp only [x', y']; rw [h]; ring)
  have h0 := hxy' 0; have h1 := hxy' 1; have h2 := hxy' 2
  have hx'0 : x' 0 = 0 := by change x 0 + -x 0 = 0; simp
  rw [hx'0, zero_add, zero_add] at h0
  obtain ⟨d0, hd0⟩ : ∃ d0 : Bool, y' 0 = if d0 then 1 else 3 :=
    h0.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨d1, hd1⟩ : ∃ d1 : Bool, y' 1 = x' 1 + if d1 then 1 else 3 :=
    h1.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨d2, hd2⟩ : ∃ d2 : Bool, y' 2 = x' 2 + if d2 then 1 else 3 :=
    h2.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  have hy' : y' =
      ![if d0 then 1 else 3, x' 1 + if d1 then 1 else 3, x' 2 + if d2 then 1 else 3] := by
    ext i; fin_cases i; exacts [hd0, hd1, hd2]
  have hmain : (ex515_g y' = ex515_g x' + 1 ∨ ex515_g y' = ex515_g x' + 3) ∧
      ex515_dir (ex515_g x', ex515_g y') =
        ex515_dir (x' 0, y' 0) + ex515_dir (x' 1, y' 1) + ex515_dir (x' 2, y' 2) := by
    rw [hx', hy']; exact ex515_g_S_aux (x' 1) (x' 2) d0 d1 d2
  rw [ex515_g_shift x (-x 0), ex515_g_shift y (-x 0), hdir_sh] at hmain
  have hdirs : ∀ i : Fin 3, ex515_dir (x' i, y' i) = ex515_dir (x i, y i) := fun i => hdir_sh _ _ _
  rw [hdirs 0, hdirs 1, hdirs 2] at hmain
  refine ⟨?_, hmain.2⟩
  rcases hmain.1 with h | h
  · left; exact add_right_cancel (by rw [h]; ring)
  · right; exact add_right_cancel (by rw [h]; ring)

private theorem ex515_term_shift {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4}
    (hf : ex515_alg.TermOp n f) (x : Fin n → ZMod 4) (k : ZMod 4) :
    f (fun i => x i + k) = f x + k := by
  induction hf with
  | proj i => rfl
  | @comp s _ _ gs _ ih =>
    cases s
    change ex515_g (fun r : Fin 3 => gs r (fun i => x i + k)) =
      ex515_g (fun r : Fin 3 => gs r x) + k
    have harg : (fun r : Fin 3 => gs r (fun i => x i + k)) = fun r : Fin 3 => gs r x + k :=
      funext fun r => ih r x
    rw [harg]; exact ex515_g_shift _ k

private theorem ex515_term_par {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4}
    (hf : ex515_alg.TermOp n f) :
    ∃ gB : (Fin n → Bool) → Bool, gB ∈ majClone.ops n ∧
      ∀ x : Fin n → ZMod 4, zmod4Parity (f x) = gB (fun i => zmod4Parity (x i)) := by
  induction hf with
  | proj i => exact ⟨fun u => u i, majClone.proj i, fun _ => rfl⟩
  | @comp s _ hn gs _ ih =>
    cases s; let ih3 : ∀ r : Fin 3, _ := ih; choose gBs hgBs hge using ih3
    refine ⟨fun u => FinAlg.majBoolOp (fun r => gBs r u),
      majClone.comp (by decide) hn
        ((FinAlg.ofOp (by decide : 0 < 3) FinAlg.majBoolOp).interp_mem_clone PUnit.unit) hgBs,
      fun x => ?_⟩
    change zmod4Parity (ex515_g (fun r => gs r x)) = _
    rw [ex515_g_par]; congr 1; funext r; exact hge r x

private theorem ex515_term_blk {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4}
    (hf : ex515_alg.TermOp n f) :
    ∃ c : Fin n → ZMod 2, (∑ i, c i) = 1 ∧
      ∀ (x : Fin n → ZMod 4) (p : Bool), (∀ i, zmod4Parity (x i) = p) →
        zmod4Parity (f x) = p ∧ zmod4HighBit (f x) = ∑ i, c i * zmod4HighBit (x i) := by
  induction hf with
  | proj i =>
    exact ⟨fun j => if j = i then 1 else 0, by simp, fun x p hp => ⟨hp i, by simp⟩⟩
  | @comp s _ _ gs _ ih =>
    cases s; let ih3 : ∀ r : Fin 3, _ := ih
    choose cs hcs hce using ih3
    refine ⟨fun i => cs 0 i + cs 1 i + cs 2 i, ?_, fun x p hp => ?_⟩
    · simp_rw [Finset.sum_add_distrib, hcs]; decide
    · have hp' : ∀ r : Fin 3, zmod4Parity (gs r x) = p := fun r => (hce r x p hp).1
      refine ⟨?_, ?_⟩
      · change zmod4Parity (ex515_g (fun r => gs r x)) = p
        rw [ex515_g_par]; simp_rw [hp']; cases p <;> decide
      · change zmod4HighBit (ex515_g (fun r => gs r x)) = _
        rw [ex515_g_blk _ p hp', (hce 0 x p hp).2, (hce 1 x p hp).2, (hce 2 x p hp).2]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring

private theorem ex515_term_S {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4}
    (hf : ex515_alg.TermOp n f) :
    ∃ c : Fin n → ZMod 2, (∑ i, c i) = 1 ∧
      ∀ x y : Fin n → ZMod 4, (∀ i, y i = x i + 1 ∨ y i = x i + 3) →
        (f y = f x + 1 ∨ f y = f x + 3) ∧
        ex515_dir (f x, f y) = ∑ i, c i * ex515_dir (x i, y i) := by
  induction hf with
  | proj i =>
    exact ⟨fun j => if j = i then 1 else 0, by simp, fun x y hxy => ⟨hxy i, by simp⟩⟩
  | @comp s _ _ gs _ ih =>
    cases s; let ih3 : ∀ r : Fin 3, _ := ih
    choose cs hcs hce using ih3
    refine ⟨fun i => cs 0 i + cs 1 i + cs 2 i, ?_, fun x y hxy => ?_⟩
    · simp_rw [Finset.sum_add_distrib, hcs]; decide
    · obtain ⟨hpm, hdir⟩ :=
        ex515_g_S (fun r => gs r x) (fun r => gs r y) fun r => (hce r x y hxy).1
      refine ⟨hpm, ?_⟩
      change ex515_dir (ex515_g (fun r => gs r x), ex515_g (fun r => gs r y)) = _
      rw [hdir, (hce 0 x y hxy).2, (hce 1 x y hxy).2, (hce 2 x y hxy).2]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Any cyclic ternary operation on `ZMod 4` respecting `+1`, `α`, `{0, 2}`/`{1, 3}` minority,
`S`, and `S/θ` minority equals either `ex515_g` or `ex515_g'`. -/
private theorem ex515_unique_cyclic {f : (Fin 3 → ZMod 4) → ZMod 4}
    (hcyc : IsCyclic f)
    (hshift : ∀ (x : Fin 3 → ZMod 4) (k : ZMod 4), f (fun i => x i + k) = f x + k)
    (hpar : ∀ x, zmod4Parity (f x) = FinAlg.majBoolOp (fun i => zmod4Parity (x i)))
    (hblk : ∀ x, (∀ i, zmod4Parity (x i) = zmod4Parity (x 0)) →
      zmod4HighBit (f x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2))
    (hS : ∀ x y : Fin 3 → ZMod 4, (∀ i, y i = x i + 1 ∨ y i = x i + 3) →
      (f y = f x + 1 ∨ f y = f x + 3) ∧
      ex515_dir (f x, f y) = ex515_dir (x 0, y 0) + ex515_dir (x 1, y 1) + ex515_dir (x 2, y 2)) :
    f = ex515_g ∨ f = ex515_g' := by
  have hstep_dir : ∀ x y : Fin 3 → ZMod 4, (∀ i, y i = x i + 1 ∨ y i = x i + 3) →
      f y = f x + (if ex515_dir (x 0, y 0) + ex515_dir (x 1, y 1) + ex515_dir (x 2, y 2) = 0
        then 1 else 3) := fun x y hxy => by
    obtain ⟨hpm, hdir⟩ := hS x y hxy
    rcases hpm with h1 | h3
    · rw [h1] at hdir
      have hd0 : ex515_dir (f x, f x + 1) = 0 := by simp [ex515_dir]
      rw [hd0] at hdir; simp [← hdir, h1]
    · rw [h3] at hdir
      have hd1 : ex515_dir (f x, f x + 3) = 1 := by
        simp only [ex515_dir]
        have hne : f x + 3 ≠ f x + 1 := fun h => by
          have := add_left_cancel h; revert this; decide
        simp [hne]
      rw [hd1] at hdir; simp [← hdir, h3]
  have hrot : ∀ a b c : ZMod 4, f ![a, b, c] = f ![b, c, a] := fun a b c => by
    have h := hcyc ![a, b, c]
    convert h using 2; ext i; fin_cases i <;> rfl
  have hsh : ∀ a b c k : ZMod 4, f ![a + k, b + k, c + k] = f ![a, b, c] + k := fun a b c k => by
    have h := hshift ![a, b, c] k
    convert h using 2; ext i; fin_cases i <;> rfl
  have hz33 : ∀ z : ZMod 4, z + 3 + 3 = z + 2 := by decide
  have hz23 : ∀ z : ZMod 4, z + 2 + 3 = z + 1 := by decide
  have hz13 : ∀ z : ZMod 4, z + 1 + 3 = z := by decide
  have hz22 : ∀ z : ZMod 4, z + 2 + 2 = z := by decide
  set v : ZMod 4 := f ![0, 0, 1]
  have hv_par : zmod4Parity v = false := by
    have h := hpar ![0, 0, 1]
    have hmaj : FinAlg.majBoolOp (fun i => zmod4Parity ((![0, 0, 1] : Fin 3 → ZMod 4) i)) =
        false := by decide
    exact h.trans hmaj
  have h001 : f ![0, 0, 1] = v := rfl
  have h110 : f ![1, 1, 0] = v + 3 := by
    have h := hstep_dir ![0, 0, 1] ![1, 1, 0] fun i => by fin_cases i <;> decide
    have hd : ex515_dir (0, 1) + ex515_dir (0, 1) + ex515_dir (1, 0) = 1 := by decide
    have harg : ex515_dir ((![0, 0, 1] : Fin 3 → ZMod 4) 0, (![1, 1, 0] : Fin 3 → ZMod 4) 0) +
        ex515_dir ((![0, 0, 1] : Fin 3 → ZMod 4) 1, (![1, 1, 0] : Fin 3 → ZMod 4) 1) +
        ex515_dir ((![0, 0, 1] : Fin 3 → ZMod 4) 2, (![1, 1, 0] : Fin 3 → ZMod 4) 2) = 1 := hd
    rw [harg, h001] at h; simpa using h
  have h003 : f ![0, 0, 3] = v + 2 := by
    have h := hsh 1 1 0 3
    have h1 : (![(1 : ZMod 4) + 3, 1 + 3, 0 + 3] : Fin 3 → ZMod 4) = ![0, 0, 3] := by
      ext i; fin_cases i <;> decide
    rw [h1, h110] at h; exact h.trans (hz33 v)
  have h021 : f ![0, 2, 1] = v + 2 := by
    have h := hstep_dir ![1, 1, 0] ![0, 2, 1] fun i => by fin_cases i <;> decide
    have hdir : ex515_dir ((![1, 1, 0] : Fin 3 → ZMod 4) 0, (![0, 2, 1] : Fin 3 → ZMod 4) 0) +
        ex515_dir ((![1, 1, 0] : Fin 3 → ZMod 4) 1, (![0, 2, 1] : Fin 3 → ZMod 4) 1) +
        ex515_dir ((![1, 1, 0] : Fin 3 → ZMod 4) 2, (![0, 2, 1] : Fin 3 → ZMod 4) 2) = 1 := by
      decide
    rw [hdir, h110] at h; simp only [one_ne_zero, ↓reduceIte] at h; exact h.trans (hz33 v)
  have h130 : f ![1, 3, 0] = v + 1 := by
    have h := hstep_dir ![0, 2, 1] ![1, 3, 0] fun i => by fin_cases i <;> decide
    have hdir : ex515_dir ((![0, 2, 1] : Fin 3 → ZMod 4) 0, (![1, 3, 0] : Fin 3 → ZMod 4) 0) +
        ex515_dir ((![0, 2, 1] : Fin 3 → ZMod 4) 1, (![1, 3, 0] : Fin 3 → ZMod 4) 1) +
        ex515_dir ((![0, 2, 1] : Fin 3 → ZMod 4) 2, (![1, 3, 0] : Fin 3 → ZMod 4) 2) = 1 := by
      decide
    rw [hdir, h021] at h; simp only [one_ne_zero, ↓reduceIte] at h; exact h.trans (hz23 v)
  have h023 : f ![0, 2, 3] = v := by
    have h := hsh 1 3 0 3
    have h1 : (![(1 : ZMod 4) + 3, 3 + 3, 0 + 3] : Fin 3 → ZMod 4) = ![0, 2, 3] := by
      ext i; fin_cases i <;> decide
    rw [h1, h130] at h; exact h.trans (hz13 v)
  have hall0 : ∀ b c : ZMod 4,
      f ![0, b, c] = if v = 0 then ex515_g ![0, b, c] else ex515_g' ![0, b, c] := by
    have hv02 : v = 0 ∨ v = 2 := by
      have h : ∀ z : ZMod 4, zmod4Parity z = false → z = 0 ∨ z = 2 := by decide
      exact h v hv_par
    have h000 : f ![0, 0, 0] = 0 := zmod4_eq_of_parity_highBit
      ((hpar ![0, 0, 0]).trans (by decide))
      ((hblk ![0, 0, 0] (by decide)).trans (by decide))
    have h002 : f ![0, 0, 2] = 2 := zmod4_eq_of_parity_highBit
      ((hpar ![0, 0, 2]).trans (by decide))
      ((hblk ![0, 0, 2] (by decide)).trans (by decide))
    have h020 : f ![0, 2, 0] = 2 := (hrot 0 2 0).trans ((hrot 2 0 0).trans h002)
    have h022 : f ![0, 2, 2] = 0 := zmod4_eq_of_parity_highBit
      ((hpar ![0, 2, 2]).trans (by decide))
      ((hblk ![0, 2, 2] (by decide)).trans (by decide))
    have h010 : f ![0, 1, 0] = v := (hrot 0 1 0).trans ((hrot 1 0 0).trans h001)
    have h030 : f ![0, 3, 0] = v + 2 := (hrot 0 3 0).trans ((hrot 3 0 0).trans h003)
    have h011 : f ![0, 1, 1] = v + 3 := (hrot 0 1 1).trans h110
    have h012 : f ![0, 1, 2] = v + 2 := by
      have h1 := hrot 0 1 2; have h2 := hrot 1 2 0; have h3 := hsh 0 2 3 2
      have harg : (![(0 : ZMod 4) + 2, 2 + 2, 3 + 2] : Fin 3 → ZMod 4) = ![2, 0, 1] := by
        ext i; fin_cases i <;> decide
      rw [harg, h023] at h3; exact h1.trans (h2.trans h3)
    have h013 : f ![0, 1, 3] = v + 1 := (hrot 0 1 3).trans h130
    have h031 : f ![0, 3, 1] = v + 1 := by
      have h1 := hrot 0 3 1; have h3 := hsh 0 2 1 3
      have harg : (![(0 : ZMod 4) + 3, 2 + 3, 1 + 3] : Fin 3 → ZMod 4) = ![3, 1, 0] := by
        ext i; fin_cases i <;> decide
      rw [harg, h021] at h3; exact (h1.trans h3).trans (hz23 v)
    have h032 : f ![0, 3, 2] = v := by
      have h1 := hrot 0 3 2; have h2 := hrot 3 2 0; have h3 := hsh 0 2 1 2
      have harg : (![(0 : ZMod 4) + 2, 2 + 2, 1 + 2] : Fin 3 → ZMod 4) = ![2, 0, 3] := by
        ext i; fin_cases i <;> decide
      rw [harg, h021] at h3; exact (h1.trans (h2.trans h3)).trans (hz22 v)
    have h033 : f ![0, 3, 3] = v + 3 := by
      have h1 := hrot 0 3 3; have h3 := hsh 0 0 1 3
      have harg : (![(0 : ZMod 4) + 3, 0 + 3, 1 + 3] : Fin 3 → ZMod 4) = ![3, 3, 0] := by
        ext i; fin_cases i <;> decide
      rw [harg, h001] at h3; exact h1.trans h3
    have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    intro b c
    rcases hv02 with hv0 | hv2
    · simp only [hv0, ↓reduceIte]
      rcases hz4 b with rfl | rfl | rfl | rfl <;> rcases hz4 c with rfl | rfl | rfl | rfl
      · rw [h000]; decide
      · rw [h001, hv0]; decide
      · rw [h002]; decide
      · rw [h003, hv0]; decide
      · rw [h010, hv0]; decide
      · rw [h011, hv0]; decide
      · rw [h012, hv0]; decide
      · rw [h013, hv0]; decide
      · rw [h020]; decide
      · rw [h021, hv0]; decide
      · rw [h022]; decide
      · rw [h023, hv0]; decide
      · rw [h030, hv0]; decide
      · rw [h031, hv0]; decide
      · rw [h032, hv0]; decide
      · rw [h033, hv0]; decide
    · have hvne : v ≠ 0 := by rw [hv2]; decide
      simp only [hvne, ↓reduceIte]
      rcases hz4 b with rfl | rfl | rfl | rfl <;> rcases hz4 c with rfl | rfl | rfl | rfl
      · rw [h000]; decide
      · rw [h001, hv2]; decide
      · rw [h002]; decide
      · rw [h003, hv2]; decide
      · rw [h010, hv2]; decide
      · rw [h011, hv2]; decide
      · rw [h012, hv2]; decide
      · rw [h013, hv2]; decide
      · rw [h020]; decide
      · rw [h021, hv2]; decide
      · rw [h022]; decide
      · rw [h023, hv2]; decide
      · rw [h030, hv2]; decide
      · rw [h031, hv2]; decide
      · rw [h032, hv2]; decide
      · rw [h033, hv2]; decide
  by_cases hv0 : v = 0
  · left; funext x
    have hx : x = ![0 + x 0, (x 1 - x 0) + x 0, (x 2 - x 0) + x 0] := by
      ext i; fin_cases i <;> simp
    rw [hx, hsh, hall0]
    simp only [hv0, ↓reduceIte]
    have hg_sh : ∀ a b k : ZMod 4, ex515_g ![0 + k, a + k, b + k] = ex515_g ![0, a, b] + k := by
      decide
    rw [hg_sh]
  · right; funext x
    have hx : x = ![0 + x 0, (x 1 - x 0) + x 0, (x 2 - x 0) + x 0] := by
      ext i; fin_cases i <;> simp
    rw [hx, hsh, hall0]
    simp only [hv0, ↓reduceIte]
    have hg'_sh : ∀ a b k : ZMod 4, ex515_g' ![0 + k, a + k, b + k] = ex515_g' ![0, a, b] + k := by
      decide
    rw [hg'_sh]

private theorem ex515_isMinimalTaylor : ex515_alg.IsMinimalTaylor := by
  have hhb0 : zmod4HighBit 0 = 0 := by decide
  have hhb2 : zmod4HighBit 2 = 1 := by decide
  have hdir01 : ex515_dir (0, 1) = 0 := by decide
  have hdir03 : ex515_dir (0, 3) = 1 := by decide
  refine ⟨ex515_isTaylor, fun C hClt hCT => ?_⟩
  have hCid : C.toFinAlg.IsIdempotent := fun s a =>
    (FinAlg.mem_clone_iff.mp (hClt.1 _ s.2.2)).idempotent ex515_idempotent a
  obtain ⟨t, htC, ht_cyc⟩ := exists_cyclic_of_isTaylor hCid hCT (by decide : Nat.Prime 5)
    (by simp)
  rw [FinAlg.toFinAlg_clone C] at htC
  have ht_term : ex515_alg.TermOp 5 t := FinAlg.mem_clone_iff.mp (hClt.1 5 htC)
  obtain ⟨gB, hgB_maj, hgB_eq⟩ := ex515_term_par ht_term
  have hgB_cyc : IsCyclic gB := fun u => by
    let x : Fin 5 → ZMod 4 := fun i => if u i then 1 else 0
    have hx : ∀ i, zmod4Parity (x i) = u i := fun i => by
      change zmod4Parity (if u i then 1 else 0) = u i
      cases u i <;> decide
    have h1 := congrArg zmod4Parity (ht_cyc x)
    rw [hgB_eq, hgB_eq] at h1
    simpa [hx] using h1
  have hgB_m := majClone_cyclic5_minor_maj hgB_maj hgB_cyc
  obtain ⟨cb, hcb_sum, hcb_eq⟩ := ex515_term_blk ht_term
  have hcb1 : ∀ i : Fin 5, cb i = 1 := zmod_cyclic5_all_one (Or.inl rfl) cb hcb_sum fun i => by
    have hback : ∀ k : Fin 5, cb k = cb ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := fun k => by
      let x : Fin 5 → ZMod 4 := Function.update (fun _ => 0) k 2
      have hp : ∀ j, zmod4Parity (x j) = false := fun j => by
        by_cases h : j = k
        · subst h; simp only [x, Function.update_self]; decide
        · simp only [x, Function.update_of_ne h]; decide
      have h1 := congrArg zmod4HighBit (ht_cyc x)
      rw [(hcb_eq x false hp).2, (hcb_eq _ false (fun j => hp _)).2] at h1
      have hl : (∑ j : Fin 5, cb j * zmod4HighBit (x j)) = cb k := by
        rw [Finset.sum_eq_single k]
        · simp [x, hhb2]
        · intro j _ hj; simp [x, hj, hhb0]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      let k' : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hck' : cycShift k' = k := by fin_cases k <;> decide
      have hr : (∑ j : Fin 5, cb j * zmod4HighBit (x (cycShift j))) = cb k' := by
        rw [Finset.sum_eq_single k']
        · simp [x, hck', hhb2]
        · intro j _ hj
          have hne : cycShift j ≠ k := fun heq => hj
            ((show ∀ a b : Fin 5, cycShift b = a →
              b = ⟨(a.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ by decide) k j heq)
          simp [x, hne, hhb0]
        · intro hk'; exact (hk' (Finset.mem_univ k')).elim
      rw [hl, hr] at h1; exact h1
    have h := hback (cycShift i)
    have hb : (⟨((cycShift i).1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
      fin_cases i <;> decide
    rw [hb] at h; exact h.symm
  obtain ⟨cs, hcs_sum, hcs_eq⟩ := ex515_term_S ht_term
  have hcs1 : ∀ i : Fin 5, cs i = 1 := zmod_cyclic5_all_one (Or.inl rfl) cs hcs_sum fun i => by
    have hback : ∀ k : Fin 5, cs k = cs ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := fun k => by
      let x : Fin 5 → ZMod 4 := fun _ => 0
      let y : Fin 5 → ZMod 4 := Function.update (fun _ => 1) k 3
      have hxy : ∀ j, y j = x j + 1 ∨ y j = x j + 3 := fun j => by
        by_cases h : j = k <;> simp [x, y, h]
      have h1 : ex515_dir (t x, t y) =
          ex515_dir (t (fun j => x (cycShift j)), t (fun j => y (cycShift j))) := by
        rw [ht_cyc x, ht_cyc y]
      rw [(hcs_eq x y hxy).2, (hcs_eq _ _ (fun j => hxy _)).2] at h1
      have hl : (∑ j : Fin 5, cs j * ex515_dir (x j, y j)) = cs k := by
        rw [Finset.sum_eq_single k]
        · simp [x, y, hdir03]
        · intro j _ hj; simp [x, y, hj, hdir01]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      let k' : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hck' : cycShift k' = k := by fin_cases k <;> decide
      have hr : (∑ j : Fin 5, cs j * ex515_dir (x (cycShift j), y (cycShift j))) = cs k' := by
        rw [Finset.sum_eq_single k']
        · simp [x, y, hck', hdir03]
        · intro j _ hj
          have hne : cycShift j ≠ k := fun heq => hj
            ((show ∀ a b : Fin 5, cycShift b = a →
              b = ⟨(a.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ by decide) k j heq)
          simp [x, y, hne, hdir01]
        · intro hk'; exact (hk' (Finset.mem_univ k')).elim
      rw [hl, hr] at h1; exact h1
    have h := hback (cycShift i)
    have hb : (⟨((cycShift i).1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
      fin_cases i <;> decide
    rw [hb] at h; exact h.symm
  let pOp : (Fin 3 → ZMod 4) → ZMod 4 := fun x => t (x ∘ ![0, 0, 0, 1, 2])
  let mOp : (Fin 3 → ZMod 4) → ZMod 4 := fun x => t (x ∘ ![0, 0, 1, 1, 2])
  let f : (Fin 3 → ZMod 4) → ZMod 4 := fun x =>
    pOp ![mOp x, mOp (fun i => x (cycShift i)), mOp (fun i => x (cycShift (cycShift i)))]
  have hpC : pOp ∈ C.ops 3 := C.minor (by decide) (by decide) htC ![0, 0, 0, 1, 2]
  have hmC : mOp ∈ C.ops 3 := C.minor (by decide) (by decide) htC ![0, 0, 1, 1, 2]
  have hfC : f ∈ C.ops 3 := by
    have hm1 : (fun x : Fin 3 → ZMod 4 => mOp (fun i => x (cycShift i))) ∈ C.ops 3 :=
      C.minor (by decide) (by decide) hmC cycShift
    have hm2 : (fun x : Fin 3 → ZMod 4 => mOp (fun i => x (cycShift (cycShift i)))) ∈ C.ops 3 :=
      C.minor (by decide) (by decide) hmC (fun i => cycShift (cycShift i))
    convert C.comp (by decide) (by decide) hpC
      (g := ![mOp, fun x => mOp (fun i => x (cycShift i)),
        fun x => mOp (fun i => x (cycShift (cycShift i)))])
      (fun r => by fin_cases r; exacts [hmC, hm1, hm2]) using 1
    funext x; dsimp only [f]; congr 1; ext r; fin_cases r <;> rfl
  have hm_par : ∀ x : Fin 3 → ZMod 4,
      zmod4Parity (mOp x) = FinAlg.majBoolOp (fun i => zmod4Parity (x i)) := fun x => by
    dsimp only [mOp]; rw [hgB_eq]; exact hgB_m (fun i => zmod4Parity (x i))
  have hp_blk : ∀ (x : Fin 3 → ZMod 4) (q : Bool), (∀ i, zmod4Parity (x i) = q) →
      zmod4Parity (pOp x) = q ∧
      zmod4HighBit (pOp x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2) := by
    intro x q hq
    obtain ⟨h1, h2⟩ := hcb_eq (x ∘ ![0, 0, 0, 1, 2]) q (fun i => hq _)
    refine ⟨h1, h2.trans ?_⟩
    simp_rw [hcb1, one_mul, Fin.sum_univ_five]
    change zmod4HighBit (x 0) + zmod4HighBit (x 0) + zmod4HighBit (x 0) +
      zmod4HighBit (x 1) + zmod4HighBit (x 2) = _
    have h3 : ∀ z : ZMod 2, z + z + z = z := by decide
    rw [h3]
  have hm_blk : ∀ (x : Fin 3 → ZMod 4) (q : Bool), (∀ i, zmod4Parity (x i) = q) →
      zmod4Parity (mOp x) = q ∧ zmod4HighBit (mOp x) = zmod4HighBit (x 2) := by
    intro x q hq
    obtain ⟨h1, h2⟩ := hcb_eq (x ∘ ![0, 0, 1, 1, 2]) q (fun i => hq _)
    refine ⟨h1, h2.trans ?_⟩
    simp_rw [hcb1, one_mul, Fin.sum_univ_five]
    change zmod4HighBit (x 0) + zmod4HighBit (x 0) + zmod4HighBit (x 1) +
      zmod4HighBit (x 1) + zmod4HighBit (x 2) = zmod4HighBit (x 2)
    have h2z : ∀ a b c : ZMod 2, a + a + b + b + c = c := by decide
    exact h2z _ _ _
  have hf_par : ∀ x : Fin 3 → ZMod 4,
      zmod4Parity (f x) = FinAlg.majBoolOp (fun i => zmod4Parity (x i)) := fun x => by
    have hsame : ∀ r : Fin 3, zmod4Parity ((![mOp x, mOp (fun i => x (cycShift i)),
        mOp (fun i => x (cycShift (cycShift i)))] : Fin 3 → ZMod 4) r) =
        FinAlg.majBoolOp (fun i => zmod4Parity (x i)) := fun r => by
      fin_cases r
      · exact hm_par x
      · exact (hm_par _).trans (majBoolOp_isCyclic (fun i => zmod4Parity (x i))).symm
      · exact (hm_par _).trans ((majBoolOp_isCyclic _).symm.trans
          (majBoolOp_isCyclic (fun i => zmod4Parity (x i))).symm)
    exact (hp_blk _ _ hsame).1
  have hf_cyc : IsCyclic f := fun x => by
    have hsame : ∀ r : Fin 3, zmod4Parity ((![mOp x, mOp (fun i => x (cycShift i)),
        mOp (fun i => x (cycShift (cycShift i)))] : Fin 3 → ZMod 4) r) =
        FinAlg.majBoolOp (fun i => zmod4Parity (x i)) := fun r => by
      fin_cases r
      · exact hm_par x
      · exact (hm_par _).trans (majBoolOp_isCyclic (fun i => zmod4Parity (x i))).symm
      · exact (hm_par _).trans ((majBoolOp_isCyclic _).symm.trans
          (majBoolOp_isCyclic (fun i => zmod4Parity (x i))).symm)
    have hsame' : ∀ r : Fin 3, zmod4Parity ((![mOp (fun i => x (cycShift i)),
        mOp (fun i => x (cycShift (cycShift i))),
        mOp (fun i => x (cycShift (cycShift (cycShift i))))] : Fin 3 → ZMod 4) r) =
        FinAlg.majBoolOp (fun i => zmod4Parity (x i)) := fun r => by
      have h3id : ∀ i : Fin 3, cycShift (cycShift (cycShift i)) = i := by decide
      fin_cases r
      · exact hsame 1
      · exact hsame 2
      · simpa [h3id] using hsame 0
    apply zmod4_eq_of_parity_highBit
    · rw [hf_par, hf_par]; exact majBoolOp_isCyclic (fun i => zmod4Parity (x i))
    · rw [(hp_blk _ _ hsame).2, (hp_blk _ _ hsame').2]
      have h3id : ∀ i : Fin 3, cycShift (cycShift (cycShift i)) = i := by decide
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3id]; ring
  have hf_blk : ∀ x : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) = zmod4Parity (x 0)) →
      zmod4HighBit (f x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2) := by
    intro x hx
    have hsame : ∀ r : Fin 3, zmod4Parity ((![mOp x, mOp (fun i => x (cycShift i)),
        mOp (fun i => x (cycShift (cycShift i)))] : Fin 3 → ZMod 4) r) = zmod4Parity (x 0) := by
      intro r; fin_cases r
      · exact (hm_blk x _ hx).1
      · exact (hm_blk _ _ fun i => hx _).1
      · exact (hm_blk _ _ fun i => hx _).1
    rw [(hp_blk _ _ hsame).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [(hm_blk x _ hx).2, (hm_blk _ _ fun i => hx _).2, (hm_blk _ _ fun i => hx _).2]
    have h0 : cycShift (2 : Fin 3) = 0 := by decide
    have h1 : cycShift (0 : Fin 3) = 1 := by decide
    rw [h0, h1]; ring
  have hf_S : ∀ x y : Fin 3 → ZMod 4, (∀ i, y i = x i + 1 ∨ y i = x i + 3) →
      (f y = f x + 1 ∨ f y = f x + 3) ∧
      ex515_dir (f x, f y) =
        ex515_dir (x 0, y 0) + ex515_dir (x 1, y 1) + ex515_dir (x 2, y 2) := by
    intro x y hxy
    have hmS : ∀ u v : Fin 3 → ZMod 4, (∀ i, v i = u i + 1 ∨ v i = u i + 3) →
        (mOp v = mOp u + 1 ∨ mOp v = mOp u + 3) ∧
        ex515_dir (mOp u, mOp v) = ex515_dir (u 2, v 2) := fun u v huv => by
      obtain ⟨h1, h2⟩ := hcs_eq (u ∘ ![0, 0, 1, 1, 2]) (v ∘ ![0, 0, 1, 1, 2]) (fun i => huv _)
      refine ⟨h1, h2.trans ?_⟩
      simp_rw [hcs1, one_mul, Fin.sum_univ_five]
      change ex515_dir (u 0, v 0) + ex515_dir (u 0, v 0) + ex515_dir (u 1, v 1) +
        ex515_dir (u 1, v 1) + ex515_dir (u 2, v 2) = ex515_dir (u 2, v 2)
      have h2z : ∀ a b c : ZMod 2, a + a + b + b + c = c := by decide
      exact h2z _ _ _
    have hpS : ∀ u v : Fin 3 → ZMod 4, (∀ i, v i = u i + 1 ∨ v i = u i + 3) →
        (pOp v = pOp u + 1 ∨ pOp v = pOp u + 3) ∧
        ex515_dir (pOp u, pOp v) =
          ex515_dir (u 0, v 0) + ex515_dir (u 1, v 1) + ex515_dir (u 2, v 2) := fun u v huv => by
      obtain ⟨h1, h2⟩ := hcs_eq (u ∘ ![0, 0, 0, 1, 2]) (v ∘ ![0, 0, 0, 1, 2]) (fun i => huv _)
      refine ⟨h1, h2.trans ?_⟩
      simp_rw [hcs1, one_mul, Fin.sum_univ_five]
      change ex515_dir (u 0, v 0) + ex515_dir (u 0, v 0) + ex515_dir (u 0, v 0) +
        ex515_dir (u 1, v 1) + ex515_dir (u 2, v 2) = _
      have h3 : ∀ z : ZMod 2, z + z + z = z := by decide
      rw [h3]
    obtain ⟨hpm, hdir⟩ := hpS
      ![mOp x, mOp (fun i => x (cycShift i)), mOp (fun i => x (cycShift (cycShift i)))]
      ![mOp y, mOp (fun i => y (cycShift i)), mOp (fun i => y (cycShift (cycShift i)))]
      fun r => by fin_cases r; exacts [(hmS x y hxy).1, (hmS _ _ fun i => hxy _).1,
        (hmS _ _ fun i => hxy _).1]
    refine ⟨hpm, ?_⟩
    rw [hdir]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [(hmS x y hxy).2, (hmS _ _ fun i => hxy _).2, (hmS _ _ fun i => hxy _).2]
    have h0 : cycShift (2 : Fin 3) = 0 := by decide
    have h1 : cycShift (0 : Fin 3) = 1 := by decide
    rw [h0, h1]; ring
  have hf_term : ex515_alg.TermOp 3 f := FinAlg.mem_clone_iff.mp (hClt.1 3 hfC)
  rcases ex515_unique_cyclic hf_cyc (ex515_term_shift hf_term) hf_par hf_blk hf_S with hfg | hfg'
  · exact hClt.2 (FinAlg.clone_le_iff.mpr fun s => by
      cases s; change ex515_g ∈ C.ops 3; rw [← hfg]; exact hfC)
  · rw [hfg'] at hfC
    have hg_from_g' : ex515_g = fun x =>
        ex515_g' ![ex515_g' ![x 0, x 0, ex515_g' x], ex515_g' ![x 1, x 1, ex515_g' x],
          ex515_g' ![x 2, x 2, ex515_g' x]] := by
      funext x
      have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
      rw [hx]
      have h : ∀ a b c : ZMod 4, ex515_g ![a, b, c] =
          ex515_g' ![ex515_g' ![a, a, ex515_g' ![a, b, c]],
            ex515_g' ![b, b, ex515_g' ![a, b, c]],
            ex515_g' ![c, c, ex515_g' ![a, b, c]]] := by decide
      exact h (x 0) (x 1) (x 2)
    have hgC : ex515_g ∈ C.ops 3 := by
      rw [hg_from_g']
      have hcomp : ∀ r : Fin 3, (fun x : Fin 3 → ZMod 4 => ex515_g' ![x r, x r, ex515_g' x]) ∈
          C.ops 3 := fun r => by
        convert C.comp (by decide) (by decide) hfC
          (g := ![fun x => x r, fun x => x r, ex515_g'])
          (fun i => by fin_cases i; exacts [C.proj r, C.proj r, hfC]) using 1
        funext x; congr 1; ext i; fin_cases i <;> rfl
      convert C.comp (by decide) (by decide) hfC
        (g := ![fun x => ex515_g' ![x 0, x 0, ex515_g' x],
          fun x => ex515_g' ![x 1, x 1, ex515_g' x],
          fun x => ex515_g' ![x 2, x 2, ex515_g' x]])
        (fun i => by fin_cases i; exacts [hcomp 0, hcomp 1, hcomp 2]) using 1
      funext x; congr 1; ext i; fin_cases i <;> rfl
    exact hClt.2 (FinAlg.clone_le_iff.mpr fun _ => hgC)

private theorem ex515_gen_opp (a b : ZMod 4) (hab : zmod4Parity a ≠ zmod4Parity b) :
    ex515_alg.sgPair a b = Set.univ := by
  have ha := ex515_alg.left_mem_sgPair a b
  have hb := ex515_alg.right_mem_sgPair a b
  have hsub := ex515_alg.sg_isSubuniverse {a, b}
  have h2a : ∀ x y : ZMod 4, x ∈ ex515_alg.sgPair a b → y ∈ ex515_alg.sgPair a b →
      ex515_g ![x, x, y] ∈ ex515_alg.sgPair a b := fun x y hx hy =>
    hsub PUnit.unit ![x, x, y] fun i => by fin_cases i <;> assumption
  have h1 := h2a a b ha hb
  have h2 := h2a b a hb ha
  have h3 := h2a a (ex515_g ![b, b, a]) ha h2
  have h4 := h2a b (ex515_g ![a, a, b]) hb h1
  have hall : ∀ u v w : ZMod 4, zmod4Parity u ≠ zmod4Parity v →
      w = u ∨ w = v ∨ w = ex515_g ![u, u, v] ∨ w = ex515_g ![v, v, u] ∨
      w = ex515_g ![u, u, ex515_g ![v, v, u]] ∨ w = ex515_g ![v, v, ex515_g ![u, u, v]] := by
    decide
  ext z; refine ⟨fun _ => trivial, fun _ => ?_⟩
  rcases hall a b z hab with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ha, hb, h1, h2, h3, h4]

/-- Example 5.15: `(ZMod 4; g)` is a minimal Taylor algebra, `α` (blocks `{0, 2}` and `{1, 3}`) is
a congruence on `ex515_alg`, and every pair of elements in different `α`-blocks is a minimal
majority edge witnessed by `α`. -/
theorem ex515_spec :
    ex515_alg.IsIdempotent ∧
    ex515_alg.IsMinimalTaylor ∧
    (∃ α : ex515_alg.Congruence,
      (∀ x y : ZMod 4, α.rel x y ↔ zmod4Parity x = zmod4Parity y) ∧
      ∀ a b : ZMod 4, zmod4Parity a ≠ zmod4Parity b →
        ex515_alg.sgPair a b = Set.univ ∧
        ∃ αE : (ex515_alg.sgPairAlg a b).Congruence,
          (∀ u v : ex515_alg.sgPair a b, αE.rel u v ↔ α.rel u.1 v.1) ∧
          ex515_alg.IsMajorityEdgeWitness a b αE ∧ ex515_alg.IsMinimalWitness a b αE) := by
  let α : ex515_alg.Congruence :=
    { rel := fun x y => zmod4Parity x = zmod4Parity y
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      compat := fun s => by
        cases s
        change ∀ (xs ys : Fin 3 → ZMod 4), (∀ i, zmod4Parity (xs i) = zmod4Parity (ys i)) →
          zmod4Parity (ex515_g xs) = zmod4Parity (ex515_g ys)
        intro xs ys hxy
        rw [ex515_g_par, ex515_g_par]; congr 1; funext i; exact hxy i }
  refine ⟨ex515_idempotent, ex515_isMinimalTaylor, α, fun _ _ => Iff.rfl, fun a b hab => ?_⟩
  have hgen := ex515_gen_opp a b hab
  let αE : (ex515_alg.sgPairAlg a b).Congruence :=
    { rel := fun u v => α.rel u.1 v.1
      iseqv := ⟨fun _ => α.iseqv.1 _, fun h => α.iseqv.2 h, fun h1 h2 => α.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => α.compat s (fun i => (us i).1) (fun i => (vs i).1) huv }
  have hαEprop : αE.IsProper := fun htop => hab (by
    have h : αE.rel ⟨a, ex515_alg.left_mem_sgPair a b⟩ ⟨b, ex515_alg.right_mem_sgPair a b⟩ := by
      rw [htop]; trivial
    exact h)
  have hαEmax : αE.IsMaximal := ⟨hαEprop, fun β hβgt => by
    ext u v; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hex : ∃ x y : ex515_alg.sgPair a b, β.rel x y ∧ ¬ αE.rel x y := by
      by_contra hno; push Not at hno
      exact hβgt.2 fun x y hxy => hno x y hxy
    obtain ⟨x, y, hxy, hnot⟩ := hex
    have hpar_eq : ∀ z : ex515_alg.sgPair a b, αE.rel z x ∨ αE.rel z y := fun z => by
      change zmod4Parity z.1 = zmod4Parity x.1 ∨ zmod4Parity z.1 = zmod4Parity y.1
      cases h1 : zmod4Parity z.1 <;> cases h2 : zmod4Parity x.1 <;>
        cases h3 : zmod4Parity y.1 <;> simp_all [αE, α]
    have hall : ∀ z : ex515_alg.sgPair a b, β.rel z x := fun z => by
      rcases hpar_eq z with hz | hz
      · exact hβgt.1 _ _ hz
      · exact β.iseqv.trans (hβgt.1 _ _ hz) (β.iseqv.symm hxy)
    exact β.iseqv.trans (hall u) (β.iseqv.symm (hall v))⟩
  have hmaj3 : ∀ p q : Bool, FinAlg.majBoolOp ![p, p, q] = p ∧
      FinAlg.majBoolOp ![p, q, p] = p ∧ FinAlg.majBoolOp ![q, p, p] = p := by decide
  refine ⟨hgen, αE, fun _ _ => Iff.rfl, ⟨hαEprop, ex515_g, ex515_alg.interp_mem_clone PUnit.unit,
    fun x y _ _ => by
      refine ⟨?_, ?_, ?_⟩
      · change zmod4Parity (ex515_g ![x.1, x.1, y.1]) = zmod4Parity x.1
        rw [ex515_g_par]
        have h1 : (fun i : Fin 3 => zmod4Parity (![x.1, x.1, y.1] i)) =
            ![zmod4Parity x.1, zmod4Parity x.1, zmod4Parity y.1] := by
          ext i; fin_cases i <;> rfl
        rw [h1]; exact (hmaj3 _ _).1
      · change zmod4Parity (ex515_g ![x.1, y.1, x.1]) = zmod4Parity x.1
        rw [ex515_g_par]
        have h1 : (fun i : Fin 3 => zmod4Parity (![x.1, y.1, x.1] i)) =
            ![zmod4Parity x.1, zmod4Parity y.1, zmod4Parity x.1] := by
          ext i; fin_cases i <;> rfl
        rw [h1]; exact (hmaj3 _ _).2.1
      · change zmod4Parity (ex515_g ![y.1, x.1, x.1]) = zmod4Parity x.1
        rw [ex515_g_par]
        have h1 : (fun i : Fin 3 => zmod4Parity (![y.1, x.1, x.1] i)) =
            ![zmod4Parity y.1, zmod4Parity x.1, zmod4Parity x.1] := by
          ext i; fin_cases i <;> rfl
        rw [h1]; exact (hmaj3 _ _).2.2⟩,
    hαEmax, fun a' b' ha' hb' =>
      (ex515_gen_opp a'.1 b'.1 (by rw [← ha', ← hb']; exact hab)).trans hgen.symm⟩

end

end Papers.arxiv_2104_11808
