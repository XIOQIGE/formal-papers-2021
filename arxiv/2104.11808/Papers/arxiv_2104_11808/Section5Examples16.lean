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
public import Papers.arxiv_2104_11808.Section5Examples15

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.CyclicTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 & Appendix C Examples (Part 4): Example 5.16 (`example:noEZabelian`)

This module formalizes Example 5.16 (`Sec5-MinimalTaylor.tex:406-414`, `AppC-Sec5.tex:1049-1059`):
the 4-element minimal Taylor Mal'cev algebra `(ZMod 4; p)` with unique maximal congruence `θ`
(`{0, 2}, {1, 3}`) where every pair in distinct `θ`-blocks is a minimal abelian edge witnessed by
`θ` (not equality).

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

public section

/-! ### Example 5.16 (`Sec5-MinimalTaylor.tex:406-414`, `AppC-Sec5.tex:1049-1059`) -/

/-- Involution `σ = (0 2)` on `ZMod 4` (swapping `a` and `c`). -/
private def ex516_σ (x : ZMod 4) : ZMod 4 := if x = 0 ∨ x = 2 then x + 2 else x

/-- Involution `τ = (1 3)` on `ZMod 4` (swapping `b` and `d`). -/
private def ex516_τ (x : ZMod 4) : ZMod 4 := if x = 1 ∨ x = 3 then x + 2 else x

/-- Mal'cev operation `p` on `ZMod 4` (`0 = a, 1 = b, 2 = c, 3 = d`) from Example 5.16. -/
@[expose] def ex516_p (x : Fin 3 → ZMod 4) : ZMod 4 :=
  let add1 (a c : ZMod 4) : ZMod 4 :=
    match a.val, c.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3
    | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 0
    | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 0 | 3, 3 => 1
    | _, _ => 0
  let σ (a : ZMod 4) : ZMod 4 := if a = 0 ∨ a = 2 then a + 2 else a
  let τ (a : ZMod 4) : ZMod 4 := if a = 1 ∨ a = 3 then a + 2 else a
  match (x 1).val with
  | 0 => x 0 + x 2
  | 1 => add1 (x 0) (x 2)
  | 2 => σ (σ (x 0) + σ (x 2))
  | _ => τ (add1 (τ (x 0)) (τ (x 2)))

/-- Four-element Mal'cev algebra `(ZMod 4; p)` from Example 5.16. -/
@[expose] def ex516_alg : FinAlg (AlgSignature.single 3 (by decide)) (ZMod 4) :=
  FinAlg.ofOp (by decide : 0 < 3) ex516_p

/-- Quotient map `ψ : S → ZMod 4` on opposite-parity pairs `S = {(x, y) | par x ≠ par y}` from
Appendix C (`AppC-Sec5.tex:1054`). -/
private def ex516_ψ (p : ZMod 4 × ZMod 4) : ZMod 4 :=
  match p.1.val, p.2.val with
  | 0, 1 => 0 | 2, 3 => 0
  | 1, 0 => 1 | 3, 2 => 1
  | 0, 3 => 2 | 2, 1 => 2
  | 1, 2 => 3 | 3, 0 => 3
  | _, _ => 0

/-- Second Mal'cev operation `p'` in `Clo(ZMod 4; p)` with `p'(0, 1, 0) = 3`. -/
private def ex516_p' (x : Fin 3 → ZMod 4) : ZMod 4 :=
  ex516_p ![x 0, ex516_p ![x 0, ex516_p ![x 0, x 2, x 1], ex516_p ![x 1, x 2, x 1]], x 2]

/-- Parity bit in `ZMod 2` for `ZMod 4`. -/
private def ex516_parBit (z : ZMod 4) : ZMod 2 := if zmod4Parity z then 1 else 0

/-- Enumeration of the 8 opposite-parity pairs in `ZMod 4 × ZMod 4`. -/
private def ex516_oppPair : Fin 8 → ZMod 4 × ZMod 4 :=
  ![(0, 1), (0, 3), (1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)]

private theorem ex516_oppPair_surj (a b : ZMod 4) (h : zmod4Parity a ≠ zmod4Parity b) :
    ∃ k : Fin 8, ex516_oppPair k = (a, b) := by
  fin_cases a <;> fin_cases b <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
      exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ |
      (exfalso; revert h; decide)

private theorem ex516_malcev : IsMalcevOp ex516_p := fun x y =>
  (show ∀ a b : ZMod 4, ex516_p ![b, a, a] = b ∧ ex516_p ![a, a, b] = b by decide) x y

private theorem ex516_idempotent : ex516_alg.IsIdempotent := fun s a => by
  cases s
  exact (show ∀ z : ZMod 4, ex516_p (fun _ => z) = z by decide) a

private theorem ex516_isTaylor : ex516_alg.IsTaylor := by
  rw [isTaylor_iff_no_subalg_quotient_proj ex516_idempotent]
  rintro B hB θ ⟨⟨e⟩, hproj⟩
  obtain ⟨i, hi⟩ := hproj PUnit.unit
  let x := Quotient.out (e.symm false)
  let y := Quotient.out (e.symm true)
  have hne : Quotient.mk θ.toSetoid x ≠ Quotient.mk θ.toSetoid y := fun h => by
    simp only [x, y, Quotient.out_eq] at h; exact Bool.noConfusion (e.symm.injective h)
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with hi0 | hi1 | hi2
  · have hq := hi (fun k => Quotient.mk θ.toSetoid (![x, x, y] k))
    have hq_mk := FinAlg.quotient_interp_mk (𝒜 := ex516_alg.restrict B hB) (θ := θ)
      PUnit.unit ![x, x, y]
    rw [hq_mk] at hq
    have hm : (ex516_alg.restrict B hB).interp PUnit.unit ![x, x, y] = y := Subtype.ext (by
      change ex516_p (fun k => (![x, x, y] k).1) = y.1
      have : (fun k : Fin 3 => (![x, x, y] k).1) = ![x.1, x.1, y.1] := by
        ext k; fin_cases k <;> rfl
      rw [this]; exact (ex516_malcev x.1 y.1).2)
    rw [hm, show (![x, x, y] : Fin 3 → B) i = x by rw [hi0]; rfl] at hq; exact hne hq.symm
  · have hq := hi (fun k => Quotient.mk θ.toSetoid (![x, x, y] k))
    have hq_mk := FinAlg.quotient_interp_mk (𝒜 := ex516_alg.restrict B hB) (θ := θ)
      PUnit.unit ![x, x, y]
    rw [hq_mk] at hq
    have hm : (ex516_alg.restrict B hB).interp PUnit.unit ![x, x, y] = y := Subtype.ext (by
      change ex516_p (fun k => (![x, x, y] k).1) = y.1
      have : (fun k : Fin 3 => (![x, x, y] k).1) = ![x.1, x.1, y.1] := by
        ext k; fin_cases k <;> rfl
      rw [this]; exact (ex516_malcev x.1 y.1).2)
    rw [hm, show (![x, x, y] : Fin 3 → B) i = x by rw [hi1]; rfl] at hq; exact hne hq.symm
  · have hq := hi (fun k => Quotient.mk θ.toSetoid (![y, x, x] k))
    have hq_mk := FinAlg.quotient_interp_mk (𝒜 := ex516_alg.restrict B hB) (θ := θ)
      PUnit.unit ![y, x, x]
    rw [hq_mk] at hq
    have hm : (ex516_alg.restrict B hB).interp PUnit.unit ![y, x, x] = y := Subtype.ext (by
      change ex516_p (fun k => (![y, x, x] k).1) = y.1
      have : (fun k : Fin 3 => (![y, x, x] k).1) = ![y.1, x.1, x.1] := by
        ext k; fin_cases k <;> rfl
      rw [this]; exact (ex516_malcev x.1 y.1).1)
    rw [hm, show (![y, x, x] : Fin 3 → B) i = x by rw [hi2]; rfl] at hq; exact hne hq.symm

private theorem ex516_p_σ (x : Fin 3 → ZMod 4) :
    ex516_p (fun i => ex516_σ (x i)) = ex516_σ (ex516_p x) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h : ∀ a b c : ZMod 4, ex516_p (fun i => ex516_σ ((![a, b, c] : Fin 3 → ZMod 4) i)) =
      ex516_σ (ex516_p ![a, b, c]) := by decide
  exact h (x 0) (x 1) (x 2)

private theorem ex516_p_τ (x : Fin 3 → ZMod 4) :
    ex516_p (fun i => ex516_τ (x i)) = ex516_τ (ex516_p x) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h : ∀ a b c : ZMod 4, ex516_p (fun i => ex516_τ ((![a, b, c] : Fin 3 → ZMod 4) i)) =
      ex516_τ (ex516_p ![a, b, c]) := by decide
  exact h (x 0) (x 1) (x 2)

private theorem ex516_p_par (x : Fin 3 → ZMod 4) :
    zmod4Parity (ex516_p x) =
      xor (xor (zmod4Parity (x 0)) (zmod4Parity (x 1))) (zmod4Parity (x 2)) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h : ∀ a b c : ZMod 4,
      zmod4Parity (ex516_p ![a, b, c]) =
        xor (xor (zmod4Parity a) (zmod4Parity b)) (zmod4Parity c) := by decide
  exact h (x 0) (x 1) (x 2)

private theorem ex516_p_parBit (x : Fin 3 → ZMod 4) :
    ex516_parBit (ex516_p x) =
      ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 2) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h : ∀ a b c : ZMod 4,
      ex516_parBit (ex516_p ![a, b, c]) =
        ex516_parBit a + ex516_parBit b + ex516_parBit c := by decide
  exact h (x 0) (x 1) (x 2)

private theorem ex516_p_blk (x : Fin 3 → ZMod 4) (p : Bool) (hp : ∀ i, zmod4Parity (x i) = p) :
    zmod4HighBit (ex516_p x) =
      zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2) := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  rw [hx]
  have h : ∀ (p : Bool) (a b c : ZMod 4),
      zmod4Parity a = p → zmod4Parity b = p → zmod4Parity c = p →
      zmod4HighBit (ex516_p ![a, b, c]) =
        zmod4HighBit a + zmod4HighBit b + zmod4HighBit c := by decide
  exact h p (x 0) (x 1) (x 2) h0 h1 h2

private theorem ex516_p_ψ_aux : ∀ k0 k1 k2 : Fin 8,
    let x : Fin 3 → ZMod 4 := ![(ex516_oppPair k0).1, (ex516_oppPair k1).1, (ex516_oppPair k2).1]
    let y : Fin 3 → ZMod 4 := ![(ex516_oppPair k0).2, (ex516_oppPair k1).2, (ex516_oppPair k2).2]
    zmod4Parity (ex516_p x) ≠ zmod4Parity (ex516_p y) ∧
    ex516_ψ (ex516_p x, ex516_p y) =
      ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2) := by
  decide

private theorem ex516_p_ψ (x y : Fin 3 → ZMod 4)
    (hxy : ∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) :
    zmod4Parity (ex516_p x) ≠ zmod4Parity (ex516_p y) ∧
    ex516_ψ (ex516_p x, ex516_p y) =
      ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2) := by
  obtain ⟨k0, hk0⟩ := ex516_oppPair_surj (x 0) (y 0) (hxy 0)
  obtain ⟨k1, hk1⟩ := ex516_oppPair_surj (x 1) (y 1) (hxy 1)
  obtain ⟨k2, hk2⟩ := ex516_oppPair_surj (x 2) (y 2) (hxy 2)
  have hx : x = ![(ex516_oppPair k0).1, (ex516_oppPair k1).1, (ex516_oppPair k2).1] := by
    ext i; fin_cases i
    · exact (congrArg Prod.fst hk0).symm
    · exact (congrArg Prod.fst hk1).symm
    · exact (congrArg Prod.fst hk2).symm
  have hy : y = ![(ex516_oppPair k0).2, (ex516_oppPair k1).2, (ex516_oppPair k2).2] := by
    ext i; fin_cases i
    · exact (congrArg Prod.snd hk0).symm
    · exact (congrArg Prod.snd hk1).symm
    · exact (congrArg Prod.snd hk2).symm
  rw [hx, hy]
  exact ex516_p_ψ_aux k0 k1 k2

private theorem ex516_term_σ {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4} (hf : ex516_alg.TermOp n f) :
    ∀ x, f (fun i => ex516_σ (x i)) = ex516_σ (f x) := by
  induction hf with
  | proj i => intro _; rfl
  | @comp s _ _ gs _ ih =>
    cases s; intro x
    have harg : (fun r : Fin 3 => gs r (fun i => ex516_σ (x i))) =
        fun r : Fin 3 => ex516_σ (gs r x) := funext fun r => ih r x
    change ex516_p (fun r : Fin 3 => gs r (fun i => ex516_σ (x i))) =
      ex516_σ (ex516_p (fun r : Fin 3 => gs r x))
    rw [harg]; exact ex516_p_σ _

private theorem ex516_term_τ {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4} (hf : ex516_alg.TermOp n f) :
    ∀ x, f (fun i => ex516_τ (x i)) = ex516_τ (f x) := by
  induction hf with
  | proj i => intro _; rfl
  | @comp s _ _ gs _ ih =>
    cases s; intro x
    have harg : (fun r : Fin 3 => gs r (fun i => ex516_τ (x i))) =
        fun r : Fin 3 => ex516_τ (gs r x) := funext fun r => ih r x
    change ex516_p (fun r : Fin 3 => gs r (fun i => ex516_τ (x i))) =
      ex516_τ (ex516_p (fun r : Fin 3 => gs r x))
    rw [harg]; exact ex516_p_τ _

private theorem ex516_term_par {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4} (hf : ex516_alg.TermOp n f) :
    ∃ c : Fin n → ZMod 2, (∑ i, c i) = 1 ∧
      ∀ x : Fin n → ZMod 4, ex516_parBit (f x) = ∑ i, c i * ex516_parBit (x i) := by
  induction hf with
  | proj i => exact ⟨fun j => if j = i then 1 else 0, by simp, fun x => by simp⟩
  | @comp s _ _ gs _ ih =>
    cases s; let ih3 : ∀ r : Fin 3, _ := ih
    choose cs hcs hce using ih3
    refine ⟨fun i => cs 0 i + cs 1 i + cs 2 i, ?_, fun x => ?_⟩
    · simp_rw [Finset.sum_add_distrib, hcs]; decide
    · change ex516_parBit (ex516_p (fun r => gs r x)) = _
      rw [ex516_p_parBit, hce 0 x, hce 1 x, hce 2 x]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring

private theorem ex516_term_blk {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4} (hf : ex516_alg.TermOp n f) :
    ∃ c : Fin n → ZMod 2, (∑ i, c i) = 1 ∧
      ∀ (x : Fin n → ZMod 4) (p : Bool), (∀ i, zmod4Parity (x i) = p) →
        zmod4Parity (f x) = p ∧ zmod4HighBit (f x) = ∑ i, c i * zmod4HighBit (x i) := by
  induction hf with
  | proj i => exact ⟨fun j => if j = i then 1 else 0, by simp, fun x p hp => ⟨hp i, by simp⟩⟩
  | @comp s _ _ gs _ ih =>
    cases s; let ih3 : ∀ r : Fin 3, _ := ih
    choose cs hcs hce using ih3
    refine ⟨fun i => cs 0 i + cs 1 i + cs 2 i, ?_, fun x p hp => ?_⟩
    · simp_rw [Finset.sum_add_distrib, hcs]; decide
    · have hp' : ∀ r : Fin 3, zmod4Parity (gs r x) = p := fun r => (hce r x p hp).1
      refine ⟨?_, ?_⟩
      · change zmod4Parity (ex516_p (fun r => gs r x)) = p
        rw [ex516_p_par]; simp_rw [hp']; cases p <;> decide
      · change zmod4HighBit (ex516_p (fun r => gs r x)) = _
        rw [ex516_p_blk _ p hp', (hce 0 x p hp).2, (hce 1 x p hp).2, (hce 2 x p hp).2]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring

private theorem ex516_term_ψ {n : ℕ} {f : (Fin n → ZMod 4) → ZMod 4} (hf : ex516_alg.TermOp n f) :
    ∃ c : Fin n → ZMod 4, (∑ i, c i) = 1 ∧
      ∀ x y : Fin n → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
        zmod4Parity (f x) ≠ zmod4Parity (f y) ∧
        ex516_ψ (f x, f y) = ∑ i, c i * ex516_ψ (x i, y i) := by
  induction hf with
  | proj i => exact ⟨fun j => if j = i then 1 else 0, by simp, fun x y hxy => ⟨hxy i, by simp⟩⟩
  | @comp s _ _ gs _ ih =>
    cases s; let ih3 : ∀ r : Fin 3, _ := ih
    choose cs hcs hce using ih3
    refine ⟨fun i => cs 0 i - cs 1 i + cs 2 i, ?_, fun x y hxy => ?_⟩
    · simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcs]; decide
    · obtain ⟨hne, hval⟩ := ex516_p_ψ (fun r => gs r x) (fun r => gs r y) fun r => (hce r x y hxy).1
      refine ⟨hne, ?_⟩
      change ex516_ψ (ex516_p (fun r => gs r x), ex516_p (fun r => gs r y)) = _
      rw [hval, (hce 0 x y hxy).2, (hce 1 x y hxy).2, (hce 2 x y hxy).2]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Any Mal'cev operation `q` on `ZMod 4` commuting with `σ, τ`, acting as minority on `{0, 2}`,
`{1, 3}`, and `ZMod 4 / θ`, and acting as `x - y + z` on `S / ψ = ZMod 4` equals `ex516_p` or
`ex516_p'`. -/
private theorem ex516_unique_malcev {q : (Fin 3 → ZMod 4) → ZMod 4}
    (hmal : IsMalcevOp q)
    (hσ : ∀ x, q (fun i => ex516_σ (x i)) = ex516_σ (q x))
    (hτ : ∀ x, q (fun i => ex516_τ (x i)) = ex516_τ (q x))
    (hpar : ∀ x, zmod4Parity (q x) = xor (xor (zmod4Parity (x 0)) (zmod4Parity (x 1)))
      (zmod4Parity (x 2)))
    (hblk : ∀ x, (∀ i, zmod4Parity (x i) = zmod4Parity (x 0)) →
      zmod4HighBit (q x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2))
    (hψ : ∀ x y : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
      zmod4Parity (q x) ≠ zmod4Parity (q y) ∧
      ex516_ψ (q x, q y) = ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2)) :
    q = ex516_p ∨ q = ex516_p' := by
  have hψ_det : ∀ (a b c : ZMod 4), zmod4Parity a ≠ zmod4Parity b →
      ex516_ψ (a, b) = c →
      a = match b.val, c.val with
        | 0, 1 => 1 | 0, 3 => 3 | 1, 0 => 0 | 1, 2 => 2
        | 2, 1 => 3 | 2, 3 => 1 | 3, 0 => 2 | 3, 2 => 0
        | _, _ => 0 := by decide
  have hσ0 : ex516_σ 0 = 2 := by decide
  have hσ1 : ex516_σ 1 = 1 := by decide
  have hσ2 : ex516_σ 2 = 0 := by decide
  have hσ3' : ex516_σ 3 = 3 := by decide
  have hτ0 : ex516_τ 0 = 0 := by decide
  have hτ1 : ex516_τ 1 = 3 := by decide
  have hτ2 : ex516_τ 2 = 2 := by decide
  have hτ3' : ex516_τ 3 = 1 := by decide
  have hp0 : zmod4Parity 0 = false := by decide
  have hp1 : zmod4Parity 1 = true := by decide
  have hσ3 : ∀ a b c : ZMod 4, q ![ex516_σ a, ex516_σ b, ex516_σ c] = ex516_σ (q ![a, b, c]) := by
    intro a b c; convert hσ ![a, b, c] using 2; ext i; fin_cases i <;> rfl
  have hτ3 : ∀ a b c : ZMod 4, q ![ex516_τ a, ex516_τ b, ex516_τ c] = ex516_τ (q ![a, b, c]) := by
    intro a b c; convert hτ ![a, b, c] using 2; ext i; fin_cases i <;> rfl
  have hψ3 : ∀ a0 a1 a2 b0 b1 b2 : ZMod 4,
      zmod4Parity a0 ≠ zmod4Parity b0 → zmod4Parity a1 ≠ zmod4Parity b1 →
      zmod4Parity a2 ≠ zmod4Parity b2 →
      zmod4Parity (q ![a0, a1, a2]) ≠ zmod4Parity (q ![b0, b1, b2]) ∧
      ex516_ψ (q ![a0, a1, a2], q ![b0, b1, b2]) =
        ex516_ψ (a0, b0) - ex516_ψ (a1, b1) + ex516_ψ (a2, b2) := fun a0 a1 a2 b0 b1 b2 h0 h1 h2 =>
    hψ ![a0, a1, a2] ![b0, b1, b2] fun i => by fin_cases i; exacts [h0, h1, h2]
  have h021 : q ![0, 2, 1] = 3 := by
    have ⟨hne, hv⟩ := hψ3 0 2 1 1 1 0 (by decide) (by decide) (by decide)
    rw [(hmal 1 0).2] at hne hv
    have hval := hψ_det _ 0 3 hne (hv.trans (by decide))
    exact hval
  have h130 : q ![1, 3, 0] = 2 := by
    have ⟨hne, hv⟩ := hψ3 1 3 0 0 0 1 (by decide) (by decide) (by decide)
    rw [(hmal 0 1).2] at hne hv
    exact hψ_det _ 1 2 hne (hv.trans (by decide))
  have h013 : q ![0, 1, 3] = 2 := by
    have ⟨hne, hv⟩ := hψ3 0 1 3 1 0 0 (by decide) (by decide) (by decide)
    rw [(hmal 0 1).1] at hne hv
    exact hψ_det _ 1 2 hne (hv.trans (by decide))
  have h102 : q ![1, 0, 2] = 3 := by
    have ⟨hne, hv⟩ := hψ3 1 0 2 0 1 1 (by decide) (by decide) (by decide)
    rw [(hmal 1 0).1] at hne hv
    exact hψ_det _ 0 3 hne (hv.trans (by decide))
  set v : ZMod 4 := q ![0, 1, 0]
  have hv_par : zmod4Parity v = true :=
    (hpar ![0, 1, 0]).trans (by decide)
  have hv13 : v = 1 ∨ v = 3 :=
    (show ∀ z : ZMod 4, zmod4Parity z = true → z = 1 ∨ z = 3 by decide) v hv_par
  have h101' : q ![1, 0, 1] = v + 1 := by
    have ⟨hne, hv⟩ := hψ3 1 0 1 0 1 0 (by decide) (by decide) (by decide)
    change zmod4Parity (q ![1, 0, 1]) ≠ zmod4Parity v at hne
    have hv' : ex516_ψ (q ![1, 0, 1], v) = 2 := hv.trans (by decide)
    rcases hv13 with h1 | h3
    · rw [h1] at hne hv' ⊢; exact (hψ_det _ 1 2 hne hv').trans (by decide)
    · rw [h3] at hne hv' ⊢; exact (hψ_det _ 3 2 hne hv').trans (by decide)
  have h012 : q ![0, 1, 2] = v + 2 := by
    have ⟨hne, hv⟩ := hψ3 0 1 2 1 0 1 (by decide) (by decide) (by decide)
    rw [h101'] at hne hv
    have hv' : ex516_ψ (q ![0, 1, 2], v + 1) = 1 := hv.trans (by decide)
    rcases hv13 with h1 | h3
    · rw [h1] at hne hv' ⊢
      have h11 : (1 : ZMod 4) + 1 = 2 := by decide
      rw [h11] at hne hv'
      exact (hψ_det _ 2 1 hne hv').trans (by decide)
    · rw [h3] at hne hv' ⊢
      have h31 : (3 : ZMod 4) + 1 = 0 := by decide
      rw [h31] at hne hv'
      exact (hψ_det _ 0 1 hne hv').trans (by decide)
  have h103 : q ![1, 0, 3] = v + 3 := by
    have ⟨hne, hv⟩ := hψ3 1 0 3 0 1 0 (by decide) (by decide) (by decide)
    change zmod4Parity (q ![1, 0, 3]) ≠ zmod4Parity v at hne
    have hv' : ex516_ψ (q ![1, 0, 3], v) = 0 := hv.trans (by decide)
    rcases hv13 with h1 | h3
    · rw [h1] at hne hv' ⊢; exact (hψ_det _ 1 0 hne hv').trans (by decide)
    · rw [h3] at hne hv' ⊢; exact (hψ_det _ 3 0 hne hv').trans (by decide)
  have hsame_val : ∀ a b c : ZMod 4,
      zmod4Parity a = zmod4Parity b → zmod4Parity b = zmod4Parity c →
      q ![a, b, c] = a - b + c := fun a b c h1 h2 => by
    apply zmod4_eq_of_parity_highBit
    · rw [hpar]
      have h : ∀ x y z : ZMod 4, zmod4Parity x = zmod4Parity y → zmod4Parity y = zmod4Parity z →
          xor (xor (zmod4Parity x) (zmod4Parity y)) (zmod4Parity z) =
            zmod4Parity (x - y + z) := by decide
      exact h a b c h1 h2
    · have hb := hblk ![a, b, c] fun i => by fin_cases i <;> simp [h1, h2]
      rw [hb]
      have h : ∀ x y z : ZMod 4, zmod4Parity x = zmod4Parity y → zmod4Parity y = zmod4Parity z →
          zmod4HighBit x + zmod4HighBit y + zmod4HighBit z = zmod4HighBit (x - y + z) := by decide
      exact h a b c h1 h2
  have htarget : ∀ (f0 : (Fin 3 → ZMod 4) → ZMod 4),
      (f0 = ex516_p ∧ v = 1) ∨ (f0 = ex516_p' ∧ v = 3) → q = f0 := by
    intro f0 hf0
    funext x
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx]
    have h010 : q ![0, 1, 0] = v := rfl
    have h212 : q ![2, 1, 2] = ex516_σ v := by simpa [hσ0, hσ1, h010] using hσ3 0 1 0
    have h030 : q ![0, 3, 0] = ex516_τ v := by simpa [hτ0, hτ1, h010] using hτ3 0 1 0
    have h232 : q ![2, 3, 2] = ex516_τ (ex516_σ v) := by
      simpa [hτ2, hτ1, h212] using hτ3 2 1 2
    have h303 : q ![3, 0, 3] = ex516_τ (v + 1) := by simpa [hτ1, hτ0, h101'] using hτ3 1 0 1
    have h121 : q ![1, 2, 1] = ex516_σ (v + 1) := by simpa [hσ1, hσ0, h101'] using hσ3 1 0 1
    have h323 : q ![3, 2, 3] = ex516_σ (ex516_τ (v + 1)) := by
      simpa [hσ3', hσ0, h303] using hσ3 3 0 3
    have h210 : q ![2, 1, 0] = ex516_σ (v + 2) := by simpa [hσ0, hσ1, hσ2, h012] using hσ3 0 1 2
    have h032 : q ![0, 3, 2] = ex516_τ (v + 2) := by simpa [hτ0, hτ1, hτ2, h012] using hτ3 0 1 2
    have h230 : q ![2, 3, 0] = ex516_τ (ex516_σ (v + 2)) := by
      simpa [hτ2, hτ1, hτ0, h210] using hτ3 2 1 0
    have h301 : q ![3, 0, 1] = ex516_τ (v + 3) := by simpa [hτ1, hτ0, hτ3', h103] using hτ3 1 0 3
    have h123 : q ![1, 2, 3] = ex516_σ (v + 3) := by simpa [hσ1, hσ0, hσ3', h103] using hσ3 1 0 3
    have h321 : q ![3, 2, 1] = ex516_σ (ex516_τ (v + 3)) := by
      simpa [hσ3', hσ0, hσ1, h301] using hσ3 3 0 1
    have h201 : q ![2, 0, 1] = 3 := by simpa [hσ0, hσ2, hσ1, hσ3', h021] using hσ3 0 2 1
    have h023 : q ![0, 2, 3] = 1 := by simpa [hτ0, hτ2, hτ1, hτ3', h021] using hτ3 0 2 1
    have h203 : q ![2, 0, 3] = 1 := by simpa [hτ2, hτ0, hτ1, hτ3', h201] using hτ3 2 0 1
    have h310 : q ![3, 1, 0] = 2 := by simpa [hτ1, hτ3', hτ0, hτ2, h130] using hτ3 1 3 0
    have h132 : q ![1, 3, 2] = 0 := by simpa [hσ1, hσ3', hσ0, hσ2, h130] using hσ3 1 3 0
    have h312 : q ![3, 1, 2] = 0 := by simpa [hσ3', hσ1, hσ0, hσ2, h310] using hσ3 3 1 0
    have h213 : q ![2, 1, 3] = 0 := by simpa [hσ0, hσ1, hσ3', hσ2, h013] using hσ3 0 1 3
    have h031 : q ![0, 3, 1] = 2 := by simpa [hτ0, hτ1, hτ3', hτ2, h013] using hτ3 0 1 3
    have h231 : q ![2, 3, 1] = 0 := by simpa [hτ2, hτ1, hτ3', hτ0, h213] using hτ3 2 1 3
    have h302 : q ![3, 0, 2] = 1 := by simpa [hτ1, hτ0, hτ2, hτ3', h102] using hτ3 1 0 2
    have h120 : q ![1, 2, 0] = 3 := by simpa [hσ1, hσ0, hσ2, hσ3', h102] using hσ3 1 0 2
    have h320 : q ![3, 2, 0] = 1 := by simpa [hσ3', hσ0, hσ2, hσ1, h302] using hσ3 3 0 2
    have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
    rcases hf0 with ⟨rfl, hv1⟩ | ⟨rfl, hv3⟩
    · rcases hz4 a with rfl | rfl | rfl | rfl <;>
        rcases hz4 b with rfl | rfl | rfl | rfl <;>
        rcases hz4 c with rfl | rfl | rfl | rfl <;>
        first | (rw [(hmal _ _).1]; decide) | (rw [(hmal _ _).2]; decide) |
          (rw [hsame_val _ _ _ (by decide) (by decide)]; decide) |
          (rw [h010, hv1]; decide) | (rw [h212, hv1]; decide) | (rw [h030, hv1]; decide) |
          (rw [h232, hv1]; decide) | (rw [h101', hv1]; decide) | (rw [h303, hv1]; decide) |
          (rw [h121, hv1]; decide) | (rw [h323, hv1]; decide) | (rw [h012, hv1]; decide) |
          (rw [h210, hv1]; decide) | (rw [h032, hv1]; decide) | (rw [h230, hv1]; decide) |
          (rw [h103, hv1]; decide) | (rw [h301, hv1]; decide) | (rw [h123, hv1]; decide) |
          (rw [h321, hv1]; decide) | (rw [h021]; decide) | (rw [h201]; decide) |
          (rw [h023]; decide) | (rw [h203]; decide) | (rw [h130]; decide) |
          (rw [h310]; decide) | (rw [h132]; decide) | (rw [h312]; decide) |
          (rw [h013]; decide) | (rw [h213]; decide) | (rw [h031]; decide) |
          (rw [h231]; decide) | (rw [h102]; decide) | (rw [h302]; decide) |
          (rw [h120]; decide) | (rw [h320]; decide)
    · rcases hz4 a with rfl | rfl | rfl | rfl <;>
        rcases hz4 b with rfl | rfl | rfl | rfl <;>
        rcases hz4 c with rfl | rfl | rfl | rfl <;>
        first | (rw [(hmal _ _).1]; decide) | (rw [(hmal _ _).2]; decide) |
          (rw [hsame_val _ _ _ (by decide) (by decide)]; decide) |
          (rw [h010, hv3]; decide) | (rw [h212, hv3]; decide) | (rw [h030, hv3]; decide) |
          (rw [h232, hv3]; decide) | (rw [h101', hv3]; decide) | (rw [h303, hv3]; decide) |
          (rw [h121, hv3]; decide) | (rw [h323, hv3]; decide) | (rw [h012, hv3]; decide) |
          (rw [h210, hv3]; decide) | (rw [h032, hv3]; decide) | (rw [h230, hv3]; decide) |
          (rw [h103, hv3]; decide) | (rw [h301, hv3]; decide) | (rw [h123, hv3]; decide) |
          (rw [h321, hv3]; decide) | (rw [h021]; decide) | (rw [h201]; decide) |
          (rw [h023]; decide) | (rw [h203]; decide) | (rw [h130]; decide) |
          (rw [h310]; decide) | (rw [h132]; decide) | (rw [h312]; decide) |
          (rw [h013]; decide) | (rw [h213]; decide) | (rw [h031]; decide) |
          (rw [h231]; decide) | (rw [h102]; decide) | (rw [h302]; decide) |
          (rw [h120]; decide) | (rw [h320]; decide)
  rcases hv13 with hv1 | hv3
  · exact Or.inl (htarget ex516_p (Or.inl ⟨rfl, hv1⟩))
  · exact Or.inr (htarget ex516_p' (Or.inr ⟨rfl, hv3⟩))

private theorem ex516_cyclic5_q1 {t : (Fin 5 → ZMod 4) → ZMod 4}
    (ht_term : ex516_alg.TermOp 5 t) (ht_cyc : IsCyclic t) :
    let q₁ : (Fin 3 → ZMod 4) → ZMod 4 := fun x => t (x ∘ ![0, 1, 1, 1, 2])
    (∀ x : Fin 3 → ZMod 4,
      ex516_parBit (q₁ x) = ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 2)) ∧
    (∀ (x : Fin 3 → ZMod 4) (p : Bool), (∀ i, zmod4Parity (x i) = p) →
      zmod4Parity (q₁ x) = p ∧
      zmod4HighBit (q₁ x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2)) ∧
    (∀ x y : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
      zmod4Parity (q₁ x) ≠ zmod4Parity (q₁ y) ∧
      ex516_ψ (q₁ x, q₁ y) = ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2)) := by
  have hpb0 : ex516_parBit 0 = 0 := by decide
  have hpb1 : ex516_parBit 1 = 1 := by decide
  have hhb0 : zmod4HighBit 0 = 0 := by decide
  have hhb2 : zmod4HighBit 2 = 1 := by decide
  have hψ01 : ex516_ψ (0, 1) = 0 := by decide
  have hψ10 : ex516_ψ (1, 0) = 1 := by decide
  obtain ⟨cp, hcp_sum, hcp_eq⟩ := ex516_term_par ht_term
  have hcp1 : ∀ i : Fin 5, cp i = 1 := zmod_cyclic5_all_one (Or.inl rfl) cp hcp_sum fun i => by
    have hback : ∀ k : Fin 5, cp k = cp ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := fun k => by
      let x : Fin 5 → ZMod 4 := Function.update (fun _ => 0) k 1
      have h1 := congrArg ex516_parBit (ht_cyc x)
      rw [hcp_eq x, hcp_eq (fun j => x (cycShift j))] at h1
      have hl : (∑ j : Fin 5, cp j * ex516_parBit (x j)) = cp k := by
        rw [Finset.sum_eq_single k]
        · simp [x, hpb1]
        · intro j _ hj; simp [x, hj, hpb0]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      let k' : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hck' : cycShift k' = k := by fin_cases k <;> decide
      have hr : (∑ j : Fin 5, cp j * ex516_parBit (x (cycShift j))) = cp k' := by
        rw [Finset.sum_eq_single k']
        · simp [x, hck', hpb1]
        · intro j _ hj
          have hne : cycShift j ≠ k := fun heq => hj
            ((show ∀ a b : Fin 5, cycShift b = a →
              b = ⟨(a.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ by decide) k j heq)
          simp [x, hne, hpb0]
        · intro hk'; exact (hk' (Finset.mem_univ k')).elim
      rw [hl, hr] at h1; exact h1
    have h := hback (cycShift i)
    have hb : (⟨((cycShift i).1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
      fin_cases i <;> decide
    rw [hb] at h; exact h.symm
  obtain ⟨cb, hcb_sum, hcb_eq⟩ := ex516_term_blk ht_term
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
  obtain ⟨cψ, hcψ_sum, hcψ_eq⟩ := ex516_term_ψ ht_term
  have hcψ1 : ∀ i : Fin 5, cψ i = 1 := zmod_cyclic5_all_one (Or.inr rfl) cψ hcψ_sum fun i => by
    have hback : ∀ k : Fin 5, cψ k = cψ ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := fun k => by
      let x : Fin 5 → ZMod 4 := Function.update (fun _ => 0) k 1
      let y : Fin 5 → ZMod 4 := Function.update (fun _ => 1) k 0
      have hxy : ∀ j, zmod4Parity (x j) ≠ zmod4Parity (y j) := fun j => by
        by_cases h : j = k
        · subst h; simp only [x, y, Function.update_self]; decide
        · simp only [x, y, Function.update_of_ne h]; decide
      have h1 : ex516_ψ (t x, t y) =
          ex516_ψ (t (fun j => x (cycShift j)), t (fun j => y (cycShift j))) := by
        rw [ht_cyc x, ht_cyc y]
      rw [(hcψ_eq x y hxy).2, (hcψ_eq _ _ (fun j => hxy _)).2] at h1
      have hl : (∑ j : Fin 5, cψ j * ex516_ψ (x j, y j)) = cψ k := by
        rw [Finset.sum_eq_single k]
        · simp [x, y, hψ10]
        · intro j _ hj; simp [x, y, hj, hψ01]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      let k' : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hck' : cycShift k' = k := by fin_cases k <;> decide
      have hr : (∑ j : Fin 5, cψ j * ex516_ψ (x (cycShift j), y (cycShift j))) = cψ k' := by
        rw [Finset.sum_eq_single k']
        · simp [x, y, hck', hψ10]
        · intro j _ hj
          have hne : cycShift j ≠ k := fun heq => hj
            ((show ∀ a b : Fin 5, cycShift b = a →
              b = ⟨(a.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ by decide) k j heq)
          simp [x, y, hne, hψ01]
        · intro hk'; exact (hk' (Finset.mem_univ k')).elim
      rw [hl, hr] at h1; exact h1
    have h := hback (cycShift i)
    have hb : (⟨((cycShift i).1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
      fin_cases i <;> decide
    rw [hb] at h; exact h.symm
  refine ⟨fun x => ?_, fun x p hp => ?_, fun x y hxy => ?_⟩
  · dsimp only; rw [hcp_eq]; simp_rw [hcp1, one_mul, Fin.sum_univ_five]
    change ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 1) +
      ex516_parBit (x 1) + ex516_parBit (x 2) = _
    have h3 : ∀ z : ZMod 2, z + z + z = z := by decide
    have : ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 1) +
        ex516_parBit (x 1) + ex516_parBit (x 2) =
        ex516_parBit (x 0) + (ex516_parBit (x 1) + ex516_parBit (x 1) + ex516_parBit (x 1)) +
          ex516_parBit (x 2) := by ring
    rw [this, h3]
  · obtain ⟨h1, h2⟩ := hcb_eq (x ∘ ![0, 1, 1, 1, 2]) p (fun i => hp _)
    refine ⟨h1, h2.trans ?_⟩
    simp_rw [hcb1, one_mul, Fin.sum_univ_five]
    change zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 1) +
      zmod4HighBit (x 1) + zmod4HighBit (x 2) = _
    have h3 : ∀ z : ZMod 2, z + z + z = z := by decide
    have : zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 1) +
        zmod4HighBit (x 1) + zmod4HighBit (x 2) =
        zmod4HighBit (x 0) + (zmod4HighBit (x 1) + zmod4HighBit (x 1) + zmod4HighBit (x 1)) +
          zmod4HighBit (x 2) := by ring
    rw [this, h3]
  · obtain ⟨h1, h2⟩ := hcψ_eq (x ∘ ![0, 1, 1, 1, 2]) (y ∘ ![0, 1, 1, 1, 2]) (fun i => hxy _)
    refine ⟨h1, h2.trans ?_⟩
    simp_rw [hcψ1, one_mul, Fin.sum_univ_five]
    change ex516_ψ (x 0, y 0) + ex516_ψ (x 1, y 1) + ex516_ψ (x 1, y 1) +
      ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2) = _
    have h3 : ∀ z : ZMod 4, z + z + z = -z := by decide
    have : ex516_ψ (x 0, y 0) + ex516_ψ (x 1, y 1) + ex516_ψ (x 1, y 1) +
        ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2) =
        ex516_ψ (x 0, y 0) + (ex516_ψ (x 1, y 1) + ex516_ψ (x 1, y 1) + ex516_ψ (x 1, y 1)) +
          ex516_ψ (x 2, y 2) := by ring
    rw [this, h3]; ring

private theorem ex516_q1_to_q2 {q₁ : (Fin 3 → ZMod 4) → ZMod 4}
    (hq₁_term : ex516_alg.TermOp 3 q₁)
    (hq₁_par : ∀ x : Fin 3 → ZMod 4,
      ex516_parBit (q₁ x) = ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 2))
    (hq₁_blk : ∀ (x : Fin 3 → ZMod 4) (p : Bool), (∀ i, zmod4Parity (x i) = p) →
      zmod4Parity (q₁ x) = p ∧
      zmod4HighBit (q₁ x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2))
    (hq₁_ψ : ∀ x y : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
      zmod4Parity (q₁ x) ≠ zmod4Parity (q₁ y) ∧
      ex516_ψ (q₁ x, q₁ y) = ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2)) :
    let q₂ : (Fin 3 → ZMod 4) → ZMod 4 := fun x => q₁ ![x 0, x 1, q₁ ![x 1, x 1, x 2]]
    (∀ a b : ZMod 4, q₂ ![a, a, b] = b) ∧
    (∀ x : Fin 3 → ZMod 4,
      ex516_parBit (q₂ x) = ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 2)) ∧
    (∀ (x : Fin 3 → ZMod 4) (p : Bool), (∀ i, zmod4Parity (x i) = p) →
      zmod4Parity (q₂ x) = p ∧
      zmod4HighBit (q₂ x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2)) ∧
    (∀ x y : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
      zmod4Parity (q₂ x) ≠ zmod4Parity (q₂ y) ∧
      ex516_ψ (q₂ x, q₂ y) = ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2)) := by
  have hpar_cases : ∀ a b : ZMod 4, zmod4Parity a = zmod4Parity b → a = b ∨ a = b + 2 := by decide
  have hpar_eq_of_bit : ∀ a b : ZMod 4,
      ex516_parBit a = ex516_parBit b → zmod4Parity a = zmod4Parity b := by decide
  refine ⟨fun a b => ?_, fun x => ?_, fun x p hp => ?_, fun x y hxy => ?_⟩
  · change q₁ ![a, a, q₁ ![a, a, b]] = b
    have hpar_ab : zmod4Parity (q₁ ![a, a, b]) = zmod4Parity b := hpar_eq_of_bit _ _ (by
      rw [hq₁_par]; change ex516_parBit a + ex516_parBit a + ex516_parBit b = ex516_parBit b
      have : ∀ z : ZMod 2, z + z = 0 := by decide
      rw [this, zero_add])
    by_cases hsame : zmod4Parity a = zmod4Parity b
    · have hq1 : q₁ ![a, a, b] = b := zmod4_eq_of_parity_highBit hpar_ab (by
        rw [(hq₁_blk ![a, a, b] (zmod4Parity a) (fun i => by fin_cases i <;> simp [hsame])).2]
        change zmod4HighBit a + zmod4HighBit a + zmod4HighBit b = zmod4HighBit b
        have : ∀ z : ZMod 2, z + z = 0 := by decide
        rw [this, zero_add])
      rw [hq1, hq1]
    · rcases hpar_cases _ b hpar_ab with h1 | h2
      · rw [h1, h1]
      · rw [h2]
        cases hb : zmod4Parity b
        · have hσa : ex516_σ a = a :=
            (show ∀ u v : ZMod 4, zmod4Parity u ≠ zmod4Parity v → zmod4Parity v = false →
              ex516_σ u = u by decide) a b hsame hb
          have hσb : ex516_σ b = b + 2 :=
            (show ∀ v : ZMod 4, zmod4Parity v = false → ex516_σ v = v + 2 by decide) b hb
          have hσb2 : ex516_σ (b + 2) = b :=
            (show ∀ v : ZMod 4, zmod4Parity v = false → ex516_σ (v + 2) = v by decide) b hb
          have h := ex516_term_σ hq₁_term ![a, a, b]
          have harg : (fun i : Fin 3 => ex516_σ ((![a, a, b] : Fin 3 → ZMod 4) i)) =
              ![a, a, b + 2] := by ext i; fin_cases i <;> simp [hσa, hσb]
          rw [harg, h2, hσb2] at h; exact h
        · have hτa : ex516_τ a = a :=
            (show ∀ u v : ZMod 4, zmod4Parity u ≠ zmod4Parity v → zmod4Parity v = true →
              ex516_τ u = u by decide) a b hsame hb
          have hτb : ex516_τ b = b + 2 :=
            (show ∀ v : ZMod 4, zmod4Parity v = true → ex516_τ v = v + 2 by decide) b hb
          have hτb2 : ex516_τ (b + 2) = b :=
            (show ∀ v : ZMod 4, zmod4Parity v = true → ex516_τ (v + 2) = v by decide) b hb
          have h := ex516_term_τ hq₁_term ![a, a, b]
          have harg : (fun i : Fin 3 => ex516_τ ((![a, a, b] : Fin 3 → ZMod 4) i)) =
              ![a, a, b + 2] := by ext i; fin_cases i <;> simp [hτa, hτb]
          rw [harg, h2, hτb2] at h; exact h
  · dsimp only; rw [hq₁_par]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hq₁_par]
    exact (show ∀ a b c : ZMod 2, a + b + (b + b + c) = a + b + c by decide) _ _ _
  · have hin := hq₁_blk ![x 1, x 1, x 2] p fun i => by fin_cases i <;> exact hp _
    have hout := hq₁_blk ![x 0, x 1, q₁ ![x 1, x 1, x 2]] p fun i => by
      fin_cases i; exacts [hp 0, hp 1, hin.1]
    refine ⟨hout.1, hout.2.trans ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hin.2]
    exact (show ∀ a b c : ZMod 2, a + b + (b + b + c) = a + b + c by decide) _ _ _
  · have hin := hq₁_ψ ![x 1, x 1, x 2] ![y 1, y 1, y 2] fun i => by fin_cases i <;> exact hxy _
    have hout := hq₁_ψ ![x 0, x 1, q₁ ![x 1, x 1, x 2]] ![y 0, y 1, q₁ ![y 1, y 1, y 2]] fun i => by
      fin_cases i; exacts [hxy 0, hxy 1, hin.1]
    refine ⟨hout.1, hout.2.trans ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hin.2]; ring

private theorem ex516_q2_to_q3 {q₂ : (Fin 3 → ZMod 4) → ZMod 4}
    (hq₂_term : ex516_alg.TermOp 3 q₂)
    (hq₂_left : ∀ a b : ZMod 4, q₂ ![a, a, b] = b)
    (hq₂_par : ∀ x : Fin 3 → ZMod 4,
      ex516_parBit (q₂ x) = ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 2))
    (hq₂_blk : ∀ (x : Fin 3 → ZMod 4) (p : Bool), (∀ i, zmod4Parity (x i) = p) →
      zmod4Parity (q₂ x) = p ∧
      zmod4HighBit (q₂ x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2))
    (hq₂_ψ : ∀ x y : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
      zmod4Parity (q₂ x) ≠ zmod4Parity (q₂ y) ∧
      ex516_ψ (q₂ x, q₂ y) = ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2)) :
    let q₃ : (Fin 3 → ZMod 4) → ZMod 4 := fun x => q₂ ![q₂ ![x 0, x 1, x 1], x 1, x 2]
    IsMalcevOp q₃ ∧
    (∀ x : Fin 3 → ZMod 4,
      zmod4Parity (q₃ x) = xor (xor (zmod4Parity (x 0)) (zmod4Parity (x 1)))
        (zmod4Parity (x 2))) ∧
    (∀ x : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) = zmod4Parity (x 0)) →
      zmod4HighBit (q₃ x) = zmod4HighBit (x 0) + zmod4HighBit (x 1) + zmod4HighBit (x 2)) ∧
    (∀ x y : Fin 3 → ZMod 4, (∀ i, zmod4Parity (x i) ≠ zmod4Parity (y i)) →
      zmod4Parity (q₃ x) ≠ zmod4Parity (q₃ y) ∧
      ex516_ψ (q₃ x, q₃ y) = ex516_ψ (x 0, y 0) - ex516_ψ (x 1, y 1) + ex516_ψ (x 2, y 2)) := by
  have hpar_cases : ∀ a b : ZMod 4, zmod4Parity a = zmod4Parity b → a = b ∨ a = b + 2 := by decide
  have hpar_eq_of_bit : ∀ a b : ZMod 4,
      ex516_parBit a = ex516_parBit b → zmod4Parity a = zmod4Parity b := by decide
  refine ⟨fun x y => ?_, fun x => ?_, fun x hx => ?_, fun x y hxy => ?_⟩
  · refine ⟨?_, ?_⟩
    · change q₂ ![q₂ ![y, x, x], x, x] = y
      have hpar_yx : zmod4Parity (q₂ ![y, x, x]) = zmod4Parity y := hpar_eq_of_bit _ _ (by
        rw [hq₂_par]; change ex516_parBit y + ex516_parBit x + ex516_parBit x = ex516_parBit y
        exact (show ∀ a b : ZMod 2, a + b + b = a by decide) _ _)
      by_cases hsame : zmod4Parity y = zmod4Parity x
      · have hq2 : q₂ ![y, x, x] = y := zmod4_eq_of_parity_highBit hpar_yx (by
          rw [(hq₂_blk ![y, x, x] (zmod4Parity x) (fun i => by fin_cases i <;> simp [hsame])).2]
          change zmod4HighBit y + zmod4HighBit x + zmod4HighBit x = zmod4HighBit y
          exact (show ∀ a b : ZMod 2, a + b + b = a by decide) _ _)
        rw [hq2, hq2]
      · rcases hpar_cases _ y hpar_yx with h1 | h2
        · rw [h1, h1]
        · rw [h2]
          cases hy : zmod4Parity y
          · have hσx : ex516_σ x = x :=
              (show ∀ u v : ZMod 4, zmod4Parity u ≠ zmod4Parity v → zmod4Parity u = false →
                ex516_σ v = v by decide) y x hsame hy
            have hσy : ex516_σ y = y + 2 :=
              (show ∀ u : ZMod 4, zmod4Parity u = false → ex516_σ u = u + 2 by decide) y hy
            have hσy2 : ex516_σ (y + 2) = y :=
              (show ∀ u : ZMod 4, zmod4Parity u = false → ex516_σ (u + 2) = u by decide) y hy
            have h := ex516_term_σ hq₂_term ![y, x, x]
            have harg : (fun i : Fin 3 => ex516_σ ((![y, x, x] : Fin 3 → ZMod 4) i)) =
                ![y + 2, x, x] := by ext i; fin_cases i <;> simp [hσx, hσy]
            rw [harg, h2, hσy2] at h; exact h
          · have hτx : ex516_τ x = x :=
              (show ∀ u v : ZMod 4, zmod4Parity u ≠ zmod4Parity v → zmod4Parity u = true →
                ex516_τ v = v by decide) y x hsame hy
            have hτy : ex516_τ y = y + 2 :=
              (show ∀ u : ZMod 4, zmod4Parity u = true → ex516_τ u = u + 2 by decide) y hy
            have hτy2 : ex516_τ (y + 2) = y :=
              (show ∀ u : ZMod 4, zmod4Parity u = true → ex516_τ (u + 2) = u by decide) y hy
            have h := ex516_term_τ hq₂_term ![y, x, x]
            have harg : (fun i : Fin 3 => ex516_τ ((![y, x, x] : Fin 3 → ZMod 4) i)) =
                ![y + 2, x, x] := by ext i; fin_cases i <;> simp [hτx, hτy]
            rw [harg, h2, hτy2] at h; exact h
    · change q₂ ![q₂ ![x, x, x], x, y] = y
      have hxxx : q₂ ![x, x, x] = x := by
        convert hq₂_term.idempotent ex516_idempotent x using 1
        congr 1; ext i; fin_cases i <;> rfl
      rw [hxxx]; exact hq₂_left x y
  · have hbit : ex516_parBit (q₂ ![q₂ ![x 0, x 1, x 1], x 1, x 2]) =
        ex516_parBit (x 0) + ex516_parBit (x 1) + ex516_parBit (x 2) := by
      rw [hq₂_par]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hq₂_par]
      exact (show ∀ a b c : ZMod 2, a + b + b + b + c = a + b + c by decide) _ _ _
    exact (show ∀ qv a b c : ZMod 4,
      ex516_parBit qv = ex516_parBit a + ex516_parBit b + ex516_parBit c →
      zmod4Parity qv = xor (xor (zmod4Parity a) (zmod4Parity b)) (zmod4Parity c) by decide)
      _ (x 0) (x 1) (x 2) hbit
  · have hin := hq₂_blk ![x 0, x 1, x 1] (zmod4Parity (x 0)) fun i => by
      fin_cases i <;> exact hx _
    have hout := hq₂_blk ![q₂ ![x 0, x 1, x 1], x 1, x 2] (zmod4Parity (x 0)) fun i => by
      fin_cases i; exacts [hin.1, hx 1, hx 2]
    refine hout.2.trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hin.2]
    exact (show ∀ a b c : ZMod 2, a + b + b + b + c = a + b + c by decide) _ _ _
  · have hin := hq₂_ψ ![x 0, x 1, x 1] ![y 0, y 1, y 1] fun i => by fin_cases i <;> exact hxy _
    have hout := hq₂_ψ ![q₂ ![x 0, x 1, x 1], x 1, x 2] ![q₂ ![y 0, y 1, y 1], y 1,
      y 2] fun i => by
      fin_cases i; exacts [hin.1, hxy 1, hxy 2]
    refine ⟨hout.1, hout.2.trans ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hin.2]; ring

private theorem ex516_p_of_p'_mem {C : Clone (ZMod 4)} (hp'C : ex516_p' ∈ C.ops 3) :
    ex516_p ∈ C.ops 3 := by
  have hp_from_p' : ex516_p = fun x =>
      ex516_p' ![x 0, ex516_p' ![x 0, ex516_p' ![x 0, x 2, x 1], ex516_p' ![x 1, x 2, x 1]],
        x 2] := by
    funext x
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx]
    exact (show ∀ a b c : ZMod 4, ex516_p ![a, b, c] =
      ex516_p' ![a, ex516_p' ![a, ex516_p' ![a, c, b], ex516_p' ![b, c, b]], c] by decide)
      (x 0) (x 1) (x 2)
  rw [hp_from_p']
  have h03 : (0 : ℕ) < 3 := by decide
  have ha : (fun x : Fin 3 → ZMod 4 => ex516_p' ![x 0, x 2, x 1]) ∈ C.ops 3 := by
    convert C.minor h03 h03 hp'C ![0, 2, 1] using 1
    funext x; congr 1; ext i; fin_cases i <;> rfl
  have hb : (fun x : Fin 3 → ZMod 4 => ex516_p' ![x 1, x 2, x 1]) ∈ C.ops 3 := by
    convert C.minor h03 h03 hp'C ![1, 2, 1] using 1
    funext x; congr 1; ext i; fin_cases i <;> rfl
  have hc : (fun x : Fin 3 → ZMod 4 =>
      ex516_p' ![x 0, ex516_p' ![x 0, x 2, x 1], ex516_p' ![x 1, x 2, x 1]]) ∈ C.ops 3 := by
    convert C.comp h03 h03 hp'C
      (g := ![fun x => x 0, fun x => ex516_p' ![x 0, x 2, x 1],
        fun x => ex516_p' ![x 1, x 2, x 1]])
      (fun i => by fin_cases i; exacts [C.proj 0, ha, hb]) using 1
    funext x; congr 1; ext i; fin_cases i <;> rfl
  have hgoal_eq : (fun x : Fin 3 → ZMod 4 =>
      ex516_p' ![x 0, ex516_p' ![x 0, ex516_p' ![x 0, x 2, x 1], ex516_p' ![x 1, x 2, x 1]],
        x 2]) = (fun x => ex516_p' (fun i =>
      (![fun x => x 0, fun x =>
        ex516_p' ![x 0, ex516_p' ![x 0, x 2, x 1], ex516_p' ![x 1, x 2, x 1]],
        fun x => x 2] i) x)) := by
    funext x; congr 1; ext i; fin_cases i <;> rfl
  rw [hgoal_eq]
  exact C.comp h03 h03 hp'C (fun i => by fin_cases i; exacts [C.proj 0, hc, C.proj 2])

private theorem ex516_isMinimalTaylor : ex516_alg.IsMinimalTaylor := by
  refine ⟨ex516_isTaylor, fun C hClt hCT => ?_⟩
  have hCid : C.toFinAlg.IsIdempotent := fun s a =>
    (FinAlg.mem_clone_iff.mp (hClt.1 _ s.2.2)).idempotent ex516_idempotent a
  obtain ⟨t, htC, ht_cyc⟩ := exists_cyclic_of_isTaylor hCid hCT (by decide : Nat.Prime 5)
    (by simp)
  rw [FinAlg.toFinAlg_clone C] at htC
  have ht_term : ex516_alg.TermOp 5 t := FinAlg.mem_clone_iff.mp (hClt.1 5 htC)
  let q₁ : (Fin 3 → ZMod 4) → ZMod 4 := fun x => t (x ∘ ![0, 1, 1, 1, 2])
  let q₂ : (Fin 3 → ZMod 4) → ZMod 4 := fun x => q₁ ![x 0, x 1, q₁ ![x 1, x 1, x 2]]
  let q₃ : (Fin 3 → ZMod 4) → ZMod 4 := fun x => q₂ ![q₂ ![x 0, x 1, x 1], x 1, x 2]
  have h03 : (0 : ℕ) < 3 := by decide
  have hq₁C : q₁ ∈ C.ops 3 := C.minor (by decide : 0 < 5) h03 htC ![0, 1, 1, 1, 2]
  have hq₂C : q₂ ∈ C.ops 3 := by
    have hinner : (fun x : Fin 3 → ZMod 4 => q₁ ![x 1, x 1, x 2]) ∈ C.ops 3 := by
      convert C.minor h03 h03 hq₁C ![1, 1, 2] using 1
      funext x; congr 1; ext i; fin_cases i <;> rfl
    have heq : q₂ = (fun x => q₁ (fun i =>
        (![fun x => x 0, fun x => x 1, fun x => q₁ ![x 1, x 1, x 2]] i) x)) := by
      funext x; exact congrArg q₁ (funext fun i => by fin_cases i <;> rfl)
    rw [heq]
    exact C.comp h03 h03 hq₁C (fun i => by fin_cases i; exacts [C.proj 0, C.proj 1, hinner])
  have hq₃C : q₃ ∈ C.ops 3 := by
    have hinner : (fun x : Fin 3 → ZMod 4 => q₂ ![x 0, x 1, x 1]) ∈ C.ops 3 := by
      convert C.minor h03 h03 hq₂C ![0, 1, 1] using 1
      funext x; congr 1; ext i; fin_cases i <;> rfl
    have heq : q₃ = (fun x => q₂ (fun i =>
        (![fun x => q₂ ![x 0, x 1, x 1], fun x => x 1, fun x => x 2] i) x)) := by
      funext x; exact congrArg q₂ (funext fun i => by fin_cases i <;> rfl)
    rw [heq]
    exact C.comp h03 h03 hq₂C (fun i => by fin_cases i; exacts [hinner, C.proj 1, C.proj 2])
  have hq₁_term : ex516_alg.TermOp 3 q₁ := FinAlg.mem_clone_iff.mp (hClt.1 3 hq₁C)
  have hq₂_term : ex516_alg.TermOp 3 q₂ := FinAlg.mem_clone_iff.mp (hClt.1 3 hq₂C)
  have hq₃_term : ex516_alg.TermOp 3 q₃ := FinAlg.mem_clone_iff.mp (hClt.1 3 hq₃C)
  obtain ⟨hq₁_par, hq₁_blk, hq₁_ψ⟩ := ex516_cyclic5_q1 ht_term ht_cyc
  obtain ⟨hq₂_left, hq₂_par, hq₂_blk, hq₂_ψ⟩ := ex516_q1_to_q2 hq₁_term hq₁_par hq₁_blk hq₁_ψ
  obtain ⟨hq₃_mal, hq₃_par, hq₃_blk, hq₃_ψ⟩ :=
    ex516_q2_to_q3 hq₂_term hq₂_left hq₂_par hq₂_blk hq₂_ψ
  rcases ex516_unique_malcev hq₃_mal (ex516_term_σ hq₃_term) (ex516_term_τ hq₃_term)
      hq₃_par hq₃_blk hq₃_ψ with hqp | hqp'
  · exact hClt.2 (FinAlg.clone_le_iff.mpr fun s => by
      cases s; change ex516_p ∈ C.ops 3; rw [← hqp]; exact hq₃C)
  · exact hClt.2 (FinAlg.clone_le_iff.mpr fun _ => ex516_p_of_p'_mem (hqp' ▸ hq₃C))

private def ex516_theta : ex516_alg.Congruence where
  rel x y := zmod4Parity x = zmod4Parity y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  compat s := by
    cases s
    change ∀ (xs ys : Fin 3 → ZMod 4), (∀ i, zmod4Parity (xs i) = zmod4Parity (ys i)) →
      zmod4Parity (ex516_p xs) = zmod4Parity (ex516_p ys)
    intro xs ys hxy
    rw [ex516_p_par, ex516_p_par, hxy 0, hxy 1, hxy 2]

private theorem ex516_all_le_theta (α : ex516_alg.Congruence) (hαprop : α.IsProper) :
    α ≤ ex516_theta := fun u v huv => by
  by_contra hne
  apply hαprop
  have hmul : ∀ a1 a2 b1 b2 c1 c2 : ZMod 4, α.rel a1 a2 → α.rel b1 b2 → α.rel c1 c2 →
      α.rel (ex516_p ![a1, b1, c1]) (ex516_p ![a2, b2, c2]) := fun a1 a2 b1 b2 c1 c2 h1 h2 h3 =>
    α.compat PUnit.unit ![a1, b1, c1] ![a2, b2, c2] fun i => by fin_cases i; exacts [h1, h2, h3]
  have h01_top : α.rel 0 1 → α = FinAlg.Congruence.top _ := fun h01 => by
    have h02 : α.rel 0 2 := by
      have h := hmul 0 1 0 0 0 1 h01 (α.iseqv.refl 0) h01
      exact (show ex516_p ![0, 0, 0] = 0 by decide) ▸
        (show ex516_p ![1, 0, 1] = 2 by decide) ▸ h
    have h13 : α.rel 1 3 := by
      have h := hmul 0 0 1 1 0 2 (α.iseqv.refl 0) (α.iseqv.refl 1) h02
      exact (show ex516_p ![0, 1, 0] = 1 by decide) ▸
        (show ex516_p ![0, 1, 2] = 3 by decide) ▸ h
    have hall0 : ∀ z : ZMod 4, α.rel z 0 := fun z => by
      fin_cases z
      · exact α.iseqv.refl 0
      · exact α.iseqv.symm h01
      · exact α.iseqv.symm h02
      · exact α.iseqv.trans (α.iseqv.symm h13) (α.iseqv.symm h01)
    ext x y; exact ⟨fun _ => trivial, fun _ => α.iseqv.trans (hall0 x) (α.iseqv.symm (hall0 y))⟩
  have h23_to_01 : α.rel 2 3 → α.rel 0 1 := fun h23 => by
    have h := hmul 2 3 2 2 0 0 h23 (α.iseqv.refl 2) (α.iseqv.refl 0)
    exact (show ex516_p ![2, 2, 0] = 0 by decide) ▸
      (show ex516_p ![3, 2, 0] = 1 by decide) ▸ h
  have h03_to_01 : α.rel 0 3 → α.rel 0 1 := fun h03 => by
    have h := hmul 0 3 0 0 0 3 h03 (α.iseqv.refl 0) h03
    have h02 : α.rel 0 2 := (show ex516_p ![0, 0, 0] = 0 by decide) ▸
      (show ex516_p ![3, 0, 3] = 2 by decide) ▸ h
    exact h23_to_01 (α.iseqv.trans (α.iseqv.symm h02) h03)
  have h12_to_01 : α.rel 1 2 → α.rel 0 1 := fun h12 => by
    have h := hmul 1 2 1 1 0 0 h12 (α.iseqv.refl 1) (α.iseqv.refl 0)
    have h03 : α.rel 0 3 := (show ex516_p ![1, 1, 0] = 0 by decide) ▸
      (show ex516_p ![2, 1, 0] = 3 by decide) ▸ h
    exact h03_to_01 h03
  apply h01_top
  have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hz4 u with rfl | rfl | rfl | rfl <;> rcases hz4 v with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact huv
  · exact (hne (show zmod4Parity 0 = zmod4Parity 2 by decide)).elim
  · exact h03_to_01 huv
  · exact α.iseqv.symm huv
  · exact (hne rfl).elim
  · exact h12_to_01 huv
  · exact (hne (show zmod4Parity 1 = zmod4Parity 3 by decide)).elim
  · exact (hne (show zmod4Parity 2 = zmod4Parity 0 by decide)).elim
  · exact h12_to_01 (α.iseqv.symm huv)
  · exact (hne rfl).elim
  · exact h23_to_01 huv
  · exact h03_to_01 (α.iseqv.symm huv)
  · exact (hne (show zmod4Parity 3 = zmod4Parity 1 by decide)).elim
  · exact h23_to_01 (α.iseqv.symm huv)
  · exact (hne rfl).elim

private theorem ex516_gen_opp (a b : ZMod 4) (hab : zmod4Parity a ≠ zmod4Parity b) :
    ex516_alg.sgPair a b = Set.univ := by
  have ha := ex516_alg.left_mem_sgPair a b
  have hb := ex516_alg.right_mem_sgPair a b
  have hsub := ex516_alg.sg_isSubuniverse {a, b}
  have hp3 : ∀ x y z : ZMod 4, x ∈ ex516_alg.sgPair a b → y ∈ ex516_alg.sgPair a b →
      z ∈ ex516_alg.sgPair a b → ex516_p ![x, y, z] ∈ ex516_alg.sgPair a b :=
    fun x y z hx hy hz =>
      hsub PUnit.unit ![x, y, z] fun i => by fin_cases i; exacts [hx, hy, hz]
  have hstep : ∀ (x y : ZMod 4), x ∈ ex516_alg.sgPair a b → y ∈ ex516_alg.sgPair a b →
      zmod4Parity x ≠ zmod4Parity y → ∀ z : ZMod 4, z ∈ ex516_alg.sgPair a b := by
    intro x y hx hy hxy z
    have h1 := hp3 x y x hx hy hx
    have h2 := hp3 y x y hy hx hy
    have h3 := hp3 x y (ex516_p ![y, x, y]) hx hy h2
    have h4 := hp3 y x (ex516_p ![x, y, x]) hy hx h1
    have hall : ∀ u v w : ZMod 4, zmod4Parity u ≠ zmod4Parity v →
        w = u ∨ w = v ∨ w = ex516_p ![u, v, u] ∨ w = ex516_p ![v, u, v] ∨
        w = ex516_p ![u, v, ex516_p ![v, u, v]] ∨ w = ex516_p ![v, u, ex516_p ![u, v, u]] := by
      decide
    rcases hall x y z hxy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  ext z; exact ⟨fun _ => trivial, fun _ => hstep a b ha hb hab z⟩

/-- Example 5.16: `(ZMod 4; p)` is a minimal Taylor Mal'cev algebra whose unique maximal congruence
`θ` has classes `{0, 2}` and `{1, 3}`, and every pair of elements in different `θ`-classes is a
minimal abelian edge witnessed by `θ`. -/
theorem ex516_spec :
    ex516_alg.IsIdempotent ∧
    IsMalcevOp ex516_p ∧
    ex516_alg.IsMinimalTaylor ∧
    (∃ θ : ex516_alg.Congruence,
      (∀ x y : ZMod 4, θ.rel x y ↔ zmod4Parity x = zmod4Parity y) ∧
      θ.IsMaximal ∧
      (∀ α : ex516_alg.Congruence, α.IsProper → α ≤ θ) ∧
      ∀ a b : ZMod 4, zmod4Parity a ≠ zmod4Parity b →
        ex516_alg.sgPair a b = Set.univ ∧
        ∃ θE : (ex516_alg.sgPairAlg a b).Congruence,
          (∀ u v : ex516_alg.sgPair a b, θE.rel u v ↔ θ.rel u.1 v.1) ∧
          ex516_alg.IsAbelianEdgeWitness a b θE ∧ ex516_alg.IsMinimalWitness a b θE) := by
  let θ := ex516_theta
  have hθprop : θ.IsProper := fun htop => by
    have h : zmod4Parity 0 = zmod4Parity 1 := by
      change θ.rel 0 1; rw [htop]; trivial
    exact absurd h (by decide)
  have hθmax : θ.IsMaximal := ⟨hθprop, fun β hβgt => by
    by_contra hprop; exact hβgt.2 (ex516_all_le_theta β hprop)⟩
  refine ⟨ex516_idempotent, ex516_malcev, ex516_isMinimalTaylor, θ, fun _ _ => Iff.rfl, hθmax,
    ex516_all_le_theta, fun a b hab => ?_⟩
  have hgen := ex516_gen_opp a b hab
  let θE : (ex516_alg.sgPairAlg a b).Congruence :=
    { rel := fun u v => θ.rel u.1 v.1
      iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => θ.compat s (fun i => (us i).1) (fun i => (vs i).1) huv }
  have hθEprop : θE.IsProper := fun htop => hab (by
    have h : θE.rel ⟨a, ex516_alg.left_mem_sgPair a b⟩ ⟨b, ex516_alg.right_mem_sgPair a b⟩ := by
      rw [htop]; trivial
    exact h)
  have hθEmax : θE.IsMaximal := ⟨hθEprop, fun β hβgt => by
    let βA : ex516_alg.Congruence :=
      { rel := fun u v => β.rel ⟨u, hgen.symm ▸ Set.mem_univ u⟩ ⟨v, hgen.symm ▸ Set.mem_univ v⟩
        iseqv := ⟨fun _ => β.iseqv.1 _, fun h => β.iseqv.2 h, fun h1 h2 => β.iseqv.3 h1 h2⟩
        compat := fun s us vs huv => β.compat s
          (fun i => ⟨us i, hgen.symm ▸ Set.mem_univ (us i)⟩)
          (fun i => ⟨vs i, hgen.symm ▸ Set.mem_univ (vs i)⟩) huv }
    have hβAtop : βA = FinAlg.Congruence.top _ := by
      by_contra hprop
      exact hβgt.2 fun u v huv => ex516_all_le_theta βA hprop u.1 v.1 huv
    ext u v; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have h : βA.rel u.1 v.1 := by rw [hβAtop]; trivial
    exact h⟩
  have hθEab : ((ex516_alg.sgPairAlg a b).quotient θE).IsAbelian := by
    let qPar : Quotient θE.toSetoid → Bool :=
      Quotient.lift (fun u => zmod4Parity u.1) (fun _ _ h => h)
    have hxor3 : ∀ a1 a2 b1 b2 c1 c2 : Bool,
        xor (xor (xor a1 b1) c1) (xor (xor a2 b2) c2) =
          xor (xor (xor a1 a2) (xor b1 b2)) (xor c1 c2) := by decide
    refine ⟨{
      rel := fun p q => xor (qPar p.1) (qPar p.2) = xor (qPar q.1) (qPar q.2)
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      compat := fun s ps qs hpq => by
        have hqPar_interp : ∀ ws : Fin ((AlgSignature.single 3 (by decide)).arity s) →
            Quotient θE.toSetoid,
            qPar (((ex516_alg.sgPairAlg a b).quotient θE).interp s ws) =
            xor (xor (qPar (ws (0 : Fin 3))) (qPar (ws (1 : Fin 3)))) (qPar (ws (2 : Fin 3))) := by
          intro ws
          cases s
          choose u hu using fun i : Fin 3 => Quotient.exists_rep (ws i)
          have h1 : ws = fun i => Quotient.mk θE.toSetoid (u i) :=
            funext fun i => (hu i).symm
          have h2 := (congrArg (fun f => qPar (((ex516_alg.sgPairAlg a b).quotient θE).interp
            PUnit.unit f)) h1).trans
            (congrArg qPar (FinAlg.quotient_interp_mk (𝒜 := ex516_alg.sgPairAlg a b) (θ := θE)
              PUnit.unit u))
          have h3 : qPar (Quotient.mk θE.toSetoid
              ((ex516_alg.sgPairAlg a b).interp PUnit.unit u)) =
              xor (xor (qPar (ws (0 : Fin 3))) (qPar (ws (1 : Fin 3))))
                (qPar (ws (2 : Fin 3))) := by
            change zmod4Parity (ex516_p (fun i => (u i).1)) = _
            rw [ex516_p_par, ← hu 0, ← hu 1, ← hu 2]; rfl
          exact h2.trans h3
        have hL := congrArg₂ xor (hqPar_interp (fun i => (ps i).1))
          (hqPar_interp (fun i => (ps i).2))
        have hR := congrArg₂ xor (hqPar_interp (fun i => (qs i).1))
          (hqPar_interp (fun i => (qs i).2))
        have h0 : xor (qPar (ps (0 : Fin 3)).1) (qPar (ps (0 : Fin 3)).2) =
            xor (qPar (qs (0 : Fin 3)).1) (qPar (qs (0 : Fin 3)).2) := by
          cases s; exact hpq (0 : Fin 3)
        have h1 : xor (qPar (ps (1 : Fin 3)).1) (qPar (ps (1 : Fin 3)).2) =
            xor (qPar (qs (1 : Fin 3)).1) (qPar (qs (1 : Fin 3)).2) := by
          cases s; exact hpq (1 : Fin 3)
        have h2 : xor (qPar (ps (2 : Fin 3)).1) (qPar (ps (2 : Fin 3)).2) =
            xor (qPar (qs (2 : Fin 3)).1) (qPar (qs (2 : Fin 3)).2) := by
          cases s; exact hpq (2 : Fin 3)
        exact hL.trans ((hxor3 _ _ _ _ _ _).trans
          ((congrArg₂ xor (congrArg₂ xor h0 h1) h2).trans
            ((hxor3 _ _ _ _ _ _).symm.trans hR.symm))) },
      fun p q => by
        change xor (qPar p) (qPar p) = xor (qPar q) (qPar q)
        cases qPar p <;> cases qPar q <;> rfl,
      fun p q r h => by
        induction p using Quotient.ind with | _ u =>
        induction q using Quotient.ind with | _ v =>
        induction r using Quotient.ind with | _ w =>
        apply Quotient.sound
        change zmod4Parity u.1 = zmod4Parity v.1
        change xor (zmod4Parity u.1) (zmod4Parity v.1) =
          xor (zmod4Parity w.1) (zmod4Parity w.1) at h
        cases h1 : zmod4Parity u.1 <;> cases h2 : zmod4Parity v.1 <;>
          cases h3 : zmod4Parity w.1 <;> simp_all⟩
  refine ⟨hgen, θE, fun _ _ => Iff.rfl, ⟨hθEprop, hθEab⟩, hθEmax, fun a' b' ha' hb' =>
    (ex516_gen_opp a'.1 b'.1 (by rw [← ha', ← hb']; exact hab)).trans hgen.symm⟩

end

end Papers.arxiv_2104_11808
