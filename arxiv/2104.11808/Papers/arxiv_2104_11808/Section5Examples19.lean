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

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5Center
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section6Omitting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 & Appendix C Examples (Part 2): Example 5.19 (`ex:abelian_closed_not_enough`)

This module formalizes Example 5.19 (`Sec5-MinimalTaylor.tex:479-491`, `AppC-Sec5.tex:1066-1075`):
the four-element minimal Taylor algebra `({0, 1, 2, *}; ·)` showing that stability under abelian
edges in Theorem 5.20 (`thm:abs_stable`) cannot be replaced by the absence of minimal abelian edges
leaving `{*}`.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

public section

/-- Binary operation `·` on `Fin 4` (with `3` standing for `*`) from Example 5.19. -/
@[expose] def ex519_op (x : Fin 2 → Fin 4) : Fin 4 :=
  match x 0, x 1 with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 3
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 3

/-- Four-element algebra `({0, 1, 2, *}; ·)` from Example 5.19. -/
@[expose] def ex519_alg : FinAlg (AlgSignature.single 2 (by decide)) (Fin 4) :=
  FinAlg.ofOp (by decide : 0 < 2) ex519_op

/-- Quotient map `Fin 4 → ZMod 3` identifying `0` and `3` (blocks `{0, *}, {1}, {2}`). -/
@[expose] def ex519_q (x : Fin 4) : ZMod 3 :=
  match x with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0

private theorem ex519_idempotent : ex519_alg.IsIdempotent := fun s a => by
  cases s; fin_cases a <;> decide

private theorem ex519_comm : IsBinaryCommutative ex519_op := fun x y => by
  fin_cases x <;> fin_cases y <;> decide

private theorem ex519_isTaylor : ex519_alg.IsTaylor := by
  have hcyc2 : IsCyclic ex519_op := fun x => by
    have h1 : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i => x (cycShift i)) = ![x 1, x 0] := by ext i; fin_cases i <;> rfl
    rw [h2]; conv_lhs => rw [h1]; exact ex519_comm (x 0) (x 1)
  exact (thm_cyclic ex519_idempotent).1.mpr
    ⟨2, by decide, ex519_op, ex519_alg.interp_mem_clone PUnit.unit, hcyc2⟩

private theorem ex519_q_hom (x y : Fin 4) :
    ex519_q (ex519_op ![x, y]) = 2 * ex519_q x + 2 * ex519_q y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem ex519_q_term {n : ℕ} {f : (Fin n → Fin 4) → Fin 4} (hf : ex519_alg.TermOp n f) :
    ∃ c : Fin n → ZMod 3, (∑ i, c i) = 1 ∧
      ∀ x : Fin n → Fin 4, ex519_q (f x) = ∑ i, c i * ex519_q (x i) := by
  induction hf with
  | proj i =>
    refine ⟨fun j => if j = i then 1 else 0, by simp, fun x => by simp⟩
  | @comp s _ _ gs _ ih =>
    cases s
    obtain ⟨c0, hc0, h0⟩ := ih (0 : Fin 2)
    obtain ⟨c1, hc1, h1⟩ := ih (1 : Fin 2)
    refine ⟨fun i => 2 * c0 i + 2 * c1 i, ?_, fun x => ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc0, hc1]; decide
    · change ex519_q (ex519_op (fun r => gs r x)) = _
      have harg : (fun r : Fin 2 => gs r x) = ![gs (0 : Fin 2) x, gs (1 : Fin 2) x] := by
        ext r; fin_cases r <;> rfl
      rw [harg, ex519_q_hom, h0 x, h1 x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring

private theorem ex519_03_sub : ex519_alg.IsSubuniverse ({0, 3} : Set (Fin 4)) := by
  intro s xs hxs
  cases s
  have h0 := hxs (0 : Fin 2); have h1 := hxs (1 : Fin 2)
  have hxeq : xs = ![xs (0 : Fin 2), xs (1 : Fin 2)] := by ext i; fin_cases i <;> rfl
  change ex519_op xs ∈ ({0, 3} : Set (Fin 4)); rw [hxeq]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> decide

private theorem ex519_012_sub : ex519_alg.IsSubuniverse ({0, 1, 2} : Set (Fin 4)) := by
  intro s xs hxs
  cases s
  have h0 := hxs (0 : Fin 2); have h1 := hxs (1 : Fin 2)
  have hxeq : xs = ![xs (0 : Fin 2), xs (1 : Fin 2)] := by ext i; fin_cases i <;> rfl
  change ex519_op xs ∈ ({0, 1, 2} : Set (Fin 4)); rw [hxeq]
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rw [h0, h1] <;> decide

/-- Every proper congruence of `ex519_alg` refines the congruence `ex519_q x = ex519_q y`. -/
private theorem ex519_proper_cong_le_q (r : ex519_alg.Congruence) (hrprop : r.IsProper) :
    ∀ u v : Fin 4, r.rel u v → ex519_q u = ex519_q v := by
  intro u v huv
  by_contra hnq
  apply hrprop
  have hmul : ∀ a1 a2 b1 b2 : Fin 4, r.rel a1 a2 → r.rel b1 b2 →
      r.rel (ex519_op ![a1, b1]) (ex519_op ![a2, b2]) := fun a1 a2 b1 b2 h1 h2 =>
    r.compat PUnit.unit ![a1, b1] ![a2, b2] fun i => by fin_cases i; exacts [h1, h2]
  have h01_top : r.rel 0 1 → r = FinAlg.Congruence.top _ := fun h01 => by
    have h21 : r.rel 2 1 := by
      convert hmul 0 1 1 1 h01 (r.iseqv.refl 1) using 1 <;> decide
    have h32 : r.rel 3 2 := by
      convert hmul 0 1 3 3 h01 (r.iseqv.refl 3) using 1 <;> decide
    have hall1 : ∀ z : Fin 4, r.rel z 1 := fun z => by
      fin_cases z
      · exact h01
      · exact r.iseqv.refl 1
      · exact h21
      · exact r.iseqv.trans h32 h21
    ext x y; exact ⟨fun _ => trivial, fun _ => r.iseqv.trans (hall1 x) (r.iseqv.symm (hall1 y))⟩
  have h12_to_01 : r.rel 1 2 → r.rel 0 1 := fun h12 => by
    have h : r.rel 1 0 := by convert hmul 1 2 1 1 h12 (r.iseqv.refl 1) using 1 <;> decide
    exact r.iseqv.symm h
  apply h01_top
  fin_cases u <;> fin_cases v
  · exact (hnq rfl).elim
  · exact huv
  · have h12 : r.rel 1 2 := by convert hmul 0 2 2 2 huv (r.iseqv.refl 2) using 1 <;> decide
    exact r.iseqv.trans huv (r.iseqv.symm h12)
  · exact (hnq (by decide)).elim
  · exact r.iseqv.symm huv
  · exact (hnq rfl).elim
  · exact h12_to_01 huv
  · have h12 : r.rel 1 2 := by convert hmul 1 3 1 1 huv (r.iseqv.refl 1) using 1 <;> decide
    exact h12_to_01 h12
  · have h21 : r.rel 2 1 := by convert hmul 2 0 2 2 huv (r.iseqv.refl 2) using 1 <;> decide
    exact r.iseqv.trans (r.iseqv.symm huv) h21
  · exact h12_to_01 (r.iseqv.symm huv)
  · exact (hnq rfl).elim
  · have h21 : r.rel 2 1 := by convert hmul 2 3 2 2 huv (r.iseqv.refl 2) using 1 <;> decide
    exact h12_to_01 (r.iseqv.symm h21)
  · exact (hnq (by decide)).elim
  · have h21 : r.rel 2 1 := by convert hmul 3 1 1 1 huv (r.iseqv.refl 1) using 1 <;> decide
    exact h12_to_01 (r.iseqv.symm h21)
  · have h12 : r.rel 1 2 := by convert hmul 3 2 2 2 huv (r.iseqv.refl 2) using 1 <;> decide
    exact h12_to_01 h12
  · exact (hnq rfl).elim

private theorem ex519_isMinimalTaylor : ex519_alg.IsMinimalTaylor := by
  refine ⟨ex519_isTaylor, fun C hClt hCT => ?_⟩
  have hCid : C.toFinAlg.IsIdempotent := fun s a =>
    (FinAlg.mem_clone_iff.mp (hClt.1 _ s.2.2)).idempotent ex519_idempotent a
  obtain ⟨t, htC, ht_cyc⟩ := exists_cyclic_of_isTaylor hCid hCT (by decide : Nat.Prime 5)
    (by simp)
  rw [FinAlg.toFinAlg_clone C] at htC
  have ht_term : ex519_alg.TermOp 5 t := FinAlg.mem_clone_iff.mp (hClt.1 5 htC)
  obtain ⟨c, hcsum, hct⟩ := ex519_q_term ht_term
  have hc_eq : ∀ i : Fin 5, c i = 2 := by
    have hback : ∀ k : Fin 5, c k = c ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := fun k => by
      let y : Fin 5 → Fin 4 := Function.update (fun _ => 0) k 1
      have hy := congrArg ex519_q (ht_cyc y)
      rw [hct y, hct (fun j => y (cycShift j))] at hy
      have hly : (∑ j : Fin 5, c j * ex519_q (y j)) = c k := by
        rw [Finset.sum_eq_single k]
        · simp [y, ex519_q]
        · intro j _ hj; simp [y, hj, ex519_q]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      let k' : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hck' : cycShift k' = k := by fin_cases k <;> decide
      have hry : (∑ j : Fin 5, c j * ex519_q (y (cycShift j))) = c k' := by
        rw [Finset.sum_eq_single k']
        · simp [y, hck', ex519_q]
        · intro j _ hj
          have hne : cycShift j ≠ k := fun heq => hj
            ((show ∀ a b : Fin 5, cycShift b = a →
              b = ⟨(a.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ by decide) k j heq)
          simp [y, hne, ex519_q]
        · intro hk'; exact (hk' (Finset.mem_univ k')).elim
      rw [hly, hry] at hy; exact hy
    have hshift : ∀ i : Fin 5, c i = c (cycShift i) := fun i => by
      have h := hback (cycShift i)
      have hb : (⟨((cycShift i).1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
        fin_cases i <;> decide
      rw [hb] at h; exact h.symm
    have hall : ∀ i : Fin 5, c i = c 0 := fun i => by
      fin_cases i
      · rfl
      · exact (hshift 0).symm
      · exact (hshift 1).symm.trans (hshift 0).symm
      · exact (hshift 2).symm.trans ((hshift 1).symm.trans (hshift 0).symm)
      · exact (hshift 3).symm.trans
          ((hshift 2).symm.trans ((hshift 1).symm.trans (hshift 0).symm))
    have h5 : 5 * c 0 = 1 := by
      have := hcsum
      simp_rw [hall] at this
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hc0 : c 0 = 2 := by
      generalize hv : c 0 = z at h5 ⊢
      fin_cases z <;> first | rfl | (exfalso; revert h5; decide)
    intro i; rw [hall i, hc0]
  let e03 : ({0, 3} : Set (Fin 4)) ≃ Bool :=
    { toFun := fun x => decide (x.1 = 3)
      invFun := fun b => if b then ⟨3, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        rcases hv with rfl | h
        · decide
        · simp [Set.mem_singleton_iff.mp h])
      right_inv := fun b => by cases b <;> decide }
  obtain ⟨t03, ht03_term, ht03_eq⟩ := termOp_restrict_spec ex519_03_sub ht_term
  have h03_or : ∀ {k : ℕ} {g : (Fin k → ({0, 3} : Set (Fin 4))) → ({0, 3} : Set (Fin 4))},
      (ex519_alg.restrict {0, 3} ex519_03_sub).TermOp k g →
      (fun u : Fin k → Bool => e03 (g (fun i => e03.symm (u i)))) ∈ orClone.ops k := by
    intro k g hg
    induction hg with
    | proj i => convert orClone.proj i using 1; funext u; exact e03.apply_symm_apply (u i)
    | @comp s n hn gs _ ih =>
      cases s
      have hor_eq : (fun u : Fin 2 → Bool =>
          e03 ((ex519_alg.restrict {0, 3} ex519_03_sub).interp PUnit.unit
            (fun r => e03.symm (u r)))) = orBoolOp := by
        funext u
        have hu : u = ![u 0, u 1] := by ext r; fin_cases r <;> rfl
        rw [hu]; cases u 0 <;> cases u 1 <;> decide
      have hstep := orClone.comp (by decide : 0 < 2) hn
        ((FinAlg.ofOp (by decide : 0 < 2) orBoolOp).interp_mem_clone PUnit.unit) ih
      convert hstep using 1
      funext u
      change e03 ((ex519_alg.restrict {0, 3} ex519_03_sub).interp PUnit.unit
        (fun r => gs r (fun i => e03.symm (u i)))) =
        orBoolOp (fun r => e03 (gs r (fun i => e03.symm (u i))))
      have := congrFun hor_eq (fun r => e03 (gs r (fun i => e03.symm (u i))))
      simpa [e03.symm_apply_apply] using this
  let tB : (Fin 5 → Bool) → Bool := fun u => e03 (t03 (fun i => e03.symm (u i)))
  have htB_cyc : IsCyclic tB := fun u => by
    dsimp only [tB]; congr 1; apply Subtype.ext
    rw [ht03_eq, ht03_eq]; exact ht_cyc (fun i => (e03.symm (u i)).1)
  have htB_any := orClone_cyclic_eq_any (by decide : 0 < 5) (h03_or ht03_term) htB_cyc
  have hminor_eq : (fun u : Fin 2 → Fin 4 => t (u ∘ ![0, 0, 0, 0, 1])) = ex519_op := by
    funext u
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    rw [hu]
    have hq_val : ∀ a b : Fin 4,
        ex519_q (t (![a, b] ∘ ![0, 0, 0, 0, 1])) = 2 * ex519_q a + 2 * ex519_q b := fun a b => by
      rw [hct]; simp_rw [hc_eq]; rw [Fin.sum_univ_five]
      change 2 * ex519_q a + 2 * ex519_q a + 2 * ex519_q a + 2 * ex519_q a + 2 * ex519_q b =
        2 * ex519_q a + 2 * ex519_q b
      have h4 : (2 : ZMod 3) + 2 + 2 + 2 = 2 := by decide
      have hsum : 2 * ex519_q a + 2 * ex519_q a + 2 * ex519_q a + 2 * ex519_q a =
          (2 + 2 + 2 + 2) * ex519_q a := by ring
      rw [hsum, h4]
    have h012_val : ∀ a b : Fin 4, a ∈ ({0, 1, 2} : Set (Fin 4)) →
        b ∈ ({0, 1, 2} : Set (Fin 4)) →
        t (![a, b] ∘ ![0, 0, 0, 0, 1]) = ex519_op ![a, b] := fun a b ha hb => by
      have hmem : t (![a, b] ∘ ![0, 0, 0, 0, 1]) ∈ ({0, 1, 2} : Set (Fin 4)) :=
        ex519_012_sub.termOp ht_term fun i => by fin_cases i <;> assumption
      have hqe : ex519_q (t (![a, b] ∘ ![0, 0, 0, 0, 1])) = ex519_q (ex519_op ![a, b]) :=
        (hq_val a b).trans (ex519_q_hom a b).symm
      have hmem2 : ex519_op ![a, b] ∈ ({0, 1, 2} : Set (Fin 4)) :=
        ex519_012_sub PUnit.unit ![a, b] fun i => by fin_cases i <;> assumption
      generalize hw : t (![a, b] ∘ ![0, 0, 0, 0, 1]) = w at hmem hqe
      generalize hz : ex519_op ![a, b] = z at hmem2 hqe
      rcases hmem with rfl | rfl | rfl <;> rcases hmem2 with rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hqe; decide)
    have h03_val : ∀ a b : Fin 4, a ∈ ({0, 3} : Set (Fin 4)) →
        b ∈ ({0, 3} : Set (Fin 4)) →
        t (![a, b] ∘ ![0, 0, 0, 0, 1]) = ex519_op ![a, b] := fun a b ha hb => by
      let va : ({0, 3} : Set (Fin 4)) := ⟨a, ha⟩
      let vb : ({0, 3} : Set (Fin 4)) := ⟨b, hb⟩
      have h1 : e03 (t03 (fun i => ![va, vb] (![0, 0, 0, 0, 1] i))) =
          tB (fun i => e03 (![va, vb] (![0, 0, 0, 0, 1] i))) := by
        dsimp only [tB]; congr 2; funext i; exact (e03.symm_apply_apply _).symm
      have h2 := htB_any (fun i => e03 (![va, vb] (![0, 0, 0, 0, 1] i)))
      have h3 : (t03 (fun i => ![va, vb] (![0, 0, 0, 0, 1] i))).1 =
          t (![a, b] ∘ ![0, 0, 0, 0, 1]) := by
        rw [ht03_eq]; congr 1; funext i; fin_cases i <;> rfl
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have htB0 : tB (fun _ => false) = false := by
          cases hv : tB (fun _ => false)
          · rfl
          · obtain ⟨i, hi⟩ := (htB_any _).mp hv; exact Bool.noConfusion hi
        have heq : t03 (fun i => ![va, vb] (![0, 0, 0, 0, 1] i)) = ⟨0, Or.inl rfl⟩ := by
          apply e03.injective
          rw [h1]
          have harg : (fun i : Fin 5 => e03 (![va, vb] (![0, 0, 0, 0, 1] i))) = fun _ => false := by
            funext i; fin_cases i <;> decide
          rw [harg, htB0]; decide
        rw [← h3, heq]; decide
      · have heq : t03 (fun i => ![va, vb] (![0, 0, 0, 0, 1] i)) = ⟨3, Or.inr rfl⟩ :=
          e03.injective (h1.trans (h2.mpr ⟨4, by decide⟩))
        rw [← h3, heq]; decide
      · have heq : t03 (fun i => ![va, vb] (![0, 0, 0, 0, 1] i)) = ⟨3, Or.inr rfl⟩ :=
          e03.injective (h1.trans (h2.mpr ⟨0, by decide⟩))
        rw [← h3, heq]; decide
      · have heq : t03 (fun i => ![va, vb] (![0, 0, 0, 0, 1] i)) = ⟨3, Or.inr rfl⟩ :=
          e03.injective (h1.trans (h2.mpr ⟨0, by decide⟩))
        rw [← h3, heq]; decide
    have hz4 : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases hz4 (u 0) with ha | ha | ha | ha <;> rcases hz4 (u 1) with hb | hb | hb | hb <;>
      rw [ha, hb]
    · exact h012_val 0 0 (by simp) (by simp)
    · exact h012_val 0 1 (by simp) (by simp)
    · exact h012_val 0 2 (by simp) (by simp)
    · exact h03_val 0 3 (by simp) (by simp)
    · exact h012_val 1 0 (by simp) (by simp)
    · exact h012_val 1 1 (by simp) (by simp)
    · exact h012_val 1 2 (by simp) (by simp)
    · have hq13 := hq_val 1 3
      generalize hw : t (![(1 : Fin 4), 3] ∘ ![0, 0, 0, 0, 1]) = w at hq13 ⊢
      fin_cases w <;> first | decide | (exfalso; revert hq13; decide)
    · exact h012_val 2 0 (by simp) (by simp)
    · exact h012_val 2 1 (by simp) (by simp)
    · exact h012_val 2 2 (by simp) (by simp)
    · have hq23 := hq_val 2 3
      generalize hw : t (![(2 : Fin 4), 3] ∘ ![0, 0, 0, 0, 1]) = w at hq23 ⊢
      fin_cases w <;> first | decide | (exfalso; revert hq23; decide)
    · exact h03_val 3 0 (by simp) (by simp)
    · have hq31 := hq_val 3 1
      generalize hw : t (![(3 : Fin 4), 1] ∘ ![0, 0, 0, 0, 1]) = w at hq31 ⊢
      fin_cases w <;> first | decide | (exfalso; revert hq31; decide)
    · have hq32 := hq_val 3 2
      generalize hw : t (![(3 : Fin 4), 2] ∘ ![0, 0, 0, 0, 1]) = w at hq32 ⊢
      fin_cases w <;> first | decide | (exfalso; revert hq32; decide)
    · exact h03_val 3 3 (by simp) (by simp)
  have hop_in_C : ex519_op ∈ C.ops 2 := by
    rw [← hminor_eq]; exact C.minor (by decide) (by decide) htC ![0, 0, 0, 0, 1]
  exact hClt.2 (FinAlg.clone_le_iff.mpr fun _ => hop_in_C)

private theorem ex519_min_sem03 : ex519_alg.IsMinimalSemilatticeEdge 0 3 := by
  have hsg03 : ex519_alg.sgPair 0 3 = {0, 3} := Set.Subset.antisymm
    (ex519_alg.sg_min ex519_03_sub Set.Subset.rfl)
    (by rintro x (rfl | rfl); exacts [ex519_alg.left_mem_sgPair 0 3,
      ex519_alg.right_mem_sgPair 0 3])
  let θ0 : (ex519_alg.sgPairAlg 0 3).Congruence := FinAlg.Congruence.bot _
  have hθ0prop : θ0.IsProper := fun htop => by
    have h : θ0.rel ⟨0, ex519_alg.left_mem_sgPair 0 3⟩
        ⟨3, ex519_alg.right_mem_sgPair 0 3⟩ := by rw [htop]; trivial
    change (⟨0, ex519_alg.left_mem_sgPair 0 3⟩ : ex519_alg.sgPair 0 3) =
      ⟨3, ex519_alg.right_mem_sgPair 0 3⟩ at h
    exact absurd (congrArg Subtype.val h) (by decide)
  refine ⟨θ0, ⟨hθ0prop, ex519_op, ex519_alg.interp_mem_clone PUnit.unit,
    Subtype.ext (by decide), Subtype.ext (by decide), Subtype.ext (by decide),
    Subtype.ext (by decide)⟩, ⟨hθ0prop, fun α hαgt => ?_⟩, fun a' b' ha' hb' => ?_⟩
  · ext u v; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hex : ∃ x y : ex519_alg.sgPair 0 3, α.rel x y ∧ x ≠ y := by
      by_contra hno; push Not at hno
      exact hαgt.2 fun x y hxy => hno x y hxy
    obtain ⟨x, y, hxy, hne⟩ := hex
    have hmem : ∀ z : ex519_alg.sgPair 0 3, z.1 = 0 ∨ z.1 = 3 := fun z =>
      (Set.ext_iff.mp hsg03 z.1).mp z.2
    have h2 : ∀ z : ex519_alg.sgPair 0 3, z = x ∨ z = y := fun z => by
      rcases hmem z with hz | hz <;> rcases hmem x with hx | hx <;>
        rcases hmem y with hy | hy
      · exact Or.inl (Subtype.ext (hz.trans hx.symm))
      · exact Or.inl (Subtype.ext (hz.trans hx.symm))
      · exact Or.inr (Subtype.ext (hz.trans hy.symm))
      · exact (hne (Subtype.ext (hx.trans hy.symm))).elim
      · exact (hne (Subtype.ext (hx.trans hy.symm))).elim
      · exact Or.inr (Subtype.ext (hz.trans hy.symm))
      · exact Or.inl (Subtype.ext (hz.trans hx.symm))
      · exact Or.inl (Subtype.ext (hz.trans hx.symm))
    rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl
    · exact α.iseqv.refl _
    · exact hxy
    · exact α.iseqv.symm hxy
    · exact α.iseqv.refl _
  · rw [← congrArg Subtype.val ha', ← congrArg Subtype.val hb']

private theorem ex519_012_aff :
    (ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) ex519_012_sub).IsAffineModule := by
  let e : ({0, 1, 2} : Set (Fin 4)) ≃ ZMod 3 :=
    { toFun := fun x => ex519_q x.1
      invFun := fun z => match z with
        | 0 => ⟨0, Or.inl rfl⟩
        | 1 => ⟨1, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨2, Or.inr (Or.inr rfl)⟩
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        rcases hv with rfl | rfl | h
        · decide
        · decide
        · simp [ex519_q, Set.mem_singleton_iff.mp h])
      right_inv := fun z => by fin_cases z <;> rfl }
  let instG : AddCommGroup ({0, 1, 2} : Set (Fin 4)) := e.addCommGroup
  let instM : Module (ZMod 3) ({0, 1, 2} : Set (Fin 4)) :=
    { smul := fun r x => e.symm (r * e x)
      one_smul := fun x => by change e.symm (1 * e x) = x; simp
      mul_smul := fun r s x => by
        change e.symm (r * s * e x) = e.symm (r * e (e.symm (s * e x))); simp [mul_assoc]
      smul_zero := fun r => by change e.symm (r * e (e.symm 0)) = e.symm 0; simp
      smul_add := fun r x y => by
        change e.symm (r * e (e.symm (e x + e y))) =
          e.symm (e (e.symm (r * e x)) + e (e.symm (r * e y)))
        simp [mul_add]
      add_smul := fun r s x => by
        change e.symm ((r + s) * e x) = e.symm (e (e.symm (r * e x)) + e (e.symm (s * e x)))
        simp [add_mul]
      zero_smul := fun x => by change e.symm (0 * e x) = e.symm 0; simp }
  let _ : AddCommGroup ({0, 1, 2} : Set (Fin 4)) := instG
  let _ : Module (ZMod 3) ({0, 1, 2} : Set (Fin 4)) := instM
  let ℬ := ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) ex519_012_sub
  have h22 : (fun x : Fin 2 → ({0, 1, 2} : Set (Fin 4)) => (2 : ZMod 3) • x 0 +
      (2 : ZMod 3) • x 1) ∈ ℬ.clone.ops 2 := by
    have hfun : (fun x : Fin 2 → ({0, 1, 2} : Set (Fin 4)) => (2 : ZMod 3) • x 0 +
        (2 : ZMod 3) • x 1) = ℬ.interp PUnit.unit := by
      funext x; apply e.injective
      change e (e.symm (e (e.symm (2 * ex519_q (x 0).1)) +
        e (e.symm (2 * ex519_q (x 1).1)))) = ex519_q (ex519_op (fun i => (x i).1))
      simp only [Equiv.apply_symm_apply]
      have harg : (fun i : Fin 2 => (x i).1) = ![(x 0).1, (x 1).1] := by ext i; fin_cases i <;> rfl
      rw [harg, ex519_q_hom]
    rw [hfun]; exact ℬ.interp_mem_clone PUnit.unit
  have hmal : (fun x : Fin 3 → ({0, 1, 2} : Set (Fin 4)) => x 0 - x 1 + x 2) ∈
      ℬ.clone.ops 3 := by
    have h02 : (fun x : Fin 3 → ({0, 1, 2} : Set (Fin 4)) =>
        (2 : ZMod 3) • x 0 + (2 : ZMod 3) • x 2) ∈ ℬ.clone.ops 3 :=
      ℬ.clone.minor (by decide : 0 < 2) (by decide : 0 < 3) h22 ![0, 2]
    convert ℬ.clone.comp (by decide : 0 < 2) (by decide : 0 < 3) h22
      (g := ![fun x => (2 : ZMod 3) • x 0 + (2 : ZMod 3) • x 2, fun x => x 1])
      (fun i => by fin_cases i; exacts [h02, ℬ.clone.proj 1]) using 1
    funext x; apply e.injective
    change e (e.symm (e (e.symm (e (x 0) - e (x 1))) + e (x 2))) =
      e (e.symm (e (e.symm (2 * e (e.symm (e (e.symm (2 * e (x 0))) +
        e (e.symm (2 * e (x 2))))))) + e (e.symm (2 * e (x 1)))))
    simp only [Equiv.apply_symm_apply]
    have h4 : (2 : ZMod 3) * 2 = 1 := by decide
    have h2m : (2 : ZMod 3) = -1 := by decide
    calc e (x 0) - e (x 1) + e (x 2)
        = 1 * e (x 0) + 1 * e (x 2) + (-1) * e (x 1) := by ring
      _ = (2 * 2) * e (x 0) + (2 * 2) * e (x 2) + 2 * e (x 1) := by rw [h4, ← h2m]
      _ = 2 * (2 * e (x 0) + 2 * e (x 2)) + 2 * e (x 1) := by ring
  refine ⟨instG, ZMod 3, inferInstance, instM, le_antisymm ?_ ?_⟩
  · rw [FinAlg.clone_le_iff]; intro s; cases s
    let f2 : (Fin 2 → ({0, 1, 2} : Set (Fin 4))) → ({0, 1, 2} : Set (Fin 4)) :=
      fun x => ℬ.interp PUnit.unit x
    change f2 ∈ (FinAlg.affineModuleClone (ZMod 3) ({0, 1, 2} : Set (Fin 4))).ops 2
    rw [FinAlg.mem_affineModuleClone_iff _ _ (by decide)]
    refine ⟨![(2 : ZMod 3), 2], by decide, fun x => ?_⟩
    rw [Fin.sum_univ_two]; apply e.injective
    change ex519_q (ex519_op (fun i => (x i).1)) =
      e (e.symm (e (e.symm (2 * ex519_q (x 0).1)) + e (e.symm (2 * ex519_q (x 1).1))))
    simp only [Equiv.apply_symm_apply]
    have harg : (fun i : Fin 2 => (x i).1) = ![(x 0).1, (x 1).1] := by ext i; fin_cases i <;> rfl
    rw [harg, ex519_q_hom]
  · intro n f hf
    by_cases hn0 : n = 0
    · subst hn0; exact (FinAlg.not_mem_affineModuleClone_zero _ _ _ hf).elim
    · rw [FinAlg.mem_affineModuleClone_iff _ _ hn0] at hf
      obtain ⟨r, hrsum, hfeq⟩ := hf
      have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hstep_comb : ∀ (k : ℕ) (c : Fin n → ZMod 3),
          (∑ i, c i) = 1 → (Finset.univ.filter fun i : Fin n => c i ≠ 0).card ≤ k →
          (fun x : Fin n → ({0, 1, 2} : Set (Fin 4)) => ∑ i, c i • x i) ∈ ℬ.clone.ops n := by
        intro k
        induction k with
        | zero =>
          intro c hcs hcard
          have hemp : ∀ i : Fin n, c i = 0 := fun i => by
            by_contra hne
            have : 1 ≤ (Finset.univ.filter fun j : Fin n => c j ≠ 0).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
            omega
          have : (∑ i : Fin n, c i) = 0 := Finset.sum_eq_zero fun i _ => hemp i
          rw [hcs] at this; exact absurd this (by decide)
        | succ k ih =>
          intro c hcs hcard
          let S := Finset.univ.filter fun i : Fin n => c i ≠ 0
          by_cases h1 : S.card ≤ 1
          · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
              by_contra hall; push Not at hall
              have : (∑ i : Fin n, c i) = 0 := Finset.sum_eq_zero fun i _ => hall i
              rw [hcs] at this; exact absurd this (by decide)
            have hrest : ∀ j : Fin n, j ≠ i₀ → c j = 0 := fun j hj => by
              by_contra hne
              have h2 : 2 ≤ S.card := by
                have hsub : ({i₀, j} : Finset (Fin n)) ⊆ S := by
                  intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
                  · rw [Finset.mem_singleton.mp hu]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
                calc 2 = ({i₀, j} : Finset (Fin n)).card := (Finset.card_pair hj.symm).symm
                  _ ≤ S.card := Finset.card_le_card hsub
              omega
            have hci0 : c i₀ = 1 := by
              rw [← hcs, Finset.sum_eq_single i₀]
              · intro j _ hj; exact hrest j hj
              · intro h; exact (h (Finset.mem_univ _)).elim
            convert ℬ.clone.proj i₀ using 1
            funext x; rw [Finset.sum_eq_single i₀]
            · rw [hci0, one_smul]
            · intro j _ hj; rw [hrest j hj, zero_smul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · obtain ⟨i₁, hi₁S, i₂, hi₂S, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            have hci1 : c i₁ ≠ 0 := (Finset.mem_filter.mp hi₁S).2
            have hci2 : c i₂ ≠ 0 := (Finset.mem_filter.mp hi₂S).2
            have hvals : c i₁ = 1 ∨ c i₁ = 2 := by
              generalize hv : c i₁ = z at hci1 ⊢
              fin_cases z
              · exact (hci1 rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hvals with h1eq | h2eq
            · let c' : Fin n → ZMod 3 := fun j =>
                if j = i₁ then 0 else if j = i₂ then c i₂ + 1 else c j
              have hc'sum : (∑ j, c' j) = 1 := by
                have hdiff : ∑ j, c' j = ∑ j, (c j + (if j = i₂ then (1 : ZMod 3) else 0) -
                    (if j = i₁ then (1 : ZMod 3) else 0)) :=
                  Finset.sum_congr rfl fun j _ => by
                    dsimp only [c']; by_cases h1j : j = i₁
                    · subst h1j; simp [hne, h1eq]
                    · by_cases h2j : j = i₂
                      · subst h2j; simp [h1j]
                      · simp [h1j, h2j]
                rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                simp [hcs]
              have hc'card : (Finset.univ.filter fun j => c' j ≠ 0).card ≤ k := by
                have hsub : (Finset.univ.filter fun j => c' j ≠ 0) ⊆ S.erase i₁ := by
                  intro j hj; have hne' := (Finset.mem_filter.mp hj).2
                  have hji1 : j ≠ i₁ := fun h => hne' (by simp [c', h])
                  refine Finset.mem_erase.mpr ⟨hji1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ?_⟩⟩
                  by_cases hji2 : j = i₂
                  · subst hji2; exact hci2
                  · simpa [c', hji1, hji2] using hne'
                have hle := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hi₁S] at hle
                have hcard' : S.card ≤ k + 1 := hcard
                omega
              have hrec := ih c' hc'sum hc'card
              convert ℬ.clone.comp (by decide : 0 < 3) hn hmal
                (g := ![fun x => x i₁, fun x => x i₂, fun x => ∑ j, c' j • x j])
                (fun r => by fin_cases r; exacts [ℬ.clone.proj i₁, ℬ.clone.proj i₂, hrec])
                using 1
              funext x
              have hsum_eq : ∑ j, c' j • x j = (∑ j, c j • x j) - x i₁ + x i₂ := by
                have hsub1 : ∀ j, c' j • x j = c j • x j +
                    (if j = i₂ then x i₂ else 0) - (if j = i₁ then x i₁ else 0) := fun j => by
                  dsimp only [c']; by_cases h1j : j = i₁
                  · subst h1j; simp [hne, h1eq]
                  · by_cases h2j : j = i₂
                    · subst h2j; simp [h1j, add_smul]
                    · simp [h1j, h2j]
                simp_rw [hsub1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                simp; abel
              change ∑ j, c j • x j = x i₁ - x i₂ + ∑ j, c' j • x j
              rw [hsum_eq]; abel
            · let c' : Fin n → ZMod 3 := fun j =>
                if j = i₁ then 0 else if j = i₂ then c i₂ - 1 else c j
              have hc'sum : (∑ j, c' j) = 1 := by
                have hdiff : ∑ j, c' j = ∑ j, (c j + (if j = i₁ then (1 : ZMod 3) else 0) -
                    (if j = i₂ then (1 : ZMod 3) else 0)) :=
                  Finset.sum_congr rfl fun j _ => by
                    dsimp only [c']; by_cases h1j : j = i₁
                    · subst h1j; simp only [↓reduceIte, hne, h2eq]; decide
                    · by_cases h2j : j = i₂
                      · subst h2j; simp [h1j]
                      · simp [h1j, h2j]
                rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                simp [hcs]
              have hc'card : (Finset.univ.filter fun j => c' j ≠ 0).card ≤ k := by
                have hsub : (Finset.univ.filter fun j => c' j ≠ 0) ⊆ S.erase i₁ := by
                  intro j hj; have hne' := (Finset.mem_filter.mp hj).2
                  have hji1 : j ≠ i₁ := fun h => hne' (by simp [c', h])
                  refine Finset.mem_erase.mpr ⟨hji1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ?_⟩⟩
                  by_cases hji2 : j = i₂
                  · subst hji2; exact hci2
                  · simpa [c', hji1, hji2] using hne'
                have hle := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hi₁S] at hle
                have hcard' : S.card ≤ k + 1 := hcard
                omega
              have hrec := ih c' hc'sum hc'card
              convert ℬ.clone.comp (by decide : 0 < 3) hn hmal
                (g := ![fun x => ∑ j, c' j • x j, fun x => x i₁, fun x => x i₂])
                (fun r => by fin_cases r; exacts [hrec, ℬ.clone.proj i₁, ℬ.clone.proj i₂])
                using 1
              funext x
              have hsum_eq : ∑ j, c' j • x j = (∑ j, c j • x j) + x i₁ - x i₂ := by
                have hsub1 : ∀ j, c' j • x j = c j • x j +
                    (if j = i₁ then x i₁ else 0) - (if j = i₂ then x i₂ else 0) := fun j => by
                  dsimp only [c']; by_cases h1j : j = i₁
                  · subst h1j
                    have h3z : (2 : ZMod 3) • x j + x j = 0 := by
                      conv_lhs => rhs; rw [← one_smul (ZMod 3) (x j)]
                      rw [← add_smul, show (2 : ZMod 3) + 1 = 0 by decide, zero_smul]
                    simp [hne, h2eq, h3z]
                  · by_cases h2j : j = i₂
                    · subst h2j; simp [h1j, sub_smul]
                    · simp [h1j, h2j]
                simp_rw [hsub1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                simp
              change ∑ j, c j • x j = (∑ j, c' j • x j) - x i₁ + x i₂
              rw [hsum_eq]; abel
      rw [funext hfeq]
      exact hstep_comb n r hrsum (by
        calc (Finset.univ.filter fun i : Fin n => r i ≠ 0).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n)

private def ex519_theta : ex519_alg.Congruence where
  rel x y := ex519_q x = ex519_q y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  compat s xs ys hxy := by
    cases s
    have hx : xs = ![xs (0 : Fin 2), xs (1 : Fin 2)] := by ext i; fin_cases i <;> rfl
    have hy : ys = ![ys (0 : Fin 2), ys (1 : Fin 2)] := by ext i; fin_cases i <;> rfl
    change ex519_q (ex519_op xs) = ex519_q (ex519_op ys)
    rw [hx, hy, ex519_q_hom, ex519_q_hom, hxy (0 : Fin 2), hxy (1 : Fin 2)]

private theorem ex519_theta_aff : (ex519_alg.quotient ex519_theta).IsAffineModule := by
  let θ := ex519_theta
  let e : ({0, 1, 2} : Set (Fin 4)) ≃ Quotient θ.toSetoid :=
    { toFun := fun x => Quotient.mk θ.toSetoid x.1
      invFun := Quotient.lift (fun a : Fin 4 =>
        match a with
        | 0 => ⟨0, Or.inl rfl⟩ | 1 => ⟨1, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨2, Or.inr (Or.inr rfl)⟩ | 3 => ⟨0, Or.inl rfl⟩)
        (fun a b hab => Subtype.ext (by
          change ex519_q a = ex519_q b at hab
          fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)))
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        rcases hv with rfl | rfl | h
        · rfl
        · rfl
        · have hv2 := Set.mem_singleton_iff.mp h; subst hv2; rfl)
      right_inv := fun q => by
        induction q using Quotient.ind with | _ a =>
        exact Quotient.sound (show ex519_q _ = ex519_q a by fin_cases a <;> decide) }
  let he_iso : FinAlg.Iso (ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) ex519_012_sub)
      (ex519_alg.quotient θ) :=
    { toEquiv := e
      map_interp := fun s xs =>
        (FinAlg.quotient_interp_mk (𝒜 := ex519_alg) (θ := θ) s (fun i => (xs i).1)).symm }
  obtain ⟨instG, R, instR, instM, hclo⟩ := ex519_012_aff
  let _ : AddCommGroup ({0, 1, 2} : Set (Fin 4)) := instG
  let _ : Ring R := instR
  let _ : Module R ({0, 1, 2} : Set (Fin 4)) := instM
  let instGQ : AddCommGroup (Quotient θ.toSetoid) := e.symm.addCommGroup
  let instMQ : Module R (Quotient θ.toSetoid) :=
    { smul := fun r q => e (r • e.symm q)
      one_smul := fun q => by change e ((1 : R) • e.symm q) = q; simp
      mul_smul := fun r s q => by
        change e ((r * s) • e.symm q) = e (r • e.symm (e (s • e.symm q))); simp [mul_smul]
      smul_zero := fun r => by change e (r • e.symm (e 0)) = e 0; simp
      smul_add := fun r q1 q2 => by
        change e (r • e.symm (e (e.symm q1 + e.symm q2))) =
          e (e.symm (e (r • e.symm q1)) + e.symm (e (r • e.symm q2)))
        simp [smul_add]
      add_smul := fun r s q => by
        change e ((r + s) • e.symm q) =
          e (e.symm (e (r • e.symm q)) + e.symm (e (s • e.symm q)))
        simp [add_smul]
      zero_smul := fun q => by change e ((0 : R) • e.symm q) = e 0; simp }
  let _ : AddCommGroup (Quotient θ.toSetoid) := instGQ
  let _ : Module R (Quotient θ.toSetoid) := instMQ
  refine ⟨instGQ, R, instR, instMQ, ?_⟩
  have hmap : (ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) ex519_012_sub).clone.mapEquiv e =
      (ex519_alg.quotient θ).clone := by
    ext n f
    have hfwd : ∀ {m} {g : (Fin m → ({0, 1, 2} : Set (Fin 4))) → ({0, 1, 2} : Set (Fin 4))},
        (ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) ex519_012_sub).TermOp m g →
        (ex519_alg.quotient θ).TermOp m (fun x => e (g (fun i => e.symm (x i)))) := by
      intro m g hg
      induction hg with
      | proj i =>
        convert FinAlg.TermOp.proj i using 1; funext x; exact e.apply_symm_apply (x i)
      | @comp s _ hm gs _ ih =>
        convert FinAlg.TermOp.comp s hm ih using 1
        funext x; dsimp only
        exact he_iso.map_interp s (fun i => gs i (fun j => e.symm (x j)))
    have hbwd : ∀ {m} {g : (Fin m → Quotient θ.toSetoid) → Quotient θ.toSetoid},
        (ex519_alg.quotient θ).TermOp m g →
        (ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) ex519_012_sub).TermOp m
          (fun x => e.symm (g (fun i => e (x i)))) := by
      intro m g hg
      induction hg with
      | proj i =>
        convert FinAlg.TermOp.proj i using 1; funext x; exact e.symm_apply_apply (x i)
      | @comp s _ hm gs _ ih =>
        convert FinAlg.TermOp.comp s hm ih using 1
        funext x; apply e.injective
        rw [e.apply_symm_apply]
        dsimp only
        rw [show e ((ex519_alg.restrict {0, 1, 2} ex519_012_sub).interp s
            (fun i => e.symm (gs i (fun j => e (x j))))) =
            (ex519_alg.quotient θ).interp s (fun i => e (e.symm (gs i (fun j => e (x j))))) from
          he_iso.map_interp s (fun i => e.symm (gs i (fun j => e (x j))))]
        congr 1; funext r; exact (e.apply_symm_apply _).symm
    constructor
    · intro hf
      have := hfwd (FinAlg.mem_clone_iff.mp hf)
      refine FinAlg.mem_clone_iff.mpr ?_
      convert this using 1; funext x; simp
    · intro hf; exact FinAlg.mem_clone_iff.mpr (hbwd (FinAlg.mem_clone_iff.mp hf))
  rw [← hmap, hclo]
  ext n f
  by_cases hn0 : n = 0
  · subst hn0
    rw [Clone.mem_mapEquiv_iff]
    simp only [FinAlg.not_mem_affineModuleClone_zero]
  · rw [Clone.mem_mapEquiv_iff, FinAlg.mem_affineModuleClone_iff _ _ hn0,
      FinAlg.mem_affineModuleClone_iff _ _ hn0]
    constructor
    · rintro ⟨r, hr, hfeq⟩
      refine ⟨r, hr, fun x => ?_⟩
      have h1 := congrArg e (hfeq (fun i => e.symm (x i)))
      simp only [e.apply_symm_apply] at h1; rw [h1]
      have hsum_e : ∀ (s : Finset (Fin n)) (g : Fin n → ({0, 1, 2} : Set (Fin 4))),
          e (∑ i ∈ s, g i) = ∑ i ∈ s, e (g i) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          change e (g a + ∑ i ∈ s, g i) =
            e (e.symm (e (g a)) + e.symm (e (∑ i ∈ s, g i)))
          simp
      rw [hsum_e]; rfl
    · rintro ⟨r, hr, hfeq⟩
      refine ⟨r, hr, fun x => ?_⟩
      have h1 := congrArg e.symm (hfeq (fun i => e (x i)))
      rw [h1]
      have hsum_es : ∀ (s : Finset (Fin n)) (g : Fin n → Quotient θ.toSetoid),
          e.symm (∑ i ∈ s, g i) = ∑ i ∈ s, e.symm (g i) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => exact e.symm_apply_apply 0
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          change e.symm (e (e.symm (g a) + e.symm (∑ i ∈ s, g i))) = _
          exact e.symm_apply_apply _
      rw [hsum_es]
      refine Finset.sum_congr rfl fun i _ => ?_
      change e.symm (e (r i • e.symm (e (x i)))) = r i • x i; simp

private theorem ex519_stab_sm :
    ∀ b a θ', (ex519_alg.IsSemilatticeEdgeWitness b a θ' ∨
      ex519_alg.IsMajorityEdgeWitness b a θ') → ex519_alg.IsStableUnderWitness {3} b a θ' := by
  have hm2free : ex519_alg.IsMFree ∧ ex519_alg.IsZ2Free :=
    (thm_m2_free ex519_idempotent ex519_isMinimalTaylor).1.mpr
      ⟨ex519_op, ex519_alg.interp_mem_clone PUnit.unit, ex519_comm⟩
  intro b a θ' hsm ⟨x, hbx, hx3⟩ _
  rcases hsm with hsem | hmaj
  · obtain ⟨⟨e, heb, hea, hec⟩, _, _⟩ :=
      thm_minimaledgesquotients_semilattice ex519_idempotent ex519_isMinimalTaylor hsem
    let ℰ := ex519_alg.sgPairAlg b a
    let 𝒬 := ℰ.quotient θ'
    let s0 : (AlgSignature.single 2 (by decide : 0 < 2)).Sym := PUnit.unit
    have hopQ_or : (fun u : Fin 2 → Bool => e (𝒬.interp s0 (fun i => e.symm (u i)))) ∈
        orClone.ops 2 := by
      rw [← hec]
      change (fun q : Fin 2 → Quotient θ'.toSetoid =>
        e.symm (e (𝒬.interp s0 (fun i => e.symm (e (q i)))))) ∈ 𝒬.clone.ops 2
      have hi : (fun q : Fin 2 → Quotient θ'.toSetoid => 𝒬.interp s0 q) ∈ 𝒬.clone.ops 2 :=
        𝒬.interp_mem_clone s0
      convert hi using 1
      funext q; simp only [Equiv.symm_apply_apply]
    obtain ⟨S, hSne, hS⟩ := orClone_true_absorbs hopQ_or
    have hopQ_comm : ∀ u v : Bool,
        e (𝒬.interp s0 ![e.symm u, e.symm v]) =
        e (𝒬.interp s0 ![e.symm v, e.symm u]) := fun u v => by
      obtain ⟨u', hu'⟩ := Quotient.exists_rep (e.symm u)
      obtain ⟨v', hv'⟩ := Quotient.exists_rep (e.symm v)
      rw [← hu', ← hv']
      have h1' : (![Quotient.mk θ'.toSetoid u', Quotient.mk θ'.toSetoid v'] :
          Fin 2 → Quotient θ'.toSetoid) = fun i => Quotient.mk θ'.toSetoid (![u', v'] i) := by
        ext i; fin_cases i <;> rfl
      have h2' : (![Quotient.mk θ'.toSetoid v', Quotient.mk θ'.toSetoid u'] :
          Fin 2 → Quotient θ'.toSetoid) = fun i => Quotient.mk θ'.toSetoid (![v', u'] i) := by
        ext i; fin_cases i <;> rfl
      have hq1 : 𝒬.interp s0 ![Quotient.mk θ'.toSetoid u', Quotient.mk θ'.toSetoid v'] =
          Quotient.mk θ'.toSetoid (ℰ.interp s0 ![u', v']) :=
        (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => 𝒬.interp s0 f) h1').trans
          (FinAlg.quotient_interp_mk (𝒜 := ℰ) (θ := θ') s0 ![u', v'])
      have hq2 : 𝒬.interp s0 ![Quotient.mk θ'.toSetoid v', Quotient.mk θ'.toSetoid u'] =
          Quotient.mk θ'.toSetoid (ℰ.interp s0 ![v', u']) :=
        (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => 𝒬.interp s0 f) h2').trans
          (FinAlg.quotient_interp_mk (𝒜 := ℰ) (θ := θ') s0 ![v', u'])
      rw [hq1, hq2]
      congr 2; apply Subtype.ext
      change ex519_op (fun i => (![u', v'] i).1) = ex519_op (fun i => (![v', u'] i).1)
      convert ex519_comm u'.1 v'.1 using 1 <;> (congr 1; ext i; fin_cases i <;> rfl)
    have h0inS : (0 : Fin 2) ∈ S := by
      by_contra h0
      have h1inS : (1 : Fin 2) ∈ S := by
        obtain ⟨i, hi⟩ := hSne; fin_cases i; exacts [(h0 hi).elim, hi]
      have hT1 : e (𝒬.interp s0 ![e.symm false, e.symm true]) = true :=
        (hS ![false, true]).mpr ⟨1, h1inS, rfl⟩
      have hF1 : e (𝒬.interp s0 ![e.symm true, e.symm false]) = false := by
        cases hv : e (𝒬.interp s0 ![e.symm true, e.symm false])
        · rfl
        · obtain ⟨i, hi, hval⟩ := (hS ![true, false]).mp hv
          fin_cases i; exacts [(h0 hi).elim, Bool.noConfusion hval]
      rw [hopQ_comm false true, hF1] at hT1; exact Bool.noConfusion hT1
    have h1inS : (1 : Fin 2) ∈ S := by
      by_contra h1
      have hT1 : e (𝒬.interp s0 ![e.symm true, e.symm false]) = true :=
        (hS ![true, false]).mpr ⟨0, h0inS, rfl⟩
      have hF1 : e (𝒬.interp s0 ![e.symm false, e.symm true]) = false := by
        cases hv : e (𝒬.interp s0 ![e.symm false, e.symm true])
        · rfl
        · obtain ⟨i, hi, hval⟩ := (hS ![false, true]).mp hv
          fin_cases i; exacts [Bool.noConfusion hval, (h1 hi).elim]
      rw [hopQ_comm true false, hF1] at hT1; exact Bool.noConfusion hT1
    have hjoin' : ∀ u v : ex519_alg.sgPair b a,
        e (Quotient.mk θ'.toSetoid (ℰ.interp s0 ![u, v])) =
          (e (Quotient.mk θ'.toSetoid u) || e (Quotient.mk θ'.toSetoid v)) := fun u v => by
      have hq : Quotient.mk θ'.toSetoid (ℰ.interp s0 ![u, v]) =
          𝒬.interp s0 (fun i => e.symm (e (Quotient.mk θ'.toSetoid (![u, v] i)))) :=
        (FinAlg.quotient_interp_mk (𝒜 := ℰ) (θ := θ') s0 ![u, v]).symm.trans
          (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => 𝒬.interp s0 f)
            (funext fun i => (e.symm_apply_apply _).symm))
      rw [hq]; apply Bool.eq_iff_iff.mpr
      refine (hS (fun i => e (Quotient.mk θ'.toSetoid (![u, v] i)))).trans ?_
      rw [Bool.or_eq_true]
      constructor
      · rintro ⟨i, _, hi⟩; fin_cases i; exacts [Or.inl hi, Or.inr hi]
      · rintro (h | h); exacts [⟨0, h0inS, h⟩, ⟨1, h1inS, h⟩]
    have he3 : e (Quotient.mk θ'.toSetoid x) = false := by
      rw [← Quotient.sound hbx]; exact heb
    have hxb : x.1 = 3 := hx3
    have h3_op : ∀ z : ex519_alg.sgPair b a,
        e (Quotient.mk θ'.toSetoid (ℰ.interp s0 ![x, z])) =
        e (Quotient.mk θ'.toSetoid z) := fun z => by rw [hjoin' x z, he3]; rfl
    exfalso
    let aE : ex519_alg.sgPair b a := ⟨a, ex519_alg.right_mem_sgPair b a⟩
    have hea' : e (Quotient.mk θ'.toSetoid aE) = true := hea
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
      (show ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 by decide) a
    rcases ha_cases with ha | ha | ha | ha
    · have h30 : ℰ.interp s0 ![x, aE] = x := Subtype.ext (by
        change ex519_op (fun i => (![x, aE] i).1) = x.1
        have : (fun i : Fin 2 => (![x, aE] i).1) = ![3, 0] := by
          ext i; fin_cases i <;> simp [aE, hxb, ha]
        rw [this, hxb]; decide)
      have h := h3_op aE; rw [h30, he3, hea'] at h; exact Bool.noConfusion h
    · let c2 : ex519_alg.sgPair b a := ℰ.interp s0 ![x, aE]
      have hc2 : c2.1 = 2 := by
        change ex519_op (fun i => (![x, aE] i).1) = 2
        have : (fun i : Fin 2 => (![x, aE] i).1) = ![3, 1] := by
          ext i; fin_cases i <;> simp [aE, hxb, ha]
        rw [this]; decide
      have he2 : e (Quotient.mk θ'.toSetoid c2) = true := (h3_op aE).trans hea'
      let c0 : ex519_alg.sgPair b a := ℰ.interp s0 ![aE, c2]
      have hc0 : c0.1 = 0 := by
        change ex519_op (fun i => (![aE, c2] i).1) = 0
        have : (fun i : Fin 2 => (![aE, c2] i).1) = ![1, 2] := by
          ext i; fin_cases i <;> simp [aE, ha, hc2]
        rw [this]; decide
      have he0 : e (Quotient.mk θ'.toSetoid c0) = true := by
        rw [hjoin' aE c2, hea', he2]; rfl
      have h30 : ℰ.interp s0 ![x, c0] = x := Subtype.ext (by
        change ex519_op (fun i => (![x, c0] i).1) = x.1
        have : (fun i : Fin 2 => (![x, c0] i).1) = ![3, 0] := by
          ext i; fin_cases i <;> simp [hxb, hc0]
        rw [this, hxb]; decide)
      have h := h3_op c0; rw [h30, he3, he0] at h; exact Bool.noConfusion h
    · let c1 : ex519_alg.sgPair b a := ℰ.interp s0 ![x, aE]
      have hc1 : c1.1 = 1 := by
        change ex519_op (fun i => (![x, aE] i).1) = 1
        have : (fun i : Fin 2 => (![x, aE] i).1) = ![3, 2] := by
          ext i; fin_cases i <;> simp [aE, hxb, ha]
        rw [this]; decide
      have he1 : e (Quotient.mk θ'.toSetoid c1) = true := (h3_op aE).trans hea'
      let c0 : ex519_alg.sgPair b a := ℰ.interp s0 ![aE, c1]
      have hc0 : c0.1 = 0 := by
        change ex519_op (fun i => (![aE, c1] i).1) = 0
        have : (fun i : Fin 2 => (![aE, c1] i).1) = ![2, 1] := by
          ext i; fin_cases i <;> simp [aE, ha, hc1]
        rw [this]; decide
      have he0 : e (Quotient.mk θ'.toSetoid c0) = true := by
        rw [hjoin' aE c1, hea', he1]; rfl
      have h30 : ℰ.interp s0 ![x, c0] = x := Subtype.ext (by
        change ex519_op (fun i => (![x, c0] i).1) = x.1
        have : (fun i : Fin 2 => (![x, c0] i).1) = ![3, 0] := by
          ext i; fin_cases i <;> simp [hxb, hc0]
        rw [this, hxb]; decide)
      have h := h3_op c0; rw [h30, he3, he0] at h; exact Bool.noConfusion h
    · have hxa : aE = x := Subtype.ext (ha.trans hxb.symm)
      rw [hxa, he3] at hea'; exact Bool.noConfusion hea'
  · exact (hm2free.1 b a ⟨θ', hmaj⟩).elim

private theorem ex519_no_min_ab :
    ∀ a : Fin 4, a ≠ 3 → ¬ ex519_alg.IsMinimalAbelianEdge 3 a := by
  let θ := ex519_theta
  intro a ha3 ⟨θ', hθ'ab, hθ'min⟩
  have hcase12 : ∀ (hsg_univ : ex519_alg.sgPair 3 a = Set.univ), a ∈ ({1, 2} : Set (Fin 4)) →
      False := fun hsg_univ ha12 => by
    have h0in : (0 : Fin 4) ∈ ex519_alg.sgPair 3 a := hsg_univ.symm ▸ Set.mem_univ 0
    let rA : ex519_alg.Congruence :=
      { rel := fun u v => θ'.rel ⟨u, hsg_univ.symm ▸ Set.mem_univ u⟩
          ⟨v, hsg_univ.symm ▸ Set.mem_univ v⟩
        iseqv := ⟨fun _ => θ'.iseqv.1 _, fun h => θ'.iseqv.2 h, fun h1 h2 => θ'.iseqv.3 h1 h2⟩
        compat := fun s xs ys hxy => θ'.compat s
          (fun i => ⟨xs i, hsg_univ.symm ▸ Set.mem_univ (xs i)⟩)
          (fun i => ⟨ys i, hsg_univ.symm ▸ Set.mem_univ (ys i)⟩) hxy }
    have hrAprop : rA.IsProper := fun htop => hθ'ab.1 (by
      ext u v; refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h : rA.rel u.1 v.1 := by rw [htop]; trivial
      exact h)
    have hle_q := ex519_proper_cong_le_q rA hrAprop
    let θS : (ex519_alg.sgPairAlg 3 a).Congruence :=
      { rel := fun u v => θ.rel u.1 v.1
        iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
        compat := fun s us vs huv => θ.compat s (fun i => (us i).1) (fun i => (vs i).1) huv }
    have hθSprop : θS.IsProper := fun htop => by
      have h : θS.rel ⟨3, ex519_alg.left_mem_sgPair 3 a⟩ ⟨a, ex519_alg.right_mem_sgPair 3 a⟩ := by
        rw [htop]; trivial
      change ex519_q 3 = ex519_q a at h
      rcases ha12 with rfl | rfl <;> (revert h; decide)
    have h30rel : θ'.rel ⟨3, ex519_alg.left_mem_sgPair 3 a⟩ ⟨0, h0in⟩ := by
      by_contra hno
      have hθS30 : θS.rel ⟨3, ex519_alg.left_mem_sgPair 3 a⟩ ⟨0, h0in⟩ :=
        show ex519_q 3 = ex519_q 0 by decide
      exact hθSprop (hθ'min.1.2 θS ⟨fun u v huv => hle_q u.1 v.1 huv,
        fun hle => hno (hle _ _ hθS30)⟩)
    have hbad := hθ'min.2 ⟨0, h0in⟩ ⟨a, ex519_alg.right_mem_sgPair 3 a⟩ h30rel (θ'.iseqv.refl _)
    have h3in0a : (3 : Fin 4) ∈ ex519_alg.sgPair 0 a := by rw [hbad, hsg_univ]; trivial
    have hsub0a : ex519_alg.sgPair 0 a ⊆ {0, 1, 2} := ex519_alg.sg_min ex519_012_sub (by
      rintro z (rfl | rfl)
      · exact Or.inl rfl
      · rcases ha12 with rfl | rfl <;> simp)
    have hbad3 := hsub0a h3in0a
    simp at hbad3
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
    (show ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 by decide) a
  rcases ha4 with rfl | rfl | rfl | rfl
  · have hsg30 : ex519_alg.sgPair 3 0 = {0, 3} := Set.Subset.antisymm
      (ex519_alg.sg_min ex519_03_sub (by rintro z (rfl | rfl) <;> simp))
      (by rintro z (rfl | rfl)
          exacts [ex519_alg.right_mem_sgPair 3 0, ex519_alg.left_mem_sgPair 3 0])
    obtain ⟨η, hηd, hηo⟩ := hθ'ab.2
    have hmem : ∀ z : ex519_alg.sgPair 3 0, z.1 = 0 ∨ z.1 = 3 := fun z =>
      (Set.ext_iff.mp hsg30 z.1).mp z.2
    have hne : Quotient.mk θ'.toSetoid ⟨3, ex519_alg.left_mem_sgPair 3 0⟩ ≠
        Quotient.mk θ'.toSetoid ⟨0, ex519_alg.right_mem_sgPair 3 0⟩ := fun h => by
      apply hθ'ab.1; ext u v; refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hrel := Quotient.exact h
      have hu : u = ⟨0, ex519_alg.right_mem_sgPair 3 0⟩ ∨
          u = ⟨3, ex519_alg.left_mem_sgPair 3 0⟩ := by
        rcases hmem u with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext h1)
      have hv : v = ⟨0, ex519_alg.right_mem_sgPair 3 0⟩ ∨
          v = ⟨3, ex519_alg.left_mem_sgPair 3 0⟩ := by
        rcases hmem v with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext h1)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact θ'.iseqv.refl _
      · exact θ'.iseqv.symm hrel
      · exact hrel
      · exact θ'.iseqv.refl _
    let q0 := Quotient.mk θ'.toSetoid ⟨0, ex519_alg.right_mem_sgPair 3 0⟩
    let q3 := Quotient.mk θ'.toSetoid ⟨3, ex519_alg.left_mem_sgPair 3 0⟩
    let s0 : (AlgSignature.single 2 (by decide : 0 < 2)).Sym := PUnit.unit
    have hc := η.compat s0 ![(q0, q0), (q0, q3)] ![(q3, q3), (q0, q3)] fun i => by
      fin_cases i
      · exact hηd q0 q3
      · exact η.iseqv.refl (q0, q3)
    let Q30 := (ex519_alg.sgPairAlg 3 0).quotient θ'
    have h30 : Q30.interp s0 ![q0, q3] = q3 := by
      have h1 : (![q0, q3] : Fin 2 → Quotient θ'.toSetoid) = fun i => Quotient.mk θ'.toSetoid
          (![⟨0, ex519_alg.right_mem_sgPair 3 0⟩, ⟨3, ex519_alg.left_mem_sgPair 3 0⟩] i) := by
        ext i; fin_cases i <;> rfl
      exact (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) h1).trans
        ((FinAlg.quotient_interp_mk (𝒜 := ex519_alg.sgPairAlg 3 0) (θ := θ') s0 _).trans
          (congrArg (Quotient.mk θ'.toSetoid) (Subtype.ext (by decide))))
    have h30' : Q30.interp s0 ![q3, q0] = q3 := by
      have h1 : (![q3, q0] : Fin 2 → Quotient θ'.toSetoid) = fun i => Quotient.mk θ'.toSetoid
          (![⟨3, ex519_alg.left_mem_sgPair 3 0⟩, ⟨0, ex519_alg.right_mem_sgPair 3 0⟩] i) := by
        ext i; fin_cases i <;> rfl
      exact (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) h1).trans
        ((FinAlg.quotient_interp_mk (𝒜 := ex519_alg.sgPairAlg 3 0) (θ := θ') s0 _).trans
          (congrArg (Quotient.mk θ'.toSetoid) (Subtype.ext (by decide))))
    have h00 : Q30.interp s0 ![q0, q0] = q0 := by
      have h1 : (![q0, q0] : Fin 2 → Quotient θ'.toSetoid) = fun i => Quotient.mk θ'.toSetoid
          (![⟨0, ex519_alg.right_mem_sgPair 3 0⟩, ⟨0, ex519_alg.right_mem_sgPair 3 0⟩] i) := by
        ext i; fin_cases i <;> rfl
      exact (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) h1).trans
        ((FinAlg.quotient_interp_mk (𝒜 := ex519_alg.sgPairAlg 3 0) (θ := θ') s0 _).trans
          (congrArg (Quotient.mk θ'.toSetoid) (Subtype.ext (by decide))))
    have h33 : Q30.interp s0 ![q3, q3] = q3 := by
      have h1 : (![q3, q3] : Fin 2 → Quotient θ'.toSetoid) = fun i => Quotient.mk θ'.toSetoid
          (![⟨3, ex519_alg.left_mem_sgPair 3 0⟩, ⟨3, ex519_alg.left_mem_sgPair 3 0⟩] i) := by
        ext i; fin_cases i <;> rfl
      exact (congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) h1).trans
        ((FinAlg.quotient_interp_mk (𝒜 := ex519_alg.sgPairAlg 3 0) (θ := θ') s0 _).trans
          (congrArg (Quotient.mk θ'.toSetoid) (Subtype.ext (by decide))))
    have hpair : η.rel (q0, q3) (q3, q3) := by
      convert hc using 1
      · apply Prod.ext
        · change q0 = Q30.interp s0 (fun i => (![(q0, q0), (q0, q3)] i).1)
          have harg : (fun i : Fin 2 => (![(q0, q0), (q0, q3)] i).1) = ![q0, q0] := by
            ext i; fin_cases i <;> rfl
          exact ((congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) harg).trans
            h00).symm
        · change q3 = Q30.interp s0 (fun i => (![(q0, q0), (q0, q3)] i).2)
          have harg : (fun i : Fin 2 => (![(q0, q0), (q0, q3)] i).2) = ![q0, q3] := by
            ext i; fin_cases i <;> rfl
          exact ((congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) harg).trans
            h30).symm
      · apply Prod.ext
        · change q3 = Q30.interp s0 (fun i => (![(q3, q3), (q0, q3)] i).1)
          have harg : (fun i : Fin 2 => (![(q3, q3), (q0, q3)] i).1) = ![q3, q0] := by
            ext i; fin_cases i <;> rfl
          exact ((congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) harg).trans
            h30').symm
        · change q3 = Q30.interp s0 (fun i => (![(q3, q3), (q0, q3)] i).2)
          have harg : (fun i : Fin 2 => (![(q3, q3), (q0, q3)] i).2) = ![q3, q3] := by
            ext i; fin_cases i <;> rfl
          exact ((congrArg (fun f : Fin 2 → Quotient θ'.toSetoid => Q30.interp s0 f) harg).trans
            h33).symm
    exact hne (hηo q0 q3 q3 hpair).symm
  · refine hcase12 ?_ (Or.inl rfl)
    have h2in : (2 : Fin 4) ∈ ex519_alg.sgPair 3 1 := by
      have h := (ex519_alg.sg_isSubuniverse {3, 1}) PUnit.unit ![3, 1] fun i => by
        fin_cases i; exacts [ex519_alg.left_mem_sgPair 3 1, ex519_alg.right_mem_sgPair 3 1]
      exact (show ex519_op ![3, 1] = 2 by decide) ▸ h
    have h0in : (0 : Fin 4) ∈ ex519_alg.sgPair 3 1 := by
      have h := (ex519_alg.sg_isSubuniverse {3, 1}) PUnit.unit ![1, 2] fun i => by
        fin_cases i; exacts [ex519_alg.right_mem_sgPair 3 1, h2in]
      exact (show ex519_op ![1, 2] = 0 by decide) ▸ h
    ext z; simp only [Set.mem_univ, iff_true]
    fin_cases z
    · exact h0in
    · exact ex519_alg.right_mem_sgPair 3 1
    · exact h2in
    · exact ex519_alg.left_mem_sgPair 3 1
  · refine hcase12 ?_ (Or.inr rfl)
    have h1in : (1 : Fin 4) ∈ ex519_alg.sgPair 3 2 := by
      have h := (ex519_alg.sg_isSubuniverse {3, 2}) PUnit.unit ![3, 2] fun i => by
        fin_cases i; exacts [ex519_alg.left_mem_sgPair 3 2, ex519_alg.right_mem_sgPair 3 2]
      exact (show ex519_op ![3, 2] = 1 by decide) ▸ h
    have h0in : (0 : Fin 4) ∈ ex519_alg.sgPair 3 2 := by
      have h := (ex519_alg.sg_isSubuniverse {3, 2}) PUnit.unit ![1, 2] fun i => by
        fin_cases i; exacts [h1in, ex519_alg.right_mem_sgPair 3 2]
      exact (show ex519_op ![1, 2] = 0 by decide) ▸ h
    ext z; simp only [Set.mem_univ, iff_true]
    fin_cases z
    · exact h0in
    · exact h1in
    · exact ex519_alg.right_mem_sgPair 3 2
    · exact ex519_alg.left_mem_sgPair 3 2
  · exact (ha3 rfl).elim

private theorem ex519_not_abs : ¬ ex519_alg.AbsorbsAny ({3} : Set (Fin 4)) := by
  have hm2free : ex519_alg.IsMFree ∧ ex519_alg.IsZ2Free :=
    (thm_m2_free ex519_idempotent ex519_isMinimalTaylor).1.mpr
      ⟨ex519_op, ex519_alg.interp_mem_clone PUnit.unit, ex519_comm⟩
  intro habs
  have h3abs : ex519_alg.Absorbs 3 ({3} : Set (Fin 4)) :=
    (thm_center_abs_singleton ex519_idempotent ex519_isMinimalTaylor 3).mp habs
  have h2abs : ex519_alg.Absorbs 2 ({3} : Set (Fin 4)) := by
    have huniv : ex519_alg.IsSubuniverse Set.univ := fun _ _ _ => Set.mem_univ _
    have hm := (thm_m_free ex519_idempotent ex519_isMinimalTaylor).1.mp hm2free.1
      Set.univ huniv {x : Set.univ | x.1 = 3}
    have h3u : (ex519_alg.restrict Set.univ huniv).Absorbs 3 {x : Set.univ | x.1 = 3} := by
      obtain ⟨hsub, f, hf_clo, hf_abs⟩ := h3abs
      obtain ⟨fU, hfU_term, hfU_eq⟩ :=
        termOp_restrict_spec huniv (FinAlg.mem_clone_iff.mp hf_clo)
      refine ⟨fun s xs hxs => hsub s (fun i => (xs i).1) hxs, fU,
        FinAlg.mem_clone_iff.mpr hfU_term, fun xs hxs => by
          change (fU xs).1 = 3; rw [hfU_eq]; exact hf_abs (fun i => (xs i).1) hxs⟩
    obtain ⟨_, gU, hgU_clo, hgU_abs⟩ := hm h3u
    obtain ⟨g, hg_term, hg_eq⟩ :=
      FinAlg.termOp_of_restrict huniv (FinAlg.mem_clone_iff.mp hgU_clo)
    refine ⟨h3abs.1, g, FinAlg.mem_clone_iff.mpr hg_term, fun x hx => ?_⟩
    have h1 := hgU_abs (fun i => ⟨x i, Set.mem_univ _⟩) hx
    change (gU (fun i => ⟨x i, Set.mem_univ _⟩)).1 = 3 at h1
    rw [hg_eq] at h1
    exact h1
  have hsp : ex519_alg.IsStronglyProjective ({3} : Set (Fin 4)) :=
    ((thm_bin_abs ex519_idempotent ex519_isMinimalTaylor {3}).2.2.mp
      ((thm_bin_abs ex519_idempotent ex519_isMinimalTaylor {3}).2.1.mp
        ((thm_bin_abs ex519_idempotent ex519_isMinimalTaylor {3}).1.mp h2abs)))
  have hess1 : IsEssentialCoord ex519_op 1 :=
    ⟨![0, 0], ![0, 3], fun j hj => by fin_cases j <;> simp_all, by decide⟩
  have h := hsp 2 ex519_op (ex519_alg.interp_mem_clone PUnit.unit) 1 hess1 ![1, 3] rfl
  change ex519_op ![1, 3] = 3 at h
  revert h; decide

/-- Example 5.19: `({0, 1, 2, *}; ·)` is a minimal Taylor algebra with semilattice edge `(0, *)`,
affine subalgebra `{0, 1, 2}`, and affine quotient `𝒜 / θ` (`θ = {{0, *}, {1}, {2}}`); `{*}` is
stable under semilattice and majority edges and has no minimal abelian edge `(*, a)` (`a ≠ *`),
yet `{*}` is not absorbing. -/
theorem ex519_spec :
    ex519_alg.IsIdempotent ∧
    ex519_alg.IsMinimalTaylor ∧
    ex519_alg.IsMinimalSemilatticeEdge 0 3 ∧
    (∃ hsub : ex519_alg.IsSubuniverse ({0, 1, 2} : Set (Fin 4)),
      (ex519_alg.restrict ({0, 1, 2} : Set (Fin 4)) hsub).IsAffineModule) ∧
    (∃ θ : ex519_alg.Congruence,
      (∀ x y : Fin 4, θ.rel x y ↔ ex519_q x = ex519_q y) ∧
      (ex519_alg.quotient θ).IsAffineModule) ∧
    (∀ b a θ, (ex519_alg.IsSemilatticeEdgeWitness b a θ ∨
        ex519_alg.IsMajorityEdgeWitness b a θ) → ex519_alg.IsStableUnderWitness {3} b a θ) ∧
    (∀ a : Fin 4, a ≠ 3 → ¬ ex519_alg.IsMinimalAbelianEdge 3 a) ∧
    ¬ ex519_alg.AbsorbsAny ({3} : Set (Fin 4)) :=
  ⟨ex519_idempotent, ex519_isMinimalTaylor, ex519_min_sem03,
    ⟨ex519_012_sub, ex519_012_aff⟩, ⟨ex519_theta, fun _ _ => Iff.rfl, ex519_theta_aff⟩,
    ex519_stab_sm, ex519_no_min_ab, ex519_not_abs⟩

end

end Papers.arxiv_2104_11808
