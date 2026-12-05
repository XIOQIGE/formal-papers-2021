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
public import Papers.arxiv_2104_11808.Section6Omitting
public import Papers.arxiv_2104_11808.Section6BWDefs

import Papers.arxiv_2104_11808.Section4Connected
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section6SynTerm
import Papers.arxiv_2104_11808.Section6Inter
import Papers.arxiv_2104_11808.Section6BW
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.GroupTheory.OrderOfElement

/-!
# Section 6 (Part 4g): Theorem 6.1 (`thm:a-free`) — Characterization of `a`-Free Algebras

This module proves Theorem 6.1 (`thm_a_free`) for any finite idempotent algebra `𝒜`: the following
four conditions are equivalent:
- `(i)` `𝒜` is `a`-free (omits abelian edges);
- `(ii)` no subalgebra of `𝒜` falls into case `(c)` of Corollary 4.13 (`cor:4types`), i.e., no
  subalgebra of `𝒜` has a nontrivial abelian quotient;
- `(iii)` `𝒜` has a weak near-unanimity (WNU) term operation of every arity `n ≥ 3`;
- `(iv)` `𝒜` has bounded width (and in fact width `(2, 3)`).

We also record `isAFree_iff_no_subalg_affine_quotient_of_isTaylor`: for finite idempotent Taylor
algebras, `(ii)` is equivalent to having no subalgebra with a nontrivial affine module quotient.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-- Any finite idempotent algebra with a ternary WNU term operation is Taylor. -/
theorem isTaylor_of_exists_wnu3 {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent)
    (hw : ∃ w : (Fin 3 → A) → A, w ∈ 𝒜.clone.ops 3 ∧ IsWNU w) : 𝒜.IsTaylor := by
  obtain ⟨w, hw_clo, _, hw_wnu⟩ := hw
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp hw_clo)
  rw [isTaylor_iff_no_subalg_quotient_proj hid]
  rintro B hB θ ⟨⟨e⟩, hproj⟩
  let 𝒬 := (𝒜.restrict B hB).quotient θ
  have hQproj : ∀ {n : ℕ} {g : (Fin n → Quotient θ.toSetoid) → Quotient θ.toSetoid},
      𝒬.TermOp n g → ∃ i : Fin n, ∀ x, g x = x i := by
    intro n g hg
    induction hg with
    | proj i => exact ⟨i, fun _ => rfl⟩
    | @comp s _ _ gs _ ih =>
      obtain ⟨j, hj⟩ := hproj s
      obtain ⟨i, hi⟩ := ih j
      exact ⟨i, fun x => (hj (fun r => gs r x)).trans (hi x)⟩
  obtain ⟨i, hi⟩ := hQproj (τ.eval_termOp 𝒬 (by decide))
  have hQwnu : ∀ (x y : Quotient θ.toSetoid) (r₁ r₂ : Fin 3),
      τ.eval 𝒬 (Function.update (fun _ => x) r₁ y) =
      τ.eval 𝒬 (Function.update (fun _ => x) r₂ y) := by
    intro x y r₁ r₂
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    have h1 : (fun k : Fin 3 => Quotient.mk θ.toSetoid (Function.update (fun _ => u) r₁ v k)) =
        Function.update (fun _ => Quotient.mk θ.toSetoid u) r₁ (Quotient.mk θ.toSetoid v) := by
      funext k; by_cases h : k = r₁ <;> simp [h]
    have h2 : (fun k : Fin 3 => Quotient.mk θ.toSetoid (Function.update (fun _ => u) r₂ v k)) =
        Function.update (fun _ => Quotient.mk θ.toSetoid u) r₂ (Quotient.mk θ.toSetoid v) := by
      funext k; by_cases h : k = r₂ <;> simp [h]
    rw [← h1, ← h2, τ.eval_quotient θ, τ.eval_quotient θ]
    congr 1; apply Subtype.ext
    rw [τ.eval_restrict hB, τ.eval_restrict hB, hτ]
    have ha1 : (fun k : Fin 3 => (Function.update (fun _ => u) r₁ v k).1) =
        Function.update (fun _ => u.1) r₁ v.1 := by
      funext k; by_cases h : k = r₁ <;> simp [h]
    have ha2 : (fun k : Fin 3 => (Function.update (fun _ => u) r₂ v k).1) =
        Function.update (fun _ => u.1) r₂ v.1 := by
      funext k; by_cases h : k = r₂ <;> simp [h]
    rw [ha1, ha2]; exact hw_wnu u.1 v.1 r₁ r₂
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have heq := hQwnu (e.symm false) (e.symm true) i j
  rw [hi, hi, Function.update_self, Function.update_of_ne hij] at heq
  have := congrArg e heq
  simp at this

/-- Theorem 6.1 `(iii) → (i)`: any finite idempotent algebra with a WNU term operation of every
arity `n ≥ 3` is `a`-free. -/
theorem isAFree_of_forall_wnu {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent)
    (hwnu : ∀ n : ℕ, 3 ≤ n → ∃ w : (Fin n → A) → A, w ∈ 𝒜.clone.ops n ∧ IsWNU w) :
    𝒜.IsAFree := by
  have hAT : 𝒜.IsTaylor := isTaylor_of_exists_wnu3 hid (hwnu 3 le_rfl)
  rintro a b ⟨θ, hθprop, hθab⟩
  let ℰ := 𝒜.sgPairAlg a b
  let 𝒬 := ℰ.quotient θ
  have hEid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have hQid : 𝒬.IsIdempotent := ℰ.quotient_idempotent hEid θ
  obtain ⟨p, hp1, tc, htc_clo, htc_cyc⟩ := (thm_cyclic hid).1.mp hAT
  obtain ⟨τc, hτc⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htc_clo)
  have hQT : 𝒬.IsTaylor := (thm_cyclic hQid).1.mpr
    ⟨p, hp1, τc.eval 𝒬, FinAlg.mem_clone_iff.mpr (τc.eval_termOp 𝒬 (by omega)),
     τc.isCyclic_quotient θ (τc.isCyclic_restrict _ (hτc.symm ▸ htc_cyc))⟩
  have hQnt : Nontrivial (Quotient θ.toSetoid) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    apply hθprop; exact FinAlg.Congruence.ext (funext₂ fun x y => propext
      ⟨fun _ => trivial, fun _ =>
        Quotient.exact (Subsingleton.elim (Quotient.mk θ.toSetoid x) (Quotient.mk θ.toSetoid y))⟩)
  have hQne : Nonempty (Quotient θ.toSetoid) :=
    ⟨Quotient.mk θ.toSetoid ⟨a, 𝒜.left_mem_sgPair a b⟩⟩
  obtain ⟨instG, R, instR, instM, hQaff⟩ := thm_FTA hQid hθab hQT
  let : AddCommGroup (Quotient θ.toSetoid) := instG
  let : Ring R := instR
  let : Module R (Quotient θ.toSetoid) := instM
  obtain ⟨q, hq0⟩ := exists_ne (0 : Quotient θ.toSetoid)
  let m := addOrderOf q
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite q)
  have hm_ne1 : m ≠ 1 := fun h => hq0 (by
    have h0 := addOrderOf_nsmul_eq_zero (x := q)
    change m • q = 0 at h0
    rw [h, one_nsmul] at h0; exact h0)
  let n := 2 * m
  have hn3 : 3 ≤ n := by omega
  obtain ⟨w, hw_clo, _, hw_wnu⟩ := hwnu n hn3
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp hw_clo)
  have hwQ_mem : τ.eval 𝒬 ∈ (FinAlg.affineModuleClone R (Quotient θ.toSetoid)).ops n := by
    rw [← hQaff]; exact FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒬 (by omega))
  have hn0 : n ≠ 0 := by omega
  rw [FinAlg.mem_affineModuleClone_iff _ _ hn0] at hwQ_mem
  obtain ⟨r, hr_sum, hr_eq⟩ := hwQ_mem
  have hwQ_wnu : ∀ (x y : Quotient θ.toSetoid) (i j : Fin n),
      τ.eval 𝒬 (Function.update (fun _ => x) i y) =
      τ.eval 𝒬 (Function.update (fun _ => x) j y) := by
    intro x y i j
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    have h1 : (fun k : Fin n => Quotient.mk θ.toSetoid (Function.update (fun _ => u) i v k)) =
        Function.update (fun _ => Quotient.mk θ.toSetoid u) i (Quotient.mk θ.toSetoid v) := by
      funext k; by_cases h : k = i <;> simp [h]
    have h2 : (fun k : Fin n => Quotient.mk θ.toSetoid (Function.update (fun _ => u) j v k)) =
        Function.update (fun _ => Quotient.mk θ.toSetoid u) j (Quotient.mk θ.toSetoid v) := by
      funext k; by_cases h : k = j <;> simp [h]
    rw [← h1, ← h2, τ.eval_quotient θ, τ.eval_quotient θ]
    congr 1; apply Subtype.ext
    have hE1 := τ.eval_restrict (𝒜.sg_isSubuniverse {a, b}) (Function.update (fun _ => u) i v)
    have hE2 := τ.eval_restrict (𝒜.sg_isSubuniverse {a, b}) (Function.update (fun _ => u) j v)
    rw [hτ] at hE1 hE2
    have ha1 : (fun k : Fin n => (Function.update (fun _ => u) i v k).1) =
        Function.update (fun _ => u.1) i v.1 := by
      funext k; by_cases h : k = i <;> simp [h]
    have ha2 : (fun k : Fin n => (Function.update (fun _ => u) j v k).1) =
        Function.update (fun _ => u.1) j v.1 := by
      funext k; by_cases h : k = j <;> simp [h]
    exact hE1.trans (((congrArg w ha1).trans ((hw_wnu u.1 v.1 i j).trans
      (congrArg w ha2).symm)).trans hE2.symm)
  have hri : ∀ i : Fin n, r i • q = r ⟨0, by omega⟩ • q := fun i => by
    have h := hwQ_wnu 0 q i ⟨0, by omega⟩
    rw [hr_eq, hr_eq] at h
    have heval : ∀ k : Fin n,
        (∑ j : Fin n, r j • Function.update (fun _ => (0 : Quotient θ.toSetoid)) k q j) =
        r k • q := fun k => by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rwa [heval i, heval ⟨0, by omega⟩] at h
  have hsum_q : q = r ⟨0, by omega⟩ • (n • q) := by
    calc q = (1 : R) • q := (one_smul R q).symm
      _ = (∑ i : Fin n, r i) • q := by rw [hr_sum]
      _ = ∑ i : Fin n, r i • q := Finset.sum_smul
      _ = ∑ _i : Fin n, r ⟨0, by omega⟩ • q := Finset.sum_congr rfl fun i _ => hri i
      _ = n • (r ⟨0, by omega⟩ • q) := by simp
      _ = r ⟨0, by omega⟩ • (n • q) := smul_comm n (r ⟨0, by omega⟩) q
  have hnq : n • q = 0 := by
    change (2 * m) • q = 0
    rw [mul_comm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [hnq, smul_zero] at hsum_q
  exact hq0 hsum_q

/-- Every affine module algebra is abelian. -/
private theorem isAbelian_of_isAffineModule {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (haff : 𝒜.IsAffineModule) : 𝒜.IsAbelian := by
  obtain ⟨instG, R, instR, instM, hclo⟩ := haff
  let : AddCommGroup A := instG
  let : Ring R := instR
  let : Module R A := instM
  refine ⟨{
    rel := fun p q => p.1 - p.2 = q.1 - q.2
    iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    compat := fun s ps qs hpq => by
      have hmem : 𝒜.interp s ∈ (FinAlg.affineModuleClone R A).ops (σ.arity s) := by
        rw [← hclo]; exact 𝒜.interp_mem_clone s
      by_cases h0 : σ.arity s = 0
      · exact (σ.arity_pos s).ne' h0 |>.elim
      · rw [FinAlg.mem_affineModuleClone_iff _ _ h0] at hmem
        obtain ⟨r, _, hr⟩ := hmem
        change 𝒜.interp s (fun i => (ps i).1) - 𝒜.interp s (fun i => (ps i).2) =
          𝒜.interp s (fun i => (qs i).1) - 𝒜.interp s (fun i => (qs i).2)
        rw [hr, hr, hr, hr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub, ← smul_sub, hpq i] },
    fun a b => by simp,
    fun a b c h => by
      have h0 : a - b = 0 := h.trans (sub_self c)
      exact sub_eq_zero.mp h0⟩

/-- On any finite idempotent Taylor algebra `𝒜`, `a`-freeness is equivalent to having no subalgebra
with a nontrivial affine module quotient. -/
theorem isAFree_iff_no_subalg_affine_quotient_of_isTaylor {σ : AlgSignature.{u}} {A : Type v}
    [Finite A] {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor) :
    𝒜.IsAFree ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (θ : (𝒜.restrict B hB).Congruence),
        θ.IsProper → ¬ ((𝒜.restrict B hB).quotient θ).IsAffineModule := by
  rw [isAFree_iff_no_subalg_abelian_quotient]
  constructor
  · intro hno B hB θ hθprop haff
    exact hno B hB θ hθprop (isAbelian_of_isAffineModule haff)
  · intro hno B hB θ hθprop hab
    let ℬ := 𝒜.restrict B hB
    let 𝒬 := ℬ.quotient θ
    have hBid : ℬ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hQid : 𝒬.IsIdempotent := ℬ.quotient_idempotent hBid θ
    obtain ⟨p, hp1, tc, htc_clo, htc_cyc⟩ := (thm_cyclic hid).1.mp hT
    obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htc_clo)
    have hQT : 𝒬.IsTaylor := (thm_cyclic hQid).1.mpr
      ⟨p, hp1, τ.eval 𝒬, FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒬 (by omega)),
       τ.isCyclic_quotient θ (τ.isCyclic_restrict hB (hτ.symm ▸ htc_cyc))⟩
    have hQne : Nonempty (Quotient θ.toSetoid) := by
      by_contra hne; rw [not_nonempty_iff] at hne
      exact hθprop (FinAlg.Congruence.ext (funext₂ fun x _ => (hne.false (Quotient.mk _ x)).elim))
    exact hno B hB θ hθprop (thm_FTA hQid hab hQT)

/-- Theorem 6.1 (`thm:a-free`): characterization of finite idempotent `a`-free algebras. The
following are equivalent:
- `(i)` `𝒜` is `a`-free;
- `(ii)` no subalgebra of `𝒜` has a nontrivial abelian quotient (case `(c)` of Corollary 4.13);
- `(iii)` `𝒜` has a weak near-unanimity term operation of every arity `n ≥ 3`;
- `(iv)` `𝒜` has bounded width (in fact width `(2, 3)`). -/
theorem thm_a_free {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) :
    (𝒜.IsAFree ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (θ : (𝒜.restrict B hB).Congruence),
        θ.IsProper → ¬ ((𝒜.restrict B hB).quotient θ).IsAbelian) ∧
    (𝒜.IsAFree ↔ ∀ n : ℕ, 3 ≤ n → ∃ w : (Fin n → A) → A, w ∈ 𝒜.clone.ops n ∧ IsWNU w) ∧
    (𝒜.IsAFree ↔ 𝒜.HasBoundedWidth) :=
  ⟨isAFree_iff_no_subalg_abelian_quotient,
   ⟨fun hA _ hn => exists_wnu_of_isAFree hid hA hn, isAFree_of_forall_wnu hid⟩,
   ⟨hasBoundedWidth_of_isAFree hid, isAFree_of_hasBoundedWidth hid⟩⟩

end

end Papers.arxiv_2104_11808
