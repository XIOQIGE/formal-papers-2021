module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.Quantum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sketch Combinatorics and Multinomial Reorganization

This module formalizes the combinatorial sketch machinery of Sections 4.2 and 4.4 of
`arXiv:2102.12043`:

- `pairSketch` sums to `n`, lies in `validSketches n`, and partitions `SpinConfig n × SpinConfig n`
  into fibers of multinomial cardinality `Nat.multinomial Finset.univ m`
  (Section 4.2, lines 349–355).
- `card_validSketches`: the number of sketches is `C(n + 3, 3)` (line 355).
- `prod_qWeight_eq`: `∏_j Q_{z_j, z'_j} = ∏_{ss'} Q_{ss'}^{n_{ss'}}` (Eq. `eq:QDefinition`).
- `sum_sub_spinProd_eq_fSketch`: `∑_{|S|=q} (z_S - z'_S) = f_q(n_*)` (Eq. `eq:fqDefinition`).
- `sum_sq_sub_spinProd_eq_gSketch`: `∑_{|S|=q} (z_S - z'_S)^2 = g_q(n_*)` (Eq. `eq:gqDefinition`).
- `sketchSumT_eq_sum_AB`: reorganization of `T^{a,b}_ξ` into `t = n_{+-} + n_{-+}` and the
  independent binomial sums `A^a_t` and `B^b_{n,t}` (Eq. `eq:ExpandedTerm`).
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex Cslib.BitString

/-! ### Basic properties of sketches and multinomial fiber counts -/

/-- The four counts of `pairSketch z z'` sum to `n`. -/
theorem sum_pairSketch {n : ℕ} (z z' : SpinConfig n) :
    ∑ p : SketchLabel, pairSketch z z' p = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun k : Fin n ↦ (z k, z' k)) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [pairSketch_apply] using h.symm

/-- `pairSketch z z'` belongs to `validSketches n`. -/
theorem pairSketch_mem_validSketches {n : ℕ} (z z' : SpinConfig n) :
    pairSketch z z' ∈ validSketches n :=
  mem_validSketches_iff.mpr (sum_pairSketch z z')

/-- The mixer weight product depends only on the sketch (Eq. `eq:QDefinition`). -/
theorem prod_qWeight_eq {n : ℕ} (β : ℝ) (z z' : SpinConfig n) :
    ∏ j : Fin n, qWeight β (z j, z' j) =
      ∏ p : SketchLabel, qWeight β p ^ pairSketch z z' p := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun j : Fin n ↦ (z j, z' j))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  calc
    ∏ j ∈ Finset.univ.filter (fun k : Fin n ↦ (z k, z' k) = p), qWeight β (z j, z' j)
        = ∏ _j ∈ Finset.univ.filter (fun k : Fin n ↦ (z k, z' k) = p), qWeight β p :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    _ = qWeight β p ^ pairSketch z z' p := by rw [Finset.prod_const, pairSketch_apply]

private lemma card_maps_with_counts {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    (t : Finset α) :
    ∀ (s : Finset ι) (m : α → ℕ), ∑ p ∈ t, m p = s.card →
      (Finset.univ.filter (fun f : s → α ↦
        (∀ x, f x ∈ t) ∧ ∀ p ∈ t, (Finset.univ.filter fun x : s ↦ f x = p).card = m p)).card =
        Nat.multinomial t m := by
  induction t using Finset.induction_on with
  | empty =>
    intro s m hm
    simp only [Finset.sum_empty, Nat.multinomial_empty] at hm ⊢
    have hs : s = ∅ := Finset.card_eq_zero.mp hm.symm
    subst hs
    have huniq : Finset.univ.filter (fun f : (∅ : Finset ι) → α ↦
        (∀ x, f x ∈ (∅ : Finset α)) ∧
          ∀ p ∈ (∅ : Finset α),
            (Finset.univ.filter fun x : (∅ : Finset ι) ↦ f x = p).card = m p) =
        Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun x ↦ absurd x.2 (Finset.notMem_empty _),
        fun p hp ↦ absurd hp (Finset.notMem_empty _)⟩
    rw [huniq, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero]
  | insert a t ha ih =>
    intro s m hm
    rw [Finset.sum_insert ha] at hm
    rw [Nat.multinomial_insert ha]
    have hle : m a ≤ s.card := by omega
    -- Partition by the preimage `A = {x ∈ s | f x = a}` of size `m a`
    let good : Finset (s → α) := Finset.univ.filter fun f ↦
      (∀ x, f x ∈ insert a t) ∧
        ∀ p ∈ insert a t, (Finset.univ.filter fun x : s ↦ f x = p).card = m p
    let preim (f : s → α) : Finset ι :=
      (Finset.univ.filter fun x : s ↦ f x = a).map (Function.Embedding.subtype _)
    have hmap : ∀ f ∈ good, preim f ∈ s.powersetCard (m a) := by
      intro f hf
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩
        exact x.2
      · rw [Finset.card_map]
        exact hf.2 a (Finset.mem_insert_self a t)
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfiber : ∀ A ∈ s.powersetCard (m a),
        (good.filter fun f ↦ preim f = A).card = Nat.multinomial t m := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      rcases hA with ⟨hAs, hAcard⟩
      have hcard_sdiff : (s \ A).card = ∑ p ∈ t, m p := by
        rw [Finset.card_sdiff_of_subset hAs, ← hm, hAcard]; omega
      let rem : Finset ((s \ A : Finset ι) → α) := Finset.univ.filter fun g ↦
        (∀ x, g x ∈ t) ∧
          ∀ p ∈ t, (Finset.univ.filter fun x : (s \ A : Finset ι) ↦ g x = p).card = m p
      have hrem : rem.card = Nat.multinomial t m := ih (s \ A) m hcard_sdiff.symm
      rw [← hrem]
      refine Finset.card_bij
        (fun f _ ↦ fun x : (s \ A : Finset ι) ↦ f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, good, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨⟨hf_mem, hf_cnt⟩, hf_pre⟩
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnotA : ∀ x : (s \ A : Finset ι), f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ ≠ a := by
          intro x hfa
          have hxpre : x.1 ∈ preim f :=
            Finset.mem_map.mpr ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩, rfl⟩
          exact (Finset.mem_sdiff.mp x.2).2 (hf_pre ▸ hxpre)
        refine ⟨fun x ↦ ?_, fun p hp ↦ ?_⟩
        · have hx := hf_mem ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
          rcases Finset.mem_insert.mp hx with h | h
          · exact absurd h (hnotA x)
          · exact h
        · have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
          rw [← hf_cnt p (Finset.mem_insert_of_mem hp)]
          refine Finset.card_bij
            (fun x _ ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
            (fun x hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hx)
            (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
            (fun y hy ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              have hyNotA : y.1 ∉ A := by
                intro hyA
                rw [← hf_pre] at hyA
                rcases Finset.mem_map.mp hyA with ⟨z, hz, hzy⟩
                have hzeq : z = y := Subtype.ext hzy
                rw [hzeq] at hz
                exact hpa (hy.symm.trans (Finset.mem_filter.mp hz).2)
              exact ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyNotA⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
      · intro f₁ hf₁ f₂ hf₂ hEq
        have hf₁_pre := (Finset.mem_filter.mp hf₁).2
        have hf₂_pre := (Finset.mem_filter.mp hf₂).2
        ext x
        by_cases hxA : x.1 ∈ A
        · have h1 : f₁ x = a := by
            rw [← hf₁_pre] at hxA
            rcases Finset.mem_map.mp hxA with ⟨z, hz, hzx⟩
            have : z = x := Subtype.ext hzx
            exact this ▸ (Finset.mem_filter.mp hz).2
          have h2 : f₂ x = a := by
            rw [← hf₂_pre] at hxA
            rcases Finset.mem_map.mp hxA with ⟨z, hz, hzx⟩
            have : z = x := Subtype.ext hzx
            exact this ▸ (Finset.mem_filter.mp hz).2
          exact h1.trans h2.symm
        · exact congrFun hEq ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩
      · intro g hg
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rcases hg with ⟨hg_mem, hg_cnt⟩
        let f : s → α := fun x ↦
          if hxA : x.1 ∈ A then a else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩
        have hf_pos : ∀ x : s, x.1 ∈ A → f x = a := fun x hxA ↦ by simp [f, hxA]
        have hf_neg : ∀ x : s, ∀ hxNotA : x.1 ∉ A,
            f x = g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxNotA⟩⟩ := fun x hxNotA ↦ by simp [f, hxNotA]
        have hf_pre : preim f = A := by
          ext i
          simp only [preim, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨x, hfx, rfl⟩
            by_contra hxNotA
            rw [hf_neg x hxNotA] at hfx
            exact ha (hfx ▸ hg_mem _)
          · intro hiA
            exact ⟨⟨i, hAs hiA⟩, hf_pos ⟨i, hAs hiA⟩ hiA, rfl⟩
        refine ⟨f, ?_, ?_⟩
        · simp only [Finset.mem_filter, good, Finset.mem_univ, true_and]
          refine ⟨⟨fun x ↦ ?_, fun p hp ↦ ?_⟩, hf_pre⟩
          · dsimp only [f]
            split_ifs with hxA
            · exact Finset.mem_insert_self a t
            · exact Finset.mem_insert_of_mem (hg_mem _)
          · rcases Finset.mem_insert.mp hp with hpa_eq | hpt
            · rw [hpa_eq]
              have hcard_pre : (preim f).card = (Finset.univ.filter fun x : s ↦ f x = a).card :=
                Finset.card_map _
              rw [← hcard_pre, hf_pre, hAcard]
            · have hpa : p ≠ a := fun h ↦ ha (h ▸ hpt)
              rw [← hg_cnt p hpt]
              refine Finset.card_bij
                (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, fun hxA ↦ by
                  have hfx := (Finset.mem_filter.mp hx).2
                  rw [hf_pos x hxA] at hfx
                  exact hpa hfx.symm⟩⟩)
                (fun x hx ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  have hxNotA : x.1 ∉ A := fun hxA ↦ by
                    rw [hf_pos x hxA] at hx
                    exact hpa hx.symm
                  rwa [hf_neg x hxNotA] at hx)
                (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
                (fun y hy ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                  refine ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, ?_, Subtype.ext rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hf_neg ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ (Finset.mem_sdiff.mp y.2).2]
                  exact hy)
        · ext x
          exact hf_neg ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ (Finset.mem_sdiff.mp x.2).2
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      smul_eq_mul, ← hm]

/-- The number of spin-configuration pairs `(z, z')` with sketch `m` is the multinomial
coefficient `n! / (n_{++}! n_{+-}! n_{-+}! n_{--}!)` (Section 4.2, line 349). -/
theorem card_filter_pairSketch {n : ℕ} {m : Sketch} (hm : m ∈ validSketches n) :
    (Finset.univ.filter fun zz' : SpinConfig n × SpinConfig n ↦
        pairSketch zz'.1 zz'.2 = m).card = Nat.multinomial Finset.univ m := by
  classical
  have hsum : ∑ p ∈ (Finset.univ : Finset SketchLabel), m p =
    (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact mem_validSketches_iff.mp hm
  rw [← card_maps_with_counts Finset.univ (Finset.univ : Finset (Fin n)) m hsum]
  refine Finset.card_bij
    (fun zz' _ ↦ fun x : (Finset.univ : Finset (Fin n)) ↦ (zz'.1 x.1, zz'.2 x.1))
    (fun zz' hzz' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzz' ⊢
      refine ⟨fun _ ↦ trivial, fun p _ ↦ ?_⟩
      rw [← hzz', pairSketch_apply]
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx)
        (fun x₁ _ x₂ _ hEq ↦ Subtype.ext hEq)
        (fun i hi ↦ ⟨⟨i, Finset.mem_univ i⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi, rfl⟩))
    (fun zz₁ _ zz₂ _ hEq ↦ by
      ext i
      · exact congrArg Prod.fst (congrFun hEq ⟨i, Finset.mem_univ i⟩)
      · exact congrArg Prod.snd (congrFun hEq ⟨i, Finset.mem_univ i⟩))
    (fun f hf ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨(fun i ↦ (f ⟨i, Finset.mem_univ i⟩).1, fun i ↦ (f ⟨i, Finset.mem_univ i⟩).2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext p
        rw [← hf.2 p trivial, pairSketch_apply]
        refine Finset.card_bij (fun i _ ↦ ⟨i, Finset.mem_univ i⟩)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi)
          (fun _ _ _ _ hEq ↦ congrArg Subtype.val hEq)
          (fun x hx ↦ ⟨x.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx, Subtype.ext rfl⟩)
      · ext x <;> rfl)

/-- Rewriting a double sum over `(z, z') ∈ ({±1}^n)^2` of a sketch-dependent function as a
multinomial-weighted sum over `validSketches n` (Section 4.2, lines 349–354). -/
theorem sum_pairSketch_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (F : Sketch → M) :
    ∑ z : SpinConfig n, ∑ z' : SpinConfig n, F (pairSketch z z') =
      ∑ m ∈ validSketches n, Nat.multinomial Finset.univ m • F m := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun zz' : SpinConfig n × SpinConfig n ↦ pairSketch zz'.1 zz'.2)
    (t := validSketches n) (fun zz' _ ↦ pairSketch_mem_validSketches zz'.1 zz'.2)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  calc
    ∑ x ∈ Finset.univ.filter (fun zz' : SpinConfig n × SpinConfig n ↦ pairSketch zz'.1 zz'.2 = m),
        F (pairSketch x.1 x.2)
        = ∑ _x ∈ Finset.univ.filter
            (fun zz' : SpinConfig n × SpinConfig n ↦ pairSketch zz'.1 zz'.2 = m), F m :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    _ = Nat.multinomial Finset.univ m • F m := by
          rw [Finset.sum_const, card_filter_pairSketch hm]

/-- The number of sketches in `validSketches n` is `C(n + 3, 3)` (Section 4.2, line 355). -/
theorem card_validSketches (n : ℕ) : (validSketches n).card = Nat.choose (n + 3) 3 := by
  let T : Finset (Σ _t : ℕ, ℕ × ℕ) :=
    (Finset.range (n + 1)).sigma fun t ↦ Finset.range (t + 1) ×ˢ Finset.range (n - t + 1)
  have hcard : (validSketches n).card = T.card := by
    refine Finset.card_bij
      (fun m _ ↦ ⟨m (false, true) + m (true, false), (m (false, true), m (false, false))⟩)
      ?_ ?_ ?_
    · intro m hm
      have hsum := mem_validSketches_iff.mp hm
      rw [Fintype.sum_prod_type] at hsum
      simp only [Fintype.sum_bool] at hsum
      simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ hEq
      have h1 := mem_validSketches_iff.mp hm₁
      have h2 := mem_validSketches_iff.mp hm₂
      rw [Fintype.sum_prod_type] at h1 h2
      simp only [Fintype.sum_bool] at h1 h2
      have ht : m₁ (false, true) + m₁ (true, false) = m₂ (false, true) + m₂ (true, false) :=
        congrArg Sigma.fst hEq
      have hpair : (m₁ (false, true), m₁ (false, false)) = (m₂ (false, true), m₂ (false, false)) :=
        eq_of_heq (by
          have := Sigma.mk.inj_iff.mp hEq
          exact this.2)
      have hk₁ : m₁ (false, true) = m₂ (false, true) := congrArg Prod.fst hpair
      have hk₂ : m₁ (false, false) = m₂ (false, false) := congrArg Prod.snd hpair
      ext ⟨a, b⟩
      cases a <;> cases b <;> omega
    · intro ⟨t, k₁, k₂⟩ hT
      simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hT
      let m : Sketch := fun p ↦ match p with
        | (false, false) => k₂
        | (false, true) => k₁
        | (true, false) => t - k₁
        | (true, true) => n - t - k₂
      refine ⟨m, ?_, ?_⟩
      · rw [mem_validSketches_iff, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, m]
        omega
      · refine Sigma.ext (by dsimp [m]; omega) (heq_of_eq rfl)
  rw [hcard]
  have hTcard : T.card = ∑ t ∈ Finset.range (n + 1), (t + 1) * (n - t + 1) := by
    simp only [T, Finset.card_sigma, Finset.card_product, Finset.card_range]
  rw [hTcard]
  clear hcard hTcard T
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hsplit : ∑ t ∈ Finset.range (m + 1), (t + 1) * (m + 1 - t + 1) =
        (∑ t ∈ Finset.range (m + 1), (t + 1) * (m - t + 1)) +
        (∑ t ∈ Finset.range (m + 1), (t + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Nat.succ_sub htm, Nat.succ_eq_add_one]
      ring
    rw [hsplit, ih]
    have htri : ∑ t ∈ Finset.range (m + 1), (t + 1) = Nat.choose (m + 2) 2 := by
      clear ih hsplit
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]
        have hc : Nat.choose (k + 1 + 2) 2 = Nat.choose (k + 2) 1 + Nat.choose (k + 2) 2 :=
          Nat.choose_succ_succ (k + 2) 1
        rw [hc, Nat.choose_one_right]
        ring
    rw [htri]
    have hstep1 : Nat.choose (m + 1 + 3) 3 = Nat.choose (m + 3) 2 + Nat.choose (m + 3) 3 := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.choose_succ_succ]
    have hstep2 : Nat.choose (m + 3) 2 = Nat.choose (m + 2) 1 + Nat.choose (m + 2) 2 := by
      rw [show m + 3 = (m + 2) + 1 by omega, Nat.choose_succ_succ]
    rw [hstep1, hstep2, Nat.choose_one_right]
    ring

/-! ### Combinatorial identities for `f_q` and `g_q` -/

private lemma sum_powersetCard_split {n : ℕ} (P : Finset (Fin n)) (q : ℕ)
    (F : ℕ → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q, F (S ∩ P).card =
      ∑ k ∈ Finset.range (q + 1),
        ((Nat.choose P.card k * Nat.choose Pᶜ.card (q - k) : ℕ) : ℝ) * F k := by
  classical
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
      (S ∩ P).card ∈ Finset.range (q + 1) := by
    intro S hS
    rw [Finset.mem_range]
    have hle : (S ∩ P).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    rw [(Finset.mem_powersetCard.mp hS).2] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst : ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard q).filter
        (fun S ↦ (S ∩ P).card = k), F (S ∩ P).card =
      (((Finset.univ : Finset (Fin n)).powersetCard q).filter
        (fun S ↦ (S ∩ P).card = k)).card • F k := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hconst, nsmul_eq_mul]
  congr 1
  norm_cast
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij (fun S _ ↦ (S ∩ P, S ∩ Pᶜ)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hdisj : Disjoint (S ∩ P) (S ∩ Pᶜ) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hunion : (S ∩ P) ∪ (S ∩ Pᶜ) = S := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hcard_sum : (S ∩ P).card + (S ∩ Pᶜ).card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_c : (S ∩ Pᶜ).card = q - k := by omega
    exact ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.inter_subset_right, hcard_c⟩⟩
  · intro S₁ _ S₂ _ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    ext i
    by_cases hi : i ∈ P
    · have := Finset.ext_iff.mp h1 i
      simpa [hi] using this
    · have := Finset.ext_iff.mp h2 i
      simpa [hi] using this
  · intro ⟨A, B⟩ hAB
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
    rcases hAB with ⟨⟨hAP, hAk⟩, ⟨hBPc, hBqk⟩⟩
    have hdisj : Disjoint A B :=
      Disjoint.mono hAP hBPc disjoint_compl_right
    have hinter1 : (A ∪ B) ∩ P = A := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hiA | hiB, hiP⟩
        · exact hiA
        · exact absurd hiP (Finset.mem_compl.mp (hBPc hiB))
      · intro hiA
        exact ⟨Or.inl hiA, hAP hiA⟩
    have hinter2 : (A ∪ B) ∩ Pᶜ = B := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hiA | hiB, hiPc⟩
        · exact absurd (hAP hiA) (Finset.mem_compl.mp hiPc)
        · exact hiB
      · intro hiB
        exact ⟨Or.inr hiB, hBPc hiB⟩
    refine ⟨A ∪ B, ?_, Prod.ext hinter1 hinter2⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_union_of_disjoint hdisj, hinter1]
    dsimp only at hAk hBqk
    have hsum_ab : A.card + B.card = q := by omega
    exact ⟨hsum_ab, hAk⟩

/-- Exact formula for `∑_{|S|=q} z_S` in terms of the counts of `+1` and `-1` spins in `z`. -/
theorem sum_spinProd_eq_choose {n : ℕ} (q : ℕ) (z : SpinConfig n) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q, spinProd S z =
      ∑ k ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - k) *
        ((Nat.choose (Finset.univ.filter fun i ↦ z i = false).card k *
          Nat.choose (Finset.univ.filter fun i ↦ z i = true).card (q - k) : ℕ) : ℝ) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ z i = false
  have hPc : Pᶜ = Finset.univ.filter fun i ↦ z i = true := by
    ext i
    simp only [P, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z i <;> decide
  have hspin : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
      spinProd S z = (-1 : ℝ) ^ (q - (S ∩ P).card) := by
    intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hdisj : Disjoint (S ∩ P) (S ∩ Pᶜ) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hunion : (S ∩ P) ∪ (S ∩ Pᶜ) = S := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hcard_sum : (S ∩ P).card + (S ∩ Pᶜ).card = q := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
    conv_lhs => rw [spinProd_eq_prod, ← hunion, Finset.prod_union hdisj]
    have h1 : ∏ i ∈ S ∩ P, signVal (z i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        simp [this]
    have h2 : ∏ i ∈ S ∩ Pᶜ, signVal (z i) = (-1 : ℝ) ^ (S ∩ Pᶜ).card := by
      calc
        ∏ i ∈ S ∩ Pᶜ, signVal (z i) = ∏ _i ∈ S ∩ Pᶜ, (-1 : ℝ) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hi' : i ∈ Pᶜ := (Finset.mem_inter.mp hi).2
            rw [hPc] at hi'
            simp [(Finset.mem_filter.mp hi').2]
        _ = (-1 : ℝ) ^ (S ∩ Pᶜ).card := Finset.prod_const _
    rw [h1, one_mul, h2, show (S ∩ Pᶜ).card = q - (S ∩ P).card by omega]
  rw [Finset.sum_congr rfl hspin, sum_powersetCard_split P q (fun k ↦ (-1 : ℝ) ^ (q - k)), hPc]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Exact combinatorial identity `∑_{|S|=q} (z_S - z'_S) = f_q(n_*)` (Eq. `eq:fqDefinition`). -/
theorem sum_sub_spinProd_eq_fSketch {n : ℕ} (q : ℕ) (z z' : SpinConfig n) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q, (spinProd S z - spinProd S z') =
      fSketch q (pairSketch z z') := by
  classical
  rw [Finset.sum_sub_distrib, sum_spinProd_eq_choose, sum_spinProd_eq_choose,
    ← Finset.sum_sub_distrib, fSketch_eq_sum]
  have hz_false : (Finset.univ.filter fun i : Fin n ↦ z i = false).card =
      pairSketch z z' (false, false) + pairSketch z z' (false, true) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (false, false))
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (false, true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [pairSketch_apply, pairSketch_apply, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Prod.mk.injEq]
    cases z i <;> cases z' i <;> decide
  have hz_true : (Finset.univ.filter fun i : Fin n ↦ z i = true).card =
      pairSketch z z' (true, false) + pairSketch z z' (true, true) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (true, false))
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (true, true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [pairSketch_apply, pairSketch_apply, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Prod.mk.injEq]
    cases z i <;> cases z' i <;> decide
  have hz'_false : (Finset.univ.filter fun i : Fin n ↦ z' i = false).card =
      pairSketch z z' (false, false) + pairSketch z z' (true, false) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (false, false))
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (true, false)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [pairSketch_apply, pairSketch_apply, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Prod.mk.injEq]
    cases z i <;> cases z' i <;> decide
  have hz'_true : (Finset.univ.filter fun i : Fin n ↦ z' i = true).card =
      pairSketch z z' (false, true) + pairSketch z z' (true, true) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (false, true))
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (true, true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [pairSketch_apply, pairSketch_apply, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Prod.mk.injEq]
    cases z i <;> cases z' i <;> decide
  rw [hz_false, hz_true, hz'_false, hz'_true]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact combinatorial identity `∑_{|S|=q} (z_S - z'_S)^2 = g_q(n_*)` (Eq. `eq:gqDefinition`). -/
theorem sum_sq_sub_spinProd_eq_gSketch {n : ℕ} (q : ℕ) (z z' : SpinConfig n) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q, (spinProd S z - spinProd S z') ^ 2 =
      gSketch q (pairSketch z z') := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ z' i
  have hD : D.card = pairSketch z z' (false, true) + pairSketch z z' (true, false) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (false, true))
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (true, false)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [pairSketch_apply, pairSketch_apply, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Prod.mk.injEq]
    cases z i <;> cases z' i <;> decide
  have hDc : Dᶜ.card = pairSketch z z' (false, false) + pairSketch z z' (true, true) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (false, false))
        (Finset.univ.filter fun i : Fin n ↦ (z i, z' i) = (true, true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [pairSketch_apply, pairSketch_apply, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [D, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Prod.mk.injEq, not_not]
    cases z i <;> cases z' i <;> decide
  have hsq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
      (spinProd S z - spinProd S z') ^ 2 = if Odd (S ∩ D).card then (4 : ℝ) else 0 := by
    intro S _
    have hprod : spinProd S z * spinProd S z' = (-1 : ℝ) ^ (S ∩ D).card := by
      have hdisj : Disjoint (S ∩ D) (S ∩ Dᶜ) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
      have hunion : (S ∩ D) ∪ (S ∩ Dᶜ) = S := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      conv_lhs =>
        rw [spinProd_eq_prod, spinProd_eq_prod, ← Finset.prod_mul_distrib, ← hunion,
          Finset.prod_union hdisj]
      have h1 : ∏ i ∈ S ∩ D, (signVal (z i) * signVal (z' i)) = (-1 : ℝ) ^ (S ∩ D).card := by
        calc
          ∏ i ∈ S ∩ D, (signVal (z i) * signVal (z' i)) = ∏ _i ∈ S ∩ D, (-1 : ℝ) :=
            Finset.prod_congr rfl fun i hi ↦ by
              rw [signVal_mul_signVal]
              have hne : z i ≠ z' i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
              simp [hne]
          _ = (-1 : ℝ) ^ (S ∩ D).card := Finset.prod_const _
      have h2 : ∏ i ∈ S ∩ Dᶜ, (signVal (z i) * signVal (z' i)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          rw [signVal_mul_signVal]
          have heq : z i = z' i := by
            have := (Finset.mem_inter.mp hi).2
            simpa [D] using this
          simp [heq]
      rw [h1, h2, mul_one]
    have h2 : (spinProd S z - spinProd S z') ^ 2 = 2 - 2 * (spinProd S z * spinProd S z') := by
      have hz2 : spinProd S z ^ 2 = 1 := by rw [sq]; exact spinProd_mul_self S z
      have hz'2 : spinProd S z' ^ 2 = 1 := by rw [sq]; exact spinProd_mul_self S z'
      linarith [sub_sq (spinProd S z) (spinProd S z')]
    rw [h2, hprod]
    by_cases hodd : Odd (S ∩ D).card
    · simp [hodd, hodd.neg_one_pow]; norm_num
    · simp [hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]
  rw [Finset.sum_congr rfl hsq,
    sum_powersetCard_split D q (fun k ↦ if Odd k then (4 : ℝ) else 0), hD, hDc, gSketch_eq_sum,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- On valid sketches summing to `n`, `gSketch q m` depends only on `t = m (+,-) + m (-,+)`. -/
theorem gSketch_eq_gBar {n q : ℕ} {m : Sketch} (hm : m ∈ validSketches n) :
    gSketch q m = gBar n q (m (false, true) + m (true, false)) := by
  have hsum : m (false, false) + m (false, true) + m (true, false) + m (true, true) = n := by
    have := mem_validSketches_iff.mp hm
    rw [Fintype.sum_prod_type] at this
    simp only [Fintype.sum_bool] at this
    omega
  rw [gSketch_eq_sum, gBar_eq_sum]
  simp only [show m (false, false) + m (true, true) =
    n - (m (false, true) + m (true, false)) by omega]

/-- `gBar n q t` is always nonnegative. -/
theorem gBar_nonneg (n q t : ℕ) : 0 ≤ gBar n q t := by
  rw [gBar_eq_sum]
  positivity

/-- `gSketch q m` is always nonnegative. -/
theorem gSketch_nonneg (q : ℕ) (m : Sketch) : 0 ≤ gSketch q m := by
  rw [gSketch_eq_sum]
  positivity

/-! ### Reorganization of `sketchSumT` into `A^a_t` and `B^b_{n,t}` (Eq. `eq:ExpandedTerm`) -/

private lemma multinomial_four_factor (n t k₁ k₂ : ℕ) (ht : t ≤ n) (hk₁ : k₁ ≤ t)
    (hk₂ : k₂ ≤ n - t) (m : Sketch)
    (h1 : m (false, false) = k₂) (h2 : m (false, true) = k₁)
    (h3 : m (true, false) = t - k₁) (h4 : m (true, true) = n - t - k₂) :
    Nat.multinomial Finset.univ m = n.choose t * t.choose k₁ * (n - t).choose k₂ := by
  have hprod : (∏ p : SketchLabel, Nat.factorial (m p)) =
      Nat.factorial k₂ * Nat.factorial k₁ * Nat.factorial (t - k₁) *
        Nat.factorial (n - t - k₂) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, h1, h2, h3, h4]
    ring
  have hsum : ∑ p : SketchLabel, m p = n := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, h1, h2, h3, h4]
    omega
  have hpos : 0 < Nat.factorial k₂ * Nat.factorial k₁ * Nat.factorial (t - k₁) *
      Nat.factorial (n - t - k₂) := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hL : (Nat.factorial k₂ * Nat.factorial k₁ * Nat.factorial (t - k₁) *
      Nat.factorial (n - t - k₂)) * Nat.multinomial Finset.univ m = Nat.factorial n := by
    rw [← hprod, Nat.multinomial_spec, hsum]
  have hR : (Nat.factorial k₂ * Nat.factorial k₁ * Nat.factorial (t - k₁) *
      Nat.factorial (n - t - k₂)) *
      (n.choose t * t.choose k₁ * (n - t).choose k₂) = Nat.factorial n := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial ht
    have hc2 := Nat.choose_mul_factorial_mul_factorial hk₁
    have hc3 := Nat.choose_mul_factorial_mul_factorial hk₂
    calc
      (Nat.factorial k₂ * Nat.factorial k₁ * Nat.factorial (t - k₁) *
          Nat.factorial (n - t - k₂)) *
          (n.choose t * t.choose k₁ * (n - t).choose k₂)
        = n.choose t * (t.choose k₁ * Nat.factorial k₁ * Nat.factorial (t - k₁)) *
            ((n - t).choose k₂ * Nat.factorial k₂ * Nat.factorial (n - t - k₂)) := by ring
      _ = n.choose t * Nat.factorial t * Nat.factorial (n - t) := by rw [hc2, hc3]
      _ = Nat.factorial n := hc1
  exact hL.trans hR.symm

/-- Exact factorization of `T^{a,b}_ξ(n)` into the outer sum over `t = n_{+-} + n_{-+}` and the
inner binomial sums `A^a_t` and `B^b_{n,t}` (Section 4.4, Eq. `eq:ExpandedTerm`, line 406). -/
theorem sketchSumT_eq_sum_AB (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (a b ξ n : ℕ) :
    sketchSumT d σ β γ a b ξ n =
      (((n : ℝ) ^ ξ)⁻¹ : ℂ) * ∑ t ∈ Finset.range (n + 1),
        ((Nat.choose n t : ℕ) : ℂ) *
          Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
            (((γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
          sketchTermA β a t * sketchTermB β n b t := by
  rw [sketchSumT_eq_sum]
  congr 1
  -- Partition `validSketches n` by `t = m (false, true) + m (true, false)`
  have hmaps : ∀ m ∈ validSketches n,
      m (false, true) + m (true, false) ∈ Finset.range (n + 1) := by
    intro m hm
    have hsum := mem_validSketches_iff.mp hm
    rw [Fintype.sum_prod_type] at hsum
    simp only [Fintype.sum_bool] at hsum
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  -- Biject the `t`-fiber with `range (t + 1) ×ˢ range (n - t + 1)`
  rw [sketchTermA_eq_sum, sketchTermB_eq_sum]
  have hfactor : ∀ (c : ℂ) (f g : ℕ → ℂ) (s₁ s₂ : Finset ℕ),
      c * (∑ k₁ ∈ s₁, f k₁) * (∑ k₂ ∈ s₂, g k₂) =
        ∑ k ∈ s₁ ×ˢ s₂, c * f k.1 * g k.2 := by
    intro c f g s₁ s₂
    symm
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfactor]
  refine Finset.sum_bij
    (fun m _ ↦ (m (false, true), m (false, false)))
    ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmv, hmt⟩
    have hsum := mem_validSketches_iff.mp hmv
    rw [Fintype.sum_prod_type] at hsum
    simp only [Fintype.sum_bool] at hsum
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ hEq
    rcases Finset.mem_filter.mp hm₁ with ⟨hm₁v, hm₁t⟩
    rcases Finset.mem_filter.mp hm₂ with ⟨hm₂v, hm₂t⟩
    have hs1 := mem_validSketches_iff.mp hm₁v
    have hs2 := mem_validSketches_iff.mp hm₂v
    rw [Fintype.sum_prod_type] at hs1 hs2
    simp only [Fintype.sum_bool] at hs1 hs2
    have hk₁ : m₁ (false, true) = m₂ (false, true) := congrArg Prod.fst hEq
    have hk₂ : m₁ (false, false) = m₂ (false, false) := congrArg Prod.snd hEq
    ext ⟨u, v⟩
    cases u <;> cases v <;> omega
  · intro ⟨k₁, k₂⟩ hk
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
    have hk₁ : k₁ ≤ t := Nat.lt_succ_iff.mp hk.1
    have hk₂ : k₂ ≤ n - t := Nat.lt_succ_iff.mp hk.2
    let m : Sketch := fun p ↦ match p with
      | (false, false) => k₂
      | (false, true) => k₁
      | (true, false) => t - k₁
      | (true, true) => n - t - k₂
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, by dsimp [m]; omega⟩
    rw [mem_validSketches_iff, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, m]
    omega
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmv, hmt⟩
    have hsum := mem_validSketches_iff.mp hmv
    rw [Fintype.sum_prod_type] at hsum
    simp only [Fintype.sum_bool] at hsum
    have hk₁ : m (false, true) ≤ t := by omega
    have hk₂ : m (false, false) ≤ n - t := by omega
    have htf : m (true, false) = t - m (false, true) := by omega
    have htt : m (true, true) = n - t - m (false, false) := by omega
    have hmult := multinomial_four_factor n t (m (false, true)) (m (false, false))
      htn hk₁ hk₂ m rfl rfl htf htt
    have hg : ∀ q' ∈ Finset.Icc 1 d, gSketch q' m = gBar n q' t := fun q' _ ↦ by
      rw [gSketch_eq_gBar hmv, hmt]
    have hQprod : ∏ p : SketchLabel, qWeight β p ^ m p =
        (qWeight β (false, true) ^ m (false, true) *
          qWeight β (true, false) ^ (t - m (false, true))) *
        (qWeight β (false, false) ^ m (false, false) *
          qWeight β (true, true) ^ (n - t - m (false, false))) := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, htf, htt]
      ring
    rw [hmult, hQprod, Finset.sum_congr rfl (fun q' hq' ↦ by rw [hg q' hq'])]
    rw [htf, htt]
    push_cast
    ring

end Papers.arxiv_2102_12043
