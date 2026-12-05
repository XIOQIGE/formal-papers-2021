module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05174.Stabilizer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer State Counting, SDA, and Exponential SQ Lower Bounds

This module formalizes Proposition 4.5, Theorem 4.6, and Corollary 4.7 of arXiv:2102.05174:

* `card_lagrangianSubspace_eq`: exact count `∏_{k=1}^n (2^k + 1)` of Lagrangian subspaces of
  the symplectic phase space `(ZMod 2)^n × (ZMod 2)^n`.
* `card_stabilizerGroup_eq` (Proposition 4.5 / `prop:num_stabilizer`, Aaronson–Gottesman 2004
  Prop. 2): exact count `|Stab_n| = 2^n · ∏_{k=1}^n (2^k + 1)` proved unconditionally under
  standard Lean axioms, together with `card_stabilizerGroup_bounds` (`2^{Θ(n^2)}`).
* `stabilizer_sda_eq` and `stabilizer_sda_five_eighths` (Theorem 4.6):
  `SDA_D(C, 1 / 2^n) = |Stab_n|` and `|Stab_n| / 4 ≤ SDA_D(C, (5/8) / 2^n)`.
* `stabilizer_uniformPauli_sq_lower_bound` (Corollary 4.7 / `cor:stab-maxmixed-sq`):
  any SQ learner for `n`-qubit stabilizer states under uniform Pauli measurements with tolerance
  `τ ≥ √(5 / 8) · 2^{-n / 2}` up to squared loss `ε ≤ (1 / 4) · 2^{-n}` requires
  `≥ 2^{n(n + 3)/2} / 4 = 2^{Ω(n^2)}` queries.
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Finset
open Cslib Cslib.Quantum Cslib.MachineLearning.StatisticalQuery Cslib.Probability Cslib.BitString
open scoped BigOperators

namespace StabilizerGroup

private theorem subtype_heq {α : Type*} {P Q : α → Prop} {x y : α} {hx : P x} {hy : Q y}
    (hPQ : P = Q) (hxy : x = y) :
    HEq (⟨x, hx⟩ : {a : α // P a}) (⟨y, hy⟩ : {a : α // Q a}) := by
  subst hPQ; subst hxy; rfl

private theorem list_map_sum_eq_finset_sum {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (f : α → β) (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simp [hl.1]), ih hl.2]

/-! ### Proposition 4.5 (`prop:num_stabilizer`, Aaronson–Gottesman Prop. 2) -/

/-- Phase space `V_n = (ZMod 2)^n × (ZMod 2)^n` equipped with the standard symplectic form. -/
abbrev PhaseSpace (n : ℕ) : Type := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Conversion between `Bool` and `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Conversion from `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

theorem boolToZMod2_mul (a b : Bool) :
    boolToZMod2 (a * b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> rfl

theorem boolToZMod2_dotProduct {n : ℕ} (a b : Fin n → Bool) :
    boolToZMod2 (a ⬝ᵥ b) = ∑ i : Fin n, boolToZMod2 (a i) * boolToZMod2 (b i) := by
  have hgen : ∀ s : Finset (Fin n),
      boolToZMod2 (∑ i ∈ s, a i * b i) = ∑ i ∈ s, boolToZMod2 (a i) * boolToZMod2 (b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, boolToZMod2_add, boolToZMod2_mul, ih]
  exact hgen Finset.univ

/-- The standard symplectic bilinear form on `PhaseSpace n`:
`ω((x, z), (x', z')) = ∑ i, (x_i z'_i + z_i x'_i)`. -/
def sympForm (n : ℕ) : PhaseSpace n →ₗ[ZMod 2] PhaseSpace n →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun u v => ∑ i : Fin n, (u.1 i * v.2 i + u.2 i * v.1 i))
    (fun u₁ u₂ v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun u v₁ v₂ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)

theorem sympForm_self {n : ℕ} (u : PhaseSpace n) : sympForm n u u = 0 := by
  simp only [sympForm, LinearMap.mk₂_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [mul_comm (u.2 i) (u.1 i), h2]

theorem sympForm_comm {n : ℕ} (u v : PhaseSpace n) : sympForm n u v = sympForm n v u := by
  simp only [sympForm, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem sympForm_nondegenerate {n : ℕ} {u : PhaseSpace n} (h : ∀ v, sympForm n u v = 0) :
    u = 0 := by
  ext i
  · have hv := h (0, Pi.single i 1)
    simp only [sympForm, LinearMap.mk₂_apply, Pi.zero_apply, mul_zero, add_zero] at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · have hv := h (Pi.single i 1, 0)
    simp only [sympForm, LinearMap.mk₂_apply, Pi.zero_apply, mul_zero, zero_add] at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm

/-- A Lagrangian (maximal isotropic) subspace of `PhaseSpace n`: an `n`-dimensional subspace on
which `sympForm n` vanishes identically. -/
abbrev LagrangianSubspace (n : ℕ) : Type :=
  { W : Submodule (ZMod 2) (PhaseSpace n) //
    Module.finrank (ZMod 2) W = n ∧ ∀ u ∈ W, ∀ v ∈ W, sympForm n u v = 0 }

/-- An ordered isotropic `k`-frame in `PhaseSpace n`: `k` linearly independent vectors pairwise
orthogonal under `sympForm n`. -/
abbrev IsotropicFrame (n k : ℕ) : Type :=
  { v : Fin k → PhaseSpace n //
    LinearIndependent (ZMod 2) v ∧ ∀ i j, sympForm n (v i) (v j) = 0 }

private theorem zmod2_add_self (y : ZMod 2) : y + y = 0 := by
  fin_cases y <;> rfl

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

private theorem finrank_phaseSpace (n : ℕ) :
    Module.finrank (ZMod 2) (PhaseSpace n) = 2 * n := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, two_mul]

private theorem card_submodule_zmod2 {n : ℕ} (U : Submodule (ZMod 2) (PhaseSpace n)) :
    Nat.card U = 2 ^ Module.finrank (ZMod 2) U := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_eq_fintype_card]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
  simpa only [ZMod.card] using h

/-- For an isotropic `k`-frame `v`, the symplectic orthogonal complement `U^⊥` has dimension
`2 n - k`. -/
private theorem finrank_sympOrth {n k : ℕ} (v : IsotropicFrame n k) :
    let orth : Submodule (ZMod 2) (PhaseSpace n) :=
      LinearMap.ker (LinearMap.pi fun i => sympForm n (v.1 i))
    Module.finrank (ZMod 2) orth = 2 * n - k := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro orth
  let φ : PhaseSpace n →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearMap.pi fun i => sympForm n (v.1 i)
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf_ne, hf_zero⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range φ) (lt_top_iff_ne_top.mpr hne)
    let c : Fin k → ZMod 2 := fun i => f (Pi.single i 1)
    have hf_apply (y : Fin k → ZMod 2) : f y = ∑ i : Fin k, c i * y i := by
      have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsum_zero : ∑ i : Fin k, c i • v.1 i = 0 := by
      apply sympForm_nondegenerate
      intro w
      have hmem : φ w ∈ LinearMap.range φ := ⟨w, rfl⟩
      have h0 : f (φ w) = 0 := hf_zero hmem
      rw [hf_apply] at h0
      simpa only [φ, LinearMap.pi_apply, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul] using h0
    have hc0 : ∀ i, c i = 0 := fun i =>
      (Fintype.linearIndependent_iff.mp v.2.1 c hsum_zero) i
    apply hf_ne
    apply LinearMap.ext
    intro y
    rw [hf_apply]
    simp [hc0]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_phaseSpace,
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hrk
  change Module.finrank (ZMod 2) (LinearMap.ker φ) = 2 * n - k
  omega

/-- Number of ordered isotropic `k`-frames in `PhaseSpace n`:
`∏_{j=0}^{k-1} (2^{2n - j} - 2^j)`. -/
private theorem card_isotropicFrame (n : ℕ) :
    ∀ k ≤ n, Nat.card (IsotropicFrame n k) =
      ∏ j ∈ Finset.range k, (2 ^ (2 * n - j) - 2 ^ j) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.prod_range_zero, Nat.card_eq_fintype_card]
    let _ : Unique (IsotropicFrame n 0) :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
        uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i) }
    exact Fintype.card_unique
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
    let fib (v : IsotropicFrame n k) : Type :=
      { w : PhaseSpace n //
        w ∈ LinearMap.ker (LinearMap.pi fun i => sympForm n (v.1 i)) ∧
        w ∉ Submodule.span (ZMod 2) (Set.range v.1) }
    have hequiv : IsotropicFrame n (k + 1) ≃ Σ v : IsotropicFrame n k, fib v :=
      { toFun := fun u =>
          let v : IsotropicFrame n k :=
            ⟨u.1 ∘ Fin.castSucc,
             u.2.1.comp Fin.castSucc (Fin.castSucc_injective k),
             fun i j => u.2.2 i.castSucc j.castSucc⟩
          ⟨v, ⟨u.1 (Fin.last k),
            by
              rw [LinearMap.mem_ker]
              ext i
              exact u.2.2 i.castSucc (Fin.last k),
            by
              intro hmem
              have hnot := u.2.1.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last k)
                (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
              apply hnot
              dsimp only [v] at hmem
              rwa [Set.range_comp] at hmem⟩⟩
        invFun := fun ⟨v, ⟨w, hworth, hwspan⟩⟩ =>
          let f : Fin (k + 1) → PhaseSpace n := Fin.snoc v.1 w
          ⟨f,
            by
              rw [linearIndependent_iff']
              intro s g hsum
              by_cases hlast : Fin.last k ∈ s
              · have hsplit := Finset.add_sum_erase s (fun i => g i • f i) hlast
                have hflast : f (Fin.last k) = w := Fin.snoc_last _ _
                rw [hflast] at hsplit
                have hglast : g (Fin.last k) = 0 := by
                  by_contra hne
                  have h1 : g (Fin.last k) = 1 := zmod2_eq_one_of_ne_zero hne
                  have hw_eq : w = ∑ i ∈ s.erase (Fin.last k), g i • f i := by
                    have hchar2 : ∀ x : PhaseSpace n, x + x = 0 := fun x => by
                      ext j <;> exact zmod2_add_self _
                    have hsum' : w + ∑ i ∈ s.erase (Fin.last k), g i • f i = 0 := by
                      rwa [h1, one_smul, hsum] at hsplit
                    have hadd := congrArg (· + ∑ i ∈ s.erase (Fin.last k), g i • f i) hsum'
                    simpa [add_assoc, hchar2] using hadd
                  apply hwspan
                  rw [hw_eq]
                  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
                  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hi)
                  rw [show f j.castSucc = v.1 j from Fin.snoc_castSucc _ _ _]
                  exact Submodule.subset_span ⟨j, rfl⟩
                rw [hglast, zero_smul, zero_add] at hsplit
                intro i hi
                by_cases h : i = Fin.last k
                · exact h ▸ hglast
                · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
                  let s' : Finset (Fin k) := Finset.univ.filter fun j' => j'.castSucc ∈ s
                  have hsum' : ∑ j' ∈ s', g j'.castSucc • v.1 j' = 0 := by
                    have hbij : ∑ j' ∈ s', g j'.castSucc • v.1 j' =
                        ∑ x ∈ s.erase (Fin.last k), g x • f x := by
                      refine Finset.sum_bij (fun j' _ => j'.castSucc)
                        (fun j' hj' => Finset.mem_erase.mpr
                          ⟨Fin.castSucc_ne_last j', (Finset.mem_filter.mp hj').2⟩)
                        (fun _ _ _ _ heq => Fin.castSucc_injective k heq)
                        (fun x hx => by
                          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hx)
                          exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                            Finset.mem_of_mem_erase hx⟩, rfl⟩)
                        (fun j' _ => by
                          rw [show f j'.castSucc = v.1 j' from Fin.snoc_castSucc _ _ _])
                    rw [hbij, hsplit, hsum]
                  exact linearIndependent_iff'.mp v.2.1 s' (fun j' => g j'.castSucc) hsum' j
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
              · intro i hi
                have hne : i ≠ Fin.last k := fun h => hlast (h ▸ hi)
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
                let s' : Finset (Fin k) := Finset.univ.filter fun j' => j'.castSucc ∈ s
                have hsum' : ∑ j' ∈ s', g j'.castSucc • v.1 j' = 0 := by
                  have hbij : ∑ j' ∈ s', g j'.castSucc • v.1 j' = ∑ x ∈ s, g x • f x := by
                    refine Finset.sum_bij (fun j' _ => j'.castSucc)
                      (fun j' hj' => (Finset.mem_filter.mp hj').2)
                      (fun _ _ _ _ heq => Fin.castSucc_injective k heq)
                      (fun x hx => by
                        obtain ⟨j', rfl⟩ :=
                          Fin.exists_castSucc_eq.mpr (fun hx' => hlast (hx' ▸ hx))
                        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                      (fun j' _ => by
                        rw [show f j'.castSucc = v.1 j' from Fin.snoc_castSucc _ _ _])
                  rw [hbij, hsum]
                exact linearIndependent_iff'.mp v.2.1 s' (fun j' => g j'.castSucc) hsum' j
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
            fun i j => by
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · refine Fin.lastCases ?_ (fun j' => ?_) j
                · simp [f, Fin.snoc_last, sympForm_self]
                · rw [show f (Fin.last k) = w from Fin.snoc_last _ _,
                    show f j'.castSucc = v.1 j' from Fin.snoc_castSucc _ _ _, sympForm_comm]
                  exact congrFun (LinearMap.mem_ker.mp hworth) j'
              · refine Fin.lastCases ?_ (fun j' => ?_) j
                · rw [show f i'.castSucc = v.1 i' from Fin.snoc_castSucc _ _ _,
                    show f (Fin.last k) = w from Fin.snoc_last _ _]
                  exact congrFun (LinearMap.mem_ker.mp hworth) i'
                · rw [show f i'.castSucc = v.1 i' from Fin.snoc_castSucc _ _ _,
                    show f j'.castSucc = v.1 j' from Fin.snoc_castSucc _ _ _]
                  exact v.2.2 i' j'⟩
        left_inv := fun u => by
          apply Subtype.ext; funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨v, ⟨w, hworth, hwspan⟩⟩ => by
          apply Sigma.ext
          · apply Subtype.ext; funext i; simp [Fin.snoc_castSucc]
          · refine subtype_heq ?_ (by simp [Fin.snoc_last])
            have hsnoc : (Fin.snoc v.1 w) ∘ Fin.castSucc = v.1 :=
              funext fun i => Fin.snoc_castSucc _ _ _
            funext w_1; simp [hsnoc] }
    have hfib_card (v : IsotropicFrame n k) :
        Fintype.card (fib v) = 2 ^ (2 * n - k) - 2 ^ k := by
      let orth := LinearMap.ker (LinearMap.pi fun i => sympForm n (v.1 i))
      let U := Submodule.span (ZMod 2) (Set.range v.1)
      have hU_le : U ≤ orth := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        ext i
        exact v.2.2 i j
      have hU_finrank : Module.finrank (ZMod 2) U = k := by
        rw [finrank_span_eq_card v.2.1, Fintype.card_fin]
      have horth_finrank : Module.finrank (ZMod 2) orth = 2 * n - k := finrank_sympOrth v
      have hcard_orth : Fintype.card orth = 2 ^ (2 * n - k) := by
        rw [← Nat.card_eq_fintype_card, card_submodule_zmod2, horth_finrank]
      have hcard_U : Fintype.card U = 2 ^ k := by
        rw [← Nat.card_eq_fintype_card, card_submodule_zmod2, hU_finrank]
      let sOrth : Finset (PhaseSpace n) := Finset.univ.filter (· ∈ orth)
      let sU : Finset (PhaseSpace n) := Finset.univ.filter (· ∈ U)
      have hsub_fs : sU ⊆ sOrth := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_le (Finset.mem_filter.mp hw).2⟩
      have hfib_eq : Fintype.card (fib v) = (sOrth \ sU).card := by
        have ef : fib v ≃ { w : PhaseSpace n // w ∈ sOrth \ sU } :=
          { toFun := fun ⟨w, h1, h2⟩ => ⟨w, Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
               fun h => h2 (Finset.mem_filter.mp h).2⟩⟩
            invFun := fun ⟨w, hw⟩ =>
              ⟨w, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2,
               fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr ef, Fintype.card_coe]
      rw [hfib_eq, Finset.card_sdiff_of_subset hsub_fs]
      have hsOrth : sOrth.card = Fintype.card orth := (Fintype.card_subtype _).symm
      have hsU : sU.card = Fintype.card U := (Fintype.card_subtype _).symm
      rw [hsOrth, hsU, hcard_orth, hcard_U]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr hequiv,
      Fintype.card_sigma]
    simp_rw [hfib_card]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Number of ordered bases of an `n`-dimensional subspace over `ZMod 2`:
`∏_{j=0}^{n-1} (2^n - 2^j)`. -/
private theorem card_orderedBasis_zmod2 {n : ℕ} (W : Submodule (ZMod 2) (PhaseSpace n))
    (hW : Module.finrank (ZMod 2) W = n) :
    ∀ k ≤ n, Nat.card { v : Fin k → W // LinearIndependent (ZMod 2) v } =
      ∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.prod_range_zero, Nat.card_eq_fintype_card]
    let _ : Unique { v : Fin 0 → W // LinearIndependent (ZMod 2) v } :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i) }
    exact Fintype.card_unique
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
    let fib (v : { v : Fin k → W // LinearIndependent (ZMod 2) v }) : Type :=
      { w : W // w ∉ Submodule.span (ZMod 2) (Set.range v.1) }
    have hequiv : { v : Fin (k + 1) → W // LinearIndependent (ZMod 2) v } ≃
        Σ v : { v : Fin k → W // LinearIndependent (ZMod 2) v }, fib v :=
      { toFun := fun u =>
          ⟨⟨u.1 ∘ Fin.castSucc, u.2.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
           ⟨u.1 (Fin.last k), by
             intro hmem
             have hnot := u.2.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last k)
               (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
             apply hnot
             rwa [Set.range_comp] at hmem⟩⟩
        invFun := fun ⟨v, ⟨w, hwspan⟩⟩ =>
          let f : Fin (k + 1) → W := Fin.snoc v.1 w
          ⟨f, by
            rw [linearIndependent_iff']
            intro s g hsum
            by_cases hlast : Fin.last k ∈ s
            · have hsplit := Finset.add_sum_erase s (fun i => g i • f i) hlast
              have hflast : f (Fin.last k) = w := Fin.snoc_last _ _
              rw [hflast] at hsplit
              have hglast : g (Fin.last k) = 0 := by
                by_contra hne
                have h1 : g (Fin.last k) = 1 := zmod2_eq_one_of_ne_zero hne
                have hchar2 : ∀ x : W, x + x = 0 := fun x => by
                  apply Subtype.ext; ext j <;> exact zmod2_add_self _
                have hsum' : w + ∑ i ∈ s.erase (Fin.last k), g i • f i = 0 := by
                  rwa [h1, one_smul, hsum] at hsplit
                have hw_eq : w = ∑ i ∈ s.erase (Fin.last k), g i • f i := by
                  have hadd := congrArg (· + ∑ i ∈ s.erase (Fin.last k), g i • f i) hsum'
                  simpa [add_assoc, hchar2] using hadd
                apply hwspan
                rw [hw_eq]
                refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hi)
                rw [show f j.castSucc = v.1 j from Fin.snoc_castSucc _ _ _]
                exact Submodule.subset_span ⟨j, rfl⟩
              rw [hglast, zero_smul, zero_add] at hsplit
              intro i hi
              by_cases h : i = Fin.last k
              · exact h ▸ hglast
              · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
                let s' : Finset (Fin k) := Finset.univ.filter fun j' => j'.castSucc ∈ s
                have hsum' : ∑ j' ∈ s', g j'.castSucc • v.1 j' = 0 := by
                  have hbij : ∑ j' ∈ s', g j'.castSucc • v.1 j' =
                      ∑ x ∈ s.erase (Fin.last k), g x • f x := by
                    refine Finset.sum_bij (fun j' _ => j'.castSucc)
                      (fun j' hj' => Finset.mem_erase.mpr
                        ⟨Fin.castSucc_ne_last j', (Finset.mem_filter.mp hj').2⟩)
                      (fun _ _ _ _ heq => Fin.castSucc_injective k heq)
                      (fun x hx => by
                        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hx)
                        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                          Finset.mem_of_mem_erase hx⟩, rfl⟩)
                      (fun j' _ => by
                        rw [show f j'.castSucc = v.1 j' from Fin.snoc_castSucc _ _ _])
                  rw [hbij, hsplit, hsum]
                exact linearIndependent_iff'.mp v.2 s' (fun j' => g j'.castSucc) hsum' j
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
            · intro i hi
              have hne : i ≠ Fin.last k := fun h => hlast (h ▸ hi)
              obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
              let s' : Finset (Fin k) := Finset.univ.filter fun j' => j'.castSucc ∈ s
              have hsum' : ∑ j' ∈ s', g j'.castSucc • v.1 j' = 0 := by
                have hbij : ∑ j' ∈ s', g j'.castSucc • v.1 j' = ∑ x ∈ s, g x • f x := by
                  refine Finset.sum_bij (fun j' _ => j'.castSucc)
                    (fun j' hj' => (Finset.mem_filter.mp hj').2)
                    (fun _ _ _ _ heq => Fin.castSucc_injective k heq)
                    (fun x hx => by
                      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (fun hx' => hlast (hx' ▸ hx))
                      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                    (fun j' _ => by
                      rw [show f j'.castSucc = v.1 j' from Fin.snoc_castSucc _ _ _])
                rw [hbij, hsum]
              exact linearIndependent_iff'.mp v.2 s' (fun j' => g j'.castSucc) hsum' j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
        left_inv := fun u => by
          apply Subtype.ext; funext i
          refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc]) i
        right_inv := fun ⟨v, ⟨w, hw⟩⟩ => by
          apply Sigma.ext
          · apply Subtype.ext; funext i; simp [Fin.snoc_castSucc]
          · refine subtype_heq ?_ (by simp [Fin.snoc_last])
            have hsnoc : (Fin.snoc v.1 w) ∘ Fin.castSucc = v.1 :=
              funext fun i => Fin.snoc_castSucc _ _ _
            funext w_1; simp [hsnoc] }
    have hfib_card (v : { v : Fin k → W // LinearIndependent (ZMod 2) v }) :
        Fintype.card (fib v) = 2 ^ n - 2 ^ k := by
      let U : Submodule (ZMod 2) W := Submodule.span (ZMod 2) (Set.range v.1)
      have hU_card : Fintype.card U = 2 ^ k := by
        have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
        dsimp only [U] at h
        rw [ZMod.card, finrank_span_eq_card v.2, Fintype.card_fin] at h
        exact h
      have hW_card : Fintype.card W = 2 ^ n := by
        rw [← Nat.card_eq_fintype_card, card_submodule_zmod2, hW]
      have hcard_compl : Fintype.card (fib v) = Fintype.card W - Fintype.card U := by
        have h1 : Fintype.card (fib v) = (Finset.univ.filter (fun w : W => w ∉ U)).card :=
          Fintype.card_subtype _
        have h2 : Fintype.card U = (Finset.univ.filter (fun w : W => w ∈ U)).card :=
          Fintype.card_subtype _
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset W)) (p := fun w : W => w ∈ U)
        rw [Finset.card_univ] at hpart
        omega
      rw [hcard_compl, hW_card, hU_card]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr hequiv,
      Fintype.card_sigma]
    simp_rw [hfib_card]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact number of Lagrangian subspaces of `PhaseSpace n`: `∏_{k=1}^n (2^k + 1)`. -/
theorem card_lagrangianSubspace_eq (n : ℕ) :
    Nat.card (LagrangianSubspace n) = ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite (Submodule (ZMod 2) (PhaseSpace n)) :=
    Finite.of_injective (fun W : Submodule (ZMod 2) (PhaseSpace n) => (W : Set (PhaseSpace n)))
      SetLike.coe_injective
  let _ : Fintype (LagrangianSubspace n) := Fintype.ofFinite _
  have hsigma_ext : ∀ {W₁ W₂ : LagrangianSubspace n} (hW : W₁ = W₂)
      (v₁ : { v : Fin n → W₁.1 // LinearIndependent (ZMod 2) v })
      (v₂ : { v : Fin n → W₂.1 // LinearIndependent (ZMod 2) v }),
      (∀ i, (v₁.1 i).1 = (v₂.1 i).1) →
      (⟨W₁, v₁⟩ : Σ W : LagrangianSubspace n, { v : Fin n → W.1 // LinearIndependent (ZMod 2) v }) =
        ⟨W₂, v₂⟩ := by
    rintro W _ rfl ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hv
    congr 1
    apply Subtype.ext
    funext i
    exact Subtype.ext (hv i)
  have hequiv : IsotropicFrame n n ≃
      Σ W : LagrangianSubspace n, { v : Fin n → W.1 // LinearIndependent (ZMod 2) v } :=
    { toFun := fun u =>
        let W : Submodule (ZMod 2) (PhaseSpace n) := Submodule.span (ZMod 2) (Set.range u.1)
        have hW_dim : Module.finrank (ZMod 2) W = n := by
          rw [finrank_span_eq_card u.2.1, Fintype.card_fin]
        have hW_iso : ∀ x ∈ W, ∀ y ∈ W, sympForm n x y = 0 := by
          intro x hx
          refine Submodule.span_induction
            (p := fun x _ => ∀ y ∈ W, sympForm n x y = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i, rfl⟩ y hy
            refine Submodule.span_induction
              (p := fun y _ => sympForm n (u.1 i) y = 0) ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩; exact u.2.2 i j
            · simp
            · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
            · intro c a _ ha; rw [map_smul, ha, smul_zero]
          · intro _ _; simp
          · intro a b _ _ ha hb y hy
            rw [map_add, LinearMap.add_apply, ha y hy, hb y hy, add_zero]
          · intro c a _ ha y hy
            rw [map_smul, LinearMap.smul_apply, ha y hy, smul_zero]
        ⟨⟨W, hW_dim, hW_iso⟩,
         ⟨fun i => ⟨u.1 i, Submodule.subset_span ⟨i, rfl⟩⟩, by
           rw [linearIndependent_iff']
           intro s g hsum
           apply linearIndependent_iff'.mp u.2.1 s g
           have := congrArg Subtype.val hsum
           simpa using this⟩⟩
      invFun := fun ⟨W, v⟩ =>
        ⟨fun i => (v.1 i).1,
         by
           rw [linearIndependent_iff']
           intro s g hsum
           apply linearIndependent_iff'.mp v.2 s g
           apply Subtype.ext
           simpa using hsum,
         fun i j => W.2.2 (v.1 i).1 (v.1 i).2 (v.1 j).1 (v.1 j).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨W, hdim, hiso⟩, ⟨v, hv⟩⟩
        have hspan : Submodule.span (ZMod 2) (Set.range fun i => (v i).1) = W := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (v i).2
          · have hli : LinearIndependent (ZMod 2) (fun i => (v i).1) := by
              rw [linearIndependent_iff']
              intro s g hsum
              apply linearIndependent_iff'.mp hv s g
              apply Subtype.ext; simpa using hsum
            rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
        exact hsigma_ext (Subtype.ext hspan) _ _ (fun _ => rfl) }
  have hdouble : Fintype.card (IsotropicFrame n n) =
      ∑ W : LagrangianSubspace n,
        Fintype.card { v : Fin n → W.1 // LinearIndependent (ZMod 2) v } := by
    rw [Fintype.card_congr hequiv, Fintype.card_sigma]
  have hL : Fintype.card (IsotropicFrame n n) =
      ∏ j ∈ Finset.range n, (2 ^ (2 * n - j) - 2 ^ j) := by
    rw [← Nat.card_eq_fintype_card]; exact card_isotropicFrame n n le_rfl
  have hR (W : LagrangianSubspace n) :
      Fintype.card { v : Fin n → W.1 // LinearIndependent (ZMod 2) v } =
        ∏ j ∈ Finset.range n, (2 ^ n - 2 ^ j) := by
    rw [← Nat.card_eq_fintype_card]; exact card_orderedBasis_zmod2 W.1 W.2.1 n le_rfl
  rw [hL] at hdouble
  simp_rw [hR] at hdouble
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdouble
  have hprod_eq : ∏ j ∈ Finset.range n, (2 ^ (2 * n - j) - 2 ^ j) =
      (∏ j ∈ Finset.range n, (2 ^ n - 2 ^ j)) * ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) := by
    have hreidx : ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) =
        ∏ j ∈ Finset.range n, (2 ^ (n - j) + 1) := by
      refine Finset.prod_bij (fun k _ => n - k)
        (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ h => by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj => by
          rw [Finset.mem_range] at hj
          exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk => by rw [Finset.mem_Icc] at hk; congr 2; omega)
    rw [hreidx, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hle : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (le_of_lt hj)
    have hle2 : 2 ^ j ≤ 2 ^ (2 * n - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 * n - j) = 2 ^ n * 2 ^ (n - j) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ j * 2 ^ (n - j) = 2 ^ n := by
      rw [← pow_add]; congr 1; omega
    have h2Z : (2 : ℤ) ^ (2 * n - j) = (2 : ℤ) ^ n * (2 : ℤ) ^ (n - j) := by exact_mod_cast h2
    have h3Z : (2 : ℤ) ^ j * (2 : ℤ) ^ (n - j) = (2 : ℤ) ^ n := by exact_mod_cast h3
    zify [hle, hle2]
    rw [h2Z]
    linarith [mul_sub ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ((2 : ℤ) ^ (n - j)) (-1)]
  have hnz : ∏ j ∈ Finset.range n, (2 ^ n - 2 ^ j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hlt : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hj
    omega
  rw [hprod_eq, mul_comm (Fintype.card (LagrangianSubspace n))] at hdouble
  rw [Nat.card_eq_fintype_card]
  exact (mul_left_cancel₀ hnz hdouble).symm

/-- Map a signed Pauli to its phase-space vector `(x, z) ∈ PhaseSpace n`. -/
def pauliToPhase {n : ℕ} (P : SignedPauli n) : PhaseSpace n :=
  (fun i => boolToZMod2 (P.x i), fun i => boolToZMod2 (P.z i))

/-- Map a phase-space vector back to the unsigned Pauli `⟨false, x, z⟩`. -/
def phaseToPauli {n : ℕ} (u : PhaseSpace n) : SignedPauli n :=
  ⟨false, fun i => zmod2ToBool (u.1 i), fun i => zmod2ToBool (u.2 i)⟩

theorem pauliToPhase_phaseToPauli {n : ℕ} (u : PhaseSpace n) :
    pauliToPhase (phaseToPauli u) = u := by
  ext i <;> exact boolToZMod2_zmod2ToBool _

/-- Project a stabilizer group `S` to its Lagrangian subspace of `PhaseSpace n`. -/
noncomputable def toLagrangian {n : ℕ} (S : StabilizerGroup n) : LagrangianSubspace n := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcomm_symp : ∀ P ∈ S.elems, ∀ Q ∈ S.elems,
      sympForm n (pauliToPhase P) (pauliToPhase Q) = 0 := by
    intro P hP Q hQ
    have hc := (SignedPauli.commute_iff_symplectic P Q).mp (S.commute P hP Q hQ)
    have hsym : sympForm n (pauliToPhase P) (pauliToPhase Q) =
        boolToZMod2 (P.x ⬝ᵥ Q.z + P.z ⬝ᵥ Q.x) := by
      rw [boolToZMod2_add, boolToZMod2_dotProduct, boolToZMod2_dotProduct, ← Finset.sum_add_distrib]
      rfl
    rw [hsym, hc]; rfl
  let Wset : Set (PhaseSpace n) := pauliToPhase '' (S.elems : Set (SignedPauli n))
  have hzero : (0 : PhaseSpace n) ∈ Wset :=
    ⟨SignedPauli.one n, S.one_mem, by ext i <;> rfl⟩
  have hadd : ∀ {u v}, u ∈ Wset → v ∈ Wset → u + v ∈ Wset := by
    rintro u v ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    obtain ⟨R, hR, hRmat⟩ := S.mul_mem P hP Q hQ
    obtain ⟨R', hRx, hRz, hR'mat⟩ := SignedPauli.exists_mul_of_commute (S.commute P hP Q hQ)
    have hRR' : R = R' := SignedPauli.toMatrix_injective (hRmat.trans hR'mat.symm)
    refine ⟨R, hR, ?_⟩
    rw [hRR']
    ext i
    · simp [pauliToPhase, hRx, boolToZMod2_add]
    · simp [pauliToPhase, hRz, boolToZMod2_add]
  let W : Submodule (ZMod 2) (PhaseSpace n) :=
    { carrier := Wset
      zero_mem' := hzero
      add_mem' := hadd
      smul_mem' := fun c x hx => by
        fin_cases c
        · change (0 : ZMod 2) • x ∈ Wset; rw [zero_smul]; exact hzero
        · change (1 : ZMod 2) • x ∈ Wset; rw [one_smul]; exact hx }
  have hinj : Set.InjOn pauliToPhase (S.elems : Set (SignedPauli n)) := by
    intro P hP Q hQ heq
    have hx : P.x = Q.x := by
      funext i
      have h1 := congrFun (congrArg Prod.fst heq) i
      simpa [pauliToPhase, zmod2ToBool_boolToZMod2] using congrArg zmod2ToBool h1
    have hz : P.z = Q.z := by
      funext i
      have h1 := congrFun (congrArg Prod.snd heq) i
      simpa [pauliToPhase, zmod2ToBool_boolToZMod2] using congrArg zmod2ToBool h1
    cases hs1 : P.sign <;> cases hs2 : Q.sign
    · exact SignedPauli.ext (hs1.trans hs2.symm) hx hz
    · exfalso
      have hQneg : P.neg = Q := SignedPauli.ext (by simp [SignedPauli.neg_sign, hs1, hs2]) hx hz
      exact S.neg_notMem hP (hQneg ▸ hQ)
    · exfalso
      have hQneg : P.neg = Q := SignedPauli.ext (by simp [SignedPauli.neg_sign, hs1, hs2]) hx hz
      exact S.neg_notMem hP (hQneg ▸ hQ)
    · exact SignedPauli.ext (hs1.trans hs2.symm) hx hz
  have hcardW : Nat.card W = 2 ^ n := by
    have hfs : (S.elems.image pauliToPhase).card = 2 ^ n := by
      rw [Finset.card_image_of_injOn hinj, S.card_eq]
    have e : W ≃ { u : PhaseSpace n // u ∈ S.elems.image pauliToPhase } :=
      { toFun := fun ⟨u, hu⟩ => ⟨u, by
          obtain ⟨P, hP, rfl⟩ := hu
          exact Finset.mem_image_of_mem _ hP⟩
        invFun := fun ⟨u, hu⟩ => ⟨u, by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨P, hP, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe, hfs]
  have hdim : Module.finrank (ZMod 2) W = n := by
    have hpow := card_submodule_zmod2 W
    rw [hcardW] at hpow
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow.symm)
  refine ⟨W, hdim, ?_⟩
  rintro u ⟨P, hP, rfl⟩ v ⟨Q, hQ, rfl⟩
  exact hcomm_symp P hP Q hQ

/-- Commuting signed Pauli multiplication on `SignedPauli n`: for commuting `P, Q`, returns the
unique `R` with `R.toMatrix = P.toMatrix * Q.toMatrix`. -/
private noncomputable def commMul {n : ℕ} (P Q : SignedPauli n) : SignedPauli n :=
  if h : P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix then
    (SignedPauli.exists_mul_of_commute h).choose
  else SignedPauli.one n

private theorem commMul_toMatrix {n : ℕ} {P Q : SignedPauli n}
    (h : P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix) :
    (commMul P Q).toMatrix = P.toMatrix * Q.toMatrix := by
  simp only [commMul, dite_eq_left h]
  exact (SignedPauli.exists_mul_of_commute h).choose_spec.2.2

/-- Fold commuting Pauli multiplication over a list of generator indices. -/
private noncomputable def foldGen {n : ℕ} (gen : Fin n → SignedPauli n) :
    List (Fin n) → SignedPauli n
  | [] => SignedPauli.one n
  | i :: l => commMul (gen i) (foldGen gen l)

/-- Generator Pauli for index `i` of a basis `b` of a Lagrangian subspace `W` with sign `s i`. -/
private noncomputable def basisGen {n : ℕ} {W : LagrangianSubspace n}
    (b : Module.Basis (Fin n) (ZMod 2) W.1) (s : Fin n → Bool) (i : Fin n) : SignedPauli n :=
  ⟨s i, fun j => zmod2ToBool ((b i).1.1 j), fun j => zmod2ToBool ((b i).1.2 j)⟩

private theorem list_sum_mem_submodule {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Submodule R M) : ∀ l : List M, (∀ x ∈ l, x ∈ W) → l.sum ∈ W
  | [], _ => W.zero_mem
  | x :: t, h =>
    W.add_mem (h x (by simp)) (list_sum_mem_submodule W t fun y hy => h y (by simp [hy]))

/-- Explicit element set of the stabilizer group built from basis `b` and signs `s`. -/
private noncomputable def ofLagrangianBasisElems {n : ℕ} {W : LagrangianSubspace n}
    (b : Module.Basis (Fin n) (ZMod 2) W.1) (s : Fin n → Bool) : Finset (SignedPauli n) :=
  Finset.univ.image fun I : Finset (Fin n) => foldGen (basisGen b s) (I.sort (· ≤ ·))

/-- Build the stabilizer group generated by a basis `b : Fin n → W` of a Lagrangian subspace `W`
with generator signs `s : Fin n → Bool`. -/
private noncomputable def ofLagrangianBasis {n : ℕ} (W : LagrangianSubspace n)
    (b : Module.Basis (Fin n) (ZMod 2) W.1) (s : Fin n → Bool) :
    { S : StabilizerGroup n // S.toLagrangian = W ∧ S.elems = ofLagrangianBasisElems b s } := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let gen := basisGen b s
  have hgen_phase (i : Fin n) : pauliToPhase (gen i) = (b i).1 := by
    ext j <;> exact boolToZMod2_zmod2ToBool _
  have hgen_comm (i j : Fin n) : (gen i).toMatrix * (gen j).toMatrix =
      (gen j).toMatrix * (gen i).toMatrix := by
    rw [SignedPauli.commute_iff_symplectic]
    have hsym := W.2.2 (b i).1 (b i).2 (b j).1 (b j).2
    have heq : sympForm n (pauliToPhase (gen i)) (pauliToPhase (gen j)) =
        boolToZMod2 ((gen i).x ⬝ᵥ (gen j).z + (gen i).z ⬝ᵥ (gen j).x) := by
      rw [boolToZMod2_add, boolToZMod2_dotProduct, boolToZMod2_dotProduct, ← Finset.sum_add_distrib]
      rfl
    rw [hgen_phase, hgen_phase, hsym] at heq
    cases hb : ((gen i).x ⬝ᵥ (gen j).z + (gen i).z ⬝ᵥ (gen j).x)
    · rfl
    · rw [hb] at heq; exact absurd heq (by decide)
  have hfold_mat : ∀ l : List (Fin n),
      (foldGen gen l).toMatrix = (l.map fun i => (gen i).toMatrix).prod ∧
      pauliToPhase (foldGen gen l) = (l.map fun i => (b i).1).sum := by
    intro l
    induction l with
    | nil =>
      exact ⟨SignedPauli.toMatrix_one n, by ext j <;> rfl⟩
    | cons i l ih =>
      have hcomm : (gen i).toMatrix * (foldGen gen l).toMatrix =
          (foldGen gen l).toMatrix * (gen i).toMatrix := by
        rw [ih.1]
        clear ih
        induction l with
        | nil => simp
        | cons j t iht =>
          simp only [List.map_cons, List.prod_cons]
          calc (gen i).toMatrix * ((gen j).toMatrix * (t.map fun k => (gen k).toMatrix).prod)
              = ((gen i).toMatrix * (gen j).toMatrix) *
                  (t.map fun k => (gen k).toMatrix).prod := by rw [Matrix.mul_assoc]
            _ = ((gen j).toMatrix * (gen i).toMatrix) *
                  (t.map fun k => (gen k).toMatrix).prod := by rw [hgen_comm i j]
            _ = (gen j).toMatrix *
                  ((gen i).toMatrix * (t.map fun k => (gen k).toMatrix).prod) := by
                  rw [Matrix.mul_assoc]
            _ = (gen j).toMatrix *
                  ((t.map fun k => (gen k).toMatrix).prod * (gen i).toMatrix) := by rw [iht]
            _ = _ := by rw [Matrix.mul_assoc]
      have hcm := commMul_toMatrix hcomm
      have hspec := (SignedPauli.exists_mul_of_commute hcomm).choose_spec
      refine ⟨?_, ?_⟩
      · rw [foldGen, hcm, ih.1]; simp
      · have hfold_eq :
            foldGen gen (i :: l) = (SignedPauli.exists_mul_of_commute hcomm).choose := by
          simp only [foldGen, commMul, dite_eq_left hcomm]
        rw [hfold_eq]
        have hih1 : ∀ j, boolToZMod2 ((foldGen gen l).x j) = (l.map fun i => (b i).1).sum.1 j :=
          fun j => congrFun (congrArg Prod.fst ih.2) j
        have hih2 : ∀ j, boolToZMod2 ((foldGen gen l).z j) = (l.map fun i => (b i).1).sum.2 j :=
          fun j => congrFun (congrArg Prod.snd ih.2) j
        ext j
        · simp [pauliToPhase, hspec.1, boolToZMod2_add, ← hgen_phase i, hih1]
        · simp [pauliToPhase, hspec.2.1, boolToZMod2_add, ← hgen_phase i, hih2]
  have hprod_comm : ∀ l₁ l₂ : List (Fin n),
      (foldGen gen l₁).toMatrix * (foldGen gen l₂).toMatrix =
        (foldGen gen l₂).toMatrix * (foldGen gen l₁).toMatrix := by
    intro l₁ l₂
    rw [SignedPauli.commute_iff_symplectic]
    have h1 : pauliToPhase (foldGen gen l₁) ∈ W.1 := by
      rw [(hfold_mat l₁).2]
      exact list_sum_mem_submodule W.1 _ fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (b i).2
    have h2 : pauliToPhase (foldGen gen l₂) ∈ W.1 := by
      rw [(hfold_mat l₂).2]
      exact list_sum_mem_submodule W.1 _ fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (b i).2
    have hsym := W.2.2 _ h1 _ h2
    have heq : sympForm n (pauliToPhase (foldGen gen l₁)) (pauliToPhase (foldGen gen l₂)) =
        boolToZMod2 ((foldGen gen l₁).x ⬝ᵥ (foldGen gen l₂).z +
          (foldGen gen l₁).z ⬝ᵥ (foldGen gen l₂).x) := by
      rw [boolToZMod2_add, boolToZMod2_dotProduct, boolToZMod2_dotProduct, ← Finset.sum_add_distrib]
      rfl
    rw [hsym] at heq
    cases hb : ((foldGen gen l₁).x ⬝ᵥ (foldGen gen l₂).z +
        (foldGen gen l₁).z ⬝ᵥ (foldGen gen l₂).x)
    · rfl
    · rw [hb] at heq; exact absurd heq (by decide)
  let prodOfSet (I : Finset (Fin n)) : SignedPauli n := foldGen gen (I.sort (· ≤ ·))
  have hprod_append : ∀ l₁ l₂ : List (Fin n),
      (foldGen gen (l₁ ++ l₂)).toMatrix =
        (foldGen gen l₁).toMatrix * (foldGen gen l₂).toMatrix := by
    intro l₁ l₂
    rw [(hfold_mat (l₁ ++ l₂)).1, (hfold_mat l₁).1, (hfold_mat l₂).1, List.map_append,
      List.prod_append]
  have hprod_perm : ∀ {l₁ l₂ : List (Fin n)}, l₁.Perm l₂ →
      (foldGen gen l₁).toMatrix = (foldGen gen l₂).toMatrix := by
    intro l₁ l₂ hperm
    rw [(hfold_mat l₁).1, (hfold_mat l₂).1]
    induction hperm with
    | nil => rfl
    | cons i _ ih => simp [ih]
    | swap i j l =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hgen_comm j i]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hprod_mul : ∀ I J : Finset (Fin n),
      (prodOfSet I).toMatrix * (prodOfSet J).toMatrix =
        (prodOfSet (symmDiff I J)).toMatrix := by
    intro I J
    let A := I \ J
    let B := J \ I
    let K := I ∩ J
    have hI : I = A ∪ K := (Finset.sdiff_union_inter I J).symm
    have hJ : J = K ∪ B := by
      dsimp only [K, B]
      rw [Finset.inter_comm, Finset.union_comm]
      exact (Finset.sdiff_union_inter J I).symm
    have hdisjI : Disjoint A K := Finset.disjoint_sdiff_inter I J
    have hdisjJ : Disjoint K B := (Finset.disjoint_sdiff_inter J I).symm.mono_left
      (by dsimp only [K]; rw [Finset.inter_comm])
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
      (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1
    have hSD : symmDiff I J = A ∪ B := rfl
    have hpermI : (I.sort (· ≤ ·)).Perm (A.sort (· ≤ ·) ++ K.sort (· ≤ ·)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,
          fun x hx y hy hxy => Finset.disjoint_left.mp hdisjI
            ((Finset.mem_sort _).mp hx) (hxy ▸ (Finset.mem_sort _).mp hy)⟩)).mpr fun x => by
        simp [hI, Finset.mem_sort]
    have hpermJ : (J.sort (· ≤ ·)).Perm (K.sort (· ≤ ·) ++ B.sort (· ≤ ·)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,
          fun x hx y hy hxy => Finset.disjoint_left.mp hdisjJ
            ((Finset.mem_sort _).mp hx) (hxy ▸ (Finset.mem_sort _).mp hy)⟩)).mpr fun x => by
        simp [hJ, Finset.mem_sort]
    have hpermAB : ((symmDiff I J).sort (· ≤ ·)).Perm (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,
          fun x hx y hy hxy => Finset.disjoint_left.mp hdisjAB
            ((Finset.mem_sort _).mp hx) (hxy ▸ (Finset.mem_sort _).mp hy)⟩)).mpr fun x => by
        simp [hSD, Finset.mem_sort]
    calc (prodOfSet I).toMatrix * (prodOfSet J).toMatrix
        = (foldGen gen (A.sort (· ≤ ·))).toMatrix * (foldGen gen (K.sort (· ≤ ·))).toMatrix *
            ((foldGen gen (K.sort (· ≤ ·))).toMatrix *
              (foldGen gen (B.sort (· ≤ ·))).toMatrix) := by
          dsimp only [prodOfSet]
          rw [hprod_perm hpermI, hprod_perm hpermJ, hprod_append, hprod_append]
      _ = (foldGen gen (A.sort (· ≤ ·))).toMatrix *
            ((foldGen gen (K.sort (· ≤ ·))).toMatrix *
              (foldGen gen (K.sort (· ≤ ·))).toMatrix) *
            (foldGen gen (B.sort (· ≤ ·))).toMatrix := by simp only [Matrix.mul_assoc]
      _ = (foldGen gen (A.sort (· ≤ ·))).toMatrix *
            (foldGen gen (B.sort (· ≤ ·))).toMatrix := by
          rw [(foldGen gen (K.sort (· ≤ ·))).toMatrix_mul_self, Matrix.mul_one]
      _ = (prodOfSet (symmDiff I J)).toMatrix := by
          dsimp only [prodOfSet]
          rw [hprod_perm hpermAB, hprod_append]
  have hphase_set (I : Finset (Fin n)) :
      pauliToPhase (prodOfSet I) = ∑ i ∈ I, (b i).1 := by
    dsimp only [prodOfSet]
    rw [(hfold_mat _).2]
    have hnodup := Finset.sort_nodup I (· ≤ ·)
    have htoFinset : (I.sort (· ≤ ·)).toFinset = I := by
      ext x; simp
    calc ((I.sort (· ≤ ·)).map fun i => (b i).1).sum
        = ∑ i ∈ (I.sort (· ≤ ·)).toFinset, (b i).1 :=
          list_map_sum_eq_finset_sum _ _ hnodup
      _ = ∑ i ∈ I, (b i).1 := by rw [htoFinset]
  have hphase_inj :
      Function.Injective (fun I : Finset (Fin n) => pauliToPhase (prodOfSet I)) := by
    intro I J hIJ
    dsimp only at hIJ
    rw [hphase_set, hphase_set] at hIJ
    have hsub : ∑ i : Fin n, ((if i ∈ I then (1 : ZMod 2) else 0) +
        (if i ∈ J then (1 : ZMod 2) else 0)) • (b i) = 0 := by
      apply Subtype.ext
      have hchar2 : ∀ x : PhaseSpace n, x + x = 0 := fun x => by
        ext j <;> exact zmod2_add_self _
      have h1 : (∑ i : Fin n, (if i ∈ I then (1 : ZMod 2) else 0) • (b i).1) =
          ∑ i ∈ I, (b i).1 := by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : (∑ i : Fin n, (if i ∈ J then (1 : ZMod 2) else 0) • (b i).1) =
          ∑ i ∈ J, (b i).1 := by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [add_smul, Submodule.coe_add, Submodule.coe_smul, Finset.sum_add_distrib,
        h1, h2, hIJ, hchar2]
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub
    ext i
    have hi := hcoeff i
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all
  have hinj : Function.Injective prodOfSet :=
    Function.Injective.of_comp (f := pauliToPhase) hphase_inj
  have hprod_empty : prodOfSet ∅ = SignedPauli.one n := by
    dsimp only [prodOfSet]
    rw [Finset.sort_empty]
    rfl
  let S : StabilizerGroup n :=
    { elems := ofLagrangianBasisElems b s
      one_mem := Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, hprod_empty⟩
      negOne_notMem := by
        simp only [ofLagrangianBasisElems, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro I hI
        have hph : pauliToPhase (prodOfSet I) = pauliToPhase (prodOfSet ∅) := by
          rw [hprod_empty]
          dsimp only [prodOfSet, gen]
          rw [hI]
          ext j <;> rfl
        have hI0 : I = ∅ := hphase_inj hph
        subst hI0
        have hI1 : prodOfSet ∅ = SignedPauli.negOne n := hI
        rw [hprod_empty] at hI1
        have hs := congrArg SignedPauli.sign hI1
        simp [SignedPauli.one_sign, SignedPauli.negOne_sign] at hs
      commute := by
        intro P hP Q hQ
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hQ
        exact hprod_comm _ _
      mul_mem := by
        intro P hP Q hQ
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hQ
        exact ⟨prodOfSet (symmDiff I J), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
          (hprod_mul I J).symm⟩
      card_eq := by
        rw [ofLagrangianBasisElems, Finset.card_image_of_injective _ hinj, Finset.card_univ,
          Fintype.card_finset, Fintype.card_fin] }
  refine ⟨S, Subtype.ext ?_, rfl⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
    exact (hphase_set I).symm ▸ Submodule.sum_mem _ fun i _ => (b i).2
  · rw [S.toLagrangian.2.1, W.2.1]

/-- **Proposition 4.5 (`prop:num_stabilizer`, Aaronson–Gottesman 2004 Proposition 2)**:
the exact number of `n`-qubit stabilizer states is `2^n · ∏_{k=1}^n (2^k + 1)`. -/
theorem card_stabilizerGroup_eq (n : ℕ) :
    Fintype.card (StabilizerGroup n) = 2 ^ n * ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite (Submodule (ZMod 2) (PhaseSpace n)) :=
    Finite.of_injective (fun W : Submodule (ZMod 2) (PhaseSpace n) => (W : Set (PhaseSpace n)))
      SetLike.coe_injective
  let _ : Fintype (LagrangianSubspace n) := Fintype.ofFinite _
  have hfiber (W : LagrangianSubspace n) :
      Fintype.card { S : StabilizerGroup n // S.toLagrangian = W } = 2 ^ n := by
    let b : Module.Basis (Fin n) (ZMod 2) W.1 := Module.finBasisOfFinrankEq (ZMod 2) W.1 W.2.1
    have hsign_of_S (S : { S : StabilizerGroup n // S.toLagrangian = W }) (i : Fin n) :
        ∃ P ∈ S.1.elems, pauliToPhase P = (b i).1 := by
      have hmem : (b i).1 ∈ S.1.toLagrangian.1 := by rw [S.2]; exact (b i).2
      exact hmem
    let toSign (S : { S : StabilizerGroup n // S.toLagrangian = W }) : Fin n → Bool :=
      fun i => (hsign_of_S S i).choose.sign
    let mapS (s : Fin n → Bool) : { S : StabilizerGroup n // S.toLagrangian = W } :=
      ⟨(ofLagrangianBasis W b s).1, (ofLagrangianBasis W b s).2.1⟩
    have hbij : Function.Bijective mapS := by
      refine ⟨?_, ?_⟩
      · intro s₁ s₂ hEq
        funext i
        have hmem1 : basisGen b s₁ i ∈ (mapS s₁).1.elems := by
          change basisGen b s₁ i ∈ (ofLagrangianBasis W b s₁).1.elems
          rw [(ofLagrangianBasis W b s₁).2.2, ofLagrangianBasisElems]
          refine Finset.mem_image.mpr ⟨{i}, Finset.mem_univ _, ?_⟩
          apply SignedPauli.toMatrix_injective
          simp only [Finset.sort_singleton, foldGen]
          have hcomm : (basisGen b s₁ i).toMatrix * (SignedPauli.one n).toMatrix =
              (SignedPauli.one n).toMatrix * (basisGen b s₁ i).toMatrix := by
            simp [SignedPauli.toMatrix_one]
          rw [commMul_toMatrix hcomm, SignedPauli.toMatrix_one, Matrix.mul_one]
        have hmem2 : basisGen b s₂ i ∈ (mapS s₂).1.elems := by
          change basisGen b s₂ i ∈ (ofLagrangianBasis W b s₂).1.elems
          rw [(ofLagrangianBasis W b s₂).2.2, ofLagrangianBasisElems]
          refine Finset.mem_image.mpr ⟨{i}, Finset.mem_univ _, ?_⟩
          apply SignedPauli.toMatrix_injective
          simp only [Finset.sort_singleton, foldGen]
          have hcomm : (basisGen b s₂ i).toMatrix * (SignedPauli.one n).toMatrix =
              (SignedPauli.one n).toMatrix * (basisGen b s₂ i).toMatrix := by
            simp [SignedPauli.toMatrix_one]
          rw [commMul_toMatrix hcomm, SignedPauli.toMatrix_one, Matrix.mul_one]
        rw [hEq] at hmem1
        by_contra hne
        have hneg : basisGen b s₁ i = (basisGen b s₂ i).neg := by
          ext j
          · cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all [basisGen, SignedPauli.neg_sign]
          · rfl
          · rfl
        exact (mapS s₂).1.neg_notMem hmem2 (hneg ▸ hmem1)
      · intro S
        refine ⟨toSign S, Subtype.ext ?_⟩
        apply StabilizerGroup.ext
        have hsub : (mapS (toSign S)).1.elems ⊆ S.1.elems := by
          change (ofLagrangianBasis W b (toSign S)).1.elems ⊆ S.1.elems
          rw [(ofLagrangianBasis W b (toSign S)).2.2, ofLagrangianBasisElems]
          intro P hP
          obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
          have hgen_mem (i : Fin n) : basisGen b (toSign S) i ∈ S.1.elems := by
            set Q := (hsign_of_S S i).choose
            have hQS : Q ∈ S.1.elems := (hsign_of_S S i).choose_spec.1
            have hQph : pauliToPhase Q = (b i).1 := (hsign_of_S S i).choose_spec.2
            have heq : basisGen b (toSign S) i = Q := by
              ext j
              · rfl
              · rw [basisGen, ← hQph]; exact zmod2ToBool_boolToZMod2 _
              · rw [basisGen, ← hQph]; exact zmod2ToBool_boolToZMod2 _
            exact heq ▸ hQS
          have hfold_mem : ∀ l : List (Fin n),
              foldGen (basisGen b (toSign S)) l ∈ S.1.elems := by
            intro l
            induction l with
            | nil => exact S.1.one_mem
            | cons i t ih =>
              have hcomm := S.1.commute _ (hgen_mem i) _ ih
              obtain ⟨R, hRS, hRmat⟩ := S.1.mul_mem _ (hgen_mem i) _ ih
              have heq : foldGen (basisGen b (toSign S)) (i :: t) = R := by
                apply SignedPauli.toMatrix_injective
                rw [foldGen, commMul_toMatrix hcomm, hRmat]
              exact heq ▸ hRS
          exact hfold_mem _
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [(mapS (toSign S)).1.card_eq, S.1.card_eq])
    calc Fintype.card { S : StabilizerGroup n // S.toLagrangian = W }
        = Fintype.card (Fin n → Bool) := (Fintype.card_of_bijective hbij).symm
      _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  have htotal : Fintype.card (StabilizerGroup n) =
      ∑ W : LagrangianSubspace n,
        Fintype.card { S : StabilizerGroup n // S.toLagrangian = W } := by
    have heq : StabilizerGroup n ≃
        Σ W : LagrangianSubspace n, { S : StabilizerGroup n // S.toLagrangian = W } :=
      { toFun := fun S => ⟨S.toLagrangian, ⟨S, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨W, ⟨S, hSW⟩⟩ => by subst hSW; rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
  rw [htotal]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    ← Nat.card_eq_fintype_card, card_lagrangianSubspace_eq]

/-- Quantitative `2^{Θ(n^2)}` growth bounds from Proposition 4.5:
`2^(n * (n + 3) / 2) ≤ |Stab_n| ≤ 2^(n * (n + 5) / 2)`. -/
theorem card_stabilizerGroup_bounds (n : ℕ) :
    2 ^ (n * (n + 3) / 2) ≤ Fintype.card (StabilizerGroup n) ∧
    Fintype.card (StabilizerGroup n) ≤ 2 ^ (n * (n + 5) / 2) := by
  rw [card_stabilizerGroup_eq]
  have hsum_Icc : ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hsucc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsucc, Finset.sum_insert (by simp), ih]
      have hmul : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + m * (m + 1) := by ring
      omega
  have hlow : 2 ^ (n * (n + 1) / 2) ≤ ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) := by
    calc 2 ^ (n * (n + 1) / 2)
        = 2 ^ (∑ k ∈ Finset.Icc 1 n, k) := by rw [hsum_Icc]
      _ = ∏ k ∈ Finset.Icc 1 n, 2 ^ k := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) :=
          Finset.prod_le_prod (fun k _ => Nat.le_succ _)
  have hhigh : ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) ≤ 2 ^ (n * (n + 1) / 2 + n) := by
    calc ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1)
        ≤ ∏ k ∈ Finset.Icc 1 n, (2 ^ (k + 1)) := by
          refine Finset.prod_le_prod fun k _ => ?_
          rw [pow_succ]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          omega
      _ = 2 ^ (∑ k ∈ Finset.Icc 1 n, (k + 1)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (n * (n + 1) / 2 + n) := by
          rw [Finset.sum_add_distrib, hsum_Icc, Finset.sum_const, Nat.card_Icc]
          simp
  constructor
  · calc 2 ^ (n * (n + 3) / 2)
        = 2 ^ (n + n * (n + 1) / 2) := by
          congr 1
          have : 2 * n + n * (n + 1) = n * (n + 3) := by ring
          omega
      _ = 2 ^ n * 2 ^ (n * (n + 1) / 2) := pow_add 2 _ _
      _ ≤ 2 ^ n * ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1) := Nat.mul_le_mul_left _ hlow
  · calc 2 ^ n * ∏ k ∈ Finset.Icc 1 n, (2 ^ k + 1)
        ≤ 2 ^ n * 2 ^ (n * (n + 1) / 2 + n) := Nat.mul_le_mul_left _ hhigh
      _ = 2 ^ (n + (n * (n + 1) / 2 + n)) := (pow_add 2 _ _).symm
      _ = 2 ^ (n * (n + 5) / 2) := by
          congr 1
          have : 2 * n + (n * (n + 1) + 2 * n) = n * (n + 5) := by ring
          omega

/-! ### Theorem 4.6 & Corollary 4.7 (`cor:stab-maxmixed-sq`) -/

/-- The finite set of p-concepts of all `n`-qubit stabilizer states under Pauli measurements. -/
noncomputable def stabilizerPConcepts (n : ℕ) : Finset (SignedPauli n → ℝ) :=
  Finset.univ.image fun S : StabilizerGroup n => fun P => quantumPConcept S.projector P.toPOVM

theorem stabilizerPConcepts_injective (n : ℕ) :
    Function.Injective (fun S : StabilizerGroup n =>
      fun P : SignedPauli n => quantumPConcept S.projector P.toPOVM) := by
  intro S₁ S₂ h
  apply StabilizerGroup.ext
  ext P
  have hP := congrFun h P
  dsimp only at hP
  have h1 := (S₁.pauli_measure_trace_eq P).1
  have h2 := (S₂.pauli_measure_trace_eq P).1
  have hprob : P.toPOVM.densityProb S₁.projector false =
      P.toPOVM.densityProb S₂.projector false := by
    rw [quantumPConcept_eq, quantumPConcept_eq] at hP
    linarith
  rw [hprob] at h1
  exact h1.symm.trans h2

theorem card_stabilizerPConcepts (n : ℕ) :
    (stabilizerPConcepts n).card = Fintype.card (StabilizerGroup n) := by
  rw [stabilizerPConcepts, Finset.card_image_of_injective _ (stabilizerPConcepts_injective n),
    Finset.card_univ]

/-- **Theorem 4.6 (exact SDA at threshold `1 / 2^n`)**:
`SDA_D(C, 1 / 2^n) = |Stab_n| = 2^n · ∏_{k=1}^n (2^k + 1) = 2^{Θ(n^2)}`. -/
theorem stabilizer_sda_eq (n : ℕ) :
    sda (SignedPauli.uniformPMF n) (stabilizerPConcepts n) (1 / (2 : ℝ) ^ n) =
      Fintype.card (StabilizerGroup n) := by
  apply le_antisymm
  · rw [← card_stabilizerPConcepts]
    exact sda_le_card _ _ _
  · have h := sda_ge_nat_of_pairwise_corr (D := SignedPauli.uniformPMF n)
      (C := stabilizerPConcepts n) (γ := 1 / (2 : ℝ) ^ (n + 1)) (κ := 1 / (2 : ℝ) ^ n)
      (γ' := 1 / (2 : ℝ) ^ (n + 1)) (d := Fintype.card (StabilizerGroup n))
      (fun c hc c' hc' hne => by
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hc'
        have hS : S.projector ≠ S'.projector := fun heq =>
          hne (congrArg (fun T : StabilizerGroup n =>
            fun P : SignedPauli n => quantumPConcept T.projector P.toPOVM)
            (projector_injective heq))
        exact stabilizer_abs_corr_le hS)
      (fun c hc => by
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
        exact (stabilizer_self_corr S).le)
      (by
        rw [pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]
        linarith)
      (by positivity)
      (by rw [card_stabilizerPConcepts])
      (by
        rw [card_stabilizerPConcepts]
        have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hsub : (1 : ℝ) / (2 : ℝ) ^ n - 1 / (2 : ℝ) ^ (n + 1) = 1 / (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; field_simp [h2ne]; ring
        rw [hsub, mul_div_cancel_right₀ _ (by positivity)])
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hadd : (1 : ℝ) / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (n + 1) = 1 / (2 : ℝ) ^ n := by
      rw [pow_succ]; field_simp [h2ne]; ring
    rwa [hadd] at h

/-- SDA bound at threshold `(5 / 8) · 2^{-n}` (strictly below `2^{-n}`), yielding
`|Stab_n| / 4 ≤ SDA_D(C, (5 / 8) · 2^{-n}) ≤ |Stab_n|`. -/
theorem stabilizer_sda_five_eighths (n : ℕ) :
    Fintype.card (StabilizerGroup n) / 4 ≤
      sda (SignedPauli.uniformPMF n) (stabilizerPConcepts n) ((5 / 8 : ℝ) / (2 : ℝ) ^ n) := by
  have h := sda_ge_nat_of_pairwise_corr (D := SignedPauli.uniformPMF n)
    (C := stabilizerPConcepts n) (γ := 1 / (2 : ℝ) ^ (n + 1)) (κ := 1 / (2 : ℝ) ^ n)
    (γ' := (1 / 8 : ℝ) / (2 : ℝ) ^ n) (d := Fintype.card (StabilizerGroup n) / 4)
    (fun c hc c' hc' hne => by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hc'
      have hS : S.projector ≠ S'.projector := fun heq =>
        hne (congrArg (fun T : StabilizerGroup n =>
          fun P : SignedPauli n => quantumPConcept T.projector P.toPOVM)
          (projector_injective heq))
      exact stabilizer_abs_corr_le hS)
    (fun c hc => by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
      exact (stabilizer_self_corr S).le)
    (by
      rw [pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_lt_div_iff₀ (by positivity) hpos]
      linarith)
    (by positivity)
    (by rw [card_stabilizerPConcepts]; exact Nat.div_le_self _ _)
    (by
      rw [card_stabilizerPConcepts]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hratio : ((Fintype.card (StabilizerGroup n) : ℝ) * ((1 / 8 : ℝ) / (2 : ℝ) ^ n)) /
          (1 / (2 : ℝ) ^ n - 1 / (2 : ℝ) ^ (n + 1)) =
          (Fintype.card (StabilizerGroup n) : ℝ) / 4 := by
        rw [pow_succ]
        field_simp [h2ne]
        ring
      rw [hratio]
      have hdiv : ((Fintype.card (StabilizerGroup n) / 4 : ℕ) : ℝ) * 4 ≤
          (Fintype.card (StabilizerGroup n) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (Fintype.card (StabilizerGroup n)) 4
      linarith)
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hadd : (1 : ℝ) / (2 : ℝ) ^ (n + 1) + (1 / 8 : ℝ) / (2 : ℝ) ^ n =
      (5 / 8 : ℝ) / (2 : ℝ) ^ n := by
    rw [pow_succ]; field_simp [h2ne]; ring
  rwa [hadd] at h

/-- **Corollary 4.7 (`cor:stab-maxmixed-sq`)**:
any stateless SQ algorithm learning all `n`-qubit stabilizer states under uniform Pauli
measurements with tolerance `τ ≥ √(5 / 8) · 2^{-n / 2}` (so `τ = 2^{-O(n)}`) up to squared loss
`ε ≤ (1 / 4) · 2^{-n}` (so `ε = 2^{-O(n)}`) requires at least
`|Stab_n| / 4 ≥ 2^{n(n + 3)/2} / 4 = 2^{Ω(n^2)}` queries. -/
theorem stabilizer_uniformPauli_sq_lower_bound (n : ℕ)
    {A : SQAlgorithm (SignedPauli n) (QuantumState n)}
    {q : ℕ} (hq : A.IsQueryBounded q) {τ ε : ℝ}
    (hτ : Real.sqrt ((5 / 8 : ℝ) / (2 : ℝ) ^ n) ≤ τ)
    (hε : ε ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ n)
    (hA : QuantumSQLearnsStateless SignedPauli.toPOVM A (SignedPauli.uniformPMF n)
      (Set.range StabilizerGroup.toState) τ ε) :
    2 ^ (n * (n + 3) / 2) / 4 ≤ q := by
  set τ₀ : ℝ := Real.sqrt ((5 / 8 : ℝ) / (2 : ℝ) ^ n)
  have hτ₀_nonneg : 0 ≤ τ₀ := Real.sqrt_nonneg _
  have hτ₀_sq : τ₀ ^ 2 = (5 / 8 : ℝ) / (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  have hC_sub : (stabilizerPConcepts n : Set (SignedPauli n → ℝ)) ⊆
      (fun ρ : QuantumState n => fun P => quantumPConcept ρ.val P.toPOVM) ''
        Set.range StabilizerGroup.toState := by
    intro c hc
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨S.toState, ⟨S, rfl⟩, by simp only [toState_val]⟩
  have hA' : PConceptSQLearnsStateless A (fun σ P => quantumPConcept σ.val P.toPOVM)
      (SignedPauli.uniformPMF n) (stabilizerPConcepts n : Set (SignedPauli n → ℝ)) τ₀ ε :=
    hA.mono hC_sub hτ le_rfl
  have hC_ne : (stabilizerPConcepts n).Nonempty :=
    ⟨fun P => quantumPConcept (allZero n).projector P.toPOVM,
     Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hgap : ε + τ₀ ^ 2 < 1 / (2 : ℝ) ^ n := by
    rw [hτ₀_sq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have : (1 / 4 : ℝ) / (2 : ℝ) ^ n + (5 / 8 : ℝ) / (2 : ℝ) ^ n = (7 / 8 : ℝ) / (2 : ℝ) ^ n := by
      ring
    have hlt : (7 / 8 : ℝ) / (2 : ℝ) ^ n < 1 / (2 : ℝ) ^ n := by
      rw [div_lt_div_iff₀ hpos hpos]; linarith
    linarith
  have hlb := sq_lower_bound hC_ne hq hτ₀_nonneg
    (fun c hc => by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
      exact (stabilizer_self_corr S).ge)
    hgap hA'
  rw [hτ₀_sq] at hlb
  calc 2 ^ (n * (n + 3) / 2) / 4
      ≤ Fintype.card (StabilizerGroup n) / 4 :=
        Nat.div_le_div_right (card_stabilizerGroup_bounds n).1
    _ ≤ sda (SignedPauli.uniformPMF n) (stabilizerPConcepts n) ((5 / 8 : ℝ) / (2 : ℝ) ^ n) :=
        stabilizer_sda_five_eighths n
    _ ≤ q := hlb

end StabilizerGroup

end Papers.arxiv_2102_05174
