module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary
public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Papers.arxiv_2111_12900.Defs

import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Data.Finset.Prod

/-!
# Quantum Query Subroutines, Adversary Method, and Structural Combinators

This module formalizes Section 2.2 of Xiaowei Huang, Jingquan Luo, and Lvzhou Li,
*"Quantum Speedup and Limitations on Matroid Property Problems"* (`arXiv:2111.12900`), together with
core oracle and state combinators in the `Cslib.Quantum.run` query model:

- **Theorem 1 (``)**: `grover_subset_search` lifts
  `Cslib.Quantum.orSearch` to search an arbitrary subset `S : Finset (Fin N)` in `O(√|S|)`
  quantum queries with error at most `1/3` (and zero error when no solution exists in `S`).
- **Theorem 2 (``)**: `ambainis_quantum_adversary_method`
  and `ambainis_one_vs_many` instantiate `Cslib.Quantum.one_sub_mul_sqrt_le_two_mul_mul_sqrt` for
  arbitrary-codomain functions computed with bounded error `ε ≤ 1/2`.
- **Oracle and structural combinators**:
  - `negPhaseCtrl` and `negOracleAlg` simulate the negated oracle `fun i => !(x i)`.
  - `embedState`, `embedIso`, and `embedAlg` lift an `M`-bit query algorithm along an injection
    `e : Fin M ↪ Fin N`.
  - `parkAny` pads any `T`-query algorithm to any budget `T' ≥ T` without control-bit assumptions.
  - `unitaryMapUnit` constructs a linear isometry mapping any unit vector `u` to any unit vector
    `v`.
  - `liftWorkState`, `liftWorkIso`, and `liftWorkAlg` lift workspace `W₁` into `W₂` along
    `W₁ ↪ W₂`.
-/

public section

namespace Papers.arxiv_2111_12900

open Finset Cslib.Quantum

/-! ### Section 2.2.3: Ambainis's Quantum Adversary Method (Theorem 2) -/

section AdversaryMethod

/-- **Theorem 2 (Ambainis's quantum adversary method)**
(`main.tex`, Section 2.2.3, ``):
for any function `f : Cslib.BitString N → β`, input sets `X, Y` with `f x ≠ f y` for all
`x ∈ X, y ∈ Y`, and a nonempty relation `R ⊆ X ×ˢ Y` satisfying conditions (1)–(4) with parameters
`m, m', l, l'`, any `T`-query quantum algorithm computing `f` on `X ∪ Y` with error at most
`ε ≤ 1/2` satisfies `(1 - 2√(ε(1-ε))) √(m m') ≤ 2 T √(l l')`. -/
theorem ambainis_quantum_adversary_method {N : ℕ} {W β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → State N W →ₗᵢ[ℂ] State N W} {ψ₀ : State N W} {T : ℕ}
    {out : Fin N × Bool × W → β} {f : Cslib.BitString N → β} {ε : ℝ}
    {X Y : Finset (Cslib.BitString N)} {R : Finset (Cslib.BitString N × Cslib.BitString N)}
    (hR_sub : ∀ p ∈ R, p.1 ∈ X ∧ p.2 ∈ Y) (hR_ne : R.Nonempty)
    (hf : ∀ x ∈ X, ∀ y ∈ Y, f x ≠ f y)
    (hcomp : ComputesWithError U ψ₀ T out (fun x => x ∈ X ∨ x ∈ Y) id f ε)
    (hε : 2 * ε ≤ 1)
    {m m' l l' : ℕ}
    (hm : ∀ x ∈ X, m ≤ #{y ∈ Y | (x, y) ∈ R})
    (hm' : ∀ y ∈ Y, m' ≤ #{x ∈ X | (x, y) ∈ R})
    (hl : ∀ x ∈ X, ∀ i : Fin N, #{y ∈ Y | (x, y) ∈ R ∧ x i ≠ y i} ≤ l)
    (hl' : ∀ y ∈ Y, ∀ i : Fin N, #{x ∈ X | (x, y) ∈ R ∧ x i ≠ y i} ≤ l') :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (m * m') ≤
      2 * T * Real.sqrt (l * l') := by
  classical
  obtain ⟨hψ₀, hacc⟩ := computesWithError_iff.mp hcomp
  have hδ : ∀ p ∈ R,
      ‖inner ℂ (run U ψ₀ p.1 T) (run U ψ₀ p.2 T)‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
    intro p hp
    obtain ⟨hpX, hpY⟩ := hR_sub p hp
    set S₁ := Finset.univ.filter fun q : Fin N × Bool × W => out q = f p.1
    set S₂ := Finset.univ.filter fun q : Fin N × Bool × W => out q = f p.2
    have h1 : 1 - ε ≤ measureProb (run U ψ₀ p.1 T) S₁ := hacc p.1 (Or.inl hpX)
    have h2' : 1 - ε ≤ measureProb (run U ψ₀ p.2 T) S₂ := hacc p.2 (Or.inr hpY)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hf p.1 hpX p.2 hpY ((mem_filter.mp hq1).2.symm.trans (mem_filter.mp hq2).2)
    have hsub : S₁ ⊆ S₂ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    have h2 : measureProb (run U ψ₀ p.2 T) S₁ ≤ ε := by
      have hle := measureProb_mono (run U ψ₀ p.2 T) hsub
      rw [measureProb_compl, norm_run, hψ₀, one_pow] at hle
      linarith
    exact norm_inner_le_two_mul_sqrt_of_measureProb
      (by rw [norm_run, hψ₀]) (by rw [norm_run, hψ₀]) h1 h2 hε
  have hmR : ∀ p ∈ R, m ≤ #{q ∈ R | q.1 = p.1} := by
    intro p hp
    refine (hm p.1 (hR_sub p hp).1).trans ?_
    refine Finset.card_le_card_of_injOn (fun y => (p.1, y)) ?_ ?_
    · intro y hy
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
    · intro _ _ _ _ h
      exact (Prod.mk.inj h).2
  have hm'R : ∀ p ∈ R, m' ≤ #{q ∈ R | q.2 = p.2} := by
    intro p hp
    refine (hm' p.2 (hR_sub p hp).2).trans ?_
    refine Finset.card_le_card_of_injOn (fun x => (x, p.2)) ?_ ?_
    · intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
    · intro _ _ _ _ h
      exact (Prod.mk.inj h).1
  have hlR : ∀ p ∈ R, ∀ i : Fin N, #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} ≤ l := by
    intro p hp i
    refine le_trans ?_ (hl p.1 (hR_sub p hp).1 i)
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro q hq
      obtain ⟨hqR, hqi, hq1⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(hR_sub q hqR).2, by rwa [← hq1], by rwa [← hq1]⟩)
    · intro q₁ hq₁ q₂ hq₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2.2
      exact Prod.ext (h1.trans h2.symm) h
  have hl'R : ∀ p ∈ R, ∀ i : Fin N, #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ l' := by
    intro p hp i
    refine le_trans ?_ (hl' p.2 (hR_sub p hp).2 i)
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro q hq
      obtain ⟨hqR, hqi, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(hR_sub q hqR).1, by rwa [← hq2], by rwa [← hq2]⟩)
    · intro q₁ hq₁ q₂ hq₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2.2
      exact Prod.ext h (h1.trans h2.symm)
  have hmain := one_sub_mul_sqrt_le_two_mul_mul_sqrt U hψ₀ T hR_ne hδ hmR hm'R
    (L := l * l') fun p hp i _ => Nat.mul_le_mul (hlR p hp i) (hl'R p hp i)
  simpa only [Nat.cast_mul] using hmain

/-- One-versus-many specialization of Ambainis's quantum adversary method for encoded inputs
`enc : α → Cslib.BitString N`: if `x₀` satisfies `dom` and `Y` is a nonempty finset of inputs
satisfying `dom` whose `f`-values all differ from `f x₀`, `enc` is injective on `Y`, and at every
bit coordinate `i` at most `l` elements `y ∈ Y` satisfy `enc x₀ i ≠ enc y i`, then
`(1 - 2√(ε(1-ε))) √|Y| ≤ 2 T √l`. -/
theorem ambainis_one_vs_many {N : ℕ} {W α β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → State N W →ₗᵢ[ℂ] State N W} {ψ₀ : State N W} {T : ℕ}
    {out : Fin N × Bool × W → β} {dom : α → Prop} {enc : α → Cslib.BitString N}
    {f : α → β} {ε : ℝ}
    (hcomp : ComputesWithError U ψ₀ T out dom enc f ε) (hε : 2 * ε ≤ 1)
    (x₀ : α) (hx₀ : dom x₀) (Y : Finset α) (hY_ne : Y.Nonempty)
    (hY_dom : ∀ y ∈ Y, dom y) (hY_sep : ∀ y ∈ Y, f x₀ ≠ f y)
    (hY_inj : Set.InjOn enc (Y : Set α))
    {l : ℕ} (hl : ∀ i : Fin N, #{y ∈ Y | enc x₀ i ≠ enc y i} ≤ l) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt Y.card ≤ 2 * T * Real.sqrt l := by
  classical
  rcases hε.eq_or_lt with hεeq | hεlt
  · have hhalf : ε = 1 / 2 := by linarith
    have hsq : ε * (1 - ε) = (1 / 2 : ℝ) ^ 2 := by rw [hhalf]; norm_num
    have hzero : 1 - 2 * Real.sqrt (ε * (1 - ε)) = 0 := by
      rw [hsq, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hzero, zero_mul]
    positivity
  obtain ⟨hψ₀, hacc⟩ := computesWithError_iff.mp hcomp
  set X' : Finset (Cslib.BitString N) := {enc x₀}
  set Y' : Finset (Cslib.BitString N) := Y.image enc
  set R : Finset (Cslib.BitString N × Cslib.BitString N) := X' ×ˢ Y'
  have hY'_card : Y'.card = Y.card := Finset.card_image_of_injOn hY_inj
  have hY'_ne : Y'.Nonempty := hY_ne.image enc
  have hR_ne : R.Nonempty := (Finset.singleton_nonempty (enc x₀)).product hY'_ne
  have hnotmem : enc x₀ ∉ Y' := by
    intro hmem
    obtain ⟨y, hy, heq⟩ := mem_image.mp hmem
    have h1 := hacc x₀ hx₀
    have h2 := hacc y (hY_dom y hy)
    rw [heq] at h2
    set S₁ := Finset.univ.filter fun q : Fin N × Bool × W => out q = f x₀
    set S₂ := Finset.univ.filter fun q : Fin N × Bool × W => out q = f y
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hY_sep y hy ((mem_filter.mp hq1).2.symm.trans (mem_filter.mp hq2).2)
    have hsub : S₁ ⊆ S₂ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    have hle := measureProb_mono (run U ψ₀ (enc x₀) T) hsub
    rw [measureProb_compl, norm_run, hψ₀, one_pow] at hle
    linarith
  let g : Cslib.BitString N → β := fun s =>
    if h : ∃ y ∈ Y, enc y = s then f h.choose else f x₀
  have hg_x₀ : g (enc x₀) = f x₀ := by
    have hno : ¬ ∃ y ∈ Y, enc y = enc x₀ := fun ⟨y, hy, he⟩ =>
      hnotmem (mem_image.mpr ⟨y, hy, he⟩)
    simp [g, hno]
  have hg_y : ∀ y ∈ Y, g (enc y) = f y := by
    intro y hy
    have hex : ∃ y' ∈ Y, enc y' = enc y := ⟨y, hy, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    rw [hY_inj hspec.1 hy hspec.2]
  have hf' : ∀ x ∈ X', ∀ y ∈ Y', g x ≠ g y := by
    intro x hx y hy
    rw [mem_singleton] at hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [hx, hg_x₀, hg_y a ha]
    exact hY_sep a ha
  have hcomp' : ComputesWithError U ψ₀ T out (fun s => s ∈ X' ∨ s ∈ Y') id g ε := by
    rw [computesWithError_iff]
    refine ⟨hψ₀, ?_⟩
    rintro s (hs | hs)
    · rw [mem_singleton] at hs
      subst hs
      simpa only [id_eq, hg_x₀] using hacc x₀ hx₀
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      simpa only [id_eq, hg_y a ha] using hacc a (hY_dom a ha)
  have hm : ∀ x ∈ X', Y.card ≤ #{y ∈ Y' | (x, y) ∈ R} := by
    intro x hx
    rw [mem_singleton] at hx
    subst hx
    have hfilt : (Y'.filter fun y => (enc x₀, y) ∈ R) = Y' := by
      ext y; simp [R, X']
    rw [hfilt, hY'_card]
  have hm' : ∀ y ∈ Y', 1 ≤ #{x ∈ X' | (x, y) ∈ R} := by
    intro y hy
    have hfilt : (X'.filter fun x => (x, y) ∈ R) = X' := by
      ext x; simp [R, X', hy, eq_comm]
    rw [hfilt]
    simp [X']
  have hl_bound : ∀ x ∈ X', ∀ i : Fin N, #{y ∈ Y' | (x, y) ∈ R ∧ x i ≠ y i} ≤ l := by
    intro x hx i
    rw [mem_singleton] at hx
    subst hx
    refine le_trans ?_ (hl i)
    have hsub : (Y'.filter fun y => (enc x₀, y) ∈ R ∧ enc x₀ i ≠ y i) ⊆
        (Y.filter fun y => enc x₀ i ≠ enc y i).image enc := by
      intro s hs
      simp only [mem_filter, mem_image] at hs ⊢
      obtain ⟨hsY', _, hne⟩ := hs
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hsY'
      exact ⟨y, ⟨hy, hne⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hl'_bound : ∀ y ∈ Y', ∀ i : Fin N, #{x ∈ X' | (x, y) ∈ R ∧ x i ≠ y i} ≤ 1 := by
    intro y _ i
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [X'])
  have hres := ambainis_quantum_adversary_method (X := X') (Y := Y') (R := R)
    (fun p hp => by simpa [R] using hp) hR_ne hf' hcomp' hεlt.le hm hm' hl_bound hl'_bound
  simpa only [Nat.cast_one, mul_one] using hres

end AdversaryMethod

/-! ### Negated Oracle and Subspace Embedding Combinators -/

section OracleCombinators

variable {N M : ℕ} {W : Type*} [Fintype W]

/-- Phase gate multiplying states with control bit `true` by `-1`:
`negPhaseCtrl |i, b, w⟩ = (-1)^b |i, b, w⟩`. -/
noncomputable def negPhaseCtrl : State N W →ₗᵢ[ℂ] State N W where
  toFun ψ := WithLp.toLp 2 fun p => (if p.2.1 then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    have h : ‖(WithLp.toLp 2 fun p =>
        (if p.2.1 then (-1 : ℂ) else 1) * ψ.ofLp p : State N W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => ?_
      simp only [norm_mul]
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Coordinate formula for `negPhaseCtrl`. -/
@[simp] theorem negPhaseCtrl_apply (ψ : State N W) (p : Fin N × Bool × W) :
    (negPhaseCtrl ψ).ofLp p = (if p.2.1 then (-1 : ℂ) else 1) * ψ.ofLp p := by
  rfl

/-- Applying `negPhaseCtrl` after `phaseOracle x` equals `phaseOracle (fun i => !(x i))`. -/
theorem negPhaseCtrl_phaseOracle (x : Fin N → Bool) (ψ : State N W) :
    negPhaseCtrl (phaseOracle x ψ) = phaseOracle (fun i => !(x i)) ψ := by
  ext ⟨i, b, w⟩
  simp only [negPhaseCtrl_apply, phaseOracle_apply]
  cases b <;> cases x i <;> simp

/-- Algorithm simulating `U` on the bit-complemented oracle `fun i => !(x i)`. -/
noncomputable def negOracleAlg (U : ℕ → State N W →ₗᵢ[ℂ] State N W) :
    ℕ → State N W →ₗᵢ[ℂ] State N W
  | 0 => U 0
  | t + 1 => (U (t + 1)).comp negPhaseCtrl

/-- Running `negOracleAlg U` on `x` yields the exact same state as running `U` on `!x`. -/
theorem run_negOracleAlg (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (x : Fin N → Bool) (t : ℕ) :
    run (negOracleAlg U) ψ₀ x t = run U ψ₀ (fun i => !(x i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, negOracleAlg, LinearIsometry.coe_comp, Function.comp_apply, ih,
      negPhaseCtrl_phaseOracle]

/-- Restrict a state on `Fin N` to the coordinates in the image of `e : Fin M ↪ Fin N`. -/
noncomputable def restrictState (e : Fin M ↪ Fin N) (ψ : State N W) : State M W :=
  WithLp.toLp 2 fun (j, b, w) => ψ.ofLp (e j, b, w)

/-- Embed a state on `Fin M` into `Fin N` along an injection `e : Fin M ↪ Fin N`, placing `0`
outside `Set.range e`. -/
noncomputable def embedState (e : Fin M ↪ Fin N) : State M W →ₗᵢ[ℂ] State N W where
  toFun φ := WithLp.toLp 2 fun (i, b, w) => by
    classical
    exact if h : ∃ j, e j = i then φ.ofLp (h.choose, b, w) else 0
  map_add' φ₁ φ₂ := by
    classical
    ext ⟨i, b, w⟩
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c φ := by
    classical
    ext ⟨i, b, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' φ := by
    classical
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w) =>
        if h : ∃ j, e j = i then φ.ofLp (h.choose, b, w) else 0 : State N W)‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => ∃ j, e j = i)]
      have hrem : (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ ∃ j, e j = i),
          ∑ b : Bool, ∑ w : W,
            ‖if h : ∃ j, e j = i then φ.ofLp (h.choose, b, w) else 0‖ ^ 2) = 0 :=
        sum_eq_zero fun i hi => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
          have hno : ¬ ∃ j, e j = i := (mem_filter.mp hi).2
          simp [hno]
      rw [hrem, add_zero]
      symm
      refine Finset.sum_bij' (fun j _ => e j)
        (fun i hi => (mem_filter.mp hi).2.choose)
        (fun j _ => mem_filter.mpr ⟨mem_univ _, j, rfl⟩)
        (fun _ _ => mem_univ _)
        (fun j _ => e.injective (show ∃ j', e j' = e j from ⟨j, rfl⟩).choose_spec)
        (fun i hi => (mem_filter.mp hi).2.choose_spec) ?_
      intro j _
      have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte, e.injective hex.choose_spec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Value of `embedState e φ` on an index in the range of `e`. -/
@[simp] theorem embedState_apply_image (e : Fin M ↪ Fin N) (φ : State M W)
    (j : Fin M) (b : Bool) (w : W) :
    (embedState e φ).ofLp (e j, b, w) = φ.ofLp (j, b, w) := by
  classical
  have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
  change (if h : ∃ j', e j' = e j then φ.ofLp (h.choose, b, w) else 0) = φ.ofLp (j, b, w)
  simp only [hex, ↓reduceDIte, e.injective hex.choose_spec]

/-- Value of `embedState e φ` outside the range of `e` is `0`. -/
theorem embedState_apply_not_mem_range (e : Fin M ↪ Fin N) (φ : State M W)
    {i : Fin N} (hi : ∀ j, e j ≠ i) (b : Bool) (w : W) :
    (embedState e φ).ofLp (i, b, w) = 0 := by
  classical
  have hno : ¬ ∃ j, e j = i := fun ⟨j, hj⟩ => hi j hj
  change (if h : ∃ j, e j = i then φ.ofLp (h.choose, b, w) else 0) = 0
  simp [hno]

/-- Restricting an embedded state recovers the original state. -/
@[simp] theorem restrictState_embedState (e : Fin M ↪ Fin N) (φ : State M W) :
    restrictState e (embedState e φ) = φ := by
  ext ⟨j, b, w⟩
  simp [restrictState]

/-- Lift a linear isometry on `State M W` to `State N W` along `e : Fin M ↪ Fin N`, acting as the
identity outside `Set.range e`. -/
noncomputable def embedIso (e : Fin M ↪ Fin N) (V : State M W →ₗᵢ[ℂ] State M W) :
    State N W →ₗᵢ[ℂ] State N W where
  toFun ψ := WithLp.toLp 2 fun (i, b, w) => by
    classical
    exact if h : ∃ j, e j = i then (V (restrictState e ψ)).ofLp (h.choose, b, w)
      else ψ.ofLp (i, b, w)
  map_add' ψ₁ ψ₂ := by
    classical
    have hres : restrictState e (ψ₁ + ψ₂) = restrictState e ψ₁ + restrictState e ψ₂ := rfl
    ext ⟨i, b, w⟩
    simp only [PiLp.add_apply, hres, map_add]
    split_ifs <;> simp
  map_smul' c ψ := by
    classical
    have hres : restrictState e (c • ψ) = c • restrictState e ψ := rfl
    ext ⟨i, b, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hres, map_smul]
    split_ifs <;> simp
  norm_map' ψ := by
    classical
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w) =>
        if h : ∃ j, e j = i then (V (restrictState e ψ)).ofLp (h.choose, b, w)
        else ψ.ofLp (i, b, w) : State N W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => ∃ j, e j = i)]
      conv_rhs =>
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => ∃ j, e j = i)]
      congr 1
      · have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin N => ∃ j, e j = i),
            ∑ b : Bool, ∑ w : W,
              ‖if h : ∃ j, e j = i then (V (restrictState e ψ)).ofLp (h.choose, b, w)
                else ψ.ofLp (i, b, w)‖ ^ 2) = ‖V (restrictState e ψ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          symm
          refine Finset.sum_bij' (fun j _ => e j)
            (fun i hi => (mem_filter.mp hi).2.choose)
            (fun j _ => mem_filter.mpr ⟨mem_univ _, j, rfl⟩)
            (fun _ _ => mem_univ _)
            (fun j _ => e.injective (show ∃ j', e j' = e j from ⟨j, rfl⟩).choose_spec)
            (fun i hi => (mem_filter.mp hi).2.choose_spec) ?_
          intro j _
          have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte, e.injective hex.choose_spec, Fintype.sum_prod_type]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin N => ∃ j, e j = i),
            ∑ b : Bool, ∑ w : W, ‖ψ.ofLp (i, b, w)‖ ^ 2) = ‖restrictState e ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          symm
          refine Finset.sum_bij' (fun j _ => e j)
            (fun i hi => (mem_filter.mp hi).2.choose)
            (fun j _ => mem_filter.mpr ⟨mem_univ _, j, rfl⟩)
            (fun _ _ => mem_univ _)
            (fun j _ => e.injective (show ∃ j', e j' = e j from ⟨j, rfl⟩).choose_spec)
            (fun i hi => (mem_filter.mp hi).2.choose_spec) ?_
          intro j _
          simp [restrictState, Fintype.sum_prod_type]
        rw [h1, h2, V.norm_map]
      · refine sum_congr rfl fun i hi => ?_
        have hno : ¬ ∃ j, e j = i := (mem_filter.mp hi).2
        simp only [hno, ↓reduceDIte]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `embedIso e V` intertwines with `embedState e`. -/
theorem embedIso_embedState (e : Fin M ↪ Fin N) (V : State M W →ₗᵢ[ℂ] State M W)
    (φ : State M W) :
    embedIso e V (embedState e φ) = embedState e (V φ) := by
  classical
  ext ⟨i, b, w⟩
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
    change (if h' : ∃ j', e j' = e j then
        (V (restrictState e (embedState e φ))).ofLp (h'.choose, b, w)
      else (embedState e φ).ofLp (e j, b, w)) = (embedState e (V φ)).ofLp (e j, b, w)
    simp only [hex, ↓reduceDIte, e.injective hex.choose_spec, restrictState_embedState,
      embedState_apply_image]
  · have hno : ∀ j, e j ≠ i := fun j hj => h ⟨j, hj⟩
    change (if h' : ∃ j', e j' = i then
        (V (restrictState e (embedState e φ))).ofLp (h'.choose, b, w)
      else (embedState e φ).ofLp (i, b, w)) = (embedState e (V φ)).ofLp (i, b, w)
    simp only [h, ↓reduceDIte, embedState_apply_not_mem_range e _ hno]

/-- `phaseOracle x` intertwines with `embedState e` via the restricted oracle `x ∘ e`. -/
theorem phaseOracle_embedState (e : Fin M ↪ Fin N) (x : Fin N → Bool) (φ : State M W) :
    phaseOracle x (embedState e φ) = embedState e (phaseOracle (x ∘ e) φ) := by
  ext ⟨i, b, w⟩
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    simp [phaseOracle_apply]
  · have hno : ∀ j, e j ≠ i := fun j hj => h ⟨j, hj⟩
    simp [phaseOracle_apply, embedState_apply_not_mem_range e _ hno]

/-- Lift an `M`-bit query algorithm `U` to an `N`-bit query algorithm along `e : Fin M ↪ Fin N`. -/
noncomputable def embedAlg (e : Fin M ↪ Fin N) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) :
    ℕ → State N W →ₗᵢ[ℂ] State N W :=
  fun t => embedIso e (U t)

/-- Running `embedAlg e U` from `embedState e ψ₀` on `x` yields `embedState e` of running `U` on
the restricted oracle `x ∘ e`. -/
theorem run_embedAlg (e : Fin M ↪ Fin N) (U : ℕ → State M W →ₗᵢ[ℂ] State M W)
    (ψ₀ : State M W) (x : Fin N → Bool) (t : ℕ) :
    run (embedAlg e U) (embedState e ψ₀) x t = embedState e (run U ψ₀ (x ∘ e) t) := by
  induction t with
  | zero => exact embedIso_embedState e (U 0) ψ₀
  | succ t ih =>
    simp only [run, embedAlg, ih, phaseOracle_embedState, embedIso_embedState]

/-- Measurement probability of an embedded state `embedState e φ` on a filtered event equals the
corresponding measurement probability on `φ`. -/
theorem measureProb_embedState (e : Fin M ↪ Fin N) (φ : State M W)
    (P : Fin N × Bool × W → Prop) [DecidablePred P] :
    measureProb (embedState e φ) (Finset.univ.filter P) =
      measureProb φ (Finset.univ.filter fun p : Fin M × Bool × W => P (e p.1, p.2.1, p.2.2)) := by
  classical
  simp only [measureProb, sum_filter, Fintype.sum_prod_type]
  have hzero : ∀ i : Fin N, (∀ j, e j ≠ i) →
      (∑ b : Bool, ∑ w : W, if P (i, b, w) then ‖(embedState e φ).ofLp (i, b, w)‖ ^ 2 else 0) =
        0 := by
    intro i hi
    refine sum_eq_zero fun b _ => sum_eq_zero fun w _ => ?_
    simp [embedState_apply_not_mem_range e φ hi]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => ∃ j, e j = i)]
  have hrem : (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ ∃ j, e j = i),
      ∑ b : Bool, ∑ w : W, if P (i, b, w) then ‖(embedState e φ).ofLp (i, b, w)‖ ^ 2 else 0) =
      0 :=
    sum_eq_zero fun i hi => hzero i (fun j hj => (mem_filter.mp hi).2 ⟨j, hj⟩)
  rw [hrem, add_zero]
  symm
  refine Finset.sum_bij' (fun j _ => e j)
    (fun i hi => (mem_filter.mp hi).2.choose)
    (fun j _ => mem_filter.mpr ⟨mem_univ _, j, rfl⟩)
    (fun _ _ => mem_univ _)
    (fun j _ => e.injective (show ∃ j', e j' = e j from ⟨j, rfl⟩).choose_spec)
    (fun i hi => (mem_filter.mp hi).2.choose_spec) ?_
  intro j _
  simp only [embedState_apply_image]

end OracleCombinators

/-! ### Section 2.2.2: Generalized Grover Search on a Subspace (Theorem 1) -/

section GroverSearch

/-- Workspace type of `Cslib.Quantum.orSearch M`. -/
abbrev OrSearchWork (M : ℕ) :=
  (Unit × Fin (orRange M)) × QueryBasis M (Unit × Fin (orRange M))

/-- Outcome decoder for `orSearch M`: returns `true` iff either stage's check bit is `true`. -/
def orSearchOut {N M : ℕ} (p : Fin N × Bool × OrSearchWork M) : Bool :=
  p.2.1 || p.2.2.2.ctrl

/-- **Theorem 1 (Generalized Grover search on a subspace)**
(`main.tex`, Section 2.2.2, ``):
given a search space `S : Finset (Fin N)` of size `M = S.card`, there is a quantum query algorithm
using at most `8 √M + 8` queries that decides whether `∃ i ∈ S, x i = true` with error at most
`1/3` (and zero error when no solution exists in `S`). -/
theorem grover_subset_search {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) :
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (T : ℕ)
      (out : Fin N × Bool × W → Bool),
      (T : ℝ) ≤ 8 * Real.sqrt S.card + 8 ∧
      ComputesWithError U ψ₀ T out (fun _ : Cslib.BitString N => True) id
        (fun x => decide (∃ i ∈ S, x i = true)) (1 / 3) := by
  by_cases hS : S.card = 0
  · refine ⟨Unit, inferInstance, fun _ => LinearIsometry.id,
      ket (⟨0, hN⟩, false, ()), 0, fun _ => false, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      positivity
    · rw [computesWithError_iff]
      refine ⟨norm_ket _, fun x _ => ?_⟩
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      simp only [hSe, notMem_empty, false_and, exists_false, decide_false, run,
        LinearIsometry.id_apply, measureProb_ket, mem_filter, mem_univ, true_and, ite_true]
      norm_num
  · have hM : 0 < S.card := Nat.pos_of_ne_zero hS
    let e : Fin S.card ↪ Fin N :=
      ⟨fun j => (S.equivFin.symm j).1, fun j₁ j₂ h =>
        S.equivFin.symm.injective (Subtype.ext h)⟩
    refine ⟨OrSearchWork S.card, inferInstance, embedAlg e (orSearch S.card),
      embedState e (orSearchInit S.card), orRange S.card + orRange S.card, orSearchOut,
      (orSearch_spec hM).2.1, ?_⟩
    rw [computesWithError_iff]
    refine ⟨by rw [LinearIsometry.norm_map, (orSearch_spec hM).1], fun x _ => ?_⟩
    have hex : (∃ i ∈ S, x i = true) ↔ (∃ j : Fin S.card, (x ∘ e) j = true) := by
      constructor
      · rintro ⟨i, hiS, hxi⟩
        refine ⟨S.equivFin ⟨i, hiS⟩, ?_⟩
        change x (S.equivFin.symm (S.equivFin ⟨i, hiS⟩)).1 = true
        simpa using hxi
      · rintro ⟨j, hj⟩
        exact ⟨(S.equivFin.symm j).1, (S.equivFin.symm j).2, hj⟩
    have hspec := (orSearch_spec hM).2.2 (x ∘ e)
    rw [Cslib.threshold_one_right] at hspec
    rw [run_embedAlg, measureProb_embedState]
    have hfilt_true : (Finset.univ.filter fun p : Fin S.card × Bool × OrSearchWork S.card =>
        orSearchOut (e p.1, p.2.1, p.2.2) = true) = orAccept S.card := by
      ext ⟨j, b, w, q⟩
      simp [orSearchOut, orAccept]
    have hnorm : ‖run (orSearch S.card) (orSearchInit S.card) (x ∘ e)
        (orRange S.card + orRange S.card)‖ = 1 := by
      rw [norm_run, (orSearch_spec hM).1]
    by_cases hsol : ∃ j : Fin S.card, (x ∘ e) j = true
    · have hsol' : ∃ i ∈ S, x i = true := hex.mpr hsol
      simp only [id_eq, hsol', decide_true, hfilt_true]
      simp only [hsol, decide_true, Cslib.BitString.bitVal_true] at hspec
      rw [abs_le] at hspec
      linarith
    · have hsol' : ¬ ∃ i ∈ S, x i = true := fun h => hsol (hex.mp h)
      simp only [id_eq, hsol', decide_false]
      simp only [hsol, decide_false, Cslib.BitString.bitVal_false] at hspec
      have hfilt_false : (Finset.univ.filter fun p : Fin S.card × Bool × OrSearchWork S.card =>
          orSearchOut (e p.1, p.2.1, p.2.2) = false) = (orAccept S.card)ᶜ := by
        ext ⟨j, b, w, q⟩
        simp [orSearchOut, orAccept]
      rw [hfilt_false, measureProb_compl, hnorm, one_pow]
      rw [abs_le] at hspec
      linarith

end GroverSearch

/-! ### Universal Parking, Workspace Lifting, and Unit-Vector State Preparation -/

section StructuralCombinators

/-- Basis permutation swapping the control bit with an auxiliary workspace bit. -/
def swapCtrlExtra {N : ℕ} {W : Type*} : Equiv.Perm (Fin N × Bool × (W × Bool)) where
  toFun | (i, b, w, c) => (i, c, w, b)
  invFun | (i, b, w, c) => (i, c, w, b)
  left_inv | (_, _, _, _) => rfl
  right_inv | (_, _, _, _) => rfl

/-- Initial state for `parkAny`: places the auxiliary parking bit in state `false`. -/
noncomputable def parkAnyInit {N : ℕ} {W : Type*} (ψ₀ : State N W) : State N (W × Bool) :=
  WithLp.toLp 2 fun (i, b, w, c) => if c = false then ψ₀.ofLp (i, b, w) else 0

/-- The `false`-slice of `parkAnyInit ψ₀` is `ψ₀`. -/
@[simp] theorem slice_parkAnyInit_false {N : ℕ} {W : Type*} (ψ₀ : State N W) :
    slice false (parkAnyInit ψ₀) = ψ₀ := by
  ext ⟨i, b, w⟩
  simp [parkAnyInit]

/-- The `true`-slice of `parkAnyInit ψ₀` is `0`. -/
@[simp] theorem slice_parkAnyInit_true {N : ℕ} {W : Type*} (ψ₀ : State N W) :
    slice true (parkAnyInit ψ₀) = 0 := by
  ext ⟨i, b, w⟩
  simp [parkAnyInit]

/-- `parkAnyInit` preserves norms. -/
theorem norm_parkAnyInit {N : ℕ} {W : Type*} [Fintype W] (ψ₀ : State N W) :
    ‖parkAnyInit ψ₀‖ = ‖ψ₀‖ := by
  have h : ‖parkAnyInit ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
    rw [norm_sq_eq_sum_slice, Fintype.sum_bool]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Park an arbitrary `T`-query algorithm `U` after `T` queries by swapping its control bit with a
fresh `false` workspace bit, so that all subsequent oracle queries act as the identity. -/
noncomputable def parkAny {N : ℕ} {W : Type*} [Fintype W] (T : ℕ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) :
    ℕ → State N (W × Bool) →ₗᵢ[ℂ] State N (W × Bool) := fun t =>
  if t < T then controlled fun _ => U t
  else if t = T then (permute swapCtrlExtra).toLinearIsometry.comp (controlled fun _ => U T)
  else LinearIsometry.id

/-- After `T' ≥ T` queries, `parkAny T U` holds the exact final state of `U` at query `T`, with
the original control bit stored in the auxiliary workspace bit and the active control bit set to
`false`. -/
theorem run_parkAny {N : ℕ} {W : Type*} [Fintype W] {T T' : ℕ} (hTT' : T ≤ T')
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (x : Fin N → Bool) :
    run (parkAny T U) (parkAnyInit ψ₀) x T' =
      permute swapCtrlExtra (parkAnyInit (run U ψ₀ x T)) := by
  have hbefore : ∀ s < T, run (parkAny T U) (parkAnyInit ψ₀) x s =
      parkAnyInit (run U ψ₀ x s) := by
    intro s hs
    have hcongr := run_congr (U := parkAny T U) (U' := fun r => controlled fun _ => U r) (t := s)
      (fun r hr => by simp [parkAny, show r < T by omega]) (parkAnyInit ψ₀) x
    rw [hcongr]
    ext ⟨i, b, w, c⟩
    rw [← slice_apply c, slice_run (fun (_ : Bool) r => U r)]
    cases c with
    | false =>
      rw [slice_parkAnyInit_false]
      simp [parkAnyInit]
    | true =>
      have hzero : run U (0 : State N W) x s = 0 := by
        simpa using run_smul U 0 (0 : State N W) x s
      rw [slice_parkAnyInit_true, hzero]
      simp [parkAnyInit]
  have hatT : run (parkAny T U) (parkAnyInit ψ₀) x T =
      permute swapCtrlExtra (parkAnyInit (run U ψ₀ x T)) := by
    cases T with
    | zero =>
      simp only [run, parkAny, lt_self_iff_false, ite_false, ite_true,
        LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      refine congrArg (permute swapCtrlExtra) ?_
      ext ⟨i, b, w, c⟩
      rw [← slice_apply c, slice_controlled]
      cases c with
      | false =>
        rw [slice_parkAnyInit_false]
        simp [parkAnyInit]
      | true =>
        rw [slice_parkAnyInit_true, map_zero]
        simp [parkAnyInit]
    | succ T =>
      rw [run, hbefore T (Nat.lt_succ_self T)]
      simp only [parkAny, lt_self_iff_false, ite_false, ite_true,
        LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      refine congrArg (permute swapCtrlExtra) ?_
      ext ⟨i, b, w, c⟩
      rw [← slice_apply c, slice_controlled, slice_phaseOracle]
      cases c with
      | false =>
        rw [slice_parkAnyInit_false]
        simp [parkAnyInit, run]
      | true =>
        rw [slice_parkAnyInit_true, map_zero, map_zero]
        simp [parkAnyInit]
  induction T', hTT' using Nat.le_induction with
  | base => exact hatT
  | succ t hTt ih =>
    rw [run, ih]
    have hgt : ¬ t + 1 < T := by omega
    have hne : t + 1 ≠ T := by omega
    simp only [parkAny, hgt, hne, ite_false, LinearIsometry.id_apply]
    refine phaseOracle_eq_self fun i ⟨w, b⟩ => ?_
    simp [permute_apply, swapCtrlExtra, parkAnyInit]

/-- Measurement probability of a parked algorithm matches the original algorithm at query `T`. -/
theorem measureProb_run_parkAny {N : ℕ} {W : Type*} [Fintype W] {T T' : ℕ} (hTT' : T ≤ T')
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (x : Fin N → Bool)
    (P : Fin N × Bool × W → Prop) [DecidablePred P] :
    measureProb (run (parkAny T U) (parkAnyInit ψ₀) x T')
        (Finset.univ.filter fun p : Fin N × Bool × (W × Bool) => P (p.1, p.2.2.2, p.2.2.1)) =
      measureProb (run U ψ₀ x T) (Finset.univ.filter P) := by
  rw [run_parkAny hTT']
  simp only [measureProb, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, permute_apply,
    swapCtrlExtra, Equiv.coe_fn_symm_mk, parkAnyInit, ite_true, Bool.true_eq_false, ite_false,
    norm_zero, zero_pow two_ne_zero]
  refine sum_congr rfl fun i _ => ?_
  have hzero : (∑ w : W, ((if P (i, true, w) then (0 : ℝ) else 0) +
      if P (i, false, w) then 0 else 0)) = 0 :=
    sum_eq_zero fun w _ => by simp
  rw [hzero, zero_add, Finset.sum_add_distrib]

/-- A linear isometry on any complex inner product space mapping a unit vector `u` to a unit
vector `v`, constructed via a Householder reflection and unimodular phase. -/
noncomputable def unitaryMapUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : E →ₗᵢ[ℂ] E := by
  classical
  let c : ℂ := inner ℂ u v
  let α : ℂ := if c = 0 then 1 else -((‖c‖ : ℂ) / c)
  let w : E := u - α • v
  have hα : ‖α‖ = 1 := by
    by_cases hc : c = 0
    · simp [α, hc]
    · simp [α, hc, Complex.norm_real]
  let R : E →ₗᵢ[ℂ] E := (ℂ ∙ w).reflection.toLinearIsometry
  exact
    { toFun := fun x => α⁻¹ • (-R x)
      map_add' := fun x y => by rw [map_add, neg_add, smul_add]
      map_smul' := fun r x => by
        simp only [map_smul, smul_neg, RingHom.id_apply, smul_comm α⁻¹ r]
      norm_map' := fun x => by
        change ‖α⁻¹ • (-R x)‖ = ‖x‖
        rw [norm_smul, norm_inv, hα, inv_one, one_mul, norm_neg, R.norm_map] }

/-- `unitaryMapUnit u v` sends `u` to `v` whenever `‖u‖ = 1` and `‖v‖ = 1`. -/
theorem unitaryMapUnit_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    unitaryMapUnit u v u = v := by
  classical
  set c : ℂ := inner ℂ u v
  set α : ℂ := if c = 0 then 1 else -((‖c‖ : ℂ) / c)
  set w : E := u - α • v
  have hα : ‖α‖ = 1 := by
    by_cases hc : c = 0
    · simp [α, hc]
    · simp [α, hc, Complex.norm_real]
  have hαne : α ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hα
    norm_num at hα
  have hαc : α * c = -(‖c‖ : ℂ) := by
    by_cases hc : c = 0
    · simp [α, hc]
    · simp only [α, hc, ite_false, neg_mul]
      rw [div_mul_cancel₀ _ hc]
  have hinner_u_αv : inner ℂ u (α • v) = -(‖c‖ : ℂ) := by
    rw [inner_smul_right, hαc]
  have hnorm_w_sq : ‖w‖ ^ 2 = 2 + 2 * ‖c‖ := by
    rw [@norm_sub_sq ℂ, hu, norm_smul, hα, hv, one_mul, one_pow, hinner_u_αv]
    simp only [RCLike.re_to_complex, Complex.neg_re, Complex.ofReal_re]
    ring
  have hinner_w_u : inner ℂ w u = (1 + ‖c‖ : ℂ) := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu, inner_smul_left]
    have hconj : (starRingEnd ℂ) α * inner ℂ v u = -(‖c‖ : ℂ) := by
      have h1 : (starRingEnd ℂ) (inner ℂ u (α • v)) = (starRingEnd ℂ) (-(‖c‖ : ℂ)) :=
        congrArg (starRingEnd ℂ) hinner_u_αv
      rw [inner_conj_symm, inner_smul_left] at h1
      simpa using h1
    rw [hconj]
    simp [sub_neg_eq_add]
  have hpos : (2 + 2 * ‖c‖ : ℝ) ≠ 0 := by positivity
  have hpos1 : (1 + ‖c‖ : ℝ) ≠ 0 := by positivity
  have hproj : (ℂ ∙ w).starProjection u = (1 / 2 : ℂ) • w := by
    rw [Submodule.starProjection_singleton, hinner_w_u, hnorm_w_sq]
    congr 1
    have hne : (2 : ℂ) + 2 * (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hpos
    have hne1 : (1 : ℂ) + (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hpos1
    push_cast
    field_simp [hne, hne1]
    rfl
  have hrefl : -((ℂ ∙ w).reflection u) = α • v := by
    rw [Submodule.reflection_apply, hproj, two_smul, ← add_smul]
    norm_num
    simp only [w]
    abel
  change α⁻¹ • (-((ℂ ∙ w).reflection u)) = v
  rw [hrefl, smul_smul, inv_mul_cancel₀ hαne, one_smul]

/-- Embed a state from workspace `W₁` into workspace `W₂` along an injection `f : W₁ ↪ W₂`. -/
noncomputable def liftWorkState {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) : State N W₁ →ₗᵢ[ℂ] State N W₂ where
  toFun ψ := WithLp.toLp 2 fun (i, b, w₂) => by
    classical
    exact if h : ∃ w₁, f w₁ = w₂ then ψ.ofLp (i, b, h.choose) else 0
  map_add' ψ₁ ψ₂ := by
    classical
    ext ⟨i, b, w₂⟩
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    classical
    ext ⟨i, b, w₂⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    classical
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w₂) =>
        if h : ∃ w₁, f w₁ = w₂ then ψ.ofLp (i, b, h.choose) else 0 : State N W₂)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w₂ : W₂ => ∃ w₁, f w₁ = w₂)]
      have h0 : (∑ w₂ ∈ Finset.univ.filter (fun w₂ : W₂ => ¬ ∃ w₁, f w₁ = w₂),
          ‖if h : ∃ w₁, f w₁ = w₂ then ψ.ofLp (i, b, h.choose) else 0‖ ^ 2) = 0 :=
        sum_eq_zero fun w₂ hw₂ => by simp [(mem_filter.mp hw₂).2]
      rw [h0, add_zero]
      symm
      refine Finset.sum_bij' (fun w₁ _ => f w₁)
        (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose)
        (fun w₁ _ => mem_filter.mpr ⟨mem_univ _, w₁, rfl⟩)
        (fun _ _ => mem_univ _)
        (fun w₁ _ => f.injective (show ∃ w₁', f w₁' = f w₁ from ⟨w₁, rfl⟩).choose_spec)
        (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose_spec) ?_
      intro w₁ _
      have hex : ∃ w₁', f w₁' = f w₁ := ⟨w₁, rfl⟩
      simp only [hex, ↓reduceDIte, f.injective hex.choose_spec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Value of `liftWorkState f ψ` on a workspace coordinate in the range of `f`. -/
@[simp] theorem liftWorkState_apply_image {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (ψ : State N W₁) (i : Fin N) (b : Bool) (w₁ : W₁) :
    (liftWorkState f ψ).ofLp (i, b, f w₁) = ψ.ofLp (i, b, w₁) := by
  classical
  have hex : ∃ w₁', f w₁' = f w₁ := ⟨w₁, rfl⟩
  change (if h : ∃ w₁', f w₁' = f w₁ then ψ.ofLp (i, b, h.choose) else 0) = ψ.ofLp (i, b, w₁)
  simp only [hex, ↓reduceDIte, f.injective hex.choose_spec]

/-- Value of `liftWorkState f ψ` outside the range of `f` is `0`. -/
theorem liftWorkState_apply_not_mem_range {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (ψ : State N W₁) (i : Fin N) (b : Bool) {w₂ : W₂}
    (hw₂ : ∀ w₁, f w₁ ≠ w₂) :
    (liftWorkState f ψ).ofLp (i, b, w₂) = 0 := by
  classical
  have hno : ¬ ∃ w₁, f w₁ = w₂ := fun ⟨w₁, h⟩ => hw₂ w₁ h
  change (if h : ∃ w₁, f w₁ = w₂ then ψ.ofLp (i, b, h.choose) else 0) = 0
  simp [hno]

/-- Restrict a state on workspace `W₂` to workspace `W₁` along `f : W₁ ↪ W₂`. -/
noncomputable def restrictWorkState {N : ℕ} {W₁ W₂ : Type*} (f : W₁ ↪ W₂)
    (ψ : State N W₂) : State N W₁ :=
  WithLp.toLp 2 fun (i, b, w₁) => ψ.ofLp (i, b, f w₁)

/-- Restricting a lifted state recovers the original state. -/
@[simp] theorem restrictWorkState_liftWorkState {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (ψ : State N W₁) :
    restrictWorkState f (liftWorkState f ψ) = ψ := by
  ext ⟨i, b, w₁⟩
  simp [restrictWorkState]

/-- Lift a linear isometry on `State N W₁` to `State N W₂` along `f : W₁ ↪ W₂`, acting as the
identity outside `Set.range f`. -/
noncomputable def liftWorkIso {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (V : State N W₁ →ₗᵢ[ℂ] State N W₁) : State N W₂ →ₗᵢ[ℂ] State N W₂ where
  toFun ψ := WithLp.toLp 2 fun (i, b, w₂) => by
    classical
    exact if h : ∃ w₁, f w₁ = w₂ then (V (restrictWorkState f ψ)).ofLp (i, b, h.choose)
      else ψ.ofLp (i, b, w₂)
  map_add' ψ₁ ψ₂ := by
    classical
    have hres : restrictWorkState f (ψ₁ + ψ₂) =
        restrictWorkState f ψ₁ + restrictWorkState f ψ₂ := rfl
    ext ⟨i, b, w₂⟩
    simp only [PiLp.add_apply, hres, map_add]
    split_ifs <;> simp
  map_smul' c ψ := by
    classical
    have hres : restrictWorkState f (c • ψ) = c • restrictWorkState f ψ := rfl
    ext ⟨i, b, w₂⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hres, map_smul]
    split_ifs <;> simp
  norm_map' ψ := by
    classical
    have hsq : ‖(WithLp.toLp 2 fun (i, b, w₂) =>
        if h : ∃ w₁, f w₁ = w₂ then (V (restrictWorkState f ψ)).ofLp (i, b, h.choose)
        else ψ.ofLp (i, b, w₂) : State N W₂)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hsplit : ∀ (g : Fin N → Bool → W₂ → ℝ),
          (∑ i : Fin N, ∑ b : Bool, ∑ w₂ : W₂, g i b w₂) =
            (∑ i : Fin N, ∑ b : Bool,
              ∑ w₂ ∈ Finset.univ.filter (fun w₂ : W₂ => ∃ w₁, f w₁ = w₂), g i b w₂) +
            (∑ i : Fin N, ∑ b : Bool,
              ∑ w₂ ∈ Finset.univ.filter (fun w₂ : W₂ => ¬ ∃ w₁, f w₁ = w₂), g i b w₂) := by
        intro g
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit, hsplit]
      congr 1
      · have h1 : (∑ i : Fin N, ∑ b : Bool,
            ∑ w₂ ∈ Finset.univ.filter (fun w₂ : W₂ => ∃ w₁, f w₁ = w₂),
              ‖if h : ∃ w₁, f w₁ = w₂ then (V (restrictWorkState f ψ)).ofLp (i, b, h.choose)
                else ψ.ofLp (i, b, w₂)‖ ^ 2) = ‖V (restrictWorkState f ψ)‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
          symm
          refine Finset.sum_bij' (fun w₁ _ => f w₁)
            (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose)
            (fun w₁ _ => mem_filter.mpr ⟨mem_univ _, w₁, rfl⟩)
            (fun _ _ => mem_univ _)
            (fun w₁ _ => f.injective (show ∃ w₁', f w₁' = f w₁ from ⟨w₁, rfl⟩).choose_spec)
            (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose_spec) ?_
          intro w₁ _
          have hex : ∃ w₁', f w₁' = f w₁ := ⟨w₁, rfl⟩
          simp only [hex, ↓reduceDIte, f.injective hex.choose_spec]
        have h2 : (∑ i : Fin N, ∑ b : Bool,
            ∑ w₂ ∈ Finset.univ.filter (fun w₂ : W₂ => ∃ w₁, f w₁ = w₂),
              ‖ψ.ofLp (i, b, w₂)‖ ^ 2) = ‖restrictWorkState f ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
          symm
          refine Finset.sum_bij' (fun w₁ _ => f w₁)
            (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose)
            (fun w₁ _ => mem_filter.mpr ⟨mem_univ _, w₁, rfl⟩)
            (fun _ _ => mem_univ _)
            (fun w₁ _ => f.injective (show ∃ w₁', f w₁' = f w₁ from ⟨w₁, rfl⟩).choose_spec)
            (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose_spec) ?_
          intro w₁ _
          simp [restrictWorkState]
        rw [h1, h2, V.norm_map]
      · refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun w₂ hw₂ => ?_
        have hno : ¬ ∃ w₁, f w₁ = w₂ := (mem_filter.mp hw₂).2
        simp only [hno, ↓reduceDIte]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift an algorithm on workspace `W₁` to workspace `W₂` along `f : W₁ ↪ W₂`. -/
noncomputable def liftWorkAlg {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁) :
    ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂ :=
  fun t => liftWorkIso f (U t)

/-- `liftWorkIso f V` intertwines with `liftWorkState f`. -/
theorem liftWorkIso_liftWorkState {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (V : State N W₁ →ₗᵢ[ℂ] State N W₁) (ψ : State N W₁) :
    liftWorkIso f V (liftWorkState f ψ) = liftWorkState f (V ψ) := by
  classical
  ext ⟨i, b, w₂⟩
  by_cases h : ∃ w₁, f w₁ = w₂
  · obtain ⟨w₁, rfl⟩ := h
    have hex : ∃ w₁', f w₁' = f w₁ := ⟨w₁, rfl⟩
    change (if h' : ∃ w₁', f w₁' = f w₁ then
        (V (restrictWorkState f (liftWorkState f ψ))).ofLp (i, b, h'.choose)
      else (liftWorkState f ψ).ofLp (i, b, f w₁)) = (liftWorkState f (V ψ)).ofLp (i, b, f w₁)
    simp only [hex, ↓reduceDIte, f.injective hex.choose_spec, restrictWorkState_liftWorkState,
      liftWorkState_apply_image]
  · have hno : ∀ w₁, f w₁ ≠ w₂ := fun w₁ hw₁ => h ⟨w₁, hw₁⟩
    change (if h' : ∃ w₁', f w₁' = w₂ then
        (V (restrictWorkState f (liftWorkState f ψ))).ofLp (i, b, h'.choose)
      else (liftWorkState f ψ).ofLp (i, b, w₂)) = (liftWorkState f (V ψ)).ofLp (i, b, w₂)
    simp only [h, ↓reduceDIte, liftWorkState_apply_not_mem_range f _ _ _ hno]

/-- `phaseOracle x` commutes with `liftWorkState f`. -/
theorem phaseOracle_liftWorkState {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (x : Fin N → Bool) (ψ : State N W₁) :
    phaseOracle x (liftWorkState f ψ) = liftWorkState f (phaseOracle x ψ) := by
  ext ⟨i, b, w₂⟩
  by_cases h : ∃ w₁, f w₁ = w₂
  · obtain ⟨w₁, rfl⟩ := h
    simp [phaseOracle_apply]
  · have hno : ∀ w₁, f w₁ ≠ w₂ := fun w₁ hw₁ => h ⟨w₁, hw₁⟩
    simp [phaseOracle_apply, liftWorkState_apply_not_mem_range f _ _ _ hno]

/-- Running `liftWorkAlg f U` from `liftWorkState f ψ₀` yields `liftWorkState f (run U ψ₀ x t)`. -/
theorem run_liftWorkAlg {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁) (ψ₀ : State N W₁)
    (x : Fin N → Bool) (t : ℕ) :
    run (liftWorkAlg f U) (liftWorkState f ψ₀) x t = liftWorkState f (run U ψ₀ x t) := by
  induction t with
  | zero => exact liftWorkIso_liftWorkState f (U 0) ψ₀
  | succ t ih =>
    simp only [run, liftWorkAlg, ih, phaseOracle_liftWorkState, liftWorkIso_liftWorkState]

/-- Measurement probability of a workspace-lifted state matches the original state. -/
theorem measureProb_liftWorkState {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ↪ W₂) (ψ : State N W₁) (P : Fin N × Bool × W₂ → Prop) [DecidablePred P] :
    measureProb (liftWorkState f ψ) (Finset.univ.filter P) =
      measureProb ψ (Finset.univ.filter fun p : Fin N × Bool × W₁ => P (p.1, p.2.1, f p.2.2)) := by
  classical
  simp only [measureProb, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w₂ : W₂ => ∃ w₁, f w₁ = w₂)]
  have h0 : (∑ w₂ ∈ Finset.univ.filter (fun w₂ : W₂ => ¬ ∃ w₁, f w₁ = w₂),
      if P (i, b, w₂) then ‖(liftWorkState f ψ).ofLp (i, b, w₂)‖ ^ 2 else 0) = 0 :=
    sum_eq_zero fun w₂ hw₂ => by
      have hno : ∀ w₁, f w₁ ≠ w₂ := fun w₁ h => (mem_filter.mp hw₂).2 ⟨w₁, h⟩
      simp [liftWorkState_apply_not_mem_range f ψ i b hno]
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij' (fun w₁ _ => f w₁)
    (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose)
    (fun w₁ _ => mem_filter.mpr ⟨mem_univ _, w₁, rfl⟩)
    (fun _ _ => mem_univ _)
    (fun w₁ _ => f.injective (show ∃ w₁', f w₁' = f w₁ from ⟨w₁, rfl⟩).choose_spec)
    (fun w₂ hw₂ => (mem_filter.mp hw₂).2.choose_spec) ?_
  intro w₁ _
  simp only [liftWorkState_apply_image]

end StructuralCombinators

end Papers.arxiv_2111_12900
