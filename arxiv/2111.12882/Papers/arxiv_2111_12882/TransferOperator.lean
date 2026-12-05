module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.Compatibility

import PaperLib.Dynamics.Circle.MapLift
import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Ruelle–Perron–Frobenius Theorem for Expanding Circle Maps (`arXiv:2111.12882`)

Formalizes Section 4 (`main.tex:440-658`) and Theorem 1 (`t:Theorem 1`, `main.tex:208-217`):
- `isTCompatibleWith_mono_radius`, `exists_compat_small_radius`, and `exists_paired_preimage_bij`:
  radius monotonicity and finite-iterate paired preimage bijections from $T$-compatibility.
- `proposition_eigenproperties`: Proposition `autoequacoes` (`main.tex:447-540`), constructing the
  dual eigenmeasure $\nu$, simple positive eigenvalue $\chi$, and positive eigenfunction
  $h \in \mathscr{C}_\Omega(\mathbb{T})$ via Schauder–Tychonoff fixed points.
- `equicontinuous_and_bounded_normalized_iterates`: the unlabelled equicontinuity and uniform
  boundedness lemma (`main.tex:550-603`) for $\{\chi^{-n} \mathscr{L}_f^n \phi\}$.
- `proposition_convergence_of_iterates`: Proposition `convergence of iterates`
  (`main.tex:606-637`), uniform convergence $\chi^{-n} \mathscr{L}_f^n \phi \to (\int \phi \,
  d\nu) h$.
- `proposition_eigenvalue_maximality`: Proposition `final teorema inicial` (`main.tex:642-658`),
  spectral maximality of $\chi$ on $C(\mathbb{T}, \mathbb{C})$.
- `theorem_1_ruelle_perron_frobenius`: Theorem 1 (`t:Theorem 1`, `main.tex:208-217`).
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
open Filter Function MeasureTheory Set

/-! ### Helper Bridges: Radius Monotonicity and Finite-Iterate Preimage Pairings -/

/-- Radius monotonicity of explicit $T$-compatibility: shrinking the threshold radius preserves
`IsTCompatibleWith`. -/
lemma isTCompatibleWith_mono_radius {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {ϱ₁ ϱ₁' C₁ : ℝ} (hϱ₁' : 0 < ϱ₁') (hle : ϱ₁' ≤ ϱ₁)
    (hcompat : IsTCompatibleWith T ω Ω ϱ₁ C₁) :
    IsTCompatibleWith T ω Ω ϱ₁' C₁ := by
  obtain ⟨_, hC₁, hex, hinj⟩ := isTCompatibleWith_iff.mp hcompat
  refine isTCompatibleWith_iff.mpr ⟨hϱ₁', hC₁, fun x y₀ hx hxy ↦ ?_,
    fun x₁ x₂ y₀ y₁ y₂ hx₁ hx₂ hx0 hdist hy₁0 hy₂0 hy₁p hy₂p h1 h2 ↦
      hinj x₁ x₂ y₀ y₁ y₂ hx₁ hx₂ hx0 (hdist.trans_le hle) hy₁0 hy₂0 hy₁p hy₂p
        (fun k hk ↦ ⟨(h1 k hk).1, (h1 k hk).2.1.trans_le hle, (h1 k hk).2.2⟩)
        (fun k hk ↦ ⟨(h2 k hk).1, (h2 k hk).2.1.trans_le hle, (h2 k hk).2.2⟩)⟩
  obtain ⟨y, ⟨hy0, hyp, hyd, hys⟩, hyu⟩ := hex x y₀ hx (hxy.trans_le hle)
  exact ⟨y, ⟨hy0, hyp, fun k hk ↦ ⟨(hyd k hk).1, (hyd k hk).1.trans_lt hxy⟩, hys⟩,
    fun y' ⟨a, b, c, d⟩ ↦ hyu y' ⟨a, b, fun k hk ↦ ⟨(c k hk).1, (c k hk).2.trans_le hle⟩, d⟩⟩

/-- Given $T \in \mathscr{F}$ and $T$-compatibility of $\Omega$ with respect to $\omega$, there
exist an expanding separation radius $\varrho_0 > 0$ and $T$-compatibility constants
$\varrho_1, C_1 > 0$ with $\varrho_1 \le \varrho_0 / 2$. -/
lemma exists_compat_small_radius {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    (hT : InFamilyF T) (hcomp : IsTCompatible T ω Ω) :
    ∃ ϱ₀ ϱ₁ C₁ : ℝ, 0 < ϱ₀ ∧ 0 < ϱ₁ ∧ 0 < C₁ ∧ ϱ₁ ≤ ϱ₀ / 2 ∧
      (∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂) ∧
      IsTCompatibleWith T ω Ω ϱ₁ C₁ := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  obtain ⟨ϱ₀, hϱ₀, _, _, hsep, _, _⟩ := exists_expanding_radius_props hV
  obtain ⟨ϱ₁, C₁, hcompat⟩ := isTCompatible_iff.mp hcomp
  obtain ⟨hϱ₁, hC₁, _, _⟩ := isTCompatibleWith_iff.mp hcompat
  have hϱ₁' : 0 < min ϱ₁ (ϱ₀ / 2) := lt_min hϱ₁ (half_pos hϱ₀)
  exact ⟨ϱ₀, min ϱ₁ (ϱ₀ / 2), C₁, hϱ₀, hϱ₁', hC₁, min_le_right _ _, hsep,
    isTCompatibleWith_mono_radius hϱ₁' (min_le_left _ _) hcompat⟩

private lemma continuous_inFamilyF {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T) :
    Continuous T :=
  let ⟨_, _, hV, hEq⟩ := inFamilyF_iff.mp hT; hEq ▸ continuous_circleMapOfCoeff hV

private lemma map_zero_inFamilyF {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T) :
    T 0 = 0 := let ⟨V, _, _, hEq⟩ := inFamilyF_iff.mp hT; hEq ▸ circleMapOfCoeff_zero V

private lemma finite_preimage_iterate_inFamilyF {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (n : ℕ) (x : UnitAddCircle) :
    {w : UnitAddCircle | T^[n] w = x}.Finite := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : {w : UnitAddCircle | (circleMapOfCoeff V)^[n + 1] w = x} =
        ⋃ i : Fin (branchCount V),
          {w : UnitAddCircle | (circleMapOfCoeff V)^[n] w = branchInv V i.1 x} := by
      ext w
      simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', Set.mem_iUnion]
      exact ⟨fun hw ↦ let ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 hw; ⟨i, hi.symm⟩,
        fun ⟨i, hi⟩ ↦ by rw [hi]; exact circleMapOfCoeff_branchInv hV i.1 x⟩
    rw [heq]; exact Set.finite_iUnion fun i ↦ ih (branchInv V i.1 x)

private lemma finite_preimage_inFamilyF {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (x : UnitAddCircle) : {w : UnitAddCircle | T w = x}.Finite := by
  simpa using finite_preimage_iterate_inFamilyF hT 1 x

private lemma natCard_preimage_iterate_circleMap {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∀ (n : ℕ) (x : UnitAddCircle),
      Nat.card {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = x} = (branchCount V) ^ n
  | 0, x => by
    have : Unique {w : UnitAddCircle // (circleMapOfCoeff V)^[0] w = x} :=
      ⟨⟨⟨x, rfl⟩⟩, fun ⟨_, hw⟩ ↦ Subtype.ext hw⟩
    simp
  | n + 1, x => by
    have _ (i : Fin (branchCount V)) :
        Finite {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = branchInv V i.1 x} :=
      (finite_preimage_iterate_inFamilyF (inFamilyF_iff.mpr ⟨V, σ, hV, rfl⟩) n _).to_subtype
    let e : {w : UnitAddCircle // (circleMapOfCoeff V)^[n + 1] w = x} ≃
        Σ i : Fin (branchCount V),
          {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = branchInv V i.1 x} :=
      { toFun := fun ⟨w, hw⟩ ↦
          let hmem : circleMapOfCoeff V ((circleMapOfCoeff V)^[n] w) = x := by
            simpa [Function.iterate_succ_apply'] using hw
          ⟨((bijOn_branchInv hV x).2.2 hmem).choose,
            ⟨w, ((bijOn_branchInv hV x).2.2 hmem).choose_spec.2.symm⟩⟩
        invFun := fun ⟨i, ⟨w, hw⟩⟩ ↦
          ⟨w, by rw [Function.iterate_succ_apply', hw]; exact circleMapOfCoeff_branchInv hV i.1 x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨i, ⟨w, hw⟩⟩ ↦ by
          have hmem : circleMapOfCoeff V ((circleMapOfCoeff V)^[n] w) = x := by
            rw [hw]; exact circleMapOfCoeff_branchInv hV i.1 x
          have hi : ((bijOn_branchInv hV x).2.2 hmem).choose = i :=
            (bijOn_branchInv hV x).injOn (Set.mem_univ _) (Set.mem_univ _)
              (((bijOn_branchInv hV x).2.2 hmem).choose_spec.2.trans hw)
          refine Sigma.ext hi ?_; generalize_proofs _; cases hi; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]; simp_rw [natCard_preimage_iterate_circleMap hV n]
    simp [pow_succ']

private lemma iterate_preorbit_val {T : UnitAddCircle → UnitAddCircle} {x : ℕ → UnitAddCircle}
    {n : ℕ} (hx : ∀ k < n, T (x (k + 1)) = x k) : ∀ j ≤ n, T^[j] (x n) = x (n - j) := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj),
      show n - j = (n - (j + 1)) + 1 by omega, hx _ (by omega)]

/-- Finite-iterate paired preimage bijection induced by $T$-compatibility: for $d(x, y) <
\varrho_1$ with $\varrho_1 \le \varrho_0 / 2$ and every $n \in \mathbb{N}$, there is a bijection
between $T^{-n}(x)$ and $T^{-n}(y)$ preserving proximity along the finite orbit and satisfying
the $T$-compatibility modulus inequality. -/
theorem exists_paired_preimage_bij {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {ϱ₀ ϱ₁ C₁ : ℝ} (hT : InFamilyF T)
    (hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    (hϱ₁_le : ϱ₁ ≤ ϱ₀ / 2) (hcompat : IsTCompatibleWith T ω Ω ϱ₁ C₁)
    {x y : UnitAddCircle} (hxy : dist x y < ϱ₁) (n : ℕ) :
    ∃ τ : {w : UnitAddCircle // T^[n] w = x} → {z : UnitAddCircle // T^[n] z = y},
      Function.Bijective τ ∧
      (∀ w : {w : UnitAddCircle // T^[n] w = x},
        (∀ j ≤ n, dist (T^[j] w.1) (T^[j] (τ w).1) ≤ dist x y ∧
          dist (T^[j] w.1) (T^[j] (τ w).1) < ϱ₁) ∧
        Ω (dist w.1 (τ w).1) + C₁ * ∑ j ∈ Finset.range n, ω (dist (T^[j] w.1) (T^[j] (τ w).1)) ≤
          Ω (dist x y)) := by
  classical
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  obtain ⟨_, _, hex, _⟩ := isTCompatibleWith_iff.mp hcompat
  let extendPre : {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = x} → ℕ → UnitAddCircle :=
    fun w k ↦ if k ≤ n then (circleMapOfCoeff V)^[n - k] w.1 else (branchInv V 0)^[k - n] w.1
  have hext_0 : ∀ w, extendPre w 0 = x := fun w ↦ by simp [extendPre, w.2]
  have hext_n : ∀ w, extendPre w n = w.1 := fun w ↦ by simp [extendPre]
  have hext_pre : ∀ w k, circleMapOfCoeff V (extendPre w (k + 1)) = extendPre w k := fun w k ↦ by
    by_cases hk : k + 1 ≤ n
    · simp only [extendPre, hk, (by omega : k ≤ n), ↓reduceIte,
        show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
    · by_cases hk0 : k ≤ n
      · obtain rfl : k = n := by omega
        simp only [extendPre, Nat.not_succ_le_self, ↓reduceIte, le_refl, Nat.sub_self,
          Function.iterate_zero, id_eq, Nat.add_sub_cancel_left, Function.iterate_one]
        exact circleMapOfCoeff_branchInv hV 0 w.1
      · simp only [extendPre, hk, hk0, ↓reduceIte,
          show k + 1 - n = (k - n) + 1 by omega, Function.iterate_succ_apply']
        exact circleMapOfCoeff_branchInv hV 0 _
  let yseq : {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = x} → ℕ → UnitAddCircle :=
    fun w ↦ (hex (extendPre w) y (hext_pre w) (by rw [hext_0]; exact hxy)).choose
  have hyseq_spec : ∀ w, yseq w 0 = y ∧
      (∀ k : ℕ, circleMapOfCoeff V (yseq w (k + 1)) = yseq w k) ∧
      (∀ k ≥ 1, dist (extendPre w k) (yseq w k) ≤ dist x y ∧
        dist (extendPre w k) (yseq w k) < ϱ₁) ∧
      (∀ k ≥ 1, Ω (dist (extendPre w k) (yseq w k)) +
        C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (extendPre w j) (yseq w j)) ≤ Ω (dist x y)) := by
    intro w
    simpa [hext_0] using
      (hex (extendPre w) y (hext_pre w) (by rw [hext_0]; exact hxy)).choose_spec.1
  let τ : {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = x} →
      {z : UnitAddCircle // (circleMapOfCoeff V)^[n] z = y} :=
    fun w ↦ ⟨yseq w n, by
      simpa [(hyseq_spec w).1] using
        iterate_preorbit_val (fun k _ ↦ (hyseq_spec w).2.1 k) n le_rfl⟩
  have hdist_all : ∀ w j, j ≤ n →
      dist ((circleMapOfCoeff V)^[j] w.1) ((circleMapOfCoeff V)^[j] (τ w).1) ≤ dist x y ∧
      dist ((circleMapOfCoeff V)^[j] w.1) ((circleMapOfCoeff V)^[j] (τ w).1) < ϱ₁ := by
    intro w j hj
    rw [show (circleMapOfCoeff V)^[j] w.1 = extendPre w (n - j) by
          simpa [hext_n] using iterate_preorbit_val (fun k _ ↦ hext_pre w k) j hj,
        show (circleMapOfCoeff V)^[j] (τ w).1 = yseq w (n - j) from
          iterate_preorbit_val (fun k _ ↦ (hyseq_spec w).2.1 k) j hj]
    rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
    · rw [h0, hext_0, (hyseq_spec w).1]; exact ⟨le_rfl, hxy⟩
    · exact (hyseq_spec w).2.2.1 (n - j) hpos
  have hinj : Function.Injective τ := fun w₁ w₂ heq ↦
    Subtype.ext (injOn_iterate_dynamicBall hsep hϱ₁_le (τ w₁).1 n
      (mem_dynamicBall_iff.mpr fun j hj ↦ by rw [dist_comm]; exact (hdist_all w₁ j hj).2)
      (mem_dynamicBall_iff.mpr fun j hj ↦ by rw [heq, dist_comm]; exact (hdist_all w₂ j hj).2)
      (w₁.2.trans w₂.2.symm))
  have _ : Fintype {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = x} :=
    (finite_preimage_iterate_inFamilyF (inFamilyF_iff.mpr ⟨V, σ, hV, rfl⟩) n x).fintype
  have _ : Fintype {z : UnitAddCircle // (circleMapOfCoeff V)^[n] z = y} :=
    (finite_preimage_iterate_inFamilyF (inFamilyF_iff.mpr ⟨V, σ, hV, rfl⟩) n y).fintype
  have hcard : Fintype.card {w : UnitAddCircle // (circleMapOfCoeff V)^[n] w = x} =
      Fintype.card {z : UnitAddCircle // (circleMapOfCoeff V)^[n] z = y} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_preimage_iterate_circleMap hV n x, natCard_preimage_iterate_circleMap hV n y]
  refine ⟨τ, (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hinj, hcard⟩,
    fun w ↦ ⟨fun j hj ↦ hdist_all w j hj, ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hw : w.1 = x := w.2; have hτ : (τ w).1 = y := (τ w).2; simp [hw, hτ]
  · have hsum_reidx :
        ∑ j ∈ Finset.range n,
          ω (dist ((circleMapOfCoeff V)^[j] w.1) ((circleMapOfCoeff V)^[j] (τ w).1)) =
        ∑ m ∈ Finset.Icc 1 n, ω (dist (extendPre w m) (yseq w m)) :=
      Finset.sum_nbij (fun j ↦ n - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega)
        (fun m hm ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨n - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [show (circleMapOfCoeff V)^[j] w.1 = extendPre w (n - j) by
                simpa [hext_n] using iterate_preorbit_val (fun k _ ↦ hext_pre w k) j hj.le,
              show (circleMapOfCoeff V)^[j] (τ w).1 = yseq w (n - j) from
                iterate_preorbit_val (fun k _ ↦ (hyseq_spec w).2.1 k) j hj.le])
    rw [hsum_reidx]; simpa [hext_n, τ] using (hyseq_spec w).2.2.2 n hn_pos

private lemma transferOp_iterate_apply_eq_subtype_sum {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f φ : C(UnitAddCircle, ℝ)) (n : ℕ) (x : UnitAddCircle)
    [Fintype {w : UnitAddCircle // T^[n] w = x}] :
    ((transferOp hT f)^[n] φ) x =
      ∑ w : {w : UnitAddCircle // T^[n] w = x}, Real.exp (birkhoffSum T f n w.1) * φ w.1 := by
  classical
  rw [transferOp_iterate_apply]
  have hfin := finite_preimage_iterate_inFamilyF hT n x
  have hsupp : (Function.support fun y : UnitAddCircle ↦
      if T^[n] y = x then Real.exp (birkhoffSum T f n y) * φ y else 0) ⊆ hfin.toFinset :=
    fun y hy ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
        Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢; exact hy.1
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact (Finset.sum_nbij (fun w : {w : UnitAddCircle // T^[n] w = x} ↦ w.1)
    (fun w _ ↦ hfin.mem_toFinset.mpr w.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hfin.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun w _ ↦ by simp [w.2])).symm

private lemma transferOpComplex_apply_eq_subtype_sum {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f : C(UnitAddCircle, ℝ)) (φ : C(UnitAddCircle, ℂ)) (x : UnitAddCircle)
    [Fintype {w : UnitAddCircle // T w = x}] :
    transferOpComplex hT f φ x =
      ∑ w : {w : UnitAddCircle // T w = x}, ((Real.exp (f w.1) : ℝ) : ℂ) * φ w.1 := by
  classical
  rw [transferOpComplex_apply, transferOpComplexFun_def]
  have hfin := finite_preimage_inFamilyF hT x
  have hsupp : (Function.support fun y : UnitAddCircle ↦
      if T y = x then ((Real.exp (f y) : ℝ) : ℂ) * φ y else 0) ⊆ hfin.toFinset :=
    fun y hy ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
        Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢; exact hy.1
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact (Finset.sum_nbij (fun w : {w : UnitAddCircle // T w = x} ↦ w.1)
    (fun w _ ↦ hfin.mem_toFinset.mpr w.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hfin.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun w _ ↦ by simp [w.2])).symm

/-! ### Elementary Bounds, Compactness, Maximum Functional, and Normalized Potential Helpers -/

private lemma dist_le_half_unitAddCircle (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  have h1 := Dynamics.dist_circleNearestLift_self (circleRep x) y
  rw [coe_circleRep, Real.dist_eq] at h1; rw [dist_comm, ← h1]
  exact Dynamics.abs_circleNearestLift_sub_le_half (circleRep x) y

private lemma abs_exp_sub_one_le (a : ℝ) : |Real.exp a - 1| ≤ |a| * Real.exp |a| := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha))]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
  · push Not at ha
    rw [abs_of_neg ha, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ha.le))]
    nlinarith [Real.add_one_le_exp a, Real.one_le_exp (by linarith : (0 : ℝ) ≤ -a)]

private lemma exists_radius_modulus_lt {Ω : ℝ → ℝ} (hΩ : IsConcaveModulus Ω)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x y : UnitAddCircle, dist x y < δ → Ω (dist x y) < ε := by
  have hΩ_lim : Tendsto Ω (𝓝[≥] 0) (𝓝 0) := by
    simpa [hΩ.map_zero] using (hΩ.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hΩ_lim) ε hε
  exact ⟨δ, hδ_pos, fun x y hxy ↦ by
    simpa [Real.dist_eq, hΩ.map_zero, abs_of_nonneg (hΩ.nonneg dist_nonneg),
      abs_of_nonneg dist_nonneg] using hδ dist_nonneg (by simpa [Real.dist_eq] using hxy)⟩

private lemma continuous_integral_continuousMap (ν : ProbabilityMeasure UnitAddCircle) :
    Continuous (fun φ : C(UnitAddCircle, ℝ) ↦ ∫ x, φ x ∂(ν : Measure UnitAddCircle)) := by
  refine Metric.continuous_iff.mpr fun φ ε hε ↦ ⟨ε, hε, fun {ψ} hψ ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub
    (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc
    |∫ x, (ψ x - φ x) ∂(ν : Measure UnitAddCircle)|
      ≤ ∫ x, |ψ x - φ x| ∂(ν : Measure UnitAddCircle) := abs_integral_le_integral_abs
    _ ≤ ∫ _x, dist ψ φ ∂(ν : Measure UnitAddCircle) :=
        integral_mono ((ψ - φ).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).abs (integrable_const _) fun x ↦ by
            rw [dist_eq_norm]; exact (ψ - φ).norm_coe_le_norm x
    _ = dist ψ φ := by simp
    _ < ε := hψ

private lemma isCompact_closure_of_bdd_equi {S : Set C(UnitAddCircle, ℝ)} {M : ℝ}
    (hM : ∀ φ ∈ S, ∀ x, |φ x| ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ φ ∈ S, ∀ x y : UnitAddCircle, dist x y < δ → |φ x - φ y| < ε) :
    IsCompact (closure S) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact UnitAddCircle ℝ
  let A : Set (UnitAddCircle →ᵇ ℝ) := e '' S
  have hA_equi : Equicontinuous ((↑) : A → UnitAddCircle → ℝ) :=
    UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦
      let ⟨δ, hδ_pos, hδ⟩ := hequi ε hε
      ⟨δ, hδ_pos, fun x y hxy ⟨_, ⟨φ, hφ, rfl⟩⟩ ↦ by
        change dist (φ x) (φ y) < ε; rw [Real.dist_eq]; exact hδ φ hφ x y hxy⟩)
  exact e.toHomeomorph.isCompact_image.mp (by
    rw [e.toHomeomorph.image_closure S]
    exact BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A
      (by rintro g x ⟨φ, hφ, rfl⟩; exact abs_le.mp (hM φ hφ x)) hA_equi)

private lemma transferOp_iterate_smul {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (c : ℝ) (φ : C(UnitAddCircle, ℝ)) (n : ℕ) :
    (transferOp hT f)^[n] (c • φ) = c • (transferOp hT f)^[n] φ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private lemma transferOp_iterate_sub {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f φ ψ : C(UnitAddCircle, ℝ)) (n : ℕ) :
    (transferOp hT f)^[n] (φ - ψ) = (transferOp hT f)^[n] φ - (transferOp hT f)^[n] ψ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_sub]

private lemma transferOp_iterate_eigen {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    {f φ : C(UnitAddCircle, ℝ)} {c : ℝ} (heig : transferOp hT f φ = c • φ) (n : ℕ) :
    (transferOp hT f)^[n] φ = c ^ n • φ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, heig, smul_smul, pow_succ]

private lemma eq_zero_of_nonneg_of_iterate_zero {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f : C(UnitAddCircle, ℝ)) {φ : C(UnitAddCircle, ℝ)}
    (hφ_nn : ∀ x, 0 ≤ φ x) {z : UnitAddCircle}
    (hz : ∀ n : ℕ, ((transferOp hT f)^[n] φ) z = 0) : φ = 0 := by
  ext y₀; change φ y₀ = 0; by_contra hne
  obtain ⟨M, _, hM⟩ := topologicallyExact_inFamilyF hT
    (isOpen_lt continuous_const φ.continuous) ⟨y₀, lt_of_le_of_ne (hφ_nn y₀) (Ne.symm hne)⟩
  obtain ⟨y, hyU, hyz⟩ := show z ∈ T^[M] '' {y : UnitAddCircle | 0 < φ y} by
    rw [hM]; exact Set.mem_univ z
  let _ : Fintype {w : UnitAddCircle // T^[M] w = z} :=
    (finite_preimage_iterate_inFamilyF hT M z).fintype
  have hsum_pos : 0 < ((transferOp hT f)^[M] φ) z := by
    rw [transferOp_iterate_apply_eq_subtype_sum hT f φ M z]
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (Real.exp_pos _).le (hφ_nn w.1))
      ⟨⟨y, hyz⟩, Finset.mem_univ _, mul_pos (Real.exp_pos _) hyU⟩
  linarith [hz M]

private noncomputable def maxVal (ψ : C(UnitAddCircle, ℝ)) : ℝ := sSup (Set.range ψ)

private lemma exists_eq_maxVal (ψ : C(UnitAddCircle, ℝ)) : ∃ x, ψ x = maxVal ψ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ψ.continuous.continuousOn
  have hbdd : BddAbove (Set.range ψ) := ⟨ψ x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ (Set.mem_univ x)⟩
  exact ⟨x₀, le_antisymm (le_csSup hbdd ⟨x₀, rfl⟩)
    (csSup_le (Set.range_nonempty ψ) (by rintro _ ⟨x, rfl⟩; exact hx₀ (Set.mem_univ x)))⟩

private lemma apply_le_maxVal (ψ : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    ψ x ≤ maxVal ψ := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ψ.continuous.continuousOn
  exact le_csSup ⟨ψ y₀, by rintro _ ⟨y, rfl⟩; exact hy₀ (Set.mem_univ y)⟩ ⟨x, rfl⟩

private lemma continuous_maxVal : Continuous maxVal := by
  refine Metric.continuous_iff.mpr fun φ ε hε ↦ ⟨ε, hε, fun {ψ} hψ ↦ ?_⟩
  have hsub : ∀ f g : C(UnitAddCircle, ℝ), maxVal f - maxVal g ≤ dist f g := fun f g ↦ by
    obtain ⟨x, hx⟩ := exists_eq_maxVal f
    have hd : f x - g x ≤ dist f g := by
      rw [dist_eq_norm]; exact (le_abs_self _).trans ((f - g).norm_coe_le_norm x)
    linarith [apply_le_maxVal g x]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨hsub ψ φ, by rw [dist_comm]; exact hsub φ ψ⟩) hψ

private noncomputable def normalizedPotential {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) (χ : ℝ) :
    C(UnitAddCircle, ℝ) :=
  ⟨fun x ↦ f x + Real.log (h x) - Real.log (h (T x)) - Real.log χ,
    ((f.continuous.add (h.continuous.log fun x ↦ (hh_pos x).ne')).sub
      ((h.continuous.comp (continuous_inFamilyF hT)).log fun _ ↦ (hh_pos _).ne')).sub
      continuous_const⟩

private noncomputable def divByFun (h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x)
    (φ : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) :=
  ⟨fun x ↦ φ x / h x, φ.continuous.div h.continuous fun x ↦ (hh_pos x).ne'⟩

private noncomputable def mulByFun (h φ : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) :=
  ⟨fun x ↦ h x * φ x, h.continuous.mul φ.continuous⟩

private lemma exp_normalizedPotential {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) {χ : ℝ} (hχ_pos : 0 < χ)
    (y : UnitAddCircle) :
    Real.exp (normalizedPotential hT f h hh_pos χ y) =
      Real.exp (f y) * h y / (h (T y) * χ) := by
  change Real.exp (f y + Real.log (h y) - Real.log (h (T y)) - Real.log χ) = _
  rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (hh_pos y),
    Real.exp_log (hh_pos (T y)), Real.exp_log hχ_pos, div_div]

private lemma mulByFun_transferOp_normalized {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) {χ : ℝ}
    (hχ_pos : 0 < χ) (φ : C(UnitAddCircle, ℝ)) :
    mulByFun h (transferOp hT (normalizedPotential hT f h hh_pos χ) (divByFun h hh_pos φ)) =
      χ⁻¹ • transferOp hT f φ := by
  let _ : ∀ x, Fintype {w : UnitAddCircle // T^[1] w = x} :=
    fun x ↦ (finite_preimage_iterate_inFamilyF hT 1 x).fintype
  ext x
  change h x * ((transferOp hT (normalizedPotential hT f h hh_pos χ))^[1]
      (divByFun h hh_pos φ) x) = χ⁻¹ * ((transferOp hT f)^[1] φ x)
  rw [transferOp_iterate_apply_eq_subtype_sum hT _ _ 1 x,
    transferOp_iterate_apply_eq_subtype_sum hT _ _ 1 x, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hTw : T w.1 = x := by simpa using w.2
  simp only [birkhoffSum_one, divByFun, ContinuousMap.coe_mk]
  rw [exp_normalizedPotential hT f h hh_pos hχ_pos w.1, hTw]
  have hhx := (hh_pos x).ne'; have hhw := (hh_pos w.1).ne'; have hχ := hχ_pos.ne'
  field_simp [hhx, hhw, hχ]

private lemma mulByFun_transferOp_normalized_iterate {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) {χ : ℝ}
    (hχ_pos : 0 < χ) (φ : C(UnitAddCircle, ℝ)) (n : ℕ) :
    mulByFun h ((transferOp hT (normalizedPotential hT f h hh_pos χ))^[n] (divByFun h hh_pos φ)) =
      (χ⁻¹) ^ n • (transferOp hT f)^[n] φ := by
  induction n with
  | zero => ext x; simp [mulByFun, divByFun, mul_div_cancel₀ _ (hh_pos x).ne']
  | succ n ih =>
    have hdiv_mul : ∀ ψ : C(UnitAddCircle, ℝ), divByFun h hh_pos (mulByFun h ψ) = ψ := fun ψ ↦ by
      ext x; simp [divByFun, mulByFun, mul_div_cancel_left₀ _ (hh_pos x).ne']
    rw [Function.iterate_succ_apply',
      ← hdiv_mul ((transferOp hT _)^[n] (divByFun h hh_pos φ)), ih,
      show divByFun h hh_pos ((χ⁻¹) ^ n • (transferOp hT f)^[n] φ) =
        (χ⁻¹) ^ n • divByFun h hh_pos ((transferOp hT f)^[n] φ) by
        ext x; simp [divByFun, mul_div_assoc],
      map_smul, show mulByFun h ((χ⁻¹) ^ n • transferOp hT _ _) =
        (χ⁻¹) ^ n • mulByFun h (transferOp hT _ _) by ext x; simp [mulByFun]; ring,
      mulByFun_transferOp_normalized hT f h hh_pos hχ_pos, smul_smul, pow_succ,
      Function.iterate_succ_apply']

private lemma transferOp_normalized_one {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) {χ : ℝ} (hχ_pos : 0 < χ)
    (hh_eig : transferOp hT f h = χ • h) :
    transferOp hT (normalizedPotential hT f h hh_pos χ) 1 = 1 := by
  have h1 := mulByFun_transferOp_normalized hT f h hh_pos hχ_pos h
  rw [show divByFun h hh_pos h = 1 by ext x; simp [divByFun, div_self (hh_pos x).ne'],
    hh_eig, smul_smul, inv_mul_cancel₀ hχ_pos.ne', one_smul] at h1
  ext x
  have hx := congrArg (fun g : C(UnitAddCircle, ℝ) ↦ g x) h1
  change h x * transferOp hT (normalizedPotential hT f h hh_pos χ) 1 x = h x at hx
  exact mul_left_cancel₀ (hh_pos x).ne' (by simpa using hx)

private lemma maxVal_transferOp_le {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    {fTilde : C(UnitAddCircle, ℝ)} (h1 : transferOp hT fTilde 1 = 1) (ψ : C(UnitAddCircle, ℝ)) :
    maxVal (transferOp hT fTilde ψ) ≤ maxVal ψ := by
  obtain ⟨x, hx⟩ := exists_eq_maxVal (transferOp hT fTilde ψ); rw [← hx]
  have hpos := transferOp_nonneg hT fTilde (φ := maxVal ψ • 1 - ψ) (fun y ↦ by
    change 0 ≤ maxVal ψ * 1 - ψ y; linarith [apply_le_maxVal ψ y]) x
  rw [map_sub, map_smul, h1] at hpos
  change 0 ≤ maxVal ψ * 1 - transferOp hT fTilde ψ x at hpos; linarith

private lemma maxVal_transferOp_iterate_antitone {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) {fTilde : C(UnitAddCircle, ℝ)} (h1 : transferOp hT fTilde 1 = 1)
    (ψ : C(UnitAddCircle, ℝ)) :
    Antitone (fun n : ℕ ↦ maxVal ((transferOp hT fTilde)^[n] ψ)) :=
  antitone_nat_of_succ_le fun _ ↦ by
    rw [Function.iterate_succ_apply']; exact maxVal_transferOp_le hT h1 _

private lemma const_of_maxVal_iterate_eq {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    {fTilde : C(UnitAddCircle, ℝ)} (h1 : transferOp hT fTilde 1 = 1) {ψ : C(UnitAddCircle, ℝ)}
    (heq : ∀ k : ℕ, maxVal ((transferOp hT fTilde)^[k] ψ) = maxVal ψ) :
    ∀ x : UnitAddCircle, ψ x = maxVal ψ := by
  intro x₀; by_contra hne
  obtain ⟨k, _, hk⟩ := topologicallyExact_inFamilyF hT
    (isOpen_lt ψ.continuous continuous_const) ⟨x₀, lt_of_le_of_ne (apply_le_maxVal ψ x₀) hne⟩
  obtain ⟨z, hz⟩ := exists_eq_maxVal ((transferOp hT fTilde)^[k] ψ); rw [heq k] at hz
  obtain ⟨y, hyU, hyz⟩ := show z ∈ T^[k] '' {y : UnitAddCircle | ψ y < maxVal ψ} by
    rw [hk]; exact Set.mem_univ z
  change ψ y < maxVal ψ at hyU
  let g : C(UnitAddCircle, ℝ) := maxVal ψ • 1 - ψ
  have hg_z : ((transferOp hT fTilde)^[k] g) z = 0 := by
    have h1k : (transferOp hT fTilde)^[k] 1 = 1 := by
      simpa using transferOp_iterate_eigen hT (c := 1) (by simpa using h1) k
    dsimp [g]; rw [transferOp_iterate_sub, transferOp_iterate_smul, h1k]
    change maxVal ψ * 1 - ((transferOp hT fTilde)^[k] ψ) z = 0; linarith
  let _ : Fintype {w : UnitAddCircle // T^[k] w = z} :=
    (finite_preimage_iterate_inFamilyF hT k z).fintype
  have hsum_pos : 0 < ((transferOp hT fTilde)^[k] g) z := by
    rw [transferOp_iterate_apply_eq_subtype_sum hT fTilde g k z]
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (Real.exp_pos _).le (by
        change 0 ≤ maxVal ψ * 1 - ψ w.1; linarith [apply_le_maxVal ψ w.1]))
      ⟨⟨y, hyz⟩, Finset.mem_univ _, mul_pos (Real.exp_pos _) (by
        change 0 < maxVal ψ * 1 - ψ y; linarith)⟩
  linarith

/-! ### Proposition `autoequacoes`: Dual Eigenmeasure, Eigenvalue, and Positive Eigenfunction -/

private lemma exists_dual_eigenmeasure {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) :
    ∃ (ν : ProbabilityMeasure UnitAddCircle) (χ : ℝ),
      0 < χ ∧
      transferDualMeasure hT f (ν : Measure UnitAddCircle) =
        ENNReal.ofReal χ • (ν : Measure UnitAddCircle) ∧
      (∀ φ : C(UnitAddCircle, ℝ),
        ∫ x, transferOp hT f φ x ∂(ν : Measure UnitAddCircle) =
          χ * ∫ x, φ x ∂(ν : Measure UnitAddCircle)) := by
  have _ : CompactSpace (ProbabilityMeasure UnitAddCircle) :=
    (compactSpace_iff_compactSpace_probabilityMeasure (X := UnitAddCircle)).mp inferInstance
  have hconv : Convex ℝ≥0
      (((↑) : ProbabilityMeasure UnitAddCircle → Measure UnitAddCircle) '' Set.univ) := by
    rintro _ ⟨μ₁, _, rfl⟩ _ ⟨μ₂, _, rfl⟩ a b _ _ hab
    let m : Measure UnitAddCircle := a • (μ₁ : Measure UnitAddCircle) +
      b • (μ₂ : Measure UnitAddCircle)
    have _ : IsProbabilityMeasure m := ⟨by
      simp only [m, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ]
      rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
    exact ⟨⟨m, inferInstance⟩, Set.mem_univ _, rfl⟩
  obtain ⟨ν, _, hν_fix⟩ := exists_isFixedPt_probabilityMeasure
    (K := (Set.univ : Set (ProbabilityMeasure UnitAddCircle)))
    (f := normalizedTransferDual hT f)
    ⟨⟨Measure.dirac 0, inferInstance⟩, Set.mem_univ _⟩
    isCompact_univ hconv (continuous_normalizedTransferDual hT f).continuousOn
    (fun _ _ ↦ Set.mem_univ _)
  let χ : ℝ := ∫ x, transferOp hT f 1 x ∂(ν : Measure UnitAddCircle)
  have hχ_pos : 0 < χ := by
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty (transferOp hT f 1).continuous.continuousOn
    calc
      0 < transferOp hT f 1 x₀ := transferOp_one_pos hT f x₀
      _ = ∫ _x, transferOp hT f 1 x₀ ∂(ν : Measure UnitAddCircle) := by simp
      _ ≤ ∫ x, transferOp hT f 1 x ∂(ν : Measure UnitAddCircle) :=
        integral_mono (integrable_const _)
          ((transferOp hT f 1).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun x ↦ hx₀ (Set.mem_univ x)
  have hint_eq : ∀ φ : C(UnitAddCircle, ℝ),
      ∫ x, transferOp hT f φ x ∂(ν : Measure UnitAddCircle) =
        χ * ∫ x, φ x ∂(ν : Measure UnitAddCircle) := fun φ ↦ by
    have hdiv := integral_normalizedTransferDual hT f ν φ
    rw [hν_fix] at hdiv; linarith [(eq_div_iff hχ_pos.ne').mp hdiv]
  have _ := transferDualMeasure_regular hT f (ν : Measure UnitAddCircle)
  have _ : IsFiniteMeasure (ENNReal.ofReal χ • (ν : Measure UnitAddCircle)) :=
    ⟨by simp [measure_univ]⟩
  refine ⟨ν, χ, hχ_pos, Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_, hint_eq⟩
  change ∫ x, φ.toContinuousMap x ∂(transferDualMeasure hT f (ν : Measure UnitAddCircle)) =
    ∫ x, φ.toContinuousMap x ∂(ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
  rw [integral_transferDualMeasure hT f (ν : Measure UnitAddCircle) φ.toContinuousMap,
    hint_eq φ.toContinuousMap, integral_smul_measure, ENNReal.toReal_ofReal hχ_pos.le,
    smul_eq_mul]

private lemma chaining_cone_bound {Ω : ℝ → ℝ} (hΩ : IsConcaveModulus Ω)
    {ϱ₁ κ : ℝ} (hϱ₁ : 0 < ϱ₁) (hκ : 0 ≤ κ)
    {φ : C(UnitAddCircle, ℝ)} (hφ_nn : ∀ x, 0 ≤ φ x)
    (hcone : ∀ x y : UnitAddCircle, dist x y < ϱ₁ → φ x ≤ φ y * Real.exp (κ * Ω (dist x y)))
    (x y : UnitAddCircle) :
    φ x ≤ φ y * Real.exp (((Nat.floor (1 / (2 * ϱ₁)) + 1 : ℕ) : ℝ) * κ * Ω (dist x y)) := by
  let L : ℕ := Nat.floor (1 / (2 * ϱ₁)) + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hstep_lt : 1 / (2 * (L : ℝ)) < ϱ₁ := by
    have hL_gt : 1 / (2 * ϱ₁) < (L : ℝ) := by
      dsimp [L]; push_cast; exact Nat.lt_floor_add_one (1 / (2 * ϱ₁))
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ϱ₁)).mp hL_gt
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))).mpr (by linarith)
  let u : ℝ := circleRep x; let v : ℝ := Dynamics.circleNearestLift u y
  have huv_abs : |v - u| = dist x y := by
    have h := Dynamics.dist_circleNearestLift_self u y
    rw [coe_circleRep, Real.dist_eq, dist_comm] at h; exact h
  let q : ℕ → ℝ := fun k ↦ u + (k : ℝ) / (L : ℝ) * (v - u)
  let p : ℕ → UnitAddCircle := fun k ↦ (q k : UnitAddCircle)
  have hp0 : p 0 = x := by
    change (q 0 : UnitAddCircle) = x; rw [show q 0 = u by simp [q], coe_circleRep]
  have hpL : p L = y := by
    change (q L : UnitAddCircle) = y
    rw [show q L = v by dsimp [q]; field_simp [hL_pos.ne']; ring, Dynamics.coe_circleNearestLift]
  have hp_step : ∀ k : ℕ, dist (p k) (p (k + 1)) = dist x y / (L : ℝ) := fun k ↦ by
    have hdiff : |q k - q (k + 1)| = dist x y / (L : ℝ) := by
      rw [show q k - q (k + 1) = -(v - u) / (L : ℝ) by
        dsimp [q]; push_cast; field_simp [hL_pos.ne']; ring,
        abs_div, abs_neg, huv_abs, abs_of_pos hL_pos]
    change dist (q k : UnitAddCircle) (q (k + 1) : UnitAddCircle) = dist x y / (L : ℝ)
    have hle_half : |q k - q (k + 1)| ≤ 1 / 2 := by
      rw [hdiff]; exact (div_le_self dist_nonneg hL_ge1).trans (dist_le_half_unitAddCircle x y)
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half hle_half, hdiff]
  have hstep_dist_lt : dist x y / (L : ℝ) < ϱ₁ :=
    ((div_le_div_of_nonneg_right (dist_le_half_unitAddCircle x y) hL_pos.le).trans_eq
      (by ring)).trans_lt hstep_lt
  have hind : ∀ k : ℕ, φ (p 0) ≤ φ (p k) * Real.exp ((k : ℝ) * κ * Ω (dist x y / (L : ℝ))) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk := hcone (p k) (p (k + 1)) (by rw [hp_step k]; exact hstep_dist_lt)
      rw [hp_step k] at hk
      calc
        φ (p 0) ≤ (φ (p (k + 1)) * Real.exp (κ * Ω (dist x y / (L : ℝ)))) *
            Real.exp ((k : ℝ) * κ * Ω (dist x y / (L : ℝ))) :=
          ih.trans (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)
        _ = φ (p (k + 1)) * Real.exp (((k + 1 : ℕ) : ℝ) * κ * Ω (dist x y / (L : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hfinal := hind L; rw [hp0, hpL] at hfinal
  have hΩ_mono := hΩ.monotoneOn (div_nonneg (dist_nonneg (x := x) (y := y)) hL_pos.le) dist_nonneg
    (div_le_self dist_nonneg hL_ge1)
  exact hfinal.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΩ_mono (mul_nonneg hL_pos.le hκ))) (hφ_nn y))

/-- Proposition `autoequacoes` (`main.tex:447-540`): the transfer operator $\mathscr{L}_f$ and its
dual share a common positive simple eigenvalue $\chi$, with a probability eigenmeasure $\nu$ and
a positive eigenfunction $h \in \mathscr{C}_\Omega(\mathbb{T})$ with $\int h \, d\nu = 1$. -/
theorem proposition_eigenproperties {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f : C(UnitAddCircle, ℝ)}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f) :
    ∃ (ν : ProbabilityMeasure UnitAddCircle) (χ : ℝ) (h : C(UnitAddCircle, ℝ)),
      0 < χ ∧ (∀ x, 0 < h x) ∧ HasModulus Ω h ∧
      ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1 ∧
      transferDualMeasure hT f (ν : Measure UnitAddCircle) =
        ENNReal.ofReal χ • (ν : Measure UnitAddCircle) ∧
      transferOp hT f h = χ • h ∧
      (∀ φ : C(UnitAddCircle, ℝ), transferOp hT f φ = χ • φ → ∃ c : ℝ, φ = c • h) := by
  obtain ⟨ν, χ, hχ_pos, hν_meas, hν_int⟩ := exists_dual_eigenmeasure hT f
  obtain ⟨ϱ₀, ϱ₁, C₁, _, hϱ₁_pos, hC₁_pos, hϱ₁_le, hsep, hcompat⟩ :=
    exists_compat_small_radius hT hcomp
  let κ : ℝ := modulusSeminorm ω f / C₁
  have hκ_nn : 0 ≤ κ := div_nonneg (modulusSeminorm_nonneg hω f) hC₁_pos.le
  let L : ℕ := Nat.floor (1 / (2 * ϱ₁)) + 1
  let M : ℝ := Real.exp ((L : ℝ) * κ * Ω (1 / 2))
  have hM_ge1 : 1 ≤ M := Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ_nn)
    (hΩ.nonneg (by norm_num)))
  let CΛ : ℝ := (L : ℝ) * κ * Real.exp (2 * (L : ℝ) * κ * Ω (1 / 2))
  have hCΛ_nn : 0 ≤ CΛ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ_nn) (Real.exp_pos _).le
  let Λ : Set C(UnitAddCircle, ℝ) :=
    {φ | (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂(ν : Measure UnitAddCircle) = 1 ∧
      ∀ x y : UnitAddCircle, dist x y < ϱ₁ → φ x ≤ φ y * Real.exp (κ * Ω (dist x y))}
  have hΛ_bound : ∀ φ ∈ Λ, ∀ x, φ x ≤ M := fun φ ⟨hφ_nn, hφ_int, hφ_cone⟩ x ↦ by
    obtain ⟨y₀, _, hy₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
    have hy₀_le1 : φ y₀ ≤ 1 :=
      calc
        φ y₀ = ∫ _z, φ y₀ ∂(ν : Measure UnitAddCircle) := by simp
        _ ≤ ∫ z, φ z ∂(ν : Measure UnitAddCircle) :=
          integral_mono (integrable_const _)
            (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun z ↦ hy₀ (Set.mem_univ z)
        _ = 1 := hφ_int
    have hΩ_le := hΩ.monotoneOn dist_nonneg (by norm_num) (dist_le_half_unitAddCircle x y₀)
    exact (chaining_cone_bound hΩ hϱ₁_pos hκ_nn hφ_nn hφ_cone x y₀).trans <|
      (mul_le_mul hy₀_le1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΩ_le
        (mul_nonneg (Nat.cast_nonneg _) hκ_nn))) (Real.exp_pos _).le zero_le_one).trans_eq
        (one_mul M)
  have hΛ_mod : ∀ φ ∈ Λ, ∀ x y, |φ x - φ y| ≤ CΛ * Ω (dist x y) := fun φ hφ x y ↦ by
    have hsub : ∀ u v, φ u - φ v ≤ CΛ * Ω (dist u v) := fun u v ↦ by
      have hchain := chaining_cone_bound hΩ hϱ₁_pos hκ_nn hφ.1 hφ.2.2 u v
      let a : ℝ := (L : ℝ) * κ * Ω (dist u v)
      have ha_nn : 0 ≤ a :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ_nn) (hΩ.nonneg dist_nonneg)
      have ha_le : a ≤ (L : ℝ) * κ * Ω (1 / 2) := mul_le_mul_of_nonneg_left
        (hΩ.monotoneOn dist_nonneg (by norm_num) (dist_le_half_unitAddCircle u v))
        (mul_nonneg (Nat.cast_nonneg _) hκ_nn)
      have hexp_le : Real.exp a - 1 ≤ a * M := by
        have h1 := abs_exp_sub_one_le a
        rw [abs_of_nonneg ha_nn, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha_nn))] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha_le) ha_nn)
      have hexp2 : M * M = Real.exp (2 * (L : ℝ) * κ * Ω (1 / 2)) := by
        dsimp [M]; rw [← Real.exp_add]; congr 1; ring
      calc
        φ u - φ v ≤ M * (a * M) := (by linarith : φ u - φ v ≤ φ v * (Real.exp a - 1)).trans
          (mul_le_mul (hΛ_bound φ hφ v) hexp_le (sub_nonneg.mpr (Real.one_le_exp ha_nn))
            (zero_le_one.trans hM_ge1))
        _ = CΛ * Ω (dist u v) := by
          dsimp only [CΛ, a]; rw [← hexp2]; ring
    exact abs_sub_le_iff.mpr ⟨hsub x y, by rw [dist_comm]; exact hsub y x⟩
  have hΛ_ne : Λ.Nonempty := ⟨1, fun _ ↦ zero_le_one, by simp, fun x y _ ↦ by
    simpa using Real.one_le_exp (mul_nonneg hκ_nn (hΩ.nonneg dist_nonneg))⟩
  have hΛ_conv : Convex ℝ Λ := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦
    ⟨fun x ↦ add_nonneg (mul_nonneg ha (hφ₁.1 x)) (mul_nonneg hb (hφ₂.1 x)), by
      change ∫ x, (a * φ₁ x + b * φ₂ x) ∂(ν : Measure UnitAddCircle) = 1
      rw [integral_add
        ((φ₁.continuous.const_mul a).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((φ₂.continuous.const_mul b).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        integral_const_mul, integral_const_mul, hφ₁.2.1, hφ₂.2.1]; linarith,
      fun x y hxy ↦ by
        change a * φ₁ x + b * φ₂ x ≤ (a * φ₁ y + b * φ₂ y) * Real.exp (κ * Ω (dist x y))
        linarith [mul_le_mul_of_nonneg_left (hφ₁.2.2 x y hxy) ha,
          mul_le_mul_of_nonneg_left (hφ₂.2.2 x y hxy) hb]⟩
  have heval_cont : ∀ x : UnitAddCircle, Continuous (fun φ : C(UnitAddCircle, ℝ) ↦ φ x) :=
    fun x ↦ Metric.continuous_iff.mpr fun φ ε hε ↦ ⟨ε, hε, fun {ψ} hψ ↦ by
      rw [Real.dist_eq]; exact ((ψ - φ).norm_coe_le_norm x).trans_lt (by rwa [← dist_eq_norm])⟩
  have hΛ_closed : IsClosed Λ := by
    have h1 : IsClosed {φ : C(UnitAddCircle, ℝ) | ∀ x, 0 ≤ φ x} := by
      rw [show {φ : C(UnitAddCircle, ℝ) | ∀ x, 0 ≤ φ x} =
          ⋂ x : UnitAddCircle, {φ : C(UnitAddCircle, ℝ) | 0 ≤ φ x} by ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (heval_cont x)
    have h3 : IsClosed {φ : C(UnitAddCircle, ℝ) |
        ∀ x y : UnitAddCircle, dist x y < ϱ₁ → φ x ≤ φ y * Real.exp (κ * Ω (dist x y))} := by
      rw [show {φ : C(UnitAddCircle, ℝ) |
          ∀ x y : UnitAddCircle, dist x y < ϱ₁ → φ x ≤ φ y * Real.exp (κ * Ω (dist x y))} =
          ⋂ (x : UnitAddCircle) (y : UnitAddCircle) (_ : dist x y < ϱ₁),
            {φ : C(UnitAddCircle, ℝ) | φ x ≤ φ y * Real.exp (κ * Ω (dist x y))} by ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_le (heval_cont x) ((heval_cont y).mul continuous_const)
    exact h1.inter ((isClosed_eq (continuous_integral_continuousMap ν) continuous_const).inter h3)
  have hΛ_compact : IsCompact Λ := by
    rw [← hΛ_closed.closure_eq]
    refine isCompact_closure_of_bdd_equi
      (fun φ hφ x ↦ by rw [abs_of_nonneg (hφ.1 x)]; exact hΛ_bound φ hφ x) fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_radius_modulus_lt hΩ (div_pos hε (by linarith : 0 < CΛ + 1))
    refine ⟨δ, hδ_pos, fun φ hφ x y hxy ↦ (hΛ_mod φ hφ x y).trans_lt ?_⟩
    exact (mul_le_mul_of_nonneg_right (by linarith) (hΩ.nonneg dist_nonneg)).trans_lt
      ((mul_lt_mul_of_pos_left (hδ x y hxy) (by linarith)).trans_eq
        (mul_div_cancel₀ ε (by linarith)))
  let 𝒯 : C(UnitAddCircle, ℝ) → C(UnitAddCircle, ℝ) := fun φ ↦ χ⁻¹ • transferOp hT f φ
  have h𝒯_maps : Set.MapsTo 𝒯 Λ Λ := fun φ hφ ↦
    ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hχ_pos.le) (transferOp_nonneg hT f hφ.1 x), by
      change ∫ x, χ⁻¹ * transferOp hT f φ x ∂(ν : Measure UnitAddCircle) = 1
      rw [integral_const_mul, hν_int φ, hφ.2.1, mul_one, inv_mul_cancel₀ hχ_pos.ne'],
      fun x y hxy ↦ by
        change χ⁻¹ * ((transferOp hT f)^[1] φ x) ≤
          χ⁻¹ * ((transferOp hT f)^[1] φ y) * Real.exp (κ * Ω (dist x y))
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hχ_pos.le)
        obtain ⟨τ, hτ_bij, hτ_prop⟩ := exists_paired_preimage_bij hT hsep hϱ₁_le hcompat hxy 1
        let _ : Fintype {w : UnitAddCircle // T^[1] w = x} :=
          (finite_preimage_iterate_inFamilyF hT 1 x).fintype
        let _ : Fintype {z : UnitAddCircle // T^[1] z = y} :=
          (finite_preimage_iterate_inFamilyF hT 1 y).fintype
        rw [transferOp_iterate_apply_eq_subtype_sum hT f φ 1 x,
          transferOp_iterate_apply_eq_subtype_sum hT f φ 1 y, Finset.sum_mul,
          ← Fintype.sum_bijective τ hτ_bij _ _ (fun _ ↦ rfl)]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        simp only [birkhoffSum_one]; obtain ⟨hw_dist, hw_sum⟩ := hτ_prop w
        have hdw_ineq : Ω (dist w.1 (τ w).1) + C₁ * ω (dist w.1 (τ w).1) ≤ Ω (dist x y) := by
          simpa using hw_sum
        have hf_le : f w.1 ≤ f (τ w).1 + κ * C₁ * ω (dist w.1 (τ w).1) := by
          have h := abs_sub_le_modulusSeminorm_mul hω hf w.1 (τ w).1
          rw [show modulusSeminorm ω f = κ * C₁ by dsimp [κ]; field_simp [hC₁_pos.ne']] at h
          linarith [(abs_sub_le_iff.mp h).1]
        have hexp_m : Real.exp (κ * C₁ * ω (dist w.1 (τ w).1)) *
            Real.exp (κ * Ω (dist w.1 (τ w).1)) =
            Real.exp (κ * (Ω (dist w.1 (τ w).1) + C₁ * ω (dist w.1 (τ w).1))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (f w.1) * φ w.1
            ≤ Real.exp (f (τ w).1) * φ (τ w).1 *
                (Real.exp (κ * C₁ * ω (dist w.1 (τ w).1)) *
                  Real.exp (κ * Ω (dist w.1 (τ w).1))) := by
              refine (mul_le_mul (Real.exp_le_exp.mpr hf_le)
                (hφ.2.2 w.1 (τ w).1 (hw_dist 0 (Nat.zero_le 1)).2)
                (hφ.1 w.1) (Real.exp_pos _).le).trans_eq ?_
              rw [Real.exp_add]; ring
          _ ≤ Real.exp (f (τ w).1) * φ (τ w).1 * Real.exp (κ * Ω (dist x y)) := by
              rw [hexp_m]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdw_ineq hκ_nn))
                (mul_nonneg (Real.exp_pos _).le (hφ.1 _))⟩
  let 𝒯Sub : C(Λ, Λ) := ⟨fun φ ↦ ⟨𝒯 φ.1, h𝒯_maps φ.2⟩,
    (((transferOp hT f).continuous.const_smul χ⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨⟨h, hh_mem⟩, hh_fix⟩ :=
    TauCeti.schauderFixedPoint_compactConvex hΛ_compact hΛ_conv hΛ_ne 𝒯Sub
  have hh_eig : transferOp hT f h = χ • h := by
    have h1 : χ⁻¹ • transferOp hT f h = h := congrArg Subtype.val hh_fix
    calc transferOp hT f h = χ • (χ⁻¹ • transferOp hT f h) := by
          rw [smul_smul, mul_inv_cancel₀ hχ_pos.ne', one_smul]
      _ = χ • h := by rw [h1]
  have hh_pos : ∀ x, 0 < h x := fun z ↦ by
    by_contra hnot
    have hz0 : h z = 0 := le_antisymm (le_of_not_gt hnot) (hh_mem.1 z)
    have hzero := eq_zero_of_nonneg_of_iterate_zero hT f hh_mem.1 fun n ↦ by
      rw [transferOp_iterate_eigen hT hh_eig n, ContinuousMap.smul_apply, smul_eq_mul, hz0,
        mul_zero]
    have hint0 : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 0 := by simp [hzero]
    linarith [hh_mem.2.1]
  have hh_mod : HasModulus Ω h := hasModulus_iff.mpr ⟨CΛ + 1, by linarith, fun x y ↦
    (hΛ_mod h hh_mem x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hΩ.nonneg dist_nonneg))⟩
  have hsimple : ∀ φ : C(UnitAddCircle, ℝ), transferOp hT f φ = χ • φ → ∃ c : ℝ, φ = c • h := by
    intro φ hφ_eig
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (divByFun h hh_pos φ).continuous.continuousOn
    let c : ℝ := φ z / h z; let φHat : C(UnitAddCircle, ℝ) := φ - c • h
    have hφHat_nn : ∀ x, 0 ≤ φHat x := fun x ↦ by
      have hmul := (le_div_iff₀ (hh_pos x)).mp (hz (Set.mem_univ x))
      change c * h x ≤ φ x at hmul; change 0 ≤ φ x - c * h x; linarith
    have hφHat_eig : transferOp hT f φHat = χ • φHat := by
      dsimp [φHat]; rw [map_sub, map_smul, hφ_eig, hh_eig, smul_sub, smul_comm]
    have hφHat_z : φHat z = 0 := by
      change φ z - (φ z / h z) * h z = 0; rw [div_mul_cancel₀ _ (hh_pos z).ne', sub_self]
    exact ⟨c, sub_eq_zero.mp (eq_zero_of_nonneg_of_iterate_zero hT f hφHat_nn fun n ↦ by
      rw [transferOp_iterate_eigen hT hφHat_eig n, ContinuousMap.smul_apply, smul_eq_mul,
        hφHat_z, mul_zero])⟩
  exact ⟨ν, χ, h, hχ_pos, hh_pos, hh_mod, hh_mem.2.1, hν_meas, hh_eig, hsimple⟩

/-! ### Unlabelled Lemma: Equicontinuity and Uniform Boundedness of Normalized Iterates -/

/-- Unlabelled Lemma (`main.tex:550-603`): for every $\phi \in C(\mathbb{T}, \mathbb{R})$, the
normalized iterate family $\{\chi^{-n} \mathscr{L}_f^n \phi\}_{n \in \mathbb{N}}$ is uniformly
bounded and uniformly equicontinuous. -/
theorem equicontinuous_and_bounded_normalized_iterates {T : UnitAddCircle → UnitAddCircle}
    {ω Ω : ℝ → ℝ} {f h : C(UnitAddCircle, ℝ)} {χ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x) (hh_eig : transferOp hT f h = χ • h)
    (φ : C(UnitAddCircle, ℝ)) :
    (∃ M : ℝ, ∀ (n : ℕ) (x : UnitAddCircle),
      |(χ⁻¹) ^ n * ((transferOp hT f)^[n] φ x)| ≤ M) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (x y : UnitAddCircle), dist x y < δ →
      |(χ⁻¹) ^ n * ((transferOp hT f)^[n] φ x) -
        (χ⁻¹) ^ n * ((transferOp hT f)^[n] φ y)| < ε) := by
  obtain ⟨ϱ₀, ϱ₁, C₁, _, hϱ₁_pos, hC₁_pos, hϱ₁_le, hsep, hcompat⟩ :=
    exists_compat_small_radius hT hcomp
  let κ : ℝ := modulusSeminorm ω f / C₁
  have hκ_nn : 0 ≤ κ := div_nonneg (modulusSeminorm_nonneg hω f) hC₁_pos.le
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuous.continuousOn
  let hmin : ℝ := h x_min; let K : ℝ := h x_max / hmin
  have hhmin_pos : 0 < hmin := hh_pos x_min
  have hK_pos : 0 < K := div_pos (hh_pos x_max) hhmin_pos
  have hL1_bound : ∀ (n : ℕ) (z : UnitAddCircle),
      (χ⁻¹) ^ n * ((transferOp hT f)^[n] 1 z) ≤ K := fun n z ↦ by
    let _ : Fintype {w : UnitAddCircle // T^[n] w = z} :=
      (finite_preimage_iterate_inFamilyF hT n z).fintype
    have hsum_le : ((transferOp hT f)^[n] 1 z) ≤ hmin⁻¹ * ((transferOp hT f)^[n] h z) := by
      rw [transferOp_iterate_apply_eq_subtype_sum hT f 1 n z,
        transferOp_iterate_apply_eq_subtype_sum hT f h n z, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have h1 : (1 : ℝ) ≤ hmin⁻¹ * h w.1 := (inv_mul_cancel₀ hhmin_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (hx_min (Set.mem_univ w.1)) (inv_nonneg.mpr hhmin_pos.le))
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
    have hiter_h : (χ⁻¹) ^ n * ((transferOp hT f)^[n] h z) = h z := by
      rw [transferOp_iterate_eigen hT hh_eig n, ContinuousMap.smul_apply, smul_eq_mul,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hχ_pos.ne', one_pow, one_mul]
    have hpow := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (inv_nonneg.mpr hχ_pos.le) n)
    have hmax_le : hmin⁻¹ * h z ≤ K := by
      dsimp [K]; rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hx_max (Set.mem_univ z)) (inv_nonneg.mpr hhmin_pos.le)
    rw [mul_left_comm, hiter_h] at hpow
    exact hpow.trans hmax_le
  constructor
  · refine ⟨‖φ‖ * K, fun n x ↦ ?_⟩
    let _ : Fintype {w : UnitAddCircle // T^[n] w = x} :=
      (finite_preimage_iterate_inFamilyF hT n x).fintype
    have hnorm_sum : |((transferOp hT f)^[n] φ x)| ≤ ‖φ‖ * ((transferOp hT f)^[n] 1 x) := by
      rw [transferOp_iterate_apply_eq_subtype_sum hT f φ n x,
        transferOp_iterate_apply_eq_subtype_sum hT f 1 n x, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ContinuousMap.one_apply, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm w.1) (Real.exp_pos _).le
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hχ_pos.le) n)]
    have h1 := mul_le_mul_of_nonneg_left hnorm_sum (pow_nonneg (inv_nonneg.mpr hχ_pos.le) n)
    rw [mul_left_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hL1_bound n x) (norm_nonneg φ))
  · intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous φ.continuous)
      (ε / (3 * K)) (div_pos hε (by positivity))
    let B : ℝ := ‖φ‖ * κ * Real.exp (κ * Ω (1 / 2)) + 1
    have hB_pos : 0 < B := by positivity
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_radius_modulus_lt hΩ (div_pos hε (by positivity :
      0 < 3 * K * B))
    refine ⟨min ϱ₁ (min δ₁ δ₂), lt_min hϱ₁_pos (lt_min hδ₁_pos hδ₂_pos), fun n x y hxy ↦ ?_⟩
    have hxy_ϱ₁ : dist x y < ϱ₁ := hxy.trans_le (min_le_left _ _)
    have hxy_δ₁ : dist x y < δ₁ := hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hΩ_lt : Ω (dist x y) < ε / (3 * K * B) :=
      hδ₂ x y (hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨τ, hτ_bij, hτ_prop⟩ := exists_paired_preimage_bij hT hsep hϱ₁_le hcompat hxy_ϱ₁ n
    let _ : Fintype {w : UnitAddCircle // T^[n] w = x} :=
      (finite_preimage_iterate_inFamilyF hT n x).fintype
    let _ : Fintype {z : UnitAddCircle // T^[n] z = y} :=
      (finite_preimage_iterate_inFamilyF hT n y).fintype
    have hdiff_sum :
        |((transferOp hT f)^[n] φ x) - ((transferOp hT f)^[n] φ y)| ≤
          (ε / (3 * K)) * ((transferOp hT f)^[n] 1 x) +
          B * Ω (dist x y) * ((transferOp hT f)^[n] 1 y) := by
      rw [transferOp_iterate_apply_eq_subtype_sum hT f φ n x,
        transferOp_iterate_apply_eq_subtype_sum hT f φ n y,
        transferOp_iterate_apply_eq_subtype_sum hT f 1 n x,
        transferOp_iterate_apply_eq_subtype_sum hT f 1 n y,
        ← Fintype.sum_bijective τ hτ_bij _ _ (fun _ ↦ rfl),
        ← Fintype.sum_bijective τ hτ_bij _ _ (fun _ ↦ rfl),
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
      obtain ⟨hw_dist, hw_sum⟩ := hτ_prop w
      have hφ_diff : |φ w.1 - φ (τ w).1| ≤ ε / (3 * K) := by
        simpa [Real.dist_eq] using (hδ₁ ((hw_dist 0 (Nat.zero_le n)).1.trans_lt hxy_δ₁)).le
      have hS_diff : |birkhoffSum T f n w.1 - birkhoffSum T f n (τ w).1| ≤ κ * Ω (dist x y) := by
        have hsum_le : ∑ j ∈ Finset.range n, ω (dist (T^[j] w.1) (T^[j] (τ w).1)) ≤
            Ω (dist x y) / C₁ := (le_div_iff₀' hC₁_pos).mpr
          (by linarith [hΩ.nonneg (dist_nonneg (x := w.1) (y := (τ w).1))])
        calc
          |birkhoffSum T f n w.1 - birkhoffSum T f n (τ w).1|
            ≤ ∑ j ∈ Finset.range n, modulusSeminorm ω f * ω (dist (T^[j] w.1) (T^[j] (τ w).1)) :=
              by rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
                 exact (Finset.abs_sum_le_sum_abs _ _).trans
                   (Finset.sum_le_sum fun j _ ↦ abs_sub_le_modulusSeminorm_mul hω hf _ _)
          _ ≤ κ * Ω (dist x y) := by
              rw [← Finset.mul_sum]
              exact (mul_le_mul_of_nonneg_left hsum_le (modulusSeminorm_nonneg hω f)).trans_eq
                (by dsimp [κ]; ring)
      have hexp_diff :
          |Real.exp (birkhoffSum T f n w.1) - Real.exp (birkhoffSum T f n (τ w).1)| ≤
            Real.exp (birkhoffSum T f n (τ w).1) *
              (κ * Real.exp (κ * Ω (1 / 2)) * Ω (dist x y)) := by
        rw [show Real.exp (birkhoffSum T f n w.1) - Real.exp (birkhoffSum T f n (τ w).1) =
            Real.exp (birkhoffSum T f n (τ w).1) *
              (Real.exp (birkhoffSum T f n w.1 - birkhoffSum T f n (τ w).1) - 1) by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel],
          abs_mul, abs_of_pos (Real.exp_pos _)]
        have hΩ_le := hΩ.monotoneOn dist_nonneg (by norm_num) (dist_le_half_unitAddCircle x y)
        refine mul_le_mul_of_nonneg_left ((abs_exp_sub_one_le _).trans ?_) (Real.exp_pos _).le
        exact (mul_le_mul hS_diff
          (Real.exp_le_exp.mpr (hS_diff.trans (mul_le_mul_of_nonneg_left hΩ_le hκ_nn)))
          (Real.exp_pos _).le (mul_nonneg hκ_nn (hΩ.nonneg dist_nonneg))).trans_eq (by ring)
      rw [show Real.exp (birkhoffSum T f n w.1) * φ w.1 -
            Real.exp (birkhoffSum T f n (τ w).1) * φ (τ w).1 =
          Real.exp (birkhoffSum T f n w.1) * (φ w.1 - φ (τ w).1) +
            (Real.exp (birkhoffSum T f n w.1) - Real.exp (birkhoffSum T f n (τ w).1)) *
              φ (τ w).1 by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _), ContinuousMap.one_apply, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right hφ_diff (Real.exp_pos _).le
      · rw [abs_mul, ContinuousMap.one_apply, mul_one]
        exact (mul_le_mul hexp_diff (φ.norm_coe_le_norm _) (abs_nonneg _)
          (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg hκ_nn (Real.exp_pos _).le) (hΩ.nonneg dist_nonneg)))).trans
          (by rw [show Real.exp (birkhoffSum T f n (τ w).1) *
                (κ * Real.exp (κ * Ω (1 / 2)) * Ω (dist x y)) * ‖φ‖ =
                (‖φ‖ * κ * Real.exp (κ * Ω (1 / 2))) * Ω (dist x y) *
                Real.exp (birkhoffSum T f n (τ w).1) by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (hΩ.nonneg dist_nonneg))
                (Real.exp_pos _).le)
    have hpow_nn : 0 ≤ (χ⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr hχ_pos.le) n
    rw [← mul_sub, abs_mul, abs_of_nonneg hpow_nn]
    calc
      (χ⁻¹) ^ n * |((transferOp hT f)^[n] φ x) - ((transferOp hT f)^[n] φ y)|
        ≤ (ε / (3 * K)) * K + B * Ω (dist x y) * K := by
          have h1 := mul_le_mul_of_nonneg_left hdiff_sum hpow_nn
          rw [mul_add, mul_left_comm ((χ⁻¹) ^ n), mul_left_comm ((χ⁻¹) ^ n)] at h1
          exact h1.trans (add_le_add
            (mul_le_mul_of_nonneg_left (hL1_bound n x) (by positivity))
            (mul_le_mul_of_nonneg_left (hL1_bound n y)
              (mul_nonneg hB_pos.le (hΩ.nonneg dist_nonneg))))
      _ < (ε / (3 * K)) * K + B * (ε / (3 * K * B)) * K := by gcongr
      _ = 2 / 3 * ε := by field_simp [hK_pos.ne', hB_pos.ne']; ring
      _ < ε := by linarith

/-! ### Proposition `convergence of iterates`: Uniform Convergence to $(\int \phi \, d\nu) h$ -/

/-- Proposition `convergence of iterates` (`main.tex:606-637`): assuming $\int h \, d\nu = 1$,
for every $\phi \in C(\mathbb{T}, \mathbb{R})$ the normalized iterates
$\chi^{-n} \mathscr{L}_f^n \phi$ converge uniformly on $\mathbb{T}$ to $(\int \phi \, d\nu) h$. -/
theorem proposition_convergence_of_iterates {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h)
    (φ : C(UnitAddCircle, ℝ)) :
    Tendsto (fun n : ℕ ↦ (χ⁻¹) ^ n • (transferOp hT f)^[n] φ) atTop
      (𝓝 ((∫ x, φ x ∂(ν : Measure UnitAddCircle)) • h)) := by
  let u : ℕ → C(UnitAddCircle, ℝ) := fun n ↦ (χ⁻¹) ^ n • (transferOp hT f)^[n] φ
  let L : C(UnitAddCircle, ℝ) := (∫ x, φ x ∂(ν : Measure UnitAddCircle)) • h
  let fTilde : C(UnitAddCircle, ℝ) := normalizedPotential hT f h hh_pos χ
  have hfTilde1 : transferOp hT fTilde 1 = 1 :=
    transferOp_normalized_one hT f h hh_pos hχ_pos hh_eig
  have hν_int : ∀ ψ : C(UnitAddCircle, ℝ),
      ∫ x, transferOp hT f ψ x ∂(ν : Measure UnitAddCircle) =
        χ * ∫ x, ψ x ∂(ν : Measure UnitAddCircle) := fun ψ ↦ by
    rw [← integral_transferDualMeasure hT f (ν : Measure UnitAddCircle) ψ, hν_eig,
      integral_smul_measure, ENNReal.toReal_ofReal hχ_pos.le, smul_eq_mul]
  have hu_int : ∀ n : ℕ, ∫ x, u n x ∂(ν : Measure UnitAddCircle) =
      ∫ x, φ x ∂(ν : Measure UnitAddCircle) := by
    intro n; induction n with
    | zero => simp [u]
    | succ n ih =>
      have hstep : u (n + 1) = χ⁻¹ • transferOp hT f (u n) := by
        change (χ⁻¹) ^ (n + 1) • (transferOp hT f)^[n + 1] φ =
          χ⁻¹ • transferOp hT f ((χ⁻¹) ^ n • (transferOp hT f)^[n] φ)
        rw [Function.iterate_succ_apply', map_smul, smul_smul, pow_succ']
      rw [hstep]
      change ∫ x, χ⁻¹ * transferOp hT f (u n) x ∂(ν : Measure UnitAddCircle) = _
      rw [integral_const_mul, hν_int (u n), ih, ← mul_assoc, inv_mul_cancel₀ hχ_pos.ne', one_mul]
  have hdiv_cont : Continuous (divByFun h hh_pos) := by
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
    refine Metric.continuous_iff.mpr fun ψ₁ ε hε ↦
      ⟨ε * h x₀, mul_pos hε (hh_pos x₀), fun {ψ₂} hψ ↦ ?_⟩
    rw [dist_eq_norm] at hψ ⊢
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun x ↦ ?_
    change |ψ₂ x / h x - ψ₁ x / h x| < ε
    rw [← sub_div, abs_div, abs_of_pos (hh_pos x)]
    exact (div_le_div₀ (norm_nonneg _) ((ψ₂ - ψ₁).norm_coe_le_norm x) (hh_pos x₀)
      (hx₀ (Set.mem_univ x))).trans_lt
      ((div_lt_div_of_pos_right hψ (hh_pos x₀)).trans_eq
        (mul_div_cancel_right₀ ε (hh_pos x₀).ne'))
  have hiter_cont : ∀ m : ℕ, Continuous ((transferOp hT fTilde)^[m]) := fun m ↦ by
    induction m with
    | zero => simpa using continuous_id
    | succ m ihm => rw [Function.iterate_succ']; exact (transferOp hT fTilde).continuous.comp ihm
  have hsubseq_limit : ∀ (ns : ℕ → ℕ) (φ_inf : C(UnitAddCircle, ℝ)),
      StrictMono ns → Tendsto (fun j ↦ u (ns j)) atTop (𝓝 φ_inf) → φ_inf = L := by
    intro ns φ_inf hns_mono htend
    have hdiv_u : ∀ n : ℕ, divByFun h hh_pos (u n) =
        (transferOp hT fTilde)^[n] (divByFun h hh_pos φ) := fun n ↦ by
      ext x
      have hmul := congrArg (fun g : C(UnitAddCircle, ℝ) ↦ g x)
        (mulByFun_transferOp_normalized_iterate hT f h hh_pos hχ_pos φ n)
      change h x * ((transferOp hT fTilde)^[n] (divByFun h hh_pos φ) x) = u n x at hmul
      change u n x / h x = _; rw [← hmul, mul_div_cancel_left₀ _ (hh_pos x).ne']
    have htend_div : Tendsto (fun j ↦ (transferOp hT fTilde)^[ns j] (divByFun h hh_pos φ))
        atTop (𝓝 (divByFun h hh_pos φ_inf)) := by
      have hcomp' : Tendsto (fun j ↦ divByFun h hh_pos (u (ns j))) atTop
          (𝓝 (divByFun h hh_pos φ_inf)) := (hdiv_cont.tendsto φ_inf).comp htend
      simpa [hdiv_u] using hcomp'
    have hmax_eq : ∀ k : ℕ, maxVal ((transferOp hT fTilde)^[k] (divByFun h hh_pos φ_inf)) =
        maxVal (divByFun h hh_pos φ_inf) := fun k ↦
      le_antisymm
        (maxVal_transferOp_iterate_antitone hT hfTilde1 (divByFun h hh_pos φ_inf) (Nat.zero_le k))
        (le_of_tendsto_of_tendsto
          ((continuous_maxVal.tendsto _).comp (htend_div.comp (tendsto_add_atTop_nat k)))
          (((continuous_maxVal.comp (hiter_cont k)).tendsto _).comp htend_div)
          (Eventually.of_forall fun j ↦ by
            dsimp only [Function.comp_apply]
            rw [← Function.iterate_add_apply]
            exact maxVal_transferOp_iterate_antitone hT hfTilde1 (divByFun h hh_pos φ)
              (by rw [add_comm j k]; exact hns_mono.add_le_nat k j)))
    have hconst := const_of_maxVal_iterate_eq hT hfTilde1 hmax_eq
    let c : ℝ := maxVal (divByFun h hh_pos φ_inf)
    have hφ_inf_eq : φ_inf = c • h := by
      ext x; have hx := hconst x; change φ_inf x / h x = c at hx
      change φ_inf x = c * h x; rw [← hx, div_mul_cancel₀ _ (hh_pos x).ne']
    have hint_lim : ∫ x, φ_inf x ∂(ν : Measure UnitAddCircle) =
        ∫ x, φ x ∂(ν : Measure UnitAddCircle) := by
      have ht : Tendsto (fun j ↦ ∫ x, u (ns j) x ∂(ν : Measure UnitAddCircle)) atTop
          (𝓝 (∫ x, φ_inf x ∂(ν : Measure UnitAddCircle))) :=
        ((continuous_integral_continuousMap ν).tendsto φ_inf).comp htend
      simp_rw [hu_int] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
    have hc_eq : c = ∫ x, φ x ∂(ν : Measure UnitAddCircle) := by
      rw [hφ_inf_eq] at hint_lim
      change ∫ x, c * h x ∂(ν : Measure UnitAddCircle) = _ at hint_lim
      rw [integral_const_mul, hh_int, mul_one] at hint_lim; exact hint_lim
    rw [hφ_inf_eq, hc_eq]
  obtain ⟨⟨M, hM⟩, hequi⟩ :=
    equicontinuous_and_bounded_normalized_iterates hT hω hΩ hcomp hf hχ_pos hh_pos hh_eig φ
  have hK_compact : IsCompact (closure (Set.range u)) := isCompact_closure_of_bdd_equi
    (by rintro _ ⟨n, rfl⟩ x; exact hM n x)
    (fun ε hε ↦ let ⟨δ, hδ_pos, hδ⟩ := hequi ε hε
      ⟨δ, hδ_pos, by rintro _ ⟨n, rfl⟩ x y hxy; exact hδ n x y hxy⟩)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε_pos, hfar⟩ := hnot
  let ns : ℕ → ℕ := Nat.rec (hfar 0).choose (fun _ prev ↦ (hfar (prev + 1)).choose)
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun j ↦ by
    have := (hfar (ns j + 1)).choose_spec.1; change ns j < (hfar (ns j + 1)).choose; omega
  have hns_far : ∀ j : ℕ, ε ≤ dist (u (ns j)) L := fun j ↦ by
    cases j with
    | zero => exact (hfar 0).choose_spec.2
    | succ j => exact (hfar (ns j + 1)).choose_spec.2
  obtain ⟨φ_inf, _, ks, hks_mono, htend⟩ :=
    hK_compact.isSeqCompact fun j ↦ subset_closure ⟨ns j, rfl⟩
  have hφ_eq := hsubseq_limit (ns ∘ ks) φ_inf (hns_mono.comp hks_mono) htend
  subst hφ_eq
  have hdist_zero : Tendsto (fun m ↦ dist (u (ns (ks m))) L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ dist (u (ns (ks m))) L) atTop (𝓝 (dist L L)) :=
      ((continuous_id.dist (continuous_const (y := L))).tendsto L).comp htend
    simpa [dist_self] using h1
  linarith [ge_of_tendsto hdist_zero (Eventually.of_forall fun m ↦ hns_far (ks m))]

/-! ### Proposition `final teorema inicial`: Spectral Maximality on $C(\mathbb{T}, \mathbb{C})$ -/

/-- Proposition `final teorema inicial` (`main.tex:642-658`): when acting on
$C(\mathbb{T}, \mathbb{C})$, $\mathscr{L}_f$ has no eigenvalue of modulus greater than $\chi$,
and its only eigenvalue of modulus $\chi$ is $\chi$ itself. -/
theorem proposition_eigenvalue_maximality {T : UnitAddCircle → UnitAddCircle}
    {f h : C(UnitAddCircle, ℝ)} {χ : ℝ}
    (hT : InFamilyF T) (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_eig : transferOp hT f h = χ • h)
    {c : ℂ} {φ : C(UnitAddCircle, ℂ)} (hφ_ne : φ ≠ 0)
    (hφ_eig : transferOpComplex hT f φ = c • φ) :
    ‖c‖ ≤ χ ∧ (‖c‖ = χ → c = (χ : ℂ)) := by
  let fTilde : C(UnitAddCircle, ℝ) := normalizedPotential hT f h hh_pos χ
  have hfTilde1 : transferOp hT fTilde 1 = 1 :=
    transferOp_normalized_one hT f h hh_pos hχ_pos hh_eig
  let ψ : C(UnitAddCircle, ℂ) :=
    ⟨fun x ↦ φ x / ((h x : ℝ) : ℂ),
      φ.continuous.div (Complex.continuous_ofReal.comp h.continuous) fun x ↦
        Complex.ofReal_ne_zero.mpr (hh_pos x).ne'⟩
  let lam : ℂ := c / (χ : ℂ)
  have hψ_eig : transferOpComplex hT fTilde ψ = lam • ψ := by
    let _ : ∀ x, Fintype {w : UnitAddCircle // T w = x} := fun x ↦
      (finite_preimage_inFamilyF hT x).fintype
    ext x; rw [transferOpComplex_apply_eq_subtype_sum hT fTilde ψ x]
    have hφx := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ g x) hφ_eig
    rw [transferOpComplex_apply_eq_subtype_sum hT f φ x] at hφx
    change ∑ w : {w : UnitAddCircle // T w = x},
        ((Real.exp (fTilde w.1) : ℝ) : ℂ) * (φ w.1 / (h w.1 : ℂ)) = lam * (φ x / (h x : ℂ))
    have hhx : (h x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh_pos x).ne'
    have hχc : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ_pos.ne'
    have hterm : ∀ w : {w : UnitAddCircle // T w = x},
        ((Real.exp (fTilde w.1) : ℝ) : ℂ) * (φ w.1 / (h w.1 : ℂ)) =
          ((h x : ℂ) * (χ : ℂ))⁻¹ * (((Real.exp (f w.1) : ℝ) : ℂ) * φ w.1) := fun w ↦ by
      rw [exp_normalizedPotential hT f h hh_pos hχ_pos w.1, w.2]; push_cast
      have hhw : (h w.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh_pos w.1).ne'
      field_simp [hhx, hhw, hχc]
    simp_rw [hterm]; rw [← Finset.mul_sum, hφx]
    change ((h x : ℂ) * (χ : ℂ))⁻¹ * (c * φ x) = (c / (χ : ℂ)) * (φ x / (h x : ℂ))
    field_simp [hhx, hχc]
  let absψ : C(UnitAddCircle, ℝ) := ⟨fun x ↦ ‖ψ x‖, ψ.continuous.norm⟩
  have hM_pos : 0 < maxVal absψ := by
    obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne (by ext x; exact hall x)
    exact (show 0 < absψ x₀ by
      change 0 < ‖φ x₀ / (h x₀ : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hh_pos x₀).le]
      exact div_pos (norm_pos_iff.mpr hx₀) (hh_pos x₀)).trans_le (apply_le_maxVal absψ x₀)
  have hnorm_le : ∀ x : UnitAddCircle, ‖lam‖ * absψ x ≤ transferOp hT fTilde absψ x := fun x ↦ by
    let _ : Fintype {w : UnitAddCircle // T w = x} := (finite_preimage_inFamilyF hT x).fintype
    let _ : Fintype {w : UnitAddCircle // T^[1] w = x} :=
      (finite_preimage_iterate_inFamilyF hT 1 x).fintype
    have hx := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ ‖g x‖) hψ_eig
    rw [transferOpComplex_apply_eq_subtype_sum hT fTilde ψ x] at hx
    change ‖∑ w : {w : UnitAddCircle // T w = x},
      ((Real.exp (fTilde w.1) : ℝ) : ℂ) * ψ w.1‖ = ‖lam * ψ x‖ at hx
    rw [norm_mul] at hx; change ‖lam‖ * ‖ψ x‖ ≤ (transferOp hT fTilde)^[1] absψ x
    rw [← hx, transferOp_iterate_apply_eq_subtype_sum hT fTilde absψ 1 x]
    exact (norm_sum_le _ _).trans_eq (Fintype.sum_equiv (Equiv.refl _) _ _ fun w ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp [birkhoffSum_one, absψ])
  have hlam_le1 : ‖lam‖ ≤ 1 := by
    obtain ⟨x₀, hx₀⟩ := exists_eq_maxVal absψ
    have h1 := (hnorm_le x₀).trans
      ((apply_le_maxVal _ x₀).trans (maxVal_transferOp_le hT hfTilde1 _))
    rw [hx₀] at h1; nlinarith
  have hc_le : ‖c‖ ≤ χ := by
    have hnorml : ‖lam‖ = ‖c‖ / χ := by
      dsimp [lam]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hχ_pos.le]
    rw [hnorml] at hlam_le1; exact (div_le_one hχ_pos).mp hlam_le1
  refine ⟨hc_le, fun hc_eq ↦ ?_⟩
  have hlam_norm : ‖lam‖ = 1 := by
    dsimp [lam]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hχ_pos.le, hc_eq, div_self hχ_pos.ne']
  have habs_le_iter : ∀ (k : ℕ) (x : UnitAddCircle),
      absψ x ≤ ((transferOp hT fTilde)^[k] absψ) x := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro x
      have h1 : absψ x ≤ transferOp hT fTilde absψ x := by simpa [hlam_norm] using hnorm_le x
      have h2 := transferOp_nonneg hT fTilde (φ := (transferOp hT fTilde)^[k] absψ - absψ)
        (fun y ↦ sub_nonneg.mpr (ih y)) x
      rw [map_sub] at h2; rw [Function.iterate_succ_apply']
      change 0 ≤ transferOp hT fTilde ((transferOp hT fTilde)^[k] absψ) x -
        transferOp hT fTilde absψ x at h2; linarith
  have habs_const : ∀ x : UnitAddCircle, ‖ψ x‖ = maxVal absψ :=
    const_of_maxVal_iterate_eq hT hfTilde1 fun k ↦
      le_antisymm (maxVal_transferOp_iterate_antitone hT hfTilde1 absψ (Nat.zero_le k))
        (let ⟨x₀, hx₀⟩ := exists_eq_maxVal absψ
         hx₀ ▸ (habs_le_iter k x₀).trans (apply_le_maxVal _ x₀))
  let M : ℝ := maxVal absψ; let v : ℂ := lam * ψ 0
  let _ : Fintype {w : UnitAddCircle // T w = 0} := (finite_preimage_inFamilyF hT 0).fintype
  let _ : Fintype {w : UnitAddCircle // T^[1] w = 0} :=
    (finite_preimage_iterate_inFamilyF hT 1 0).fintype
  have hv_norm : ‖v‖ = M := by dsimp [v]; rw [norm_mul, hlam_norm, one_mul, habs_const 0]
  have hsum_v : ∑ w : {w : UnitAddCircle // T w = 0},
      ((Real.exp (fTilde w.1) : ℝ) : ℂ) * ψ w.1 = v := by
    have h0 := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ g 0) hψ_eig
    rwa [transferOpComplex_apply_eq_subtype_sum hT fTilde ψ 0] at h0
  have hsum_one : ∑ w : {w : UnitAddCircle // T w = 0}, Real.exp (fTilde w.1) = 1 := by
    have h0 := congrArg (fun g : C(UnitAddCircle, ℝ) ↦ g 0) hfTilde1
    change ((transferOp hT fTilde)^[1] 1 0) = 1 at h0
    rw [transferOp_iterate_apply_eq_subtype_sum hT fTilde 1 1 0] at h0
    exact (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ by simp [birkhoffSum_one]).trans h0
  have hre_sum : ∑ w : {w : UnitAddCircle // T w = 0},
      Real.exp (fTilde w.1) * (starRingEnd ℂ v * ψ w.1).re = M ^ 2 := by
    have hmul := congrArg (fun z : ℂ ↦ (starRingEnd ℂ v * z).re) hsum_v
    rw [Finset.mul_sum, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, hv_norm] at hmul
    exact (Finset.sum_congr rfl fun w _ ↦ by
      rw [← Complex.re_ofReal_mul]; congr 1; ring).trans hmul
  have hsq_zero : ∑ w : {w : UnitAddCircle // T w = 0},
      Real.exp (fTilde w.1) * ‖v - ψ w.1‖ ^ 2 = 0 := by
    have hident : ∀ w : {w : UnitAddCircle // T w = 0},
        ‖v - ψ w.1‖ ^ 2 = 2 * (M ^ 2 - (starRingEnd ℂ v * ψ w.1).re) := fun w ↦ by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hv2 := (hsq v).symm.trans (by rw [hv_norm])
      have hw2 := (hsq (ψ w.1)).symm.trans (by rw [habs_const w.1])
      rw [hsq (v - ψ w.1)]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    simp_rw [hident]
    calc
      ∑ w : {w : UnitAddCircle // T w = 0},
          Real.exp (fTilde w.1) * (2 * (M ^ 2 - (starRingEnd ℂ v * ψ w.1).re))
        = 2 * (M ^ 2 * ∑ w : {w : UnitAddCircle // T w = 0}, Real.exp (fTilde w.1) -
            ∑ w : {w : UnitAddCircle // T w = 0},
              Real.exp (fTilde w.1) * (starRingEnd ℂ v * ψ w.1).re) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hsum_one, hre_sum]; ring
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).mp hsq_zero
  have hv_eq_ψ0 : v = ψ 0 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hterm_zero ⟨0, map_zero_inFamilyF hT⟩ (Finset.mem_univ _))).resolve_left
      (Real.exp_pos _).ne')))
  have hψ0_ne : ψ 0 ≠ 0 := fun h0 ↦ by have := habs_const 0; rw [h0, norm_zero] at this; linarith
  exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hχ_pos.ne')).mp
    (mul_right_cancel₀ hψ0_ne (by simpa [v] using hv_eq_ψ0))

/-! ### Theorem 1 (`t:Theorem 1`): Ruelle–Perron–Frobenius Theorem -/

/-- Theorem 1 (`t:Theorem 1`, `main.tex:208-217`): Ruelle–Perron–Frobenius theorem for expanding
circle maps $T \in \mathscr{F}$ with an indifferent fixed point and a $T$-compatible pair of
concave moduli $(\omega, \Omega)$. -/
theorem theorem_1_ruelle_perron_frobenius {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f : C(UnitAddCircle, ℝ)}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f) :
    ∃ (ν : ProbabilityMeasure UnitAddCircle) (χ : ℝ) (h : C(UnitAddCircle, ℝ)),
      0 < χ ∧ (∀ x, 0 < h x) ∧ HasModulus Ω h ∧
      ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1 ∧
      transferDualMeasure hT f (ν : Measure UnitAddCircle) =
        ENNReal.ofReal χ • (ν : Measure UnitAddCircle) ∧
      transferOp hT f h = χ • h ∧
      (∀ ψ : C(UnitAddCircle, ℝ), transferOp hT f ψ = χ • ψ → ∃ a : ℝ, ψ = a • h) ∧
      (∀ (c : ℂ) (ψ : C(UnitAddCircle, ℂ)), ψ ≠ 0 →
        transferOpComplex hT f ψ = c • ψ → χ ≤ ‖c‖ → c = (χ : ℂ)) ∧
      (∀ ψ : C(UnitAddCircle, ℝ),
        Tendsto (fun n : ℕ ↦ (χ⁻¹) ^ n • (transferOp hT f)^[n] ψ) atTop
          (𝓝 ((∫ x, ψ x ∂(ν : Measure UnitAddCircle)) • h))) := by
  obtain ⟨ν, χ, h, hχ_pos, hh_pos, hh_mod, hh_int, hν_meas, hh_eig, hsimple⟩ :=
    proposition_eigenproperties hT hω hΩ hcomp hf
  refine ⟨ν, χ, h, hχ_pos, hh_pos, hh_mod, hh_int, hν_meas, hh_eig, hsimple,
    fun c ψ hψ_ne hψ_eig hc_ge ↦ ?_,
    fun ψ ↦ proposition_convergence_of_iterates hT hω hΩ hcomp hf hχ_pos hh_pos hh_int
      hν_meas hh_eig ψ⟩
  obtain ⟨hc_le, hc_eq⟩ := proposition_eigenvalue_maximality hT hχ_pos hh_pos hh_eig hψ_ne hψ_eig
  exact hc_eq (le_antisymm hc_le hc_ge)

end Papers.arxiv_2111_12882
