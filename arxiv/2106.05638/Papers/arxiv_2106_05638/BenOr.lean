module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Clopen
public import Papers.arxiv_2106_05638.Defs
import CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalCoercive
import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.Basis
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Topological Lower Bounds for Algebraic Computation Trees (Ben-Or 1983, `main.tex:708`)

Formalizes the real-algebraic topological lower bound used in Section 5 (`main.tex:708`) on
standard Lean axioms by combining `CslibFrontier`'s deformed-potential critical-point theorem
(`MvPolynomial.CriticalSystem.exists_deformedPolynomial_critical_subseq_in_clopen`) and pure-power
quotient basis (`MvPolynomial.PurePower.normalBasis`) with real-analytic continuation:
- `card_clopen_le_pow`: a nonnegative polynomial `F : MvPolynomial (Fin N) ℝ` of degree `≤ ell`
  (`1 ≤ ell`, `Even (ell + 1)`) has at most `ell ^ N` pairwise disjoint nonempty clopen subsets
  in its real zero locus `{x // eval x F = 0}`.
- `ben_or_open_bound`: an algebraic computation tree `T : AlgCompTree Bool m` of depth `≤ H`
  returning `false` on `M` pairwise disjoint nonempty open sets `U_j` whose frontiers lie in
  `closure YesSet` (where `T` returns `true`) satisfies `M ≤ 3 ^ H * 5 ^ (m + 3 * H)`.
-/

namespace Papers.arxiv_2106_05638

open Filter MvPolynomial Topology

public section

/-- Depth (maximum root-to-leaf path length) of an algebraic computation tree. -/
@[expose] def AlgCompTree.depth {α : Type} : {m : ℕ} → AlgCompTree α m → ℕ
  | _, .leaf _ => 0
  | _, .compute _ next => next.depth + 1
  | _, .branch _ lt eq gt => max lt.depth (max eq.depth gt.depth) + 1

/-! ### Part 1: Clopen component bound for real polynomial zero sets (`card_clopen_le_pow`) -/

private theorem exists_common_critical_subseq {N M ell : ℕ} (hell : 1 ≤ ell) (he : Even (ell + 1))
    (F : MvPolynomial (Fin N) ℝ) (hF : ∀ x, 0 ≤ MvPolynomial.eval x F)
    (C : Fin M → Set {x : Fin N → ℝ // MvPolynomial.eval x F = 0})
    (hClopen : ∀ j, IsClopen (C j)) (hNe : ∀ j, (C j).Nonempty) :
    ∀ k : ℕ, (hkM : k ≤ M) →
      ∃ (u : ℕ → ℝ) (x : Fin k → ℕ → (Fin N → ℝ))
        (z : Fin k → {p : Fin N → ℝ // MvPolynomial.eval p F = 0}),
        (∀ m, 0 ≤ u m) ∧ Tendsto u atTop atTop ∧
        (∀ j : Fin k, z j ∈ C ⟨j.1, lt_of_lt_of_le j.2 hkM⟩) ∧
        (∀ j : Fin k, Tendsto (x j) atTop (𝓝 (z j).val)) ∧
        (∀ j : Fin k, ∀ᶠ m in atTop, ∀ i : Fin N,
          aeval (x j m) (CriticalSystem.criticalLower ell (fun _ ↦ 0) (u m) F i) =
            x j m i ^ ell) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun m ↦ (m : ℝ), Fin.elim0, Fin.elim0, fun m ↦ Nat.cast_nonneg m,
      tendsto_natCast_atTop_atTop, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    intro hkM
    obtain ⟨u, x, z, hu0, huTop, hzC, hxLim, hxCrit⟩ := ih (Nat.le_of_succ_le hkM)
    let jLast : Fin M := ⟨k, hkM⟩
    obtain ⟨y, zNew, φ, hzNewC, hφMono, hyLim, hyCrit⟩ :=
      CriticalSystem.exists_deformedPolynomial_critical_subseq_in_clopen ell hell he
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl) F hF (C jLast) (hClopen jLast) (hNe jLast) hu0 huTop
    have hφTop : Tendsto φ atTop atTop := hφMono.tendsto_atTop
    refine ⟨u ∘ φ,
      fun j ↦ if h : j.1 < k then x ⟨j.1, h⟩ ∘ φ else y ∘ φ,
      fun j ↦ if h : j.1 < k then z ⟨j.1, h⟩ else zNew,
      fun m ↦ hu0 (φ m), huTop.comp hφTop, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases h : j.1 < k
      · simp only [h, ↓reduceDIte]; exact hzC ⟨j.1, h⟩
      · simp only [h, ↓reduceDIte]
        have hval : j.1 = k := by omega
        have hjk : (⟨j.1, lt_of_lt_of_le j.2 hkM⟩ : Fin M) = jLast := Fin.ext hval
        rw [hjk]; exact hzNewC
    · by_cases h : j.1 < k
      · simp only [h, ↓reduceDIte]; exact (hxLim ⟨j.1, h⟩).comp hφTop
      · simp only [h, ↓reduceDIte]; exact hyLim
    · by_cases h : j.1 < k
      · simp only [h, ↓reduceDIte]; exact hφTop.eventually (hxCrit ⟨j.1, h⟩)
      · simp only [h, ↓reduceDIte]; exact hyCrit

/-- **Milnor–Thom / Pure-Power Clopen Bound**: For any nonnegative polynomial
`F : MvPolynomial (Fin N) ℝ` with `F.totalDegree ≤ ell`, `1 ≤ ell`, and `Even (ell + 1)`,
any pairwise disjoint family of `M` nonempty clopen subsets of `{x // eval x F = 0}` satisfies
`M ≤ ell ^ N`. -/
theorem card_clopen_le_pow {N M ell : ℕ} (hell : 1 ≤ ell) (he : Even (ell + 1))
    (F : MvPolynomial (Fin N) ℝ) (hF : ∀ x, 0 ≤ MvPolynomial.eval x F)
    (hdeg : F.totalDegree ≤ ell)
    (C : Fin M → Set {x : Fin N → ℝ // MvPolynomial.eval x F = 0})
    (hClopen : ∀ j, IsClopen (C j))
    (hNe : ∀ j, (C j).Nonempty)
    (hDisj : Pairwise fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) :
    M ≤ ell ^ N := by
  classical
  obtain ⟨u, x, z, _, _, hzC, hxLim, hxCrit⟩ :=
    exists_common_critical_subseq hell he F hF C hClopen hNe M le_rfl
  have hzInj : Function.Injective (fun j : Fin M ↦ (z j).val) := by
    intro j₁ j₂ hEq
    by_contra hne
    have hzEq : z j₁ = z j₂ := Subtype.ext hEq
    exact Set.disjoint_left.mp (hDisj hne) (hzC j₁) (hzEq ▸ hzC j₂)
  have hEvSep : ∀ p : Fin M × Fin M, ∀ᶠ m in atTop, p.1 ≠ p.2 → x p.1 m ≠ x p.2 m := by
    rintro ⟨j₁, j₂⟩
    by_cases hEq : j₁ = j₂
    · exact Eventually.of_forall fun _ h ↦ absurd hEq h
    · obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hDisjU⟩ := t2_separation (fun h ↦ hEq (hzInj h))
      filter_upwards [(hxLim j₁).eventually (hU₁.mem_nhds hz₁),
        (hxLim j₂).eventually (hU₂.mem_nhds hz₂)] with m hm₁ hm₂ _ hxm
      exact Set.disjoint_left.mp hDisjU hm₁ (hxm ▸ hm₂)
  have hAll : ∀ᶠ m in atTop,
      (∀ p : Fin M × Fin M, p.1 ≠ p.2 → x p.1 m ≠ x p.2 m) ∧
      (∀ j : Fin M, ∀ i : Fin N,
        aeval (x j m) (CriticalSystem.criticalLower ell (fun _ ↦ 0) (u m) F i) =
          x j m i ^ ell) :=
    (Filter.eventually_all.mpr hEvSep).and (Filter.eventually_all.mpr hxCrit)
  obtain ⟨m₀, hSep, hCrit⟩ := hAll.exists
  let r : Fin N → MvPolynomial (Fin N) ℝ := CriticalSystem.criticalLower ell (fun _ ↦ 0) (u m₀) F
  let pts : Fin M → Fin N → ℝ := fun j ↦ x j m₀
  have hptsInj : Function.Injective pts := fun j₁ j₂ hEq ↦ by
    by_contra hne; exact hSep (j₁, j₂) hne hEq
  have hr : ∀ i : Fin N, (r i).totalDegree < ell := fun i ↦
    CriticalSystem.criticalLower_degree ell hell (fun _ ↦ 0) (u m₀) F hdeg i
  have hKill : ∀ (j : Fin M) (q : MvPolynomial (Fin N) ℝ),
      q ∈ PurePower.relationIdeal ell r → aeval (pts j) q = 0 := by
    intro j q hq
    induction hq using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
      exact (hCrit j i).symm
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
    | smul c a _ iha =>
      change aeval (pts j) (c * a) = 0
      rw [map_mul, iha, mul_zero]
  let ev : Fin M → PurePower.QuotientAlgebra ell r →ₗ[ℝ] ℝ := fun j ↦
    (Ideal.Quotient.liftₐ (PurePower.relationIdeal ell r) (aeval (pts j)) (hKill j)).toLinearMap
  have hev_proj : ∀ j P, ev j (PurePower.projection ell r P) = MvPolynomial.eval (pts j) P := by
    intro j P
    simp [ev, PurePower.projection]
  let Φ : PurePower.QuotientAlgebra ell r →ₗ[ℝ] (Fin M → ℝ) := LinearMap.pi ev
  have hSurj : Function.Surjective Φ := by
    intro v
    let L : Fin M → MvPolynomial (Fin N) ℝ := fun j ↦
      ∏ k ∈ Finset.univ.erase j, ∑ i : Fin N, (X i - MvPolynomial.C (pts k i)) ^ 2
    have hL_off : ∀ j k : Fin M, k ≠ j → MvPolynomial.eval (pts k) (L j) = 0 := by
      intro j k hkj
      simp only [L, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) ?_
      simp
    have hL_diag : ∀ j : Fin M, MvPolynomial.eval (pts j) (L j) ≠ 0 := by
      intro j
      have hpos : 0 < MvPolynomial.eval (pts j) (L j) := by
        simp only [L, map_prod, map_sum, map_pow, map_sub, eval_X, eval_C]
        refine Finset.prod_pos fun k hk ↦ ?_
        have hkj : pts j ≠ pts k := fun h ↦ (Finset.mem_erase.mp hk).1 (hptsInj h.symm)
        have hex : ∃ i : Fin N, pts j i ≠ pts k i := by
          by_contra hall; push Not at hall; exact hkj (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
      exact hpos.ne'
    let P : MvPolynomial (Fin N) ℝ :=
      ∑ j : Fin M, MvPolynomial.C (v j / MvPolynomial.eval (pts j) (L j)) * L j
    refine ⟨PurePower.projection ell r P, funext fun k ↦ ?_⟩
    simp only [Φ, LinearMap.pi_apply, hev_proj]
    simp only [P, map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single k]
    · exact div_mul_cancel₀ (v k) (hL_diag k)
    · intro j _ hjk
      rw [hL_off j k hjk.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let b := PurePower.normalBasis hell r hr
  have : FiniteDimensional ℝ (PurePower.QuotientAlgebra ell r) := Module.Finite.of_basis b
  have hfr : Module.finrank ℝ (PurePower.QuotientAlgebra ell r) = ell ^ N := by
    rw [Module.finrank_eq_card_basis b]
    simp [PurePower.NormalIndex]
  have hle : Module.finrank ℝ (Fin M → ℝ) ≤ Module.finrank ℝ (PurePower.QuotientAlgebra ell r) :=
    LinearMap.finrank_le_finrank_of_surjective hSurj
  simpa [hfr] using hle

/-! ### Part 2: Real-analyticity of `Real.sqrt` on `(0, ∞)` and strict-`sqrt` tree paths -/

private theorem analyticAt_real_sqrt {x₀ : ℝ} (hx : 0 < x₀) : AnalyticAt ℝ Real.sqrt x₀ := by
  have hbin : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) ^ (1 / 2 : ℝ)) ((x₀ - x₀) / x₀) := by
    have h0 : (x₀ - x₀) / x₀ = 0 := by simp
    rw [h0]
    exact (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := 1 / 2)).analyticAt
  have hlin : AnalyticAt ℝ (fun x : ℝ ↦ (x - x₀) / x₀) x₀ :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hx.ne'
  have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ Real.sqrt x₀ * (1 + (x - x₀) / x₀) ^ (1 / 2 : ℝ)) x₀ :=
    analyticAt_const.mul
      (AnalyticAt.comp (g := fun t : ℝ ↦ (1 + t) ^ (1 / 2 : ℝ))
        (f := fun x : ℝ ↦ (x - x₀) / x₀) hbin hlin)
  refine hcomp.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with x hxpos
  have h1 : 1 + (x - x₀) / x₀ = x / x₀ := by field_simp [hx.ne']; ring
  rw [h1, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hxpos.le hx.le]
  have hne : x₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hne]

/-- A single step along a strict-`sqrt` execution path of an algebraic computation tree. -/
private inductive PathStep : ℕ → ℕ → Type where
  | computeAdd {m : ℕ} (a b : AlgOperand m) : PathStep m (m + 1)
  | computeSub {m : ℕ} (a b : AlgOperand m) : PathStep m (m + 1)
  | computeMul {m : ℕ} (a b : AlgOperand m) : PathStep m (m + 1)
  | computeDiv {m : ℕ} (a b : AlgOperand m) : PathStep m (m + 1)
  | computeSqrtPos {m : ℕ} (a : AlgOperand m) : PathStep m (m + 1)
  | computeZero {m : ℕ} : PathStep m (m + 1)
  | branchLt {m : ℕ} (a : AlgOperand m) : PathStep m m
  | branchEq {m : ℕ} (a : AlgOperand m) : PathStep m m
  | branchGt {m : ℕ} (a : AlgOperand m) : PathStep m m

/-- Sequence of strict-`sqrt` steps from input dimension `m` to a `.leaf false` terminal. -/
private inductive StrictPath : ℕ → Type where
  | nil {m : ℕ} : StrictPath m
  | cons {m m' : ℕ} (s : PathStep m m') (rest : StrictPath m') : StrictPath m

private noncomputable def PathStep.evalStep {m m' : ℕ} : PathStep m m' → (Fin m → ℝ) → (Fin m' → ℝ)
  | .computeAdd a b, v => Fin.snoc v (a.eval v + b.eval v)
  | .computeSub a b, v => Fin.snoc v (a.eval v - b.eval v)
  | .computeMul a b, v => Fin.snoc v (a.eval v * b.eval v)
  | .computeDiv a b, v => Fin.snoc v (a.eval v / b.eval v)
  | .computeSqrtPos a, v => Fin.snoc v (Real.sqrt (a.eval v))
  | .computeZero, v => Fin.snoc v 0
  | .branchLt _, v => v
  | .branchEq _, v => v
  | .branchGt _, v => v

private def PathStep.openCond {m m' : ℕ} : PathStep m m' → (Fin m → ℝ) → Prop
  | .computeDiv _ b, v => b.eval v ≠ 0
  | .computeSqrtPos a, v => 0 < a.eval v
  | .branchLt a, v => a.eval v < 0
  | .branchGt a, v => 0 < a.eval v
  | _, _ => True

private def PathStep.eqCond {m m' : ℕ} : PathStep m m' → (Fin m → ℝ) → Prop
  | .branchEq a, v => a.eval v = 0
  | _, _ => True

private def StrictPath.openDom : {m : ℕ} → StrictPath m → Set (Fin m → ℝ)
  | _, .nil => Set.univ
  | _, .cons s rest => {v | s.openCond v ∧ s.evalStep v ∈ rest.openDom}

private def StrictPath.eqSet : {m : ℕ} → StrictPath m → Set (Fin m → ℝ)
  | _, .nil => Set.univ
  | _, .cons s rest => {v | s.eqCond v ∧ s.evalStep v ∈ rest.eqSet}

private theorem AlgOperand.analyticAt {m : ℕ} (a : AlgOperand m) (v : Fin m → ℝ) :
    AnalyticAt ℝ a.eval v := by
  cases a with
  | var i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).analyticAt v
  | const c => exact analyticAt_const

private theorem AlgOperand.continuous {m : ℕ} (a : AlgOperand m) : Continuous a.eval := by
  cases a with
  | var i => exact continuous_apply i
  | const c => exact continuous_const

private theorem analyticAt_snoc {m : ℕ} {f : (Fin m → ℝ) → ℝ} {v : Fin m → ℝ}
    (hf : AnalyticAt ℝ f v) :
    AnalyticAt ℝ (fun w : Fin m → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w (f w)) v := by
  let L₁ : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      if h : k.1 < m then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ⟨k.1, h⟩
      else 0
  let eLast : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) 0 1
  have hsum : AnalyticAt ℝ (fun w : Fin m → ℝ ↦ L₁ w + f w • eLast) v :=
    (L₁.analyticAt v).add (hf.smul analyticAt_const)
  have hEq : (fun w : Fin m → ℝ ↦ L₁ w + f w • eLast) =
      fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) w (f w) := by
    funext w k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L₁, ContinuousLinearMap.pi_apply, eLast,
        Fin.val_last, lt_irrefl, ↓reduceDIte, zero_apply, zero_add, Fin.snoc_last, mul_one]
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L₁, ContinuousLinearMap.pi_apply, eLast,
        Fin.val_castSucc, j.isLt, ↓reduceDIte, ContinuousLinearMap.proj_apply, Fin.snoc_castSucc,
        Pi.zero_apply, mul_zero, add_zero]
  rwa [hEq] at hsum

private theorem PathStep.isOpen_openCond {m m' : ℕ} (s : PathStep m m') :
    IsOpen {v : Fin m → ℝ | s.openCond v} := by
  cases s with
  | computeDiv _ b => exact isOpen_ne.preimage b.continuous
  | computeSqrtPos a => exact isOpen_Ioi.preimage a.continuous
  | branchLt a => exact isOpen_Iio.preimage a.continuous
  | branchGt a => exact isOpen_Ioi.preimage a.continuous
  | _ => exact isOpen_univ

private theorem PathStep.analyticAt_evalStep {m m' : ℕ} (s : PathStep m m') {v : Fin m → ℝ}
    (hv : s.openCond v) : AnalyticAt ℝ s.evalStep v := by
  cases s with
  | computeAdd a b => exact analyticAt_snoc ((a.analyticAt v).add (b.analyticAt v))
  | computeSub a b => exact analyticAt_snoc ((a.analyticAt v).sub (b.analyticAt v))
  | computeMul a b => exact analyticAt_snoc ((a.analyticAt v).mul (b.analyticAt v))
  | computeDiv a b => exact analyticAt_snoc ((a.analyticAt v).div (b.analyticAt v) hv)
  | computeSqrtPos a =>
    exact analyticAt_snoc
      (AnalyticAt.comp (g := Real.sqrt) (f := a.eval) (analyticAt_real_sqrt hv) (a.analyticAt v))
  | computeZero => exact analyticAt_snoc analyticAt_const
  | branchLt _ => exact analyticAt_id
  | branchEq _ => exact analyticAt_id
  | branchGt _ => exact analyticAt_id

private theorem StrictPath.isOpen_openDom : {m : ℕ} → (π : StrictPath m) → IsOpen π.openDom
  | _, .nil => isOpen_univ
  | _, .cons s rest => by
    have hcont : ContinuousOn s.evalStep {v | s.openCond v} := fun v hv ↦
      (s.analyticAt_evalStep hv).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage s.isOpen_openCond rest.isOpen_openDom

private theorem StrictPath.preimage_eqSet_of_analytic {m₀ : ℕ} :
    {m : ℕ} → (π : StrictPath m) →
    ∀ {C O : Set (Fin m₀ → ℝ)} {φ : (Fin m₀ → ℝ) → (Fin m → ℝ)},
      IsPreconnected C → AnalyticOnNhd ℝ φ C → (∀ v ∈ C, φ v ∈ π.openDom) →
      IsOpen O → (O ∩ C).Nonempty → (∀ v ∈ O, φ v ∈ π.eqSet) →
      ∀ v ∈ C, φ v ∈ π.eqSet
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .cons s rest, C, O, φ, hCconn, hφAn, hCdom, hOopen, hOne, hOeq, v, hvC => by
    have hEqHead : ∀ w ∈ C, s.eqCond (φ w) := by
      cases s with
      | branchEq a =>
        have haAn : AnalyticOnNhd ℝ (fun w ↦ a.eval (φ w)) C := fun w hw ↦
          (a.analyticAt (φ w)).comp (hφAn w hw)
        obtain ⟨w₀, hw₀O, hw₀C⟩ := hOne
        have hev : (fun w ↦ a.eval (φ w)) =ᶠ[𝓝 w₀] 0 := by
          filter_upwards [hOopen.mem_nhds hw₀O] with w hw
          exact (hOeq w hw).1
        exact fun w hw ↦ haAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hCconn hw₀C hev hw
      | _ => intro _ _; trivial
    have hφ'An : AnalyticOnNhd ℝ (fun w ↦ s.evalStep (φ w)) C := fun w hw ↦
      (s.analyticAt_evalStep (hCdom w hw).1).comp (hφAn w hw)
    exact ⟨hEqHead v hvC, rest.preimage_eqSet_of_analytic hCconn hφ'An
      (fun w hw ↦ (hCdom w hw).2) hOopen hOne (fun w hw ↦ (hOeq w hw).2) v hvC⟩

/-! ### Part 3: Polynomial zero-set realization of a `StrictPath` -/

private abbrev PathStep.auxVars {m m' : ℕ} : PathStep m m' → ℕ
  | .computeAdd _ _ => 0
  | .computeSub _ _ => 0
  | .computeMul _ _ => 0
  | .computeDiv _ _ => 1
  | .computeSqrtPos _ => 2
  | .computeZero => 0
  | .branchLt _ => 2
  | .branchEq _ => 0
  | .branchGt _ => 2

private theorem PathStep.dim_le {m m' : ℕ} (s : PathStep m m') : m ≤ m' := by
  cases s <;> omega

private abbrev StrictPath.totalVars : {m : ℕ} → StrictPath m → ℕ
  | m, .nil => m
  | _, .cons s rest => rest.totalVars + s.auxVars

private theorem StrictPath.le_totalVars : {m : ℕ} → (π : StrictPath m) → m ≤ π.totalVars
  | _, .nil => le_rfl
  | _, .cons s rest => (s.dim_le.trans rest.le_totalVars).trans (Nat.le_add_right _ _)

private noncomputable def AlgOperand.toPoly {m N : ℕ} (h : m ≤ N) :
    AlgOperand m → MvPolynomial (Fin N) ℝ
  | .var i => X ⟨i.1, lt_of_lt_of_le i.2 h⟩
  | .const c => C c

private theorem AlgOperand.eval_toPoly {m N : ℕ} (h : m ≤ N) (a : AlgOperand m)
    (x : Fin N → ℝ) :
    MvPolynomial.eval x (a.toPoly h) = a.eval (fun i : Fin m ↦ x ⟨i.1, lt_of_lt_of_le i.2 h⟩) := by
  cases a <;> simp [AlgOperand.toPoly]

private theorem AlgOperand.totalDegree_toPoly_le {m N : ℕ} (h : m ≤ N) (a : AlgOperand m) :
    (a.toPoly h).totalDegree ≤ 1 := by
  cases a <;> simp [AlgOperand.toPoly]

private noncomputable def liftPoly {k N : ℕ} (h : k ≤ N) (p : MvPolynomial (Fin k) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  MvPolynomial.rename (fun i : Fin k ↦ ⟨i.1, lt_of_lt_of_le i.2 h⟩) p

private theorem eval_liftPoly {k N : ℕ} (h : k ≤ N) (p : MvPolynomial (Fin k) ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (liftPoly h p) =
      MvPolynomial.eval (fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 h⟩) p := by
  simp [liftPoly, MvPolynomial.eval_rename]; rfl

private theorem totalDegree_liftPoly_le {k N : ℕ} (h : k ≤ N) (p : MvPolynomial (Fin k) ℝ) :
    (liftPoly h p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ p

/-- Local degree-`≤ 2` polynomial equations for a single step `s : PathStep m m'` inside
`K + s.auxVars` variables (where `m' ≤ K`). -/
private noncomputable def PathStep.stepEqs :
    {m m' K : ℕ} → (s : PathStep m m') → m' ≤ K → List (MvPolynomial (Fin (K + s.auxVars)) ℝ)
  | m, _, K, .computeAdd a b, hK =>
      let h1 : m ≤ K + 0 := by omega
      [X ⟨m, by omega⟩ - (a.toPoly h1 + b.toPoly h1)]
  | m, _, K, .computeSub a b, hK =>
      let h1 : m ≤ K + 0 := by omega
      [X ⟨m, by omega⟩ - (a.toPoly h1 - b.toPoly h1)]
  | m, _, K, .computeMul a b, hK =>
      let h1 : m ≤ K + 0 := by omega
      [X ⟨m, by omega⟩ - a.toPoly h1 * b.toPoly h1]
  | m, _, K, .computeDiv a b, hK =>
      let h1 : m ≤ K + 1 := by omega
      [X ⟨m, by omega⟩ * b.toPoly h1 - a.toPoly h1,
       X ⟨K, by omega⟩ * b.toPoly h1 - 1]
  | m, _, K, .computeSqrtPos a, hK =>
      let h1 : m ≤ K + 2 := by omega
      [X ⟨m, by omega⟩ ^ 2 - a.toPoly h1,
       X ⟨m, by change m < K + 2; omega⟩ - X ⟨K, by change K < K + 2; omega⟩ ^ 2,
       X ⟨K, by change K < K + 2; omega⟩ * X ⟨K + 1, by change K + 1 < K + 2; omega⟩ - 1]
  | m, _, K, .computeZero, hK =>
      [X ⟨m, by omega⟩]
  | m, _, K, .branchLt a, hK =>
      let h1 : m ≤ K + 2 := by omega
      [a.toPoly h1 + X ⟨K, by omega⟩ ^ 2,
       X ⟨K, by change K < K + 2; omega⟩ * X ⟨K + 1, by change K + 1 < K + 2; omega⟩ - 1]
  | m, _, K, .branchEq a, hK =>
      let h1 : m ≤ K + 0 := by omega
      [a.toPoly h1]
  | m, _, K, .branchGt a, hK =>
      let h1 : m ≤ K + 2 := by omega
      [a.toPoly h1 - X ⟨K, by omega⟩ ^ 2,
       X ⟨K, by change K < K + 2; omega⟩ * X ⟨K + 1, by change K + 1 < K + 2; omega⟩ - 1]

/-- List of degree-`≤ 2` polynomial equations in `π.totalVars` variables whose common zero set
projects onto `π.openDom ∩ π.eqSet`. -/
private noncomputable def StrictPath.eqs :
    {m : ℕ} → (π : StrictPath m) → List (MvPolynomial (Fin π.totalVars) ℝ)
  | _, .nil => []
  | _, .cons s rest =>
      s.stepEqs rest.le_totalVars ++ rest.eqs.map (liftPoly (Nat.le_add_right _ _))

private theorem deg_add_le {N : ℕ} {p q : MvPolynomial (Fin N) ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private theorem deg_sub_le {N : ℕ} {p q : MvPolynomial (Fin N) ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

private theorem deg_mul_le {N : ℕ} {p q : MvPolynomial (Fin N) ℝ} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) : (p * q).totalDegree ≤ d₁ + d₂ :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

private theorem deg_X_le {N : ℕ} (i : Fin N) : (X i : MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
  simp

private theorem deg_sq_le {N : ℕ} {p : MvPolynomial (Fin N) ℝ} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (p ^ 2).totalDegree ≤ 2 * d := by
  rw [sq]; exact (deg_mul_le hp hp).trans (by omega)

private theorem PathStep.stepEqs_deg_le :
    {m m' K : ℕ} → (s : PathStep m m') → (hK : m' ≤ K) →
    ∀ e ∈ s.stepEqs hK, e.totalDegree ≤ 2
  | _, _, _, .computeAdd a b, _, e, he => by
    simp only [stepEqs, List.mem_singleton] at he; subst he
    exact deg_sub_le ((deg_X_le _).trans (by decide))
      (deg_add_le ((a.totalDegree_toPoly_le _).trans (by decide))
        ((b.totalDegree_toPoly_le _).trans (by decide)))
  | _, _, _, .computeSub a b, _, e, he => by
    simp only [stepEqs, List.mem_singleton] at he; subst he
    exact deg_sub_le ((deg_X_le _).trans (by decide))
      (deg_sub_le ((a.totalDegree_toPoly_le _).trans (by decide))
        ((b.totalDegree_toPoly_le _).trans (by decide)))
  | _, _, _, .computeMul a b, _, e, he => by
    simp only [stepEqs, List.mem_singleton] at he; subst he
    exact deg_sub_le ((deg_X_le _).trans (by decide))
      (deg_mul_le (a.totalDegree_toPoly_le _) (b.totalDegree_toPoly_le _))
  | _, _, _, .computeDiv a b, _, e, he => by
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact deg_sub_le (deg_mul_le (deg_X_le _) (b.totalDegree_toPoly_le _))
        ((a.totalDegree_toPoly_le _).trans (by decide))
    · exact deg_sub_le (deg_mul_le (deg_X_le _) (b.totalDegree_toPoly_le _)) (by simp)
  | _, _, _, .computeSqrtPos a, _, e, he => by
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact deg_sub_le (deg_sq_le (deg_X_le _)) ((a.totalDegree_toPoly_le _).trans (by decide))
    · exact deg_sub_le ((deg_X_le _).trans (by decide)) (deg_sq_le (deg_X_le _))
    · exact deg_sub_le (deg_mul_le (deg_X_le _) (deg_X_le _)) (by simp)
  | _, _, _, .computeZero, _, e, he => by
    simp only [stepEqs, List.mem_singleton] at he; subst he
    exact (deg_X_le _).trans (by decide)
  | _, _, _, .branchLt a, _, e, he => by
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact deg_add_le ((a.totalDegree_toPoly_le _).trans (by decide)) (deg_sq_le (deg_X_le _))
    · exact deg_sub_le (deg_mul_le (deg_X_le _) (deg_X_le _)) (by simp)
  | _, _, _, .branchEq a, _, e, he => by
    simp only [stepEqs, List.mem_singleton] at he; subst he
    exact (a.totalDegree_toPoly_le _).trans (by decide)
  | _, _, _, .branchGt a, _, e, he => by
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact deg_sub_le ((a.totalDegree_toPoly_le _).trans (by decide)) (deg_sq_le (deg_X_le _))
    · exact deg_sub_le (deg_mul_le (deg_X_le _) (deg_X_le _)) (by simp)

private theorem StrictPath.eqs_deg_le :
    {m : ℕ} → (π : StrictPath m) → ∀ e ∈ π.eqs, e.totalDegree ≤ 2
  | _, .nil, _, h => nomatch h
  | _, .cons s rest, e, he => by
    rw [StrictPath.eqs, List.mem_append] at he
    rcases he with h1 | h2
    · exact s.stepEqs_deg_le rest.le_totalVars e h1
    · rw [List.mem_map] at h2
      rcases h2 with ⟨e', he', rfl⟩
      exact (totalDegree_liftPoly_le _ _).trans (rest.eqs_deg_le e' he')

private def projVec {m N : ℕ} (h : m ≤ N) (x : Fin N → ℝ) : Fin m → ℝ :=
  fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 h⟩

private theorem fin_prefix_eq_snoc {m N : ℕ} (h : m + 1 ≤ N) (x : Fin N → ℝ) (y : ℝ)
    (hy : x ⟨m, by omega⟩ = y) :
    projVec h x = Fin.snoc (α := fun _ ↦ ℝ) (projVec (by omega) x) y := by
  funext i
  by_cases hi : i.1 < m
  · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]; rfl
  · have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hlast, Fin.snoc_last]; exact hy

private theorem PathStep.stepEqs_fwd :
    {m m' K : ℕ} → (s : PathStep m m') → (hK : m' ≤ K) →
    (x : Fin (K + s.auxVars) → ℝ) → (∀ e ∈ s.stepEqs hK, MvPolynomial.eval x e = 0) →
    let v : Fin m → ℝ := projVec (s.dim_le.trans (hK.trans (Nat.le_add_right _ _))) x
    let x' : Fin K → ℝ := projVec (Nat.le_add_right K s.auxVars) x
    s.openCond v ∧ s.eqCond v ∧ projVec hK x' = s.evalStep v
  | m, _, K, .computeAdd a b, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    simp only [map_sub, map_add, eval_X, AlgOperand.eval_toPoly, sub_eq_zero] at h0
    exact ⟨trivial, trivial, fin_prefix_eq_snoc hK _ _ h0⟩
  | m, _, K, .computeSub a b, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    simp only [map_sub, eval_X, AlgOperand.eval_toPoly, sub_eq_zero] at h0
    exact ⟨trivial, trivial, fin_prefix_eq_snoc hK _ _ h0⟩
  | m, _, K, .computeMul a b, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    simp only [map_sub, map_mul, eval_X, AlgOperand.eval_toPoly, sub_eq_zero] at h0
    exact ⟨trivial, trivial, fin_prefix_eq_snoc hK _ _ h0⟩
  | m, _, K, .computeDiv a b, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    have h1 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [map_sub, map_mul, map_one, eval_X, AlgOperand.eval_toPoly, sub_eq_zero] at h0 h1
    have hbne : b.eval (projVec (by change m ≤ K + 1; omega) x) ≠ 0 := fun hb0 ↦ by
      change x ⟨K, by change K < K + 1; omega⟩ *
        b.eval (projVec (by change m ≤ K + 1; omega) x) = 1 at h1
      rw [hb0, mul_zero] at h1; norm_num at h1
    have hyeq : x ⟨m, by change m < K + 1; omega⟩ =
        a.eval (projVec (by change m ≤ K + 1; omega) x) /
          b.eval (projVec (by change m ≤ K + 1; omega) x) :=
      eq_div_of_mul_eq hbne h0
    exact ⟨hbne, trivial, fin_prefix_eq_snoc hK _ _ hyeq⟩
  | m, _, K, .computeSqrtPos a, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    have h1 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [map_sub, map_pow, map_mul, map_one, eval_X, AlgOperand.eval_toPoly,
      sub_eq_zero] at h0 h1 h2
    have hsne : x ⟨K, by change K < K + 2; omega⟩ ≠ 0 := fun hs0 ↦ by
      rw [hs0, zero_mul] at h2; norm_num at h2
    have hypos : 0 < x ⟨m, by change m < K + 2; omega⟩ := by rw [h1]; exact sq_pos_of_ne_zero hsne
    have hapos : 0 < a.eval (projVec (by change m ≤ K + 2; omega) x) := by
      change x ⟨m, by change m < K + 2; omega⟩ ^ 2 =
        a.eval (projVec (by change m ≤ K + 2; omega) x) at h0
      rw [← h0]; exact sq_pos_of_pos hypos
    have hyeq : x ⟨m, by change m < K + 2; omega⟩ =
        Real.sqrt (a.eval (projVec (by change m ≤ K + 2; omega) x)) := by
      change x ⟨m, by change m < K + 2; omega⟩ ^ 2 =
        a.eval (projVec (by change m ≤ K + 2; omega) x) at h0
      rw [← h0, Real.sqrt_sq hypos.le]
    exact ⟨hapos, trivial, fin_prefix_eq_snoc hK _ _ hyeq⟩
  | m, _, K, .computeZero, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    simp only [eval_X] at h0
    exact ⟨trivial, trivial, fin_prefix_eq_snoc hK _ _ h0⟩
  | m, _, K, .branchLt a, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    have h1 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [map_add, map_sub, map_pow, map_mul, map_one, eval_X, AlgOperand.eval_toPoly,
      sub_eq_zero] at h0 h1
    have hsne : x ⟨K, by change K < K + 2; omega⟩ ≠ 0 := fun hs0 ↦ by
      rw [hs0, zero_mul] at h1; norm_num at h1
    have halt : a.eval (projVec (by change m ≤ K + 2; omega) x) < 0 := by
      change a.eval (projVec (by change m ≤ K + 2; omega) x) +
        x ⟨K, by change K < K + 2; omega⟩ ^ 2 = 0 at h0
      linarith [sq_pos_of_ne_zero hsne]
    exact ⟨halt, trivial, rfl⟩
  | m, _, K, .branchEq a, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    rw [AlgOperand.eval_toPoly] at h0
    exact ⟨trivial, h0, rfl⟩
  | m, _, K, .branchGt a, hK, x, hx => by
    have h0 := hx _ List.mem_cons_self
    have h1 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [map_sub, map_pow, map_mul, map_one, eval_X, AlgOperand.eval_toPoly,
      sub_eq_zero] at h0 h1
    have hsne : x ⟨K, by change K < K + 2; omega⟩ ≠ 0 := fun hs0 ↦ by
      rw [hs0, zero_mul] at h1; norm_num at h1
    have hagt : 0 < a.eval (projVec (by change m ≤ K + 2; omega) x) := by
      change a.eval (projVec (by change m ≤ K + 2; omega) x) =
        x ⟨K, by change K < K + 2; omega⟩ ^ 2 at h0
      rw [h0]; exact sq_pos_of_ne_zero hsne
    exact ⟨hagt, trivial, rfl⟩

private theorem PathStep.stepEqs_bwd :
    {m m' K : ℕ} → (s : PathStep m m') → (hK : m' ≤ K) →
    ∀ {v : Fin m → ℝ}, s.openCond v → s.eqCond v →
    ∀ {x' : Fin K → ℝ}, projVec hK x' = s.evalStep v →
    ∃ x : Fin (K + s.auxVars) → ℝ,
      projVec (Nat.le_add_right K s.auxVars) x = x' ∧
      projVec (s.dim_le.trans (hK.trans (Nat.le_add_right _ _))) x = v ∧
      ∀ e ∈ s.stepEqs hK, MvPolynomial.eval x e = 0
  | m, _, K, .computeAdd a b, hK, v, _, _, x', hpx' => by
    have hpv : projVec (by omega) x' = v := funext fun i ↦ by
      have := congrFun hpx' (Fin.castSucc i)
      simpa [projVec, PathStep.evalStep] using this
    have hxm : x' ⟨m, by omega⟩ = a.eval v + b.eval v := by
      have := congrFun hpx' (Fin.last m)
      simpa [projVec, PathStep.evalStep] using this
    refine ⟨x', rfl, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_singleton] at he; subst he
    simp only [map_sub, map_add, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
    change x' ⟨m, by omega⟩ = a.eval (projVec (by omega) x') + b.eval (projVec (by omega) x')
    rw [hpv, hxm]
  | m, _, K, .computeSub a b, hK, v, _, _, x', hpx' => by
    have hpv : projVec (by omega) x' = v := funext fun i ↦ by
      have := congrFun hpx' (Fin.castSucc i)
      simpa [projVec, PathStep.evalStep] using this
    have hxm : x' ⟨m, by omega⟩ = a.eval v - b.eval v := by
      have := congrFun hpx' (Fin.last m)
      simpa [projVec, PathStep.evalStep] using this
    refine ⟨x', rfl, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_singleton] at he; subst he
    simp only [map_sub, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
    change x' ⟨m, by omega⟩ = a.eval (projVec (by omega) x') - b.eval (projVec (by omega) x')
    rw [hpv, hxm]
  | m, _, K, .computeMul a b, hK, v, _, _, x', hpx' => by
    have hpv : projVec (by omega) x' = v := funext fun i ↦ by
      have := congrFun hpx' (Fin.castSucc i)
      simpa [projVec, PathStep.evalStep] using this
    have hxm : x' ⟨m, by omega⟩ = a.eval v * b.eval v := by
      have := congrFun hpx' (Fin.last m)
      simpa [projVec, PathStep.evalStep] using this
    refine ⟨x', rfl, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_singleton] at he; subst he
    simp only [map_sub, map_mul, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
    change x' ⟨m, by omega⟩ = a.eval (projVec (by omega) x') * b.eval (projVec (by omega) x')
    rw [hpv, hxm]
  | m, _, K, .computeDiv a b, hK, v, hvD, _, x', hpx' => by
    have hbne : b.eval v ≠ 0 := hvD
    let x : Fin (K + 1) → ℝ := fun i ↦ if h : i.1 < K then x' ⟨i.1, h⟩ else (b.eval v)⁻¹
    have hpx : projVec (Nat.le_add_right K 1) x = x' := funext fun i ↦ by simp [projVec, x, i.2]
    have hpv : projVec (by omega) x = v := funext fun i ↦ by
      have hi : i.1 < K := by omega
      have := congrFun hpx' (Fin.castSucc i)
      simpa [projVec, x, hi, PathStep.evalStep] using this
    have hxm : x ⟨m, by omega⟩ = a.eval v / b.eval v := by
      have hm : m < K := by omega
      have := congrFun hpx' (Fin.last m)
      simpa [projVec, x, hm, PathStep.evalStep] using this
    have hxt : x ⟨K, by omega⟩ = (b.eval v)⁻¹ := by simp [x]
    refine ⟨x, hpx, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [map_sub, map_mul, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
      change x ⟨m, by omega⟩ * b.eval (projVec (by omega) x) = a.eval (projVec (by omega) x)
      rw [hpv, hxm, div_mul_cancel₀ _ hbne]
    · simp only [map_sub, map_mul, map_one, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
      change x ⟨K, by omega⟩ * b.eval (projVec (by omega) x) = 1
      rw [hpv, hxt, inv_mul_cancel₀ hbne]
  | m, _, K, .computeSqrtPos a, hK, v, hvD, _, x', hpx' => by
    have hapos : 0 < a.eval v := hvD
    set yVal := Real.sqrt (a.eval v)
    have hypos : 0 < yVal := Real.sqrt_pos.mpr hapos
    set sVal := Real.sqrt yVal
    have hspos : 0 < sVal := Real.sqrt_pos.mpr hypos
    let x : Fin (K + 2) → ℝ := fun i ↦
      if h : i.1 < K then x' ⟨i.1, h⟩ else if i.1 = K then sVal else sVal⁻¹
    have hpx : projVec (Nat.le_add_right K 2) x = x' := funext fun i ↦ by simp [projVec, x, i.2]
    have hpv : projVec (by omega) x = v := funext fun i ↦ by
      have hi : i.1 < K := by omega
      have := congrFun hpx' (Fin.castSucc i)
      simpa [projVec, x, hi, PathStep.evalStep] using this
    have hxm : x ⟨m, by omega⟩ = yVal := by
      have hm : m < K := by omega
      have := congrFun hpx' (Fin.last m)
      simpa [projVec, x, hm, PathStep.evalStep, yVal] using this
    have hxs : x ⟨K, by omega⟩ = sVal := by simp [x]
    have hxt : x ⟨K + 1, by omega⟩ = sVal⁻¹ := by
      have h1 : ¬(K + 1 < K) := by omega
      simp [x, h1]
    refine ⟨x, hpx, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [map_sub, map_pow, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
      change x ⟨m, by omega⟩ ^ 2 = a.eval (projVec (by omega) x)
      rw [hpv, hxm, Real.sq_sqrt hapos.le]
    · simp only [map_sub, map_pow, eval_X, sub_eq_zero]
      rw [hxm, hxs, Real.sq_sqrt hypos.le]
    · simp only [map_sub, map_mul, map_one, eval_X, sub_eq_zero]
      rw [hxs, hxt, mul_inv_cancel₀ hspos.ne']
  | m, _, K, .computeZero, hK, v, _, _, x', hpx' => by
    have hpv : projVec (by omega) x' = v := funext fun i ↦ by
      have := congrFun hpx' (Fin.castSucc i)
      simpa [projVec, PathStep.evalStep] using this
    have hxm : x' ⟨m, by omega⟩ = 0 := by
      have := congrFun hpx' (Fin.last m)
      simpa [projVec, PathStep.evalStep] using this
    refine ⟨x', rfl, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_singleton] at he; subst he
    simp only [eval_X]; exact hxm
  | m, _, K, .branchLt a, hK, v, hvD, _, x', hpx' => by
    have halt : a.eval v < 0 := hvD
    set sVal := Real.sqrt (-a.eval v)
    have hspos : 0 < sVal := Real.sqrt_pos.mpr (by linarith)
    let x : Fin (K + 2) → ℝ := fun i ↦
      if h : i.1 < K then x' ⟨i.1, h⟩ else if i.1 = K then sVal else sVal⁻¹
    have hpx : projVec (Nat.le_add_right K 2) x = x' := funext fun i ↦ by simp [projVec, x, i.2]
    have hpv : projVec (by omega) x = v := funext fun i ↦ by
      have hi : i.1 < K := by omega
      have := congrFun hpx' i
      simpa [projVec, x, hi, PathStep.evalStep] using this
    have hxs : x ⟨K, by omega⟩ = sVal := by simp [x]
    have hxt : x ⟨K + 1, by omega⟩ = sVal⁻¹ := by
      have h1 : ¬(K + 1 < K) := by omega
      simp [x, h1]
    refine ⟨x, hpx, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [map_add, map_pow, eval_X, AlgOperand.eval_toPoly]
      change a.eval (projVec (by omega) x) + x ⟨K, by omega⟩ ^ 2 = 0
      rw [hpv, hxs, Real.sq_sqrt (by linarith)]; ring
    · simp only [map_sub, map_mul, map_one, eval_X, sub_eq_zero]
      rw [hxs, hxt, mul_inv_cancel₀ hspos.ne']
  | m, _, K, .branchEq a, hK, v, _, hvE, x', hpx' => by
    refine ⟨x', rfl, hpx', fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_singleton] at he; subst he
    rw [AlgOperand.eval_toPoly]
    change a.eval (projVec hK x') = 0
    rw [hpx']; exact hvE
  | m, _, K, .branchGt a, hK, v, hvD, _, x', hpx' => by
    have hagt : 0 < a.eval v := hvD
    set sVal := Real.sqrt (a.eval v)
    have hspos : 0 < sVal := Real.sqrt_pos.mpr hagt
    let x : Fin (K + 2) → ℝ := fun i ↦
      if h : i.1 < K then x' ⟨i.1, h⟩ else if i.1 = K then sVal else sVal⁻¹
    have hpx : projVec (Nat.le_add_right K 2) x = x' := funext fun i ↦ by simp [projVec, x, i.2]
    have hpv : projVec (by omega) x = v := funext fun i ↦ by
      have hi : i.1 < K := by omega
      have := congrFun hpx' i
      simpa [projVec, x, hi, PathStep.evalStep] using this
    have hxs : x ⟨K, by omega⟩ = sVal := by simp [x]
    have hxt : x ⟨K + 1, by omega⟩ = sVal⁻¹ := by
      have h1 : ¬(K + 1 < K) := by omega
      simp [x, h1]
    refine ⟨x, hpx, hpv, fun e he ↦ ?_⟩
    simp only [stepEqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [map_sub, map_pow, eval_X, AlgOperand.eval_toPoly, sub_eq_zero]
      change a.eval (projVec (by omega) x) = x ⟨K, by omega⟩ ^ 2
      rw [hpv, hxs, Real.sq_sqrt hagt.le]
    · simp only [map_sub, map_mul, map_one, eval_X, sub_eq_zero]
      rw [hxs, hxt, mul_inv_cancel₀ hspos.ne']

private theorem StrictPath.eqs_spec :
    {m : ℕ} → (π : StrictPath m) →
    (∀ x : Fin π.totalVars → ℝ,
      (∀ e ∈ π.eqs, MvPolynomial.eval x e = 0) →
        projVec π.le_totalVars x ∈ π.openDom ∧ projVec π.le_totalVars x ∈ π.eqSet) ∧
    (∀ v : Fin m → ℝ, v ∈ π.openDom → v ∈ π.eqSet →
      ∃ x : Fin π.totalVars → ℝ,
        (∀ e ∈ π.eqs, MvPolynomial.eval x e = 0) ∧ projVec π.le_totalVars x = v)
  | _, .nil => ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun v _ _ ↦ ⟨v, (fun _ h ↦ nomatch h), rfl⟩⟩
  | _, .cons s rest => by
    obtain ⟨ihFwd, ihBwd⟩ := rest.eqs_spec
    refine ⟨fun x hx ↦ ?_, fun v hvD hvE ↦ ?_⟩
    · have hstep := s.stepEqs_fwd rest.le_totalVars x
        (fun e he ↦ hx e (List.mem_append_left _ he))
      dsimp only at hstep
      let x' : Fin rest.totalVars → ℝ := projVec (Nat.le_add_right _ _) x
      have hx' : ∀ e ∈ rest.eqs, MvPolynomial.eval x' e = 0 := fun e he ↦ by
        have hmem := hx _ (List.mem_append_right _ (List.mem_map_of_mem he))
        rw [eval_liftPoly] at hmem
        exact hmem
      have hR := ihFwd x' hx'
      rw [hstep.2.2] at hR
      exact ⟨⟨hstep.1, hR.1⟩, ⟨hstep.2.1, hR.2⟩⟩
    · obtain ⟨x', hx', hpx'⟩ := ihBwd (s.evalStep v) hvD.2 hvE.2
      obtain ⟨x, hpx, hpv, hxstep⟩ := s.stepEqs_bwd rest.le_totalVars hvD.1 hvE.1 hpx'
      refine ⟨x, fun e he ↦ ?_, hpv⟩
      rw [StrictPath.eqs, List.mem_append] at he
      rcases he with h1 | h2
      · exact hxstep e h1
      · rw [List.mem_map] at h2
        rcases h2 with ⟨e', he', rfl⟩
        rw [eval_liftPoly]
        change MvPolynomial.eval (projVec (Nat.le_add_right _ _) x) e' = 0
        rw [hpx]; exact hx' e' he'

/-! ### Part 4: Enumerating `.leaf false` paths and proving `ben_or_open_bound` -/

private def falsePaths : {m : ℕ} → AlgCompTree Bool m → List (StrictPath m)
  | _, .leaf false => [.nil]
  | _, .leaf true => []
  | _, .compute (.add a b) next => (falsePaths next).map (.cons (.computeAdd a b))
  | _, .compute (.sub a b) next => (falsePaths next).map (.cons (.computeSub a b))
  | _, .compute (.mul a b) next => (falsePaths next).map (.cons (.computeMul a b))
  | _, .compute (.div a b) next => (falsePaths next).map (.cons (.computeDiv a b))
  | _, .compute (.sqrt a) next =>
      (falsePaths next).map (fun r ↦ .cons (.branchEq a) (.cons .computeZero r)) ++
      (falsePaths next).map (.cons (.computeSqrtPos a))
  | _, .branch a lt eq gt =>
      (falsePaths lt).map (.cons (.branchLt a)) ++
      (falsePaths eq).map (.cons (.branchEq a)) ++
      (falsePaths gt).map (.cons (.branchGt a))

private theorem falsePaths_length_le :
    {m : ℕ} → (T : AlgCompTree Bool m) → (falsePaths T).length ≤ 3 ^ T.depth
  | _, .leaf false => by simp [falsePaths, AlgCompTree.depth]
  | _, .leaf true => by simp [falsePaths, AlgCompTree.depth]
  | _, .compute op next => by
    have ih := falsePaths_length_le next
    cases op <;> simp only [falsePaths, AlgCompTree.depth, List.length_append, List.length_map,
      pow_succ'] <;> omega
  | _, .branch a lt eq gt => by
    have hlt := falsePaths_length_le lt
    have heq := falsePaths_length_le eq
    have hgt := falsePaths_length_le gt
    have h1 : 3 ^ lt.depth ≤ 3 ^ max lt.depth (max eq.depth gt.depth) :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : 3 ^ eq.depth ≤ 3 ^ max lt.depth (max eq.depth gt.depth) :=
      Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : 3 ^ gt.depth ≤ 3 ^ max lt.depth (max eq.depth gt.depth) :=
      Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_right _ _))
    simp only [falsePaths, AlgCompTree.depth, List.length_append, List.length_map, pow_succ']
    omega

private theorem falsePaths_totalVars_le :
    {m : ℕ} → (T : AlgCompTree Bool m) → ∀ π ∈ falsePaths T, π.totalVars ≤ m + 3 * T.depth
  | _, .leaf false, π, h => by
    simp only [falsePaths, List.mem_singleton] at h; subst h; simp [StrictPath.totalVars]
  | _, .leaf true, _, h => nomatch h
  | _, .compute op next, π, h => by
    cases op <;> simp only [falsePaths, AlgCompTree.depth, List.mem_append, List.mem_map] at h ⊢
    · rcases h with ⟨r, hr, rfl⟩; have := falsePaths_totalVars_le next r hr
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega
    · rcases h with ⟨r, hr, rfl⟩; have := falsePaths_totalVars_le next r hr
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega
    · rcases h with ⟨r, hr, rfl⟩; have := falsePaths_totalVars_le next r hr
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega
    · rcases h with ⟨r, hr, rfl⟩; have := falsePaths_totalVars_le next r hr
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega
    · rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have := falsePaths_totalVars_le next r hr
        simp only [StrictPath.totalVars, PathStep.auxVars]; omega
      · have := falsePaths_totalVars_le next r hr
        simp only [StrictPath.totalVars, PathStep.auxVars]; omega
  | _, .branch a lt eq gt, π, h => by
    simp only [falsePaths, AlgCompTree.depth, List.mem_append, List.mem_map] at h ⊢
    rcases h with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
    · have := falsePaths_totalVars_le lt r hr
      have : lt.depth ≤ max lt.depth (max eq.depth gt.depth) := le_max_left _ _
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega
    · have := falsePaths_totalVars_le eq r hr
      have : eq.depth ≤ max lt.depth (max eq.depth gt.depth) :=
        (le_max_left _ _).trans (le_max_right _ _)
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega
    · have := falsePaths_totalVars_le gt r hr
      have : gt.depth ≤ max lt.depth (max eq.depth gt.depth) :=
        (le_max_right _ _).trans (le_max_right _ _)
      simp only [StrictPath.totalVars, PathStep.auxVars]; omega

private theorem falsePaths_eval_false :
    {m : ℕ} → (T : AlgCompTree Bool m) → ∀ π ∈ falsePaths T,
      ∀ v : Fin m → ℝ, v ∈ π.openDom → v ∈ π.eqSet → T.eval v = false
  | _, .leaf false, _, _, _, _, _ => rfl
  | _, .leaf true, _, h, _, _, _ => nomatch h
  | _, .compute op next, π, h, v, hD, hE => by
    cases op with
    | add a b =>
      simp only [falsePaths, List.mem_map] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact falsePaths_eval_false next r hr _ hD.2 hE.2
    | sub a b =>
      simp only [falsePaths, List.mem_map] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact falsePaths_eval_false next r hr _ hD.2 hE.2
    | mul a b =>
      simp only [falsePaths, List.mem_map] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact falsePaths_eval_false next r hr _ hD.2 hE.2
    | div a b =>
      simp only [falsePaths, List.mem_map] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact falsePaths_eval_false next r hr _ hD.2 hE.2
    | sqrt a =>
      simp only [falsePaths, List.mem_append, List.mem_map] at h
      rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have ha0 : a.eval v = 0 := hE.1
        simp only [AlgCompTree.eval_compute, AlgArithOp.eval_sqrt, ha0, Real.sqrt_zero]
        exact falsePaths_eval_false next r hr _ hD.2.2 hE.2.2
      · exact falsePaths_eval_false next r hr _ hD.2 hE.2
  | _, .branch a lt eq gt, π, h, v, hD, hE => by
    simp only [falsePaths, List.mem_append, List.mem_map] at h
    rcases h with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
    · have hlt : a.eval v < 0 := hD.1
      simp only [AlgCompTree.eval_branch, hlt, ↓reduceIte]
      exact falsePaths_eval_false lt r hr v hD.2 hE.2
    · have heq : a.eval v = 0 := hE.1
      simp only [AlgCompTree.eval_branch, heq, lt_irrefl, ↓reduceIte]
      exact falsePaths_eval_false eq r hr v hD.2 hE.2
    · have hgt : 0 < a.eval v := hD.1
      have hnotlt : ¬(a.eval v < 0) := by linarith
      have hnoteq : ¬(a.eval v = 0) := by linarith
      simp only [AlgCompTree.eval_branch, hnotlt, hnoteq, ↓reduceIte]
      exact falsePaths_eval_false gt r hr v hD.2 hE.2

/-- Walking down `T` with a continuous map `φ : (Fin m₀ → ℝ) → (Fin m → ℝ)` defined on a nonempty
open set `O ⊆ ℝ^{m₀}` selects a leaf `π ∈ falsePaths T` and a nonempty open subset `O' ⊆ O`
mapping into `π.openDom ∩ π.eqSet`. -/
private theorem exists_open_subset_falsePath {m₀ : ℕ} :
    {m : ℕ} → (T : AlgCompTree Bool m) →
    ∀ {O : Set (Fin m₀ → ℝ)} {φ : (Fin m₀ → ℝ) → (Fin m → ℝ)},
      IsOpen O → O.Nonempty → ContinuousOn φ O →
      (∀ v ∈ O, T.WellDefined (φ v) ∧ T.eval (φ v) = false) →
      ∃ π ∈ falsePaths T, ∃ O' : Set (Fin m₀ → ℝ),
        IsOpen O' ∧ O'.Nonempty ∧ O' ⊆ O ∧ ∀ v ∈ O', φ v ∈ π.openDom ∧ φ v ∈ π.eqSet
  | _, .leaf false, O, _, hO, hOne, _, _ =>
    ⟨.nil, List.mem_singleton_self _, O, hO, hOne, Set.Subset.rfl, fun _ _ ↦ ⟨trivial, trivial⟩⟩
  | _, .leaf true, _, _, _, ⟨v, hv⟩, _, hT => by
    have h := (hT v hv).2
    simp only [AlgCompTree.eval_leaf] at h
    exact absurd h (by decide)
  | _, .compute op next, O, φ, hO, hOne, hφ, hT => by
    cases op with
    | add a b =>
      have hφ' : ContinuousOn (fun v ↦ (PathStep.computeAdd a b).evalStep (φ v)) O := fun v hv ↦
        ((PathStep.computeAdd a b).analyticAt_evalStep trivial).continuousAt.continuousWithinAt.comp
          (hφ v hv) (Set.mapsTo_univ _ _)
      obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
        exists_open_subset_falsePath next hO hOne hφ' fun v hv ↦
          ⟨(hT v hv).1.2, (hT v hv).2⟩
      exact ⟨.cons (.computeAdd a b) r, List.mem_map_of_mem hr, O', hO', hO'ne, hsub,
        fun v hv ↦ ⟨⟨trivial, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
    | sub a b =>
      have hφ' : ContinuousOn (fun v ↦ (PathStep.computeSub a b).evalStep (φ v)) O := fun v hv ↦
        ((PathStep.computeSub a b).analyticAt_evalStep trivial).continuousAt.continuousWithinAt.comp
          (hφ v hv) (Set.mapsTo_univ _ _)
      obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
        exists_open_subset_falsePath next hO hOne hφ' fun v hv ↦
          ⟨(hT v hv).1.2, (hT v hv).2⟩
      exact ⟨.cons (.computeSub a b) r, List.mem_map_of_mem hr, O', hO', hO'ne, hsub,
        fun v hv ↦ ⟨⟨trivial, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
    | mul a b =>
      have hφ' : ContinuousOn (fun v ↦ (PathStep.computeMul a b).evalStep (φ v)) O := fun v hv ↦
        ((PathStep.computeMul a b).analyticAt_evalStep trivial).continuousAt.continuousWithinAt.comp
          (hφ v hv) (Set.mapsTo_univ _ _)
      obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
        exists_open_subset_falsePath next hO hOne hφ' fun v hv ↦
          ⟨(hT v hv).1.2, (hT v hv).2⟩
      exact ⟨.cons (.computeMul a b) r, List.mem_map_of_mem hr, O', hO', hO'ne, hsub,
        fun v hv ↦ ⟨⟨trivial, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
    | div a b =>
      have hφ' : ContinuousOn (fun v ↦ (PathStep.computeDiv a b).evalStep (φ v)) O := fun v hv ↦
        ((PathStep.computeDiv a b).analyticAt_evalStep
          (hT v hv).1.1).continuousAt.continuousWithinAt.comp (hφ v hv) (Set.mapsTo_univ _ _)
      obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
        exists_open_subset_falsePath next hO hOne hφ' fun v hv ↦
          ⟨(hT v hv).1.2, (hT v hv).2⟩
      exact ⟨.cons (.computeDiv a b) r, List.mem_map_of_mem hr, O', hO', hO'ne, hsub,
        fun v hv ↦ ⟨⟨(hT v (hsub hv)).1.1, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
    | sqrt a =>
      have haCont : ContinuousOn (fun v ↦ a.eval (φ v)) O :=
        a.continuous.comp_continuousOn hφ
      by_cases hpos : ∃ v ∈ O, 0 < a.eval (φ v)
      · let O₁ : Set (Fin m₀ → ℝ) := O ∩ {v | 0 < a.eval (φ v)}
        have hO₁ : IsOpen O₁ := haCont.isOpen_inter_preimage hO isOpen_Ioi
        have hO₁ne : O₁.Nonempty := by obtain ⟨v, hv, hp⟩ := hpos; exact ⟨v, hv, hp⟩
        have hφ' : ContinuousOn (fun v ↦ (PathStep.computeSqrtPos a).evalStep (φ v)) O₁ :=
          fun v hv ↦
            ((PathStep.computeSqrtPos a).analyticAt_evalStep
              hv.2).continuousAt.continuousWithinAt.comp
              ((hφ v hv.1).mono Set.inter_subset_left) (Set.mapsTo_univ _ _)
        obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
          exists_open_subset_falsePath next hO₁ hO₁ne hφ' fun v hv ↦
            ⟨(hT v hv.1).1.2, (hT v hv.1).2⟩
        exact ⟨.cons (.computeSqrtPos a) r,
          List.mem_append_right _ (List.mem_map_of_mem hr), O', hO', hO'ne,
          hsub.trans Set.inter_subset_left,
          fun v hv ↦ ⟨⟨(hsub hv).2, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
      · push Not at hpos
        have ha0 : ∀ v ∈ O, a.eval (φ v) = 0 := fun v hv ↦
          le_antisymm (hpos v hv) (hT v hv).1.1
        have hφ' : ContinuousOn (fun v ↦ PathStep.computeZero.evalStep (φ v)) O := fun v hv ↦
          (PathStep.computeZero.analyticAt_evalStep (v := φ v)
            trivial).continuousAt.continuousWithinAt.comp (hφ v hv) (Set.mapsTo_univ _ _)
        obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
          exists_open_subset_falsePath next hO hOne hφ' fun v hv ↦ by
            have h1 := (hT v hv).1.2
            have h2 := (hT v hv).2
            simp only [AlgCompTree.eval_compute, AlgArithOp.eval_sqrt, ha0 v hv, Real.sqrt_zero]
              at h1 h2
            exact ⟨h1, h2⟩
        exact ⟨.cons (.branchEq a) (.cons .computeZero r),
          List.mem_append_left _ (List.mem_map_of_mem hr), O', hO', hO'ne, hsub,
          fun v hv ↦ ⟨⟨trivial, trivial, (hmem v hv).1⟩,
            ⟨ha0 v (hsub hv), trivial, (hmem v hv).2⟩⟩⟩
  | _, .branch a lt eq gt, O, φ, hO, hOne, hφ, hT => by
    have haCont : ContinuousOn (fun v ↦ a.eval (φ v)) O :=
      a.continuous.comp_continuousOn hφ
    by_cases hlt : ∃ v ∈ O, a.eval (φ v) < 0
    · let O₁ := O ∩ {v | a.eval (φ v) < 0}
      have hO₁ : IsOpen O₁ := haCont.isOpen_inter_preimage hO isOpen_Iio
      have hO₁ne : O₁.Nonempty := by obtain ⟨v, hv, hp⟩ := hlt; exact ⟨v, hv, hp⟩
      obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
        exists_open_subset_falsePath lt hO₁ hO₁ne (hφ.mono Set.inter_subset_left) fun v hv ↦ by
          have hltv : a.eval (φ v) < 0 := hv.2
          have h1 := (hT v hv.1).1.1 hltv
          have h2 := (hT v hv.1).2
          simp only [AlgCompTree.eval_branch, hltv, ↓reduceIte] at h2
          exact ⟨h1, h2⟩
      exact ⟨.cons (.branchLt a) r,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr)),
        O', hO', hO'ne, hsub.trans Set.inter_subset_left,
        fun v hv ↦ ⟨⟨(hsub hv).2, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
    · by_cases hgt : ∃ v ∈ O, 0 < a.eval (φ v)
      · let O₁ := O ∩ {v | 0 < a.eval (φ v)}
        have hO₁ : IsOpen O₁ := haCont.isOpen_inter_preimage hO isOpen_Ioi
        have hO₁ne : O₁.Nonempty := by obtain ⟨v, hv, hp⟩ := hgt; exact ⟨v, hv, hp⟩
        obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
          exists_open_subset_falsePath gt hO₁ hO₁ne (hφ.mono Set.inter_subset_left) fun v hv ↦ by
            have hgtv : 0 < a.eval (φ v) := hv.2
            have h1 := (hT v hv.1).1.2.2 hgtv
            have h2 := (hT v hv.1).2
            have hnotlt : ¬(a.eval (φ v) < 0) := by linarith
            have hnoteq : ¬(a.eval (φ v) = 0) := by linarith
            simp only [AlgCompTree.eval_branch, hnotlt, hnoteq, ↓reduceIte] at h2
            exact ⟨h1, h2⟩
        exact ⟨.cons (.branchGt a) r,
          List.mem_append_right _ (List.mem_map_of_mem hr),
          O', hO', hO'ne, hsub.trans Set.inter_subset_left,
          fun v hv ↦ ⟨⟨(hsub hv).2, (hmem v hv).1⟩, ⟨trivial, (hmem v hv).2⟩⟩⟩
      · push Not at hlt hgt
        have ha0 : ∀ v ∈ O, a.eval (φ v) = 0 := fun v hv ↦ le_antisymm (hgt v hv) (hlt v hv)
        obtain ⟨r, hr, O', hO', hO'ne, hsub, hmem⟩ :=
          exists_open_subset_falsePath eq hO hOne hφ fun v hv ↦ by
            have h1 := (hT v hv).1.2.1 (ha0 v hv)
            have h2 := (hT v hv).2
            simp only [AlgCompTree.eval_branch, ha0 v hv, lt_irrefl, ↓reduceIte] at h2
            exact ⟨h1, h2⟩
        exact ⟨.cons (.branchEq a) r,
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)),
          O', hO', hO'ne, hsub,
          fun v hv ↦ ⟨⟨trivial, (hmem v hv).1⟩, ⟨ha0 v (hsub hv), (hmem v hv).2⟩⟩⟩

private theorem connected_subset_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {C U : Set X} (hC : IsPreconnected C) (hU : IsOpen U) {v₀ : X} (hv₀C : v₀ ∈ C)
    (hv₀U : v₀ ∈ U) (hfr : Disjoint C (frontier U)) : C ⊆ U := by
  have hcov : C ⊆ U ∪ (closure U)ᶜ := by
    intro v hvC
    by_cases hv : v ∈ U
    · exact Or.inl hv
    · right
      intro hvCl
      have hvFr : v ∈ frontier U := ⟨hvCl, by rwa [hU.interior_eq]⟩
      exact Set.disjoint_left.mp hfr hvC hvFr
  have hdisj : Disjoint U (closure U)ᶜ := by
    rw [Set.disjoint_left]
    intro x hxU hxC; exact hxC (subset_closure hxU)
  intro v hvC
  rcases hcov hvC with hvU | hvOut
  · exact hvU
  · exfalso
    have hne1 : (C ∩ U).Nonempty := ⟨v₀, hv₀C, hv₀U⟩
    have hne2 : (C ∩ (closure U)ᶜ).Nonempty := ⟨v, hvC, hvOut⟩
    obtain ⟨w, _, hwU, hwC⟩ := hC U (closure U)ᶜ hU isClosed_closure.isOpen_compl hcov hne1 hne2
    exact Set.disjoint_left.mp hdisj hwU hwC

private theorem list_sum_sq_totalDegree_le {N : ℕ} :
    ∀ (es : List (MvPolynomial (Fin N) ℝ)),
      (∀ e ∈ es, e.totalDegree ≤ 2) → (es.map (· ^ 2)).sum.totalDegree ≤ 4
  | [], _ => by simp
  | e :: es, h => by
    simp only [List.map_cons, List.sum_cons]
    exact deg_add_le (deg_sq_le (h e List.mem_cons_self))
      (list_sum_sq_totalDegree_le es fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))

private theorem list_sum_sq_eval_nonneg {N : ℕ} (x : Fin N → ℝ) :
    ∀ es : List (MvPolynomial (Fin N) ℝ), 0 ≤ MvPolynomial.eval x (es.map (· ^ 2)).sum
  | [] => by simp
  | e :: es => by
    simp only [List.map_cons, List.sum_cons, map_add, map_pow]
    exact add_nonneg (sq_nonneg _) (list_sum_sq_eval_nonneg x es)

private theorem list_sum_sq_eval_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) :
    ∀ es : List (MvPolynomial (Fin N) ℝ),
      MvPolynomial.eval x (es.map (· ^ 2)).sum = 0 ↔ ∀ e ∈ es, MvPolynomial.eval x e = 0
  | [] => by simp
  | e :: es => by
    simp only [List.map_cons, List.sum_cons, map_add, map_pow, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have h1 : 0 ≤ MvPolynomial.eval x e ^ 2 := sq_nonneg _
      have h2 : 0 ≤ MvPolynomial.eval x (es.map (· ^ 2)).sum := list_sum_sq_eval_nonneg x es
      have he0 : MvPolynomial.eval x e ^ 2 = 0 := by linarith
      have hes0 : MvPolynomial.eval x (es.map (· ^ 2)).sum = 0 := by linarith
      exact ⟨sq_eq_zero_iff.mp he0, (list_sum_sq_eval_eq_zero_iff x es).mp hes0⟩
    · rintro ⟨h1, h2⟩
      rw [h1, (list_sum_sq_eval_eq_zero_iff x es).mpr h2]; ring

/-- **Ben-Or Topological Lower Bound (`main.tex:708`)**: Let `T : AlgCompTree Bool m` have depth
`≤ H`. If `U : Fin M → Set (Fin m → ℝ)` are pairwise disjoint nonempty open sets on which `T` is
well-defined and returns `false`, and every `frontier (U j)` lies in `closure YesSet` where `T`
returns `true`, then `M ≤ 3 ^ H * 5 ^ (m + 3 * H)`. -/
theorem ben_or_open_bound {m H M : ℕ} (T : AlgCompTree Bool m)
    (hdepth : T.depth ≤ H)
    (YesSet : Set (Fin m → ℝ))
    (hYes : ∀ v ∈ YesSet, T.WellDefined v ∧ T.eval v = true)
    (U : Fin M → Set (Fin m → ℝ))
    (hUopen : ∀ j, IsOpen (U j))
    (hUne : ∀ j, (U j).Nonempty)
    (hUdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hUfalse : ∀ j, ∀ v ∈ U j, T.WellDefined v ∧ T.eval v = false)
    (hUfront : ∀ j, frontier (U j) ⊆ closure YesSet) :
    M ≤ 3 ^ H * 5 ^ (m + 3 * H) := by
  classical
  have hAssign : ∀ j : Fin M,
      ∃ π ∈ falsePaths T, ∃ O : Set (Fin m → ℝ),
        IsOpen O ∧ O.Nonempty ∧ O ⊆ U j ∧ ∀ v ∈ O, v ∈ π.openDom ∧ v ∈ π.eqSet := fun j ↦
    exists_open_subset_falsePath T (φ := id) (hUopen j) (hUne j) continuousOn_id (hUfalse j)
  have hPerPath : ∀ π ∈ falsePaths T,
      (Finset.univ.filter (fun j : Fin M ↦
        ∃ O : Set (Fin m → ℝ),
          IsOpen O ∧ O.Nonempty ∧ O ⊆ U j ∧ ∀ v ∈ O, v ∈ π.openDom ∧ v ∈ π.eqSet)).card ≤
        5 ^ (m + 3 * H) := by
    intro π hπ
    set Sπ := Finset.univ.filter (fun j : Fin M ↦
      ∃ O : Set (Fin m → ℝ),
        IsOpen O ∧ O.Nonempty ∧ O ⊆ U j ∧ ∀ v ∈ O, v ∈ π.openDom ∧ v ∈ π.eqSet)
    let N := π.totalVars
    let F : MvPolynomial (Fin N) ℝ := (π.eqs.map (· ^ 2)).sum
    have hFnn : ∀ x, 0 ≤ MvPolynomial.eval x F := fun x ↦ list_sum_sq_eval_nonneg x π.eqs
    have hFdeg : F.totalDegree ≤ 5 :=
      (list_sum_sq_totalDegree_le π.eqs π.eqs_deg_le).trans (by decide)
    let eS : Fin Sπ.card ≃ Sπ := (Fintype.equivFinOfCardEq (Fintype.card_coe Sπ)).symm
    let Oof : Fin Sπ.card → Set (Fin m → ℝ) := fun r ↦
      Classical.choose (Finset.mem_filter.mp (eS r).2).2
    have hOof : ∀ r, IsOpen (Oof r) ∧ (Oof r).Nonempty ∧ Oof r ⊆ U (eS r).1 ∧
        ∀ v ∈ Oof r, v ∈ π.openDom ∧ v ∈ π.eqSet := fun r ↦
      Classical.choose_spec (Finset.mem_filter.mp (eS r).2).2
    let vof : Fin Sπ.card → (Fin m → ℝ) := fun r ↦ (hOof r).2.1.some
    have hvof : ∀ r, vof r ∈ Oof r := fun r ↦ (hOof r).2.1.some_mem
    let Cof : Fin Sπ.card → Set (Fin m → ℝ) := fun r ↦ connectedComponentIn π.openDom (vof r)
    have hCof_sub : ∀ r, Cof r ⊆ U (eS r).1 := by
      intro r
      have hvDom : vof r ∈ π.openDom := ((hOof r).2.2.2 _ (hvof r)).1
      have hCconn : IsPreconnected (Cof r) := isPreconnected_connectedComponentIn
      have hCsubDom : Cof r ⊆ π.openDom := connectedComponentIn_subset π.openDom (vof r)
      have hCopen : IsOpen (Cof r) := π.isOpen_openDom.connectedComponentIn
      have hvC : vof r ∈ Cof r := mem_connectedComponentIn hvDom
      have hCeq : Cof r ⊆ π.eqSet :=
        π.preimage_eqSet_of_analytic (φ := id) hCconn analyticOnNhd_id hCsubDom
          (hOof r).1 ⟨vof r, hvof r, hvC⟩ (fun v hv ↦ ((hOof r).2.2.2 v hv).2)
      have hCdisjYes : Disjoint (Cof r) YesSet := by
        rw [Set.disjoint_left]
        intro v hvC hvYes
        have hf := falsePaths_eval_false T π hπ v (hCsubDom hvC) (hCeq hvC)
        have ht := (hYes v hvYes).2
        rw [hf] at ht; exact Bool.false_ne_true ht
      have hCdisjCl : Disjoint (Cof r) (closure YesSet) := by
        rw [Set.disjoint_left]
        intro v hvC hvCl
        obtain ⟨w, hwC, hwY⟩ := mem_closure_iff.mp hvCl (Cof r) hCopen hvC
        exact Set.disjoint_left.mp hCdisjYes hwC hwY
      have hCdisjFr : Disjoint (Cof r) (frontier (U (eS r).1)) :=
        hCdisjCl.mono_right (hUfront (eS r).1)
      exact connected_subset_of_disjoint_frontier hCconn (hUopen (eS r).1) hvC
        ((hOof r).2.2.1 (hvof r)) hCdisjFr
    let projZ : {x : Fin N → ℝ // MvPolynomial.eval x F = 0} → (Fin m → ℝ) :=
      fun x ↦ projVec π.le_totalVars x.1
    have hprojZ_cont : Continuous projZ :=
      (continuous_pi fun (i : Fin m) ↦
        continuous_apply (⟨i.1, lt_of_lt_of_le i.2 π.le_totalVars⟩ : Fin N)).comp
        continuous_subtype_val
    have hprojZ_dom : ∀ x, projZ x ∈ π.openDom := fun x ↦
      (π.eqs_spec.1 x.1 ((list_sum_sq_eval_eq_zero_iff x.1 π.eqs).mp x.2)).1
    let Kof : Fin Sπ.card → Set {x : Fin N → ℝ // MvPolynomial.eval x F = 0} :=
      fun r ↦ projZ ⁻¹' Cof r
    have hKclopen : ∀ r, IsClopen (Kof r) := by
      intro r
      let pDom : {x : Fin N → ℝ // MvPolynomial.eval x F = 0} → π.openDom :=
        fun x ↦ ⟨projZ x, hprojZ_dom x⟩
      have hpDom_cont : Continuous pDom := hprojZ_cont.subtype_mk hprojZ_dom
      have hC_clopen_in : IsClopen {y : π.openDom | y.1 ∈ Cof r} := by
        have hvDom : vof r ∈ π.openDom := ((hOof r).2.2.2 _ (hvof r)).1
        have hImg : Cof r = Subtype.val '' connectedComponent (⟨vof r, hvDom⟩ : π.openDom) :=
          connectedComponentIn_eq_image hvDom
        have hEq : {y : π.openDom | y.1 ∈ Cof r} =
            connectedComponent (⟨vof r, hvDom⟩ : π.openDom) := by
          ext ⟨y, hy⟩
          simp [hImg]
        rw [hEq]
        have : LocallyConnectedSpace π.openDom := π.isOpen_openDom.locallyConnectedSpace
        exact isClopen_connectedComponent
      have hpre : Kof r = pDom ⁻¹' {y : π.openDom | y.1 ∈ Cof r} := rfl
      rw [hpre]
      exact hC_clopen_in.preimage hpDom_cont
    have hKne : ∀ r, (Kof r).Nonempty := by
      intro r
      have hv := (hOof r).2.2.2 (vof r) (hvof r)
      obtain ⟨x, hx, hpx⟩ := π.eqs_spec.2 (vof r) hv.1 hv.2
      refine ⟨⟨x, (list_sum_sq_eval_eq_zero_iff x π.eqs).mpr hx⟩, ?_⟩
      change projVec π.le_totalVars x ∈ Cof r
      rw [hpx]
      exact mem_connectedComponentIn hv.1
    have hKdisj : Pairwise fun r₁ r₂ ↦ Disjoint (Kof r₁) (Kof r₂) := by
      intro r₁ r₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hje : (eS r₁).1 ≠ (eS r₂).1 := fun h ↦ hne (eS.injective (Subtype.ext h))
      exact Set.disjoint_left.mp (hUdisj hje) (hCof_sub r₁ hx₁) (hCof_sub r₂ hx₂)
    have hMT := card_clopen_le_pow (N := N) (M := Sπ.card) (ell := 5) (by decide)
      (⟨3, rfl⟩ : Even (5 + 1)) F hFnn hFdeg Kof hKclopen hKne hKdisj
    have hNle : N ≤ m + 3 * H := by
      have h1 := falsePaths_totalVars_le T π hπ
      dsimp only [N]; omega
    exact hMT.trans (Nat.pow_le_pow_right (by decide) hNle)
  have hcov : (Finset.univ : Finset (Fin M)) ⊆
      (falsePaths T).toFinset.biUnion (fun π ↦
        Finset.univ.filter (fun j : Fin M ↦
          ∃ O : Set (Fin m → ℝ),
            IsOpen O ∧ O.Nonempty ∧ O ⊆ U j ∧ ∀ v ∈ O, v ∈ π.openDom ∧ v ∈ π.eqSet)) := by
    intro j _
    obtain ⟨π, hπ, O, hO⟩ := hAssign j
    exact Finset.mem_biUnion.mpr ⟨π, List.mem_toFinset.mpr hπ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, O, hO⟩⟩
  have hcard : M ≤ (falsePaths T).toFinset.card * 5 ^ (m + 3 * H) := by
    calc M = (Finset.univ : Finset (Fin M)).card := by simp
      _ ≤ ((falsePaths T).toFinset.biUnion _).card := Finset.card_le_card hcov
      _ ≤ ∑ π ∈ (falsePaths T).toFinset,
            (Finset.univ.filter (fun j : Fin M ↦
              ∃ O : Set (Fin m → ℝ),
                IsOpen O ∧ O.Nonempty ∧ O ⊆ U j ∧ ∀ v ∈ O, v ∈ π.openDom ∧ v ∈ π.eqSet)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _π ∈ (falsePaths T).toFinset, 5 ^ (m + 3 * H) :=
            Finset.sum_le_sum fun π hπ ↦ hPerPath π (List.mem_toFinset.mp hπ)
      _ = (falsePaths T).toFinset.card * 5 ^ (m + 3 * H) := by simp
  have hlen : (falsePaths T).toFinset.card ≤ 3 ^ H :=
    (List.toFinset_card_le _).trans ((falsePaths_length_le T).trans
      (Nat.pow_le_pow_right (by decide) hdepth))
  exact hcard.trans (Nat.mul_le_mul_right _ hlen)

end

end Papers.arxiv_2106_05638
