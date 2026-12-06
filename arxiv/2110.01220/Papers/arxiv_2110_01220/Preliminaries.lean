module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Pang, Menglong Xue, Na Xu, "A New
   Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and
   Application", arXiv:2110.01220, https://arxiv.org/abs/2110.01220. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ

import PaperLib.Optimization.NonlinearProgramming.CRCQ
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Cardinality-Constrained Optimization Preliminaries, Relaxed Problem, and Stationarity

Foundational definitions, continuous-relaxation equivalences, stationarity concepts (CC-S and
CC-M), Mangasarian–Fromovitz constraint qualification (MFCQ), and signed conic Carathéodory
reduction for cardinality-constrained optimization problems (CCOP) on `EuclideanSpace ℝ (Fin n)`,
together with reusable $C^1$ positive-part penalty calculus helpers.

## Main declarations

- Primitives & calculus: `zeroSupport`, `nonzeroSupport`,
  `l0Card`, `onesVec`, `basisVec`,
  `hadamardProd`, `vecPosPart`, `vecMin`,
  `vecLe`, `multiplierSupNorm`,
  `continuous_multiplierSupNorm`, `abs_max_zero_sub_max_zero_le`,
  `max_add_sub_max_le`, `max_add_sub_max_le_max`,
  `hasDerivAt_half_sq`, `hasDerivAt_half_sq_posPart`,
  `contDiff_one_half_sq_posPart`, `hasGradientAt_half_sq_posPart`,
  `gradient_half_sq_posPart`, `contDiff_one_half_sq_posPart_comp`,
  `contDiffAt_one_half_sq_posPart_comp`, `hasGradientAt_half_sq`,
  `gradient_half_sq`, `contDiff_half_sq_comp`,
  `contDiff_one_half_sq_comp`, `hasGradientAt_coord`,
  `gradient_coord`, `contDiff_coord`.
- CCOP, TNLP & relaxed problem: `CardinalityProgram`,
  `CardinalityProgram.IsSmooth`, `CardinalityProgram.ineqVec`,
  `CardinalityProgram.eqVec`, `CardinalityProgram.gradCombo`,
  `CardinalityProgram.activeIneq`, `CardinalityProgram.IsFeasible`,
  `CardinalityProgram.feasibleSet`, `CardinalityProgram.IsGlobalMin`,
  `CardinalityProgram.IsLocalMin`, `CardinalityProgram.IsTNLPFeasible`,
  `CardinalityProgram.tnlpFeasibleSet`,
  `CardinalityProgram.tnlpFeasibleSet_subset_feasibleSet`,
  `CardinalityProgram.IsLocalMin.isLocalMinOn_tnlpFeasibleSet`,
  `CardinalityProgram.IsRelaxFeasible`,
  `CardinalityProgram.relaxFeasibleSet`,
  `CardinalityProgram.IsRelaxGlobalMin`,
  `CardinalityProgram.IsRelaxLocalMin`,
  `CardinalityProgram.canonicalAuxVec`,
  `CardinalityProgram.isFeasible_iff_exists_isRelaxFeasible`,
  `CardinalityProgram.isGlobalMin_iff_exists_isRelaxGlobalMin`,
  `CardinalityProgram.exists_isRelaxLocalMin_of_isLocalMin`,
  `CardinalityProgram.isLocalMin_of_isRelaxLocalMin_of_l0Card_eq`.
- Stationarity, sign separation, MFCQ & signed Carathéodory:
  `CardinalityProgram.IsCCSStationary`,
  `CardinalityProgram.IsCCMStationary`,
  `CardinalityProgram.IsRelaxCCMStationary`,
  `CardinalityProgram.IsCCSStationary.isRelaxCCMStationary`,
  `CardinalityProgram.IsCCSStationary.isCCMStationary`,
  `CardinalityProgram.exists_isCCSStationary_of_isCCMStationary`,
  `CardinalityProgram.exists_isCCSStationary_of_isRelaxCCMStationary`,
  `CardinalityProgram.IsUnrestrictedCCMStationary`, `erratum1Program`,
  `erratum1Point`, `erratum1AuxVec`,
  `erratum1Program_isSmooth`, `erratum1Program_isRelaxFeasible`,
  `erratum1Program_isFeasible`,
  `erratum1Program_isUnrestrictedCCMStationary`,
  `not_erratum1Program_isCCMStationary`,
  `erratum1Program_not_tendsto_zero`,
  `CardinalityProgram.baseFeasibleSet`, `CardinalityProgram.toBaseNLP`,
  `CardinalityProgram.SatisfiesMFCQ`,
  `CardinalityProgram.satisfiesMFCQ_iff_toBaseNLP_hasMFCQ`,
  `exists_signed_linearIndependent_subfamily`,
  `exists_strict_separating_dir_of_linearIndependent`.

## Source correspondence

Anchored to `arXiv:2110.01220v1`, Section 1 notation (line 115), Section 2 (lines 118–169 and
199–206), and Section 5 signed conic Carathéodory reduction (lines 593–602):

- Line 115 (notation): `zeroSupport` ($I_0(x)$), `nonzeroSupport` ($I_\pm(x)$), `l0Card`
  ($\|x\|_0$), `onesVec` ($e$), `basisVec` ($e_\imath$), `hadamardProd` ($x \circ y$),
  `vecPosPart` ($u_+$), `vecMin`, `vecLe`, `CardinalityProgram.activeIneq` ($I_g(x)$), and
  `multiplierSupNorm` ($\|(1, \lambda, \mu, \gamma)\|_\infty$, line 219).
- Lines 118–145 (`\eqref{primary_problem}`, `\eqref{TNLP}`, `\eqref{relax_problem}`,
  Proposition 2.1): `CardinalityProgram`, `IsFeasible`, `IsGlobalMin`, `IsLocalMin`,
  `IsTNLPFeasible`, `IsRelaxFeasible`, `IsRelaxGlobalMin`, `IsRelaxLocalMin`, `canonicalAuxVec`,
  `isFeasible_iff_exists_isRelaxFeasible`, `isGlobalMin_iff_exists_isRelaxGlobalMin`,
  `exists_isRelaxLocalMin_of_isLocalMin`, `isLocalMin_of_isRelaxLocalMin_of_l0Card_eq`.
- Lines 148–168 (Definition 2.1, Proposition 2.2 ``): `IsCCSStationary`,
  `IsCCMStationary`, `IsRelaxCCMStationary`, `IsCCSStationary.isRelaxCCMStationary`,
  `IsCCSStationary.isCCMStationary`, `exists_isCCSStationary_of_isCCMStationary`,
  `exists_isCCSStationary_of_isRelaxCCMStationary`.
- Lines 199–206 (Definition 2.3 ``): `baseFeasibleSet`, `toBaseNLP`, `SatisfiesMFCQ`,
  `satisfiesMFCQ_iff_toBaseNLP_hasMFCQ`.
- Lines 593–602 (Andreani et al. 2012 Lemma 1 and LICQ/MFCQ strict direction step):
  `exists_signed_linearIndependent_subfamily`,
  `exists_strict_separating_dir_of_linearIndependent`.

## Formalization Notes

- **Statement discrepancy in Definition 2.1 (lines 151 and 156, inequality multiplier sign)**:
  Definition 2.1 writes $(\lambda, \mu, \gamma) \in \mathbb{R}^m \times \mathbb{R}^p \times
  \mathbb{R}^n$ without explicitly stating $\lambda \in \mathbb{R}_+^m$, whereas the KKT
  characterizations of the relaxed problem and $TNLP(x^*)$ (Section 1, line 100) and all results
  in Sections 3–5 (Definition 3.1 on line 211, $\Theta(x, \alpha, \beta)$ on line 320, $-\nabla
  f(x^*) \in \Theta(x^*, 0, 0)$ on line 329, and Theorem 4.1(i) on line 404) require $\lambda \in
  \mathbb{R}_+^m$. Accordingly, `IsCCSStationary` and `IsCCMStationary` include `∀ i, 0 ≤ lam i`.
  We also define the sign-unrestricted counterpart `IsUnrestrictedCCMStationary` and show on
  `erratum1Program` ($\min x_0$ subject to $x_0 - 1 \le 0$ and $\|x\|_0 \le 1$ on $\mathbb{R}^2$
  at $x^* = (1, 0)$) that `IsUnrestrictedCCMStationary` holds via $\lambda_0 = -1$ whereas
  `IsCCMStationary` fails and no sequence with $\lambda^k \ge 0$ and $\gamma_0^k = 0$ can send the
  stationarity residual to $0$.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2110_01220

open Optimization

/-! ### 1. Support Sets, $\ell_0$ Cardinality, Vector Primitives, and $C^1$ Calculus Helpers -/

section VectorPrimitives
variable {n : ℕ}

/-- Zero-coordinate index set $I_0(x) = \{i \mid x_i = 0\}$ of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def zeroSupport (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i = 0)
theorem zeroSupport_def (x : EuclideanSpace ℝ (Fin n)) :
    zeroSupport x = Finset.univ.filter (fun i ↦ x i = 0) := rfl
@[simp, grind =] theorem mem_zeroSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ zeroSupport x ↔ x i = 0 := Finset.mem_filter_univ i
@[simp, grind =] theorem zeroSupport_zero :
    zeroSupport (0 : EuclideanSpace ℝ (Fin n)) = Finset.univ := by ext i; simp

/-- Nonzero-coordinate support $I_\pm(x) = \{i \mid x_i \ne 0\}$ of `x`. -/
noncomputable def nonzeroSupport (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i ≠ 0)
theorem nonzeroSupport_def (x : EuclideanSpace ℝ (Fin n)) :
    nonzeroSupport x = Finset.univ.filter (fun i ↦ x i ≠ 0) := rfl
@[simp, grind =] theorem mem_nonzeroSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ nonzeroSupport x ↔ x i ≠ 0 := Finset.mem_filter_univ i
@[simp, grind =] theorem nonzeroSupport_zero :
    nonzeroSupport (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by ext i; simp
/-- `zeroSupport x` and `nonzeroSupport x` are disjoint. -/
theorem disjoint_zeroSupport_nonzeroSupport (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (zeroSupport x) (nonzeroSupport x) :=
  Finset.disjoint_left.2 fun _ h0 hne ↦ (mem_nonzeroSupport_iff.1 hne) (mem_zeroSupport_iff.1 h0)
/-- `zeroSupport x` and `nonzeroSupport x` partition `Finset.univ`. -/
theorem zeroSupport_union_nonzeroSupport (x : EuclideanSpace ℝ (Fin n)) :
    zeroSupport x ∪ nonzeroSupport x = Finset.univ := by ext i; simp [em]
/-- An index fails to lie in `nonzeroSupport x` iff it lies in `zeroSupport x`. -/
theorem notMem_nonzeroSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∉ nonzeroSupport x ↔ i ∈ zeroSupport x := by simp
/-- An index fails to lie in `zeroSupport x` iff it lies in `nonzeroSupport x`. -/
theorem notMem_zeroSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∉ zeroSupport x ↔ i ∈ nonzeroSupport x := by simp

/-- Near `x`, every nonzero coordinate of `x` remains nonzero. -/
theorem eventually_nonzeroSupport_subset (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in 𝓝 x, nonzeroSupport x ⊆ nonzeroSupport y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 := Filter.eventually_all.2 fun i ↦
    if hi : x i = 0 then Eventually.of_forall fun _ h ↦ absurd hi h
    else ((EuclideanSpace.proj i).continuous.continuousAt.eventually
      (isOpen_ne.mem_nhds hi)).mono fun _ hy _ ↦ hy
  exact hev.mono fun _ hy i hi ↦ mem_nonzeroSupport_iff.2 (hy i (mem_nonzeroSupport_iff.1 hi))

/-- Near `x`, the zero-coordinate set cannot expand beyond `zeroSupport x`. -/
theorem eventually_zeroSupport_subset (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in 𝓝 x, zeroSupport y ⊆ zeroSupport x :=
  (eventually_nonzeroSupport_subset x).mono fun _ hy i hi ↦ by
    by_contra hnot
    exact (mem_nonzeroSupport_iff.1 (hy (notMem_zeroSupport_iff.1 hnot))) (mem_zeroSupport_iff.1 hi)

/-- Cardinality ($\ell_0$ pseudonorm) $\|x\|_0 = |I_\pm(x)|$ counting nonzero coordinates of `x`. -/
noncomputable def l0Card (x : EuclideanSpace ℝ (Fin n)) : ℕ := (nonzeroSupport x).card
theorem l0Card_def (x : EuclideanSpace ℝ (Fin n)) : l0Card x = (nonzeroSupport x).card := rfl
@[simp, grind =] theorem l0Card_zero : l0Card (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l0Card_def]
/-- The $\ell_0$ cardinality of `x : EuclideanSpace ℝ (Fin n)` never exceeds `n`. -/
theorem l0Card_le (x : EuclideanSpace ℝ (Fin n)) : l0Card x ≤ n := by
  simpa [l0Card_def] using Finset.card_le_univ (nonzeroSupport x)
/-- Partition identity `|I_0(x)| + ‖x‖_0 = n`. -/
theorem card_zeroSupport_add_l0Card (x : EuclideanSpace ℝ (Fin n)) :
    (zeroSupport x).card + l0Card x = n := by
  rw [l0Card_def, ← Finset.card_union_of_disjoint (disjoint_zeroSupport_nonzeroSupport x),
    zeroSupport_union_nonzeroSupport, Finset.card_fin]
/-- Inclusion of zero supports reverses $\ell_0$ cardinality. -/
theorem l0Card_le_of_zeroSupport_subset {x y : EuclideanSpace ℝ (Fin n)}
    (h : zeroSupport x ⊆ zeroSupport y) : l0Card y ≤ l0Card x :=
  Finset.card_le_card fun i hi ↦ by
    rw [← notMem_zeroSupport_iff] at hi ⊢; exact fun hix ↦ hi (h hix)
/-- Lower semicontinuity of `l0Card`: `l0Card x ≤ l0Card y` holds on a neighborhood of `x`. -/
theorem eventually_l0Card_ge (x : EuclideanSpace ℝ (Fin n)) : ∀ᶠ y in 𝓝 x, l0Card x ≤ l0Card y :=
  (eventually_nonzeroSupport_subset x).mono fun _ hy ↦ Finset.card_le_card hy

/-- All-ones vector $e = (1, \dots, 1)^T \in \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl
@[simp, grind =] theorem inner_onesVec_left (x : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, x⟫_ℝ = ∑ i : Fin n, x i := by simp [PiLp.inner_apply]
@[simp, grind =] theorem inner_onesVec_right (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, onesVec n⟫_ℝ = ∑ i : Fin n, x i := by simp [PiLp.inner_apply]

/-- Standard `i`-th unit basis vector $e_i \in \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def basisVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)
theorem basisVec_def (i : Fin n) : basisVec i = EuclideanSpace.single i (1 : ℝ) := rfl
@[simp, grind =] theorem basisVec_apply (i j : Fin n) :
    basisVec i j = if j = i then 1 else 0 := by simp [basisVec_def, PiLp.single_apply]
@[simp, grind =] theorem inner_basisVec_left (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪basisVec i, x⟫_ℝ = x i := by simp [basisVec_def, EuclideanSpace.inner_single_left]
@[simp, grind =] theorem inner_basisVec_right (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, basisVec i⟫_ℝ = x i := by simp [basisVec_def, EuclideanSpace.inner_single_right]
/-- Coordinate expansion `∑ i, x i • basisVec i = x` in `EuclideanSpace ℝ (Fin n)`. -/
theorem sum_smul_basisVec (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, x i • basisVec i = x := by ext j; simp [Finset.sum_apply]

/-- Entrywise (Hadamard) product $x \circ y$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hadamardProd (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)
theorem hadamardProd_def (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x y = WithLp.toLp 2 (fun i ↦ x i * y i) := rfl
@[simp, grind =] theorem hadamardProd_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardProd x y i = x i * y i := rfl
/-- Commutativity of the Hadamard product `x ∘ y = y ∘ x`. -/
theorem hadamardProd_comm (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x y = hadamardProd y x := by ext i; simp [mul_comm]
@[simp, grind =] theorem hadamardProd_zero_left (y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd 0 y = 0 := by ext i; simp
@[simp, grind =] theorem hadamardProd_zero_right (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x 0 = 0 := by ext i; simp
@[simp, grind =] theorem hadamardProd_onesVec_left (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (onesVec n) x = x := by ext i; simp
@[simp, grind =] theorem hadamardProd_onesVec_right (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (onesVec n) = x := by ext i; simp
/-- `hadamardProd x y = 0` iff at every coordinate either `x i = 0` or `y i = 0`. -/
theorem hadamardProd_eq_zero_iff {x y : EuclideanSpace ℝ (Fin n)} :
    hadamardProd x y = 0 ↔ ∀ i : Fin n, x i = 0 ∨ y i = 0 :=
  ⟨fun h i ↦ mul_eq_zero.1 (by simpa using congr_arg (fun z ↦ z i) h),
    fun h ↦ by ext i; simpa using mul_eq_zero.2 (h i)⟩
/-- Continuity of `hadamardProd` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_hadamardProd :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardProd p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj i).continuous.comp continuous_snd))

end VectorPrimitives

section PosPartAndVecOrder
variable {m : ℕ}

/-- Componentwise positive part $u_+ = \max(u, 0)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecPosPart (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max (u i) 0)
theorem vecPosPart_def (u : EuclideanSpace ℝ (Fin m)) :
    vecPosPart u = WithLp.toLp 2 (fun i ↦ max (u i) 0) := rfl
@[simp, grind =] theorem vecPosPart_apply (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecPosPart u i = max (u i) 0 := rfl
@[simp, grind =] theorem vecPosPart_zero : vecPosPart (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i; simp
/-- Every coordinate of `vecPosPart u` is nonnegative. -/
theorem vecPosPart_nonneg (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) : 0 ≤ vecPosPart u i :=
  le_max_right _ _
/-- `vecPosPart u = 0` iff every coordinate of `u` is nonpositive. -/
theorem vecPosPart_eq_zero_iff {u : EuclideanSpace ℝ (Fin m)} :
    vecPosPart u = 0 ↔ ∀ i : Fin m, u i ≤ 0 :=
  ⟨fun h i ↦ max_eq_right_iff.1 (by simpa using congr_arg (fun z ↦ z i) h),
    fun h ↦ by ext i; simpa using max_eq_right (h i)⟩
/-- Continuity of `vecPosPart` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_vecPosPart :
    Continuous (vecPosPart : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ ((EuclideanSpace.proj i).continuous).max continuous_const)

/-- Componentwise minimum $\min(u, v)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecMin (u v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ min (u i) (v i))
theorem vecMin_def (u v : EuclideanSpace ℝ (Fin m)) :
    vecMin u v = WithLp.toLp 2 (fun i ↦ min (u i) (v i)) := rfl
@[simp, grind =] theorem vecMin_apply (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecMin u v i = min (u i) (v i) := rfl
/-- Commutativity of `vecMin`. -/
theorem vecMin_comm (u v : EuclideanSpace ℝ (Fin m)) : vecMin u v = vecMin v u := by
  ext i; simp [min_comm]
/-- Continuity of `vecMin` on `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_vecMin :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ vecMin p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).min
      ((EuclideanSpace.proj i).continuous.comp continuous_snd))

/-- Componentwise inequality $u \le v$ on `EuclideanSpace ℝ (Fin m)`. -/
def vecLe (u v : EuclideanSpace ℝ (Fin m)) : Prop := ∀ i, u i ≤ v i
theorem vecLe_def (u v : EuclideanSpace ℝ (Fin m)) : vecLe u v = (∀ i, u i ≤ v i) := rfl
@[simp, grind =] theorem vecLe_iff {u v : EuclideanSpace ℝ (Fin m)} :
    vecLe u v ↔ ∀ i, u i ≤ v i := Iff.rfl
/-- Reflexivity of `vecLe`. -/
theorem vecLe_refl (u : EuclideanSpace ℝ (Fin m)) : vecLe u u := fun _ ↦ le_rfl
/-- Transitivity of `vecLe`. -/
theorem vecLe_trans {u v w : EuclideanSpace ℝ (Fin m)} (huv : vecLe u v) (hvw : vecLe v w) :
    vecLe u w := fun i ↦ (huv i).trans (hvw i)

end PosPartAndVecOrder

section MultiplierSupNorm

private lemma continuous_fold_max_abs {d : ℕ} (s : Finset (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ s.fold max (0 : ℝ) (fun i ↦ |x i|)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (insert a s).fold max (0 : ℝ) (fun i ↦ |x i|)) =
        fun x ↦ max |x a| (s.fold max (0 : ℝ) (fun i ↦ |x i|)) :=
      funext fun x ↦ Finset.fold_insert ha
    rw [heq]; exact (continuous_abs.comp (EuclideanSpace.proj a).continuous).max ih

variable {n m p : ℕ}

section Pointwise
variable (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
  (gam : EuclideanSpace ℝ (Fin n))

/-- Safeguarded multiplier $\ell_\infty$ normalization
$\|(1, \lambda, \mu, \gamma)\|_\infty = \max(\{1\} \cup \{|\lambda_i|\} \cup \{|\mu_j|\} \cup
\{|\gamma_k|\})$, well-defined for all dimensions `n, m, p : ℕ` (including `0`). -/
noncomputable def multiplierSupNorm : ℝ :=
  max 1 (max (Finset.univ.fold max (0 : ℝ) (fun i ↦ |lam i|))
    (max (Finset.univ.fold max (0 : ℝ) (fun j ↦ |mu j|))
      (Finset.univ.fold max (0 : ℝ) (fun k ↦ |gam k|))))
theorem multiplierSupNorm_def :
    multiplierSupNorm lam mu gam =
      max 1 (max (Finset.univ.fold max (0 : ℝ) (fun i ↦ |lam i|))
        (max (Finset.univ.fold max (0 : ℝ) (fun j ↦ |mu j|))
          (Finset.univ.fold max (0 : ℝ) (fun k ↦ |gam k|)))) := rfl
/-- Lower bound `1 ≤ multiplierSupNorm lam mu gam`. -/
theorem one_le_multiplierSupNorm : 1 ≤ multiplierSupNorm lam mu gam := le_max_left _ _
/-- Strict positivity `0 < multiplierSupNorm lam mu gam`. -/
theorem multiplierSupNorm_pos : 0 < multiplierSupNorm lam mu gam :=
  zero_lt_one.trans_le (one_le_multiplierSupNorm lam mu gam)

end Pointwise

/-- Characterization of upper bounds on `multiplierSupNorm lam mu gam`. -/
theorem multiplierSupNorm_le_iff {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    multiplierSupNorm lam mu gam ≤ c ↔
      1 ≤ c ∧ (∀ i, |lam i| ≤ c) ∧ (∀ j, |mu j| ≤ c) ∧ (∀ k, |gam k| ≤ c) := by
  simp only [multiplierSupNorm_def, max_le_iff, Finset.fold_max_le, Finset.mem_univ,
    forall_true_left]
  exact ⟨fun ⟨h1, ⟨_, hlam⟩, ⟨_, hmu⟩, ⟨_, hgam⟩⟩ ↦ ⟨h1, hlam, hmu, hgam⟩,
    fun ⟨h1, hlam, hmu, hgam⟩ ↦
      have hc0 : 0 ≤ c := zero_le_one.trans h1
      ⟨h1, ⟨hc0, hlam⟩, ⟨hc0, hmu⟩, ⟨hc0, hgam⟩⟩⟩

section ComponentBounds
variable (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
  (gam : EuclideanSpace ℝ (Fin n))

/-- Each `|lam i|` is bounded by `multiplierSupNorm lam mu gam`. -/
theorem abs_lam_le_multiplierSupNorm (i : Fin m) : |lam i| ≤ multiplierSupNorm lam mu gam :=
  (multiplierSupNorm_le_iff.1 le_rfl).2.1 i
/-- Each `|mu j|` is bounded by `multiplierSupNorm lam mu gam`. -/
theorem abs_mu_le_multiplierSupNorm (j : Fin p) : |mu j| ≤ multiplierSupNorm lam mu gam :=
  (multiplierSupNorm_le_iff.1 le_rfl).2.2.1 j
/-- Each `|gam k|` is bounded by `multiplierSupNorm lam mu gam`. -/
theorem abs_gam_le_multiplierSupNorm (k : Fin n) : |gam k| ≤ multiplierSupNorm lam mu gam :=
  (multiplierSupNorm_le_iff.1 le_rfl).2.2.2 k
/-- Dividing any scalar `t` satisfying `|t| ≤ multiplierSupNorm lam mu gam` by
`multiplierSupNorm lam mu gam` gives a value in `[-1, 1]`. -/
theorem abs_div_multiplierSupNorm_le_one {t : ℝ} (ht : |t| ≤ multiplierSupNorm lam mu gam) :
    |t / multiplierSupNorm lam mu gam| ≤ 1 := by
  have hpos := multiplierSupNorm_pos lam mu gam
  rwa [abs_div, abs_of_pos hpos, div_le_one hpos]
/-- Normalized inequality multiplier bound `|lam i / multiplierSupNorm lam mu gam| ≤ 1`. -/
theorem abs_lam_div_multiplierSupNorm_le_one (i : Fin m) :
    |lam i / multiplierSupNorm lam mu gam| ≤ 1 :=
  abs_div_multiplierSupNorm_le_one lam mu gam (abs_lam_le_multiplierSupNorm lam mu gam i)
/-- Normalized equality multiplier bound `|mu j / multiplierSupNorm lam mu gam| ≤ 1`. -/
theorem abs_mu_div_multiplierSupNorm_le_one (j : Fin p) :
    |mu j / multiplierSupNorm lam mu gam| ≤ 1 :=
  abs_div_multiplierSupNorm_le_one lam mu gam (abs_mu_le_multiplierSupNorm lam mu gam j)
/-- Normalized complementarity multiplier bound `|gam k / multiplierSupNorm lam mu gam| ≤ 1`. -/
theorem abs_gam_div_multiplierSupNorm_le_one (k : Fin n) :
    |gam k / multiplierSupNorm lam mu gam| ≤ 1 :=
  abs_div_multiplierSupNorm_le_one lam mu gam (abs_gam_le_multiplierSupNorm lam mu gam k)

end ComponentBounds

/-- Continuity of `multiplierSupNorm` jointly in `(lam, mu, gam)`. -/
theorem continuous_multiplierSupNorm :
    Continuous (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin n) ↦ multiplierSupNorm q.1 q.2.1 q.2.2) := by
  simp only [multiplierSupNorm_def]
  exact continuous_const.max
    (((continuous_fold_max_abs Finset.univ).comp continuous_fst).max
      (((continuous_fold_max_abs Finset.univ).comp (continuous_fst.comp continuous_snd)).max
        ((continuous_fold_max_abs Finset.univ).comp (continuous_snd.comp continuous_snd))))

end MultiplierSupNorm

section RealCalculusHelpers

/-- Nonexpansiveness (`1`-Lipschitz property) of `s ↦ max s 0`:
`|max (a + b) 0 - max a 0| ≤ |b|`. -/
theorem abs_max_zero_sub_max_zero_le (a b : ℝ) : |max (a + b) 0 - max a 0| ≤ |b| := by
  rw [abs_le]
  rcases le_total (a + b) 0 with hab | hab <;> rcases le_total a 0 with ha | ha
  · rw [max_eq_right hab, max_eq_right ha]
    exact ⟨by linarith [abs_nonneg b], by linarith [abs_nonneg b]⟩
  · rw [max_eq_right hab, max_eq_left ha]
    exact ⟨by linarith [neg_abs_le b], by linarith [abs_nonneg b]⟩
  · rw [max_eq_left hab, max_eq_right ha]
    exact ⟨by linarith [abs_nonneg b], by linarith [le_abs_self b]⟩
  · rw [max_eq_left hab, max_eq_left ha]
    exact ⟨by linarith [neg_abs_le b], by linarith [le_abs_self b]⟩

/-- Subadditivity bound `max (a + b) 0 - max a 0 ≤ max b 0` for all real `a, b`. -/
theorem max_add_sub_max_le_max (a b : ℝ) : max (a + b) 0 - max a 0 ≤ max b 0 := by
  rcases le_total (a + b) 0 with hab | hab <;> rcases le_total a 0 with ha | ha
  · rw [max_eq_right hab, max_eq_right ha, sub_self]; exact le_max_right _ _
  · rw [max_eq_right hab, max_eq_left ha]; linarith [le_max_right b 0]
  · rw [max_eq_left hab, max_eq_right ha]; linarith [le_max_left b 0]
  · rw [max_eq_left hab, max_eq_left ha]; linarith [le_max_left b 0]

/-- One-sided Lipschitz bound `max (a + b) 0 - max a 0 ≤ b` for `0 ≤ b`. -/
theorem max_add_sub_max_le {a b : ℝ} (hb : 0 ≤ b) : max (a + b) 0 - max a 0 ≤ b :=
  (max_add_sub_max_le_max a b).trans (by rw [max_eq_left hb])

/-- Derivative of `s ↦ (1 / 2) * s ^ 2` at `t`. -/
theorem hasDerivAt_half_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t :=
  ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Derivative of the squared positive-part penalty `s ↦ (1 / 2) * (max s 0) ^ 2` at `t`. -/
theorem hasDerivAt_half_sq_posPart (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds ht) fun s hs ↦ by
        change (1 / 2 : ℝ) * max s 0 ^ 2 = 0; rw [max_eq_right (Set.mem_Iio.1 hs).le]; ring
    rw [max_eq_right ht.le]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)]
      with h hh
    have habs : |h| < 2 * c := by simpa [Real.dist_eq] using hh
    have hsq : max h 0 ^ 2 ≤ |h| ^ 2 := by
      rw [sq_abs]; rcases le_total h 0 with hle | hge
      · rw [max_eq_right hle]; simpa using sq_nonneg h
      · rw [max_eq_left hge]
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_zero, Real.norm_eq_abs] at hsq ⊢
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (max h 0 * max h 0))]
    nlinarith [abs_nonneg h]
  · have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ by
        change (1 / 2 : ℝ) * max s 0 ^ 2 = (1 / 2 : ℝ) * s ^ 2
        rw [max_eq_left (Set.mem_Ioi.1 hs).le]
    rw [max_eq_left ht.le]; exact (hasDerivAt_half_sq t).congr_of_eventuallyEq heq

/-- The squared positive-part penalty `s ↦ (1 / 2) * (max s 0) ^ 2` is $C^1$ on `ℝ`. -/
theorem contDiff_one_half_sq_posPart :
    ContDiff ℝ 1 (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_half_sq_posPart t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) = fun t ↦ max t 0 :=
    funext fun t ↦ (hasDerivAt_half_sq_posPart t).deriv
  rw [hderiv]; exact continuous_id.max continuous_const

/-- The `i`-th coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin n)` has gradient
`basisVec i` everywhere. -/
theorem hasGradientAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (basisVec i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv ?_; ext v; simp
/-- Gradient of the `i`-th coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x = basisVec i :=
  (hasGradientAt_coord i x).gradient
/-- Smoothness of the `i`-th coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_coord {n : ℕ} {k : WithTop ℕ∞} (i : Fin n) :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

end RealCalculusHelpers

section SpaceCalculusHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Chain rule for `HasGradientAt` of `y ↦ (1 / 2) * (max (g y) 0) ^ 2` on a complete real inner
product space. -/
theorem hasGradientAt_half_sq_posPart {g : H → ℝ} {g' : H} {x : H} (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * (max (g y) 0) ^ 2) (max (g x) 0 • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine ((hasDerivAt_half_sq_posPart (g x)).comp_hasFDerivAt x hg).congr_fderiv ?_; ext v; simp
/-- Gradient formula for `y ↦ (1 / 2) * (max (g y) 0) ^ 2` at a differentiable point `x`. -/
theorem gradient_half_sq_posPart {g : H → ℝ} {x : H} (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ (1 / 2 : ℝ) * (max (g y) 0) ^ 2) x = max (g x) 0 • ∇ g x :=
  (hasGradientAt_half_sq_posPart hg.hasGradientAt).gradient
/-- Chain rule for `HasGradientAt` of `y ↦ (1 / 2) * (g y) ^ 2` on a complete real inner product
space. -/
theorem hasGradientAt_half_sq {g : H → ℝ} {g' : H} {x : H} (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * (g y) ^ 2) (g x • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine ((hasDerivAt_half_sq (g x)).comp_hasFDerivAt x hg).congr_fderiv ?_; ext v; simp
/-- Gradient formula for `y ↦ (1 / 2) * (g y) ^ 2` at a differentiable point `x`. -/
theorem gradient_half_sq {g : H → ℝ} {x : H} (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ (1 / 2 : ℝ) * (g y) ^ 2) x = g x • ∇ g x :=
  (hasGradientAt_half_sq hg.hasGradientAt).gradient

end SpaceCalculusHelpers

section NormedCalculusHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is $C^1$, then `y ↦ (1 / 2) * (max (g y) 0) ^ 2` is $C^1`. -/
theorem contDiff_one_half_sq_posPart_comp {g : E → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y ↦ (1 / 2 : ℝ) * (max (g y) 0) ^ 2) := contDiff_one_half_sq_posPart.comp hg
/-- Pointwise $C^1$ composition rule for `y ↦ (1 / 2) * (max (g y) 0) ^ 2`. -/
theorem contDiffAt_one_half_sq_posPart_comp {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 1 g x) :
    ContDiffAt ℝ 1 (fun y ↦ (1 / 2 : ℝ) * (max (g y) 0) ^ 2) x :=
  contDiff_one_half_sq_posPart.contDiffAt.comp x hg
/-- Smoothness of `y ↦ (1 / 2) * (g y) ^ 2` for any $C^k$ function `g : E → ℝ`. -/
theorem contDiff_half_sq_comp {k : WithTop ℕ∞} {g : E → ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y ↦ (1 / 2 : ℝ) * (g y) ^ 2) := contDiff_const.mul (hg.pow 2)
/-- $C^1$ smoothness of `y ↦ (1 / 2) * (g y) ^ 2` when `ContDiff ℝ 1 g`. -/
theorem contDiff_one_half_sq_comp {g : E → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y ↦ (1 / 2 : ℝ) * (g y) ^ 2) := contDiff_half_sq_comp hg

end NormedCalculusHelpers

/-! ### 2. Canonical Carrier `CardinalityProgram` and Formulations (CCOP, TNLP, Relaxed) -/

/-- A cardinality-constrained optimization problem (CCOP)
$\min \{ f(x) \mid g_i(x) \le 0,\ h_j(x) = 0,\ \|x\|_0 \le \kappa \}$ on
`EuclideanSpace ℝ (Fin n)` with `m` inequality constraints and `p` equality constraints. -/
@[ext]
structure CardinalityProgram (n m p : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint functions `g_i : ℝ^n → ℝ` (`g_i(x) ≤ 0`). -/
  ineqCon : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint functions `h_j : ℝ^n → ℝ` (`h_j(x) = 0`). -/
  eqCon : Fin p → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Integer cardinality bound `κ` (`‖x‖_0 ≤ κ`). -/
  sparsityBound : ℤ

namespace CardinalityProgram

section SmoothProjections
variable {n m p : ℕ}

/-- Continuous differentiability ($C^1$) of the objective and constraints of `P`. -/
def IsSmooth (P : CardinalityProgram n m p) : Prop :=
  ContDiff ℝ 1 P.obj ∧ (∀ i, ContDiff ℝ 1 (P.ineqCon i)) ∧ (∀ j, ContDiff ℝ 1 (P.eqCon j))
theorem isSmooth_def (P : CardinalityProgram n m p) :
    P.IsSmooth = (ContDiff ℝ 1 P.obj ∧ (∀ i, ContDiff ℝ 1 (P.ineqCon i)) ∧
      (∀ j, ContDiff ℝ 1 (P.eqCon j))) := rfl
@[simp, grind =] theorem isSmooth_iff (P : CardinalityProgram n m p) :
    P.IsSmooth ↔ ContDiff ℝ 1 P.obj ∧ (∀ i, ContDiff ℝ 1 (P.ineqCon i)) ∧
      (∀ j, ContDiff ℝ 1 (P.eqCon j)) := Iff.rfl

variable {P : CardinalityProgram n m p}

/-- Objective $C^1$ projection from `IsSmooth`. -/
theorem IsSmooth.contDiff_obj (hP : P.IsSmooth) : ContDiff ℝ 1 P.obj := hP.1
/-- Inequality constraint $C^1$ projection from `IsSmooth`. -/
theorem IsSmooth.contDiff_ineqCon (hP : P.IsSmooth) (i : Fin m) : ContDiff ℝ 1 (P.ineqCon i) :=
  hP.2.1 i
/-- Equality constraint $C^1$ projection from `IsSmooth`. -/
theorem IsSmooth.contDiff_eqCon (hP : P.IsSmooth) (j : Fin p) : ContDiff ℝ 1 (P.eqCon j) :=
  hP.2.2 j
/-- Objective differentiability from `IsSmooth`. -/
theorem IsSmooth.differentiable_obj (hP : P.IsSmooth) : Differentiable ℝ P.obj :=
  hP.contDiff_obj.differentiable one_ne_zero
/-- Inequality constraint differentiability from `IsSmooth`. -/
theorem IsSmooth.differentiable_ineqCon (hP : P.IsSmooth) (i : Fin m) :
    Differentiable ℝ (P.ineqCon i) := (hP.contDiff_ineqCon i).differentiable one_ne_zero
/-- Equality constraint differentiability from `IsSmooth`. -/
theorem IsSmooth.differentiable_eqCon (hP : P.IsSmooth) (j : Fin p) :
    Differentiable ℝ (P.eqCon j) := (hP.contDiff_eqCon j).differentiable one_ne_zero
/-- Objective continuity from `IsSmooth`. -/
theorem IsSmooth.continuous_obj (hP : P.IsSmooth) : Continuous P.obj := hP.contDiff_obj.continuous
/-- Inequality constraint continuity from `IsSmooth`. -/
theorem IsSmooth.continuous_ineqCon (hP : P.IsSmooth) (i : Fin m) : Continuous (P.ineqCon i) :=
  (hP.contDiff_ineqCon i).continuous
/-- Equality constraint continuity from `IsSmooth`. -/
theorem IsSmooth.continuous_eqCon (hP : P.IsSmooth) (j : Fin p) : Continuous (P.eqCon j) :=
  (hP.contDiff_eqCon j).continuous

private lemma continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- Continuity of `∇ P.obj` when `P.IsSmooth`. -/
theorem IsSmooth.continuous_gradient_obj (hP : P.IsSmooth) : Continuous (∇ P.obj) :=
  continuous_gradient_of_contDiff hP.contDiff_obj
/-- Continuity of `∇ (P.ineqCon i)` when `P.IsSmooth`. -/
theorem IsSmooth.continuous_gradient_ineqCon (hP : P.IsSmooth) (i : Fin m) :
    Continuous (∇ (P.ineqCon i)) := continuous_gradient_of_contDiff (hP.contDiff_ineqCon i)
/-- Continuity of `∇ (P.eqCon j)` when `P.IsSmooth`. -/
theorem IsSmooth.continuous_gradient_eqCon (hP : P.IsSmooth) (j : Fin p) :
    Continuous (∇ (P.eqCon j)) := continuous_gradient_of_contDiff (hP.contDiff_eqCon j)

end SmoothProjections

section Formulations
variable {n m p : ℕ}

/-- Bundled inequality constraint map $g(x) \in \mathbb{R}^m$ in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def ineqVec (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ P.ineqCon i x)
theorem ineqVec_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.ineqVec x = WithLp.toLp 2 (fun i ↦ P.ineqCon i x) := rfl
@[simp, grind =] theorem ineqVec_apply (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : P.ineqVec x i = P.ineqCon i x := rfl
/-- Continuity of `P.ineqVec` when `P.IsSmooth`. -/
theorem IsSmooth.continuous_ineqVec {P : CardinalityProgram n m p} (hP : P.IsSmooth) :
    Continuous P.ineqVec :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hP.continuous_ineqCon i)

/-- Bundled equality constraint map $h(x) \in \mathbb{R}^p$ in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def eqVec (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun j ↦ P.eqCon j x)
theorem eqVec_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.eqVec x = WithLp.toLp 2 (fun j ↦ P.eqCon j x) := rfl
@[simp, grind =] theorem eqVec_apply (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin p) : P.eqVec x j = P.eqCon j x := rfl
/-- Continuity of `P.eqVec` when `P.IsSmooth`. -/
theorem IsSmooth.continuous_eqVec {P : CardinalityProgram n m p} (hP : P.IsSmooth) :
    Continuous P.eqVec :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ hP.continuous_eqCon j)

/-- Combined constraint gradient combination $\nabla g(x)\lambda + \nabla h(x)\mu$. -/
noncomputable def gradCombo (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) :=
  (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, mu j • ∇ (P.eqCon j) x)
theorem gradCombo_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) :
    P.gradCombo x lam mu = (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, mu j • ∇ (P.eqCon j) x) := rfl
@[simp, grind =] theorem gradCombo_zero_zero (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : P.gradCombo x 0 0 = 0 := by simp [gradCombo_def]
/-- Joint continuity of `(x, lam, mu) ↦ P.gradCombo x lam mu` when `P.IsSmooth`. -/
theorem IsSmooth.continuous_gradCombo {P : CardinalityProgram n m p} (hP : P.IsSmooth) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin p) ↦ P.gradCombo q.1 q.2.1 q.2.2) :=
  (continuous_finsetSum Finset.univ fun i _ ↦
    ((EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_snd)).smul
      ((hP.continuous_gradient_ineqCon i).comp continuous_fst)).add
    (continuous_finsetSum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j).continuous.comp (continuous_snd.comp continuous_snd)).smul
        ((hP.continuous_gradient_eqCon j).comp continuous_fst))

/-- Active inequality index set $I_g(x) = \{i \mid g_i(x) = 0\}$ at `x`. -/
def activeIneq (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i | P.ineqCon i x = 0}
theorem activeIneq_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeIneq x = {i | P.ineqCon i x = 0} := rfl
@[simp, grind =] theorem mem_activeIneq_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ P.activeIneq x ↔ P.ineqCon i x = 0 := Iff.rfl

/-- Feasibility of `x` for the cardinality-constrained optimization problem. -/
def IsFeasible (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧ (l0Card x : ℤ) ≤ P.sparsityBound
theorem isFeasible_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = ((∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧
      (l0Card x : ℤ) ≤ P.sparsityBound) := rfl
@[simp, grind =] theorem isFeasible_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsFeasible x ↔ (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧
      (l0Card x : ℤ) ≤ P.sparsityBound := Iff.rfl
/-- At a feasible point `x`, every inactive inequality constraint is strictly negative. -/
theorem IsFeasible.ineqCon_lt_zero_of_notMem_activeIneq {P : CardinalityProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible x) {i : Fin m}
    (hi : i ∉ P.activeIneq x) : P.ineqCon i x < 0 := lt_of_le_of_ne (hx.1 i) hi

/-- Feasible set `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : CardinalityProgram n m p) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}
theorem feasibleSet_def (P : CardinalityProgram n m p) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Global minimizer of `P`: `x` is feasible and minimizes `P.obj` over `P.feasibleSet`. -/
def IsGlobalMin (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x
theorem isGlobalMin_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsGlobalMin x = (P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x) := rfl
@[simp, grind =] theorem isGlobalMin_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsGlobalMin x ↔ P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x := Iff.rfl

/-- Local minimizer of `P`: `x` is feasible and locally minimizes `P.obj` on `P.feasibleSet`. -/
def IsLocalMin (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ IsLocalMinOn P.obj P.feasibleSet x
theorem isLocalMin_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsLocalMin x = (P.IsFeasible x ∧ IsLocalMinOn P.obj P.feasibleSet x) := rfl
@[simp, grind =] theorem isLocalMin_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsLocalMin x ↔ P.IsFeasible x ∧ IsLocalMinOn P.obj P.feasibleSet x := Iff.rfl
/-- Every global minimizer of `P` is a local minimizer of `P`. -/
theorem IsGlobalMin.isLocalMin {P : CardinalityProgram n m p} {x : EuclideanSpace ℝ (Fin n)}
    (h : P.IsGlobalMin x) : P.IsLocalMin x := ⟨h.1, h.2.isLocalMinOn⟩

/-- Feasibility of `x` for the tightened nonlinear program $TNLP(x^*)$. -/
def IsTNLPFeasible (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧ ∀ k ∈ zeroSupport xStar, x k = 0
theorem isTNLPFeasible_def (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) :
    P.IsTNLPFeasible xStar x = ((∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧
      ∀ k ∈ zeroSupport xStar, x k = 0) := rfl
@[simp, grind =] theorem isTNLPFeasible_iff (P : CardinalityProgram n m p)
    {xStar x : EuclideanSpace ℝ (Fin n)} :
    P.IsTNLPFeasible xStar x ↔ (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧
      ∀ k ∈ zeroSupport xStar, x k = 0 := Iff.rfl

/-- Feasible set of the tightened nonlinear program $TNLP(x^*)$. -/
def tnlpFeasibleSet (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | P.IsTNLPFeasible xStar x}
theorem tnlpFeasibleSet_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.tnlpFeasibleSet xStar = {x | P.IsTNLPFeasible xStar x} := rfl
@[simp, grind =] theorem mem_tnlpFeasibleSet_iff (P : CardinalityProgram n m p)
    {xStar x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.tnlpFeasibleSet xStar ↔ P.IsTNLPFeasible xStar x := Iff.rfl
/-- Any feasible point `xStar` of `P` is feasible for $TNLP(x^*)$. -/
theorem IsFeasible.isTNLPFeasible_self {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar) :
    P.IsTNLPFeasible xStar xStar := ⟨hx.1, hx.2.1, fun _ hk ↦ mem_zeroSupport_iff.1 hk⟩
/-- If `xStar` is feasible for `P`, every $TNLP(x^*)$-feasible point is feasible for `P`. -/
theorem IsTNLPFeasible.isFeasible {P : CardinalityProgram n m p}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    (hx : P.IsTNLPFeasible xStar x) : P.IsFeasible x :=
  ⟨hx.1, hx.2.1, (Int.ofNat_le.2 (l0Card_le_of_zeroSupport_subset
    fun k hk ↦ mem_zeroSupport_iff.2 (hx.2.2 k hk))).trans hxStar.2.2⟩
/-- When `xStar` is feasible for `P`, `P.tnlpFeasibleSet xStar ⊆ P.feasibleSet`. -/
theorem tnlpFeasibleSet_subset_feasibleSet {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar) :
    P.tnlpFeasibleSet xStar ⊆ P.feasibleSet := fun _ hx ↦ hx.isFeasible hxStar
/-- Every local minimizer `xStar` of `P` locally minimizes `P.obj` on `P.tnlpFeasibleSet xStar`. -/
theorem IsLocalMin.isLocalMinOn_tnlpFeasibleSet {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : P.IsLocalMin xStar) :
    IsLocalMinOn P.obj (P.tnlpFeasibleSet xStar) xStar :=
  hmin.2.mono (P.tnlpFeasibleSet_subset_feasibleSet hmin.1)

/-- Feasibility of `(x, y)` for the continuous relaxation of `P`. -/
def IsRelaxFeasible (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧ hadamardProd x y = 0 ∧
    (n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ ≤ 0 ∧ vecLe y (onesVec n)
theorem isRelaxFeasible_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    P.IsRelaxFeasible x y = ((∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧
      hadamardProd x y = 0 ∧ (n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ ≤ 0 ∧
      vecLe y (onesVec n)) := rfl
@[simp, grind =] theorem isRelaxFeasible_iff (P : CardinalityProgram n m p)
    {x y : EuclideanSpace ℝ (Fin n)} :
    P.IsRelaxFeasible x y ↔ (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧
      hadamardProd x y = 0 ∧ (n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ ≤ 0 ∧
      vecLe y (onesVec n) := Iff.rfl
/-- Feasible set of the relaxed problem in
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`. -/
def relaxFeasibleSet (P : CardinalityProgram n m p) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {z | P.IsRelaxFeasible z.ofLp.1 z.ofLp.2}
theorem relaxFeasibleSet_def (P : CardinalityProgram n m p) :
    P.relaxFeasibleSet = {z | P.IsRelaxFeasible z.ofLp.1 z.ofLp.2} := rfl
@[simp, grind =] theorem mem_relaxFeasibleSet_iff (P : CardinalityProgram n m p)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    z ∈ P.relaxFeasibleSet ↔ P.IsRelaxFeasible z.ofLp.1 z.ofLp.2 := Iff.rfl
/-- Global minimizer `(x, y)` of the relaxed problem. -/
def IsRelaxGlobalMin (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsRelaxFeasible x y ∧
    IsMinOn (fun z ↦ P.obj z.ofLp.1) P.relaxFeasibleSet (WithLp.toLp 2 (x, y))
theorem isRelaxGlobalMin_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    P.IsRelaxGlobalMin x y = (P.IsRelaxFeasible x y ∧
      IsMinOn (fun z ↦ P.obj z.ofLp.1) P.relaxFeasibleSet (WithLp.toLp 2 (x, y))) := rfl
@[simp, grind =] theorem isRelaxGlobalMin_iff (P : CardinalityProgram n m p)
    {x y : EuclideanSpace ℝ (Fin n)} :
    P.IsRelaxGlobalMin x y ↔ P.IsRelaxFeasible x y ∧
      IsMinOn (fun z ↦ P.obj z.ofLp.1) P.relaxFeasibleSet (WithLp.toLp 2 (x, y)) := Iff.rfl
/-- Local minimizer `(x, y)` of the relaxed problem. -/
def IsRelaxLocalMin (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsRelaxFeasible x y ∧
    IsLocalMinOn (fun z ↦ P.obj z.ofLp.1) P.relaxFeasibleSet (WithLp.toLp 2 (x, y))
theorem isRelaxLocalMin_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    P.IsRelaxLocalMin x y = (P.IsRelaxFeasible x y ∧
      IsLocalMinOn (fun z ↦ P.obj z.ofLp.1) P.relaxFeasibleSet (WithLp.toLp 2 (x, y))) := rfl
@[simp, grind =] theorem isRelaxLocalMin_iff (P : CardinalityProgram n m p)
    {x y : EuclideanSpace ℝ (Fin n)} :
    P.IsRelaxLocalMin x y ↔ P.IsRelaxFeasible x y ∧
      IsLocalMinOn (fun z ↦ P.obj z.ofLp.1) P.relaxFeasibleSet (WithLp.toLp 2 (x, y)) := Iff.rfl
/-- Every global minimizer of the relaxed problem is a local minimizer of the relaxed problem. -/
theorem IsRelaxGlobalMin.isRelaxLocalMin {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (h : P.IsRelaxGlobalMin x y) : P.IsRelaxLocalMin x y :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- Canonical binary auxiliary vector `canonicalAuxVec x` setting `y_i = 1` if `x_i = 0` and
`y_i = 0` if `x_i ≠ 0`. -/
noncomputable def canonicalAuxVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if x i = 0 then (1 : ℝ) else 0)
theorem canonicalAuxVec_def (x : EuclideanSpace ℝ (Fin n)) :
    canonicalAuxVec x = WithLp.toLp 2 (fun i ↦ if x i = 0 then (1 : ℝ) else 0) := rfl
@[simp, grind =] theorem canonicalAuxVec_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    canonicalAuxVec x i = if x i = 0 then 1 else 0 := rfl
@[simp, grind =] theorem hadamardProd_canonicalAuxVec (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (canonicalAuxVec x) = 0 := by ext i; by_cases hi : x i = 0 <;> simp [hi]
/-- `canonicalAuxVec x` satisfies `vecLe (canonicalAuxVec x) (onesVec n)`. -/
theorem vecLe_canonicalAuxVec_onesVec (x : EuclideanSpace ℝ (Fin n)) :
    vecLe (canonicalAuxVec x) (onesVec n) := fun i ↦ by by_cases hi : x i = 0 <;> simp [hi]
/-- The inner product of `onesVec n` with `canonicalAuxVec x` equals `#(zeroSupport x)`. -/
@[grind =] theorem inner_onesVec_canonicalAuxVec (x : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, canonicalAuxVec x⟫_ℝ = ((zeroSupport x).card : ℝ) := by
  rw [inner_onesVec_left, ← Finset.sum_subset (Finset.subset_univ (zeroSupport x))
    (fun i _ hi ↦ by simp [mem_zeroSupport_iff.not.1 hi])]
  have h1 : ∀ i ∈ zeroSupport x, canonicalAuxVec x i = 1 :=
    fun i hi ↦ by simp [mem_zeroSupport_iff.1 hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

end Formulations

/-! ### 3. Equivalence Between CCOP and the Relaxed Problem -/

section RelaxationEquivalence
variable {n m p : ℕ}

/-- If `x` is feasible for `P`, then `(x, canonicalAuxVec x)` is feasible for the relaxed
problem. -/
theorem IsFeasible.isRelaxFeasible_canonicalAuxVec {P : CardinalityProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible x) :
    P.IsRelaxFeasible x (canonicalAuxVec x) := by
  refine ⟨hx.1, hx.2.1, hadamardProd_canonicalAuxVec x, ?_, vecLe_canonicalAuxVec_onesVec x⟩
  rw [inner_onesVec_canonicalAuxVec]
  have hpart : ((zeroSupport x).card : ℝ) + (l0Card x : ℝ) = (n : ℝ) := by
    exact_mod_cast card_zeroSupport_add_l0Card x
  have hsp : (l0Card x : ℝ) ≤ (P.sparsityBound : ℝ) := by exact_mod_cast hx.2.2
  linarith

/-- If `(x, y)` is feasible for the relaxed problem, then `y` vanishes on `nonzeroSupport x`. -/
theorem IsRelaxFeasible.eq_zero_of_mem_nonzeroSupport {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : P.IsRelaxFeasible x y) {k : Fin n}
    (hk : k ∈ nonzeroSupport x) : y k = 0 :=
  ((hadamardProd_eq_zero_iff.1 hxy.2.2.1) k).resolve_left (mem_nonzeroSupport_iff.1 hk)

private lemma inner_onesVec_le_card_zeroSupport {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : P.IsRelaxFeasible x y) :
    ⟪onesVec n, y⟫_ℝ ≤ ((zeroSupport x).card : ℝ) := by
  have hnz : ∑ k ∈ nonzeroSupport x, y k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hxy.eq_zero_of_mem_nonzeroSupport hk
  rw [inner_onesVec_left, ← zeroSupport_union_nonzeroSupport x,
    Finset.sum_union (disjoint_zeroSupport_nonzeroSupport x), hnz, add_zero]
  exact (Finset.sum_le_sum fun k _ ↦ hxy.2.2.2.2 k).trans_eq (by simp)

/-- If `(x, y)` is feasible for the relaxed problem, then `x` is feasible for `P`. -/
theorem IsRelaxFeasible.isFeasible {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : P.IsRelaxFeasible x y) : P.IsFeasible x := by
  refine ⟨hxy.1, hxy.2.1, ?_⟩
  have hsum := inner_onesVec_le_card_zeroSupport hxy
  have hpart : ((zeroSupport x).card : ℝ) + (l0Card x : ℝ) = (n : ℝ) := by
    exact_mod_cast card_zeroSupport_add_l0Card x
  have hle : ((l0Card x : ℤ) : ℝ) ≤ (P.sparsityBound : ℝ) := by push_cast; linarith [hxy.2.2.2.1]
  exact Int.cast_le.1 hle

/-- Feasibility equivalence between CCOP and its continuous relaxation: `x` is feasible for `P`
iff `(x, y)` is feasible for the relaxed problem for some `y`. -/
theorem isFeasible_iff_exists_isRelaxFeasible (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : P.IsFeasible x ↔ ∃ y, P.IsRelaxFeasible x y :=
  ⟨fun hx ↦ ⟨canonicalAuxVec x, hx.isRelaxFeasible_canonicalAuxVec⟩, fun ⟨_, hy⟩ ↦ hy.isFeasible⟩

/-- Global-minimizer equivalence between CCOP and its continuous relaxation: `x` is a global
minimizer of `P` iff `(x, y)` is a global minimizer of the relaxed problem for some `y`. -/
theorem isGlobalMin_iff_exists_isRelaxGlobalMin (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : P.IsGlobalMin x ↔ ∃ y, P.IsRelaxGlobalMin x y :=
  ⟨fun ⟨hx, hmin⟩ ↦ ⟨canonicalAuxVec x, hx.isRelaxFeasible_canonicalAuxVec,
      fun _ hz ↦ hmin hz.isFeasible⟩,
    fun ⟨_, hyfeas, hymin⟩ ↦ ⟨hyfeas.isFeasible, fun x' hx' ↦
      @hymin (WithLp.toLp 2 (x', canonicalAuxVec x')) hx'.isRelaxFeasible_canonicalAuxVec⟩⟩

/-- Every local minimizer `x` of `P` lifts to a local minimizer `(x, canonicalAuxVec x)` of the
relaxed problem. -/
theorem exists_isRelaxLocalMin_of_isLocalMin {P : CardinalityProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (hmin : P.IsLocalMin x) : ∃ y, P.IsRelaxLocalMin x y := by
  refine ⟨canonicalAuxVec x, hmin.1.isRelaxFeasible_canonicalAuxVec, ?_⟩
  have hcont : Continuous
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ z.ofLp.1) :=
    WithLp.continuous_fst 2 _ _
  exact eventually_nhdsWithin_iff.2
    (((hcont.tendsto (WithLp.toLp 2 (x, canonicalAuxVec x))).eventually
      (eventually_nhdsWithin_iff.1 hmin.2)).mono fun _ hz hzF ↦ hz hzF.isFeasible)

/-- When `(x, y)` is feasible for the relaxed problem and `(l0Card x : ℤ) = P.sparsityBound`, the
auxiliary vector `y` is uniquely forced to equal `canonicalAuxVec x`. -/
theorem eq_canonicalAuxVec_of_isRelaxFeasible_of_l0Card_eq {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : P.IsRelaxFeasible x y)
    (hcard : (l0Card x : ℤ) = P.sparsityBound) : y = canonicalAuxVec x := by
  have hpart : ((zeroSupport x).card : ℝ) + (l0Card x : ℝ) = (n : ℝ) := by
    exact_mod_cast card_zeroSupport_add_l0Card x
  have hsp : (P.sparsityBound : ℝ) = (l0Card x : ℝ) := by exact_mod_cast hcard.symm
  have hnz : ∑ k ∈ nonzeroSupport x, y k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hxy.eq_zero_of_mem_nonzeroSupport hk
  have hdecomp : ⟪onesVec n, y⟫_ℝ = ∑ k ∈ zeroSupport x, y k := by
    rw [inner_onesVec_left, ← zeroSupport_union_nonzeroSupport x,
      Finset.sum_union (disjoint_zeroSupport_nonzeroSupport x), hnz, add_zero]
  have hsum_nonpos : ∑ k ∈ zeroSupport x, (1 - y k) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [hxy.2.2.2.1, hdecomp]
  have hall_zero : ∀ k ∈ zeroSupport x, 1 - y k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.2 (hxy.2.2.2.2 k)).1
      (le_antisymm hsum_nonpos (Finset.sum_nonneg fun k _ ↦ sub_nonneg.2 (hxy.2.2.2.2 k)))
  ext k; by_cases hk : x k = 0
  · simp [hk, show y k = 1 by linarith [hall_zero k (mem_zeroSupport_iff.2 hk)]]
  · simp [hk, hxy.eq_zero_of_mem_nonzeroSupport (mem_nonzeroSupport_iff.2 hk)]

/-- Converse local-minimizer transfer: if `(x, y)` is a local minimizer of the relaxed problem and
`(l0Card x : ℤ) = P.sparsityBound`, then `x` is a local minimizer of `P`. -/
theorem isLocalMin_of_isRelaxLocalMin_of_l0Card_eq {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (hmin : P.IsRelaxLocalMin x y)
    (hcard : (l0Card x : ℤ) = P.sparsityBound) : P.IsLocalMin x := by
  have hy_eq : y = canonicalAuxVec x :=
    eq_canonicalAuxVec_of_isRelaxFeasible_of_l0Card_eq hmin.1 hcard
  refine ⟨hmin.1.isFeasible, eventually_nhdsWithin_iff.2 ?_⟩
  let ins : EuclideanSpace ℝ (Fin n) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun x' ↦ WithLp.toLp 2 (x', y)
  have hins_cont : Continuous ins :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
  filter_upwards [(hins_cont.tendsto x).eventually (eventually_nhdsWithin_iff.1 hmin.2),
      eventually_nonzeroSupport_subset x] with x' hW hx'sub hx'F
  have hnz_eq : nonzeroSupport x' = nonzeroSupport x :=
    (Finset.eq_of_subset_of_card_le hx'sub
      (Int.ofNat_le.1 (hx'F.2.2.trans_eq hcard.symm))).symm
  have haux_eq : canonicalAuxVec x' = y := by
    rw [hy_eq]; ext k
    have hiff : x' k = 0 ↔ x k = 0 := by
      rw [← mem_zeroSupport_iff, ← mem_zeroSupport_iff, ← notMem_nonzeroSupport_iff,
        ← notMem_nonzeroSupport_iff, hnz_eq]
    by_cases hk : x k = 0 <;> simp [hiff, hk]
  exact hW (show P.IsRelaxFeasible x' y by
    rw [← haux_eq]; exact hx'F.isRelaxFeasible_canonicalAuxVec)

end RelaxationEquivalence

/-! ### 4. CC-S-Stationarity and CC-M-Stationarity -/

section Stationarity
variable {n m p : ℕ}

/-- CC-Strong-stationarity (CC-S-stationarity) of a relaxed feasible pair `(xStar, yStar)`:
there exist multipliers `lam ≥ 0`, `mu`, `gam` with
`∇ f(xStar) + ∇ g(xStar) lam + ∇ h(xStar) mu + gam = 0`, `lam_i = 0` off `activeIneq xStar`,
and `gam_k = 0` whenever `yStar_k = 0`. -/
def IsCCSStationary (P : CardinalityProgram n m p) (xStar yStar : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  P.IsRelaxFeasible xStar yStar ∧
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
      (gam : EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ lam i) ∧ ∇ P.obj xStar + P.gradCombo xStar lam mu + gam = 0 ∧
      (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧ (∀ k, yStar k = 0 → gam k = 0)
theorem isCCSStationary_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    P.IsCCSStationary x y = (P.IsRelaxFeasible x y ∧
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ ∇ P.obj x + P.gradCombo x lam mu + gam = 0 ∧
        (∀ i, i ∉ P.activeIneq x → lam i = 0) ∧ (∀ k, y k = 0 → gam k = 0)) := rfl
@[simp, grind =] theorem isCCSStationary_iff (P : CardinalityProgram n m p)
    {x y : EuclideanSpace ℝ (Fin n)} :
    P.IsCCSStationary x y ↔ P.IsRelaxFeasible x y ∧
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ ∇ P.obj x + P.gradCombo x lam mu + gam = 0 ∧
        (∀ i, i ∉ P.activeIneq x → lam i = 0) ∧ (∀ k, y k = 0 → gam k = 0) := Iff.rfl

/-- CC-Mordukhovich-stationarity (CC-M-stationarity) of a CCOP-feasible point `xStar`:
there exist multipliers `lam ≥ 0`, `mu`, `gam` with
`∇ f(xStar) + ∇ g(xStar) lam + ∇ h(xStar) mu + gam = 0`, `lam_i = 0` off `activeIneq xStar`,
and `gam_k = 0` for all `k ∈ nonzeroSupport xStar`. -/
def IsCCMStationary (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
      (gam : EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ lam i) ∧ ∇ P.obj xStar + P.gradCombo xStar lam mu + gam = 0 ∧
      (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧ (∀ k ∈ nonzeroSupport xStar, gam k = 0)
theorem isCCMStationary_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsCCMStationary x = (P.IsFeasible x ∧
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ ∇ P.obj x + P.gradCombo x lam mu + gam = 0 ∧
        (∀ i, i ∉ P.activeIneq x → lam i = 0) ∧ (∀ k ∈ nonzeroSupport x, gam k = 0)) := rfl
@[simp, grind =] theorem isCCMStationary_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsCCMStationary x ↔ P.IsFeasible x ∧
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ ∇ P.obj x + P.gradCombo x lam mu + gam = 0 ∧
        (∀ i, i ∉ P.activeIneq x → lam i = 0) ∧ (∀ k ∈ nonzeroSupport x, gam k = 0) := Iff.rfl

/-- Relaxed-pair CC-M-stationarity of `(xStar, yStar)`: `(xStar, yStar)` is feasible for the
relaxed problem and `xStar` is CC-M-stationary. -/
def IsRelaxCCMStationary (P : CardinalityProgram n m p) (xStar yStar : EuclideanSpace ℝ (Fin n)) :
    Prop := P.IsRelaxFeasible xStar yStar ∧ P.IsCCMStationary xStar
theorem isRelaxCCMStationary_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    P.IsRelaxCCMStationary x y = (P.IsRelaxFeasible x y ∧ P.IsCCMStationary x) := rfl
@[simp, grind =] theorem isRelaxCCMStationary_iff (P : CardinalityProgram n m p)
    {x y : EuclideanSpace ℝ (Fin n)} :
    P.IsRelaxCCMStationary x y ↔ P.IsRelaxFeasible x y ∧ P.IsCCMStationary x := Iff.rfl

/-- Every CC-S-stationary pair `(xStar, yStar)` is a relaxed CC-M-stationary pair. -/
theorem IsCCSStationary.isRelaxCCMStationary {P : CardinalityProgram n m p}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCCSStationary xStar yStar) :
    P.IsRelaxCCMStationary xStar yStar :=
  let ⟨hfeas, lam, mu, gam, hlam, hstat, hinact, hgam⟩ := h
  ⟨hfeas, hfeas.isFeasible, lam, mu, gam, hlam, hstat, hinact,
    fun k hk ↦ hgam k (hfeas.eq_zero_of_mem_nonzeroSupport hk)⟩
/-- Every CC-S-stationary pair `(xStar, yStar)` has CC-M-stationary primal component `xStar`. -/
theorem IsCCSStationary.isCCMStationary {P : CardinalityProgram n m p}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCCSStationary xStar yStar) :
    P.IsCCMStationary xStar := h.isRelaxCCMStationary.2
/-- If `x` is CC-M-stationary, then `(x, canonicalAuxVec x)` is CC-S-stationary. -/
theorem IsCCMStationary.isCCSStationary_canonicalAuxVec {P : CardinalityProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (h : P.IsCCMStationary x) :
    P.IsCCSStationary x (canonicalAuxVec x) :=
  let ⟨hfeas, lam, mu, gam, hlam, hstat, hinact, hgam⟩ := h
  ⟨hfeas.isRelaxFeasible_canonicalAuxVec, lam, mu, gam, hlam, hstat, hinact,
    fun k hk ↦ hgam k (mem_nonzeroSupport_iff.2 fun hx0 ↦ by simp [hx0] at hk)⟩
/-- Every CC-M-stationary point `x` admits `z` such that `(x, z)` is CC-S-stationary. -/
theorem exists_isCCSStationary_of_isCCMStationary {P : CardinalityProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (h : P.IsCCMStationary x) :
    ∃ z, P.IsCCSStationary x z := ⟨canonicalAuxVec x, h.isCCSStationary_canonicalAuxVec⟩
/-- If `(x, y)` is relaxed-feasible and CC-M-stationary, some `(x, z)` is CC-S-stationary. -/
theorem exists_isCCSStationary_of_isRelaxCCMStationary {P : CardinalityProgram n m p}
    {x y : EuclideanSpace ℝ (Fin n)} (h : P.IsRelaxCCMStationary x y) :
    ∃ z, P.IsCCSStationary x z := exists_isCCSStationary_of_isCCMStationary h.2

/-- Sign-unrestricted variant of CC-M-stationarity omitting `∀ i, 0 ≤ lam i`. -/
def IsUnrestrictedCCMStationary (P : CardinalityProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
      (gam : EuclideanSpace ℝ (Fin n)),
      ∇ P.obj xStar + P.gradCombo xStar lam mu + gam = 0 ∧
      (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧ (∀ k ∈ nonzeroSupport xStar, gam k = 0)
theorem isUnrestrictedCCMStationary_def (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsUnrestrictedCCMStationary x = (P.IsFeasible x ∧
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        ∇ P.obj x + P.gradCombo x lam mu + gam = 0 ∧
        (∀ i, i ∉ P.activeIneq x → lam i = 0) ∧ (∀ k ∈ nonzeroSupport x, gam k = 0)) := rfl
@[simp, grind =] theorem isUnrestrictedCCMStationary_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsUnrestrictedCCMStationary x ↔ P.IsFeasible x ∧
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        ∇ P.obj x + P.gradCombo x lam mu + gam = 0 ∧
        (∀ i, i ∉ P.activeIneq x → lam i = 0) ∧ (∀ k ∈ nonzeroSupport x, gam k = 0) := Iff.rfl
/-- Every `IsCCMStationary` point satisfies `IsUnrestrictedCCMStationary`. -/
theorem IsCCMStationary.isUnrestrictedCCMStationary {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCCMStationary xStar) :
    P.IsUnrestrictedCCMStationary xStar :=
  let ⟨hfeas, lam, mu, gam, _, hstat, hinact, hgam⟩ := h
  ⟨hfeas, lam, mu, gam, hstat, hinact, hgam⟩

end Stationarity

/-! ### 5. MFCQ on the Base NLP Feasible Set -/

section MFCQ
variable {n m p : ℕ}

/-- Continuous NLP constraint set
$X = \{x \in \mathbb{R}^n \mid \forall i,\, g_i(x) \le 0 \text{ and } \forall j,\, h_j(x) = 0\}$. -/
def baseFeasibleSet (P : CardinalityProgram n m p) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0)}
theorem baseFeasibleSet_def (P : CardinalityProgram n m p) :
    P.baseFeasibleSet = {x | (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0)} := rfl
@[simp, grind =] theorem mem_baseFeasibleSet_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.baseFeasibleSet ↔ (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) := Iff.rfl
/-- Every CCOP-feasible point lies in `P.baseFeasibleSet`. -/
theorem feasibleSet_subset_baseFeasibleSet (P : CardinalityProgram n m p) :
    P.feasibleSet ⊆ P.baseFeasibleSet := fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- Conversion of the continuous constraints of `P` into a `NonlinearProgram` (`-g_i(x) ≥ 0`). -/
def toBaseNLP (P : CardinalityProgram n m p) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin p) (Fin m) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon := fun i x ↦ -P.ineqCon i x
theorem toBaseNLP_def (P : CardinalityProgram n m p) :
    P.toBaseNLP = { obj := P.obj, eqCon := P.eqCon, ineqCon := fun i x ↦ -P.ineqCon i x } := rfl
@[simp, grind =] theorem toBaseNLP_obj (P : CardinalityProgram n m p) :
    P.toBaseNLP.obj = P.obj := rfl
@[simp, grind =] theorem toBaseNLP_eqCon (P : CardinalityProgram n m p) :
    P.toBaseNLP.eqCon = P.eqCon := rfl
@[simp, grind =] theorem toBaseNLP_ineqCon (P : CardinalityProgram n m p) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : P.toBaseNLP.ineqCon i x = -P.ineqCon i x := rfl
/-- `P.toBaseNLP.IsFeasible x` holds if and only if `x ∈ P.baseFeasibleSet`. -/
@[grind =] theorem toBaseNLP_isFeasible_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} : P.toBaseNLP.IsFeasible x ↔ x ∈ P.baseFeasibleSet := by
  simp only [NonlinearProgram.isFeasible_iff, toBaseNLP_eqCon, toBaseNLP_ineqCon,
    mem_baseFeasibleSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by linarith [h2 i], h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, fun i ↦ by linarith [h1 i]⟩⟩
@[simp, grind =] theorem toBaseNLP_feasibleSet (P : CardinalityProgram n m p) :
    P.toBaseNLP.feasibleSet = P.baseFeasibleSet := Set.ext fun _ ↦ P.toBaseNLP_isFeasible_iff
@[simp, grind =] theorem toBaseNLP_activeSet (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : P.toBaseNLP.activeSet x = P.activeIneq x := by ext i; simp

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) at `x ∈ P.baseFeasibleSet`: equality
gradients `∇ h_j(x)` are linearly independent and some `d` annihilates `∇ h_j(x)` while making
`⟪∇ g_i(x), d⟫_ℝ < 0` on `P.activeIneq x`. -/
def SatisfiesMFCQ (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P.baseFeasibleSet ∧ LinearIndependent ℝ (fun j ↦ ∇ (P.eqCon j) x) ∧
    ∃ d : EuclideanSpace ℝ (Fin n),
      (∀ j, ⟪∇ (P.eqCon j) x, d⟫_ℝ = 0) ∧ (∀ i ∈ P.activeIneq x, ⟪∇ (P.ineqCon i) x, d⟫_ℝ < 0)
theorem satisfiesMFCQ_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.SatisfiesMFCQ x = (x ∈ P.baseFeasibleSet ∧ LinearIndependent ℝ (fun j ↦ ∇ (P.eqCon j) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ j, ⟪∇ (P.eqCon j) x, d⟫_ℝ = 0) ∧
        (∀ i ∈ P.activeIneq x, ⟪∇ (P.ineqCon i) x, d⟫_ℝ < 0)) := rfl
@[simp, grind =] theorem satisfiesMFCQ_iff (P : CardinalityProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.SatisfiesMFCQ x ↔ x ∈ P.baseFeasibleSet ∧ LinearIndependent ℝ (fun j ↦ ∇ (P.eqCon j) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ j, ⟪∇ (P.eqCon j) x, d⟫_ℝ = 0) ∧
        (∀ i ∈ P.activeIneq x, ⟪∇ (P.ineqCon i) x, d⟫_ℝ < 0) := Iff.rfl

private lemma gradient_neg_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) : ∇ (fun y ↦ -φ y) x = -∇ φ x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (-φ) x) =
    -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
  rw [fderiv_neg, map_neg]

/-- Equivalence between `P.SatisfiesMFCQ x` and `x ∈ P.baseFeasibleSet ∧ P.toBaseNLP.HasMFCQ x`. -/
theorem satisfiesMFCQ_iff_toBaseNLP_hasMFCQ (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.SatisfiesMFCQ x ↔ x ∈ P.baseFeasibleSet ∧ P.toBaseNLP.HasMFCQ x := by
  rw [satisfiesMFCQ_iff, P.toBaseNLP.hasMFCQ_iff_gradient]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun d ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [toBaseNLP_activeSet, show ∇ (P.toBaseNLP.ineqCon i) x = -∇ (P.ineqCon i) x from
    gradient_neg_apply (P.ineqCon i) x, inner_neg_left, Left.neg_pos_iff]

end MFCQ

end CardinalityProgram

/-! ### 6. Concrete Separation Counterexample for Inequality Multiplier Nonnegativity -/

section Erratum1Counterexample

/-- Concrete smooth two-variable CCOP `min x_0` subject to `x_0 - 1 ≤ 0` and `‖x‖_0 ≤ 1` (`1 < 2`)
separating `IsCCMStationary` from `IsUnrestrictedCCMStationary`. -/
noncomputable def erratum1Program : CardinalityProgram 2 1 0 where
  obj := fun x ↦ x 0
  ineqCon := fun _ x ↦ x 0 - 1
  eqCon := Fin.elim0
  sparsityBound := 1
theorem erratum1Program_def : erratum1Program =
    { obj := fun x ↦ x 0
      ineqCon := fun _ x ↦ x 0 - 1
      eqCon := Fin.elim0
      sparsityBound := 1 } := rfl
@[simp, grind =] theorem erratum1Program_obj (x : EuclideanSpace ℝ (Fin 2)) :
    erratum1Program.obj x = x 0 := rfl
@[simp, grind =] theorem erratum1Program_ineqCon (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    erratum1Program.ineqCon i x = x 0 - 1 := rfl
@[simp, grind =] theorem erratum1Program_sparsityBound : erratum1Program.sparsityBound = 1 := rfl
/-- Primal test point `x^* = (1, 0)` for `erratum1Program` (its unique global maximizer). -/
noncomputable def erratum1Point : EuclideanSpace ℝ (Fin 2) := basisVec 0
theorem erratum1Point_def : erratum1Point = basisVec (0 : Fin 2) := rfl
@[simp, grind =] theorem erratum1Point_apply (k : Fin 2) :
    erratum1Point k = if k = 0 then 1 else 0 := by simp [erratum1Point_def]
/-- Auxiliary vector `y^* = (0, 1)` pairing with `erratum1Point` in the relaxed problem. -/
noncomputable def erratum1AuxVec : EuclideanSpace ℝ (Fin 2) := basisVec 1
theorem erratum1AuxVec_def : erratum1AuxVec = basisVec (1 : Fin 2) := rfl
@[simp, grind =] theorem erratum1AuxVec_apply (k : Fin 2) :
    erratum1AuxVec k = if k = 1 then 1 else 0 := by simp [erratum1AuxVec_def]
/-- `erratum1Program` has $C^1$ objective and constraints. -/
theorem erratum1Program_isSmooth : erratum1Program.IsSmooth :=
  ⟨contDiff_coord 0, fun _ ↦ (contDiff_coord 0).sub contDiff_const, fun j ↦ Fin.elim0 j⟩
/-- `(erratum1Point, erratum1AuxVec)` is feasible for the relaxation of `erratum1Program`. -/
theorem erratum1Program_isRelaxFeasible :
    erratum1Program.IsRelaxFeasible erratum1Point erratum1AuxVec := by
  refine ⟨fun _ ↦ by simp, fun j ↦ Fin.elim0 j, ?_, by norm_num [Fin.sum_univ_two], fun k ↦ ?_⟩
  · ext k; fin_cases k <;> simp
  · fin_cases k <;> simp
/-- `erratum1Point` is feasible for `erratum1Program` and maximizes the objective over all feasible
points. -/
theorem erratum1Program_isFeasible :
    erratum1Program.IsFeasible erratum1Point ∧
      ∀ x ∈ erratum1Program.feasibleSet,
        erratum1Program.obj x ≤ erratum1Program.obj erratum1Point :=
  ⟨erratum1Program_isRelaxFeasible.isFeasible, fun x hx ↦ by
    have h0 := hx.1 0; simp at h0 ⊢; linarith⟩

private lemma gradient_erratum1_ineq (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (erratum1Program.ineqCon i) x = basisVec 0 :=
  (show HasGradientAt (erratum1Program.ineqCon i) (basisVec 0) x from by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const
      (1 : ℝ)).congr_fderiv ?_; ext v; simp).gradient

private lemma erratum1_grad_sum_coord_zero (x : EuclideanSpace ℝ (Fin 2))
    (lam : EuclideanSpace ℝ (Fin 1)) (mu : EuclideanSpace ℝ (Fin 0))
    (gam : EuclideanSpace ℝ (Fin 2)) :
    (∇ erratum1Program.obj x + erratum1Program.gradCombo x lam mu + gam) 0 =
      1 + lam 0 + gam 0 := by
  have hobj : ∇ erratum1Program.obj x = basisVec 0 := gradient_coord 0 x
  simp [CardinalityProgram.gradCombo_def, hobj, gradient_erratum1_ineq]

/-- Without the `0 ≤ lam` sign condition, `erratum1Point` satisfies
`IsUnrestrictedCCMStationary` via `lam_0 = -1`. -/
theorem erratum1Program_isUnrestrictedCCMStationary :
    erratum1Program.IsUnrestrictedCCMStationary erratum1Point := by
  refine ⟨erratum1Program_isRelaxFeasible.isFeasible,
    WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)), 0, 0, ?_, ?_, fun _ _ ↦ rfl⟩
  · have hobj : ∇ erratum1Program.obj erratum1Point = basisVec 0 := gradient_coord 0 erratum1Point
    ext k; fin_cases k <;> simp [CardinalityProgram.gradCombo_def, hobj, gradient_erratum1_ineq]
  · intro i hi; fin_cases i
    exact absurd (by simp : (0 : Fin 1) ∈ erratum1Program.activeIneq erratum1Point) hi

/-- With the standard `0 ≤ lam` sign condition, `erratum1Point` is NOT CC-M-stationary. -/
theorem not_erratum1Program_isCCMStationary :
    ¬ erratum1Program.IsCCMStationary erratum1Point := by
  rintro ⟨-, lam, mu, gam, hlam, hstat, -, hgam⟩
  have h0 : (∇ erratum1Program.obj erratum1Point +
      erratum1Program.gradCombo erratum1Point lam mu + gam) 0 = 0 := by rw [hstat]; simp
  rw [erratum1_grad_sum_coord_zero, hgam 0 (by simp), add_zero] at h0; linarith [hlam 0]

/-- Along any sequence `(xSeq, lamSeq, muSeq, gamSeq)` with `lamSeq k ≥ 0` and
`gamSeq k 0 = 0` (`0 ∈ nonzeroSupport erratum1Point`), the stationarity residual cannot converge
to `0` because its `0`-th coordinate is always at least `1`. -/
theorem erratum1Program_not_tendsto_zero (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
    (lamSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (muSeq : ℕ → EuclideanSpace ℝ (Fin 0))
    (gamSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (hlam : ∀ k i, 0 ≤ lamSeq k i)
    (hgam : ∀ k, ∀ i ∈ nonzeroSupport erratum1Point, gamSeq k i = 0) :
    ¬ Tendsto (fun k ↦ ∇ erratum1Program.obj (xSeq k) +
        erratum1Program.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k) atTop (𝓝 0) := by
  intro htend
  have hcoord : Tendsto (fun k ↦ (∇ erratum1Program.obj (xSeq k) +
      erratum1Program.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k) 0) atTop (𝓝 0) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto 0).comp htend
  have hge : ∀ k, 1 ≤ (∇ erratum1Program.obj (xSeq k) +
      erratum1Program.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k) 0 := fun k ↦ by
    rw [erratum1_grad_sum_coord_zero, hgam k 0 (by simp)]; linarith [hlam k 0]
  linarith [ge_of_tendsto hcoord (Eventually.of_forall hge)]

end Erratum1Counterexample

/-! ### 7. Signed Conic Carathéodory Lemma and Directional Surjectivity -/

section SignedCaratheodory

private lemma sign_mul_self_of_ne_zero {r : ℝ} :
    (if 0 < r then (1 : ℝ) else -1) * (if 0 < r then (1 : ℝ) else -1) = 1 := by
  split_ifs <;> norm_num
private lemma sign_ne_zero (r : ℝ) : (if 0 < r then (1 : ℝ) else -1) ≠ 0 := by
  split_ifs <;> norm_num
private lemma abs_mul_sign_eq (r : ℝ) : |r| * (if 0 < r then (1 : ℝ) else -1) = r := by
  split_ifs with h
  · rw [abs_of_pos h, mul_one]
  · rw [abs_of_nonpos (le_of_not_gt h), mul_neg_one, neg_neg]
private lemma sign_mul_pos_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    0 < (if 0 < r then (1 : ℝ) else -1) * r := by
  split_ifs with h; · simpa using h
  · linarith [lt_of_le_of_ne (le_of_not_gt h) hr]

private lemma sum_dite_mem_smul {d : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (s : Finset (Fin d)) [DecidablePred (· ∈ s)] (w : s → ℝ) (v : Fin d → V) :
    (∑ i : Fin d, (if hi : i ∈ s then w ⟨i, hi⟩ else 0) • v i) = ∑ i : s, w i • v i.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [hi]),
    ← Finset.sum_coe_sort s fun i ↦ (if hi : i ∈ s then w ⟨i, hi⟩ else 0) • v i]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- **Signed Conic Carathéodory Reduction**: given any linear combination
`(∑ i, lam i • vIneq i) + (∑ j, mu j • vEq j) + gam` in `EuclideanSpace ℝ (Fin n)` with
`∀ i, 0 ≤ lam i`, there exist subsets `I`, `J`, `K` and new multipliers `(lamHat, muHat, gamHat)`
supported on `(I, J, K)` that preserve the linear combination, satisfy strict sign agreement
`0 < lamHat i * lam i` on `I`, `0 < muHat j * mu j` on `J`, and `0 < gamHat k * gam k` on `K`
(with `0 ≤ lamHat`), and have linearly independent active generators
`{vIneq i | i ∈ I} ∪ {vEq j | j ∈ J} ∪ {basisVec k | k ∈ K}`. -/
theorem exists_signed_linearIndependent_subfamily {n m p : ℕ}
    (vIneq : Fin m → EuclideanSpace ℝ (Fin n)) (vEq : Fin p → EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
    (gam : EuclideanSpace ℝ (Fin n)) (hlam : ∀ i, 0 ≤ lam i) :
    ∃ (I : Finset (Fin m)) (J : Finset (Fin p)) (K : Finset (Fin n))
      (lamHat : EuclideanSpace ℝ (Fin m)) (muHat : EuclideanSpace ℝ (Fin p))
      (gamHat : EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ lamHat i) ∧
      ((∀ i, i ∉ I → lamHat i = 0) ∧ (∀ j, j ∉ J → muHat j = 0) ∧
        (∀ k, k ∉ K → gamHat k = 0)) ∧
      (∀ i ∈ I, 0 < lamHat i * lam i) ∧ (∀ j ∈ J, 0 < muHat j * mu j) ∧
      (∀ k ∈ K, 0 < gamHat k * gam k) ∧
      (∑ i, lamHat i • vIneq i) + (∑ j, muHat j • vEq j) + gamHat =
        (∑ i, lam i • vIneq i) + (∑ j, mu j • vEq j) + gam ∧
      LinearIndependent ℝ (Sum.elim (fun i : I ↦ vIneq i.1)
        (Sum.elim (fun j : J ↦ vEq j.1) (fun k : K ↦ basisVec k.1))) := by
  classical
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < lam i
  let J₀ : Finset (Fin p) := Finset.univ.filter fun j ↦ mu j ≠ 0
  let K₀ : Finset (Fin n) := Finset.univ.filter fun k ↦ gam k ≠ 0
  let sMu : Fin p → ℝ := fun j ↦ if 0 < mu j then 1 else -1
  let sGam : Fin n → ℝ := fun k ↦ if 0 < gam k then 1 else -1
  let a : I₀ ⊕ (J₀ ⊕ K₀) → EuclideanSpace ℝ (Fin n) := Sum.elim (fun i : I₀ ↦ vIneq i.1)
    (Sum.elim (fun j : J₀ ↦ sMu j.1 • vEq j.1) (fun k : K₀ ↦ sGam k.1 • basisVec k.1))
  let α₀ : I₀ ⊕ (J₀ ⊕ K₀) → ℝ :=
    Sum.elim (fun i : I₀ ↦ lam i.1) (Sum.elim (fun j : J₀ ↦ |mu j.1|) (fun k : K₀ ↦ |gam k.1|))
  have hα₀_nn : ∀ idx, 0 ≤ α₀ idx := by
    rintro (i | _ | _) <;> [exact hlam i.1; exact abs_nonneg _; exact abs_nonneg _]
  let w : EuclideanSpace ℝ (Fin n) := (∑ i, lam i • vIneq i) + (∑ j, mu j • vEq j) + gam
  have hsumI₀ : ∑ i : I₀, lam i.1 • vIneq i.1 = ∑ i : Fin m, lam i • vIneq i := by
    rw [← sum_dite_mem_smul I₀ (fun i ↦ lam i.1) vIneq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hi; · rfl
      · rw [le_antisymm (le_of_not_gt fun hp ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩))
          (hlam i), zero_smul]
  have hsumJ₀ : ∑ j : J₀, |mu j.1| • (sMu j.1 • vEq j.1) = ∑ j : Fin p, mu j • vEq j := by
    simp_rw [show ∀ j : J₀, |mu j.1| • (sMu j.1 • vEq j.1) = mu j.1 • vEq j.1 from
      fun j ↦ by rw [smul_smul, abs_mul_sign_eq], ← sum_dite_mem_smul J₀ (fun j ↦ mu j.1) vEq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hj; · rfl
      · rw [show mu j = 0 from by_contra fun hne ↦
          hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩), zero_smul]
  have hsumK₀ : ∑ k : K₀, |gam k.1| • (sGam k.1 • basisVec k.1) = gam := by
    simp_rw [show ∀ k : K₀, |gam k.1| • (sGam k.1 • basisVec k.1) = gam k.1 • basisVec k.1 from
      fun k ↦ by rw [smul_smul, abs_mul_sign_eq], ← sum_dite_mem_smul K₀ (fun k ↦ gam k.1) basisVec]
    nth_rw 2 [← sum_smul_basisVec gam]
    exact Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with hk; · rfl
      · rw [show gam k = 0 from by_contra fun hne ↦
          hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, hne⟩), zero_smul]
  have hw_init : w = (∑ x : Empty, (Empty.elim x : ℝ) • Empty.elim x) + ∑ idx, α₀ idx • a idx := by
    simp only [Fintype.sum_empty, zero_add, Fintype.sum_sum_type, a, α₀, Sum.elim_inl,
      Sum.elim_inr, hsumI₀, hsumJ₀, hsumK₀, w, add_assoc]
  obtain ⟨S, _, α', hα'_nn, hα'_supp, hS_li, hw'⟩ :=
    exists_linearIndependent_conic_combination (κ := Empty) Empty.elim a w
      linearIndependent_empty_type ⟨Empty.elim, α₀, hα₀_nn, hw_init⟩
  let Spos : Finset (I₀ ⊕ (J₀ ⊕ K₀)) := S.filter fun idx ↦ 0 < α' idx
  have hα'_supp_pos : ∀ idx, idx ∉ Spos → α' idx = 0 := fun idx hnot ↦
    if hmem : idx ∈ S then
      le_antisymm (le_of_not_gt fun hp ↦ hnot (Finset.mem_filter.2 ⟨hmem, hp⟩)) (hα'_nn idx)
    else hα'_supp idx hmem
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ∃ hi : i ∈ I₀, Sum.inl ⟨i, hi⟩ ∈ Spos
  let J : Finset (Fin p) :=
    Finset.univ.filter fun j ↦ ∃ hj : j ∈ J₀, Sum.inr (Sum.inl ⟨j, hj⟩) ∈ Spos
  let K : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ ∃ hk : k ∈ K₀, Sum.inr (Sum.inr ⟨k, hk⟩) ∈ Spos
  let lamHat : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ if hi : i ∈ I₀ then α' (Sum.inl ⟨i, hi⟩) else 0
  let muHat : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun j ↦ if hj : j ∈ J₀ then α' (Sum.inr (Sum.inl ⟨j, hj⟩)) * sMu j else 0
  let gamHat : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun k ↦ if hk : k ∈ K₀ then α' (Sum.inr (Sum.inr ⟨k, hk⟩)) * sGam k else 0
  refine ⟨I, J, K, lamHat, muHat, gamHat, fun i ↦ ?_, ⟨fun i hiI ↦ ?_, fun j hjJ ↦ ?_,
    fun k hkK ↦ ?_⟩, fun i hiI ↦ ?_, fun j hjJ ↦ ?_, fun k hkK ↦ ?_, ?_, ?_⟩
  · change 0 ≤ (if hi : i ∈ I₀ then _ else 0); split_ifs with hi <;> [exact hα'_nn _; exact le_rfl]
  · change (if hi : i ∈ I₀ then _ else 0) = 0; split_ifs with hi
    · exact hα'_supp_pos _ fun hm ↦ hiI (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, hm⟩)
    · rfl
  · change (if hj : j ∈ J₀ then _ else 0) = 0; split_ifs with hj
    · rw [hα'_supp_pos _ fun hm ↦ hjJ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj, hm⟩), zero_mul]
    · rfl
  · change (if hk : k ∈ K₀ then _ else 0) = 0; split_ifs with hk
    · rw [hα'_supp_pos _ fun hm ↦ hkK (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk, hm⟩), zero_mul]
    · rfl
  · obtain ⟨_, hi₀, hm⟩ := Finset.mem_filter.1 hiI
    rw [show lamHat i = α' (Sum.inl ⟨i, hi₀⟩) by simp [lamHat, hi₀]]
    exact mul_pos (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hi₀).2
  · obtain ⟨_, hj₀, hm⟩ := Finset.mem_filter.1 hjJ
    rw [show muHat j = α' (Sum.inr (Sum.inl ⟨j, hj₀⟩)) * sMu j by simp [muHat, hj₀], mul_assoc]
    exact mul_pos (Finset.mem_filter.1 hm).2 (sign_mul_pos_of_ne_zero (Finset.mem_filter.1 hj₀).2)
  · obtain ⟨_, hk₀, hm⟩ := Finset.mem_filter.1 hkK
    rw [show gamHat k = α' (Sum.inr (Sum.inr ⟨k, hk₀⟩)) * sGam k by simp [gamHat, hk₀], mul_assoc]
    exact mul_pos (Finset.mem_filter.1 hm).2 (sign_mul_pos_of_ne_zero (Finset.mem_filter.1 hk₀).2)
  · have hLI : ∑ i : Fin m, lamHat i • vIneq i = ∑ i : I₀, α' (Sum.inl i) • a (Sum.inl i) :=
      sum_dite_mem_smul I₀ (fun i ↦ α' (Sum.inl i)) vIneq
    have hMJ : ∑ j : Fin p, muHat j • vEq j =
        ∑ j : J₀, α' (Sum.inr (Sum.inl j)) • a (Sum.inr (Sum.inl j)) := by
      simpa [muHat, a, mul_smul] using
        sum_dite_mem_smul J₀ (fun j ↦ α' (Sum.inr (Sum.inl j)) * sMu j.1) vEq
    have hGK : gamHat = ∑ k : K₀, α' (Sum.inr (Sum.inr k)) • a (Sum.inr (Sum.inr k)) := by
      rw [← sum_smul_basisVec gamHat]
      simpa [gamHat, a, mul_smul] using
        sum_dite_mem_smul K₀ (fun k ↦ α' (Sum.inr (Sum.inr k)) * sGam k.1) basisVec
    rw [hLI, hMJ, hGK, add_assoc]
    have htot : (∑ i : I₀, α' (Sum.inl i) • a (Sum.inl i)) +
        ((∑ j : J₀, α' (Sum.inr (Sum.inl j)) • a (Sum.inr (Sum.inl j))) +
          ∑ k : K₀, α' (Sum.inr (Sum.inr k)) • a (Sum.inr (Sum.inr k))) =
        ∑ idx, α' idx • a idx := by simp [Fintype.sum_sum_type]
    rw [htot]; simpa [Fintype.sum_empty, zero_add, w] using hw'.symm
  · let emb : I ⊕ (J ⊕ K) → S := Sum.elim
      (fun i : I ↦ let hi := (Finset.mem_filter.1 i.2).2
        ⟨Sum.inl ⟨i.1, hi.choose⟩, (Finset.mem_filter.1 hi.choose_spec).1⟩)
      (Sum.elim
        (fun j : J ↦ let hj := (Finset.mem_filter.1 j.2).2
          ⟨Sum.inr (Sum.inl ⟨j.1, hj.choose⟩), (Finset.mem_filter.1 hj.choose_spec).1⟩)
        (fun k : K ↦ let hk := (Finset.mem_filter.1 k.2).2
          ⟨Sum.inr (Sum.inr ⟨k.1, hk.choose⟩), (Finset.mem_filter.1 hk.choose_spec).1⟩))
    have hemb_inj : Function.Injective emb := by
      rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) heq <;>
        simp only [emb, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq] at heq
      · exact congr_arg Sum.inl (Subtype.ext heq)
      · exact congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext heq)
      · exact congr_arg (Sum.inr ∘ Sum.inr) (Subtype.ext heq)
    have hli_emb : LinearIndependent ℝ (fun q : I ⊕ (J ⊕ K) ↦ a (emb q).1) :=
      (hS_li.comp Sum.inr Sum.inr_injective).comp emb hemb_inj
    rw [Fintype.linearIndependent_iff] at hli_emb ⊢
    intro c hc
    let c' : I ⊕ (J ⊕ K) → ℝ := Sum.elim (fun i : I ↦ c (Sum.inl i))
      (Sum.elim (fun j : J ↦ c (Sum.inr (Sum.inl j)) * sMu j.1)
        (fun k : K ↦ c (Sum.inr (Sum.inr k)) * sGam k.1))
    have hterm : ∀ q : I ⊕ (J ⊕ K), c' q • a (emb q).1 =
        c q • Sum.elim (fun i : I ↦ vIneq i.1)
          (Sum.elim (fun j : J ↦ vEq j.1) (fun k : K ↦ basisVec k.1)) q := by
      rintro (i | j | k); · rfl
      · dsimp only [c', emb, a, Sum.elim_inr, Sum.elim_inl]
        rw [smul_smul, mul_assoc, sign_mul_self_of_ne_zero, mul_one]
      · dsimp only [c', emb, a, Sum.elim_inr]
        rw [smul_smul, mul_assoc, sign_mul_self_of_ne_zero, mul_one]
    have h0 := hli_emb c' (by simpa [hterm] using hc)
    rintro (i | j | k)
    · exact h0 (Sum.inl i)
    · exact (mul_eq_zero.1 (h0 (Sum.inr (Sum.inl j)))).resolve_right (sign_ne_zero (mu j.1))
    · exact (mul_eq_zero.1 (h0 (Sum.inr (Sum.inr k)))).resolve_right (sign_ne_zero (gam k.1))

/-- **Linear-Independence Directional Surjectivity**: whenever the combined family
`{vIneq i | i ∈ I} ∪ {vEq j | j ∈ J} ∪ {basisVec k | k ∈ K}` is linearly independent in
`EuclideanSpace ℝ (Fin n)`, any prescribed inner products `(sI, sJ, sK)` on `(I, J, K)` are
simultaneously realized by a direction `d : EuclideanSpace ℝ (Fin n)`. -/
theorem exists_strict_separating_dir_of_linearIndependent {n m p : ℕ}
    (vIneq : Fin m → EuclideanSpace ℝ (Fin n)) (vEq : Fin p → EuclideanSpace ℝ (Fin n))
    (I : Finset (Fin m)) (J : Finset (Fin p)) (K : Finset (Fin n))
    (hli : LinearIndependent ℝ (Sum.elim (fun i : I ↦ vIneq i.1)
      (Sum.elim (fun j : J ↦ vEq j.1) (fun k : K ↦ basisVec k.1))))
    (sI : Fin m → ℝ) (sJ : Fin p → ℝ) (sK : Fin n → ℝ) :
    ∃ d : EuclideanSpace ℝ (Fin n),
      (∀ i ∈ I, ⟪vIneq i, d⟫_ℝ = sI i) ∧ (∀ j ∈ J, ⟪vEq j, d⟫_ℝ = sJ j) ∧
      (∀ k ∈ K, d k = sK k) := by
  classical
  let v : I ⊕ (J ⊕ K) → EuclideanSpace ℝ (Fin n) := Sum.elim (fun i : I ↦ vIneq i.1)
    (Sum.elim (fun j : J ↦ vEq j.1) (fun k : K ↦ basisVec k.1))
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (I ⊕ (J ⊕ K) → ℝ) :=
    LinearMap.pi fun q ↦ (innerSL ℝ (v q)).toLinearMap
  have htop : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨Λ, hΛ0, hker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range T)
      (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, rfl⟩ := (LinearEquiv.piRing ℝ ℝ (I ⊕ (J ⊕ K)) ℝ).symm.surjective Λ
    let u : EuclideanSpace ℝ (Fin n) := ∑ q, c q • v q
    have hu_orth : ∀ d : EuclideanSpace ℝ (Fin n), ⟪u, d⟫_ℝ = 0 := fun d ↦ by
      have hd0 : (LinearEquiv.piRing ℝ ℝ (I ⊕ (J ⊕ K)) ℝ).symm c (T d) = 0 :=
        LinearMap.mem_ker.1 (hker ⟨d, rfl⟩)
      have hsum : ⟪u, d⟫_ℝ = ∑ q, c q * ⟪v q, d⟫_ℝ := by
        dsimp only [u]; rw [sum_inner]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [real_inner_smul_left]
      rw [hsum]; simpa [T, LinearMap.pi_apply, mul_comm] using hd0
    have hc0 : c = 0 :=
      funext ((Fintype.linearIndependent_iff.1 hli) c (inner_self_eq_zero.1 (hu_orth u)))
    exact hΛ0 (by simp [hc0])
  let target : I ⊕ (J ⊕ K) → ℝ :=
    Sum.elim (fun i : I ↦ sI i.1) (Sum.elim (fun j : J ↦ sJ j.1) (fun k : K ↦ sK k.1))
  obtain ⟨d, hd⟩ : target ∈ LinearMap.range T := by rw [htop]; trivial
  exact ⟨d, fun i hi ↦ by simpa [T, v, target] using congr_fun hd (Sum.inl ⟨i, hi⟩),
    fun j hj ↦ by simpa [T, v, target] using congr_fun hd (Sum.inr (Sum.inl ⟨j, hj⟩)),
    fun k hk ↦ by simpa [T, v, target] using congr_fun hd (Sum.inr (Sum.inr ⟨k, hk⟩))⟩

end SignedCaratheodory

end Papers.arxiv_2110_01220
