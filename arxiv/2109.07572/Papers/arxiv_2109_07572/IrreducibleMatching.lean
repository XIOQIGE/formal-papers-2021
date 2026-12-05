module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shukun Wang, "Rota-Baxter
   $C^{\ast}$-algebras", arXiv:2109.07572, https://arxiv.org/abs/2109.07572. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07572.HilbertProjection
public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Irreducible Representations, GNS States, and Block Extension Sharpness

This module completes the formalization of Section 3.1 of Zhonghua Li and Shukun Wang,
*Rota-Baxter $C^{\ast}$-algebras* (`arXiv:2109.07572`):

1. **Strictness of the extension map $\Psi$ in Theorem 3.6 (`\label{th}`)**: On
   $\mathcal{H} = \mathbb{C}^2$ with the rank-$1$ projection $p = \mathrm{diag}(1, 0)$, the
   strictly upper-triangular operator
   $$P(a) = \begin{bmatrix} a_{11} + a_{21} & a_{12} \\ 0 & a_{22} \end{bmatrix}$$
   is a weight-$-1$ Rota–Baxter operator on $B(\mathcal{H})$ matching $p$ on $B(\mathcal{H})$
   whose restriction $\Phi(P)$ vanishes on the $(2,1)$-block, so $\Psi(\Phi(P)) \neq P$.
2. **Pure states, GNS representations, and symmetric matching projections (Example 3.12)**:
   Combining Segal's pure-state irreducibility theorem
   (`TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible`) with Corollary 3.11
   (`isTopologicallyIrreducibleUnital_iff_no_symmetric_matchingProj`), a state $\varphi$ on a
   unital $C^{\ast}$-algebra $A$ is pure if and only if there is no nontrivial star projection $p$
   on $\mathcal{H}_\varphi$ and weight-$-1$ Rota–Baxter operator $P$ on $B(\mathcal{H}_\varphi)$
   that is symmetric on $\pi_\varphi(A)$ and matches $p$ on $\pi_\varphi(A)$. In particular,
   every non-pure state admits such a nontrivial symmetric matching projection, instantiated
   explicitly on the mixed state $\frac{1}{2}(\mathrm{ev}_1 + \mathrm{ev}_2)$ of
   $\mathbb{C} \times \mathbb{C}$.

## Main declarations

- `Papers.arxiv_2109_07572.strictUpperExtensionOperator`: weight-$-1$ Rota–Baxter operator on
  $B(\mathbb{C}^2)$ matching $\mathrm{diag}(1, 0)$ with non-zero $(1,1)$-dependence on the
  $(2,1)$-block.
- `Papers.arxiv_2109_07572.prodToMatchingProj_matchingProjToProd_ne`: explicit proof that
  $\Psi(\Phi(P)) \neq P$ for `strictUpperExtensionOperator`.
- `Papers.arxiv_2109_07572.gns_isPureState_iff_no_symmetric_matchingProj`,
  `Papers.arxiv_2109_07572.exists_symmetric_matchingProj_of_not_pureState`: Example 3.12
  characterizing pure and non-pure states via symmetric matching projections in the GNS
  representation.
- `Papers.arxiv_2109_07572.halfSumStateProdComplex`: explicit non-pure state witness on
  $\mathbb{C} \times \mathbb{C}$ satisfying `exists_symmetric_matchingProj_of_not_pureState`.

## Source correspondence

- `main.tex` (`arXiv:2109.07572`, Section 3.1):
  - Theorem 3.6 (`\label{th}`) right-inverse sharpness: `strictUpperExtensionOperator`,
    `prodToMatchingProj_matchingProjToProd_ne`
  - Example 3.12 (unlabelled `\begin{eg}` at the end of Section 3.1):
    `gns_isPureState_iff_no_symmetric_matchingProj`,
    `exists_symmetric_matchingProj_of_not_pureState`, `halfSumStateProdComplex`

## Formalization notes

- In Theorem 3.6 (`\label{th}`, Section 3.1), the paper claims a bijective correspondence
  between weight-$-1$ Rota–Baxter operators on $B(p\mathcal{H}) \oplus B(p^\perp\mathcal{H})$
  and weight-$-1$ Rota–Baxter operators on $B(\mathcal{H})$ matching $p$. While
  $\Phi \circ \Psi = \mathrm{id}$ holds (`matchingProjToProd_prodToMatchingProj`),
  `prodToMatchingProj_matchingProjToProd_ne` proves $\Psi \circ \Phi \neq \mathrm{id}$ whenever
  $p \neq 0, 1$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2109_07572

open Set
open scoped InnerProductSpace ComplexOrder

/-! ### Section 1: Two-Dimensional Counterexample to Right-Invertibility in Theorem 3.6 -/

section CounterexampleTwoDim

/-- Two-dimensional complex Hilbert space $\mathcal{H}_2 = \mathbb{C}^2$. -/
abbrev H2 := EuclideanSpace ℂ (Fin 2)

private lemma single0_zero (z : ℂ) :
    (EuclideanSpace.single (0 : Fin 2) z : H2).ofLp 0 = z := by
  simp [EuclideanSpace.single]

private lemma single0_one (z : ℂ) :
    (EuclideanSpace.single (0 : Fin 2) z : H2).ofLp 1 = 0 := by
  simp [EuclideanSpace.single]

private lemma single1_zero (z : ℂ) :
    (EuclideanSpace.single (1 : Fin 2) z : H2).ofLp 0 = 0 := by
  simp [EuclideanSpace.single]

private lemma single1_one (z : ℂ) :
    (EuclideanSpace.single (1 : Fin 2) z : H2).ofLp 1 = z := by
  simp [EuclideanSpace.single]

private lemma eq_single_add_single (x : H2) :
    x = EuclideanSpace.single 0 (x.ofLp 0) + EuclideanSpace.single 1 (x.ofLp 1) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma single0_smul (z : ℂ) :
    (EuclideanSpace.single (0 : Fin 2) z : H2) = z • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma single1_smul (z : ℂ) :
    (EuclideanSpace.single (1 : Fin 2) z : H2) = z • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma apply_eq_single_basis (T : H2 →L[ℂ] H2) (x : H2) :
    T x = x.ofLp 0 • T (EuclideanSpace.single 0 1) +
      x.ofLp 1 • T (EuclideanSpace.single 1 1) := by
  conv_lhs => rw [eq_single_add_single x]
  rw [map_add, single0_smul (x.ofLp 0), single1_smul (x.ofLp 1), map_smul, map_smul]

/-- Rank-$1$ orthogonal projection $p(z_0, z_1) = (z_0, 0)$ on $\mathbb{C}^2$. -/
noncomputable def rankOneProjH2 : H2 →L[ℂ] H2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ EuclideanSpace.single 0 (x.ofLp 0)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single] }

@[simp] lemma rankOneProjH2_apply_zero (x : H2) : (rankOneProjH2 x).ofLp 0 = x.ofLp 0 := by
  simp [rankOneProjH2, EuclideanSpace.single]

@[simp] lemma rankOneProjH2_apply_one (x : H2) : (rankOneProjH2 x).ofLp 1 = 0 := by
  simp [rankOneProjH2, EuclideanSpace.single]

/-- `rankOneProjH2` is an orthogonal projection ($p^2 = p = p^{\ast}$). -/
theorem isStarProjection_rankOneProjH2 : IsStarProjection rankOneProjH2 := by
  refine ⟨?_, ?_⟩
  · ext x i
    fin_cases i <;> simp
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, ContinuousLinearMap.coe_coe,
      rankOneProjH2_apply_zero, rankOneProjH2_apply_one, inner_zero_right, inner_zero_left,
      add_zero]

lemma rankOneProjH2_ne_zero : rankOneProjH2 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun T : H2 →L[ℂ] H2 ↦ (T (EuclideanSpace.single 0 1)).ofLp 0) h
  simp at h0

lemma rankOneProjH2_ne_one : rankOneProjH2 ≠ 1 := by
  intro h
  have h1 := congr_arg (fun T : H2 →L[ℂ] H2 ↦ (T (EuclideanSpace.single 1 1)).ofLp 1) h
  simp at h1

/-- Rank-$1$ strictly lower-left matrix unit $E_{21}(z_0, z_1) = (0, z_0)$ on $\mathbb{C}^2$. -/
noncomputable def e21OpH2 : H2 →L[ℂ] H2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ EuclideanSpace.single 1 (x.ofLp 0)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single] }

@[simp] lemma e21OpH2_apply_zero (x : H2) : (e21OpH2 x).ofLp 0 = 0 := by
  simp [e21OpH2, EuclideanSpace.single]

@[simp] lemma e21OpH2_apply_one (x : H2) : (e21OpH2 x).ofLp 1 = x.ofLp 0 := by
  simp [e21OpH2, EuclideanSpace.single]

/-- The linear operator $P : B(\mathbb{C}^2) \to B(\mathbb{C}^2)$ given in the standard basis
by $P\begin{bmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{bmatrix} =
\begin{bmatrix} a_{11} + a_{21} & a_{12} \\ 0 & a_{22} \end{bmatrix}$. -/
noncomputable def strictUpperExtensionOp : (H2 →L[ℂ] H2) →ₗ[ℂ] (H2 →L[ℂ] H2) where
  toFun a := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        EuclideanSpace.single 0
          (((a (EuclideanSpace.single 0 1)).ofLp 0 +
              (a (EuclideanSpace.single 0 1)).ofLp 1) * x.ofLp 0 +
            (a (EuclideanSpace.single 1 1)).ofLp 0 * x.ofLp 1) +
        EuclideanSpace.single 1 ((a (EuclideanSpace.single 1 1)).ofLp 1 * x.ofLp 1)
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [EuclideanSpace.single] <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [EuclideanSpace.single] <;> ring }
  map_add' a b := by
    ext x i; fin_cases i <;> simp [EuclideanSpace.single] <;> ring
  map_smul' c a := by
    ext x i; fin_cases i <;> simp [EuclideanSpace.single] <;> ring

@[simp] lemma strictUpperExtensionOp_apply_zero (a : H2 →L[ℂ] H2) (x : H2) :
    (strictUpperExtensionOp a x).ofLp 0 =
      ((a (EuclideanSpace.single 0 1)).ofLp 0 +
          (a (EuclideanSpace.single 0 1)).ofLp 1) * x.ofLp 0 +
        (a (EuclideanSpace.single 1 1)).ofLp 0 * x.ofLp 1 := by
  simp [strictUpperExtensionOp]

@[simp] lemma strictUpperExtensionOp_apply_one (a : H2 →L[ℂ] H2) (x : H2) :
    (strictUpperExtensionOp a x).ofLp 1 = (a (EuclideanSpace.single 1 1)).ofLp 1 * x.ofLp 1 := by
  simp [strictUpperExtensionOp]

private lemma mul_apply_zero (a b : H2 →L[ℂ] H2) (x : H2) :
    ((a * b) x).ofLp 0 =
      (a (EuclideanSpace.single 0 1)).ofLp 0 * (b x).ofLp 0 +
        (a (EuclideanSpace.single 1 1)).ofLp 0 * (b x).ofLp 1 := by
  change (a (b x)).ofLp 0 = _
  conv_lhs => rw [apply_eq_single_basis a (b x)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma mul_apply_one (a b : H2 →L[ℂ] H2) (x : H2) :
    ((a * b) x).ofLp 1 =
      (a (EuclideanSpace.single 0 1)).ofLp 1 * (b x).ofLp 0 +
        (a (EuclideanSpace.single 1 1)).ofLp 1 * (b x).ofLp 1 := by
  change (a (b x)).ofLp 1 = _
  conv_lhs => rw [apply_eq_single_basis a (b x)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `strictUpperExtensionOp` is a Rota–Baxter operator of weight $-1$ on $B(\mathbb{C}^2)$. -/
theorem isRotaBaxterOperator_strictUpperExtensionOp :
    IsRotaBaxterOperator (-1 : ℂ) strictUpperExtensionOp := by
  intro a b
  ext x i
  fin_cases i
  · simp only [Fin.zero_eta, strictUpperExtensionOp_apply_zero, add_apply, neg_one_smul,
      neg_apply, PiLp.add_apply, PiLp.neg_apply]
    simp only [mul_apply_zero, mul_apply_one, strictUpperExtensionOp_apply_zero,
      strictUpperExtensionOp_apply_one, single0_zero, single0_one, single1_zero, single1_one,
      mul_one, mul_zero, add_zero, zero_add]
    ring
  · simp only [Fin.mk_one, strictUpperExtensionOp_apply_one, add_apply, neg_one_smul,
      neg_apply, PiLp.add_apply, PiLp.neg_apply]
    simp only [mul_apply_one, strictUpperExtensionOp_apply_zero, strictUpperExtensionOp_apply_one,
      single0_one, single1_zero, single1_one, mul_one, mul_zero, zero_add]
    ring

/-- `strictUpperExtensionOp` matches `rankOneProjH2` on $B(\mathbb{C}^2)$ at weight $-1$. -/
theorem matchesProj_strictUpperExtensionOp :
    MatchesOp (-1) rankOneProjH2.toLinearMap strictUpperExtensionOp := by
  intro a _ x
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, ContinuousLinearMap.coe_coe, rankOneProjH2_apply_zero,
      strictUpperExtensionOp_apply_zero, neg_one_smul, PiLp.add_apply, PiLp.neg_apply]
    conv_rhs =>
      rw [apply_eq_single_basis a (rankOneProjH2 x), apply_eq_single_basis a x]
    simp only [rankOneProjH2_apply_zero, rankOneProjH2_apply_one, mul_zero,
      add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.mk_one, ContinuousLinearMap.coe_coe, rankOneProjH2_apply_one,
      strictUpperExtensionOp_apply_one, neg_one_smul, PiLp.add_apply, PiLp.neg_apply]
    simp only [zero_add]
    ring

/-- `strictUpperExtensionOp` bundled as an element of the codomain of $\Psi$ in Theorem 3.6. -/
noncomputable def strictUpperExtensionOperator :
    { P : RotaBaxterOperator (-1 : ℂ) (H2 →L[ℂ] H2) //
      MatchesOp (-1) rankOneProjH2.toLinearMap P.toLinearMap } :=
  ⟨⟨strictUpperExtensionOp, isRotaBaxterOperator_strictUpperExtensionOp⟩,
    matchesProj_strictUpperExtensionOp⟩

/-- Counterexample showing that $\Psi \circ \Phi \neq \mathrm{id}$ in Theorem 3.6:
applying $\Psi \circ \Phi$ to `strictUpperExtensionOperator` annihilates the $(2,1)$-matrix unit
`e21OpH2`, whereas `strictUpperExtensionOperator` maps `e21OpH2` to `rankOneProjH2`. -/
theorem prodToMatchingProj_matchingProjToProd_ne :
    prodToMatchingProj isStarProjection_rankOneProjH2
      (matchingProjToProd isStarProjection_rankOneProjH2 strictUpperExtensionOperator) ≠
        strictUpperExtensionOperator := by
  intro h
  have h0 := congr_arg
    (fun Q : { P : RotaBaxterOperator (-1 : ℂ) (H2 →L[ℂ] H2) //
        MatchesOp (-1) rankOneProjH2.toLinearMap P.toLinearMap } ↦
      (Q.1 e21OpH2 (EuclideanSpace.single 0 1)).ofLp 0) h
  have hb11' : block11 rankOneProjH2 e21OpH2 = 0 := by
    ext u i
    obtain ⟨x, hx⟩ := u.2
    change (rankOneProjH2 (e21OpH2 (u : H2))).ofLp i = 0
    rw [← hx]
    simp only [ContinuousLinearMap.coe_coe]
    have hx' : e21OpH2 (rankOneProjH2 x) = EuclideanSpace.single 1 (x.ofLp 0) := by
      ext j; fin_cases j <;> simp
    rw [hx']
    fin_cases i <;> simp
  have hb22' : block22 rankOneProjH2 e21OpH2 = 0 := by
    ext v i
    obtain ⟨x, hx⟩ := v.2
    change ((1 - rankOneProjH2) (e21OpH2 (v : H2))).ofLp i = 0
    rw [← hx]
    simp only [ContinuousLinearMap.coe_coe]
    have hx' : (1 - rankOneProjH2) x = EuclideanSpace.single 1 (x.ofLp 1) := by
      ext j; fin_cases j <;> simp
    rw [hx']
    have hx'' : e21OpH2 (EuclideanSpace.single 1 (x.ofLp 1)) = 0 := by
      ext j; fin_cases j <;> simp
    rw [hx'', map_zero]
    rfl
  have hb12' : block12 rankOneProjH2 e21OpH2 = 0 := by
    ext v i
    obtain ⟨x, hx⟩ := v.2
    change (rankOneProjH2 (e21OpH2 (v : H2))).ofLp i = 0
    rw [← hx]
    simp only [ContinuousLinearMap.coe_coe]
    have hx' : (1 - rankOneProjH2) x = EuclideanSpace.single 1 (x.ofLp 1) := by
      ext j; fin_cases j <;> simp
    rw [hx']
    have hx'' : e21OpH2 (EuclideanSpace.single 1 (x.ofLp 1)) = 0 := by
      ext j; fin_cases j <;> simp
    rw [hx'', map_zero]
    rfl
  have hlhs :
      ((prodToMatchingProj isStarProjection_rankOneProjH2
        (matchingProjToProd isStarProjection_rankOneProjH2 strictUpperExtensionOperator)).1
          e21OpH2 (EuclideanSpace.single 0 1)).ofLp 0 = 0 := by
    change ((embed11 rankOneProjH2
          ((matchingProjToProd isStarProjection_rankOneProjH2 strictUpperExtensionOperator)
              (block11 rankOneProjH2 e21OpH2, block22 rankOneProjH2 e21OpH2)).1 +
        embed22 rankOneProjH2
          ((matchingProjToProd isStarProjection_rankOneProjH2 strictUpperExtensionOperator)
              (block11 rankOneProjH2 e21OpH2, block22 rankOneProjH2 e21OpH2)).2 +
        embed12 rankOneProjH2 (block12 rankOneProjH2 e21OpH2))
      (EuclideanSpace.single 0 1)).ofLp 0 = 0
    rw [hb11', hb22', hb12']
    have hzero_pair : ((0 : projRange rankOneProjH2 →L[ℂ] projRange rankOneProjH2),
        (0 : orthRange rankOneProjH2 →L[ℂ] orthRange rankOneProjH2)) = 0 := rfl
    rw [hzero_pair, map_zero]
    simp
  have hrhs : (strictUpperExtensionOperator.1 e21OpH2 (EuclideanSpace.single 0 1)).ofLp 0 = 1 := by
    simp [strictUpperExtensionOperator]
  rw [hlhs, hrhs] at h0
  exact zero_ne_one h0

end CounterexampleTwoDim

/-! ### Section 2: Pure States, GNS Representations, and Symmetric Projections (Example 3.12) -/

section PureStateGNS

/-- Bridge between `StarAlgHom.IsIrreducible` (`PaperLib.Analysis.CStarAlgebra.Irreducible`)
and `IsTopologicallyIrreducibleUnital` on a unital $C^{\ast}$-algebra over a nontrivial Hilbert
space. -/
theorem starAlgHom_isIrreducible_iff_isTopologicallyIrreducibleUnital
    {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hH : Nontrivial H) :
    π.IsIrreducible ↔ IsTopologicallyIrreducibleUnital (A := A) π := by
  rw [StarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isIrreducible_iff,
    isTopologicallyIrreducibleUnital_iff, isTopologicallyIrreducible_iff]
  constructor
  · rintro ⟨_, hno⟩ ⟨K, hK_closed, hK_bot, hK_top, hK_inv⟩
    rcases hno K hK_closed (fun a x hx ↦ hK_inv a x hx) with rfl | rfl
    · exact hK_bot rfl
    · exact hK_top rfl
  · intro hno
    refine ⟨?_, fun K hK_closed hK_inv ↦ ?_⟩
    · intro hzero
      have h1 : π 1 = 0 := congr_arg (fun f : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) ↦ f 1) hzero
      rw [map_one] at h1
      have h_all_zero : ∀ x : H, x = 0 := by
        intro x
        have hx : (1 : H →L[ℂ] H) x = 0 := by rw [h1]; rfl
        simpa [one_apply_eq_self] using hx
      obtain ⟨x, y, hxy⟩ := hH.exists_pair_ne
      exact hxy ((h_all_zero x).trans (h_all_zero y).symm)
    · by_cases hK_bot : K = ⊥
      · exact Or.inl hK_bot
      · by_cases hK_top : K = ⊤
        · exact Or.inr hK_top
        · exact False.elim (hno ⟨K, hK_closed, hK_bot, hK_top, fun a x hx ↦ hK_inv a x hx⟩)

/-- Example 3.12 (characterization of pure states): A state $\varphi$ on a unital
$C^{\ast}$-algebra $A$ is pure if and only if in its GNS representation $\{\pi_\varphi,
\mathcal{H}_\varphi\}$, there is no nontrivial star projection $p \in B(\mathcal{H}_\varphi)$ and
weight-$-1$ Rota–Baxter operator $P$ on $B(\mathcal{H}_\varphi)$ that matches $p$ on
$\pi_\varphi(A)$ and is symmetric on $\pi_\varphi(A)$. -/
theorem gns_isPureState_iff_no_symmetric_matchingProj
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    φ ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔
      ¬ ∃ (p : (TauCeti.stateToPositiveLinearMap φ hφ).GNS →L[ℂ]
            (TauCeti.stateToPositiveLinearMap φ hφ).GNS)
          (P : RotaBaxterOperator (-1 : ℂ)
            ((TauCeti.stateToPositiveLinearMap φ hφ).GNS →L[ℂ]
              (TauCeti.stateToPositiveLinearMap φ hφ).GNS)),
        IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
        MatchesOpOn (-1) p.toLinearMap
          (Set.range (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom) P ∧
        IsSymmetricOn
          (Set.range (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom) P := by
  have hGNS : Nontrivial (TauCeti.stateToPositiveLinearMap φ hφ).GNS := by
    refine ⟨⟨(TauCeti.stateToPositiveLinearMap φ hφ).gnsVector, 0, fun h0 ↦ ?_⟩⟩
    have hinner := PositiveLinearMap.inner_gnsStarAlgHom_gnsVector
      (TauCeti.stateToPositiveLinearMap φ hφ) 1 1
    simp only [map_one, one_apply_eq_self, h0, inner_zero_left, star_one, one_mul] at hinner
    have h1 : (TauCeti.stateToPositiveLinearMap φ hφ) 1 = 1 :=
      (TauCeti.mem_stateSpace_iff_map_one.mp hφ).2
    rw [h1] at hinner
    exact zero_ne_one hinner
  rw [TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ,
    starAlgHom_isIrreducible_iff_isTopologicallyIrreducibleUnital _ hGNS,
    isTopologicallyIrreducibleUnital_iff_no_symmetric_matchingProj]

/-- Example 3.12 (non-pure state criterion): If a state $\varphi$ on a unital $C^{\ast}$-algebra
$A$ is not pure, then there exist a nontrivial star projection $p$ on the GNS Hilbert space
$\mathcal{H}_\varphi$ and a weight-$-1$ Rota–Baxter operator $P$ on $B(\mathcal{H}_\varphi)$
that is symmetric on $\pi_\varphi(A)$ and matches $p$ on $\pi_\varphi(A)$. -/
theorem exists_symmetric_matchingProj_of_not_pureState
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (hnotpure : φ ∉ extremePoints ℝ (TauCeti.stateSpace A)) :
    ∃ (p : (TauCeti.stateToPositiveLinearMap φ hφ).GNS →L[ℂ]
          (TauCeti.stateToPositiveLinearMap φ hφ).GNS)
        (P : RotaBaxterOperator (-1 : ℂ)
          ((TauCeti.stateToPositiveLinearMap φ hφ).GNS →L[ℂ]
            (TauCeti.stateToPositiveLinearMap φ hφ).GNS)),
      IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
      MatchesOpOn (-1) p.toLinearMap
        (Set.range (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom) P ∧
      IsSymmetricOn
        (Set.range (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom) P := by
  by_contra hno
  exact hnotpure ((gns_isPureState_iff_no_symmetric_matchingProj hφ).mpr hno)

/-- First coordinate evaluation state $\mathrm{ev}_1(z_1, z_2) = z_1$ on
$\mathbb{C} \times \mathbb{C}$. -/
noncomputable def ev1ProdComplex : WeakDual ℂ (ℂ × ℂ) :=
  StrongDual.toWeakDual (ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- Second coordinate evaluation state $\mathrm{ev}_2(z_1, z_2) = z_2$ on
$\mathbb{C} \times \mathbb{C}$. -/
noncomputable def ev2ProdComplex : WeakDual ℂ (ℂ × ℂ) :=
  StrongDual.toWeakDual (ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- Mixed state $\varphi = \frac{1}{2}(\mathrm{ev}_1 + \mathrm{ev}_2)$ on
$\mathbb{C} \times \mathbb{C}$. -/
noncomputable def halfSumStateProdComplex : WeakDual ℂ (ℂ × ℂ) :=
  ((1 / 2 : ℝ) • ev1ProdComplex) + ((1 / 2 : ℝ) • ev2ProdComplex)

lemma ev1ProdComplex_mem_stateSpace : ev1ProdComplex ∈ TauCeti.stateSpace (ℂ × ℂ) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ ?_, rfl⟩
  exact (Prod.le_def.mp ha).1

lemma ev2ProdComplex_mem_stateSpace : ev2ProdComplex ∈ TauCeti.stateSpace (ℂ × ℂ) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ ?_, rfl⟩
  exact (Prod.le_def.mp ha).2

lemma halfSumStateProdComplex_mem_stateSpace :
    halfSumStateProdComplex ∈ TauCeti.stateSpace (ℂ × ℂ) :=
  TauCeti.convex_stateSpace ev1ProdComplex_mem_stateSpace ev2ProdComplex_mem_stateSpace
    (by norm_num) (by norm_num) (by norm_num)

lemma halfSumStateProdComplex_not_pureState :
    halfSumStateProdComplex ∉ extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) := by
  intro hmem
  have heq : ev1ProdComplex = halfSumStateProdComplex :=
    hmem.2 ev1ProdComplex_mem_stateSpace ev2ProdComplex_mem_stateSpace
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have h10 := congr_arg (fun f : WeakDual ℂ (ℂ × ℂ) ↦ f (1, 0)) heq
  change (1 : ℂ) = ((1 / 2 : ℝ) • (1 : ℂ)) + ((1 / 2 : ℝ) • (0 : ℂ)) at h10
  norm_num at h10

/-- Non-vacuity witness for Example 3.12: the GNS representation of the non-pure state
$\frac{1}{2}(\mathrm{ev}_1 + \mathrm{ev}_2)$ on $\mathbb{C} \times \mathbb{C}$ admits a
nontrivial star projection $p$ and a weight-$-1$ Rota–Baxter operator $P$ symmetric on and
matching $p$ on the GNS image. -/
theorem exists_symmetric_matchingProj_halfSumStateProdComplex :
    ∃ (p : (TauCeti.stateToPositiveLinearMap halfSumStateProdComplex
            halfSumStateProdComplex_mem_stateSpace).GNS →L[ℂ]
          (TauCeti.stateToPositiveLinearMap halfSumStateProdComplex
            halfSumStateProdComplex_mem_stateSpace).GNS)
        (P : RotaBaxterOperator (-1 : ℂ)
          ((TauCeti.stateToPositiveLinearMap halfSumStateProdComplex
            halfSumStateProdComplex_mem_stateSpace).GNS →L[ℂ]
            (TauCeti.stateToPositiveLinearMap halfSumStateProdComplex
              halfSumStateProdComplex_mem_stateSpace).GNS)),
      IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
      MatchesOpOn (-1) p.toLinearMap
        (Set.range (TauCeti.stateToPositiveLinearMap halfSumStateProdComplex
          halfSumStateProdComplex_mem_stateSpace).gnsStarAlgHom) P ∧
      IsSymmetricOn
        (Set.range (TauCeti.stateToPositiveLinearMap halfSumStateProdComplex
          halfSumStateProdComplex_mem_stateSpace).gnsStarAlgHom) P :=
  exists_symmetric_matchingProj_of_not_pureState
    halfSumStateProdComplex_mem_stateSpace halfSumStateProdComplex_not_pureState

end PureStateGNS

end Papers.arxiv_2109_07572
