module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing He, Jingwei Hu, and Zhennan Zhou, "A Structure Preserving Numerical Scheme for Fokker-Planck
Equations of Structured Neural Networks with Learning Rules", arXiv:2109.04667v2,
https://arxiv.org/abs/2109.04667v2 (also SIAM J. Sci. Comput., 2022,
https://doi.org/10.1137/21m1445600). Original paper copyright (c) 2021 the authors, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/, provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2109_04667.Grid

/-!
# Mass Conservation and Macroscopic Balance (arXiv:2109.04667v2)

Formalization of Section 3.1 and the discrete macroscopic $H_j$ balance of Section 3.4 of
Qing He, Jingwei Hu, and Zhennan Zhou, *A Structure Preserving Numerical Scheme for Fokker--Planck
Equations of Structured Neural Networks with Learning Rules* (`arXiv:2109.04667v2`,
`update_2022Apr21.tex`):

1. **$v$-step column conservation**: every column sum $\sum_{i=0}^{n_v-1} p_{i,j}^{m+1}$ (and hence
   every marginal weight $H_j^m$) is invariant across an implicit $v$-step `IsVSplitStep`.
2. **$w$-step mass conservation and macroscopic balance**: the explicit $w$-step `IsWSplitStep`
   preserves total discrete mass and yields the discrete $H_j$ transport balance (discrete
   counterpart of Section 3.4, eq. (3.10)).
3. **Total mass conservation (Theorem 1)**: any single step `IsSchemeStep`—and in particular both
   $v$-SI (`IsVSIStep`) and $v$-FI (`IsVFIStep`) steps and arbitrary multi-step trajectories—
   preserves `totalMass` and total weighted mass $\Delta w \sum_{j=0}^{n_w} H_j^m$
   (Section 3.1, Theorem 1, eqs. (3.1)–(3.2)).

## Main declarations

- `Papers.arxiv_2109_04667.sum_active_eq_of_isVSplitStep`
- `Papers.arxiv_2109_04667.weightDist_eq_of_isVSplitStep`
- `Papers.arxiv_2109_04667.totalMass_eq_of_isVSplitStep`
- `Papers.arxiv_2109_04667.totalMass_eq_of_isWSplitStep`
- `Papers.arxiv_2109_04667.weightDist_step_balance`
- `Papers.arxiv_2109_04667.totalMass_eq_of_isSchemeStep`
- `Papers.arxiv_2109_04667.totalMass_eq_of_isVSIStep`
- `Papers.arxiv_2109_04667.totalMass_eq_of_isVFIStep`
- `Papers.arxiv_2109_04667.totalMass_seq_eq`
- `Papers.arxiv_2109_04667.weightedTotalMass_eq_of_isSchemeStep`

## Source correspondence

From `arXiv:2109.04667v2` (`update_2022Apr21.tex`):
- Section 3.1, Theorem 1, eqs. (3.1)–(3.2): `sum_active_eq_of_isVSplitStep`,
  `weightDist_eq_of_isVSplitStep`, `totalMass_eq_of_isSchemeStep`, `totalMass_eq_of_isVSIStep`,
  `totalMass_eq_of_isVFIStep`.
- Section 3.4, discrete counterpart of eq. (3.10): `weightDist_step_balance`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Finset

section Conservation

variable {nv nw : ℕ}

/-- Columnwise active-cell mass conservation across the implicit $v$-step:
$\sum_{i=0}^{n_v-1} p_{i,j}^{\mathrm{next}} = \sum_{i=0}^{n_v-1} p_{i,j}^*$. -/
theorem sum_active_eq_of_isVSplitStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {M : Fin (nw + 1) → Fin nv → ℝ}
    {pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hv : IsVSplitStep g c r M pStar pNext) (j : Fin (nw + 1)) :
    ∑ i : Fin nv, pNext i.castSucc j = ∑ i : Fin nv, pStar i.castSucc j := by
  have hsum :
      ∑ i : Fin nv, (pNext i.castSucc j - pStar i.castSucc j) / g.dt =
        ∑ i : Fin nv,
          (1 / c.eps) *
            ((vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j) i.succ -
              vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
                i.castSucc) / g.dv) :=
    Finset.sum_congr rfl fun i _ ↦ hv.2 i j
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_mul, sum_vFlux_diff_eq_zero, zero_mul, mul_zero, mul_eq_zero] at hsum
  have hinv : g.dt⁻¹ ≠ 0 := inv_ne_zero hdt
  exact sub_eq_zero.mp (hsum.resolve_right hinv)

/-- Invariance of the discrete synaptic weight marginal $H_j$ across an implicit $v$-step. -/
theorem weightDist_eq_of_isVSplitStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {M : Fin (nw + 1) → Fin nv → ℝ}
    {pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hv : IsVSplitStep g c r M pStar pNext) (j : Fin (nw + 1)) :
    weightDist g pNext j = weightDist g pStar j := by
  rw [weightDist_def, weightDist_def, sum_active_eq_of_isVSplitStep hdt hv j]

/-- Total discrete mass invariance across an implicit $v$-step whenever the input density
$p^*$ also satisfies the right boundary condition $p^*_{n_v, j} = 0$. -/
theorem totalMass_eq_of_isVSplitStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {M : Fin (nw + 1) → Fin nv → ℝ}
    {pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hv : IsVSplitStep g c r M pStar pNext)
    (hbcStar : ∀ j : Fin (nw + 1), pStar (Fin.last nv) j = 0) :
    totalMass pNext = totalMass pStar := by
  rw [totalMass_eq_active hv.1, totalMass_eq_active hbcStar, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_active_eq_of_isVSplitStep hdt hv j

/-- Total discrete mass invariance across the explicit $w$-step `IsWSplitStep`. -/
theorem totalMass_eq_of_isWSplitStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {p pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hw : IsWSplitStep g c p pStar) (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0) :
    totalMass pStar = totalMass p := by
  rw [totalMass_eq_active hw.1, totalMass_eq_active hbc]
  have hsum :
      ∑ i : Fin nv, ∑ j : Fin (nw + 1),
          ((pStar i.castSucc j - p i.castSucc j) / g.dt +
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw) =
        0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hw.2 i j
  simp_rw [Finset.sum_add_distrib, div_eq_mul_inv] at hsum
  have hflux :
      ∑ i : Fin nv, ∑ j : Fin (nw + 1),
          (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) *
            g.dw⁻¹ =
        0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    simp_rw [schemeGodunovWFlux_def]
    rw [sum_godunovWFlux_diff_eq_zero, zero_mul]
  rw [hflux, add_zero] at hsum
  simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, mul_eq_zero] at hsum
  have hinv : g.dt⁻¹ ≠ 0 := inv_ne_zero hdt
  exact sub_eq_zero.mp (hsum.resolve_right hinv)

/-- Discrete balance equation for the marginal synaptic weight distribution $H_j$ across a
combined scheme step `IsSchemeStep`. -/
theorem weightDist_step_balance [NeZero nv] (g : Grid nv nw)
    {c : NnlifCoeffs} {r : Fin nv} {M : Fin (nw + 1) → Fin nv → ℝ}
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hscheme : IsSchemeStep g c r M p pNext) (j : Fin (nw + 1)) :
    (weightDist g pNext j - weightDist g p j) / g.dt +
        (g.dv * ∑ i : Fin nv,
          (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) / g.dw =
      0 := by
  have hcol :
      ∑ i : Fin nv,
          ((pNext i.castSucc j - p i.castSucc j) / g.dt +
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw) =
        ∑ i : Fin nv,
          (1 / c.eps) *
            ((vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j) i.succ -
              vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
                i.castSucc) / g.dv) :=
    Finset.sum_congr rfl fun i _ ↦ hscheme.2 i j
  rw [Finset.sum_add_distrib] at hcol
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul] at hcol
  rw [← Finset.mul_sum, ← Finset.sum_mul, sum_vFlux_diff_eq_zero, zero_mul, mul_zero] at hcol
  rw [Finset.sum_sub_distrib] at hcol
  have hmul :
      g.dv *
          ((∑ i : Fin nv, pNext i.castSucc j - ∑ i : Fin nv, p i.castSucc j) * g.dt⁻¹ +
            (∑ i : Fin nv,
              (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) *
              g.dw⁻¹) =
        0 := by
    rw [hcol, mul_zero]
  rw [weightDist_def, weightDist_def]
  simp only [div_eq_mul_inv]
  linarith [hmul]

/-- **Total discrete mass conservation**: any single step `IsSchemeStep` of the finite-volume
scheme preserves total discrete grid mass `totalMass`. -/
theorem totalMass_eq_of_isSchemeStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {M : Fin (nw + 1) → Fin nv → ℝ}
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hscheme : IsSchemeStep g c r M p pNext) :
    totalMass pNext = totalMass p := by
  obtain ⟨pStar, hw, hv⟩ :=
    (isSchemeStep_iff_exists_split hdt c r M (fun j ↦ (hscheme.1 j).1)).mp hscheme
  have hbcStar : ∀ j : Fin (nw + 1), pStar (Fin.last nv) j = 0 := hw.1
  exact (totalMass_eq_of_isVSplitStep hdt hv hbcStar).trans
    (totalMass_eq_of_isWSplitStep hdt hw fun j ↦ (hscheme.1 j).1)

/-- Total discrete mass conservation for the $v$-wise semi-implicit ($v$-SI) scheme. -/
theorem totalMass_eq_of_isVSIStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hsi : IsVSIStep g c r p pNext) :
    totalMass pNext = totalMass p := by
  rw [isVSIStep_iff] at hsi
  exact totalMass_eq_of_isSchemeStep hdt hsi

/-- Total discrete mass conservation for the $v$-wise fully-implicit ($v$-FI) scheme. -/
theorem totalMass_eq_of_isVFIStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hfi : IsVFIStep g c r p pNext) :
    totalMass pNext = totalMass p := by
  rw [isVFIStep_iff] at hfi
  exact totalMass_eq_of_isSchemeStep hdt hfi

/-- Total discrete mass is conserved along any multi-step trajectory satisfying `IsSchemeStep`. -/
theorem totalMass_seq_eq [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {M : ℕ → Fin (nw + 1) → Fin nv → ℝ}
    {p : ℕ → Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hseq : ∀ m : ℕ, IsSchemeStep g c r (M m) (p m) (p (m + 1))) (m : ℕ) :
    totalMass (p m) = totalMass (p 0) := by
  induction m with
  | zero => rfl
  | succ m ih => exact (totalMass_eq_of_isSchemeStep hdt (hseq m)).trans ih

/-- Conservation of total discrete quadrature mass $\Delta w \sum_{j=0}^{n_w} H_j$ across a
scheme step `IsSchemeStep`. -/
theorem weightedTotalMass_eq_of_isSchemeStep [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} {r : Fin nv} {M : Fin (nw + 1) → Fin nv → ℝ}
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hscheme : IsSchemeStep g c r M p pNext) :
    g.dw * ∑ j : Fin (nw + 1), weightDist g pNext j =
      g.dw * ∑ j : Fin (nw + 1), weightDist g p j := by
  have hsum :
      ∑ j : Fin (nw + 1), weightDist g pNext j = ∑ j : Fin (nw + 1), weightDist g p j := by
    simp_rw [weightDist_def, ← Finset.mul_sum]
    have hmass := totalMass_eq_of_isSchemeStep hdt hscheme
    rw [totalMass_eq_active (fun j ↦ (hscheme.1 j).2),
      totalMass_eq_active (fun j ↦ (hscheme.1 j).1)] at hmass
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [hmass]
  rw [hsum]

end Conservation

end Papers.arxiv_2109_04667
