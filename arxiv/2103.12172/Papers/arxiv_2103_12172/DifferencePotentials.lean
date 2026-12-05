module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.GridPotentialDefs

/-!
# Ryaben'kii Difference Potentials, Calderon Projections, and Discrete BEP Equivalence

This module develops the complete algebraic and discrete PDE theory of Ryaben'kii difference
potentials $P_{\mathbb{N}^+}$, discrete Calderon boundary projections $P_\gamma$, the discrete
generalized Green's formula, and the Boundary Equation with Projection (BEP) equivalence for the
fourth-order compact Helmholtz scheme of North, Tsynkov, and Turkel (`arXiv:2103.12172v1`) under
standard Lean axioms:

1. **Collar separation and concrete grid-set geometry (``)**:
   collar certification `isCollaredGridSet_rectSubdomainGridSets` and nonemptiness of
   $\mathbb{M}^+$ and $\gamma$ for rectangular subdomains, exact rectangular identification and
   collar/nonemptiness proofs for `paperBaseGridSets (11 / 10) N` (`N ≥ 44` and `N ≥ 64`) as well
   as general auxiliary half-widths `1 < L`, and outer-boundary vanishing bounds showing that every
   grid function supported on $\mathbb{N}^+$ (in particular `zeroExtGamma G.gamma ξ`) automatically
   satisfies `SatisfiesDiscreteAPBounds`.
2. **Nine-point stencil locality and interior/exterior partition identities**:
   `compactHelmholtzLHS_congr_stencil`, complementary interior source splitting
   `truncInt_add_compl`, and exact `3 × 3` stencil evaluations of `truncNplus G u` across
   $\mathbb{M}^+$ and $\mathbb{M}^-$ via $\mathbb{N}^+ \cap \mathbb{N}^- = \gamma$.
3. **Algebraic and PDE properties of $P_{\mathbb{N}^+}$ and $P_\gamma$
   (``, ``)**:
   homogeneous discrete Helmholtz satisfaction $\mathcal{L}^{(h)}(P_{\mathbb{N}^+} \xi_\gamma) = 0$
   on $\mathbb{M}^+$, exterior source representation via $\mathbb{M}^-$, potential invariance
   $P_{\mathbb{N}^+}(P_\gamma \xi_\gamma) = P_{\mathbb{N}^+} \xi_\gamma$ on $\mathbb{N}^+$, and
   exact idempotence $P_\gamma^2 = P_\gamma$ on collared grid sets.
4. **Discrete generalized Green's formula, error decomposition, and BEP equivalence
   (``, ``, ``,
   ``)**:
   exact representation of any grid function on $\mathbb{N}^+$, the algebraic difference-potential
   error identity, two-sided equivalence between the truncated BEP
   $P_\gamma \xi_\gamma + \mathrm{Tr}^{(h)} \mathcal{G}^{(h)}(g|_{\mathbb{M}^+}) = \xi_\gamma$ and
   existence of an interior compact Helmholtz solution with trace $\xi_\gamma$, unique interior
   reconstruction on $\mathbb{N}^+$, and specializations to $g = \mathcal{B}^{(h)} f$ and $g = 0$.
5. **Untruncated BEP disproof (`untruncated_bep_counterexample`)**:
   standing-assumption-compliant counterexample on any collared rectangular subdomain (and
   concretely on `paperBaseGridSets (11 / 10) 64` at $k = 13$) exhibiting an exterior source
   $g$ with $g|_{\mathbb{M}^+} = 0$ for which $u = 0$ ($\xi_\gamma = 0$) solves the interior
   scheme, yet $P_\gamma 0 + \mathrm{Tr}^{(h)} \mathcal{G}^{(h)} g \neq 0$.

## Main declarations

* `Papers.arxiv_2103_12172.isCollaredGridSet_rectSubdomainGridSets`,
  `Papers.arxiv_2103_12172.isCollaredGridSet_paperBaseGridSets_of_one_lt`,
  `Papers.arxiv_2103_12172.paperBaseGridSets_eq_rectSubdomainGridSets`,
  `Papers.arxiv_2103_12172.isCollaredGridSet_paperBaseGridSets`,
  `Papers.arxiv_2103_12172.paperBaseGridSets_Mplus_nonempty`,
  `Papers.arxiv_2103_12172.paperBaseGridSets_gamma_nonempty`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet.nplus_bounds`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet.satisfiesDiscreteAPBounds_of_vanish_outside_Nplus`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet.satisfiesDiscreteAPBounds_zeroExtGamma`.
* `Papers.arxiv_2103_12172.compactHelmholtzLHS_congr_stencil`,
  `Papers.arxiv_2103_12172.truncInt_add_compl`,
  `Papers.arxiv_2103_12172.truncNplus`,
  `Papers.arxiv_2103_12172.compactHelmholtzLHS_truncNplus_of_mem_Mplus`,
  `Papers.arxiv_2103_12172.compactHelmholtzLHS_truncNplus_of_mem_Mminus`.
* `Papers.arxiv_2103_12172.compactHelmholtzLHS_diffPotential_eq_zero`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet.diffPotential_eq_auxGreenOp_Mminus`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet.diffPotential_calderonProj_eq_on_Nplus`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet.calderonProj_idem`.
* `Papers.arxiv_2103_12172.discrete_greens_formula`,
  `Papers.arxiv_2103_12172.diffPotential_sub_eq_error_decomp`,
  `Papers.arxiv_2103_12172.discrete_bep_iff`,
  `Papers.arxiv_2103_12172.eq_diffPotential_add_auxGreenOp_of_sol`,
  `Papers.arxiv_2103_12172.discrete_bep_compactHelmholtzRHS_iff`,
  `Papers.arxiv_2103_12172.discrete_bep_homo_iff`.
* `Papers.arxiv_2103_12172.untruncated_bep_counterexample`,
  `Papers.arxiv_2103_12172.untruncated_bep_counterexample_paperBaseGridSets_64`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * `` (lines 502--574): ``,
    ``, ``, ``,
    ``, ``.

## Formalization Notes

* In `arXiv:2103.12172v1`, `` (line 555) and ``
  (line 560) write $\mathcal{G}^{(h)} g$ without truncating $g$ to $\mathbb{M}^+$, whereas
  `` (line 545) truncates $\mathcal{L}^{(h)} w$ to $\mathbb{M}^+$. Theorem
  `discrete_bep_iff` proves exact equivalence for the truncated operator `truncInt G.Mplus g`, while
  `untruncated_bep_counterexample` and `untruncated_bep_counterexample_paperBaseGridSets_64` prove
  that the verbatim untruncated equation fails whenever $g$ has nonzero support on the exterior
  grid $\mathbb{M}^-$.
-/

public section

namespace Papers.arxiv_2103_12172

/-! ### 1. Collar Separation and Concrete Grid-Set Geometry -/

/-- Every discrete boundary node in `G.gamma` belongs to `G.Nplus`. -/
theorem SubdomainGridSets.gamma_subset_Nplus {M N : ℕ} (G : SubdomainGridSets M N) :
    G.gamma ⊆ G.Nplus := by
  intro q hq
  exact (G.mem_gamma q).mp hq |>.1

/-- Every discrete boundary node in `G.gamma` belongs to `G.Nminus`. -/
theorem SubdomainGridSets.gamma_subset_Nminus {M N : ℕ} (G : SubdomainGridSets M N) :
    G.gamma ⊆ G.Nminus := by
  intro q hq
  exact (G.mem_gamma q).mp hq |>.2

/-- Every `3 × 3` stencil neighbor of an interior node `p ∈ G.Mplus` lies in `G.Nplus`. -/
theorem SubdomainGridSets.mem_Nplus_of_mem_Mplus {M N : ℕ} (G : SubdomainGridSets M N)
    {p : Fin M × Fin N} (hp : p ∈ G.Mplus) {q : Fin (M + 2) × Fin (N + 2)}
    (hq : inStencil3x3 p q) : q ∈ G.Nplus :=
  (G.mem_Nplus q).mpr ⟨p, hp, hq⟩

/-- Every `3 × 3` stencil neighbor of an exterior node `p ∈ G.Mminus` lies in `G.Nminus`. -/
theorem SubdomainGridSets.mem_Nminus_of_mem_Mminus {M N : ℕ} (G : SubdomainGridSets M N)
    {p : Fin M × Fin N} (hp : p ∈ G.Mminus) {q : Fin (M + 2) × Fin (N + 2)}
    (hq : inStencil3x3 p q) : q ∈ G.Nminus :=
  (G.mem_Nminus q).mpr ⟨p, hp, hq⟩

/-- Disjointness of the interior/exterior partition `G.Mplus` and `G.Mminus`. -/
theorem SubdomainGridSets.disjoint_Mplus_Mminus {M N : ℕ} (G : SubdomainGridSets M N) :
    Disjoint G.Mplus G.Mminus := by
  rw [Finset.disjoint_left]
  intro p hpP hpM
  exact (G.mem_Mminus p).mp hpM hpP

/-- Exhaustiveness `G.Mplus ∪ G.Mminus = Finset.univ` on `Fin M × Fin N`. -/
@[simp]
theorem SubdomainGridSets.Mplus_union_Mminus {M N : ℕ} (G : SubdomainGridSets M N) :
    G.Mplus ∪ G.Mminus = Finset.univ := by
  ext p
  simp only [Finset.mem_union, G.mem_Mminus, Finset.mem_univ, iff_true]
  exact em (p ∈ G.Mplus)

/-- Rectangular interior grid sets `rectSubdomainGridSets M N mLo mHi nLo nHi` satisfy
`IsCollaredGridSet` whenever `2 ≤ mLo`, `mHi + 3 ≤ M`, `1 ≤ nLo`, and `nHi + 2 ≤ N`. -/
theorem isCollaredGridSet_rectSubdomainGridSets {M N mLo mHi nLo nHi : ℕ}
    (hmLo : 2 ≤ mLo) (hmHi : mHi + 3 ≤ M) (hnLo : 1 ≤ nLo) (hnHi : nHi + 2 ≤ N) :
    IsCollaredGridSet (rectSubdomainGridSets M N mLo mHi nLo nHi) := by
  rw [isCollaredGridSet_iff]
  intro p hp
  rw [mem_rectSubdomainGridSets_Mplus] at hp
  omega

/-- Nonemptiness of `(rectSubdomainGridSets M N mLo mHi nLo nHi).Mplus` whenever `mLo ≤ mHi < M`
and `nLo ≤ nHi < N`. -/
theorem rectSubdomainGridSets_Mplus_nonempty {M N mLo mHi nLo nHi : ℕ}
    (hm : mLo ≤ mHi) (hmM : mHi < M) (hn : nLo ≤ nHi) (hnN : nHi < N) :
    (rectSubdomainGridSets M N mLo mHi nLo nHi).Mplus.Nonempty := by
  refine ⟨(⟨mLo, by omega⟩, ⟨nLo, by omega⟩), ?_⟩
  rw [mem_rectSubdomainGridSets_Mplus]
  exact ⟨le_rfl, hm, le_rfl, hn⟩

/-- On any collared nonempty rectangular interior box `[mLo, mHi] × [nLo, nHi]`, both adjacent
left-edge grid nodes `(mLo, nLo + 1)` and `(mLo + 1, nLo + 1)` belong to the discrete boundary
`gamma = Nplus ∩ Nminus`. -/
theorem rectSubdomainGridSets_adj_mem_gamma {M N mLo mHi nLo nHi : ℕ}
    (hmLo : 2 ≤ mLo) (hm : mLo ≤ mHi) (hmHi : mHi + 3 ≤ M)
    (_hnLo : 1 ≤ nLo) (hn : nLo ≤ nHi) (hnHi : nHi + 2 ≤ N) :
    let G := rectSubdomainGridSets M N mLo mHi nLo nHi
    let n₀ : Fin N := ⟨nLo, by omega⟩
    (⟨mLo, by omega⟩, n₀.succ.castSucc) ∈ G.gamma ∧
      (⟨mLo + 1, by omega⟩, n₀.succ.castSucc) ∈ G.gamma := by
  intro G n₀
  let pIn : Fin M × Fin N := (⟨mLo, by omega⟩, n₀)
  let pOut : Fin M × Fin N := (⟨mLo - 1, by omega⟩, n₀)
  have hpIn : pIn ∈ G.Mplus := by
    rw [mem_rectSubdomainGridSets_Mplus]
    exact ⟨le_rfl, hm, le_rfl, hn⟩
  have hpOut : pOut ∈ G.Mminus := by
    rw [G.mem_Mminus, mem_rectSubdomainGridSets_Mplus]
    dsimp only [pOut]
    omega
  constructor
  · rw [G.mem_gamma]
    refine ⟨G.mem_Nplus_of_mem_Mplus hpIn ?_, G.mem_Nminus_of_mem_Mminus hpOut ?_⟩
    · rw [inStencil3x3_iff]; simp only [Fin.val_castSucc, Fin.val_succ, pIn, n₀]; omega
    · rw [inStencil3x3_iff]; simp only [Fin.val_castSucc, Fin.val_succ, pOut, n₀]; omega
  · rw [G.mem_gamma]
    refine ⟨G.mem_Nplus_of_mem_Mplus hpIn ?_, G.mem_Nminus_of_mem_Mminus hpOut ?_⟩
    · rw [inStencil3x3_iff]; simp only [Fin.val_castSucc, Fin.val_succ, pIn, n₀]; omega
    · rw [inStencil3x3_iff]; simp only [Fin.val_castSucc, Fin.val_succ, pOut, n₀]; omega

/-- Nonemptiness of `(rectSubdomainGridSets M N mLo mHi nLo nHi).gamma` on any collared nonempty
rectangular box. -/
theorem rectSubdomainGridSets_gamma_nonempty {M N mLo mHi nLo nHi : ℕ}
    (hmLo : 2 ≤ mLo) (hm : mLo ≤ mHi) (hmHi : mHi + 3 ≤ M)
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ nHi) (hnHi : nHi + 2 ≤ N) :
    (rectSubdomainGridSets M N mLo mHi nLo nHi).gamma.Nonempty := by
  obtain ⟨hL, _⟩ := rectSubdomainGridSets_adj_mem_gamma hmLo hm hmHi hnLo hn hnHi
  exact ⟨_, hL⟩

/-- General collar certification for `paperBaseGridSets L N` whenever `1 < L` and the grid step
`h = 2 * L / (N + 1)` satisfies `2 * h ≤ L - 1` (equivalently `4 * L ≤ (L - 1) * (N + 1)`). -/
theorem isCollaredGridSet_paperBaseGridSets_of_one_lt {L : ℝ} (hL : 1 < L) {N : ℕ}
    (hN : 4 * L ≤ (L - 1) * ((N : ℝ) + 1)) :
    IsCollaredGridSet (paperBaseGridSets L N) := by
  rw [isCollaredGridSet_iff]
  intro p hp
  rw [mem_paperBaseGridSets_Mplus, baseSquare_def, mem_openRect, gridPoint2D_zero,
    gridPoint2D_one] at hp
  rcases hp with ⟨hxLo, hxHi, hyLo, hyHi⟩
  have hL_pos : 0 < L := by linarith
  have hden_pos : 0 < (N : ℝ) + 1 := by positivity
  let h : ℝ := 2 * L / ((N : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (by linarith) hden_pos
  have h2h : 2 * h ≤ L - 1 := by
    dsimp only [h]
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    linarith
  have hNh : ((N : ℝ) + 1) * h = 2 * L := mul_div_cancel₀ (2 * L) hden_pos.ne'
  change -1 < -L + ↑((p.1.1 : ℤ) + 1) * h at hxLo
  change -L + ↑((p.1.1 : ℤ) + 1) * h < 1 at hxHi
  change -1 < -L + ↑((p.2.1 : ℤ) + 1) * h at hyLo
  change -L + ↑((p.2.1 : ℤ) + 1) * h < 1 at hyHi
  push_cast at hxLo hxHi hyLo hyHi
  have hm_lo_r : 2 < (p.1.1 : ℝ) + 1 := by
    have : 2 * h < ((p.1.1 : ℝ) + 1) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have hm_hi_r : 2 < (N : ℝ) - (p.1.1 : ℝ) := by
    have : 2 * h < ((N : ℝ) - (p.1.1 : ℝ)) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have hn_lo_r : 2 < (p.2.1 : ℝ) + 1 := by
    have : 2 * h < ((p.2.1 : ℝ) + 1) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have hn_hi_r : 2 < (N : ℝ) - (p.2.1 : ℝ) := by
    have : 2 * h < ((N : ℝ) - (p.2.1 : ℝ)) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have hm_lo : 2 < p.1.1 + 1 := by exact_mod_cast hm_lo_r
  have hm_hi : p.1.1 + 2 < N := by
    have : (p.1.1 : ℝ) + 2 < (N : ℝ) := by linarith
    exact_mod_cast this
  have hn_lo : 2 < p.2.1 + 1 := by exact_mod_cast hn_lo_r
  have hn_hi : p.2.1 + 2 < N := by
    have : (p.2.1 : ℝ) + 2 < (N : ℝ) := by linarith
    exact_mod_cast this
  omega

private lemma paperBaseGridSets_coord_iff {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (-1 < -(11 / 10 : ℝ) + ((k : ℝ) + 1) * (2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)) ∧
      -(11 / 10 : ℝ) + ((k : ℝ) + 1) * (2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)) < 1) ↔
      (N + 1) / 22 ≤ k ∧ k ≤ (21 * (N + 1) - 1) / 22 - 1 := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlo : -1 < -(11 / 10 : ℝ) + ((k : ℝ) + 1) * (2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)) ↔
      (N + 1) / 22 ≤ k := by
    have h1 : -1 < -(11 / 10 : ℝ) + ((k : ℝ) + 1) * (2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)) ↔
        (1 / 10 : ℝ) < (((k : ℝ) + 1) * (22 / 10 : ℝ)) / ((N : ℝ) + 1) := by
      rw [← mul_div_assoc]
      constructor <;> intro h <;> linarith
    rw [h1, lt_div_iff₀ hden]
    have h2 : (1 / 10 : ℝ) * ((N : ℝ) + 1) < ((k : ℝ) + 1) * (22 / 10 : ℝ) ↔
        ((N + 1 : ℕ) : ℝ) < ((22 * (k + 1) : ℕ) : ℝ) := by
      push_cast
      constructor <;> intro h <;> linarith
    rw [h2, Nat.cast_lt]
    omega
  have hhi : -(11 / 10 : ℝ) + ((k : ℝ) + 1) * (2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)) < 1 ↔
      k ≤ (21 * (N + 1) - 1) / 22 - 1 := by
    have h1 : -(11 / 10 : ℝ) + ((k : ℝ) + 1) * (2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)) < 1 ↔
        (((k : ℝ) + 1) * (22 / 10 : ℝ)) / ((N : ℝ) + 1) < (21 / 10 : ℝ) := by
      rw [← mul_div_assoc]
      constructor <;> intro h <;> linarith
    rw [h1, div_lt_iff₀ hden]
    have h2 : ((k : ℝ) + 1) * (22 / 10 : ℝ) < (21 / 10 : ℝ) * ((N : ℝ) + 1) ↔
        ((22 * (k + 1) : ℕ) : ℝ) < ((21 * (N + 1) : ℕ) : ℝ) := by
      push_cast
      constructor <;> intro h <;> linarith
    rw [h2, Nat.cast_lt]
    omega
  rw [hlo, hhi]

/-- Exact rectangular box characterization of `paperBaseGridSets (11 / 10) N` on $(-1.1, 1.1)^2$
for every `N ≥ 2`. -/
theorem paperBaseGridSets_eq_rectSubdomainGridSets {N : ℕ} (hN : 2 ≤ N) :
    paperBaseGridSets (11 / 10) N =
      rectSubdomainGridSets N N ((N + 1) / 22) ((21 * (N + 1) - 1) / 22 - 1)
        ((N + 1) / 22) ((21 * (N + 1) - 1) / 22 - 1) := by
  ext p
  rw [mem_paperBaseGridSets_Mplus, mem_rectSubdomainGridSets_Mplus, baseSquare_def, mem_openRect,
    gridPoint2D_zero, gridPoint2D_one]
  push_cast
  have hx := paperBaseGridSets_coord_iff hN p.1.1
  have hy := paperBaseGridSets_coord_iff hN p.2.1
  tauto

/-- Collar certification for `paperBaseGridSets (11 / 10) N` for all `N ≥ 44` (where
`h = 2.2 / (N + 1) ≤ 2.2 / 45 < 0.05`, giving at least a two-grid-cell collar on all four sides). -/
theorem isCollaredGridSet_paperBaseGridSets_of_ge_44 {N : ℕ} (hN : 44 ≤ N) :
    IsCollaredGridSet (paperBaseGridSets (11 / 10) N) := by
  rw [paperBaseGridSets_eq_rectSubdomainGridSets (by omega)]
  exact isCollaredGridSet_rectSubdomainGridSets (by omega) (by omega) (by omega) (by omega)

/-- Collar certification for the paper's standard auxiliary grid `paperBaseGridSets (11 / 10) N`
for all `N ≥ 64`. -/
theorem isCollaredGridSet_paperBaseGridSets {N : ℕ} (hN : 64 ≤ N) :
    IsCollaredGridSet (paperBaseGridSets (11 / 10) N) :=
  isCollaredGridSet_paperBaseGridSets_of_ge_44 (by omega)

/-- Nonemptiness of `(paperBaseGridSets (11 / 10) N).Mplus` for all `N ≥ 44`. -/
theorem paperBaseGridSets_Mplus_nonempty_of_ge_44 {N : ℕ} (hN : 44 ≤ N) :
    (paperBaseGridSets (11 / 10) N).Mplus.Nonempty := by
  rw [paperBaseGridSets_eq_rectSubdomainGridSets (by omega)]
  exact rectSubdomainGridSets_Mplus_nonempty (by omega) (by omega) (by omega) (by omega)

/-- Nonemptiness of `(paperBaseGridSets (11 / 10) N).Mplus` for all `N ≥ 64`. -/
theorem paperBaseGridSets_Mplus_nonempty {N : ℕ} (hN : 64 ≤ N) :
    (paperBaseGridSets (11 / 10) N).Mplus.Nonempty :=
  paperBaseGridSets_Mplus_nonempty_of_ge_44 (by omega)

/-- Nonemptiness of `(paperBaseGridSets (11 / 10) N).gamma` for all `N ≥ 44`. -/
theorem paperBaseGridSets_gamma_nonempty_of_ge_44 {N : ℕ} (hN : 44 ≤ N) :
    (paperBaseGridSets (11 / 10) N).gamma.Nonempty := by
  rw [paperBaseGridSets_eq_rectSubdomainGridSets (by omega)]
  exact rectSubdomainGridSets_gamma_nonempty
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Nonemptiness of `(paperBaseGridSets (11 / 10) N).gamma` for all `N ≥ 64`. -/
theorem paperBaseGridSets_gamma_nonempty {N : ℕ} (hN : 64 ≤ N) :
    (paperBaseGridSets (11 / 10) N).gamma.Nonempty :=
  paperBaseGridSets_gamma_nonempty_of_ge_44 (by omega)

/-- Every node `q ∈ G.Nplus` of a collared grid set `IsCollaredGridSet G` stays strictly away from
the two outer vertical boundary columns (`2 ≤ q.1.1` and `q.1.1 + 1 ≤ M`) and top/bottom Dirichlet
rows (`1 ≤ q.2.1` and `q.2.1 ≤ N`). -/
theorem IsCollaredGridSet.nplus_bounds {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    2 ≤ q.1.1 ∧ q.1.1 + 1 ≤ M ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ N := by
  obtain ⟨p, hp, hsten⟩ := (G.mem_Nplus q).mp hq
  have hcol := (isCollaredGridSet_iff G).mp hG p hp
  rw [inStencil3x3_iff] at hsten
  omega

/-- On any collared grid set `IsCollaredGridSet G`, every grid function `u` vanishing outside
`G.Nplus` automatically satisfies the homogeneous discrete auxiliary problem boundary conditions
`SatisfiesDiscreteAPBounds h k u`. -/
theorem IsCollaredGridSet.satisfiesDiscreteAPBounds_of_vanish_outside_Nplus {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h : ℝ) (k : ℂ)
    {u : Fin (M + 2) × Fin (N + 2) → ℂ} (hu : ∀ q, q ∉ G.Nplus → u q = 0) :
    SatisfiesDiscreteAPBounds h k u := by
  refine satisfiesDiscreteAPBounds_of_vanish_outer h k (fun m n hm ↦ ?_) (fun m n hn ↦ ?_)
  · refine hu (m, n) fun hmem ↦ ?_
    have hb := hG.nplus_bounds hmem
    dsimp only at hb
    omega
  · refine hu (m, n) fun hmem ↦ ?_
    have hb := hG.nplus_bounds hmem
    dsimp only at hb
    rcases hn with rfl | rfl
    · simp only [Fin.val_zero] at hb; omega
    · simp only [Fin.val_last] at hb; omega

/-- On any collared grid set `IsCollaredGridSet G`, the zero-extended boundary density
`zeroExtGamma G.gamma ξ` satisfies `SatisfiesDiscreteAPBounds h k (zeroExtGamma G.gamma ξ)`. -/
theorem IsCollaredGridSet.satisfiesDiscreteAPBounds_zeroExtGamma {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h : ℝ) (k : ℂ)
    (ξ : ↥G.gamma → ℂ) :
    SatisfiesDiscreteAPBounds h k (zeroExtGamma G.gamma ξ) := by
  refine hG.satisfiesDiscreteAPBounds_of_vanish_outside_Nplus h k fun q hq ↦ ?_
  exact zeroExtGamma_of_notMem G.gamma ξ fun hγ ↦ hq (G.gamma_subset_Nplus hγ)

/-! ### 2. Nine-Point Stencil Locality and Partition Identities -/

private lemma inStencil3x3_neighbors {M N : ℕ} (p : Fin M × Fin N) :
    inStencil3x3 p (p.1.succ.succ, p.2.succ.castSucc) ∧
      inStencil3x3 p (p.1.castSucc.castSucc, p.2.succ.castSucc) ∧
      inStencil3x3 p (p.1.succ.castSucc, p.2.succ.succ) ∧
      inStencil3x3 p (p.1.succ.castSucc, p.2.castSucc.castSucc) ∧
      inStencil3x3 p (p.1.succ.castSucc, p.2.succ.castSucc) ∧
      inStencil3x3 p (p.1.succ.succ, p.2.succ.succ) ∧
      inStencil3x3 p (p.1.castSucc.castSucc, p.2.succ.succ) ∧
      inStencil3x3 p (p.1.succ.succ, p.2.castSucc.castSucc) ∧
      inStencil3x3 p (p.1.castSucc.castSucc, p.2.castSucc.castSucc) := by
  simp only [inStencil3x3_iff, Fin.val_succ, Fin.val_castSucc]
  omega

/-- **Nine-Point Stencil Locality**: `compactHelmholtzLHS h k u p` depends exclusively on the
values of `u` at the nine grid nodes `q` satisfying `inStencil3x3 p q`. -/
theorem compactHelmholtzLHS_congr_stencil {M N : ℕ} (h : ℝ) (k : ℂ)
    {u v : Fin (M + 2) × Fin (N + 2) → ℂ} {p : Fin M × Fin N}
    (huv : ∀ q, inStencil3x3 p q → u q = v q) :
    compactHelmholtzLHS h k u p = compactHelmholtzLHS h k v p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := inStencil3x3_neighbors p
  rw [compactHelmholtzLHS_def, compactHelmholtzLHS_def,
    huv _ h1, huv _ h2, huv _ h3, huv _ h4, huv _ h5,
    huv _ h6, huv _ h7, huv _ h8, huv _ h9]

/-- Pointwise congruence for interior source truncation `truncInt S`. -/
theorem truncInt_congr {M N : ℕ} (S : Finset (Fin M × Fin N))
    {f g : Fin M × Fin N → ℂ} (hfg : ∀ p ∈ S, f p = g p) :
    truncInt S f = truncInt S g := by
  ext p
  by_cases hp : p ∈ S
  · rw [truncInt_of_mem S f hp, truncInt_of_mem S g hp, hfg p hp]
  · rw [truncInt_of_notMem S f hp, truncInt_of_notMem S g hp]

/-- Complementary interior source partition identity `g|_{M^+} + g|_{M^-} = g`. -/
@[simp]
theorem truncInt_add_compl {M N : ℕ} (G : SubdomainGridSets M N) (g : Fin M × Fin N → ℂ) :
    truncInt G.Mplus g + truncInt G.Mminus g = g := by
  ext p
  rw [Pi.add_apply]
  by_cases hp : p ∈ G.Mplus
  · have hp' : p ∉ G.Mminus := fun hm ↦ (G.mem_Mminus p).mp hm hp
    rw [truncInt_of_mem _ _ hp, truncInt_of_notMem _ _ hp', add_zero]
  · have hp' : p ∈ G.Mminus := (G.mem_Mminus p).mpr hp
    rw [truncInt_of_notMem _ _ hp, truncInt_of_mem _ _ hp', zero_add]

/-- Zero-outside-`G.Nplus` truncation `u|_{N^+}` of an auxiliary grid function
`u : Fin (M + 2) × Fin (N + 2) → ℂ`. -/
def truncNplus {M N : ℕ} (G : SubdomainGridSets M N) (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (q : Fin (M + 2) × Fin (N + 2)) : ℂ :=
  if q ∈ G.Nplus then u q else 0

/-- Definitional unfolding of `truncNplus`. -/
theorem truncNplus_def {M N : ℕ} (G : SubdomainGridSets M N)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (q : Fin (M + 2) × Fin (N + 2)) :
    truncNplus G u q = if q ∈ G.Nplus then u q else 0 := by
  rfl

@[simp, grind =]
theorem truncNplus_of_mem {M N : ℕ} (G : SubdomainGridSets M N)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    truncNplus G u q = u q := by
  simp [truncNplus, hq]

@[simp, grind =]
theorem truncNplus_of_notMem {M N : ℕ} (G : SubdomainGridSets M N)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∉ G.Nplus) :
    truncNplus G u q = 0 := by
  simp [truncNplus, hq]

/-- On any collared grid set `G`, `truncNplus G u` satisfies `SatisfiesDiscreteAPBounds`. -/
theorem IsCollaredGridSet.satisfiesDiscreteAPBounds_truncNplus {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    SatisfiesDiscreteAPBounds h k (truncNplus G u) :=
  hG.satisfiesDiscreteAPBounds_of_vanish_outside_Nplus h k fun _ hq ↦ truncNplus_of_notMem G u hq

/-- At every interior subdomain node `p ∈ G.Mplus`, applying `compactHelmholtzLHS` to
`truncNplus G u` agrees with `compactHelmholtzLHS h k u p` because the entire `3 × 3` stencil of `p`
lies inside `G.Nplus`. -/
theorem compactHelmholtzLHS_truncNplus_of_mem_Mplus {M N : ℕ} (G : SubdomainGridSets M N)
    (h : ℝ) (k : ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ) {p : Fin M × Fin N}
    (hp : p ∈ G.Mplus) :
    compactHelmholtzLHS h k (truncNplus G u) p = compactHelmholtzLHS h k u p := by
  refine compactHelmholtzLHS_congr_stencil h k fun q hq ↦ ?_
  exact truncNplus_of_mem G u (G.mem_Nplus_of_mem_Mplus hp hq)

/-- Inline conditional form of `compactHelmholtzLHS_truncNplus_of_mem_Mplus`. -/
theorem compactHelmholtzLHS_ite_Nplus_of_mem_Mplus {M N : ℕ} (G : SubdomainGridSets M N)
    (h : ℝ) (k : ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ) {p : Fin M × Fin N}
    (hp : p ∈ G.Mplus) :
    compactHelmholtzLHS h k (fun q ↦ if q ∈ G.Nplus then u q else 0) p =
      compactHelmholtzLHS h k u p := by
  exact compactHelmholtzLHS_truncNplus_of_mem_Mplus G h k u hp

/-- At every exterior node `p ∈ G.Mminus`, applying `compactHelmholtzLHS` to `truncNplus G u`
agrees with applying `compactHelmholtzLHS` to `zeroExtGamma G.gamma (traceGamma G.gamma u)` because
every `3 × 3` stencil node of `p` lies in `G.Nminus` and `G.Nplus ∩ G.Nminus = G.gamma`. -/
theorem compactHelmholtzLHS_truncNplus_of_mem_Mminus {M N : ℕ} (G : SubdomainGridSets M N)
    (h : ℝ) (k : ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ) {p : Fin M × Fin N}
    (hp : p ∈ G.Mminus) :
    compactHelmholtzLHS h k (truncNplus G u) p =
      compactHelmholtzLHS h k (zeroExtGamma G.gamma (traceGamma G.gamma u)) p := by
  refine compactHelmholtzLHS_congr_stencil h k fun q hq ↦ ?_
  have hqM : q ∈ G.Nminus := G.mem_Nminus_of_mem_Mminus hp hq
  by_cases hqP : q ∈ G.Nplus
  · have hqG : q ∈ G.gamma := (G.mem_gamma q).mpr ⟨hqP, hqM⟩
    rw [truncNplus_of_mem G u hqP, zeroExtGamma_of_mem G.gamma _ hqG, traceGamma_apply]
  · have hqG : q ∉ G.gamma := fun hg ↦ hqP (G.gamma_subset_Nplus hg)
    rw [truncNplus_of_notMem G u hqP, zeroExtGamma_of_notMem G.gamma _ hqG]

/-- Inline conditional form of `compactHelmholtzLHS_truncNplus_of_mem_Mminus`. -/
theorem compactHelmholtzLHS_ite_Nplus_of_mem_Mminus {M N : ℕ} (G : SubdomainGridSets M N)
    (h : ℝ) (k : ℂ) (u : Fin (M + 2) × Fin (N + 2) → ℂ) {p : Fin M × Fin N}
    (hp : p ∈ G.Mminus) :
    compactHelmholtzLHS h k (fun q ↦ if q ∈ G.Nplus then u q else 0) p =
      compactHelmholtzLHS h k (zeroExtGamma G.gamma (traceGamma G.gamma u)) p := by
  exact compactHelmholtzLHS_truncNplus_of_mem_Mminus G h k u hp

/-! ### 3. Algebraic and PDE Properties of `diffPotential` and `calderonProj` -/

/-- **Homogeneous Interior PDE Property**: for any grid-set partition `G` and any boundary density
`ξ : ↥G.gamma → ℂ`, the difference potential `diffPotential G h k hh hk ξ` satisfies the
homogeneous compact Helmholtz equation $\mathcal{L}^{(h)}(P_{\mathbb{N}^+} \xi_\gamma) = 0$ at
every interior node `p ∈ G.Mplus`. -/
theorem compactHelmholtzLHS_diffPotential_eq_zero {M N : ℕ} (G : SubdomainGridSets M N)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) {p : Fin M × Fin N}
    (hp : p ∈ G.Mplus) :
    compactHelmholtzLHS h (k : ℂ) (diffPotential G h k hh hk ξ) p = 0 := by
  rw [diffPotential_def, compactHelmholtzLHS_sub, Pi.sub_apply, compactHelmholtzLHS_auxGreenOp,
    truncInt_of_mem G.Mplus _ hp, sub_self]

/-- Truncating `compactHelmholtzLHS h (k : ℂ) (diffPotential G h k hh hk ξ)` to `G.Mplus` yields
identically `0`. -/
@[simp]
theorem truncInt_Mplus_compactHelmholtzLHS_diffPotential {M N : ℕ} (G : SubdomainGridSets M N)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) (diffPotential G h k hh hk ξ)) = 0 := by
  ext p
  by_cases hp : p ∈ G.Mplus
  · rw [truncInt_of_mem _ _ hp, compactHelmholtzLHS_diffPotential_eq_zero G h k hh hk ξ hp,
      Pi.zero_apply]
  · rw [truncInt_of_notMem _ _ hp, Pi.zero_apply]

/-- On any collared grid set `G`, `diffPotential G h k hh hk ξ` satisfies the homogeneous auxiliary
boundary conditions `SatisfiesDiscreteAPBounds`. -/
theorem IsCollaredGridSet.satisfiesDiscreteAPBounds_diffPotential {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (ξ : ↥G.gamma → ℂ) :
    SatisfiesDiscreteAPBounds h (k : ℂ) (diffPotential G h k hh hk ξ) := by
  rw [diffPotential_def]
  exact (hG.satisfiesDiscreteAPBounds_zeroExtGamma h (k : ℂ) ξ).sub
    (satisfiesDiscreteAPBounds_auxGreenOp M N h k hh hk _)

/-- **Exterior-Source Representation of `diffPotential`**: on any collared grid set `G`,
$P_{\mathbb{N}^+} \xi_\gamma = \mathcal{G}^{(h)}\big((\mathcal{L}^{(h)} w)|_{\mathbb{M}^-}\big)$
where `w = zeroExtGamma G.gamma ξ`. -/
theorem IsCollaredGridSet.diffPotential_eq_auxGreenOp_Mminus {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (ξ : ↥G.gamma → ℂ) :
    diffPotential G h k hh hk ξ =
      auxGreenOp M N h k hh hk
        (truncInt G.Mminus (compactHelmholtzLHS h (k : ℂ) (zeroExtGamma G.gamma ξ))) := by
  let w := zeroExtGamma G.gamma ξ
  have hw_ap : SatisfiesDiscreteAPBounds h (k : ℂ) w :=
    hG.satisfiesDiscreteAPBounds_zeroExtGamma h (k : ℂ) ξ
  have hw_eq : w = auxGreenOp M N h k hh hk (compactHelmholtzLHS h (k : ℂ) w) :=
    (auxGreenOp_compactHelmholtzLHS hh hk hw_ap).symm
  have hw_split : w = auxGreenOp M N h k hh hk
      (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) w) +
        truncInt G.Mminus (compactHelmholtzLHS h (k : ℂ) w)) := by
    rw [truncInt_add_compl]
    exact hw_eq
  calc
    diffPotential G h k hh hk ξ
      = w - auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) w)) := by
        rw [diffPotential_def]
    _ = auxGreenOp M N h k hh hk
          (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) w) +
            truncInt G.Mminus (compactHelmholtzLHS h (k : ℂ) w)) -
        auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) w)) := by
        rw [← hw_split]
    _ = auxGreenOp M N h k hh hk
          (truncInt G.Mminus (compactHelmholtzLHS h (k : ℂ) w)) := by
        rw [map_add, add_sub_cancel_left]

/-- **Global `truncNplus` Green Identity**: on any collared grid set `G`, for every grid function
`u : Fin (M + 2) × Fin (N + 2) → ℂ`, `truncNplus G u` equals the sum of the difference potential of
its boundary trace plus the auxiliary Green potential of its truncated interior residual. -/
theorem IsCollaredGridSet.truncNplus_eq_diffPotential_add_auxGreenOp {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    truncNplus G u =
      diffPotential G h k hh hk (traceGamma G.gamma u) +
        auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u)) := by
  have hu_ap : SatisfiesDiscreteAPBounds h (k : ℂ) (truncNplus G u) :=
    hG.satisfiesDiscreteAPBounds_truncNplus h (k : ℂ) u
  have hu_eq := (auxGreenOp_compactHelmholtzLHS hh hk hu_ap).symm
  have hMplus : truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) (truncNplus G u)) =
      truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u) :=
    truncInt_congr G.Mplus fun p hp ↦
      compactHelmholtzLHS_truncNplus_of_mem_Mplus G h (k : ℂ) u hp
  have hMminus : truncInt G.Mminus (compactHelmholtzLHS h (k : ℂ) (truncNplus G u)) =
      truncInt G.Mminus
        (compactHelmholtzLHS h (k : ℂ) (zeroExtGamma G.gamma (traceGamma G.gamma u))) :=
    truncInt_congr G.Mminus fun p hp ↦
      compactHelmholtzLHS_truncNplus_of_mem_Mminus G h (k : ℂ) u hp
  calc
    truncNplus G u
      = auxGreenOp M N h k hh hk
          (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) (truncNplus G u)) +
            truncInt G.Mminus (compactHelmholtzLHS h (k : ℂ) (truncNplus G u))) := by
        rw [truncInt_add_compl]
        exact hu_eq
    _ = auxGreenOp M N h k hh hk
          (truncInt G.Mminus
            (compactHelmholtzLHS h (k : ℂ) (zeroExtGamma G.gamma (traceGamma G.gamma u)))) +
        auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u)) := by
        rw [hMplus, hMminus, map_add]
        exact add_comm _ _
    _ = diffPotential G h k hh hk (traceGamma G.gamma u) +
        auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u)) := by
        rw [← hG.diffPotential_eq_auxGreenOp_Mminus h k hh hk (traceGamma G.gamma u)]

/-- **Difference Potential Projection Invariance on `G.Nplus`**: on any collared grid set `G`,
replacing `ξ` by `calderonProj G h k hh hk ξ` leaves `diffPotential` unchanged at every node
`q ∈ G.Nplus`. -/
theorem IsCollaredGridSet.diffPotential_calderonProj_eq_on_Nplus {M N : ℕ}
    {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (ξ : ↥G.gamma → ℂ) {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    diffPotential G h k hh hk (calderonProj G h k hh hk ξ) q =
      diffPotential G h k hh hk ξ q := by
  have hgreen := congr_fun
    (hG.truncNplus_eq_diffPotential_add_auxGreenOp h k hh hk (diffPotential G h k hh hk ξ)) q
  rw [truncNplus_of_mem G _ hq, truncInt_Mplus_compactHelmholtzLHS_diffPotential, map_zero,
    add_zero, ← calderonProj_def] at hgreen
  exact hgreen.symm

/-- **Exact Idempotence of the Discrete Calderon Boundary Projection**: on any collared grid set
`G`, $P_\gamma (P_\gamma \xi_\gamma) = P_\gamma \xi_\gamma$. -/
theorem IsCollaredGridSet.calderonProj_idem {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk (calderonProj G h k hh hk ξ) = calderonProj G h k hh hk ξ := by
  ext q
  rw [calderonProj_apply, calderonProj_apply]
  exact hG.diffPotential_calderonProj_eq_on_Nplus h k hh hk ξ (G.gamma_subset_Nplus q.2)

/-- Linear-map idempotence `P_γ ∘ₗ P_γ = P_γ` on collared grid sets. -/
theorem IsCollaredGridSet.calderonProjLinearMap_comp_self {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) :
    (calderonProjLinearMap G h k hh hk).comp (calderonProjLinearMap G h k hh hk) =
      calderonProjLinearMap G h k hh hk := by
  refine LinearMap.ext fun ξ ↦ ?_
  simpa using hG.calderonProj_idem h k hh hk ξ

/-- Every Calderon-projected density lies in the kernel of `bepResidualOp = P_γ - I_γ`. -/
theorem IsCollaredGridSet.bepResidualOp_calderonProj {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    bepResidualOp G h k hh hk (calderonProj G h k hh hk ξ) = 0 := by
  rw [bepResidualOp_apply, hG.calderonProj_idem h k hh hk ξ, sub_self]

/-! ### 4. Discrete Generalized Green's Formula and BEP Equivalence -/

/-- **Discrete Generalized Green's Formula**: on any collared grid set `G`, every grid function
`u : Fin (M + 2) × Fin (N + 2) → ℂ` satisfies
$u(q) = P_{\mathbb{N}^+}(u|_\gamma)(q) +
\mathcal{G}^{(h)}\big((\mathcal{L}^{(h)} u)|_{\mathbb{M}^+}\big)(q)$
at every node `q ∈ G.Nplus`. -/
theorem discrete_greens_formula {M N : ℕ} {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    u q =
      diffPotential G h k hh hk (traceGamma G.gamma u) q +
        auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u)) q := by
  have h := congr_fun (hG.truncNplus_eq_diffPotential_add_auxGreenOp h k hh hk u) q
  rwa [truncNplus_of_mem G u hq] at h

/-- Boundary trace specialization of `discrete_greens_formula`: for any grid function `u` on a
collared grid set `G`,
$P_\gamma (u|_\gamma) +
\mathrm{Tr}^{(h)} \mathcal{G}^{(h)}\big((\mathcal{L}^{(h)} u)|_{\mathbb{M}^+}\big) = u|_\gamma$. -/
theorem calderonProj_traceGamma_add_auxGreenOp {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    calderonProj G h k hh hk (traceGamma G.gamma u) +
      traceGamma G.gamma
        (auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u))) =
      traceGamma G.gamma u := by
  ext q
  rw [Pi.add_apply, calderonProj_apply, traceGamma_apply, traceGamma_apply]
  exact (discrete_greens_formula hG h k hh hk u (G.gamma_subset_Nplus q.2)).symm

/-- **Algebraic Difference-Potential Error Decomposition**: on any collared grid set `G`, for every
reference grid function `u`, boundary density `ξ : ↥G.gamma → ℂ`, and node `q ∈ G.Nplus`,
$(P_{\mathbb{N}^+} \xi - u)(q) = P_{\mathbb{N}^+}(\xi - u|_\gamma)(q) -
\mathcal{G}^{(h)}\big((\mathcal{L}^{(h)} u)|_{\mathbb{M}^+}\big)(q)$. -/
theorem diffPotential_sub_eq_error_decomp {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (ξ : ↥G.gamma → ℂ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    diffPotential G h k hh hk ξ q - u q =
      diffPotential G h k hh hk (ξ - traceGamma G.gamma u) q -
        auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u)) q := by
  have hug := discrete_greens_formula hG h k hh hk u hq
  rw [diffPotential_sub, Pi.sub_apply]
  linear_combination -hug

/-- **Unique Interior Reconstruction Formula (``)**: on any collared
grid set `G`, if `u` solves `(L^{(h)} u)|_{M^+} = g|_{M^+}` with discrete boundary trace
`traceGamma G.gamma u = ξ`, then `u` is uniquely determined on all of `G.Nplus` by
$u(q) = P_{\mathbb{N}^+} \xi(q) + \mathcal{G}^{(h)}(g|_{\mathbb{M}^+})(q)$. -/
theorem eq_diffPotential_add_auxGreenOp_of_sol {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    {g : Fin M × Fin N → ℂ} {ξ : ↥G.gamma → ℂ} {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu_pde : ∀ p ∈ G.Mplus, compactHelmholtzLHS h (k : ℂ) u p = g p)
    (hu_tr : traceGamma G.gamma u = ξ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    u q = diffPotential G h k hh hk ξ q + auxGreenOp M N h k hh hk (truncInt G.Mplus g) q := by
  have htrunc : truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u) = truncInt G.Mplus g :=
    truncInt_congr G.Mplus hu_pde
  rw [← hu_tr, ← htrunc]
  exact discrete_greens_formula hG h k hh hk u hq

/-- **Boundary Equation with Projection (BEP) Equivalence Theorem (``)**:
on any collared grid set `G`, a discrete boundary density `ξ : ↥G.gamma → ℂ` satisfies the
truncated BEP
$P_\gamma \xi + \mathrm{Tr}^{(h)} \mathcal{G}^{(h)}(g|_{\mathbb{M}^+}) = \xi$
if and only if there exists a grid function `u` solving $\mathcal{L}^{(h)} u = g$ on `G.Mplus`
whose trace on `G.gamma` equals `ξ`. -/
theorem discrete_bep_iff {M N : ℕ} {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (g : Fin M × Fin N → ℂ) (ξ : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk ξ +
        traceGamma G.gamma (auxGreenOp M N h k hh hk (truncInt G.Mplus g)) = ξ ↔
      ∃ u : Fin (M + 2) × Fin (N + 2) → ℂ,
        (∀ p ∈ G.Mplus, compactHelmholtzLHS h (k : ℂ) u p = g p) ∧ traceGamma G.gamma u = ξ := by
  constructor
  · intro hbep
    refine ⟨diffPotential G h k hh hk ξ + auxGreenOp M N h k hh hk (truncInt G.Mplus g),
      fun p hp ↦ ?_, ?_⟩
    · rw [compactHelmholtzLHS_add, Pi.add_apply,
        compactHelmholtzLHS_diffPotential_eq_zero G h k hh hk ξ hp,
        compactHelmholtzLHS_auxGreenOp, zero_add, truncInt_of_mem G.Mplus g hp]
    · ext q
      have hq := congr_fun hbep q
      simpa only [Pi.add_apply, calderonProj_apply, traceGamma_apply] using hq
  · rintro ⟨u, hu_pde, rfl⟩
    ext q
    rw [Pi.add_apply, calderonProj_apply, traceGamma_apply, traceGamma_apply]
    exact (eq_diffPotential_add_auxGreenOp_of_sol hG h k hh hk hu_pde rfl
      (G.gamma_subset_Nplus q.2)).symm

/-- Residual-operator formulation `(P_γ - I_γ) ξ + Tr^{(h)} G^{(h)}(g|_{M^+}) = 0` of
`discrete_bep_iff`. -/
theorem discrete_bep_bepResidualOp_iff {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (g : Fin M × Fin N → ℂ) (ξ : ↥G.gamma → ℂ) :
    bepResidualOp G h k hh hk ξ +
        traceGamma G.gamma (auxGreenOp M N h k hh hk (truncInt G.Mplus g)) = 0 ↔
      ∃ u : Fin (M + 2) × Fin (N + 2) → ℂ,
        (∀ p ∈ G.Mplus, compactHelmholtzLHS h (k : ℂ) u p = g p) ∧ traceGamma G.gamma u = ξ := by
  rw [bepResidualOp_apply, ← discrete_bep_iff hG h k hh hk g ξ]
  constructor <;> intro hval
  · ext q
    have hq := congr_fun hval q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hq ⊢
    linear_combination hq
  · ext q
    have hq := congr_fun hval q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hq ⊢
    linear_combination hq

/-- **Fourth-Order Compact Source BEP Specialization**: BEP equivalence for the five-point compact
right-hand side `g = compactHelmholtzRHS (sampleGrid x₀ y₀ h f)` (``). -/
theorem discrete_bep_compactHelmholtzRHS_iff {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (x₀ y₀ h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk ξ +
        traceGamma G.gamma
          (auxGreenOp M N h k hh hk
            (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f)))) = ξ ↔
      ∃ u : Fin (M + 2) × Fin (N + 2) → ℂ,
        (∀ p ∈ G.Mplus,
          compactHelmholtzLHS h (k : ℂ) u p = compactHelmholtzRHS (sampleGrid x₀ y₀ h f) p) ∧
          traceGamma G.gamma u = ξ :=
  discrete_bep_iff hG h k hh hk (compactHelmholtzRHS (sampleGrid x₀ y₀ h f)) ξ

/-- Interior reconstruction formula on `G.Nplus` for solutions of the compact Helmholtz scheme with
right-hand side `compactHelmholtzRHS (sampleGrid x₀ y₀ h f)`. -/
theorem eq_diffPotential_add_auxGreenOp_compactHelmholtzRHS {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (x₀ y₀ h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {ξ : ↥G.gamma → ℂ} {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu_pde : ∀ p ∈ G.Mplus,
      compactHelmholtzLHS h (k : ℂ) u p = compactHelmholtzRHS (sampleGrid x₀ y₀ h f) p)
    (hu_tr : traceGamma G.gamma u = ξ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    u q =
      diffPotential G h k hh hk ξ q +
        auxGreenOp M N h k hh hk
          (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f))) q :=
  eq_diffPotential_add_auxGreenOp_of_sol hG h k hh hk hu_pde hu_tr hq

/-- **Homogeneous BEP Equivalence (``)**: on any collared grid set `G`,
$P_\gamma \xi = \xi$ if and only if there exists an interior homogeneous discrete Helmholtz
solution `u` ($\mathcal{L}^{(h)} u = 0$ on `G.Mplus`) with trace `traceGamma G.gamma u = ξ`. -/
theorem discrete_bep_homo_iff {M N : ℕ} {G : SubdomainGridSets M N} (hG : IsCollaredGridSet G)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk ξ = ξ ↔
      ∃ u : Fin (M + 2) × Fin (N + 2) → ℂ,
        (∀ p ∈ G.Mplus, compactHelmholtzLHS h (k : ℂ) u p = 0) ∧ traceGamma G.gamma u = ξ := by
  have h := discrete_bep_iff hG h k hh hk 0 ξ
  simp only [truncInt_zero, map_zero, Pi.zero_apply] at h
  have htr0 : traceGamma G.gamma (0 : Fin (M + 2) × Fin (N + 2) → ℂ) = 0 := by
    ext q; simp
  rwa [htr0, add_zero] at h

/-- **Homogeneous Potential Reconstruction (``)**: on any collared
grid set `G`, any grid function `u` satisfying $\mathcal{L}^{(h)} u = 0$ on `G.Mplus` with trace `ξ`
on `G.gamma` is uniquely reconstructed on `G.Nplus` by $u(q) = P_{\mathbb{N}^+} \xi(q)$. -/
theorem eq_diffPotential_of_homo_sol {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    {ξ : ↥G.gamma → ℂ} {u : Fin (M + 2) × Fin (N + 2) → ℂ}
    (hu_pde : ∀ p ∈ G.Mplus, compactHelmholtzLHS h (k : ℂ) u p = 0)
    (hu_tr : traceGamma G.gamma u = ξ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    u q = diffPotential G h k hh hk ξ q := by
  have h := eq_diffPotential_add_auxGreenOp_of_sol hG h k hh hk (g := 0) hu_pde hu_tr hq
  simpa only [truncInt_zero, map_zero, Pi.zero_apply, add_zero] using h

/-! ### 5. Disproof of the Verbatim Untruncated BEP Formula (Erratum #2) -/

/-- **Erratum #2 Disproof Theorem (`untruncated_bep_counterexample`)**: for any collared nonempty
rectangular subdomain `G = rectSubdomainGridSets M N mLo mHi nLo nHi` (`2 ≤ mLo ≤ mHi`,
`mHi + 3 ≤ M`, `1 ≤ nLo ≤ nHi`, `nHi + 2 ≤ N`), any `h > 0`, and any real `k ≠ 0`, there exists an
interior-grid source `g : Fin M × Fin N → ℂ` vanishing on `G.Mplus` (`truncInt G.Mplus g = 0`) such
that `u = 0` (`ξ = 0`) solves `(L^{(h)} u)|_{M^+} = g|_{M^+} = 0` with `traceGamma G.gamma u = 0`
(and satisfies the truncated BEP), yet the verbatim untruncated BEP expression
`calderonProj G h k hh hk 0 + traceGamma G.gamma (auxGreenOp M N h k hh hk g)` is nonzero (and the
untruncated reconstruction `diffPotential G h k hh hk 0 + auxGreenOp M N h k hh hk g` is nonzero on
`G.Nplus`). -/
theorem untruncated_bep_counterexample {M N mLo mHi nLo nHi : ℕ}
    (hmLo : 2 ≤ mLo) (hm : mLo ≤ mHi) (hmHi : mHi + 3 ≤ M)
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ nHi) (hnHi : nHi + 2 ≤ N)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) :
    let G := rectSubdomainGridSets M N mLo mHi nLo nHi
    ∃ g : Fin M × Fin N → ℂ,
      truncInt G.Mplus g = 0 ∧
        (∀ p ∈ G.Mplus, compactHelmholtzLHS h (k : ℂ) 0 p = g p) ∧
        traceGamma G.gamma (0 : Fin (M + 2) × Fin (N + 2) → ℂ) = 0 ∧
        calderonProj G h k hh hk 0 +
          traceGamma G.gamma (auxGreenOp M N h k hh hk (truncInt G.Mplus g)) = 0 ∧
        calderonProj G h k hh hk 0 +
          traceGamma G.gamma (auxGreenOp M N h k hh hk g) ≠ 0 ∧
        ∃ q ∈ G.Nplus,
          diffPotential G h k hh hk 0 q + auxGreenOp M N h k hh hk g q ≠ 0 := by
  intro G
  obtain ⟨g, hsupp, hresp⟩ :=
    exists_exterior_source_auxGreenOp_nonzero_on_adj_cols (M := M) (N := N) mLo hmLo
      (by omega) (by omega) h k hh hk
  have hg_zero_Mplus : ∀ p ∈ G.Mplus, g p = 0 := by
    intro p hp
    have hp_mem : mLo ≤ p.1.1 := ((mem_rectSubdomainGridSets_Mplus p).mp hp).1
    exact hsupp p (by omega)
  have htrunc : truncInt G.Mplus g = 0 := by
    ext p
    by_cases hp : p ∈ G.Mplus
    · rw [truncInt_of_mem _ _ hp, hg_zero_Mplus p hp, Pi.zero_apply]
    · rw [truncInt_of_notMem _ _ hp, Pi.zero_apply]
  obtain ⟨hqL_mem, hqR_mem⟩ :=
    rectSubdomainGridSets_adj_mem_gamma hmLo hm hmHi hnLo hn hnHi
  let n₀ : Fin N := ⟨nLo, by omega⟩
  let qL : Fin (M + 2) × Fin (N + 2) := (⟨mLo, by omega⟩, n₀.succ.castSucc)
  let qR : Fin (M + 2) × Fin (N + 2) := (⟨mLo + 1, by omega⟩, n₀.succ.castSucc)
  refine ⟨g, htrunc, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [compactHelmholtzLHS_zero, Pi.zero_apply, hg_zero_Mplus p hp]
  · ext q; simp
  · rw [htrunc, calderonProj_zero, map_zero, zero_add]
    ext q; simp
  · intro hcontra
    rcases hresp n₀ with hneL | hneR
    · have hval := congr_fun hcontra ⟨qL, hqL_mem⟩
      simp only [Pi.add_apply, calderonProj_zero, Pi.zero_apply, zero_add, traceGamma_apply] at hval
      exact hneL hval
    · have hval := congr_fun hcontra ⟨qR, hqR_mem⟩
      simp only [Pi.add_apply, calderonProj_zero, Pi.zero_apply, zero_add, traceGamma_apply] at hval
      exact hneR hval
  · rcases hresp n₀ with hneL | hneR
    · refine ⟨qL, G.gamma_subset_Nplus hqL_mem, ?_⟩
      rwa [diffPotential_zero, Pi.zero_apply, zero_add]
    · refine ⟨qR, G.gamma_subset_Nplus hqR_mem, ?_⟩
      rwa [diffPotential_zero, Pi.zero_apply, zero_add]

/-- Concrete instantiation of `untruncated_bep_counterexample` on the paper's benchmark auxiliary
grid `paperBaseGridSets (11 / 10) 64` ($\Omega = (-1, 1)^2 \subset \Omega_0 = (-1.1, 1.1)^2$,
$N = 64$, $h = 2.2 / 65$, wavenumber $k = 13$). -/
theorem untruncated_bep_counterexample_paperBaseGridSets_64 :
    let G := paperBaseGridSets (11 / 10) 64
    let h : ℝ := 2 * (11 / 10) / ((64 : ℝ) + 1)
    let hh : 0 < h := by positivity
    let hk : (13 : ℝ) ≠ 0 := by norm_num
    ∃ g : Fin 64 × Fin 64 → ℂ,
      truncInt G.Mplus g = 0 ∧
        (∀ p ∈ G.Mplus, compactHelmholtzLHS h (13 : ℂ) 0 p = g p) ∧
        traceGamma G.gamma (0 : Fin 66 × Fin 66 → ℂ) = 0 ∧
        calderonProj G h 13 hh hk 0 +
          traceGamma G.gamma (auxGreenOp 64 64 h 13 hh hk (truncInt G.Mplus g)) = 0 ∧
        calderonProj G h 13 hh hk 0 +
          traceGamma G.gamma (auxGreenOp 64 64 h 13 hh hk g) ≠ 0 ∧
        ∃ q ∈ G.Nplus,
          diffPotential G h 13 hh hk 0 q + auxGreenOp 64 64 h 13 hh hk g q ≠ 0 := by
  intro G h hh hk
  have hG_eq : G = rectSubdomainGridSets 64 64 2 61 2 61 := by
    dsimp only [G]
    simpa using paperBaseGridSets_eq_rectSubdomainGridSets (N := 64) (by norm_num)
  rw [hG_eq]
  simpa using untruncated_bep_counterexample
    (M := 64) (N := 64) (mLo := 2) (mHi := 61) (nLo := 2) (nHi := 61)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h 13 hh hk

end Papers.arxiv_2103_12172
