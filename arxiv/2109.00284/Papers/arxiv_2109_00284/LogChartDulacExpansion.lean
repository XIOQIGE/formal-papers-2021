module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.LogChartAlgebra

/-!
# Logarithmic `z`-Chart Dulac Expansions

Projection `RiemannLogSurface.toComplex` from $\widetilde{\mathbb{C}}$ to $\mathbb{C}$ and
Remark (`eq:log-dulac-series`, Section 2.1) of *Linearization of complex hyperbolic Dulac germs*
(`arXiv:2109.00284`), proved under standard Lean axioms.

## Source correspondence

* Section 2.1 (`main.tex`, lines 347–354).
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset HahnSeries PowerSeries Real
open scoped Pointwise Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Projection `RiemannLogSurface.toComplex` -/

/-- Projection from the Riemann surface of the logarithm $\widetilde{\mathbb{C}}$ to $\mathbb{C}$,
mapping `(r, θ)` to $r \mathrm{e}^{\mathrm{i}\theta}$. -/
def RiemannLogSurface.toComplex (z : RiemannLogSurface) : ℂ :=
  (z.radius : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)

/-- Definitional formula for `RiemannLogSurface.toComplex`. -/
theorem RiemannLogSurface.toComplex_def (z : RiemannLogSurface) :
    z.toComplex = (z.radius : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
  unfold RiemannLogSurface.toComplex; rfl

/-- In the inverse logarithmic chart, `(expNegChart ζ).toComplex = Complex.exp (-ζ)`. -/
@[simp] theorem toComplex_expNegChart (ζ : ℂ) :
    (expNegChart ζ).toComplex = Complex.exp (-ζ) := by
  rw [RiemannLogSurface.toComplex_def, expNegChart_radius, expNegChart_arg, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1; apply Complex.ext <;> simp

/-- `RiemannLogSurface.toComplex` sends `RiemannLogSurface.mul` to multiplication in `ℂ`. -/
@[simp] theorem toComplex_mul (w z : RiemannLogSurface) :
    (w.mul z).toComplex = w.toComplex * z.toComplex := by
  rw [RiemannLogSurface.toComplex_def, RiemannLogSurface.toComplex_def,
    RiemannLogSurface.toComplex_def, RiemannLogSurface.mul_radius, RiemannLogSurface.mul_arg]
  push_cast; rw [add_mul, Complex.exp_add]; ring

/-- Norm of `RiemannLogSurface.toComplex`. -/
@[simp] theorem norm_toComplex (z : RiemannLogSurface) : ‖z.toComplex‖ = z.radius := by
  rw [RiemannLogSurface.toComplex_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg z.radius_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### 2. Logarithmic `z`-Chart Dulac Expansion (`eq:log-dulac-series`) -/

/-- Exponential tail $\widehat{f} - \alpha\zeta - \beta$ of a `ComplexDulacSeries`. -/
def ComplexDulacSeries.expTailSeries (s : ComplexDulacSeries) : LogTransseries :=
  s.toLogTransseries - (s.linCoeff : ℂ) • zetaMonomial - HahnSeries.C s.constCoeff

/-- Definitional formula for `ComplexDulacSeries.expTailSeries`. -/
theorem ComplexDulacSeries.expTailSeries_def (s : ComplexDulacSeries) :
    s.expTailSeries =
      s.toLogTransseries - (s.linCoeff : ℂ) • zetaMonomial - HahnSeries.C s.constCoeff := by
  unfold ComplexDulacSeries.expTailSeries; rfl

private lemma coeff_expTailSeries (s : ComplexDulacSeries) (α : NNReal) (k : ℤ) :
    s.expTailSeries.coeff (toLex (α, k)) =
      if α = 0 then 0 else if k ≤ 0 then (s.polyCoeff (α : ℝ)).coeff (-k).toNat else 0 := by
  rw [ComplexDulacSeries.expTailSeries_def, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    ComplexDulacSeries.coeff_toLogTransseries, HahnSeries.coeff_smul, smul_eq_mul,
    zetaMonomial_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hα : α = 0
  · subst hα; simp only [↓reduceIte]; split_ifs <;> simp_all
  · have h1 : toLex (α, k) ≠ toLex ((0 : NNReal), (-1 : ℤ)) := fun h ↦
      hα (congrArg (fun x : LogExpIdx ↦ (ofLex x).1) h)
    have h0 : toLex (α, k) ≠ 0 := fun h ↦
      hα (by simpa [ofLex_zero] using congrArg (fun x : LogExpIdx ↦ (ofLex x).1) h)
    simp [hα, h1, h0]

private lemma orderTop_expTailSeries_pos (s : ComplexDulacSeries) :
    0 < s.expTailSeries.orderTop := by
  refine lt_of_le_of_ne (HahnSeries.le_orderTop_iff_forall.mpr fun idx hlt ↦ ?_)
    (Ne.symm (HahnSeries.orderTop_ne_of_coeff_eq_zero ?_))
  · rw [← @WithTop.coe_zero LogExpIdx, WithTop.coe_lt_coe] at hlt
    rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact absurd h1 (not_lt_of_ge (ofLex idx).1.2)
    · rw [show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
        coeff_expTailSeries]; simp [by simpa [ofLex_zero] using h1]
  · rw [show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl, coeff_expTailSeries]
    simp

private lemma hasPolyBlocks_expTailSeries (s : ComplexDulacSeries) :
    HasPolyBlocks s.expTailSeries := hasPolyBlocks_iff.mpr fun α k hk ↦ by
  rw [coeff_expTailSeries]; split_ifs <;> first | omega | rfl

private lemma hasZSupportIn_expTailSeries (s : ComplexDulacSeries) {S : Finset ℝ}
    (hSmem : ∀ α : ℝ, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) :
    HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ)) s.expTailSeries :=
  hasZSupportIn_iff.mpr fun idx hidx ↦ by
    rw [HahnSeries.mem_support,
      show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
      coeff_expTailSeries] at hidx
    split_ifs at hidx with hα hk
    · exact (hidx rfl).elim
    · exact hSmem _ fun h0 ↦ hidx (by rw [h0, Polynomial.coeff_zero])
    · exact (hidx rfl).elim

/-- Polynomial coefficient $Q_\beta$ at exponent $\beta > \alpha$ in the $z$-chart logarithmic
Dulac expansion of `s`. -/
def ComplexDulacSeries.logPolyCoeff (s : ComplexDulacSeries) (β : ℝ) : Polynomial ℂ :=
  if s.linCoeff < β then
    Complex.exp (-s.constCoeff) •
      blockPoly (PowerSeries.heval (-s.expTailSeries) (PowerSeries.exp ℂ))
        (β - s.linCoeff).toNNReal
  else 0

/-- Definitional formula for `ComplexDulacSeries.logPolyCoeff`. -/
theorem ComplexDulacSeries.logPolyCoeff_def (s : ComplexDulacSeries) (β : ℝ) :
    s.logPolyCoeff β = if s.linCoeff < β then
      Complex.exp (-s.constCoeff) •
        blockPoly (PowerSeries.heval (-s.expTailSeries) (PowerSeries.exp ℂ))
          (β - s.linCoeff).toNNReal
    else 0 := by
  unfold ComplexDulacSeries.logPolyCoeff; rfl

/-- `logPolyCoeff` vanishes at all exponents $\beta \le s.\mathrm{linCoeff}$. -/
theorem ComplexDulacSeries.logPolyCoeff_eq_zero_of_le (s : ComplexDulacSeries) {β : ℝ}
    (hβ : β ≤ s.linCoeff) : s.logPolyCoeff β = 0 := by
  rw [ComplexDulacSeries.logPolyCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ)]

/-- Every active exponent $\beta$ of `s.logPolyCoeff` satisfies $\beta > s.\mathrm{linCoeff}$,
$\beta - s.\mathrm{linCoeff} \in \langle S \rangle_+$, and
$\beta \in \langle \{s.\mathrm{linCoeff}\} \cup S \rangle_+$. -/
theorem ComplexDulacSeries.logPolyCoeff_mem_closure_of_gens (s : ComplexDulacSeries)
    {S : Finset ℝ} (hSmem : ∀ α : ℝ, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ))
    {β : ℝ} (hβ : s.logPolyCoeff β ≠ 0) :
    s.linCoeff < β ∧ β - s.linCoeff ∈ AddSubsemigroup.closure (S : Set ℝ) ∧
      β ∈ AddSubsemigroup.closure (insert s.linCoeff S : Set ℝ) := by
  rw [ComplexDulacSeries.logPolyCoeff_def] at hβ; split_ifs at hβ with hlt
  · have hblk : blockPoly (PowerSeries.heval (-s.expTailSeries) (PowerSeries.exp ℂ))
        (β - s.linCoeff).toNNReal ≠ 0 := fun h0 ↦ hβ (by rw [h0, smul_zero])
    have hd : ∃ d : ℕ, (blockPoly (PowerSeries.heval (-s.expTailSeries) (PowerSeries.exp ℂ))
        (β - s.linCoeff).toNNReal).coeff d ≠ 0 := by
      by_contra hall; push Not at hall; exact hblk (by ext d; exact hall d)
    rcases hd with ⟨d, hd⟩; rw [coeff_blockPoly, PowerSeries.coeff_heval] at hd
    have hneg_pos : 0 < (-s.expTailSeries).orderTop := by
      rw [HahnSeries.orderTop_neg]; exact orderTop_expTailSeries_pos s
    have hex : ∃ n : ℕ, (PowerSeries.coeff n (PowerSeries.exp ℂ)) *
        ((-s.expTailSeries) ^ n).coeff (toLex ((β - s.linCoeff).toNNReal, -(d : ℤ))) ≠ 0 := by
      by_contra hall; push Not at hall; apply hd
      rw [finsum_eq_zero_of_forall_eq_zero]; intro n
      simpa [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
        smul_eq_mul, SummableFamily.powers_of_orderTop_pos hneg_pos] using hall n
    rcases hex with ⟨n, hn⟩
    have hcoeff_ne := right_ne_zero_of_mul hn
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero] at hcoeff_ne
        have hidx0 : toLex ((β - s.linCoeff).toNNReal, -(d : ℤ)) = 0 := by
          by_contra hne; simp [HahnSeries.coeff_one, hne] at hcoeff_ne
        have h1 := congrArg (fun x : LogExpIdx ↦ ((ofLex x).1 : ℝ)) hidx0
        simp only [ofLex_toLex, ofLex_zero, Prod.fst_zero, NNReal.coe_zero] at h1
        rw [Real.coe_toNNReal _ (sub_pos.mpr hlt).le] at h1; linarith only [hlt, h1]
      · exact hpos
    have hsupp := hasZSupportIn_pow_succ (fun a ha b hb ↦ AddSubsemigroup.add_mem _ ha hb)
      (hasZSupportIn_neg (hasZSupportIn_expTailSeries s hSmem)) (n - 1)
    rw [Nat.sub_add_cancel hn_pos] at hsupp
    have hmem := hasZSupportIn_iff.mp hsupp (toLex ((β - s.linCoeff).toNNReal, -(d : ℤ)))
      (Function.mem_support.mpr hcoeff_ne)
    simp only [ofLex_toLex, Real.coe_toNNReal _ (sub_pos.mpr hlt).le] at hmem
    refine ⟨hlt, hmem, ?_⟩
    rw [show β = s.linCoeff + (β - s.linCoeff) by ring]
    exact AddSubsemigroup.add_mem _ (AddSubsemigroup.subset_closure (Set.mem_insert _ _))
      (AddSubsemigroup.closure_mono (Set.subset_insert _ _) hmem)
  · exact (hβ rfl).elim

/-- For any $\nu \in \mathbb{R}$, only finitely many exponents $\beta \le \nu$ appear in the
logarithmic Dulac expansion of `s`. -/
theorem ComplexDulacSeries.finite_logSupport_le (s : ComplexDulacSeries) (ν : ℝ) :
    {β : ℝ | s.logPolyCoeff β ≠ 0 ∧ β ≤ ν}.Finite := by
  rcases s.exists_finset_gens with ⟨S, hSpos, hSmem⟩; classical
  have hSpos' : ∀ g ∈ insert s.linCoeff S, 0 < g := fun g hg ↦
    (Finset.mem_insert.mp hg).elim (· ▸ s.linCoeff_pos) (hSpos g)
  refine (ComplexDulacSeries.finite_closure_le hSpos' ν).subset fun β ⟨hβ, hβν⟩ ↦ ?_
  simpa [Finset.coe_insert] using
    And.intro (s.logPolyCoeff_mem_closure_of_gens hSmem hβ).2.2 hβν

/-- The finite `Finset` of active exponents $\beta \le \nu$ in the $z$-chart logarithmic Dulac
expansion of `s`. -/
def ComplexDulacSeries.logSupportLE (s : ComplexDulacSeries) (ν : ℝ) : Finset ℝ :=
  (s.finite_logSupport_le ν).toFinset

/-- Membership characterization for `ComplexDulacSeries.logSupportLE`. -/
@[simp] theorem ComplexDulacSeries.mem_logSupportLE_iff {s : ComplexDulacSeries} {ν β : ℝ} :
    β ∈ s.logSupportLE ν ↔ s.logPolyCoeff β ≠ 0 ∧ β ≤ ν := by
  unfold ComplexDulacSeries.logSupportLE; exact Set.Finite.mem_toFinset _

/-- Truncated $z$-chart logarithmic Dulac evaluation of `s` up to exponent $\nu$:
$\mathrm{e}^{-\beta} \mathrm{e}^{-\alpha (-\log z)} + \sum_{\gamma \le \nu}
Q_\gamma(-\log z) \mathrm{e}^{-\gamma (-\log z)}$. -/
def ComplexDulacSeries.evalLogChartTrunc (s : ComplexDulacSeries) (ν : ℝ)
    (z : RiemannLogSurface) : ℂ :=
  Complex.exp (-s.constCoeff) * Complex.exp (-(s.linCoeff : ℂ) * logChart z) +
    ∑ β ∈ s.logSupportLE ν,
      (s.logPolyCoeff β).eval (logChart z) * Complex.exp (-(β : ℂ) * logChart z)

/-- Definitional formula for `ComplexDulacSeries.evalLogChartTrunc`. -/
theorem ComplexDulacSeries.evalLogChartTrunc_def (s : ComplexDulacSeries) (ν : ℝ)
    (z : RiemannLogSurface) :
    s.evalLogChartTrunc ν z =
      Complex.exp (-s.constCoeff) * Complex.exp (-(s.linCoeff : ℂ) * logChart z) +
        ∑ β ∈ s.logSupportLE ν,
          (s.logPolyCoeff β).eval (logChart z) * Complex.exp (-(β : ℂ) * logChart z) := by
  unfold ComplexDulacSeries.evalLogChartTrunc; rfl

/-- Remark (`eq:log-dulac-series`, $\zeta$-chart via `expNegChart`): if $f$ has complex Dulac
expansion `s` on $\mathcal{R}_C$ ($C > 0$), then for every $\nu > s.\mathrm{linCoeff}$,
$\widetilde{f}(z) - \widehat{\widetilde{f}}_\nu(z) = o(\exp(-\nu(-\log z)))$ along
`domainFilter (stdQuadDomain C)` via `z = expNegChart ζ`. -/
theorem hasLogDulacExpansion_of_hasDulacExpansionOn {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hfs : HasDulacExpansionOn f s (stdQuadDomain C))
    {ν : ℝ} (hν : s.linCoeff < ν) :
    (fun ζ ↦ (logChartLift f (expNegChart ζ)).toComplex -
        s.evalLogChartTrunc ν (expNegChart ζ)) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
  let η : ℝ := ν - s.linCoeff; have hη : 0 < η := sub_pos.mpr hν
  rcases s.exists_finset_gens with ⟨S, hSpos, hSmem⟩
  let m : ℝ := gensMinPos S
  have hm_pos : 0 < m := gensMinPos_pos hSpos
  have hm_le : ∀ α ∈ AddSubsemigroup.closure (S : Set ℝ), m ≤ α := fun _ hα ↦ gensMinPos_le hSpos hα
  let K : ℕ := Nat.floor (η / (m / 2)) + 1; have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hKm2 : η < (K : ℝ) * (m / 2) :=
    (div_lt_iff₀ (half_pos hm_pos)).mp (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _)
  have hKm : η < (K : ℝ) * m := hKm2.trans_le (by nlinarith only [hm_pos])
  let x : LogTransseries := -s.expTailSeries
  let y : LogTransseries := -∑ γ ∈ s.supportLE η,
    zMonomial γ.toNNReal * Polynomial.aeval zetaMonomial (s.polyCoeff γ)
  let V : LogTransseries := ∑ k ∈ Finset.range K, ((k.factorial : ℂ)⁻¹) • y ^ k
  have hx_pos : 0 < x.orderTop := by
    dsimp [x]; rw [HahnSeries.orderTop_neg]; exact orderTop_expTailSeries_pos s
  have hx_supp : HasZSupportIn {a : ℝ | m ≤ a} x := hasZSupportIn_iff.mpr fun idx hidx ↦
    hm_le _ (hasZSupportIn_iff.mp
      (hasZSupportIn_neg (hasZSupportIn_expTailSeries s hSmem)) idx hidx)
  have hxy : HasZSupportIn {a : ℝ | η < a} (x - y) := by
    refine hasZSupportIn_iff.mpr fun idx hidx ↦ ?_
    change η < ((ofLex idx).1 : ℝ)
    rw [HahnSeries.mem_support, show x - y = -(s.expTailSeries + y) by dsimp [x]; abel,
      HahnSeries.coeff_neg, neg_ne_zero] at hidx
    rw [show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm] at hidx
    by_cases hk : 0 < (ofLex idx).2
    · have hpb_y : HasPolyBlocks y := hasPolyBlocks_iff.mpr fun α k hk' ↦ by
        dsimp [y]; simp [hasPolyBlocks_iff.mp (hasPolyBlocks_sum_zMonomial_mul_aeval _ _ _) α k hk']
      exact absurd ((hasPolyBlocks_iff.mp (hasPolyBlocks_add (hasPolyBlocks_expTailSeries s)
        hpb_y)) (ofLex idx).1 (ofLex idx).2 hk) hidx
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, (ofLex idx).2 = -(d : ℤ) := ⟨(-(ofLex idx).2).toNat, by omega⟩
      have hne0 : (blockPoly (s.expTailSeries + y) (ofLex idx).1).coeff d ≠ 0 := by
        rw [coeff_blockPoly, ← hd]; exact hidx
      have hy_blk : blockPoly y (ofLex idx).1 = -blockPoly (∑ γ ∈ s.supportLE η,
          zMonomial γ.toNNReal * Polynomial.aeval zetaMonomial (s.polyCoeff γ)) (ofLex idx).1 := by
        dsimp [y]; ext j; simp
      have hxs_blk : blockPoly s.expTailSeries (ofLex idx).1 =
          if (ofLex idx).1 = 0 then 0 else s.polyCoeff ((ofLex idx).1 : ℝ) := by
        ext j; rw [coeff_blockPoly, coeff_expTailSeries]
        by_cases h0 : (ofLex idx).1 = 0 <;> simp [h0, Int.neg_nonpos_of_nonneg (Nat.cast_nonneg j)]
      rw [blockPoly_add, hxs_blk, hy_blk, blockPoly_sum_trunc] at hne0
      by_cases h0 : (ofLex idx).1 = 0
      · simp [h0] at hne0
      · simp only [h0, ↓reduceIte] at hne0
        by_contra hle; simp [not_lt.mp hle] at hne0
  have hy_mem : y ∈ finZSubalg := Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun γ _ ↦
    Subalgebra.mul_mem _ (zMonomial_mem_finZ _) (finZ_aeval_mem zetaMonomial_mem_finZ _))
  have hV_mem : V ∈ finZSubalg := Subalgebra.sum_mem _ fun k _ ↦
    Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hy_mem k) _
  have hV_fin : HasFiniteZSupport V := mem_finZSubalg_iff.mp hV_mem
  have hV_eq_heval : ∀ δ : NNReal, (δ : ℝ) ≤ η →
      blockPoly V δ = blockPoly (PowerSeries.heval (-s.expTailSeries) (PowerSeries.exp ℂ)) δ := by
    intro δ hδ; ext d; rw [coeff_blockPoly, coeff_blockPoly]; symm
    rw [← sub_eq_zero, ← HahnSeries.coeff_sub]; by_contra hne
    exact hδ.not_gt (hasZSupportIn_iff.mp
      (hasZSupportIn_heval_exp_sub_range hm_pos hx_pos hx_supp hxy hK1 hKm)
      (toLex (δ, -(d : ℤ))) (Function.mem_support.mpr hne))
  have hV_zero : blockPoly V 0 = 1 := by
    have hV0 : V = 1 + ∑ k ∈ (Finset.range K).erase 0, ((k.factorial : ℂ)⁻¹) • y ^ k := by
      dsimp [V]; rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < K))]; simp
    have hy_m : HasZSupportIn {a : ℝ | m ≤ a} y := by
      refine hasZSupportIn_neg (hasZSupportIn_sum _ _ fun γ hγ ↦ ?_)
      refine hasZSupportIn_mul_of (A := {a : ℝ | m ≤ a}) (B := {a : ℝ | 0 ≤ a})
        (C := {a : ℝ | m ≤ a}) (fun a (ha : m ≤ a) b (hb : 0 ≤ b) ↦ by
          change m ≤ a + b; linarith only [ha, hb])
        ?_ (hasZSupportIn_nonneg _)
      refine hasZSupportIn_iff.mpr fun idx hi ↦ ?_
      rw [zMonomial_def] at hi; rw [HahnSeries.eq_of_mem_support_single hi]
      have hγmem := hSmem γ (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1
      change m ≤ (γ.toNNReal : ℝ)
      rw [Real.coe_toNNReal γ (hm_pos.trans_le (hm_le γ hγmem)).le]; exact hm_le γ hγmem
    ext d; rw [hV0, blockPoly_add, Polynomial.coeff_add, coeff_blockPoly, coeff_blockPoly,
      HahnSeries.coeff_sum]
    have hrest : (∑ k ∈ (Finset.range K).erase 0,
        (((k.factorial : ℂ)⁻¹) • y ^ k).coeff (toLex ((0 : NNReal), -(d : ℤ)))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk))
        rw [HahnSeries.coeff_smul, smul_eq_mul, show (y ^ k).coeff (toLex ((0 : NNReal), -(d : ℤ)))
          = 0 from by
            by_contra hne
            have h1 := hasZSupportIn_iff.mp (hasZSupportIn_ge_pow_succ hm_pos.le hy_m k hk1)
              _ (Function.mem_support.mpr hne)
            change (k : ℝ) * m ≤ ((0 : NNReal) : ℝ) at h1
            rw [NNReal.coe_zero] at h1
            have : (1 : ℝ) * m ≤ (k : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hk1)
              hm_pos.le
            linarith only [hm_pos, h1, this], mul_zero]
    rw [hrest, add_zero]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hne0 : toLex ((0 : NNReal), -(d : ℤ)) ≠ 0 := fun h ↦
        hd0 (by have := congrArg (fun x : LogExpIdx ↦ (ofLex x).2) h; simp at this; omega)
      simp [HahnSeries.coeff_one, hne0, Polynomial.coeff_one, hd0]
  let w₀ : ℂ → ℂ := fun ζ ↦ ∑ γ ∈ s.supportLE η,
    (s.polyCoeff γ).eval ζ * Complex.exp (-(γ : ℂ) * ζ)
  let r₀ : ℂ → ℂ := fun ζ ↦ f ζ - s.evalTrunc η ζ
  let w : ℂ → ℂ := fun ζ ↦ f ζ - (s.linCoeff : ℂ) * ζ - s.constCoeff
  have hw_eq : ∀ ζ : ℂ, w ζ = w₀ ζ + r₀ ζ := fun ζ ↦ by
    dsimp [w, w₀, r₀]; rw [ComplexDulacSeries.evalTrunc_def]; ring
  have heval_V : ∀ ζ : ℂ, evalFinite V ζ =
      ∑ k ∈ Finset.range K, (-w₀ ζ) ^ k / (k.factorial : ℂ) := fun ζ ↦ by
    rw [← evalAlgHom_apply ζ ⟨V, hV_mem⟩]
    have heval_y : evalAlgHom ζ ⟨y, hy_mem⟩ = -w₀ ζ := by
      have h1 : (⟨y, hy_mem⟩ : finZSubalg) = -∑ γ ∈ s.supportLE η,
          ⟨zMonomial γ.toNNReal, zMonomial_mem_finZ _⟩ *
            Polynomial.aeval ⟨zetaMonomial, zetaMonomial_mem_finZ⟩ (s.polyCoeff γ) := by
        ext; simp [y]
      rw [h1, map_neg, map_sum]; congr 1; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [map_mul, evalAlgHom_zMonomial, ← Polynomial.aeval_algHom_apply, evalAlgHom_zetaMonomial,
        Real.coe_toNNReal γ (s.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp
          hγ).1).le]
      simp [mul_comm]
    have hV1 : (⟨V, hV_mem⟩ : finZSubalg) =
        ∑ k ∈ Finset.range K, ((k.factorial : ℂ)⁻¹) • (⟨y, hy_mem⟩ : finZSubalg) ^ k := by
      ext; simp [V]
    rw [hV1, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_pow, heval_y, smul_eq_mul, div_eq_inv_mul]
  let S_le : Finset NNReal := (zSupport V).filter (fun δ : NNReal ↦ (δ : ℝ) ≤ η)
  let S_gt : Finset NNReal := (zSupport V).filter (fun δ : NNReal ↦ η < (δ : ℝ))
  have htrunc_eq : ∀ ζ : ℂ, s.evalLogChartTrunc ν (expNegChart ζ) =
      Complex.exp (-s.constCoeff) * Complex.exp (-(s.linCoeff : ℂ) * ζ) *
        ∑ δ ∈ S_le, (blockPoly V δ).eval ζ * Complex.exp (-((δ : ℝ) : ℂ) * ζ) := fun ζ ↦ by
    rw [ComplexDulacSeries.evalLogChartTrunc_def, logChart_expNegChart]
    have h0mem : (0 : NNReal) ∈ S_le := Finset.mem_filter.mpr
      ⟨(mem_zSupport_iff hV_fin).mpr (by rw [hV_zero]; exact one_ne_zero), by simp [hη.le]⟩
    rw [← Finset.add_sum_erase S_le _ h0mem, hV_zero, NNReal.coe_zero, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, Polynomial.eval_one, mul_one, mul_add, mul_one]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun β _ ↦ (β - s.linCoeff).toNNReal) ?_ ?_ ?_ ?_
    · intro β hβ; rcases ComplexDulacSeries.mem_logSupportLE_iff.mp hβ with ⟨hβne, hβν⟩
      have hspec := s.logPolyCoeff_mem_closure_of_gens hSmem hβne
      have hpos : 0 < β - s.linCoeff := sub_pos.mpr hspec.1
      rw [ComplexDulacSeries.logPolyCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hspec.1 h]
        at hβne
      have hblk : blockPoly V (β - s.linCoeff).toNNReal ≠ 0 := by
        rw [hV_eq_heval _ (by rw [Real.coe_toNNReal _ hpos.le]; linarith [hβν])]
        exact fun h0 ↦ hβne (by rw [h0, smul_zero])
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_filter.mpr
        ⟨(mem_zSupport_iff hV_fin).mpr hblk, by rw [Real.coe_toNNReal _ hpos.le]; linarith [hβν]⟩⟩
      have h1 := congrArg NNReal.toReal h0
      rw [NNReal.coe_zero, Real.coe_toNNReal _ hpos.le] at h1; linarith only [hpos, h1]
    · intro β₁ hβ₁ β₂ hβ₂ heq
      have h1 := (s.logPolyCoeff_mem_closure_of_gens hSmem
        (ComplexDulacSeries.mem_logSupportLE_iff.mp hβ₁).1).1
      have h2 := (s.logPolyCoeff_mem_closure_of_gens hSmem
        (ComplexDulacSeries.mem_logSupportLE_iff.mp hβ₂).1).1
      have he := congrArg NNReal.toReal heq
      rw [Real.coe_toNNReal _ (sub_pos.mpr h1).le, Real.coe_toNNReal _ (sub_pos.mpr h2).le] at he
      linarith only [he]
    · intro δ hδ; rcases Finset.mem_erase.mp hδ with ⟨hδ0, hδS⟩
      rcases Finset.mem_filter.mp hδS with ⟨hδV, hδη⟩
      have hδpos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ0)
      refine ⟨s.linCoeff + (δ : ℝ), ComplexDulacSeries.mem_logSupportLE_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [ComplexDulacSeries.logPolyCoeff_def,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith only [hδpos]) h]
        have hto : (s.linCoeff + (δ : ℝ) - s.linCoeff).toNNReal = δ := by ext; simp
        rw [hto, ← hV_eq_heval δ hδη]
        exact smul_ne_zero (Complex.exp_ne_zero _) ((mem_zSupport_iff hV_fin).mp hδV)
      · linarith only [hδη]
      · ext; simp
    · intro β hβ
      have hlt := (s.logPolyCoeff_mem_closure_of_gens hSmem
        (ComplexDulacSeries.mem_logSupportLE_iff.mp hβ).1).1
      have hβν := (ComplexDulacSeries.mem_logSupportLE_iff.mp hβ).2
      rw [ComplexDulacSeries.logPolyCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        Polynomial.eval_smul, smul_eq_mul,
        ← hV_eq_heval _ (by rw [Real.coe_toNNReal _ (sub_pos.mpr hlt).le]; linarith [hβν])]
      have hex : Complex.exp (-(β : ℂ) * ζ) = Complex.exp (-(s.linCoeff : ℂ) * ζ) *
          Complex.exp (-(((β - s.linCoeff).toNNReal : ℝ) : ℂ) * ζ) := by
        rw [Real.coe_toNNReal _ (sub_pos.mpr hlt).le, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hex]; ring
  have hw0_o : w₀ =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((m / 2 : ℝ) : ℂ) * ζ) :=
    finset_sum_isLittleO (s.supportLE η) _ fun γ hγ ↦ stdQuad_poly_mul_exp_isLittleO_exp hC
      ((half_lt_self hm_pos).trans_le (hm_le γ (hSmem γ
        (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1))) _
  have hw0_tend :=
    hw0_o.tendsto_zero_of_tendsto (stdQuad_exp_neg_mul_tendsto_zero (half_pos hm_pos))
  have hr₀_o : r₀ =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(η : ℂ) * ζ) :=
    (hasDulacExpansionOn_iff.mp hfs) η hη
  have hr₀_tend := hr₀_o.tendsto_zero_of_tendsto (stdQuad_exp_neg_mul_tendsto_zero hη)
  have herr_r0 : (fun ζ ↦ Complex.exp (-w ζ) - Complex.exp (-w₀ ζ)) =o[
      domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(η : ℂ) * ζ) := by
    have hev_w0 : ∀ᶠ ζ in domainFilter (stdQuadDomain C), ‖Complex.exp (-w₀ ζ)‖ ≤ 2 := by
      filter_upwards [hw0_tend (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with ζ hζ
      rw [Set.mem_preimage, mem_ball_zero_iff] at hζ; rw [Complex.norm_exp]
      have hre : (-w₀ ζ).re ≤ 1 / 2 :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm (-w₀ ζ)).trans (by simpa using hζ.le))
      have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        calc Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
          _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12
          _ = 2 := by norm_num
      exact (Real.exp_le_exp.mpr hre).trans hexp2
    have hev_r0 : ∀ᶠ ζ in domainFilter (stdQuadDomain C), ‖-r₀ ζ‖ ≤ 1 := by
      filter_upwards [hr₀_tend (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with ζ hζ
      rw [Set.mem_preimage, mem_ball_zero_iff] at hζ; simpa using hζ.le
    refine (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩).trans_isLittleO hr₀_o
    filter_upwards [hev_w0, hev_r0] with ζ hw0_bd hr0_bd
    rw [show Complex.exp (-w ζ) - Complex.exp (-w₀ ζ) =
        Complex.exp (-w₀ ζ) * (Complex.exp (-r₀ ζ) - 1) by
      rw [hw_eq ζ, neg_add, Complex.exp_add]; ring, norm_mul]
    calc ‖Complex.exp (-w₀ ζ)‖ * ‖Complex.exp (-r₀ ζ) - 1‖
        ≤ 2 * (2 * ‖-r₀ ζ‖) := mul_le_mul hw0_bd (Complex.norm_exp_sub_one_le hr0_bd)
          (norm_nonneg _) (by positivity)
      _ = 4 * ‖r₀ ζ‖ := by rw [norm_neg]; ring
  have herr_tay : (fun ζ ↦ Complex.exp (-w₀ ζ) - evalFinite V ζ) =o[
      domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(η : ℂ) * ζ) :=
    (stdQuad_isLittleO_exp_sub_sum (half_pos hm_pos) K hKm2 hw0_o.neg_left).congr'
      (Eventually.of_forall fun ζ ↦ by simp [heval_V ζ]) EventuallyEq.rfl
  have herr_tail : (fun ζ ↦ evalFinite V ζ -
      ∑ δ ∈ S_le, (blockPoly V δ).eval ζ * Complex.exp (-((δ : ℝ) : ℂ) * ζ)) =o[
      domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(η : ℂ) * ζ) := by
    have hsplit : ∀ ζ : ℂ, evalFinite V ζ -
        ∑ δ ∈ S_le, (blockPoly V δ).eval ζ * Complex.exp (-((δ : ℝ) : ℂ) * ζ) =
        ∑ δ ∈ S_gt, (blockPoly V δ).eval ζ * Complex.exp (-((δ : ℝ) : ℂ) * ζ) := fun ζ ↦ by
      rw [evalFinite_def]
      have hsp := Finset.sum_filter_add_sum_filter_not (zSupport V) (fun δ : NNReal ↦ (δ : ℝ) ≤ η)
        (fun δ ↦ (blockPoly V δ).eval ζ * Complex.exp (-((δ : ℝ) : ℂ) * ζ))
      have hSgt : (zSupport V).filter (fun δ : NNReal ↦ ¬ (δ : ℝ) ≤ η) = S_gt := by
        ext δ; simp [S_gt]
      rw [← hsp, hSgt]; dsimp [S_le]; ring
    simp_rw [funext hsplit]
    exact finset_sum_isLittleO S_gt _ fun δ hδ ↦
      stdQuad_poly_mul_exp_isLittleO_exp hC (Finset.mem_filter.mp hδ).2 _
  refine (stdQuad_isLittleO_mul_exp_neg_left (C := C) (α := s.linCoeff) (ν := η)
    (Complex.exp (-s.constCoeff)) ((herr_r0.add herr_tay).add herr_tail)).congr'
    (Eventually.of_forall fun ζ ↦ ?_) (Eventually.of_forall fun ζ ↦ ?_)
  · dsimp only; rw [logChartLift_apply, logChart_expNegChart, toComplex_expNegChart, htrunc_eq ζ]
    rw [show Complex.exp (-f ζ) = Complex.exp (-s.constCoeff) *
        Complex.exp (-(s.linCoeff : ℂ) * ζ) * Complex.exp (-w ζ) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [w]; ring]
    ring
  · dsimp only; rw [show η = ν - s.linCoeff from rfl]; congr 2; push_cast; ring

/-- Remark (`eq:log-dulac-series`, $z$-chart): logarithmic complex Dulac asymptotic expansion of
`logChartLift f` along `Filter.map expNegChart (domainFilter (stdQuadDomain C))`. -/
theorem hasLogDulacExpansionOn_zChart {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) {ν : ℝ} (hν : s.linCoeff < ν) :
    (fun z ↦ (logChartLift f z).toComplex - s.evalLogChartTrunc ν z)
      =o[Filter.map expNegChart (domainFilter (stdQuadDomain C))]
      fun z ↦ Complex.exp (-(ν : ℂ) * logChart z) := by
  rw [Asymptotics.isLittleO_map]
  simpa [Function.comp_def, logChart_expNegChart] using
    hasLogDulacExpansion_of_hasDulacExpansionOn hC hfs hν

end Papers.arxiv_2109_00284
