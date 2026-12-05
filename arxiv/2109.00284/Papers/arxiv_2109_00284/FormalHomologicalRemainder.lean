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
# Truncated Dulac Series and Formal Homological Remainder Bounds

Truncations `ComplexDulacSeries.truncSeries`, their membership and evaluation in `finZSubalg`,
and the formal homological remainder $z$-exponent gap (`Eq3`–`Eq5` in the proof of Lemma 4.3,
`lem:partial linearizations`) of *Linearization of complex hyperbolic Dulac germs*
(`arXiv:2109.00284`), proved under standard Lean axioms.

## Source correspondence

* Section 4.2 (`main.tex`, lines 1228–1261).
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset HahnSeries PowerSeries Real
open scoped Pointwise Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Series Truncation and Finite `z`-Support Evaluation -/

/-- Finite truncation of a `ComplexDulacSeries` retaining only exponential terms with
exponent $\alpha \le T$, using the same finite generator set `S`. -/
def ComplexDulacSeries.truncSeries (s : ComplexDulacSeries) (T : ℝ) : ComplexDulacSeries where
  linCoeff := s.linCoeff
  linCoeff_pos := s.linCoeff_pos
  constCoeff := s.constCoeff
  polyCoeff α := if α ≤ T then s.polyCoeff α else 0
  exists_finset_gens := by
    rcases s.exists_finset_gens with ⟨S, hSpos, hSmem⟩
    refine ⟨S, hSpos, fun α hα ↦ hSmem α ?_⟩
    by_cases h : α ≤ T <;> simp_all

/-- Definitional formula for `(s.truncSeries T).linCoeff`. -/
@[simp] theorem ComplexDulacSeries.truncSeries_linCoeff (s : ComplexDulacSeries) (T : ℝ) :
    (s.truncSeries T).linCoeff = s.linCoeff := by
  unfold ComplexDulacSeries.truncSeries; rfl

/-- Definitional formula for `(s.truncSeries T).constCoeff`. -/
@[simp] theorem ComplexDulacSeries.truncSeries_constCoeff (s : ComplexDulacSeries) (T : ℝ) :
    (s.truncSeries T).constCoeff = s.constCoeff := by
  unfold ComplexDulacSeries.truncSeries; rfl

/-- Definitional formula for `(s.truncSeries T).polyCoeff`. -/
@[simp] theorem ComplexDulacSeries.truncSeries_polyCoeff (s : ComplexDulacSeries) (T α : ℝ) :
    (s.truncSeries T).polyCoeff α = if α ≤ T then s.polyCoeff α else 0 := by
  unfold ComplexDulacSeries.truncSeries; rfl

/-- Active exponents of `s.truncSeries T` up to $\nu$ equal `s.supportLE (min T ν)`. -/
theorem ComplexDulacSeries.supportLE_truncSeries (s : ComplexDulacSeries) (T ν : ℝ) :
    (s.truncSeries T).supportLE ν = s.supportLE (min T ν) := by
  ext α; simp only [ComplexDulacSeries.mem_supportLE_iff, ComplexDulacSeries.truncSeries_polyCoeff,
    le_min_iff]
  split_ifs with h
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  · exact ⟨fun ⟨h0, _⟩ ↦ absurd rfl h0, fun ⟨_, h1, _⟩ ↦ absurd h1 h⟩

/-- Evaluating a truncated `ComplexDulacSeries` at $\nu$ equals `s.evalTrunc (min T ν)`. -/
theorem ComplexDulacSeries.evalTrunc_truncSeries (s : ComplexDulacSeries) (T ν : ℝ) (ζ : ℂ) :
    (s.truncSeries T).evalTrunc ν ζ = s.evalTrunc (min T ν) ζ := by
  rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def,
    ComplexDulacSeries.truncSeries_linCoeff, ComplexDulacSeries.truncSeries_constCoeff,
    ComplexDulacSeries.supportLE_truncSeries]
  congr 1; refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαT : α ≤ T := ((ComplexDulacSeries.mem_supportLE_iff.mp hα).2).trans (min_le_left T ν)
  simp [hαT]

/-- Evaluating `(s.truncSeries T)` at $\nu \ge T$ recovers `s.evalTrunc T`. -/
theorem ComplexDulacSeries.evalTrunc_truncSeries_of_le (s : ComplexDulacSeries) {T ν : ℝ}
    (hTν : T ≤ ν) (ζ : ℂ) : (s.truncSeries T).evalTrunc ν ζ = s.evalTrunc T ζ := by
  rw [ComplexDulacSeries.evalTrunc_truncSeries, min_eq_left hTν]

/-- Evaluating `(s.truncSeries T)` at `T` equals `s.evalTrunc T`. -/
@[simp] theorem ComplexDulacSeries.evalTrunc_truncSeries_self (s : ComplexDulacSeries) (T : ℝ)
    (ζ : ℂ) : (s.truncSeries T).evalTrunc T ζ = s.evalTrunc T ζ :=
  s.evalTrunc_truncSeries_of_le le_rfl ζ

/-- Finite-sum decomposition of `(s.truncSeries T).toLogTransseries` in `LogTransseries`. -/
theorem toLogTransseries_truncSeries_eq (s : ComplexDulacSeries) (T : ℝ) :
    (s.truncSeries T).toLogTransseries =
      (s.linCoeff : ℂ) • zetaMonomial + HahnSeries.C s.constCoeff +
        ∑ α ∈ s.supportLE T,
          zMonomial α.toNNReal * Polynomial.aeval zetaMonomial (s.polyCoeff α) := by
  let rhs : LogTransseries := (s.linCoeff : ℂ) • zetaMonomial + HahnSeries.C s.constCoeff +
    ∑ α ∈ s.supportLE T, zMonomial α.toNNReal * Polynomial.aeval zetaMonomial (s.polyCoeff α)
  have hpb_rhs : HasPolyBlocks rhs := hasPolyBlocks_add
    (hasPolyBlocks_add (hasPolyBlocks_smul _ hasPolyBlocks_zetaMonomial) (hasPolyBlocks_C _))
    (hasPolyBlocks_sum_zMonomial_mul_aeval _ _ _)
  refine eq_of_hasPolyBlocks_of_blockPoly_eq (hasPolyBlocks_toLogTransseries _) hpb_rhs fun γ ↦ ?_
  have hlin_blk : blockPoly ((s.linCoeff : ℂ) • zetaMonomial) γ =
      if γ = 0 then (s.linCoeff : ℂ) • Polynomial.X else 0 := by
    rw [blockPoly_smul, show blockPoly zetaMonomial γ = if γ = 0 then Polynomial.X else 0 from by
      simpa [zMonomial_zero] using blockPoly_zMonomial_mul_aeval (0 : NNReal) Polynomial.X γ]
    split_ifs <;> simp
  have hc_blk : blockPoly (HahnSeries.C s.constCoeff) γ =
      if γ = 0 then Polynomial.C s.constCoeff else 0 := by
    simpa [zMonomial_zero, HahnSeries.algebraMap_apply] using
      blockPoly_zMonomial_mul_aeval (0 : NNReal) (Polynomial.C s.constCoeff) γ
  have hrhs_blk : blockPoly rhs γ =
      (if γ = 0 then (s.linCoeff : ℂ) • Polynomial.X else 0) +
        (if γ = 0 then Polynomial.C s.constCoeff else 0) +
        if γ = 0 then 0 else if (γ : ℝ) ≤ T then s.polyCoeff (γ : ℝ) else 0 := by
    dsimp only [rhs]; rw [blockPoly_add, blockPoly_add, hlin_blk, hc_blk, blockPoly_sum_trunc]
  have hl_blk : blockPoly (s.truncSeries T).toLogTransseries γ =
      if γ = 0 then Polynomial.C s.constCoeff + (s.linCoeff : ℂ) • Polynomial.X
      else if (γ : ℝ) ≤ T then s.polyCoeff (γ : ℝ) else 0 := by
    ext d; rw [coeff_blockPoly, ComplexDulacSeries.coeff_toLogTransseries]
    by_cases h0 : γ = 0
    · subst h0; simp only [↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      cases d with
      | zero => simp
      | succ d =>
        cases d with
        | zero => simp
        | succ d => rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · simp only [h0, ↓reduceIte, ComplexDulacSeries.truncSeries_polyCoeff,
        Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d), Int.neg_neg, Int.toNat_natCast]
  rw [hl_blk, hrhs_blk]; split_ifs <;> simp [add_comm]

/-- Any truncated Dulac series `(s.truncSeries T).toLogTransseries` belongs to `finZSubalg`. -/
theorem truncSeries_mem_finZ (s : ComplexDulacSeries) (T : ℝ) :
    (s.truncSeries T).toLogTransseries ∈ finZSubalg := by
  rw [toLogTransseries_truncSeries_eq]
  refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ zetaMonomial_mem_finZ _)
    ?_) (Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.mul_mem _ (zMonomial_mem_finZ _)
      (finZ_aeval_mem zetaMonomial_mem_finZ _))
  simpa [HahnSeries.algebraMap_apply] using finZSubalg.algebraMap_mem s.constCoeff

/-- `evalAlgHom ζ` evaluates `(s.truncSeries T).toLogTransseries` to `s.evalTrunc T ζ`. -/
theorem evalAlgHom_truncSeries (s : ComplexDulacSeries) (T : ℝ) (ζ : ℂ) :
    evalAlgHom ζ ⟨(s.truncSeries T).toLogTransseries, truncSeries_mem_finZ s T⟩ =
      s.evalTrunc T ζ := by
  have h1 : (⟨(s.truncSeries T).toLogTransseries, truncSeries_mem_finZ s T⟩ : finZSubalg) =
      (s.linCoeff : ℂ) • ⟨zetaMonomial, zetaMonomial_mem_finZ⟩ +
        algebraMap ℂ finZSubalg s.constCoeff +
        ∑ α ∈ s.supportLE T, ⟨zMonomial α.toNNReal, zMonomial_mem_finZ _⟩ *
          Polynomial.aeval ⟨zetaMonomial, zetaMonomial_mem_finZ⟩ (s.polyCoeff α) := by
    ext; simp [toLogTransseries_truncSeries_eq, HahnSeries.algebraMap_apply]
  rw [h1, map_add, map_add, map_smul, evalAlgHom_zetaMonomial, AlgHom.commutes, map_sum,
    ComplexDulacSeries.evalTrunc_def]
  congr 1; refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [map_mul, evalAlgHom_zMonomial, ← Polynomial.aeval_algHom_apply, evalAlgHom_zetaMonomial,
    Real.coe_toNNReal α (s.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp
      hα).1).le]
  simp [mul_comm]

/-- Exponential tail of `(s.truncSeries T).toLogTransseries` when `s.linCoeff = 1`. -/
theorem expTail_truncSeries_eq (s : ComplexDulacSeries) (hs : s.linCoeff = 1) (T : ℝ) :
    expTail (s.truncSeries T).toLogTransseries = ∑ α ∈ s.supportLE T,
      zMonomial α.toNNReal * Polynomial.aeval zetaMonomial (s.polyCoeff α) := by
  have hsh : expShift (s.truncSeries T).toLogTransseries = s.constCoeff := by
    rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simp
  rw [expTail_def, hsh, toLogTransseries_truncSeries_eq, hs]; simp; abel

/-! ### 2. Formal Homological Remainder Support Bounds (`Eq3`–`Eq5`) -/

private lemma hasZSupportIn_sub_truncSeries_gt (s : ComplexDulacSeries) (T : ℝ) :
    HasZSupportIn {a : ℝ | T < a} (s.toLogTransseries - (s.truncSeries T).toLogTransseries) :=
  hasZSupportIn_iff.mpr fun idx hidx ↦ by
    rw [HahnSeries.mem_support,
      show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
      HahnSeries.coeff_sub, ComplexDulacSeries.coeff_toLogTransseries,
      ComplexDulacSeries.coeff_toLogTransseries] at hidx
    by_cases h0 : (ofLex idx).1 = 0
    · simp [h0] at hidx
    · simp only [h0, ↓reduceIte, ComplexDulacSeries.truncSeries_polyCoeff] at hidx
      split_ifs at hidx with hk hle
      · simp at hidx
      · exact not_le.mp hle
      · simp at hidx

private lemma hasZSupportIn_G_sub_truncSeries (s : ComplexDulacSeries) {S : Finset ℝ}
    (hSmem : ∀ α : ℝ, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) (T : ℝ) :
    HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ))
      (s.toLogTransseries - (s.truncSeries T).toLogTransseries) :=
  hasZSupportIn_iff.mpr fun idx hidx ↦ by
    rw [HahnSeries.mem_support,
      show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
      HahnSeries.coeff_sub, ComplexDulacSeries.coeff_toLogTransseries,
      ComplexDulacSeries.coeff_toLogTransseries] at hidx
    by_cases h0 : (ofLex idx).1 = 0
    · simp [h0] at hidx
    · simp only [h0, ↓reduceIte, ComplexDulacSeries.truncSeries_polyCoeff] at hidx
      split_ifs at hidx with hk hle
      · simp at hidx
      · exact hSmem _ fun hP ↦ hidx (by simp [hP])
      · simp at hidx

private lemma hasZSupportIn_G0_toLogTransseries (s : ComplexDulacSeries) {S : Finset ℝ}
    (hSmem : ∀ α : ℝ, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) :
    HasZSupportIn (AddSubmonoid.closure (S : Set ℝ)) s.toLogTransseries :=
  hasZSupportIn_iff.mpr fun idx hidx ↦ by
    rw [HahnSeries.mem_support,
      show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
      ComplexDulacSeries.coeff_toLogTransseries] at hidx
    by_cases h0 : (ofLex idx).1 = 0
    · rw [h0, NNReal.coe_zero]; exact AddSubmonoid.zero_mem _
    · simp only [h0, ↓reduceIte] at hidx; split_ifs at hidx with hk
      · exact mem_G0_of_G (hSmem _ fun hP ↦ hidx (by simp [hP]))
      · exact (hidx rfl).elim

private lemma hasZSupportIn_G_expTail (s : ComplexDulacSeries) (hs : s.linCoeff = 1)
    {S : Finset ℝ} (hSmem : ∀ α : ℝ, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) :
    HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ)) (expTail s.toLogTransseries) := by
  have heq : expTail s.toLogTransseries =
      s.toLogTransseries - (s.linCoeff : ℂ) • zetaMonomial - HahnSeries.C s.constCoeff := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries, hs]; simp
  refine hasZSupportIn_iff.mpr fun idx hidx ↦ ?_
  rw [heq, HahnSeries.mem_support,
    show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
    HahnSeries.coeff_sub, HahnSeries.coeff_sub, ComplexDulacSeries.coeff_toLogTransseries,
    HahnSeries.coeff_smul, smul_eq_mul, zetaMonomial_coeff, HahnSeries.C_apply,
    HahnSeries.coeff_single] at hidx
  by_cases hα : (ofLex idx).1 = 0
  · simp only [hα, ↓reduceIte] at hidx; split_ifs at hidx <;> simp_all
  · have h1 : toLex ((ofLex idx).1, (ofLex idx).2) ≠ toLex ((0 : NNReal), (-1 : ℤ)) := fun h ↦
      hα (congrArg (fun x : LogExpIdx ↦ (ofLex x).1) h)
    have h0 : toLex ((ofLex idx).1, (ofLex idx).2) ≠ 0 := fun h ↦
      hα (by simpa [ofLex_zero] using congrArg (fun x : LogExpIdx ↦ (ofLex x).1) h)
    simp only [hα, ↓reduceIte, h1, h0, mul_zero, sub_zero] at hidx
    split_ifs at hidx with hk
    · exact hSmem _ fun hP ↦ hidx (by simp [hP])
    · exact (hidx rfl).elim

private lemma evalExpTerm_closure_G0 (s : ComplexDulacSeries) (hs1 : s.linCoeff = 1)
    {S : Finset ℝ} (hSs : ∀ α, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ))
    {b : LogExpIdx}
    (hb : b ∈ AddSubmonoid.closure ((expTail s.toLogTransseries).support ∪
      (logRecipTail s.toLogTransseries).support)) :
    ((ofLex b).1 : ℝ) ∈ AddSubmonoid.closure (S : Set ℝ) := by
  induction hb using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx1 | hx2
    · exact mem_G0_of_G (hasZSupportIn_iff.mp (hasZSupportIn_G_expTail s hs1 hSs) x hx1)
    · rw [logRecipTail_def] at hx2
      obtain ⟨a, ha, c, hc, rfl⟩ := HahnSeries.support_mul_subset hx2
      rw [ellMonomial_def] at ha; rw [HahnSeries.eq_of_mem_support_single ha]
      change (0 : ℝ) + ((ofLex c).1 : ℝ) ∈ _; rw [zero_add]
      rcases HahnSeries.support_add_subset _ _ hc with hC | hε
      · rw [HahnSeries.C_apply] at hC; rw [HahnSeries.eq_of_mem_support_single hC]; simp
      · exact mem_G0_of_G (hasZSupportIn_iff.mp (hasZSupportIn_G_expTail s hs1 hSs) c hε)
  | zero => simp
  | add _ _ _ _ hx hy => exact AddSubmonoid.add_mem _ hx hy

private lemma hasZSupport_compExp_of_sub (s : ComplexDulacSeries) (hs1 : s.linCoeff = 1)
    {S : Finset ℝ} (hSs : ∀ α, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ))
    {T : ℝ} {ψ : LogTransseries} (hgt : HasZSupportIn {a : ℝ | T < a} ψ)
    (hG : HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ)) ψ) :
    HasZSupportIn {a : ℝ | T < a} (compExp ψ s.toLogTransseries) ∧
      HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ)) (compExp ψ s.toLogTransseries) := by
  have hF_pos : 0 < (expTail s.toLogTransseries).orderTop := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simpa using orderTop_toLogTransseries_sub_pos hs1
  refine ⟨hasZSupportIn_iff.mpr fun idx hidx ↦ ?_, hasZSupportIn_iff.mpr fun idx hidx ↦ ?_⟩
  · rw [HahnSeries.mem_support, coeff_compExp hF_pos] at hidx
    have hex : ∃ i, ψ.coeff i * (evalExpTerm s.toLogTransseries i).coeff idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hidx (finsum_eq_zero_of_forall_eq_zero hall)
    rcases hex with ⟨i, hi⟩
    have hle :=
      le_of_mem_evalExpTerm_support hF_pos (Function.mem_support.mpr (right_ne_zero_of_mul hi))
    have hgi : T < ((ofLex i).1 : ℝ) :=
      hasZSupportIn_iff.mp hgt i (Function.mem_support.mpr (left_ne_zero_of_mul hi))
    exact lt_of_lt_of_le hgi ((Prod.Lex.le_iff.mp hle).elim (·.le) (·.1.le))
  · rw [HahnSeries.mem_support, coeff_compExp hF_pos] at hidx
    have hex : ∃ i, ψ.coeff i * (evalExpTerm s.toLogTransseries i).coeff idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hidx (finsum_eq_zero_of_forall_eq_zero hall)
    rcases hex with ⟨i, hi⟩
    obtain ⟨b, hb, rfl⟩ := evalExpTerm_support_subset hF_pos i
      (Function.mem_support.mpr (right_ne_zero_of_mul hi))
    exact add_mem_G_of_G0
      (hasZSupportIn_iff.mp hG i (Function.mem_support.mpr (left_ne_zero_of_mul hi)))
      (evalExpTerm_closure_G0 s hs1 hSs hb)

private lemma hasZSupportIn_compExp_trunc_diff_term {A B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A)
    {s : ComplexDulacSeries} (hs1 : s.linCoeff = 1) (T : ℝ)
    (hFnF_A : HasZSupportIn A ((s.truncSeries T).toLogTransseries - s.toLogTransseries))
    (hF_B : HasZSupportIn B s.toLogTransseries)
    (hFn_B : HasZSupportIn B (s.truncSeries T).toLogTransseries)
    (htail_F : HasZSupportIn B (expTail s.toLogTransseries))
    (htail_Fn : HasZSupportIn B (expTail (s.truncSeries T).toLogTransseries))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_A : ∀ b ∈ A, γ + b ∈ A) (P : Polynomial ℂ) :
    HasZSupportIn A (zMonomial γ.toNNReal *
      (PowerSeries.heval (-((γ.toNNReal : ℝ) : ℂ) •
          expTail (s.truncSeries T).toLogTransseries) (PowerSeries.exp ℂ) *
          Polynomial.aeval (s.truncSeries T).toLogTransseries P -
        PowerSeries.heval (-((γ.toNNReal : ℝ) : ℂ) •
          expTail s.toLogTransseries) (PowerSeries.exp ℂ) *
          Polynomial.aeval s.toLogTransseries P)) := by
  let F := s.toLogTransseries; let Fn := (s.truncSeries T).toLogTransseries
  have hF_pos : 0 < (expTail F).orderTop := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simpa using orderTop_toLogTransseries_sub_pos hs1
  have hFn_pos : 0 < (expTail Fn).orderTop := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]
    simpa using orderTop_toLogTransseries_sub_pos (s := s.truncSeries T) (by simp [hs1])
  have hsh_F : expShift F = s.constCoeff := by
    rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simp
  have hsh_Fn : expShift Fn = s.constCoeff := by
    rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simp
  let c : ℂ := -((γ.toNNReal : ℝ) : ℂ)
  have hH : HasZSupportIn A (PowerSeries.heval (c • expTail Fn) (PowerSeries.exp ℂ) -
      PowerSeries.heval (c • expTail F) (PowerSeries.exp ℂ)) :=
    hasZSupportIn_heval_exp_sub_of h0 hBB hAB (orderTop_smul_pos hFn_pos c)
      (orderTop_smul_pos hF_pos c) (hasZSupportIn_smul c htail_Fn) (hasZSupportIn_smul c htail_F)
      (by rw [← smul_sub, expTail_def, expTail_def, hsh_Fn, hsh_F]
          exact hasZSupportIn_smul c (by simpa [sub_sub_sub_cancel_right] using hFnF_A))
  have hA := hasZSupportIn_aeval_sub_of h0 hBB hAB hFn_B hF_B hFnF_A P
  have hdiff_A : HasZSupportIn A
      (PowerSeries.heval (c • expTail Fn) (PowerSeries.exp ℂ) * Polynomial.aeval Fn P -
        PowerSeries.heval (c • expTail F) (PowerSeries.exp ℂ) * Polynomial.aeval F P) := by
    rw [show PowerSeries.heval (c • expTail Fn) (PowerSeries.exp ℂ) * Polynomial.aeval Fn P -
        PowerSeries.heval (c • expTail F) (PowerSeries.exp ℂ) * Polynomial.aeval F P =
        (PowerSeries.heval (c • expTail Fn) (PowerSeries.exp ℂ) -
          PowerSeries.heval (c • expTail F) (PowerSeries.exp ℂ)) * Polynomial.aeval Fn P +
        PowerSeries.heval (c • expTail F) (PowerSeries.exp ℂ) *
          (Polynomial.aeval Fn P - Polynomial.aeval F P) by ring]
    exact hasZSupportIn_add
      (hasZSupportIn_mul_of hAB hH (hasZSupportIn_aeval_of h0 hBB hFn_B _))
      (hasZSupportIn_mul_of (fun a ha b hb ↦ by rw [add_comm]; exact hAB b hb a ha)
        (hasZSupportIn_heval_of h0 hBB (orderTop_smul_pos hF_pos c)
          (hasZSupportIn_smul c htail_F) _) hA)
  refine hasZSupportIn_iff.mpr fun idx hidx ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hidx
  rw [zMonomial_def] at ha; rw [HahnSeries.eq_of_mem_support_single ha]
  change (γ.toNNReal : ℝ) + ((ofLex b).1 : ℝ) ∈ A; rw [Real.coe_toNNReal γ hγ0]
  exact hγ_A _ (hasZSupportIn_iff.mp hdiff_A b hb)

private lemma hasZSupportIn_compExp_trunc_diff {A B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A)
    (φ s : ComplexDulacSeries) (hφ1 : φ.linCoeff = 1) (hφ0 : φ.constCoeff = 0)
    (hs1 : s.linCoeff = 1) (T : ℝ) (hφ_A : ∀ γ ∈ φ.supportLE T, ∀ b ∈ A, γ + b ∈ A)
    (hFnF_A : HasZSupportIn A ((s.truncSeries T).toLogTransseries - s.toLogTransseries))
    (hF_B : HasZSupportIn B s.toLogTransseries)
    (hFn_B : HasZSupportIn B (s.truncSeries T).toLogTransseries)
    (htail_F : HasZSupportIn B (expTail s.toLogTransseries))
    (htail_Fn : HasZSupportIn B (expTail (s.truncSeries T).toLogTransseries)) :
    HasZSupportIn A (compExp (φ.truncSeries T).toLogTransseries
        (s.truncSeries T).toLogTransseries -
      compExp (φ.truncSeries T).toLogTransseries s.toLogTransseries) := by
  let Φn := (φ.truncSeries T).toLogTransseries
  let F := s.toLogTransseries; let Fn := (s.truncSeries T).toLogTransseries
  have hF_pos : 0 < (expTail F).orderTop := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simpa using orderTop_toLogTransseries_sub_pos hs1
  have hFn_pos : 0 < (expTail Fn).orderTop := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]
    simpa using orderTop_toLogTransseries_sub_pos (s := s.truncSeries T) (by simp [hs1])
  have hsh_F : expShift F = s.constCoeff := by
    rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simp
  have hsh_Fn : expShift Fn = s.constCoeff := by
    rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simp
  have hΦn_eq : Φn = zetaMonomial + ∑ γ ∈ φ.supportLE T,
      zMonomial γ.toNNReal * Polynomial.aeval zetaMonomial (φ.polyCoeff γ) := by
    dsimp [Φn]; rw [toLogTransseries_truncSeries_eq, hφ1, hφ0, map_zero, add_zero,
      Complex.ofReal_one, one_smul]
  rw [show compExp Φn Fn - compExp Φn F = (Fn - F) + ∑ γ ∈ φ.supportLE T,
      Complex.exp (-(γ.toNNReal : ℂ) * s.constCoeff) • (zMonomial γ.toNNReal *
        (PowerSeries.heval (-((γ.toNNReal : ℝ) : ℂ) • expTail Fn) (PowerSeries.exp ℂ) *
            Polynomial.aeval Fn (φ.polyCoeff γ) -
          PowerSeries.heval (-((γ.toNNReal : ℝ) : ℂ) • expTail F) (PowerSeries.exp ℂ) *
            Polynomial.aeval F (φ.polyCoeff γ))) by
    rw [hΦn_eq, compExp_add, compExp_add, compExp_zeta hFn_pos, compExp_zeta hF_pos,
      compExp_sum _ _ hFn_pos, compExp_sum _ _ hF_pos, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [compExp_zMonomial_mul_aeval _ _ hFn_pos, compExp_zMonomial_mul_aeval _ _ hF_pos,
      hsh_Fn, hsh_F, ← smul_sub, mul_assoc (zMonomial γ.toNNReal),
      mul_assoc (zMonomial γ.toNNReal), ← mul_sub]]
  refine hasZSupportIn_add hFnF_A (hasZSupportIn_sum _ _ fun γ hγ ↦ hasZSupportIn_smul _ ?_)
  exact hasZSupportIn_compExp_trunc_diff_term h0 hBB hAB hs1 T hFnF_A hF_B hFn_B htail_F htail_Fn
    (φ.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1).le
    (hφ_A γ hγ) (φ.polyCoeff γ)

private lemma compExp_truncSeries_diff_eq (s φ : ComplexDulacSeries)
    (hcomp : compExp φ.toLogTransseries s.toLogTransseries =
      φ.toLogTransseries + HahnSeries.C s.constCoeff) (T : ℝ) :
    compExp (φ.truncSeries T).toLogTransseries (s.truncSeries T).toLogTransseries -
      (φ.truncSeries T).toLogTransseries - HahnSeries.C s.constCoeff =
      (compExp (φ.truncSeries T).toLogTransseries (s.truncSeries T).toLogTransseries -
        compExp (φ.truncSeries T).toLogTransseries s.toLogTransseries) -
      compExp (φ.toLogTransseries - (φ.truncSeries T).toLogTransseries) s.toLogTransseries +
      (φ.toLogTransseries - (φ.truncSeries T).toLogTransseries) := by
  rw [compExp_sub φ.toLogTransseries (φ.truncSeries T).toLogTransseries s.toLogTransseries, hcomp]
  abel

private lemma compExp_truncSeries_hasZSupportIn_gt (s φ : ComplexDulacSeries)
    (hs1 : s.linCoeff = 1) (hφ1 : φ.linCoeff = 1) (hφ0 : φ.constCoeff = 0)
    (hcomp : compExp φ.toLogTransseries s.toLogTransseries =
      φ.toLogTransseries + HahnSeries.C s.constCoeff) (T : ℝ) :
    HasZSupportIn {a : ℝ | T < a}
      (compExp (φ.truncSeries T).toLogTransseries (s.truncSeries T).toLogTransseries -
        (φ.truncSeries T).toLogTransseries - HahnSeries.C s.constCoeff) := by
  have hFnF_gt : HasZSupportIn {a : ℝ | T < a}
      ((s.truncSeries T).toLogTransseries - s.toLogTransseries) := by
    rw [← neg_sub s.toLogTransseries (s.truncSeries T).toLogTransseries]
    exact hasZSupportIn_neg (hasZSupportIn_sub_truncSeries_gt s T)
  have hP1_gt := hasZSupportIn_compExp_trunc_diff (A := {a : ℝ | T < a}) (B := {a : ℝ | 0 ≤ a})
    (by norm_num : (0 : ℝ) ∈ {a : ℝ | 0 ≤ a})
    (fun _ (ha : 0 ≤ _) _ (hb : 0 ≤ _) ↦ add_nonneg ha hb)
    (fun _ (ha : T < _) _ (hb : 0 ≤ _) ↦ by change T < _; linarith only [ha, hb])
    φ s hφ1 hφ0 hs1 T
    (fun γ hγ b hb ↦ by
      have := (φ.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1).le
      change T < γ + b; linarith only [this, show T < b from hb])
    hFnF_gt (hasZSupportIn_nonneg _) (hasZSupportIn_nonneg _) (hasZSupportIn_nonneg _)
    (hasZSupportIn_nonneg _)
  have hP3_gt := hasZSupportIn_sub_truncSeries_gt φ T
  have hP2_gt : HasZSupportIn {a : ℝ | T < a}
      (compExp (φ.toLogTransseries - (φ.truncSeries T).toLogTransseries) s.toLogTransseries) := by
    have hF_pos : 0 < (expTail s.toLogTransseries).orderTop := by
      rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
        ComplexDulacSeries.coeff_toLogTransseries]
      simpa using orderTop_toLogTransseries_sub_pos hs1
    refine hasZSupportIn_iff.mpr fun idx hidx ↦ ?_
    rw [HahnSeries.mem_support, coeff_compExp hF_pos] at hidx
    have hex : ∃ i, (φ.toLogTransseries - (φ.truncSeries T).toLogTransseries).coeff i *
        (evalExpTerm s.toLogTransseries i).coeff idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hidx (finsum_eq_zero_of_forall_eq_zero hall)
    rcases hex with ⟨i, hi⟩
    have hle :=
      le_of_mem_evalExpTerm_support hF_pos (Function.mem_support.mpr (right_ne_zero_of_mul hi))
    have hgi : T < ((ofLex i).1 : ℝ) :=
      hasZSupportIn_iff.mp hP3_gt i (Function.mem_support.mpr (left_ne_zero_of_mul hi))
    exact lt_of_lt_of_le hgi ((Prod.Lex.le_iff.mp hle).elim (·.le) (·.1.le))
  rw [compExp_truncSeries_diff_eq s φ hcomp T]
  exact hasZSupportIn_add (hasZSupportIn_sub hP1_gt hP2_gt) hP3_gt

private lemma compExp_truncSeries_hasZSupportIn_G (s φ : ComplexDulacSeries)
    (hs1 : s.linCoeff = 1) (hφ1 : φ.linCoeff = 1) (hφ0 : φ.constCoeff = 0)
    (hcomp : compExp φ.toLogTransseries s.toLogTransseries =
      φ.toLogTransseries + HahnSeries.C s.constCoeff) (T : ℝ)
    {S : Finset ℝ}
    (hSφ_sub : ∀ α, φ.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ))
    (hSs_sub : ∀ α, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) :
    HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ))
      (compExp (φ.truncSeries T).toLogTransseries (s.truncSeries T).toLogTransseries -
        (φ.truncSeries T).toLogTransseries - HahnSeries.C s.constCoeff) := by
  have hfn_sub : ∀ α, (s.truncSeries T).polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ) :=
    fun α hα ↦ hSs_sub α (by by_cases h : α ≤ T <;> simp_all)
  have hFnF_G : HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ))
      ((s.truncSeries T).toLogTransseries - s.toLogTransseries) := by
    rw [← neg_sub s.toLogTransseries (s.truncSeries T).toLogTransseries]
    exact hasZSupportIn_neg (hasZSupportIn_G_sub_truncSeries s hSs_sub T)
  have hP1_G := hasZSupportIn_compExp_trunc_diff (A := AddSubsemigroup.closure (S : Set ℝ))
    (B := AddSubmonoid.closure (S : Set ℝ)) (AddSubmonoid.zero_mem _)
    (fun _ ha _ hb ↦ AddSubmonoid.add_mem _ ha hb) (fun _ ha _ hb ↦ add_mem_G_of_G0 ha hb)
    φ s hφ1 hφ0 hs1 T (fun γ hγ b hb ↦ AddSubsemigroup.add_mem _
      (hSφ_sub γ (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1) hb)
    hFnF_G
    (hasZSupportIn_G0_toLogTransseries s hSs_sub)
    (hasZSupportIn_G0_toLogTransseries (s.truncSeries T) hfn_sub)
    (hasZSupportIn_iff.mpr fun i h ↦
      mem_G0_of_G (hasZSupportIn_iff.mp (hasZSupportIn_G_expTail s hs1 hSs_sub) i h))
    (hasZSupportIn_iff.mpr fun i h ↦
      mem_G0_of_G (hasZSupportIn_iff.mp (hasZSupportIn_G_expTail _ (by simp [hs1]) hfn_sub) i h))
  have hP3_gt := hasZSupportIn_sub_truncSeries_gt φ T
  have hP3_G := hasZSupportIn_G_sub_truncSeries φ hSφ_sub T
  have hP2 := hasZSupport_compExp_of_sub s hs1 hSs_sub hP3_gt hP3_G
  rw [compExp_truncSeries_diff_eq s φ hcomp T]
  exact hasZSupportIn_add (hasZSupportIn_sub hP1_G hP2.2) hP3_G

private lemma exists_common_finset_gens (s φ : ComplexDulacSeries) :
    ∃ S : Finset ℝ, (∀ g ∈ S, 0 < g) ∧
      (∀ α, φ.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) ∧
      (∀ α, s.polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)) := by
  classical
  rcases φ.exists_finset_gens with ⟨Sφ, hSφ_pos, hSφ_mem⟩
  rcases s.exists_finset_gens with ⟨Ss, hSs_pos, hSs_mem⟩
  refine ⟨Sφ ∪ Ss, fun g hg ↦ (Finset.mem_union.mp hg).elim (hSφ_pos g) (hSs_pos g),
    fun α hα ↦ AddSubsemigroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)
      (hSφ_mem α hα),
    fun α hα ↦ AddSubsemigroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_right)
      (hSs_mem α hα)⟩

private lemma compExp_truncSeries_sub_support_gt_aux (s φ : ComplexDulacSeries)
    (hs1 : s.linCoeff = 1) (hφ1 : φ.linCoeff = 1) (hφ0 : φ.constCoeff = 0)
    (hcomp : compExp φ.toLogTransseries s.toLogTransseries =
      φ.toLogTransseries + HahnSeries.C s.constCoeff) (T : ℝ) :
    ∃ μ > 0, ∀ idx ∈ (compExp (φ.truncSeries T).toLogTransseries
        (s.truncSeries T).toLogTransseries -
        (φ.truncSeries T).toLogTransseries - HahnSeries.C s.constCoeff).support,
      T + 2 * μ < (ofLex idx).1 := by
  rcases exists_common_finset_gens s φ with ⟨S, hS_pos, hSφ_sub, hSs_sub⟩
  have hR_gt := compExp_truncSeries_hasZSupportIn_gt s φ hs1 hφ1 hφ0 hcomp T
  have hR_G := compExp_truncSeries_hasZSupportIn_G s φ hs1 hφ1 hφ0 hcomp T hSφ_sub hSs_sub
  rcases exists_gap_of_hasZSupport_closure hS_pos hR_gt hR_G with ⟨μ, hμ, hgap⟩
  exact ⟨μ, hμ, fun idx hidx ↦ hasZSupportIn_iff.mp hgap idx hidx⟩

/-- Formal homological remainder support bound (Lemma 4.3, `Eq3`–`Eq5`):
for $\widehat{\varphi}_n = \widehat{\varphi}|_{\le T}$ and $\widehat{f}_n = \widehat{f}|_{\le T}$,
every active $z$-exponent of $\widehat{\varphi}_n \circ \widehat{f}_n - \widehat{\varphi}_n - \beta$
exceeds $T + 2\mu$ for some $\mu > 0$. -/
theorem compExp_truncSeries_sub_support_gt (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos)
    (T : ℝ) :
    ∃ μ > 0, ∀ idx ∈ (compExp ((formalDulacLinearization s hs).truncSeries T).toLogTransseries
        (s.truncSeries T).toLogTransseries -
        ((formalDulacLinearization s hs).truncSeries T).toLogTransseries -
        HahnSeries.C s.constCoeff).support,
      T + 2 * μ < (ofLex idx).1 :=
  compExp_truncSeries_sub_support_gt_aux s (formalDulacLinearization s hs)
    (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
    (formalDulacLinearization_linCoeff s hs)
    (formalDulacLinearization_constCoeff s hs)
    (compExp_formalDulacLinearization s hs) T

end Papers.arxiv_2109_00284
