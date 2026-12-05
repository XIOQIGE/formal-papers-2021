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

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.RingTheory.HahnSeries.HEval
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Papers.arxiv_2109_00284.Defs

/-!
# Complex Logarithmic and Exponential Transseries `L₁(ℂ)`

Logarithmic transseries $\mathcal{L}_1(\mathbb{C}) = \mathbb{C}\llbracket \mathbb{R}_{\ge 0}
\times_{\mathrm{lex}} \mathbb{Z} \rrbracket$, exponential-logarithmic chart equivalence,
polynomial blocks, and formal composition `compExp` for Section 4.1 of *Linearization of complex
hyperbolic Dulac germs* (`arXiv:2109.00284`).

## Source correspondence

* Section 4.1 (`main.tex`, lines 989–1050).
-/

public section

noncomputable section

open Complex Finset HahnSeries PowerSeries
open scoped Pointwise

namespace Papers.arxiv_2109_00284

/-! ### 1. Logarithmic Transseries `L₁(ℂ)` and Exponential Transseries -/

/-- Index monoid $\mathbb{R}_{\ge 0} \times_{\mathrm{lex}} \mathbb{Z}$ for $\mathcal{L}_1$. -/
abbrev LogExpIdx : Type := Lex (NNReal × ℤ)
/-- Complex logarithmic transseries $\mathcal{L}_1(\mathbb{C})$. -/
abbrev LogTransseries : Type := HahnSeries LogExpIdx ℂ

/-- The infinite variable $\zeta = -\log z = \boldsymbol{\ell}_1^{-1}$. -/
def zetaMonomial : LogTransseries := HahnSeries.single (toLex ((0 : NNReal), (-1 : ℤ))) 1
theorem zetaMonomial_def :
    zetaMonomial = HahnSeries.single (toLex ((0 : NNReal), (-1 : ℤ))) 1 := by
  unfold zetaMonomial; rfl
@[simp] theorem zetaMonomial_coeff (idx : LogExpIdx) :
    zetaMonomial.coeff idx = if idx = toLex ((0 : NNReal), (-1 : ℤ)) then 1 else 0 := by
  classical rw [zetaMonomial_def, HahnSeries.coeff_single]; split_ifs <;> simp
@[simp] theorem orderTop_zetaMonomial : zetaMonomial.orderTop =
    ((toLex ((0 : NNReal), (-1 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) := by
  rw [zetaMonomial_def, HahnSeries.orderTop_single one_ne_zero]

/-- The logarithmic monomial $\boldsymbol{\ell}_1^n = \zeta^{-n}$ for $n \in \mathbb{Z}$. -/
def ellMonomial (n : ℤ) : LogTransseries := HahnSeries.single (toLex ((0 : NNReal), n)) 1
theorem ellMonomial_def (n : ℤ) :
    ellMonomial n = HahnSeries.single (toLex ((0 : NNReal), n)) 1 := by unfold ellMonomial; rfl
@[simp] theorem ellMonomial_coeff (n : ℤ) (idx : LogExpIdx) :
    (ellMonomial n).coeff idx = if idx = toLex ((0 : NNReal), n) then 1 else 0 := by
  classical rw [ellMonomial_def, HahnSeries.coeff_single]; split_ifs <;> simp
@[simp] theorem ellMonomial_zero : ellMonomial 0 = 1 := by
  rw [ellMonomial_def]; exact HahnSeries.single_zero_one
@[simp] theorem ellMonomial_neg_one : ellMonomial (-1) = zetaMonomial := by
  unfold ellMonomial zetaMonomial; rfl
@[simp] theorem ellMonomial_mul (m n : ℤ) :
    ellMonomial m * ellMonomial n = ellMonomial (m + n) := by
  rw [ellMonomial_def, ellMonomial_def, ellMonomial_def, HahnSeries.single_mul_single, one_mul]
  exact congrArg (HahnSeries.single · (1 : ℂ)) (ofLex.injective (Prod.ext (zero_add _) rfl))
@[simp] theorem zetaMonomial_pow (d : ℕ) : zetaMonomial ^ d = ellMonomial (-(d : ℤ)) := by
  rw [zetaMonomial_def, ellMonomial_def, HahnSeries.single_pow, one_pow]
  exact congrArg (HahnSeries.single · (1 : ℂ))
    (ofLex.injective (Prod.ext (nsmul_zero _) (by simp [nsmul_eq_mul])))

/-- The exponential monomial $z^\alpha = \exp(-\alpha \zeta)$ for $\alpha \ge 0$. -/
def zMonomial (α : NNReal) : LogTransseries := HahnSeries.single (toLex (α, (0 : ℤ))) 1
theorem zMonomial_def (α : NNReal) :
    zMonomial α = HahnSeries.single (toLex (α, (0 : ℤ))) 1 := by unfold zMonomial; rfl
@[simp] theorem zMonomial_coeff (α : NNReal) (idx : LogExpIdx) :
    (zMonomial α).coeff idx = if idx = toLex (α, (0 : ℤ)) then 1 else 0 := by
  classical rw [zMonomial_def, HahnSeries.coeff_single]; split_ifs <;> simp
@[simp] theorem zMonomial_zero : zMonomial 0 = 1 := by
  rw [zMonomial_def]; exact HahnSeries.single_zero_one
@[simp] theorem zMonomial_mul_ellMonomial (α : NNReal) (k : ℤ) :
    zMonomial α * ellMonomial k = HahnSeries.single (toLex (α, k)) 1 := by
  rw [zMonomial_def, ellMonomial_def, HahnSeries.single_mul_single, one_mul]
  exact congrArg (HahnSeries.single · (1 : ℂ))
    (ofLex.injective (Prod.ext (add_zero _) (zero_add _)))

/-- The Laurent block $R_\alpha(\boldsymbol{\ell}_1) \in \mathbb{C}((\boldsymbol{\ell}_1))$. -/
def blockLaurent (f : LogTransseries) (α : NNReal) : LaurentSeries ℂ := f.toIterate.coeff α
@[simp] theorem coeff_blockLaurent (f : LogTransseries) (α : NNReal) (n : ℤ) :
    (blockLaurent f α).coeff n = f.coeff (toLex (α, n)) := by unfold blockLaurent; rfl

/-- Parabolic transseries in $\mathcal{L}_1(\mathbb{C})$: $\mathrm{ord}=(1,0)$ and $a_{1,0}=1$. -/
def IsParabolicL1 (f : LogTransseries) : Prop :=
  f.orderTop = (toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) ∧ f.leadingCoeff = 1
theorem isParabolicL1_iff {f : LogTransseries} : IsParabolicL1 f ↔
    f.orderTop = (toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) ∧ f.leadingCoeff = 1 := Iff.rfl

/-- Hyperbolic transseries in $\mathcal{L}_1(\mathbb{C})$: $\mathrm{ord}=(1,0)$,
$|a_{1,0}|\ne 1$. -/
def IsHyperbolicL1 (f : LogTransseries) : Prop :=
  f.orderTop = (toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) ∧ ‖f.leadingCoeff‖ ≠ 1
theorem isHyperbolicL1_iff {f : LogTransseries} : IsHyperbolicL1 f ↔
    f.orderTop = (toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) ∧ ‖f.leadingCoeff‖ ≠ 1 := Iff.rfl

/-- Parabolic complex exponential transseries: $0 < \mathrm{ord}(\widehat{f} - \zeta)$. -/
def IsParabolicExpTransseries (f : LogTransseries) : Prop := 0 < (f - zetaMonomial).orderTop
theorem isParabolicExpTransseries_iff {f : LogTransseries} :
    IsParabolicExpTransseries f ↔ 0 < (f - zetaMonomial).orderTop := Iff.rfl

/-- Hyperbolic complex exponential transseries with shift $\beta$ ($\Re(\beta) \ne 0$). -/
def IsHyperbolicExpTransseries (f : LogTransseries) (β : ℂ) : Prop :=
  0 < (f - zetaMonomial - HahnSeries.C β).orderTop ∧ β.re ≠ 0
theorem isHyperbolicExpTransseries_iff {f : LogTransseries} {β : ℂ} :
    IsHyperbolicExpTransseries f β ↔
      0 < (f - zetaMonomial - HahnSeries.C β).orderTop ∧ β.re ≠ 0 := Iff.rfl

section HEvalAux
variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

private lemma heval_orderTop_nonneg {x : HahnSeries Γ ℂ} (hx : 0 < x.orderTop)
    (p : PowerSeries ℂ) : (0 : WithTop Γ) ≤ (PowerSeries.heval x p).orderTop := by
  refine HahnSeries.le_orderTop_iff_forall.mpr fun γ hγ ↦ ?_
  rw [PowerSeries.coeff_heval, finsum_eq_zero_of_forall_eq_zero]; intro n
  simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
    smul_eq_mul, SummableFamily.powers_of_orderTop_pos hx]
  have h0n : (0 : WithTop Γ) ≤ n • x.orderTop := by
    induction n with | zero => simp | succ n ih => rw [succ_nsmul]; exact add_nonneg ih hx.le
  rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le hγ (h0n.trans HahnSeries.orderTop_nsmul_le_orderTop_pow)), mul_zero]

private lemma heval_orderTop_pos_of_cc0 {x : HahnSeries Γ ℂ} (hx : 0 < x.orderTop)
    {p : PowerSeries ℂ} (hp : p.constantCoeff = 0) : 0 < (PowerSeries.heval x p).orderTop :=
  lt_of_le_of_ne (heval_orderTop_nonneg hx p) (Ne.symm (HahnSeries.orderTop_ne_of_coeff_eq_zero
    (by rw [PowerSeries.coeff_heval_zero, hp])))

private lemma ps_coeff_pow_zero {g : PowerSeries ℂ} (hg : g.constantCoeff = 0) :
    ∀ d k : ℕ, k < d → PowerSeries.coeff k (g ^ d) = 0 := by
  intro d; induction d with | zero => intro k hk; omega | succ d ih =>
  intro k hk; rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_zero]; rintro ⟨a, b⟩ hab
  rw [HasAntidiagonal.mem_antidiagonal] at hab; rcases eq_or_ne b 0 with rfl | _
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]
  · rw [ih a (by omega), zero_mul]

private lemma heval_subst {x : HahnSeries Γ ℂ} (hx : 0 < x.orderTop)
    {g : PowerSeries ℂ} (hg : g.constantCoeff = 0) (f : PowerSeries ℂ) :
    PowerSeries.heval (PowerSeries.heval x g) f = PowerSeries.heval x (f.subst g) := by
  ext γ; have hfin := SummableFamily.pow_finite_co_support hx γ
  let N := hfin.toFinset.sup id + 1
  have hN : ∀ k ≥ N, (x ^ k).coeff γ = 0 := fun k hk ↦ by
    by_contra hne; have := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne); dsimp at this; omega
  let P : PowerSeries ℂ :=
    ∑ d ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff d f) * PowerSeries.X ^ d
  let R := f - P; have hsg := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hv_pos := heval_orderTop_pos_of_cc0 hx hg
  have hRc : ∀ d < N, PowerSeries.coeff d R = 0 := fun d hd ↦ by
    simp only [R, P, map_sub, map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single d (fun b _ hbd ↦ by simp [Ne.symm hbd])
      (fun h ↦ (h (Finset.mem_range.mpr hd)).elim)]; simp
  have hvz : ∀ d ≥ N, ((PowerSeries.heval x g) ^ d).coeff γ = 0 := fun d hd ↦ by
    rw [← map_pow, PowerSeries.coeff_heval, finsum_eq_zero_of_forall_eq_zero]; intro k
    simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
      smul_eq_mul, SummableFamily.powers_of_orderTop_pos hx]
    by_cases hk : k < N
    · rw [ps_coeff_pow_zero hg d k (lt_of_lt_of_le hk hd), zero_mul]
    · rw [hN k (not_lt.mp hk), mul_zero]
  have hRl : (PowerSeries.heval (PowerSeries.heval x g) R).coeff γ = 0 := by
    rw [PowerSeries.coeff_heval, finsum_eq_zero_of_forall_eq_zero]; intro d
    simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
      smul_eq_mul, SummableFamily.powers_of_orderTop_pos hv_pos]
    by_cases hd : d < N
    · rw [hRc d hd, zero_mul]
    · rw [hvz d (not_lt.mp hd), mul_zero]
  have hRr : (PowerSeries.heval x (R.subst g)).coeff γ = 0 := by
    rw [PowerSeries.coeff_heval, finsum_eq_zero_of_forall_eq_zero]; intro k
    simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
      smul_eq_mul, SummableFamily.powers_of_orderTop_pos hx]
    by_cases hk : k < N
    · rw [PowerSeries.coeff_subst' hsg, finsum_eq_zero_of_forall_eq_zero, zero_mul]; intro d
      by_cases hd : d < N
      · rw [hRc d hd, zero_smul]
      · rw [ps_coeff_pow_zero hg d k (lt_of_lt_of_le hk (not_lt.mp hd)), smul_zero]
    · rw [hN k (not_lt.mp hk), mul_zero]
  have hPh : PowerSeries.heval (PowerSeries.heval x g) P = PowerSeries.heval x (P.subst g) := by
    simp only [P, map_sum, map_mul, map_pow, ← PowerSeries.coe_substAlgHom hsg,
      PowerSeries.substAlgHom_X, PowerSeries.heval_X _ hv_pos]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
    change _ * _ = PowerSeries.heval x (PowerSeries.C (PowerSeries.coeff d f)) * _
    rw [PowerSeries.heval_C, PowerSeries.heval_C]
  rw [show f = P + R by ring, map_add, HahnSeries.coeff_add, hRl, add_zero,
    PowerSeries.subst_add hsg, map_add, HahnSeries.coeff_add, hRr, add_zero, hPh]
end HEvalAux

/-! #### Equivalence Between Parabolic `L₁(ℂ)` and Parabolic Exponential Transseries -/

private def shiftZOneEmb : LogExpIdx ↪o LogExpIdx where
  toFun idx := toLex ((ofLex idx).1 + 1, (ofLex idx).2)
  inj' a b h := ofLex.injective (Prod.ext (add_right_cancel (congrArg (fun x ↦ (ofLex x).1) h))
    (congrArg (fun x ↦ (ofLex x).2) h))
  map_rel_iff' {a b} := by
    change toLex ((ofLex a).1 + 1, (ofLex a).2) ≤ toLex ((ofLex b).1 + 1, (ofLex b).2) ↔ a ≤ b
    rw [Prod.Lex.le_iff, Prod.Lex.le_iff]; simp

/-- Division by $z = z^1$ on `LogTransseries`, shifting $z$-exponents down by $1$. -/
def divZOne (f : LogTransseries) : LogTransseries where
  coeff idx := f.coeff (shiftZOneEmb idx)
  isPWO_support' := Set.IsWF.isPWO (RelEmbedding.wellFounded
    ({ toFun := fun a ↦ ⟨shiftZOneEmb a.1, a.2⟩
       inj' := fun _ _ h ↦ Subtype.ext (shiftZOneEmb.injective (congrArg Subtype.val h))
       map_rel_iff' := shiftZOneEmb.lt_iff_lt } :
      (fun a b : Function.support (fun idx ↦ f.coeff (shiftZOneEmb idx)) ↦ a.1 < b.1) ↪r
        (fun a b : f.support ↦ a.1 < b.1)) f.isWF_support)
@[simp] theorem coeff_divZOne (f : LogTransseries) (idx : LogExpIdx) :
    (divZOne f).coeff idx = f.coeff (toLex ((ofLex idx).1 + 1, (ofLex idx).2)) := by
  unfold divZOne; rfl

private lemma divZOne_zMonomial_mul (g : LogTransseries) : divZOne (zMonomial 1 * g) = g := by
  ext idx; rw [coeff_divZOne,
    show toLex ((ofLex idx).1 + 1, (ofLex idx).2) = idx + toLex ((1 : NNReal), (0 : ℤ)) from
      ofLex.injective (Prod.ext rfl (add_zero _).symm),
    zMonomial_def, HahnSeries.coeff_single_mul_add, one_mul]

private lemma orderTop_divZOne_nonneg {f : LogTransseries}
    (hf : ((toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) ≤ f.orderTop) :
    (0 : WithTop LogExpIdx) ≤ (divZOne f).orderTop := by
  refine HahnSeries.le_orderTop_iff_forall.mpr fun idx hidx ↦ ?_
  rw [← @WithTop.coe_zero LogExpIdx, WithTop.coe_lt_coe] at hidx; rw [coeff_divZOne]
  rcases Prod.Lex.lt_iff.mp hidx with h1 | ⟨h1, h2⟩
  · exact absurd h1 (not_lt_of_ge (ofLex idx).1.2)
  · have hα : (ofLex idx).1 = 0 := by simpa [ofLex_zero] using h1
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr
      (Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp [hα], by simpa [ofLex_zero] using h2⟩))) hf)

private lemma zMonomial_mul_divZOne {f : LogTransseries}
    (hf : ((toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) ≤ f.orderTop) :
    zMonomial 1 * divZOne f = f := by
  ext idx; by_cases hα : (1 : NNReal) ≤ (ofLex idx).1
  · obtain ⟨β, hβ⟩ := exists_add_of_le hα
    have heq : idx = toLex (β, (ofLex idx).2) + toLex ((1 : NNReal), (0 : ℤ)) :=
      ofLex.injective (Prod.ext (by simpa [add_comm] using hβ) (add_zero _).symm)
    nth_rw 1 [heq]; rw [zMonomial_def, HahnSeries.coeff_single_mul_add, one_mul, coeff_divZOne]
    congr 1; apply ofLex.injective; ext <;> simp [hβ, add_comm]
  · have hlt : idx < toLex ((1 : NNReal), (0 : ℤ)) := Prod.Lex.lt_iff.mpr (Or.inl (not_le.mp hα))
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hf)]
    have h10 : ((toLex ((1 : NNReal), (0 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) =
        (zMonomial 1).orderTop + 0 := by
      rw [zMonomial_def, HahnSeries.orderTop_single one_ne_zero, add_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt)
      ((h10 ▸ add_le_add_right (orderTop_divZOne_nonneg hf) _).trans
        HahnSeries.orderTop_add_le_mul))

private lemma orderTop_divZOne_sub_one_pos {f : LogTransseries} (hf : IsParabolicL1 f) :
    0 < (divZOne f - 1).orderTop := by
  rw [isParabolicL1_iff] at hf; rw [HahnSeries.orderTop_self_sub_one_pos_iff]
  have hf_ne : f ≠ 0 := fun h0 ↦ by have := hf.1; simp [h0] at this
  have h10 : f.coeff (toLex ((1 : NNReal), (0 : ℤ))) = 1 := by
    have hc := HahnSeries.leadingCoeff_of_ne_zero hf_ne; rw [hf.2] at hc
    rw [(WithTop.untop_eq_iff _).mpr hf.1] at hc; exact hc.symm
  have hc0 : (divZOne f).coeff 0 = 1 := by
    rw [coeff_divZOne]; convert h10 using 2; apply ofLex.injective; ext <;> simp
  have ho0 : (divZOne f).orderTop = 0 := le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc0]; exact one_ne_zero))
    (orderTop_divZOne_nonneg hf.1.ge)
  have hne : divZOne f ≠ 0 := fun h0 ↦ by simp [h0] at ho0
  exact ⟨ho0, by rw [HahnSeries.leadingCoeff_of_ne_zero hne, (WithTop.untop_eq_iff _).mpr ho0, hc0]⟩

/-- Parabolic $\mathcal{L}_1(\mathbb{C})$ image $z \exp(-\varepsilon(-\log z))$ of `f`. -/
def l1OfParabolicExp (f : LogTransseries) : LogTransseries :=
  zMonomial 1 * PowerSeries.heval (-(f - zetaMonomial)) (PowerSeries.exp ℂ)
theorem l1OfParabolicExp_def (f : LogTransseries) : l1OfParabolicExp f =
    zMonomial 1 * PowerSeries.heval (-(f - zetaMonomial)) (PowerSeries.exp ℂ) := by
  unfold l1OfParabolicExp; rfl

/-- Parabolic exponential transseries $\zeta - \log(\widehat{f}_1(z) / z)$ of `f₁`. -/
def parabolicExpOfL1 (f₁ : LogTransseries) : LogTransseries :=
  zetaMonomial - PowerSeries.heval (divZOne f₁ - 1) (PowerSeries.logOf (1 + PowerSeries.X))
theorem parabolicExpOfL1_def (f₁ : LogTransseries) : parabolicExpOfL1 f₁ =
    zetaMonomial - PowerSeries.heval (divZOne f₁ - 1) (PowerSeries.logOf (1 + PowerSeries.X)) := by
  unfold parabolicExpOfL1; rfl

theorem isParabolicL1_l1OfParabolicExp {f : LogTransseries} (hf : IsParabolicExpTransseries f) :
    IsParabolicL1 (l1OfParabolicExp f) := by
  rw [isParabolicExpTransseries_iff] at hf; rw [l1OfParabolicExp_def, isParabolicL1_iff]
  have hneg : 0 < (-(f - zetaMonomial)).orderTop := by rw [HahnSeries.orderTop_neg]; exact hf
  have hsub := (HahnSeries.orderTop_self_sub_one_pos_iff _).mp (by
    rw [← map_one (PowerSeries.heval (-(f - zetaMonomial))),
      ← map_sub (PowerSeries.heval (-(f - zetaMonomial))) (PowerSeries.exp ℂ) 1]
    exact heval_orderTop_pos_of_cc0 hneg (by simp))
  rw [HahnSeries.orderTop_mul, HahnSeries.leadingCoeff_mul, zMonomial_def,
    HahnSeries.orderTop_single one_ne_zero, HahnSeries.leadingCoeff_of_single]
  exact ⟨by rw [hsub.1, add_zero], by rw [hsub.2, one_mul]⟩

theorem isParabolicExpTransseries_parabolicExpOfL1 {f₁ : LogTransseries}
    (hf₁ : IsParabolicL1 f₁) : IsParabolicExpTransseries (parabolicExpOfL1 f₁) := by
  rw [isParabolicExpTransseries_iff, parabolicExpOfL1_def]
  have hlog : 0 < (PowerSeries.heval (divZOne f₁ - 1)
      (PowerSeries.logOf (1 + PowerSeries.X))).orderTop := by
    rw [PowerSeries.logOf_one_add_X]
    exact heval_orderTop_pos_of_cc0 (orderTop_divZOne_sub_one_pos hf₁) PowerSeries.constantCoeff_log
  simpa using hlog

theorem parabolicExpOfL1_l1OfParabolicExp {f : LogTransseries}
    (hf : IsParabolicExpTransseries f) : parabolicExpOfL1 (l1OfParabolicExp f) = f := by
  rw [isParabolicExpTransseries_iff] at hf
  rw [parabolicExpOfL1_def, l1OfParabolicExp_def, divZOne_zMonomial_mul,
    PowerSeries.logOf_one_add_X]
  have hneg : 0 < (-(f - zetaMonomial)).orderTop := by rw [HahnSeries.orderTop_neg]; exact hf
  rw [← map_one (PowerSeries.heval (-(f - zetaMonomial))), ← map_sub,
    heval_subst hneg (by simp), PowerSeries.subst_log_exp_sub_one, PowerSeries.heval_X _ hneg]
  abel

theorem l1OfParabolicExp_parabolicExpOfL1 {f₁ : LogTransseries} (hf₁ : IsParabolicL1 f₁) :
    l1OfParabolicExp (parabolicExpOfL1 f₁) = f₁ := by
  have hpos := orderTop_divZOne_sub_one_pos hf₁
  rw [l1OfParabolicExp_def, parabolicExpOfL1_def, PowerSeries.logOf_one_add_X,
    show -(zetaMonomial - PowerSeries.heval (divZOne f₁ - 1) (PowerSeries.log ℂ) -
      zetaMonomial) = PowerSeries.heval (divZOne f₁ - 1) (PowerSeries.log ℂ) by abel,
    heval_subst hpos PowerSeries.constantCoeff_log, PowerSeries.subst_exp_log, map_add,
    map_one, PowerSeries.heval_X _ hpos, add_sub_cancel]
  exact zMonomial_mul_divZOne (isParabolicL1_iff.mp hf₁).1.ge

/-! ### 2. Complex Dulac Series Embedding and Polynomial Blocks -/

private lemma toLogTransseries_isPWO_support (s : ComplexDulacSeries) :
    (Function.support fun idx : LogExpIdx ↦
      let α := (ofLex idx).1; let k := (ofLex idx).2
      if α = 0 then if k = -1 then (s.linCoeff : ℂ) else if k = 0 then s.constCoeff else 0
      else if k ≤ 0 then (s.polyCoeff (α : ℝ)).coeff (-k).toNat else 0).IsPWO := by
  classical rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]; intro f hf hsupp
  have hA : {α : NNReal | α ≤ (ofLex (f 0)).1 ∧ (α = 0 ∨ s.polyCoeff (α : ℝ) ≠ 0)}.Finite :=
    ((Set.Finite.preimage NNReal.coe_injective.injOn
      ((s.finite_support_le ((ofLex (f 0)).1 : ℝ)).insert 0))).subset fun α ⟨hα, h0⟩ ↦
        h0.elim (fun h ↦ Or.inl (congrArg NNReal.toReal h)) (fun h ↦ Or.inr ⟨h, hα⟩)
  have hrange : (Set.range fun n ↦ (ofLex (f n)).1).Finite := hA.subset (by
    rintro α ⟨n, rfl⟩
    refine ⟨(Prod.Lex.le_iff.mp (hf.antitone (Nat.zero_le n))).elim (·.le) (·.1.le), ?_⟩
    by_cases h0 : (ofLex (f n)).1 = 0
    · exact Or.inl h0
    · refine Or.inr (fun hP ↦ ?_)
      have hn := hsupp n; simp only [Function.mem_support, ne_eq, h0, ↓reduceIte] at hn
      split_ifs at hn <;> simp_all)
  obtain ⟨N, hN_eq⟩ := hrange.mem_toFinset.mp (hrange.toFinset.min'_mem
    ⟨(ofLex (f 0)).1, hrange.mem_toFinset.mpr ⟨0, rfl⟩⟩)
  dsimp at hN_eq
  have hconst : ∀ n ≥ N, (ofLex (f n)).1 = (ofLex (f N)).1 := fun n hn ↦ le_antisymm
    ((Prod.Lex.le_iff.mp (hf.antitone hn)).elim (·.le) (·.1.le))
    (hN_eq ▸ Finset.min'_le _ _ (hrange.mem_toFinset.mpr ⟨n, rfl⟩))
  let M : ℤ := -1 - ((s.polyCoeff ((ofLex (f N)).1 : ℝ)).natDegree : ℤ)
  have hbd : ∀ n : ℕ, M ≤ (ofLex (f (N + n))).2 := fun n ↦ by
    have hn := hsupp (N + n); have hα := hconst (N + n) (Nat.le_add_right N n)
    simp only [Function.mem_support, ne_eq] at hn
    by_cases h0 : (ofLex (f (N + n))).1 = 0
    · simp only [h0, ↓reduceIte] at hn; split_ifs at hn <;> first | omega | exact (hn rfl).elim
    · simp only [h0, ↓reduceIte] at hn; split_ifs at hn
      · have hle := Polynomial.le_natDegree_of_ne_zero hn; rw [hα] at hle; omega
      · exact (hn rfl).elim
  have hstrict : ∀ n : ℕ, (ofLex (f (N + n))).2 ≤ (ofLex (f N)).2 - (n : ℤ) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
    rcases Prod.Lex.lt_iff.mp (hf (show N + n < N + (n + 1) by omega)) with h1 | ⟨_, h2⟩
    · rw [hconst (N + (n + 1)) (by omega), hconst (N + n) (by omega)] at h1
      exact absurd h1 (lt_irrefl _)
    · omega
  have h1 := hbd ((ofLex (f N)).2 - M + 1).toNat
  have h2 := hstrict ((ofLex (f N)).2 - M + 1).toNat; omega

/-- Embedding of a `ComplexDulacSeries` into `LogTransseries`. -/
def ComplexDulacSeries.toLogTransseries (s : ComplexDulacSeries) : LogTransseries where
  coeff idx :=
    let α := (ofLex idx).1; let k := (ofLex idx).2
    if α = 0 then if k = -1 then (s.linCoeff : ℂ) else if k = 0 then s.constCoeff else 0
    else if k ≤ 0 then (s.polyCoeff (α : ℝ)).coeff (-k).toNat else 0
  isPWO_support' := toLogTransseries_isPWO_support s

@[simp] theorem ComplexDulacSeries.coeff_toLogTransseries (s : ComplexDulacSeries) (α : NNReal)
    (k : ℤ) : s.toLogTransseries.coeff (toLex (α, k)) =
      if α = 0 then if k = -1 then (s.linCoeff : ℂ) else if k = 0 then s.constCoeff else 0
      else if k ≤ 0 then (s.polyCoeff (α : ℝ)).coeff (-k).toNat else 0 := by
  unfold ComplexDulacSeries.toLogTransseries; rfl

theorem toLogTransseries_injective : Function.Injective ComplexDulacSeries.toLogTransseries := by
  intro s₁ s₂ h; apply ComplexDulacSeries.ext
  · simpa using congrArg (fun x : LogTransseries ↦ x.coeff (toLex ((0 : NNReal), (-1 : ℤ)))) h
  · simpa using congrArg (fun x : LogTransseries ↦ x.coeff (toLex ((0 : NNReal), (0 : ℤ)))) h
  · funext γ; by_cases hγ : 0 < γ
    · ext d; let α : NNReal := ⟨γ, hγ.le⟩
      have hαne : α ≠ 0 := fun h0 ↦ hγ.ne' (congrArg NNReal.toReal h0)
      have hc := congrArg (fun x : LogTransseries ↦ x.coeff (toLex (α, -(d : ℤ)))) h
      rw [ComplexDulacSeries.coeff_toLogTransseries,
        ComplexDulacSeries.coeff_toLogTransseries] at hc
      simpa [hαne, show (α : ℝ) = γ from rfl] using hc
    · rw [not_lt] at hγ
      have h1 : s₁.polyCoeff γ = 0 := by
        by_contra hne; linarith [s₁.pos_of_polyCoeff_ne_zero hne]
      have h2 : s₂.polyCoeff γ = 0 := by
        by_contra hne; linarith [s₂.pos_of_polyCoeff_ne_zero hne]
      rw [h1, h2]

theorem orderTop_toLogTransseries_sub_pos {s : ComplexDulacSeries} (hs : s.linCoeff = 1) :
    0 < (s.toLogTransseries - zetaMonomial - HahnSeries.C s.constCoeff).orderTop := by
  refine lt_of_le_of_ne (HahnSeries.le_orderTop_iff_forall.mpr fun idx hlt ↦ ?_)
    (Ne.symm (HahnSeries.orderTop_ne_of_coeff_eq_zero ?_))
  · rw [← @WithTop.coe_zero LogExpIdx, WithTop.coe_lt_coe] at hlt
    rcases Prod.Lex.lt_iff.mp hlt with h | ⟨h1, h2⟩
    · exact absurd h (not_lt_of_ge (ofLex idx).1.2)
    · have hα : (ofLex idx).1 = 0 := by simpa [ofLex_zero] using h1
      have hk : (ofLex idx).2 < 0 := by simpa [ofLex_zero] using h2
      rw [show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
        HahnSeries.coeff_sub, HahnSeries.coeff_sub, ComplexDulacSeries.coeff_toLogTransseries,
        zetaMonomial_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, hα]
      simp only [↓reduceIte, hs, Complex.ofReal_one]; split_ifs <;> simp_all [ofLex_zero]
  · change (s.toLogTransseries - zetaMonomial - HahnSeries.C s.constCoeff).coeff
      (toLex ((0 : NNReal), (0 : ℤ))) = 0
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.C_apply,
      show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl, HahnSeries.coeff_single_same]
    simp

theorem isParabolicExpTransseries_toLogTransseries {s : ComplexDulacSeries}
    (hs : s.IsParabolic) : IsParabolicExpTransseries s.toLogTransseries := by
  rw [ComplexDulacSeries.isParabolic_iff] at hs; rw [isParabolicExpTransseries_iff]
  simpa [hs.2] using orderTop_toLogTransseries_sub_pos hs.1

theorem isHyperbolicExpTransseries_toLogTransseries {s : ComplexDulacSeries}
    (hs : s.IsHyperbolic) : IsHyperbolicExpTransseries s.toLogTransseries s.constCoeff := by
  rw [ComplexDulacSeries.isHyperbolic_iff] at hs
  exact isHyperbolicExpTransseries_iff.mpr ⟨orderTop_toLogTransseries_sub_pos hs.1, hs.2⟩

/-- A `LogTransseries` has *polynomial blocks* if every block $R_\alpha(\boldsymbol{\ell}_1)$ is a
polynomial in $\zeta = \boldsymbol{\ell}_1^{-1}$. -/
def HasPolyBlocks (f : LogTransseries) : Prop :=
  ∀ α : NNReal, ∀ k : ℤ, 0 < k → f.coeff (toLex (α, k)) = 0
theorem hasPolyBlocks_iff {f : LogTransseries} :
    HasPolyBlocks f ↔ ∀ α : NNReal, ∀ k : ℤ, 0 < k → f.coeff (toLex (α, k)) = 0 := Iff.rfl
theorem hasPolyBlocks_toLogTransseries (s : ComplexDulacSeries) :
    HasPolyBlocks s.toLogTransseries := fun α k hk ↦ by
  rw [ComplexDulacSeries.coeff_toLogTransseries]; split_ifs <;> first | omega | rfl
theorem hasPolyBlocks_add {f g : LogTransseries} (hf : HasPolyBlocks f) (hg : HasPolyBlocks g) :
    HasPolyBlocks (f + g) := fun α k hk ↦ by simp [hf α k hk, hg α k hk]
theorem hasPolyBlocks_sub {f g : LogTransseries} (hf : HasPolyBlocks f) (hg : HasPolyBlocks g) :
    HasPolyBlocks (f - g) := fun α k hk ↦ by simp [hf α k hk, hg α k hk]
theorem hasPolyBlocks_smul (c : ℂ) {f : LogTransseries} (hf : HasPolyBlocks f) :
    HasPolyBlocks (c • f) := fun α k hk ↦ by simp [hf α k hk]

theorem hasPolyBlocks_mul {f g : LogTransseries} (hf : HasPolyBlocks f) (hg : HasPolyBlocks g) :
    HasPolyBlocks (f * g) := by
  intro α k hk; rw [HahnSeries.coeff_mul, Finset.sum_eq_zero]; intro ab hab
  rw [Finset.mem_antidiagonal] at hab
  have hsum : (ofLex ab.1).2 + (ofLex ab.2).2 = k := by
    simpa using congrArg (fun x ↦ (ofLex x).2) hab.2.2
  by_cases ha : 0 < (ofLex ab.1).2
  · rw [← toLex_ofLex ab.1, hf _ _ ha, zero_mul]
  · rw [← toLex_ofLex ab.2, hg _ _ (by omega), mul_zero]

theorem hasPolyBlocks_pow {f : LogTransseries} (hf : HasPolyBlocks f) (n : ℕ) :
    HasPolyBlocks (f ^ n) := by
  induction n with
  | zero =>
    classical intro α k hk; rw [pow_zero, HahnSeries.coeff_one]; split_ifs with h
    · have := congrArg (fun x ↦ (ofLex x).2) h; simp at this; omega
    · rfl
  | succ n ih => rw [pow_succ]; exact hasPolyBlocks_mul ih hf

theorem hasPolyBlocks_heval {x : LogTransseries} (hx : 0 < x.orderTop) (hpx : HasPolyBlocks x)
    (p : PowerSeries ℂ) : HasPolyBlocks (PowerSeries.heval x p) := by
  intro α k hk; rw [PowerSeries.coeff_heval, finsum_eq_zero_of_forall_eq_zero]; intro n
  simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
    smul_eq_mul, SummableFamily.powers_of_orderTop_pos hx, hasPolyBlocks_pow hpx n α k hk, mul_zero]

theorem hasPolyBlocks_single {idx : LogExpIdx} (hk : (ofLex idx).2 ≤ 0) (c : ℂ) :
    HasPolyBlocks (HahnSeries.single idx c) := fun α k hk' ↦ by
  classical rw [HahnSeries.coeff_single]; split_ifs with h
  · exact absurd (congrArg (fun x : LogExpIdx ↦ (ofLex x).2) h) (by simp; omega)
  · rfl

theorem hasPolyBlocks_zero : HasPolyBlocks 0 := fun _ _ _ ↦ rfl
theorem hasPolyBlocks_C (c : ℂ) : HasPolyBlocks (HahnSeries.C c) := by
  rw [HahnSeries.C_apply]; exact hasPolyBlocks_single (by simp) c
theorem hasPolyBlocks_zetaMonomial : HasPolyBlocks zetaMonomial := by
  rw [zetaMonomial_def]; exact hasPolyBlocks_single (by simp) 1
theorem hasPolyBlocks_zMonomial (α : NNReal) : HasPolyBlocks (zMonomial α) := by
  rw [zMonomial_def]; exact hasPolyBlocks_single (by simp) 1
theorem hasPolyBlocks_aeval_zetaMonomial (P : Polynomial ℂ) :
    HasPolyBlocks (Polynomial.aeval zetaMonomial P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add]; exact hasPolyBlocks_add ihP ihQ
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    exact hasPolyBlocks_smul c (hasPolyBlocks_pow hasPolyBlocks_zetaMonomial d)

private def blockPolyBound (f : LogTransseries) (α : NNReal) : ℕ := by
  classical
  exact if blockLaurent f α = 0 then 0 else (-(blockLaurent f α).order).toNat + 1

/-- The polynomial part in $\zeta = \boldsymbol{\ell}_1^{-1}$ of the $\alpha$-block of `f`. -/
def blockPoly (f : LogTransseries) (α : NNReal) : Polynomial ℂ :=
  ∑ d ∈ Finset.range (blockPolyBound f α),
    Polynomial.C (f.coeff (toLex (α, -(d : ℤ)))) * Polynomial.X ^ d

@[simp] theorem coeff_blockPoly (f : LogTransseries) (α : NNReal) (d : ℕ) :
    (blockPoly f α).coeff d = f.coeff (toLex (α, -(d : ℤ))) := by
  classical unfold blockPoly; rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d < blockPolyBound f α
  · rw [Finset.sum_eq_single d (fun b _ hbd ↦ by simp [Ne.symm hbd])
      (fun h ↦ (h (Finset.mem_range.mpr hd)).elim), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · rw [Finset.sum_eq_zero (fun b hb ↦ by
      have hlt := Finset.mem_range.mp hb; simp [show d ≠ b by omega])]
    symm; by_contra hne
    have hL : blockLaurent f α ≠ 0 := fun h0 ↦ hne (by
      simpa [coeff_blockLaurent] using congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (-(d : ℤ))) h0)
    have hord : (blockLaurent f α).order ≤ -(d : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rwa [coeff_blockLaurent])
    have hlt : d < blockPolyBound f α := by
      unfold blockPolyBound; split_ifs with h0
      · exact absurd h0 hL
      · omega
    exact hd hlt

@[simp] theorem blockPoly_add (f g : LogTransseries) (α : NNReal) :
    blockPoly (f + g) α = blockPoly f α + blockPoly g α := by ext d; simp
@[simp] theorem blockPoly_sub (f g : LogTransseries) (α : NNReal) :
    blockPoly (f - g) α = blockPoly f α - blockPoly g α := by ext d; simp
@[simp] theorem blockPoly_smul (c : ℂ) (f : LogTransseries) (α : NNReal) :
    blockPoly (c • f) α = c • blockPoly f α := by ext d; simp

theorem blockPoly_sum {ι : Type*} (S : Finset ι) (F : ι → LogTransseries) (α : NNReal) :
    blockPoly (∑ i ∈ S, F i) α = ∑ i ∈ S, blockPoly (F i) α := by
  classical induction S using Finset.induction_on with
  | empty => ext d; simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, blockPoly_add, ih, Finset.sum_insert hi]

theorem eq_of_hasPolyBlocks_of_blockPoly_eq {f g : LogTransseries} (hf : HasPolyBlocks f)
    (hg : HasPolyBlocks g) (h : ∀ α : NNReal, blockPoly f α = blockPoly g α) : f = g := by
  ext idx; rw [show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm]
  by_cases hk : 0 < (ofLex idx).2
  · rw [hf _ _ hk, hg _ _ hk]
  · have hkeq : (ofLex idx).2 = -(((-(ofLex idx).2).toNat : ℤ)) := by omega
    rw [hkeq, ← coeff_blockPoly f _ _, ← coeff_blockPoly g _ _, h _]

theorem coeff_zMonomial_mul_aeval_zetaMonomial (α : NNReal) (P : Polynomial ℂ) (β : NNReal)
    (k : ℤ) : (zMonomial α * Polynomial.aeval zetaMonomial P).coeff (toLex (β, k)) =
      if β = α ∧ k ≤ 0 then P.coeff (-k).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, mul_add, HahnSeries.coeff_add, Polynomial.coeff_add, ihP, ihQ]; split_ifs <;> simp
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply, zetaMonomial_pow, HahnSeries.C_mul_eq_smul,
      Algebra.mul_smul_comm, zMonomial_mul_ellMonomial, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single, Polynomial.coeff_C_mul_X_pow]
    by_cases h : β = α ∧ k = -(d : ℤ)
    · rcases h with ⟨rfl, rfl⟩; simp [Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)]
    · have hne : toLex (β, k) ≠ toLex (α, -(d : ℤ)) := fun heq ↦
        h ⟨congrArg (fun x ↦ (ofLex x).1) heq, congrArg (fun x ↦ (ofLex x).2) heq⟩
      simp only [hne, ↓reduceIte, mul_zero]; split_ifs with hbk hd
      · exact absurd ⟨hbk.1, by omega⟩ h
      · rfl
      · rfl

@[simp] theorem blockPoly_zMonomial_mul_aeval (α : NNReal) (P : Polynomial ℂ) (β : NNReal) :
    blockPoly (zMonomial α * Polynomial.aeval zetaMonomial P) β = if β = α then P else 0 := by
  ext d; simp [coeff_zMonomial_mul_aeval_zetaMonomial, Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)]
  split_ifs <;> rfl

/-! ### 3. Formal Composition on Complex Exponential Transseries -/

/-- Constant shift $\beta = f_{0,0}$ of an exponential transseries. -/
def expShift (f : LogTransseries) : ℂ := f.coeff 0
theorem expShift_def (f : LogTransseries) : expShift f = f.coeff 0 := by unfold expShift; rfl

/-- Infinitesimal tail $\varepsilon = f - \zeta - \beta$ of an exponential transseries. -/
def expTail (f : LogTransseries) : LogTransseries := f - zetaMonomial - HahnSeries.C (expShift f)
theorem expTail_def (f : LogTransseries) :
    expTail f = f - zetaMonomial - HahnSeries.C (expShift f) := by unfold expTail; rfl

/-- Reciprocal-log perturbation $u = \boldsymbol{\ell}_1 (\beta + \varepsilon)$ of `f`. -/
def logRecipTail (f : LogTransseries) : LogTransseries :=
  ellMonomial 1 * (HahnSeries.C (expShift f) + expTail f)
theorem logRecipTail_def (f : LogTransseries) :
    logRecipTail f = ellMonomial 1 * (HahnSeries.C (expShift f) + expTail f) := by
  unfold logRecipTail; rfl

/-- Binomial series $(1 + X)^{-k}$ for $k \in \mathbb{Z}$. -/
def binomialInvSeries (k : ℤ) : PowerSeries ℂ := PowerSeries.binomialSeries ℂ (-k)
theorem binomialInvSeries_def (k : ℤ) :
    binomialInvSeries k = PowerSeries.binomialSeries ℂ (-k) := by unfold binomialInvSeries; rfl

/-- Evaluation of a single monomial $z^\nu \boldsymbol{\ell}_1^k$ under $\zeta \mapsto f(\zeta)$.
-/
def evalExpTerm (f : LogTransseries) (idx : LogExpIdx) : LogTransseries :=
  let ν := (ofLex idx).1; let k := (ofLex idx).2
  Complex.exp (-(ν : ℂ) * expShift f) •
    (zMonomial ν * PowerSeries.heval (-(ν : ℂ) • expTail f) (PowerSeries.exp ℂ) *
      ellMonomial k * PowerSeries.heval (logRecipTail f) (binomialInvSeries k))
theorem evalExpTerm_def (f : LogTransseries) (idx : LogExpIdx) :
    evalExpTerm f idx = Complex.exp (-((ofLex idx).1 : ℂ) * expShift f) •
      (zMonomial (ofLex idx).1 *
        PowerSeries.heval (-((ofLex idx).1 : ℂ) • expTail f) (PowerSeries.exp ℂ) *
        ellMonomial (ofLex idx).2 *
        PowerSeries.heval (logRecipTail f) (binomialInvSeries (ofLex idx).2)) := by
  unfold evalExpTerm; rfl

private lemma orderTop_C_nonneg (c : ℂ) : (0 : WithTop LogExpIdx) ≤ (HahnSeries.C c).orderTop := by
  by_cases hc : c = 0; · simp [hc]
  · rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc, WithTop.coe_zero]

private lemma orderTop_logRecipTail_ge {f : LogTransseries} (hf : 0 < (expTail f).orderTop) :
    ((toLex ((0 : NNReal), (1 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) ≤
      (logRecipTail f).orderTop := by
  rw [logRecipTail_def]
  have hsum := le_trans (le_min (orderTop_C_nonneg (expShift f)) hf.le)
    HahnSeries.min_orderTop_le_orderTop_add
  have h01 : ((toLex ((0 : NNReal), (1 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) =
      (ellMonomial 1).orderTop + (0 : WithTop LogExpIdx) := by
    rw [ellMonomial_def, HahnSeries.orderTop_single one_ne_zero, add_zero]
  exact le_trans (h01 ▸ add_le_add_right hsum _) HahnSeries.orderTop_add_le_mul

theorem orderTop_logRecipTail_pos {f : LogTransseries} (hf : 0 < (expTail f).orderTop) :
    0 < (logRecipTail f).orderTop :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr
    (Or.inr ⟨by simp [ofLex_zero], by norm_num⟩))) (orderTop_logRecipTail_ge hf)

theorem hasPolyBlocks_expTail {f : LogTransseries} (hf : HasPolyBlocks f) :
    HasPolyBlocks (expTail f) := by
  rw [expTail_def]
  exact hasPolyBlocks_sub (hasPolyBlocks_sub hf hasPolyBlocks_zetaMonomial) (hasPolyBlocks_C _)

theorem orderTop_smul_pos {x : LogTransseries} (hx : 0 < x.orderTop) (c : ℂ) :
    0 < (c • x).orderTop := by
  by_cases hc : c = 0; · simp [hc]
  · exact lt_of_lt_of_le hx (HahnSeries.le_orderTop_iff_forall.mpr fun g hg ↦ by
      rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_orderTop hg, smul_zero])

private lemma heval_zero_exp : PowerSeries.heval (0 : LogTransseries) (PowerSeries.exp ℂ) = 1 := by
  rw [PowerSeries.heval_apply, SummableFamily.powerSeriesFamily_hsum_zero,
    PowerSeries.constantCoeff_exp, one_smul]

private lemma heval_support_subset_closure {x : LogTransseries} (hx : 0 < x.orderTop)
    (p : PowerSeries ℂ) :
    (PowerSeries.heval x p).support ⊆ (AddSubmonoid.closure x.support : Set _) :=
  Set.Subset.trans SummableFamily.support_hsum_subset (Set.iUnion_subset fun n g hg ↦ by
    rw [SummableFamily.powerSeriesFamily_of_orderTop_pos hx, HahnSeries.mem_support,
      HahnSeries.coeff_smul] at hg
    exact SummableFamily.support_pow_subset_closure x n
      (Function.mem_support.mpr (right_ne_zero_of_smul hg)))

private lemma evalExpTerm_B_isPWO {f : LogTransseries} (hf : 0 < (expTail f).orderTop) :
    (AddSubmonoid.closure ((expTail f).support ∪ (logRecipTail f).support) :
      Set LogExpIdx).IsPWO := by
  refine ((expTail f).isPWO_support.union (logRecipTail f).isPWO_support).addSubmonoid_closure
    fun g hg ↦ ?_
  have hp : (0 : WithTop LogExpIdx) < g := by
    rcases hg with h | h
    · exact lt_of_lt_of_le hf (HahnSeries.orderTop_le_of_coeff_ne_zero h)
    · exact lt_of_lt_of_le (orderTop_logRecipTail_pos hf)
        (HahnSeries.orderTop_le_of_coeff_ne_zero h)
  exact (WithTop.coe_lt_coe.mp (by simpa [@WithTop.coe_zero LogExpIdx] using hp)).le

private lemma evalExpTerm_eq_single_mul (f : LogTransseries) (idx : LogExpIdx) :
    evalExpTerm f idx = Complex.exp (-((ofLex idx).1 : ℂ) * expShift f) •
      (HahnSeries.single idx (1 : ℂ) *
        (PowerSeries.heval (-((ofLex idx).1 : ℂ) • expTail f) (PowerSeries.exp ℂ) *
          PowerSeries.heval (logRecipTail f) (binomialInvSeries (ofLex idx).2))) := by
  rw [evalExpTerm_def]; congr 1
  let h₁ := PowerSeries.heval (-((ofLex idx).1 : ℂ) • expTail f) (PowerSeries.exp ℂ)
  let h₂ := PowerSeries.heval (logRecipTail f) (binomialInvSeries (ofLex idx).2)
  have hze : zMonomial (ofLex idx).1 * ellMonomial (ofLex idx).2 = HahnSeries.single idx 1 := by
    simp
  calc zMonomial (ofLex idx).1 * h₁ * ellMonomial (ofLex idx).2 * h₂
      = (zMonomial (ofLex idx).1 * ellMonomial (ofLex idx).2) * (h₁ * h₂) := by ring
    _ = HahnSeries.single idx 1 * (h₁ * h₂) := by rw [hze]

theorem evalExpTerm_support_subset {f : LogTransseries} (hf : 0 < (expTail f).orderTop)
    (idx : LogExpIdx) : (evalExpTerm f idx).support ⊆ (fun b ↦ idx + b) ''
      (AddSubmonoid.closure ((expTail f).support ∪ (logRecipTail f).support) : Set LogExpIdx) := by
  let B := AddSubmonoid.closure ((expTail f).support ∪ (logRecipTail f).support)
  have hh₁ : (PowerSeries.heval (-((ofLex idx).1 : ℂ) • expTail f) (PowerSeries.exp ℂ)).support ⊆
      (B : Set LogExpIdx) := Set.Subset.trans
    (heval_support_subset_closure (orderTop_smul_pos hf _) _) (AddSubmonoid.closure_mono
      (Set.Subset.trans (fun g hg ↦ by
        rw [HahnSeries.mem_support, HahnSeries.coeff_smul] at hg
        exact Function.mem_support.mpr (right_ne_zero_of_smul hg)) Set.subset_union_left))
  have hh₂ : (PowerSeries.heval (logRecipTail f) (binomialInvSeries (ofLex idx).2)).support ⊆
      (B : Set LogExpIdx) := Set.Subset.trans
    (heval_support_subset_closure (orderTop_logRecipTail_pos hf) _)
    (AddSubmonoid.closure_mono Set.subset_union_right)
  intro g hg; rw [evalExpTerm_eq_single_mul, HahnSeries.mem_support, HahnSeries.coeff_smul] at hg
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    HahnSeries.support_mul_subset (Function.mem_support.mpr (right_ne_zero_of_smul hg))
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := HahnSeries.support_mul_subset hb
  rw [HahnSeries.eq_of_mem_support_single ha]; exact ⟨b₁ + b₂, B.add_mem (hh₁ hb₁) (hh₂ hb₂), rfl⟩

theorem le_of_mem_evalExpTerm_support {f : LogTransseries} (hf : 0 < (expTail f).orderTop)
    {idx g : LogExpIdx} (hg : g ∈ (evalExpTerm f idx).support) : idx ≤ g := by
  obtain ⟨b, hb, rfl⟩ := evalExpTerm_support_subset hf idx hg; clear hg
  have hb0 : (0 : LogExpIdx) ≤ b := by
    induction hb using AddSubmonoid.closure_induction with
    | mem x hx =>
      have hp : (0 : WithTop LogExpIdx) < x := by
        rcases hx with h | h
        · exact lt_of_lt_of_le hf (HahnSeries.orderTop_le_of_coeff_ne_zero h)
        · exact lt_of_lt_of_le (orderTop_logRecipTail_pos hf)
            (HahnSeries.orderTop_le_of_coeff_ne_zero h)
      exact (WithTop.coe_lt_coe.mp (by simpa [@WithTop.coe_zero LogExpIdx] using hp)).le
    | zero => exact le_rfl
    | add _ _ _ _ hx hy => exact add_nonneg hx hy
  exact le_add_of_nonneg_right hb0

/-- Summable family defining formal composition `compExp φ f`. -/
def compExpFamily (φ f : LogTransseries) (hf : 0 < (expTail f).orderTop) :
    SummableFamily LogExpIdx ℂ LogExpIdx where
  toFun idx := φ.coeff idx • evalExpTerm f idx
  isPWO_iUnion_support' := (φ.isPWO_support.add (evalExpTerm_B_isPWO hf)).mono
    (Set.iUnion_subset fun idx g hg ↦ by
      have hidx : idx ∈ φ.support := Function.mem_support.mpr (fun h0 ↦ by simp [h0] at hg)
      rw [HahnSeries.mem_support, HahnSeries.coeff_smul] at hg
      obtain ⟨b, hb, rfl⟩ := evalExpTerm_support_subset hf idx
        (Function.mem_support.mpr (right_ne_zero_of_smul hg))
      exact Set.add_mem_add hidx hb)
  finite_co_support' γ := ((Finset.antidiagonal φ.isPWO_support (evalExpTerm_B_isPWO hf) γ).image
    Prod.fst).finite_toSet.subset fun idx hidx ↦ by
      simp only [Set.mem_ofPred_eq, HahnSeries.coeff_smul, smul_eq_mul, ne_eq,
        mul_eq_zero, not_or] at hidx
      obtain ⟨b, hb, hadd⟩ := evalExpTerm_support_subset hf idx (Function.mem_support.mpr hidx.2)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(idx, b),
        Finset.mem_antidiagonal.mpr ⟨Function.mem_support.mpr hidx.1, hb, hadd⟩, rfl⟩)

@[simp] theorem compExpFamily_apply (φ f : LogTransseries) (hf : 0 < (expTail f).orderTop)
    (idx : LogExpIdx) : compExpFamily φ f hf idx = φ.coeff idx • evalExpTerm f idx := by
  unfold compExpFamily; rfl

/-- Formal composition $\widehat{\varphi} \circ \widehat{f}$ on complex exponential transseries. -/
def compExp (φ f : LogTransseries) : LogTransseries :=
  if hf : 0 < (expTail f).orderTop then (compExpFamily φ f hf).hsum else 0
theorem compExp_def (φ f : LogTransseries) : compExp φ f =
    if hf : 0 < (expTail f).orderTop then (compExpFamily φ f hf).hsum else 0 := by
  unfold compExp; rfl

theorem coeff_compExp {φ f : LogTransseries} (hf : 0 < (expTail f).orderTop) (γ : LogExpIdx) :
    (compExp φ f).coeff γ = ∑ᶠ idx, φ.coeff idx * (evalExpTerm f idx).coeff γ := by
  rw [compExp_def, dite_eq_left hf, SummableFamily.coeff_hsum]
  simp only [compExpFamily_apply, HahnSeries.coeff_smul, smul_eq_mul]

theorem compExp_finite_co_support (φ f : LogTransseries) (hf : 0 < (expTail f).orderTop)
    (γ : LogExpIdx) :
    Function.HasFiniteSupport (fun idx ↦ φ.coeff idx * (evalExpTerm f idx).coeff γ) := by
  simpa [SummableFamily.coeff_apply, compExpFamily_apply, HahnSeries.coeff_smul, smul_eq_mul]
    using (compExpFamily φ f hf).finite_co_support γ

theorem compExp_add (φ₁ φ₂ f : LogTransseries) :
    compExp (φ₁ + φ₂) f = compExp φ₁ f + compExp φ₂ f := by
  by_cases hf : 0 < (expTail f).orderTop
  · ext γ; simp only [HahnSeries.coeff_add, coeff_compExp hf, add_mul]
    exact finsum_add_distrib (compExp_finite_co_support φ₁ f hf γ)
      (compExp_finite_co_support φ₂ f hf γ)
  · simp [compExp_def, hf]

theorem compExp_sub (φ₁ φ₂ f : LogTransseries) :
    compExp (φ₁ - φ₂) f = compExp φ₁ f - compExp φ₂ f := by
  by_cases hf : 0 < (expTail f).orderTop
  · ext γ; simp only [HahnSeries.coeff_sub, coeff_compExp hf, sub_mul]
    exact finsum_sub_distrib (compExp_finite_co_support φ₁ f hf γ)
      (compExp_finite_co_support φ₂ f hf γ)
  · simp [compExp_def, hf]

theorem compExp_smul (c : ℂ) (φ f : LogTransseries) : compExp (c • φ) f = c • compExp φ f := by
  by_cases hf : 0 < (expTail f).orderTop
  · ext γ; simp only [HahnSeries.coeff_smul, coeff_compExp hf, smul_eq_mul, mul_assoc]
    exact (smul_finsum' c (compExp_finite_co_support φ f hf γ)).symm
  · simp [compExp_def, hf]

theorem compExp_sum {ι : Type*} (S : Finset ι) (F : ι → LogTransseries) {f : LogTransseries}
    (hf : 0 < (expTail f).orderTop) : compExp (∑ i ∈ S, F i) f = ∑ i ∈ S, compExp (F i) f := by
  classical induction S using Finset.induction_on with
  | empty => ext idx; simp [coeff_compExp hf]
  | @insert i S hi ih => rw [Finset.sum_insert hi, compExp_add, ih, Finset.sum_insert hi]

theorem compExp_single (idx : LogExpIdx) (c : ℂ) {f : LogTransseries}
    (hf : 0 < (expTail f).orderTop) :
    compExp (HahnSeries.single idx c) f = c • evalExpTerm f idx := by
  ext γ; rw [coeff_compExp hf, finsum_eq_single _ idx (fun i hi ↦ by simp [hi])]; simp

theorem compExp_C (c : ℂ) {f : LogTransseries} (hf : 0 < (expTail f).orderTop) :
    compExp (HahnSeries.C c) f = HahnSeries.C c := by
  rw [HahnSeries.C_apply, compExp_single 0 c hf, evalExpTerm_def]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, NNReal.coe_zero, Complex.ofReal_zero,
    neg_zero, zero_mul, Complex.exp_zero, one_smul, zero_smul, zMonomial_zero, heval_zero_exp,
    mul_one, ellMonomial_zero, binomialInvSeries_def, PowerSeries.binomialSeries_zero, map_one]
  ext γ; by_cases hγ : γ = 0 <;> simp [hγ]

theorem compExp_zeta {f : LogTransseries} (hf : 0 < (expTail f).orderTop) :
    compExp zetaMonomial f = f := by
  rw [zetaMonomial_def, compExp_single _ 1 hf, one_smul, evalExpTerm_def]
  have hbin : binomialInvSeries (-1) = 1 + PowerSeries.X := by
    rw [binomialInvSeries_def, show (-(-1 : ℤ)) = ((1 : ℕ) : ℤ) by rfl,
      PowerSeries.binomialSeries_nat]; simp
  have hx := PowerSeries.heval_X _ (orderTop_logRecipTail_pos hf)
  simp only [ofLex_toLex, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_smul, zero_smul, zMonomial_zero, heval_zero_exp, mul_one, one_mul,
    ellMonomial_neg_one, hbin, map_add, map_one, hx]
  rw [logRecipTail_def, mul_add, mul_one, ← mul_assoc, show zetaMonomial * ellMonomial 1 = 1 from
    by rw [← ellMonomial_neg_one, ellMonomial_mul, neg_add_cancel, ellMonomial_zero], one_mul,
    expTail_def]; abel

theorem coeff_evalExpTerm_self {f : LogTransseries} (hf : 0 < (expTail f).orderTop)
    (idx : LogExpIdx) :
    (evalExpTerm f idx).coeff idx = Complex.exp (-((ofLex idx).1 : ℂ) * expShift f) := by
  rw [evalExpTerm_eq_single_mul]
  let h₁ := PowerSeries.heval (-((ofLex idx).1 : ℂ) • expTail f) (PowerSeries.exp ℂ)
  let h₂ := PowerSeries.heval (logRecipTail f) (binomialInvSeries (ofLex idx).2)
  have h10 : h₁.coeff 0 = 1 := by rw [PowerSeries.coeff_heval_zero, PowerSeries.constantCoeff_exp]
  have h20 : h₂.coeff 0 = 1 := by
    rw [PowerSeries.coeff_heval_zero, binomialInvSeries_def,
      PowerSeries.binomialSeries_constantCoeff]
  have hn1 := heval_orderTop_nonneg (orderTop_smul_pos hf (-((ofLex idx).1 : ℂ)))
    (PowerSeries.exp ℂ)
  have hn2 := heval_orderTop_nonneg (orderTop_logRecipTail_pos hf) (binomialInvSeries (ofLex idx).2)
  rw [← @WithTop.coe_zero LogExpIdx] at hn1 hn2
  have hmul : (HahnSeries.single idx (1 : ℂ) * (h₁ * h₂)).coeff idx = (h₁ * h₂).coeff 0 := by
    have hsm := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := h₁ * h₂) (a := 0) (b := idx)
    rwa [zero_add, one_mul] at hsm
  rw [HahnSeries.coeff_smul, smul_eq_mul, hmul, HahnSeries.coeff_mul,
    Finset.sum_eq_single ((0 : LogExpIdx), (0 : LogExpIdx))]
  · rw [h10, h20, mul_one, mul_one]
  · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
    have ha : 0 ≤ a := WithTop.coe_le_coe.mp
      (hn1.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hab.1))
    have hb : 0 ≤ b := WithTop.coe_le_coe.mp
      (hn2.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hab.2.1))
    have ha0 : a = 0 := le_antisymm
      (by have hle : a ≤ a + b := le_add_of_nonneg_right hb; rwa [hab.2.2] at hle) ha
    exact absurd (Prod.ext ha0 (by rw [ha0, zero_add] at hab; exact hab.2.2)) hne
  · intro hmem; exfalso; apply hmem; exact Finset.mem_antidiagonal.mpr
      ⟨Function.mem_support.mpr (by rw [h10]; exact one_ne_zero),
       Function.mem_support.mpr (by rw [h20]; exact one_ne_zero), zero_add 0⟩

theorem coeff_evalExpTerm_zero_succ {f : LogTransseries} (hf : 0 < (expTail f).orderTop)
    (k : ℤ) : (evalExpTerm f (toLex ((0 : NNReal), k))).coeff (toLex ((0 : NNReal), k + 1)) =
      -(k : ℂ) * expShift f := by
  have hu := orderTop_logRecipTail_ge hf; have hu_pos := orderTop_logRecipTail_pos hf
  rw [evalExpTerm_def]
  simp only [ofLex_toLex, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_smul, zero_smul, zMonomial_zero, heval_zero_exp, mul_one, one_mul,
    ellMonomial_def]
  rw [show toLex ((0 : NNReal), k + 1) = toLex ((0 : NNReal), (1 : ℤ)) + toLex ((0 : NNReal), k)
    from ofLex.injective (Prod.ext (zero_add _).symm (add_comm k 1)),
    HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_heval, finsum_eq_single _ (1 : ℕ)]
  · simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
      smul_eq_mul, SummableFamily.powers_of_orderTop_pos hu_pos, pow_one, binomialInvSeries_def,
      PowerSeries.binomialSeries_coeff, Ring.choose_one_right, zsmul_eq_mul, mul_one]
    have hl : (logRecipTail f).coeff (toLex ((0 : NNReal), (1 : ℤ))) = expShift f := by
      rw [logRecipTail_def, ellMonomial_def]
      have hsm := HahnSeries.coeff_single_mul_add (r := (1 : ℂ))
        (x := HahnSeries.C (expShift f) + expTail f) (a := 0) (b := toLex ((0 : NNReal), (1 : ℤ)))
      rw [zero_add, one_mul] at hsm
      rw [hsm, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (by rw [← @WithTop.coe_zero LogExpIdx] at hf; exact hf), add_zero]
    rw [hl, Int.cast_neg]
  · intro n hn
    simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
      smul_eq_mul, SummableFamily.powers_of_orderTop_pos hu_pos]
    rcases Nat.lt_trichotomy n 1 with hlt | rfl | hgt
    · obtain rfl : n = 0 := by omega
      simp [show toLex ((0 : NNReal), (1 : ℤ)) ≠ 0 from by
        intro h; have := congrArg (fun x ↦ (ofLex x).2) h; simp at this]
    · exact absurd rfl hn
    · have h2 : ((toLex ((0 : NNReal), (1 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) <
          (2 : ℕ) • ((toLex ((0 : NNReal), (1 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) := by
        rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe]
        exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp, by simp [nsmul_eq_mul]⟩)
      have hord : ((toLex ((0 : NNReal), (1 : ℤ)) : LogExpIdx) : WithTop LogExpIdx) <
          (logRecipTail f ^ n).orderTop :=
        lt_of_lt_of_le (lt_of_lt_of_le h2 (le_trans (nsmul_le_nsmul_left (WithTop.coe_nonneg.mpr
          (Prod.Lex.le_iff.mpr (Or.inr ⟨by simp, by norm_num⟩))) hgt) (nsmul_le_nsmul_right hu n)))
          HahnSeries.orderTop_nsmul_le_orderTop_pow
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hord, mul_zero]

theorem orderTop_compExp_pos {φ f : LogTransseries} (hφ : 0 < φ.orderTop)
    (hf : 0 < (expTail f).orderTop) : 0 < (compExp φ f).orderTop := by
  have hzero : ∀ γ : LogExpIdx, γ ≤ 0 → (compExp φ f).coeff γ = 0 := fun γ hγ ↦ by
    rw [coeff_compExp hf, finsum_eq_zero_of_forall_eq_zero]; intro idx
    by_cases h0 : φ.coeff idx = 0; · simp [h0]
    · have hc : (evalExpTerm f idx).coeff γ = 0 := by
        by_contra hne
        have h1 := lt_of_lt_of_le hφ (HahnSeries.orderTop_le_of_coeff_ne_zero h0)
        have h2 := le_of_mem_evalExpTerm_support hf (Function.mem_support.mpr hne)
        exact (lt_irrefl (0 : WithTop LogExpIdx)) (lt_of_lt_of_le h1 (WithTop.coe_le_coe.mpr
          (h2.trans hγ)))
      rw [hc, mul_zero]
  refine lt_of_le_of_ne (HahnSeries.le_orderTop_iff_forall.mpr fun γ hγ ↦
    hzero γ (WithTop.coe_le_coe.mp (by simpa [@WithTop.coe_zero LogExpIdx] using hγ.le)))
    (Ne.symm (HahnSeries.orderTop_ne_of_coeff_eq_zero (hzero 0 le_rfl)))

theorem isParabolicExpTransseries_compExp {φ f : LogTransseries}
    (hφ : IsParabolicExpTransseries φ) (hf : IsParabolicExpTransseries f) :
    IsParabolicExpTransseries (compExp φ f) := by
  rw [isParabolicExpTransseries_iff] at hφ hf ⊢
  have hf0 : expShift f = 0 := by
    have hz : zetaMonomial.coeff (0 : LogExpIdx) = 0 := by
      simp [show (0 : LogExpIdx) ≠ toLex ((0 : NNReal), (-1 : ℤ)) from by
        intro h; have := congrArg (fun x ↦ (ofLex x).2) h; simp at this]
    rw [expShift_def]; conv_lhs => rw [← sub_zero (f.coeff 0), ← hz, ← HahnSeries.coeff_sub]
    have hf' := hf; rw [← @WithTop.coe_zero LogExpIdx] at hf'
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop hf'
  have hft : expTail f = f - zetaMonomial := by rw [expTail_def, hf0, map_zero, sub_zero]
  have hft_pos : 0 < (expTail f).orderTop := hft ▸ hf
  rw [show φ = zetaMonomial + (φ - zetaMonomial) by abel, compExp_add, compExp_zeta hft_pos,
    show f + compExp (φ - zetaMonomial) f - zetaMonomial =
      (f - zetaMonomial) + compExp (φ - zetaMonomial) f by abel]
  exact lt_of_lt_of_le (lt_min hf (orderTop_compExp_pos hφ hft_pos))
    HahnSeries.min_orderTop_le_orderTop_add

private lemma evalExpTerm_neg_nat {f : LogTransseries} (hf : 0 < (expTail f).orderTop)
    (α : NNReal) (d : ℕ) : evalExpTerm f (toLex (α, -(d : ℤ))) =
      Complex.exp (-(α : ℂ) * expShift f) •
        (zMonomial α * PowerSeries.heval (-(α : ℂ) • expTail f) (PowerSeries.exp ℂ) * f ^ d) := by
  rw [evalExpTerm_def]
  simp only [ofLex_toLex, binomialInvSeries_def, neg_neg, PowerSeries.binomialSeries_nat,
    map_pow, map_add, map_one, PowerSeries.heval_X _ (orderTop_logRecipTail_pos hf)]
  have h1 : ellMonomial (-1) * (1 + logRecipTail f) = f := by
    rw [ellMonomial_neg_one, mul_add, mul_one, logRecipTail_def, ← mul_assoc,
      show zetaMonomial * ellMonomial 1 = 1 from by
        rw [← ellMonomial_neg_one, ellMonomial_mul, neg_add_cancel, ellMonomial_zero],
      one_mul, expTail_def]; abel
  have hfd : ellMonomial (-(d : ℤ)) * (1 + logRecipTail f) ^ d = f ^ d := by
    nth_rw 2 [← h1]; rw [mul_pow, ellMonomial_neg_one, zetaMonomial_pow]
  rw [mul_assoc (zMonomial α * _), hfd]

theorem compExp_zMonomial_mul_aeval (α : NNReal) (P : Polynomial ℂ) {f : LogTransseries}
    (hf : 0 < (expTail f).orderTop) :
    compExp (zMonomial α * Polynomial.aeval zetaMonomial P) f =
      Complex.exp (-(α : ℂ) * expShift f) •
        (zMonomial α * PowerSeries.heval (-(α : ℂ) • expTail f) (PowerSeries.exp ℂ) *
          Polynomial.aeval f P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add, mul_add, compExp_add, ihP, ihQ, map_add, mul_add, smul_add]
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply, zetaMonomial_pow, HahnSeries.C_mul_eq_smul,
      Algebra.mul_smul_comm, compExp_smul, zMonomial_mul_ellMonomial, compExp_single _ 1 hf,
      one_smul, evalExpTerm_neg_nat hf α d, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
      Algebra.mul_smul_comm, smul_comm (algebraMap ℂ ℂ c)]

theorem hasPolyBlocks_compExp {φ f : LogTransseries} (hφ : HasPolyBlocks φ)
    (hf_poly : HasPolyBlocks f) (hf : 0 < (expTail f).orderTop) :
    HasPolyBlocks (compExp φ f) := by
  have hp_tail : HasPolyBlocks (expTail f) := by
    rw [expTail_def]; exact hasPolyBlocks_sub (hasPolyBlocks_sub hf_poly
      (hasPolyBlocks_single (idx := toLex ((0 : NNReal), (-1 : ℤ))) (by simp) 1))
      (hasPolyBlocks_single (idx := 0) (by simp) _)
  intro α k hk; rw [coeff_compExp hf, finsum_eq_zero_of_forall_eq_zero]; intro idx
  by_cases hle : (ofLex idx).2 ≤ 0
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (ofLex idx).2 = -(d : ℤ) := ⟨(-(ofLex idx).2).toNat, by omega⟩
    have hidx : idx = toLex ((ofLex idx).1, -(d : ℤ)) := ofLex.injective (Prod.ext rfl hd)
    have hterm : HasPolyBlocks (evalExpTerm f idx) := by
      rw [hidx, evalExpTerm_neg_nat hf]
      exact hasPolyBlocks_smul _ (hasPolyBlocks_mul (hasPolyBlocks_mul
        (hasPolyBlocks_single (idx := toLex ((ofLex idx).1, (0 : ℤ))) (by simp) 1)
        (hasPolyBlocks_heval (orderTop_smul_pos hf _) (hasPolyBlocks_smul _ hp_tail) _))
        (hasPolyBlocks_pow hf_poly d))
    rw [hterm α k hk, mul_zero]
  · rw [show φ.coeff idx = 0 by simpa using hφ (ofLex idx).1 (ofLex idx).2 (not_le.mp hle),
      zero_mul]

end Papers.arxiv_2109_00284
