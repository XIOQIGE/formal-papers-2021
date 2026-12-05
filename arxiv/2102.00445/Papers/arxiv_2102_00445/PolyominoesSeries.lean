module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2102_00445.Polyominoes

/-!
# Generating Series and Combinatorial Recurrences for Carlitz Polyominoes

Multivariate generating series, first-column decomposition recurrences, diagonal `ogf` bridges,
and `DualNumber` level-moment specializations for column-convex and convex Carlitz polyominoes
(`arXiv:2102.00445v1`), proved in Lean with standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries

/-! ### 4. Multivariate Generating Series and First-Column Decomposition Recurrences -/

/-- Coefficient ring $\mathbb{Q}[p, q]$ tracking bottom levels ($p$) and top levels ($q$). -/
abbrev CoeffPQ : Type := MvPolynomial Bool ℚ

/-- Bottom-level indeterminate $p \in \mathbb{Q}[p, q]$. -/
noncomputable def pVar : CoeffPQ := MvPolynomial.X false
lemma pVar_def : pVar = MvPolynomial.X false := rfl

/-- Top-level indeterminate $q \in \mathbb{Q}[p, q]$. -/
noncomputable def qVar : CoeffPQ := MvPolynomial.X true
lemma qVar_def : qVar = MvPolynomial.X true := rfl

/-- Algebra automorphism of $\mathbb{Q}[p, q]$ swapping $p \leftrightarrow q$. -/
noncomputable def swapPQ : CoeffPQ ≃ₐ[ℚ] CoeffPQ :=
  MvPolynomial.renameEquiv ℚ
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }

@[simp] lemma swapPQ_pVar : swapPQ pVar = qVar := MvPolynomial.rename_X _ false
@[simp] lemma swapPQ_qVar : swapPQ qVar = pVar := MvPolynomial.rename_X _ true

/-- Level monomial $p^{B(P)} q^{U(P)} \in \mathbb{Q}[p, q]$. -/
noncomputable def polyWeight (P : Finset (ℤ × ℤ)) : CoeffPQ :=
  pVar ^ botLevels P * qVar ^ topLevels P
lemma polyWeight_def (P : Finset (ℤ × ℤ)) :
    polyWeight P = pVar ^ botLevels P * qVar ^ topLevels P := rfl

/-- Ambient bivariate formal power series ring
$(\mathbb{Q}[p, q]\llbracket y \rrbracket)\llbracket x \rrbracket$. -/
noncomputable abbrev BivSeries : Type := PowerSeries CoeffPQ⟦X⟧

/-- Invertibility of `2` in `CoeffPQ⟦X⟧` for `PowerSeries.posSqrt` on `BivSeries`. -/
noncomputable scoped instance instInvertibleTwoCoeffPQSeries : Invertible (2 : CoeffPQ⟦X⟧) where
  invOf := PowerSeries.C (MvPolynomial.C (1 / 2 : ℚ))
  invOf_mul_self := by
    rw [show (2 : CoeffPQ⟦X⟧) = PowerSeries.C (MvPolynomial.C 2) by simp [map_ofNat],
      ← map_mul, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one]
  mul_invOf_self := by
    rw [show (2 : CoeffPQ⟦X⟧) = PowerSeries.C (MvPolynomial.C 2) by simp [map_ofNat],
      ← map_mul, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one, map_one]

/-- Outer indeterminate $x$ marking column count `colCount`. -/
noncomputable def xSer : BivSeries := PowerSeries.X
lemma xSer_def : xSer = PowerSeries.X := rfl

/-- Inner indeterminate $y$ marking horizontal half-perimeter `horizHalfPerim`. -/
noncomputable def ySer : BivSeries := PowerSeries.C PowerSeries.X
lemma ySer_def : ySer = PowerSeries.C PowerSeries.X := rfl

/-- Constant series $p$ in `BivSeries`. -/
noncomputable def pSer : BivSeries := PowerSeries.C (PowerSeries.C pVar)
lemma pSer_def : pSer = PowerSeries.C (PowerSeries.C pVar) := rfl

/-- Constant series $q$ in `BivSeries`. -/
noncomputable def qSer : BivSeries := PowerSeries.C (PowerSeries.C qVar)
lemma qSer_def : qSer = PowerSeries.C (PowerSeries.C qVar) := rfl

/-- Extraction of the $(m, k)$-coefficient $[x^m y^k] S \in \mathbb{Q}[p, q]$. -/
noncomputable def bivCoeff (m k : ℕ) (S : BivSeries) : CoeffPQ :=
  PowerSeries.coeff k (PowerSeries.coeff m S)

lemma bivCoeff_def (m k : ℕ) (S : BivSeries) :
    bivCoeff m k S = PowerSeries.coeff k (PowerSeries.coeff m S) := rfl

@[simp] lemma bivCoeff_mk (f : ℕ → ℕ → CoeffPQ) (m k : ℕ) :
    bivCoeff m k (PowerSeries.mk fun m' ↦ PowerSeries.mk fun k' ↦ f m' k') = f m k := by
  simp [bivCoeff]

@[simp] lemma bivCoeff_zero (m k : ℕ) : bivCoeff m k 0 = 0 := by simp [bivCoeff]

lemma bivCoeff_add (m k : ℕ) (S₁ S₂ : BivSeries) :
    bivCoeff m k (S₁ + S₂) = bivCoeff m k S₁ + bivCoeff m k S₂ := by
  simp [bivCoeff]

lemma bivCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → BivSeries) (m k : ℕ) :
    bivCoeff m k (∑ i ∈ s, f i) = ∑ i ∈ s, bivCoeff m k (f i) := by
  simp [bivCoeff, map_sum]

lemma bivSeries_ext {S₁ S₂ : BivSeries} (h : ∀ m k, bivCoeff m k S₁ = bivCoeff m k S₂) :
    S₁ = S₂ := PowerSeries.ext fun m ↦ PowerSeries.ext fun k ↦ h m k

/-- Finiteness of the bivariate `(m, k)`-fiber of any injective `CCP` subtype filtered by `Q`. -/
lemma finite_fiber_of_inj {α : Type*} {f : α → CCP} (hf : Function.Injective f)
    (Q : α → Prop) (m k : ℕ) :
    {ν : α | Q ν ∧ colCount (f ν).1 = m ∧ horizHalfPerim (f ν).1 = k}.Finite :=
  ((finite_bipartiteFiber_ccp m k).preimage hf.injOn).subset fun _ h ↦ h.2

/-- Multivariate generating series of a subtype of `CCP` filtered by `Q`. -/
noncomputable def genSeriesOf {α : Type*} (f : α → CCP) (hf : Function.Injective f)
    (Q : α → Prop) : BivSeries :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
    ∑ ν ∈ (finite_fiber_of_inj hf Q m k).toFinset, polyWeight (f ν).1

lemma genSeriesOf_def {α : Type*} (f : α → CCP) (hf : Function.Injective f) (Q : α → Prop) :
    genSeriesOf f hf Q = PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
      ∑ ν ∈ (finite_fiber_of_inj hf Q m k).toFinset, polyWeight (f ν).1 := rfl

@[simp] lemma bivCoeff_genSeriesOf {α : Type*} (f : α → CCP) (hf : Function.Injective f)
    (Q : α → Prop) (m k : ℕ) :
    bivCoeff m k (genSeriesOf f hf Q) =
      ∑ ν ∈ (finite_fiber_of_inj hf Q m k).toFinset, polyWeight (f ν).1 := by
  simp [genSeriesOf, bivCoeff]

lemma inj_cp : Function.Injective CP.toCCP := fun _ _ h ↦ CP.ext (congrArg CCP.val h)
private lemma inj_cpt : Function.Injective (CP.toCCP ∘ CPt.toCP) :=
  fun _ _ h ↦ CPt.ext (congrArg CCP.val h)
private lemma inj_cpb : Function.Injective (CP.toCCP ∘ CPb.toCP) :=
  fun _ _ h ↦ CPb.ext (congrArg CCP.val h)
private lemma inj_cpbt : Function.Injective (CP.toCCP ∘ CPt.toCP ∘ CPbt.toCPt) :=
  fun _ _ h ↦ CPbt.ext (congrArg CCP.val h)

/-- Generating series $F_a(x, y; p, q)$ of $\mathcal{CCP}_a$. -/
noncomputable def F_a (a : ℕ) : BivSeries :=
  genSeriesOf id Function.injective_id fun ν ↦ firstColHeight ν.1 = a
lemma F_a_def (a : ℕ) :
    F_a a = genSeriesOf id Function.injective_id fun ν ↦ firstColHeight ν.1 = a := rfl

/-- Full generating series $F(1; x, y, p, q)$ of $\mathcal{CCP}$. -/
noncomputable def F_series : BivSeries := genSeriesOf id Function.injective_id fun _ ↦ True
lemma F_series_def : F_series = genSeriesOf id Function.injective_id fun _ ↦ True := rfl

/-- Generating series $G_a(x, y; p, q)$ of $\mathcal{CP}_a$. -/
noncomputable def G_a (a : ℕ) : BivSeries :=
  genSeriesOf CP.toCCP (by exact inj_cp) fun ν ↦ firstColHeight ν.1 = a
lemma G_a_def (a : ℕ) :
    G_a a = genSeriesOf CP.toCCP (by exact inj_cp) fun ν ↦ firstColHeight ν.1 = a := rfl

/-- Full generating series $G(1; x, y, p, q)$ of $\mathcal{CP}$. -/
noncomputable def G_series : BivSeries := genSeriesOf CP.toCCP (by exact inj_cp) fun _ ↦ True
lemma G_series_def : G_series = genSeriesOf CP.toCCP (by exact inj_cp) fun _ ↦ True := rfl

/-- Generating series $G_a^t(x, y; p, q)$ of $\mathcal{CP}_a^t$. -/
noncomputable def G_t_a (a : ℕ) : BivSeries :=
  genSeriesOf (CP.toCCP ∘ CPt.toCP) (by exact inj_cpt) fun ν ↦ firstColHeight ν.1 = a
lemma G_t_a_def (a : ℕ) : G_t_a a =
    genSeriesOf (CP.toCCP ∘ CPt.toCP) (by exact inj_cpt) fun ν ↦ firstColHeight ν.1 = a := rfl

/-- Full generating series $G^t(1; x, y, p, q)$ of $\mathcal{CP}^t$. -/
noncomputable def G_t_series : BivSeries :=
  genSeriesOf (CP.toCCP ∘ CPt.toCP) (by exact inj_cpt) fun _ ↦ True
lemma G_t_series_def :
    G_t_series = genSeriesOf (CP.toCCP ∘ CPt.toCP) (by exact inj_cpt) fun _ ↦ True := rfl

/-- Generating series $G_a^b(x, y; p, q)$ of $\mathcal{CP}_a^b$. -/
noncomputable def G_b_a (a : ℕ) : BivSeries :=
  genSeriesOf (CP.toCCP ∘ CPb.toCP) (by exact inj_cpb) fun ν ↦ firstColHeight ν.1 = a
lemma G_b_a_def (a : ℕ) : G_b_a a =
    genSeriesOf (CP.toCCP ∘ CPb.toCP) (by exact inj_cpb) fun ν ↦ firstColHeight ν.1 = a := rfl

/-- Full generating series $G^b(1; x, y, p, q)$ of $\mathcal{CP}^b$. -/
noncomputable def G_b_series : BivSeries :=
  genSeriesOf (CP.toCCP ∘ CPb.toCP) (by exact inj_cpb) fun _ ↦ True
lemma G_b_series_def :
    G_b_series = genSeriesOf (CP.toCCP ∘ CPb.toCP) (by exact inj_cpb) fun _ ↦ True := rfl

/-- Generating series $G_a^{bt}(x, y; p, q)$ of $\mathcal{CP}_a^{bt}$. -/
noncomputable def G_bt_a (a : ℕ) : BivSeries :=
  genSeriesOf (CP.toCCP ∘ CPt.toCP ∘ CPbt.toCPt) (by exact inj_cpbt)
    fun ν ↦ firstColHeight ν.1 = a
lemma G_bt_a_def (a : ℕ) : G_bt_a a =
    genSeriesOf (CP.toCCP ∘ CPt.toCP ∘ CPbt.toCPt) (by exact inj_cpbt)
      fun ν ↦ firstColHeight ν.1 = a := rfl

/-- Full generating series $G^{bt}(1; x, y, p, q)$ of $\mathcal{CP}^{bt}$. -/
noncomputable def G_bt_series : BivSeries :=
  genSeriesOf (CP.toCCP ∘ CPt.toCP ∘ CPbt.toCPt) (by exact inj_cpbt) fun _ ↦ True
lemma G_bt_series_def : G_bt_series =
    genSeriesOf (CP.toCCP ∘ CPt.toCP ∘ CPbt.toCPt) (by exact inj_cpbt) fun _ ↦ True := rfl

/-- Catalytic evaluation $\sum_{a \ge 1} H_a u^{a - 1}$, convergent coefficientwise for every
$u \in \mathrm{BivSeries}$ whenever $[x^m y^k] H_a = 0$ for $a > k$. -/
noncomputable def evalU (H : ℕ → BivSeries) (u : BivSeries) : BivSeries :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
    ∑ a ∈ Finset.Icc 1 k, bivCoeff m k (H a * u ^ (a - 1))

lemma evalU_def (H : ℕ → BivSeries) (u : BivSeries) : evalU H u =
    PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
      ∑ a ∈ Finset.Icc 1 k, bivCoeff m k (H a * u ^ (a - 1)) := rfl

/-- Coefficientwise tail sum $\sum_{s \ge a_0} H_s$ for height-graded series families. -/
noncomputable def sumFrom (H : ℕ → BivSeries) (a₀ : ℕ) : BivSeries :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
    ∑ s ∈ Finset.Icc (max 1 a₀) k, bivCoeff m k (H s)

lemma sumFrom_def (H : ℕ → BivSeries) (a₀ : ℕ) : sumFrom H a₀ =
    PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
      ∑ s ∈ Finset.Icc (max 1 a₀) k, bivCoeff m k (H s) := rfl

/-- Catalytic derivative $\left.\frac{\partial}{\partial u} H(u)\right|_{u = 1} =
\sum_{a \ge 1} (a - 1) H_a$. -/
noncomputable def derivUAtOne (H : ℕ → BivSeries) : BivSeries :=
  sumFrom (fun a ↦ ((a - 1 : ℕ) : BivSeries) * H a) 1

lemma derivUAtOne_def (H : ℕ → BivSeries) : derivUAtOne H =
    sumFrom (fun a ↦ ((a - 1 : ℕ) : BivSeries) * H a) 1 := rfl

lemma sum_partition_by {α β M : Type*} [AddCommMonoid M] [DecidableEq β]
    (S : Finset α) (T : Finset β) (g : α → β) (hg : ∀ x ∈ S, g x ∈ T) (w : α → M) :
    ∑ x ∈ S, w x = ∑ b ∈ T, ∑ x ∈ S.filter (fun x ↦ g x = b), w x := by
  classical
  have hS : S = T.biUnion fun b ↦ S.filter fun x ↦ g x = b := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨g x, hg x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hS]
  exact Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun x h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma evalU_one_genSeriesOf {α : Type*} (f : α → CCP) (hf : Function.Injective f) :
    evalU (fun a ↦ genSeriesOf f hf fun ν ↦ firstColHeight (f ν).1 = a) 1 =
      genSeriesOf f hf fun _ ↦ True := by
  refine bivSeries_ext fun m k ↦ ?_
  simp only [evalU, genSeriesOf, bivCoeff, PowerSeries.coeff_mk, one_pow, mul_one]
  symm
  rw [sum_partition_by _ (Finset.Icc 1 k) (fun ν ↦ firstColHeight (f ν).1)]
  · refine Finset.sum_congr rfl fun a _ ↦ congrArg (Finset.sum · _) ?_
    ext ν; simp [Set.Finite.mem_toFinset]; tauto
  · intro ν hν
    obtain ⟨_, _, hk⟩ := (Set.Finite.mem_toFinset _).mp hν
    exact Finset.mem_Icc.mpr ⟨firstColHeight_pos_of_anchored (f ν).isOriginAnchored,
      hk ▸ firstColHeight_le_horizHalfPerim (f ν).1⟩

@[simp] theorem evalU_F_a_one : evalU F_a 1 = F_series := evalU_one_genSeriesOf _ _
@[simp] theorem evalU_G_a_one : evalU G_a 1 = G_series := evalU_one_genSeriesOf _ _
@[simp] theorem evalU_G_t_a_one : evalU G_t_a 1 = G_t_series := evalU_one_genSeriesOf _ _
@[simp] theorem evalU_G_b_a_one : evalU G_b_a 1 = G_b_series := evalU_one_genSeriesOf _ _
@[simp] theorem evalU_G_bt_a_one : evalU G_bt_a 1 = G_bt_series := evalU_one_genSeriesOf _ _

lemma bivCoeff_genSeriesOf_eq_zero_of_lt {α : Type*} (f : α → CCP) (hf : Function.Injective f)
    {a m j : ℕ} (hja : j < a) :
    bivCoeff m j (genSeriesOf f hf fun ν ↦ firstColHeight (f ν).1 = a) = 0 := by
  simp only [genSeriesOf, bivCoeff, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun ν hν ↦ False.elim ?_
  obtain ⟨ha, _, hj⟩ := (Set.Finite.mem_toFinset _).mp hν
  have := firstColHeight_le_horizHalfPerim (f ν).1; omega

lemma bivCoeff_mul_eq_zero_of_gt {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (U : BivSeries) {s m k : ℕ} (hks : k < s) :
    bivCoeff m k (U * H s) = 0 := by
  simp only [bivCoeff, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  have hqk : q.2 ≤ k := by have := Finset.mem_antidiagonal.mp hq; omega
  rw [show PowerSeries.coeff q.2 (PowerSeries.coeff p.2 (H s)) = 0 from hH s p.2 q.2 (by omega),
    mul_zero]

lemma coeff_evalU_eq_sum_Icc {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (u : BivSeries) {m k N : ℕ} (hkN : k ≤ N) :
    bivCoeff m k (evalU H u) = ∑ a ∈ Finset.Icc 1 N, bivCoeff m k (H a * u ^ (a - 1)) := by
  simp only [evalU, bivCoeff, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkN) fun a ha hna ↦ ?_
  rw [Finset.mem_Icc] at ha hna
  rw [mul_comm (H a)]
  exact bivCoeff_mul_eq_zero_of_gt hH (u ^ (a - 1)) (by omega)

lemma bivCoeff_mul_sumFrom {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (U : BivSeries) (a₀ m k : ℕ) :
    bivCoeff m k (U * sumFrom H a₀) =
      ∑ s ∈ Finset.Icc (max 1 a₀) k, bivCoeff m k (U * H s) := by
  simp only [bivCoeff, sumFrom, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mk]
  have hpad : ∀ (p : ℕ × ℕ) (q : ℕ × ℕ), q ∈ Finset.antidiagonal k →
      PowerSeries.coeff q.1 (PowerSeries.coeff p.1 U) *
          (∑ s ∈ Finset.Icc (max 1 a₀) q.2, PowerSeries.coeff q.2 (PowerSeries.coeff p.2 (H s))) =
        ∑ s ∈ Finset.Icc (max 1 a₀) k,
          PowerSeries.coeff q.1 (PowerSeries.coeff p.1 U) *
            PowerSeries.coeff q.2 (PowerSeries.coeff p.2 (H s)) := by
    intro p q hq
    have hqk : q.2 ≤ k := by have := Finset.mem_antidiagonal.mp hq; omega
    rw [Finset.mul_sum]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hqk) fun s hs hns ↦ ?_
    rw [Finset.mem_Icc] at hs hns
    rw [show PowerSeries.coeff q.2 (PowerSeries.coeff p.2 (H s)) = 0 from hH s p.2 q.2 (by omega),
      mul_zero]
  have h1 : ∀ p ∈ Finset.antidiagonal m,
      (∑ q ∈ Finset.antidiagonal k,
        PowerSeries.coeff q.1 (PowerSeries.coeff p.1 U) *
          ∑ s ∈ Finset.Icc (max 1 a₀) q.2, PowerSeries.coeff q.2 (PowerSeries.coeff p.2 (H s))) =
      ∑ s ∈ Finset.Icc (max 1 a₀) k, ∑ q ∈ Finset.antidiagonal k,
        PowerSeries.coeff q.1 (PowerSeries.coeff p.1 U) *
          PowerSeries.coeff q.2 (PowerSeries.coeff p.2 (H s)) := by
    intro p _
    rw [Finset.sum_congr rfl (hpad p), Finset.sum_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

lemma sum_Icc_add_sumFrom {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (a : ℕ) :
    (∑ s ∈ Finset.Icc 1 a, H s) + sumFrom H (a + 1) = sumFrom H 1 := by
  refine bivSeries_ext fun m k ↦ ?_
  have h1 := bivCoeff_mul_sumFrom hH 1 (a + 1) m k
  have h2 := bivCoeff_mul_sumFrom hH 1 1 m k
  simp only [one_mul, max_self, Nat.max_eq_right (Nat.le_add_left 1 a)] at h1 h2
  rw [bivCoeff_add, h1, h2, bivCoeff_sum]
  rcases le_or_gt a k with hak | hka
  · have hu : Finset.Icc 1 a ∪ Finset.Icc (a + 1) k = Finset.Icc 1 k := by
      ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun s h₁ h₂ ↦ by
      rw [Finset.mem_Icc] at h₁ h₂; omega), hu]
  · rw [Finset.Icc_eq_empty (by omega : ¬a + 1 ≤ k), Finset.sum_empty, add_zero]
    exact (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k ≤ a)) fun s hs hns ↦ by
      rw [Finset.mem_Icc] at hs hns; exact hH s m k (by omega)).symm

/-- Geometric series identity $(1 - y) \sum_{j = u}^{a - 1} y^j = y^u - y^a$ in `BivSeries`. -/
lemma one_sub_ySer_mul_sum_Icc {u a : ℕ} (hu : 1 ≤ u) (hua : u ≤ a) :
    (1 - ySer) * (∑ j ∈ Finset.Icc u (a - 1), ySer ^ j) = ySer ^ u - ySer ^ a := by
  rcases eq_or_lt_of_le hua with rfl | hlt
  · rw [Finset.Icc_eq_empty (by omega : ¬u ≤ u - 1), Finset.sum_empty, mul_zero, sub_self]
  · let f : ℕ ↪ ℕ := ⟨fun i ↦ u + i, fun _ _ h ↦ Nat.add_left_cancel h⟩
    have hf : ∀ i, f i = u + i := fun _ ↦ rfl
    have hrange : Finset.Icc u (a - 1) = (Finset.range (a - u)).map f := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hf]
      exact ⟨fun hj ↦ ⟨j - u, by omega, by omega⟩,
        fun ⟨i, hi, heq⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hrange, Finset.sum_map]
    have hpow : ∑ x ∈ Finset.range (a - u), ySer ^ (f x) =
        ySer ^ u * ∑ x ∈ Finset.range (a - u), ySer ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf, pow_add]
    rw [hpow, mul_left_comm, mul_comm (1 - ySer), geom_sum_mul_neg]
    calc
      ySer ^ u * (1 - ySer ^ (a - u)) = ySer ^ u - ySer ^ u * ySer ^ (a - u) := by ring
      _ = ySer ^ u - ySer ^ (u + (a - u)) := by rw [pow_add]
      _ = ySer ^ u - ySer ^ a := by rw [show u + (a - u) = a by omega]

/-- Number of adjacent equal column bottoms in a column-interval list. -/
def chainBotLevels : List (ℤ × ℤ) → ℕ
  | [] | [_] => 0
  | c₁ :: c₂ :: cs => (if c₁.1 = c₂.1 then 1 else 0) + chainBotLevels (c₂ :: cs)

/-- Number of adjacent equal column tops in a column-interval list. -/
def chainTopLevels : List (ℤ × ℤ) → ℕ
  | [] | [_] => 0
  | c₁ :: c₂ :: cs => (if c₁.2 = c₂.2 then 1 else 0) + chainTopLevels (c₂ :: cs)

private lemma chainLevels_eq_filter (proj : ℤ × ℤ → ℤ) :
    ∀ l : List (ℤ × ℤ),
      ((Finset.range (l.length - 1)).filter fun i ↦
        ∃ hi : i + 1 < l.length, proj (l[i]'(Nat.lt_of_succ_lt hi)) = proj (l[i + 1])).card =
      match l with
      | [] | [_] => 0
      | c₁ :: c₂ :: cs => (if proj c₁ = proj c₂ then 1 else 0) +
          ((Finset.range cs.length).filter fun i ↦
            ∃ hi : i + 1 < (c₂ :: cs).length,
              proj ((c₂ :: cs)[i]'(Nat.lt_of_succ_lt hi)) = proj ((c₂ :: cs)[i + 1])).card
  | [] | [_] => by simp
  | c₁ :: c₂ :: cs => by
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hbij : ((Finset.range (cs.length + 1)).filter fun i ↦
        ∃ hi : i + 1 < cs.length + 2,
          proj ((c₁ :: c₂ :: cs)[i]'(Nat.lt_of_succ_lt hi)) =
            proj ((c₁ :: c₂ :: cs)[i + 1])) =
      (if proj c₁ = proj c₂ then {0} else ∅) ∪
        ((Finset.range cs.length).filter fun i ↦
          ∃ hi : i + 1 < cs.length + 1,
            proj ((c₂ :: cs)[i]'(Nat.lt_of_succ_lt hi)) = proj ((c₂ :: cs)[i + 1])).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k; cases k with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
          List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
        split_ifs with h <;> simp [h]
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
          List.getElem_cons_succ, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Nat.succ.injEq, exists_eq_right]
        have h0 : j + 1 ∉ (if proj c₁ = proj c₂ then ({0} : Finset ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [h0, false_or]
    rw [hbij, Finset.card_union_of_disjoint]
    · congr 1
      · split_ifs <;> simp
      · exact Finset.card_map _
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Finset.mem_map.mp hx₂ with ⟨y, _, rfl⟩
      split_ifs at hx₁ <;> simp at hx₁

private lemma botLevels_eq_chainBotLevels (C : ColChain) :
    botLevels (chainCells C.cols) = chainBotLevels C.cols := by
  rw [botLevels_chainCells]
  suffices ∀ l : List (ℤ × ℤ),
      ((Finset.range (l.length - 1)).filter fun i ↦
        ∃ hi : i + 1 < l.length, (l[i]'(Nat.lt_of_succ_lt hi)).1 = (l[i + 1]).1).card =
        chainBotLevels l from this C.cols
  intro l; induction l with
  | nil => rfl
  | cons c₁ tl ih =>
    cases tl with
    | nil => simp [chainBotLevels]
    | cons c₂ cs =>
      have hsub := chainLevels_eq_filter Prod.fst (c₁ :: c₂ :: cs)
      refine hsub.trans ?_
      rw [chainBotLevels, ← ih]; rfl

private lemma topLevels_eq_chainTopLevels (C : ColChain) :
    topLevels (chainCells C.cols) = chainTopLevels C.cols := by
  rw [topLevels_chainCells]
  suffices ∀ l : List (ℤ × ℤ),
      ((Finset.range (l.length - 1)).filter fun i ↦
        ∃ hi : i + 1 < l.length, (l[i]'(Nat.lt_of_succ_lt hi)).2 = (l[i + 1]).2).card =
        chainTopLevels l from this C.cols
  intro l; induction l with
  | nil => rfl
  | cons c₁ tl ih =>
    cases tl with
    | nil => simp [chainTopLevels]
    | cons c₂ cs =>
      have hsub := chainLevels_eq_filter Prod.snd (c₁ :: c₂ :: cs)
      refine hsub.trans ?_
      rw [chainTopLevels, ← ih]; rfl

/-- Vertical translation of every `(bottom, top)` interval in `l` by `b`. -/
def shiftCols (b : ℤ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  l.map fun c ↦ (c.1 + b, c.2 + b)

lemma shiftCols_shiftCols (b₁ b₂ : ℤ) (l : List (ℤ × ℤ)) :
    shiftCols b₁ (shiftCols b₂ l) = shiftCols (b₁ + b₂) l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [shiftCols, List.map_cons] at ih ⊢
    rw [ih]; congr 1; ext <;> omega

lemma shiftCols_zero (l : List (ℤ × ℤ)) : shiftCols 0 l = l := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [shiftCols, List.map_cons, add_zero] at ih ⊢; rw [ih]

lemma chainHorizHalfPerim_shiftCols (b : ℤ) :
    ∀ l : List (ℤ × ℤ), chainHorizHalfPerim (shiftCols b l) = chainHorizHalfPerim l
  | [] => rfl
  | [c] => by simp [shiftCols]
  | c₁ :: c₂ :: cs => by
    have ih := chainHorizHalfPerim_shiftCols b (c₂ :: cs)
    simp only [shiftCols, List.map_cons] at ih ⊢
    rw [chainHorizHalfPerim_cons_cons, chainHorizHalfPerim_cons_cons, ih]; congr 1; congr 1; omega

lemma chainBotLevels_shiftCols (b : ℤ) :
    ∀ l : List (ℤ × ℤ), chainBotLevels (shiftCols b l) = chainBotLevels l
  | [] | [_] => rfl
  | c₁ :: c₂ :: cs => by
    have ih := chainBotLevels_shiftCols b (c₂ :: cs)
    simp only [shiftCols, List.map_cons, chainBotLevels] at ih ⊢
    rw [ih, add_right_cancel_iff]; simp

lemma chainTopLevels_shiftCols (b : ℤ) :
    ∀ l : List (ℤ × ℤ), chainTopLevels (shiftCols b l) = chainTopLevels l
  | [] | [_] => rfl
  | c₁ :: c₂ :: cs => by
    have ih := chainTopLevels_shiftCols b (c₂ :: cs)
    simp only [shiftCols, List.map_cons, chainTopLevels] at ih ⊢
    rw [ih, add_right_cancel_iff]; simp

/-- Single-column `ColChain` of height `a ≥ 1` anchored at the origin. -/
def singleColChain (a : ℕ) (ha : 1 ≤ a) : ColChain where
  cols := [(0, (a : ℤ))]
  ne_nil := List.cons_ne_nil _ _
  head_fst := rfl
  valid_intervals c hc := by
    rcases List.mem_singleton.mp hc with rfl; dsimp only; omega
  adj_overlap := List.isChain_singleton _

/-- Prepends a first column `[0, a)` to a `ColChain` `C'` shifted vertically by `b₂`. -/
def prependChain (a : ℕ) (ha : 1 ≤ a) (b₂ : ℤ) (C' : ColChain)
    (hov : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2)) : ColChain where
  cols := (0, (a : ℤ)) :: shiftCols b₂ C'.cols
  ne_nil := List.cons_ne_nil _ _
  head_fst := rfl
  valid_intervals c hc := by
    rcases List.mem_cons.mp hc with rfl | hmem
    · dsimp only; omega
    · simp only [shiftCols, List.mem_map] at hmem
      obtain ⟨c', hc', rfl⟩ := hmem
      have := C'.valid_intervals c' hc'; dsimp only; omega
  adj_overlap := by
    rcases hC' : C'.cols with _ | ⟨c₀, cs⟩
    · exact absurd hC' C'.ne_nil
    · have hf0 : c₀.1 = 0 := by have := C'.head_fst; simpa [hC'] using this
      have hf2 : (C'.cols.head C'.ne_nil).2 = c₀.2 := by simp [hC']
      rw [shiftCols, List.map_cons, List.isChain_cons_cons]
      refine ⟨by dsimp only; omega, ?_⟩
      have hch := hC' ▸ C'.adj_overlap
      rw [List.isChain_iff_getElem] at hch ⊢
      intro i hi1
      have hi1' : i + 1 < (c₀ :: cs).length := by
        simpa only [List.length_cons, List.length_map] using hi1
      have hlenm : i + 1 < (List.map (fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (c₀ :: cs)).length := by
        simpa only [List.length_map] using hi1'
      have h1 := List.getElem_map (f := fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (l := c₀ :: cs)
        (i := i) (h := Nat.lt_of_succ_lt hlenm)
      have h2 := List.getElem_map (f := fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (l := c₀ :: cs)
        (i := i + 1) (h := hlenm)
      change max (List.map (fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (c₀ :: cs))[i].1
          (List.map (fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (c₀ :: cs))[i + 1].1 <
        min (List.map (fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (c₀ :: cs))[i].2
          (List.map (fun c : ℤ × ℤ ↦ (c.1 + b₂, c.2 + b₂)) (c₀ :: cs))[i + 1].2
      rw [h1, h2]
      have := hch i hi1'
      dsimp only
      omega

private lemma prependChain_pred_lt {a : ℕ} (ha : 1 ≤ a) {b₂ : ℤ} {C' : ColChain}
    {hov : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2)}
    {i : Fin (prependChain a ha b₂ C' hov).cols.length} (hi : 0 < i.1) :
    i.1 - 1 < C'.cols.length := by
  have hlt := i.isLt
  simp only [prependChain, shiftCols, List.length_cons, List.length_map] at hlt
  omega

lemma isUnimodal_prependChain_iff {a : ℕ} (ha : 1 ≤ a) (b₂ : ℤ) (C' : ColChain)
    (hov : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2)) :
    (prependChain a ha b₂ C' hov).IsUnimodal ↔
      C'.IsUnimodal ∧
        (0 < b₂ → ∀ i j : Fin C'.cols.length, i ≤ j → (C'.cols[i.1]).1 ≤ (C'.cols[j.1]).1) ∧
        (b₂ + (C'.cols.head C'.ne_nil).2 < a →
          ∀ i j : Fin C'.cols.length, i ≤ j → (C'.cols[j.1]).2 ≤ (C'.cols[i.1]).2) := by
  let L := (prependChain a ha b₂ C' hov).cols
  have hlen : L.length = C'.cols.length + 1 := by simp [L, prependChain, shiftCols]
  have hpos : 0 < C'.cols.length := List.length_pos_iff.mpr C'.ne_nil
  have hc0_fst : (C'.cols[0]).1 = 0 := by rw [List.getElem_zero hpos, C'.head_fst]
  have hc0_snd : (C'.cols[0]).2 = (C'.cols.head C'.ne_nil).2 := by rw [List.getElem_zero hpos]
  have hL0 : L[0]'(by omega) = (0, (a : ℤ)) := rfl
  have hLsucc : ∀ i : Fin C'.cols.length,
      L[i.1 + 1]'(by omega) = ((C'.cols[i.1]).1 + b₂, (C'.cols[i.1]).2 + b₂) := fun i ↦ by
    simp [L, prependChain, shiftCols]
  have hfin : ∀ n, n < C'.cols.length → n + 1 < (prependChain a ha b₂ C' hov).cols.length := by
    intro n hn; simp only [prependChain, shiftCols, List.length_cons, List.length_map]; omega
  constructor
  · rintro ⟨hbot, htop⟩
    refine ⟨⟨fun i j k hij hjk ↦ ?_, fun i j k hij hjk ↦ ?_⟩, fun hb i j hij ↦ ?_,
      fun hu i j hij ↦ ?_⟩
    · have h := hbot ⟨i.1 + 1, hfin i.1 i.isLt⟩ ⟨j.1 + 1, hfin j.1 j.isLt⟩
        ⟨k.1 + 1, hfin k.1 k.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
      have h' : (L[j.1 + 1]'(by omega)).1 ≤
          max (L[i.1 + 1]'(by omega)).1 (L[k.1 + 1]'(by omega)).1 := h
      rw [hLsucc i, hLsucc j, hLsucc k] at h'; omega
    · have h := htop ⟨i.1 + 1, hfin i.1 i.isLt⟩ ⟨j.1 + 1, hfin j.1 j.isLt⟩
        ⟨k.1 + 1, hfin k.1 k.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
      have h' : min (L[i.1 + 1]'(by omega)).2 (L[k.1 + 1]'(by omega)).2 ≤
          (L[j.1 + 1]'(by omega)).2 := h
      rw [hLsucc i, hLsucc j, hLsucc k] at h'; omega
    · have h1 := hbot ⟨0, Nat.zero_lt_succ _⟩ ⟨1, hfin 0 hpos⟩ ⟨j.1 + 1, hfin j.1 j.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
      have h2 := hbot ⟨0, Nat.zero_lt_succ _⟩ ⟨i.1 + 1, hfin i.1 i.isLt⟩
        ⟨j.1 + 1, hfin j.1 j.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
      have hL1 : L[1]'(by omega) = (b₂, (C'.cols[0]).2 + b₂) := by
        simpa [hc0_fst] using hLsucc ⟨0, hpos⟩
      have h1' : (L[1]'(by omega)).1 ≤ max (L[0]'(by omega)).1 (L[j.1 + 1]'(by omega)).1 := h1
      have h2' : (L[i.1 + 1]'(by omega)).1 ≤
          max (L[0]'(by omega)).1 (L[j.1 + 1]'(by omega)).1 := h2
      rw [hL0, hL1, hLsucc j] at h1'; rw [hL0, hLsucc i, hLsucc j] at h2'
      omega
    · have h1 := htop ⟨0, Nat.zero_lt_succ _⟩ ⟨1, hfin 0 hpos⟩ ⟨j.1 + 1, hfin j.1 j.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
      have h2 := htop ⟨0, Nat.zero_lt_succ _⟩ ⟨i.1 + 1, hfin i.1 i.isLt⟩
        ⟨j.1 + 1, hfin j.1 j.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega)) (Fin.le_def.mpr (by dsimp only; omega))
      have hL1 : L[1]'(by omega) = (b₂, (C'.cols.head C'.ne_nil).2 + b₂) := by
        simpa [hc0_fst, hc0_snd] using hLsucc ⟨0, hpos⟩
      have h1' : min (L[0]'(by omega)).2 (L[j.1 + 1]'(by omega)).2 ≤ (L[1]'(by omega)).2 := h1
      have h2' : min (L[0]'(by omega)).2 (L[j.1 + 1]'(by omega)).2 ≤
          (L[i.1 + 1]'(by omega)).2 := h2
      rw [hL0, hL1, hLsucc j] at h1'; rw [hL0, hLsucc i, hLsucc j] at h2'
      omega
  · rintro ⟨⟨hbot', htop'⟩, hbm, hum⟩
    refine ⟨fun i j k hij hjk ↦ ?_, fun i j k hij hjk ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · change (L[j.1]).1 ≤ max (L[i.1]).1 (L[k.1]).1
          have hij_eq : j.1 = i.1 := by omega
          simp [hij_eq]
        · let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha hjpos⟩
          let k' : Fin C'.cols.length := ⟨k.1 - 1, prependChain_pred_lt ha (by omega)⟩
          have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
          have hk_eq : k.1 = k'.1 + 1 := by dsimp only [k']; omega
          change (L[j.1]).1 ≤ max (L[i.1]).1 (L[k.1]).1
          simp only [hi0, hj_eq, hk_eq, hL0, hLsucc]
          by_cases hb : 0 < b₂
          · have h0j := hbm hb ⟨0, hpos⟩ j' (Fin.le_def.mpr (by dsimp only; omega))
            have hjk' := hbm hb j' k' (Fin.le_def.mpr (by dsimp only [j', k']; omega))
            dsimp only at h0j; rw [hc0_fst] at h0j; omega
          · have hu0 := hbot' ⟨0, hpos⟩ j' k' (Fin.le_def.mpr (by dsimp only; omega))
              (Fin.le_def.mpr (by dsimp only [j', k']; omega))
            dsimp only at hu0; rw [hc0_fst] at hu0; omega
      · let i' : Fin C'.cols.length := ⟨i.1 - 1, prependChain_pred_lt ha hipos⟩
        let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha (by omega)⟩
        let k' : Fin C'.cols.length := ⟨k.1 - 1, prependChain_pred_lt ha (by omega)⟩
        have hi_eq : i.1 = i'.1 + 1 := by dsimp only [i']; omega
        have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
        have hk_eq : k.1 = k'.1 + 1 := by dsimp only [k']; omega
        change (L[j.1]).1 ≤ max (L[i.1]).1 (L[k.1]).1
        simp only [hi_eq, hj_eq, hk_eq, hLsucc]
        have := hbot' i' j' k' (Fin.le_def.mpr (by dsimp only [i', j']; omega))
          (Fin.le_def.mpr (by dsimp only [j', k']; omega))
        omega
    · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · change min (L[i.1]).2 (L[k.1]).2 ≤ (L[j.1]).2
          have hij_eq : j.1 = i.1 := by omega
          simp [hij_eq]
        · let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha hjpos⟩
          let k' : Fin C'.cols.length := ⟨k.1 - 1, prependChain_pred_lt ha (by omega)⟩
          have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
          have hk_eq : k.1 = k'.1 + 1 := by dsimp only [k']; omega
          change min (L[i.1]).2 (L[k.1]).2 ≤ (L[j.1]).2
          simp only [hi0, hj_eq, hk_eq, hL0, hLsucc]
          by_cases hu : b₂ + (C'.cols.head C'.ne_nil).2 < a
          · have hjk' := hum hu j' k' (Fin.le_def.mpr (by dsimp only [j', k']; omega))
            omega
          · have hu0 := htop' ⟨0, hpos⟩ j' k' (Fin.le_def.mpr (by dsimp only; omega))
              (Fin.le_def.mpr (by dsimp only [j', k']; omega))
            dsimp only at hu0; rw [hc0_snd] at hu0; omega
      · let i' : Fin C'.cols.length := ⟨i.1 - 1, prependChain_pred_lt ha hipos⟩
        let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha (by omega)⟩
        let k' : Fin C'.cols.length := ⟨k.1 - 1, prependChain_pred_lt ha (by omega)⟩
        have hi_eq : i.1 = i'.1 + 1 := by dsimp only [i']; omega
        have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
        have hk_eq : k.1 = k'.1 + 1 := by dsimp only [k']; omega
        change min (L[i.1]).2 (L[k.1]).2 ≤ (L[j.1]).2
        simp only [hi_eq, hj_eq, hk_eq, hLsucc]
        have := htop' i' j' k' (Fin.le_def.mpr (by dsimp only [i', j']; omega))
          (Fin.le_def.mpr (by dsimp only [j', k']; omega))
        omega

lemma isBotMonotone_prependChain_iff {a : ℕ} (ha : 1 ≤ a) (b₂ : ℤ) (C' : ColChain)
    (hov : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2)) :
    IsBotMonotone (chainCells (prependChain a ha b₂ C' hov).cols) ↔
      0 ≤ b₂ ∧ IsBotMonotone (chainCells C'.cols) := by
  rw [isBotMonotone_chainCells, isBotMonotone_chainCells]
  let L := (prependChain a ha b₂ C' hov).cols
  have hlen : L.length = C'.cols.length + 1 := by simp [L, prependChain, shiftCols]
  have hpos : 0 < C'.cols.length := List.length_pos_iff.mpr C'.ne_nil
  have hc0_fst : (C'.cols[0]).1 = 0 := by rw [List.getElem_zero hpos, C'.head_fst]
  have hfin : ∀ n, n < C'.cols.length → n + 1 < (prependChain a ha b₂ C' hov).cols.length := by
    intro n hn; simp only [prependChain, shiftCols, List.length_cons, List.length_map]; omega
  constructor
  · intro h
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · have h01 := h ⟨0, by simp only [prependChain, shiftCols, List.length_cons,
          List.length_map]; omega⟩ ⟨1, hfin 0 hpos⟩ (Fin.le_def.mpr (by dsimp only; omega))
      have h01' : (L[0]'(by omega)).1 ≤ (L[1]'(by omega)).1 := h01
      simp only [L, prependChain, shiftCols, List.getElem_cons_zero, List.getElem_cons_succ,
        List.getElem_map, hc0_fst] at h01'
      omega
    · have hij' := h ⟨i.1 + 1, hfin i.1 i.isLt⟩ ⟨j.1 + 1, hfin j.1 j.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega))
      have hij'' : (L[i.1 + 1]'(by omega)).1 ≤ (L[j.1 + 1]'(by omega)).1 := hij'
      simp only [L, prependChain, shiftCols, List.getElem_cons_succ, List.getElem_map] at hij''
      omega
  · rintro ⟨hb, hm⟩ i j hij
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hij_eq : j.1 = i.1 := by omega
        simp [hij_eq]
      · let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha hjpos⟩
        have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
        have h0j := hm ⟨0, hpos⟩ j' (Fin.le_def.mpr (by dsimp only; omega))
        dsimp only at h0j; rw [hc0_fst] at h0j
        change (L[i.1]).1 ≤ (L[j.1]).1
        simp only [hi0, hj_eq, L, prependChain, shiftCols, List.getElem_cons_zero,
          List.getElem_cons_succ, List.getElem_map]; omega
    · let i' : Fin C'.cols.length := ⟨i.1 - 1, prependChain_pred_lt ha hipos⟩
      let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha (by omega)⟩
      have hi_eq : i.1 = i'.1 + 1 := by dsimp only [i']; omega
      have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
      have hij' := hm i' j' (Fin.le_def.mpr (by dsimp only [i', j']; omega))
      change (L[i.1]).1 ≤ (L[j.1]).1
      simp only [hi_eq, hj_eq, L, prependChain, shiftCols, List.getElem_cons_succ,
        List.getElem_map]; omega

lemma isTopMonotone_prependChain_iff {a : ℕ} (ha : 1 ≤ a) (b₂ : ℤ) (C' : ColChain)
    (hov : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2)) :
    IsTopMonotone (chainCells (prependChain a ha b₂ C' hov).cols) ↔
      b₂ + (C'.cols.head C'.ne_nil).2 ≤ a ∧ IsTopMonotone (chainCells C'.cols) := by
  rw [isTopMonotone_chainCells, isTopMonotone_chainCells]
  let L := (prependChain a ha b₂ C' hov).cols
  have hlen : L.length = C'.cols.length + 1 := by simp [L, prependChain, shiftCols]
  have hpos : 0 < C'.cols.length := List.length_pos_iff.mpr C'.ne_nil
  have hc0_snd : (C'.cols[0]).2 = (C'.cols.head C'.ne_nil).2 := by rw [List.getElem_zero hpos]
  have hfin : ∀ n, n < C'.cols.length → n + 1 < (prependChain a ha b₂ C' hov).cols.length := by
    intro n hn; simp only [prependChain, shiftCols, List.length_cons, List.length_map]; omega
  constructor
  · intro h
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · have h01 := h ⟨0, by simp only [prependChain, shiftCols, List.length_cons,
          List.length_map]; omega⟩ ⟨1, hfin 0 hpos⟩ (Fin.le_def.mpr (by dsimp only; omega))
      have h01' : (L[1]'(by omega)).2 ≤ (L[0]'(by omega)).2 := h01
      simp only [L, prependChain, shiftCols, List.getElem_cons_zero, List.getElem_cons_succ,
        List.getElem_map, hc0_snd] at h01'
      omega
    · have hij' := h ⟨i.1 + 1, hfin i.1 i.isLt⟩ ⟨j.1 + 1, hfin j.1 j.isLt⟩
        (Fin.le_def.mpr (by dsimp only; omega))
      have hij'' : (L[j.1 + 1]'(by omega)).2 ≤ (L[i.1 + 1]'(by omega)).2 := hij'
      simp only [L, prependChain, shiftCols, List.getElem_cons_succ, List.getElem_map] at hij''
      omega
  · rintro ⟨hu, hm⟩ i j hij
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hij_eq : j.1 = i.1 := by omega
        simp [hij_eq]
      · let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha hjpos⟩
        have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
        have h0j := hm ⟨0, hpos⟩ j' (Fin.le_def.mpr (by dsimp only; omega))
        dsimp only at h0j; rw [hc0_snd] at h0j
        change (L[j.1]).2 ≤ (L[i.1]).2
        simp only [hi0, hj_eq, L, prependChain, shiftCols, List.getElem_cons_zero,
          List.getElem_cons_succ, List.getElem_map]; omega
    · let i' : Fin C'.cols.length := ⟨i.1 - 1, prependChain_pred_lt ha hipos⟩
      let j' : Fin C'.cols.length := ⟨j.1 - 1, prependChain_pred_lt ha (by omega)⟩
      have hi_eq : i.1 = i'.1 + 1 := by dsimp only [i']; omega
      have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
      have hij' := hm i' j' (Fin.le_def.mpr (by dsimp only [i', j']; omega))
      change (L[j.1]).2 ≤ (L[i.1]).2
      simp only [hi_eq, hj_eq, L, prependChain, shiftCols, List.getElem_cons_succ,
        List.getElem_map]; omega

/-- Generating series of `CCP` polyominoes of first-column height `a` whose `ColChain` satisfies
`Q`. -/
noncomputable def chainGenSeries (Q : ColChain → Prop) (a : ℕ) : BivSeries :=
  genSeriesOf id Function.injective_id fun ν ↦ Q (ccpEquivColChain ν) ∧ firstColHeight ν.1 = a

lemma chainGenSeries_def (Q : ColChain → Prop) (a : ℕ) :
    chainGenSeries Q a = genSeriesOf id Function.injective_id fun ν ↦
      Q (ccpEquivColChain ν) ∧ firstColHeight ν.1 = a := rfl

lemma F_a_eq_chainGenSeries (a : ℕ) : F_a a = chainGenSeries (fun _ ↦ True) a := by
  simp [F_a, chainGenSeries]

private lemma genSeriesOf_eq_chainGenSeries {α : Type*} (f : α → CCP) (hf : Function.Injective f)
    (Q : ColChain → Prop) (hQ : ∀ ν : CCP, Q (ccpEquivColChain ν) ↔ ∃ x : α, f x = ν) (a : ℕ) :
    genSeriesOf f hf (fun x ↦ firstColHeight (f x).1 = a) = chainGenSeries Q a := by
  refine bivSeries_ext fun m k ↦ ?_
  simp only [genSeriesOf, chainGenSeries, bivCoeff, PowerSeries.coeff_mk]
  refine Finset.sum_bij (fun x _ ↦ f x) ?_ (fun _ _ _ _ h ↦ hf h) ?_ (fun _ _ ↦ rfl)
  · intro x hx
    obtain ⟨ha, hm, hk⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact (Set.Finite.mem_toFinset _).mpr ⟨⟨(hQ (f x)).mpr ⟨x, rfl⟩, ha⟩, hm, hk⟩
  · intro ν hν
    obtain ⟨⟨hQν, ha⟩, hm, hk⟩ := (Set.Finite.mem_toFinset _).mp hν
    obtain ⟨x, rfl⟩ := (hQ _).mp hQν
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr ⟨ha, hm, hk⟩, rfl⟩

lemma G_a_eq_chainGenSeries (a : ℕ) :
    G_a a = chainGenSeries ColChain.IsUnimodal a := by
  refine genSeriesOf_eq_chainGenSeries _ _ _ (fun ν ↦ ?_) a
  rw [← isRowConvex_ccpEquivColChain_iff, Equiv.symm_apply_apply]
  exact ⟨fun hrc ↦ ⟨⟨ν.1, ⟨ν.isPolyomino, ν.isColumnConvex, hrc⟩, ν.isOriginAnchored⟩, rfl⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ x.isConvexPolyomino.2.2⟩

lemma G_t_a_eq_chainGenSeries (a : ℕ) :
    G_t_a a = chainGenSeries (fun C ↦ C.IsUnimodal ∧ IsTopMonotone (chainCells C.cols)) a := by
  refine genSeriesOf_eq_chainGenSeries _ _ _ (fun ν ↦ ?_) a
  rw [← isRowConvex_ccpEquivColChain_iff, ← ccpEquivColChain_symm_val, Equiv.symm_apply_apply]
  exact ⟨fun ⟨hrc, htm⟩ ↦
      ⟨⟨ν.1, ⟨ν.isPolyomino, ν.isColumnConvex, hrc⟩, ν.isOriginAnchored, htm⟩, rfl⟩,
    fun ⟨x, hx⟩ ↦ ⟨hx ▸ x.isConvexPolyomino.2.2, hx ▸ x.isTopMonotone⟩⟩

lemma G_b_a_eq_chainGenSeries (a : ℕ) :
    G_b_a a = chainGenSeries (fun C ↦ C.IsUnimodal ∧ IsBotMonotone (chainCells C.cols)) a := by
  refine genSeriesOf_eq_chainGenSeries _ _ _ (fun ν ↦ ?_) a
  rw [← isRowConvex_ccpEquivColChain_iff, ← ccpEquivColChain_symm_val, Equiv.symm_apply_apply]
  exact ⟨fun ⟨hrc, hbm⟩ ↦
      ⟨⟨ν.1, ⟨ν.isPolyomino, ν.isColumnConvex, hrc⟩, ν.isOriginAnchored, hbm⟩, rfl⟩,
    fun ⟨x, hx⟩ ↦ ⟨hx ▸ x.isConvexPolyomino.2.2, hx ▸ x.isBotMonotone⟩⟩

lemma G_bt_a_eq_chainGenSeries (a : ℕ) :
    G_bt_a a = chainGenSeries (fun C ↦ C.IsUnimodal ∧
      IsBotMonotone (chainCells C.cols) ∧ IsTopMonotone (chainCells C.cols)) a := by
  refine genSeriesOf_eq_chainGenSeries _ _ _ (fun ν ↦ ?_) a
  rw [← isRowConvex_ccpEquivColChain_iff, ← ccpEquivColChain_symm_val, Equiv.symm_apply_apply]
  exact ⟨fun ⟨hrc, hbm, htm⟩ ↦
      ⟨⟨ν.1, ⟨ν.isPolyomino, ν.isColumnConvex, hrc⟩, ν.isOriginAnchored, hbm, htm⟩, rfl⟩,
    fun ⟨x, hx⟩ ↦ ⟨hx ▸ x.isConvexPolyomino.2.2, hx ▸ x.isBotMonotone, hx ▸ x.isTopMonotone⟩⟩

/-- Monomial weight factor contributed by prepending a first column of height `a` to a second
column of height `s` at bottom offset `b₂`. -/
noncomputable def glueTerm (a s : ℕ) (b₂ : ℤ) : BivSeries :=
  (if b₂ = 0 then pSer else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qSer else 1) *
    xSer * ySer ^ ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat

lemma glueTerm_def (a s : ℕ) (b₂ : ℤ) :
    glueTerm a s b₂ =
      (if b₂ = 0 then pSer else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qSer else 1) *
        xSer * ySer ^ ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat := rfl

private lemma bivCoeff_glueTerm_mul (a s : ℕ) (b₂ : ℤ) (S : BivSeries) (m k : ℕ) :
    bivCoeff m k (glueTerm a s b₂ * S) =
      match m with
      | 0 => 0
      | m' + 1 =>
        let dy := ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat
        if dy ≤ k then
          (if b₂ = 0 then pVar else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qVar else 1) *
            bivCoeff m' (k - dy) S
        else 0 := by
  have hw : (if b₂ = 0 then pSer else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qSer else 1) =
      PowerSeries.C (PowerSeries.C
        ((if b₂ = 0 then pVar else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qVar else 1))) := by
    split_ifs <;> simp [pSer, qSer]
  let dy := ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat
  have hgy : glueTerm a s b₂ * S =
      PowerSeries.X * (PowerSeries.C (PowerSeries.C
        ((if b₂ = 0 then pVar else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qVar else 1)) *
        PowerSeries.X ^ dy) * S) := by
    simp only [glueTerm, hw, xSer, ySer, dy, map_pow, map_mul]; ring
  rw [hgy]
  cases m with
  | zero => simp [bivCoeff]
  | succ m' =>
    dsimp only
    rw [bivCoeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1 (PowerSeries.C
          ((if b₂ = 0 then pVar else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qVar else 1)) *
          PowerSeries.X ^ dy) * PowerSeries.coeff p.2 (PowerSeries.coeff m' S) =
        if p.1 = dy then
          ((if b₂ = 0 then pVar else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qVar else 1)) *
            PowerSeries.coeff p.2 (PowerSeries.coeff m' S)
        else 0 := fun p _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hdy : dy ≤ k
    · rw [Finset.sum_eq_single (dy, k - dy)]
      · simp only [↓reduceIte, bivCoeff]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hdy h).symm
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ dy := fun h ↦ hne (Prod.ext h (by omega))
        simp [hp1]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdy)]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ dy := by omega
      simp [hp1]

lemma chainGenSeries_decomp {a : ℕ} (ha : 1 ≤ a) (Q : ColChain → Prop)
    (Q_tail : ℕ → ℤ → ColChain → Prop)
    (hsingle : Q (singleColChain a ha))
    (hprep : ∀ (s : ℕ) (b₂ : ℤ) (C' : ColChain)
      (hov : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2)),
      firstColHeight (chainCells C'.cols) = s →
        (Q (prependChain a ha b₂ C' hov) ↔ Q_tail s b₂ C')) :
    chainGenSeries Q a = xSer * ySer ^ a +
      PowerSeries.mk fun m ↦ PowerSeries.mk fun k ↦
        ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
          bivCoeff m k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s) := by
  refine bivSeries_ext fun m k ↦ ?_
  have hxya : bivCoeff m k (xSer * ySer ^ a) = if m = 1 ∧ k = a then 1 else 0 := by
    rw [xSer, ySer, ← map_pow]
    cases m with
    | zero => simp [bivCoeff]
    | succ m' =>
      cases m' with
      | zero => simp [bivCoeff]
      | succ m'' =>
        change PowerSeries.coeff k (PowerSeries.coeff (m'' + 2)
          (PowerSeries.X * PowerSeries.C (PowerSeries.X ^ a))) = _
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)).symm
  have hzero_col : ∀ P' s' k', bivCoeff 0 k' (chainGenSeries P' s') = 0 := by
    intro P' s' k'
    simp only [chainGenSeries, genSeriesOf, bivCoeff, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun ν hν ↦ False.elim ?_
    obtain ⟨_, hm0, _⟩ := (Set.Finite.mem_toFinset _).mp hν
    exact Finset.card_ne_zero.mpr ⟨0, ν.isOriginAnchored.1⟩ hm0
  rw [bivCoeff_add, hxya]
  simp only [bivCoeff, PowerSeries.coeff_mk]
  cases m with
  | zero =>
    change bivCoeff 0 k (chainGenSeries Q a) = (if 0 = 1 ∧ k = a then 1 else 0) +
      ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff 0 k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s)
    have hrhs0 : (∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff 0 k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ by
        rw [bivCoeff_glueTerm_mul]
    rw [hrhs0, add_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by omega))]
    exact hzero_col Q a k
  | succ m' =>
    cases m' with
    | zero =>
      have hrhs0 : (∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
          bivCoeff 1 k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
        rw [bivCoeff_glueTerm_mul]; dsimp only
        by_cases hdy : ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat ≤ k
        · simp only [hdy, ↓reduceIte, hzero_col, mul_zero]
        · simp [hdy]
      change bivCoeff 1 k (chainGenSeries Q a) = (if 1 = 1 ∧ k = a then 1 else 0) +
        ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
          bivCoeff 1 k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s)
      rw [hrhs0, add_zero]
      simp only [chainGenSeries, genSeriesOf, bivCoeff, PowerSeries.coeff_mk, true_and]
      let ν₀ := ccpEquivColChain.symm (singleColChain a ha)
      have hν₀_chain : ccpEquivColChain ν₀ = singleColChain a ha := Equiv.apply_symm_apply _ _
      have hν₀_col : colCount ν₀.1 = 1 := by
        have h1 := colCount_chainCells (ccpEquivColChain ν₀)
        rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
        rw [h1, hν₀_chain]; simp [singleColChain]
      have hν₀_fch : firstColHeight ν₀.1 = a := by
        have h1 := firstColHeight_chainCells (ccpEquivColChain ν₀)
        rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
        rw [h1, hν₀_chain]; simp [singleColChain]
      have hν₀_hh : horizHalfPerim ν₀.1 = a := by
        have h1 := horizHalfPerim_chainCells (ccpEquivColChain ν₀)
        rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
        rw [h1, hν₀_chain]; simp only [singleColChain]; rw [chainHorizHalfPerim_singleton]; simp
      have hν₀_wt : polyWeight ν₀.1 = 1 := by
        have hb : botLevels ν₀.1 = 0 := by
          have h1 := botLevels_eq_chainBotLevels (ccpEquivColChain ν₀)
          rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
          rw [h1, hν₀_chain]; simp [singleColChain, chainBotLevels]
        have hu : topLevels ν₀.1 = 0 := by
          have h1 := topLevels_eq_chainTopLevels (ccpEquivColChain ν₀)
          rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
          rw [h1, hν₀_chain]; simp [singleColChain, chainTopLevels]
        simp [polyWeight, hb, hu]
      split_ifs with hka
      · refine (Finset.sum_eq_single ν₀ ?_ ?_).trans hν₀_wt
        · intro ν hν hne
          exfalso; apply hne
          obtain ⟨⟨_, hfch⟩, hcc, _⟩ := (Set.Finite.mem_toFinset _).mp hν
          apply ccpEquivColChain.injective
          rw [hν₀_chain]; ext1
          have hlen1 : (ccpEquivColChain ν).cols.length = 1 := by
            have hcol := colCount_chainCells (ccpEquivColChain ν)
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at hcol
            exact hcol.symm.trans hcc
          rcases hls : (ccpEquivColChain ν).cols with _ | ⟨c₀, tl⟩
          · simp [hls] at hlen1
          · have htl : tl = [] := by simpa [hls] using hlen1
            subst htl
            have hf0 : c₀.1 = 0 := by
              have := (ccpEquivColChain ν).head_fst; simpa [hls] using this
            have hf2 : c₀.2 = (a : ℤ) := by
              have hfh := firstColHeight_chainCells (ccpEquivColChain ν)
              rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply, hfch] at hfh
              have hlt := (ccpEquivColChain ν).valid_intervals c₀ (by simp [hls])
              simp only [hls, List.head_cons] at hfh; rw [hf0] at hlt; omega
            have hc0 : c₀ = (0, (a : ℤ)) := Prod.ext hf0 hf2
            simp [singleColChain, hc0]
        · intro hnot
          exfalso; apply hnot
          exact (Set.Finite.mem_toFinset _).mpr ⟨⟨hν₀_chain.symm ▸ hsingle, hν₀_fch⟩, hν₀_col,
            hka ▸ hν₀_hh⟩
      · refine Finset.sum_eq_zero fun ν hν ↦ False.elim (hka ?_)
        obtain ⟨⟨_, hfch⟩, hcc, hhh⟩ := (Set.Finite.mem_toFinset _).mp hν
        have hlen1 : (ccpEquivColChain ν).cols.length = 1 := by
          have hcol := colCount_chainCells (ccpEquivColChain ν)
          rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at hcol
          exact hcol.symm.trans hcc
        have hhh' := horizHalfPerim_chainCells (ccpEquivColChain ν)
        have hfch' := firstColHeight_chainCells (ccpEquivColChain ν)
        rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at hhh' hfch'
        rcases hls : (ccpEquivColChain ν).cols with _ | ⟨c₀, tl⟩
        · simp [hls] at hlen1
        · have htl : tl = [] := by simpa [hls] using hlen1
          subst htl
          have hf0 : c₀.1 = 0 := by have := (ccpEquivColChain ν).head_fst; simpa [hls] using this
          have hlt := (ccpEquivColChain ν).valid_intervals c₀ (by simp [hls])
          simp only [hls, List.head_cons, hf0] at hfch' hlt
          rw [hls, chainHorizHalfPerim_singleton, hf0, sub_zero] at hhh'
          have hkk : horizHalfPerim ν.1 = k := hhh
          have haa : firstColHeight ν.1 = a := hfch
          omega
    | succ m'' =>
      change bivCoeff (m'' + 2) k (chainGenSeries Q a) =
        (if m'' + 2 = 1 ∧ k = a then 1 else 0) +
          ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
            bivCoeff (m'' + 2) k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s)
      have hfalse : (if m'' + 2 = 1 ∧ k = a then (1 : CoeffPQ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
      rw [hfalse, zero_add]
      let S := (finite_fiber_of_inj Function.injective_id
        (fun ν : CCP ↦ Q (ccpEquivColChain ν) ∧ firstColHeight ν.1 = a) (m'' + 2) k).toFinset
      have hS_lhs : bivCoeff (m'' + 2) k (chainGenSeries Q a) = ∑ ν ∈ S, polyWeight ν.1 := by
        simp only [chainGenSeries, genSeriesOf, bivCoeff, PowerSeries.coeff_mk]; rfl
      rw [hS_lhs]
      let sndB (ν : CCP) : ℤ := ((ccpEquivColChain ν).cols.getD 1 (0, 0)).1
      let sndS (ν : CCP) : ℕ :=
        (((ccpEquivColChain ν).cols.getD 1 (0, 0)).2 -
          ((ccpEquivColChain ν).cols.getD 1 (0, 0)).1).toNat
      have hdecomp : ∀ ν ∈ S, ∃ (c₁ : ℤ × ℤ) (cs : List (ℤ × ℤ)),
          (ccpEquivColChain ν).cols = (0, (a : ℤ)) :: c₁ :: cs ∧ cs.length = m'' ∧
            sndB ν = c₁.1 ∧ (sndS ν : ℤ) = c₁.2 - c₁.1 ∧ 1 ≤ sndS ν ∧ sndS ν ≤ k ∧
            c₁.1 ∈ Finset.Icc (1 - (sndS ν : ℤ)) ((a : ℤ) - 1) := by
        intro ν hν
        obtain ⟨⟨_, hfch⟩, hcc, hhh⟩ := (Set.Finite.mem_toFinset _).mp hν
        let C := ccpEquivColChain ν
        have hlen : C.cols.length = m'' + 2 := by
          have := colCount_chainCells C
          rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at this
          exact this.symm.trans hcc
        rcases hls : C.cols with _ | ⟨c₀, _ | ⟨c₁, cs⟩⟩
        · simp [hls] at hlen
        · simp [hls] at hlen
        · have hf0 : c₀.1 = 0 := by have := C.head_fst; simpa [hls] using this
          have hf2 : c₀.2 = (a : ℤ) := by
            have hfh := firstColHeight_chainCells C
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply, hfch] at hfh
            have hlt0 := C.valid_intervals c₀ (by simp [hls])
            simp only [hls, List.head_cons] at hfh; rw [hf0] at hlt0; omega
          have hc0 : c₀ = (0, (a : ℤ)) := Prod.ext hf0 hf2
          have hlt1 : c₁.1 < c₁.2 := C.valid_intervals c₁ (by simp [hls])
          have hov0 : max 0 c₁.1 < min (a : ℤ) c₁.2 := by
            have hch := hls ▸ C.adj_overlap
            rw [hc0, List.isChain_cons_cons] at hch; exact hch.1
          have hsndB : sndB ν = c₁.1 := by simp [sndB, C, hls]
          have hsndS : (sndS ν : ℤ) = c₁.2 - c₁.1 := by
            change (((C.cols.getD 1 (0, 0)).2 - (C.cols.getD 1 (0, 0)).1).toNat : ℤ) = c₁.2 - c₁.1
            rw [hls]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
          have hhhC : chainHorizHalfPerim ((0, (a : ℤ)) :: c₁ :: cs) = k := by
            have h1 := horizHalfPerim_chainCells C
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
            rw [show horizHalfPerim ν.1 = k from hhh, hls, hc0] at h1
            exact h1.symm
          have hs_le_hh : sndS ν ≤ chainHorizHalfPerim (c₁ :: cs) := by
            let C₁ : ColChain :=
              ⟨shiftCols (-c₁.1) (c₁ :: cs), by simp [shiftCols], by simp [shiftCols],
                fun d hd ↦ by
                  simp only [shiftCols, List.mem_map] at hd; obtain ⟨d', hd', rfl⟩ := hd
                  have := C.valid_intervals d' (by simp [hls, hd']); dsimp only; omega,
                by
                  have hch := hls ▸ C.adj_overlap
                  rw [List.isChain_cons_cons] at hch
                  have h2 := hch.2
                  rw [List.isChain_iff_getElem] at h2 ⊢
                  simp only [shiftCols, List.length_map, List.getElem_map]
                  intro i hi1; have := h2 i hi1; omega⟩
            have hle := firstColHeight_le_horizHalfPerim (chainCells C₁.cols)
            rw [firstColHeight_chainCells, horizHalfPerim_chainCells,
              chainHorizHalfPerim_shiftCols] at hle
            simpa [C₁, shiftCols, sndS, C, hls] using hle
          rw [chainHorizHalfPerim_cons_cons] at hhhC
          exact ⟨c₁, cs, by rw [hc0], by simpa [hls] using hlen, hsndB, hsndS,
            by omega, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [sum_partition_by S (Finset.Icc 1 k) sndS (fun ν hν ↦ by
        obtain ⟨_, _, _, _, _, _, h1, h2, _⟩ := hdecomp ν hν
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [sum_partition_by (S.filter fun ν ↦ sndS ν = s) (Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1))
        sndB (fun ν hν ↦ by
          obtain ⟨hνS, rfl⟩ := Finset.mem_filter.mp hν
          obtain ⟨_, _, _, _, hb, _, _, _, hIcc⟩ := hdecomp ν hνS; rwa [hb])]
      refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
      rw [bivCoeff_glueTerm_mul]; dsimp only
      let dy := ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat
      have hs_pos : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hb₂_Icc := Finset.mem_Icc.mp hb₂
      by_cases hdyk : dy ≤ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdyk h]
        simp only [chainGenSeries, genSeriesOf, bivCoeff, PowerSeries.coeff_mk, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun ν' hν' ↦
            ccpEquivColChain.symm (prependChain a ha b₂ (ccpEquivColChain ν') (by
              obtain ⟨⟨_, hfch'⟩, _, _⟩ := (Set.Finite.mem_toFinset _).mp hν'
              have hfh := firstColHeight_chainCells (ccpEquivColChain ν')
              rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply, hfch'] at hfh
              have hpos' : 0 < (ccpEquivColChain ν').cols.length :=
                List.length_pos_iff.mpr (ccpEquivColChain ν').ne_nil
              have hlt' := (ccpEquivColChain ν').valid_intervals _ (List.getElem_mem hpos')
              rw [List.getElem_zero hpos', (ccpEquivColChain ν').head_fst] at hlt'
              have hh2 : ((ccpEquivColChain ν').cols.head (ccpEquivColChain ν').ne_nil).2 = s := by
                omega
              rw [hh2]; omega))) ?_ ?_ ?_ ?_
        · intro ν' hν'
          obtain ⟨⟨hQt, hfch'⟩, hcc', hhh'⟩ := (Set.Finite.mem_toFinset _).mp hν'
          let C' := ccpEquivColChain ν'
          have hpos' : 0 < C'.cols.length := List.length_pos_iff.mpr C'.ne_nil
          have hh2 : (C'.cols.head C'.ne_nil).2 = s := by
            have hfh := firstColHeight_chainCells C'
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply, hfch'] at hfh
            have hlt' := C'.valid_intervals _ (List.getElem_mem hpos')
            rw [List.getElem_zero hpos', C'.head_fst] at hlt'; omega
          have hov' : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2) := by
            rw [hh2]; omega
          let ν := ccpEquivColChain.symm (prependChain a ha b₂ C' hov')
          have hCν : ccpEquivColChain ν = prependChain a ha b₂ C' hov' := Equiv.apply_symm_apply _ _
          have hlen' : C'.cols.length = m'' + 1 := by
            have := colCount_chainCells C'
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at this
            exact this.symm.trans hcc'
          have hhhC' : chainHorizHalfPerim C'.cols = k - dy := by
            have := horizHalfPerim_chainCells C'
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at this
            exact this.symm.trans hhh'
          have hQν : Q (ccpEquivColChain ν) := by
            rw [hCν]; exact (hprep s b₂ C' hov' (by
              rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply]; exact hfch')).mpr hQt
          have hfchν : firstColHeight ν.1 = a := by
            rw [ccpEquivColChain_symm_val, firstColHeight_chainCells]
            simp only [prependChain, List.head_cons]; omega
          have hccν : colCount ν.1 = m'' + 2 := by
            rw [ccpEquivColChain_symm_val, colCount_chainCells]
            simp [prependChain, shiftCols, hlen']
          have hhhν : horizHalfPerim ν.1 = k := by
            rw [ccpEquivColChain_symm_val, horizHalfPerim_chainCells]
            rcases hls' : C'.cols with _ | ⟨c₀', cs'⟩
            · exact absurd hls' C'.ne_nil
            · have hc0' : c₀' = (0, (s : ℤ)) := Prod.ext
                (by have := C'.head_fst; simpa [hls'] using this)
                (by simpa [hls'] using hh2)
              have hh_eq : chainHorizHalfPerim (prependChain a ha b₂ C' hov').cols =
                  dy + chainHorizHalfPerim C'.cols := by
                simp only [prependChain, hls', hc0', shiftCols, List.map_cons]
                rw [chainHorizHalfPerim_cons_cons]
                have hsh : chainHorizHalfPerim ((0 + b₂, (s : ℤ) + b₂) ::
                    List.map (fun c ↦ (c.1 + b₂, c.2 + b₂)) cs') =
                    chainHorizHalfPerim (shiftCols b₂ ((0, (s : ℤ)) :: cs')) := rfl
                rw [hsh, chainHorizHalfPerim_shiftCols]
                congr 1; dsimp only [dy]; congr 1; omega
              rw [hh_eq, hhhC']; omega
          have hsnd : sndS ν = s ∧ sndB ν = b₂ := by
            rcases hls' : C'.cols with _ | ⟨c₀', cs'⟩
            · exact absurd hls' C'.ne_nil
            · have hc0' : c₀' = (0, (s : ℤ)) := Prod.ext
                (by have := C'.head_fst; simpa [hls'] using this)
                (by simpa [hls'] using hh2)
              have hget1 : (ccpEquivColChain ν).cols.getD 1 (0, 0) =
                  ((0 : ℤ) + b₂, (s : ℤ) + b₂) := by
                rw [hCν]; simp [prependChain, hls', hc0', shiftCols]
              change (((ccpEquivColChain ν).cols.getD 1 (0, 0)).2 -
                  ((ccpEquivColChain ν).cols.getD 1 (0, 0)).1).toNat = s ∧
                ((ccpEquivColChain ν).cols.getD 1 (0, 0)).1 = b₂
              rw [hget1]; dsimp only
              exact ⟨by omega, by omega⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨hQν, hfchν⟩, hccν, hhhν⟩, hsnd.1⟩, hsnd.2⟩
        · intro ν₁' _ ν₂' _ heq
          have h1 := congrArg (fun C ↦ shiftCols (-b₂) C.cols.tail)
            (ccpEquivColChain.symm.injective heq)
          simp only [prependChain, List.tail_cons, shiftCols_shiftCols, neg_add_cancel,
            shiftCols_zero] at h1
          exact ccpEquivColChain.injective (ColChain.ext h1)
        · intro ν hν
          obtain ⟨hν1, rfl⟩ := Finset.mem_filter.mp hν
          obtain ⟨hνS, rfl⟩ := Finset.mem_filter.mp hν1
          obtain ⟨⟨hQν, _⟩, _, hhhν⟩ := (Set.Finite.mem_toFinset _).mp hνS
          obtain ⟨c₁, cs, hcols, hcslen, hb_eq, hs_eq, _, _, _⟩ := hdecomp ν hνS
          let C' : ColChain :=
            ⟨shiftCols (-c₁.1) (c₁ :: cs), by simp [shiftCols], by simp [shiftCols],
              fun d hd ↦ by
                simp only [shiftCols, List.mem_map] at hd; obtain ⟨d', hd', rfl⟩ := hd
                have := (ccpEquivColChain ν).valid_intervals d' (by simp [hcols, hd'])
                dsimp only; omega,
              by
                have hch := hcols ▸ (ccpEquivColChain ν).adj_overlap
                rw [List.isChain_cons_cons] at hch; have h2 := hch.2
                rw [List.isChain_iff_getElem] at h2 ⊢
                simp only [shiftCols, List.length_map, List.getElem_map]
                intro i hi1; have := h2 i hi1; omega⟩
          let ν' := ccpEquivColChain.symm C'
          have hC'ν' : ccpEquivColChain ν' = C' := Equiv.apply_symm_apply _ _
          have hfch' : firstColHeight ν'.1 = sndS ν := by
            rw [ccpEquivColChain_symm_val, firstColHeight_chainCells]
            simp only [C', shiftCols, List.map_cons, List.head_cons]; omega
          have hcc' : colCount ν'.1 = m'' + 1 := by
            rw [ccpEquivColChain_symm_val, colCount_chainCells]
            simp [C', shiftCols, hcslen]
          have hprep_eq : ∀ hov', prependChain a ha (sndB ν) C' hov' = ccpEquivColChain ν := by
            intro _; ext1
            simp only [prependChain, C', hb_eq, shiftCols_shiftCols, add_neg_cancel, shiftCols_zero,
              hcols]
          have hh2' : (C'.cols.head C'.ne_nil).2 = (sndS ν : ℤ) := by
            simp only [C', shiftCols, List.map_cons, List.head_cons]; omega
          have hov' : max 0 (sndB ν) < min (a : ℤ) (sndB ν + (C'.cols.head C'.ne_nil).2) := by
            rw [hh2']; omega
          have hQt : Q_tail (sndS ν) (sndB ν) (ccpEquivColChain ν') := by
            rw [hC'ν']
            exact (hprep (sndS ν) (sndB ν) C' hov' hfch').mp ((hprep_eq hov').symm ▸ hQν)
          have hhh' : horizHalfPerim ν'.1 = k - dy := by
            have h1 := horizHalfPerim_chainCells (ccpEquivColChain ν)
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
            rw [show horizHalfPerim ν.1 = k from hhhν, hcols] at h1
            rw [chainHorizHalfPerim_cons_cons] at h1
            have h2 : horizHalfPerim ν'.1 = chainHorizHalfPerim (c₁ :: cs) := by
              rw [ccpEquivColChain_symm_val, horizHalfPerim_chainCells]
              exact chainHorizHalfPerim_shiftCols (-c₁.1) (c₁ :: cs)
            have hdy_eq : ((a : ℤ) - (min (a : ℤ) c₁.2 - max 0 c₁.1)).toNat = dy := by
              dsimp only [dy]; congr 1; omega
            rw [h2]; omega
          refine ⟨ν', (Set.Finite.mem_toFinset _).mpr ⟨⟨hQt, hfch'⟩, hcc', hhh'⟩, ?_⟩
          apply ccpEquivColChain.injective
          simp only [Equiv.apply_symm_apply]
          ext1; simp only [prependChain, hC'ν', C', hb_eq, shiftCols_shiftCols, add_neg_cancel,
            shiftCols_zero, hcols]
        · intro ν' hν'
          obtain ⟨⟨_, hfch'⟩, _, _⟩ := (Set.Finite.mem_toFinset _).mp hν'
          let C' := ccpEquivColChain ν'
          have hpos' : 0 < C'.cols.length := List.length_pos_iff.mpr C'.ne_nil
          have hh2 : (C'.cols.head C'.ne_nil).2 = s := by
            have hfh := firstColHeight_chainCells C'
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply, hfch'] at hfh
            have hlt' := C'.valid_intervals _ (List.getElem_mem hpos')
            rw [List.getElem_zero hpos', C'.head_fst] at hlt'; omega
          obtain ⟨c₀', cs', hls'⟩ := List.exists_cons_of_ne_nil C'.ne_nil
          have hc0' : c₀' = (0, (s : ℤ)) := Prod.ext
            (by have := C'.head_fst; simpa [hls'] using this)
            (by simpa [hls'] using hh2)
          have hov' : max 0 b₂ < min (a : ℤ) (b₂ + (C'.cols.head C'.ne_nil).2) := by
            rw [hh2]; omega
          have hb_wt : botLevels (ccpEquivColChain.symm (prependChain a ha b₂ C' hov')).1 =
              (if b₂ = 0 then 1 else 0) + botLevels ν'.1 := by
            rw [ccpEquivColChain_symm_val, botLevels_eq_chainBotLevels]
            have hν'_b := botLevels_eq_chainBotLevels C'
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at hν'_b
            rw [hν'_b, hls', hc0']
            simp only [prependChain, hls', hc0', shiftCols, List.map_cons, chainBotLevels]
            have hsh : chainBotLevels ((0 + b₂, (s : ℤ) + b₂) ::
                List.map (fun c ↦ (c.1 + b₂, c.2 + b₂)) cs') =
                chainBotLevels (shiftCols b₂ ((0, (s : ℤ)) :: cs')) := rfl
            rw [hsh, chainBotLevels_shiftCols]
            congr 1; split_ifs with h1 h2 <;> omega
          have hu_wt : topLevels (ccpEquivColChain.symm (prependChain a ha b₂ C' hov')).1 =
              (if b₂ + (s : ℤ) = (a : ℤ) then 1 else 0) + topLevels ν'.1 := by
            rw [ccpEquivColChain_symm_val, topLevels_eq_chainTopLevels]
            have hν'_u := topLevels_eq_chainTopLevels C'
            rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at hν'_u
            rw [hν'_u, hls', hc0']
            simp only [prependChain, hls', hc0', shiftCols, List.map_cons, chainTopLevels]
            have hsh : chainTopLevels ((0 + b₂, (s : ℤ) + b₂) ::
                List.map (fun c ↦ (c.1 + b₂, c.2 + b₂)) cs') =
                chainTopLevels (shiftCols b₂ ((0, (s : ℤ)) :: cs')) := rfl
            rw [hsh, chainTopLevels_shiftCols]
            congr 1; split_ifs with h1 h2 <;> omega
          change (if b₂ = 0 then pVar else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qVar else 1) *
              polyWeight ν'.1 =
              polyWeight (ccpEquivColChain.symm (prependChain a ha b₂ C' hov')).1
          simp only [polyWeight, hb_wt, hu_wt, pow_add]
          split_ifs <;> simp <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdyk)]
        refine Finset.sum_eq_zero fun ν hν ↦ False.elim (hdyk ?_)
        obtain ⟨hν1, rfl⟩ := Finset.mem_filter.mp hν
        obtain ⟨hνS, rfl⟩ := Finset.mem_filter.mp hν1
        obtain ⟨_, _, hhhν⟩ := (Set.Finite.mem_toFinset _).mp hνS
        obtain ⟨c₁, cs, hcols, _, hb_eq, hs_eq, _, _, _⟩ := hdecomp ν hνS
        have h1 := horizHalfPerim_chainCells (ccpEquivColChain ν)
        rw [← ccpEquivColChain_symm_val, Equiv.symm_apply_apply] at h1
        rw [show horizHalfPerim ν.1 = k from hhhν, hcols] at h1
        rw [chainHorizHalfPerim_cons_cons] at h1
        have hdy_eq : dy = ((a : ℤ) - (min (a : ℤ) c₁.2 - max 0 c₁.1)).toNat := by
          dsimp only [dy]; congr 1; omega
        omega

end Papers.arxiv_2102_00445
