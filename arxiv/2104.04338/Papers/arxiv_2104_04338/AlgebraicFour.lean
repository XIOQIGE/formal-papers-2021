module

/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2104_04338.FourBounce

/-!
# Algebraic Proof of $q,t$-Symmetry for $C_{(k,k,k,k)}(q,t)$

This module formalizes Section 4.2 of Guoce Xin and Yingrui Zhang (`arXiv:2104.04338v2`),
establishing the closed-form rational formal power series expressions for the eight sub-series
$H_{11}, H_{12}, H_{21}, H_{22}, H_{23}, H_{31}, H_{32}, H_{33}$ of the uniform length-$4$
generating function $H(x, y_2, y_3, y_4, q, t)$, the specialized rational generating function
$H(x, 1, 1, 1, q, t)$ with $q,t$-symmetric numerator polynomial $N(x, q, t)$, and the resulting
$q,t$-symmetry $C_{k^4}(q, t) = C_{k^4}(t, q)$ over any commutative semiring:

- **Closed-form rational sub-series (`genSeriesFour11_eq_rat` .. `genSeriesFour33_eq_rat`)**:
  Unimodular simplicial-cone decompositions proving the eight rational generating function formulas
  in `PowerSeries R` over any commutative ring `R`.
- **Specialized rational formula and numerator symmetry (`genSeriesFourNum`,
  `genSeriesFour_ones_eq_rat`, `genSeriesFourNum_symm`, `genSeriesFour_ones_symm`)**: Exact
  rational formula for $H(x, 1, 1, 1, q, t)$ over a common five-factor denominator and proof that
  $H(x, 1, 1, 1, q, t) = H(x, 1, 1, 1, t, q)$.
- **Main length-$4$ $q,t$-symmetry theorems (`qtCatalanUnif_four_symm`,
  `qtCatalanVec_four_const_symm`, `partitionReplicateFour`,
  `qtCatalanPartition_replicate_four_symm`)**: Universal polynomial transfer from
  $\mathbb{Z}[X_0, X_1]$ to any commutative semiring `R`, yielding $C_{k^4}(q, t) = C_{k^4}(t, q)$
  together with the $(k, k, k, k)$ vector and rectangular $4 \times k$ partition specializations.

## Main declarations

- `Papers.arxiv_2104_04338.genSeriesFour11_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour12_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour21_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour22_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour23_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour31_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour32_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFour33_eq_rat`
- `Papers.arxiv_2104_04338.genSeriesFourNum`,
  `Papers.arxiv_2104_04338.genSeriesFour_ones_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFourNum_symm`,
  `Papers.arxiv_2104_04338.genSeriesFour_ones_symm`
- `Papers.arxiv_2104_04338.qtCatalanUnif_four_symm`,
  `Papers.arxiv_2104_04338.qtCatalanVec_four_const_symm`,
  `Papers.arxiv_2104_04338.partitionReplicateFour`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_replicate_four_symm`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_partitionReplicateFour_symm`

## Source correspondence

- Section 4.2, closed-form rational formulas for $H_{11}, \dots, H_{33}$ (`Qtsym34K2.tex`,
  lines 961--972, `arXiv:2104.04338v2`): `Papers.arxiv_2104_04338.genSeriesFour11_eq_rat` ..
  `Papers.arxiv_2104_04338.genSeriesFour33_eq_rat`.
- Section 4.2, `` (`Qtsym34K2.tex`, lines 975--989, `arXiv:2104.04338v2`)
  and Section 4 (``): `Papers.arxiv_2104_04338.genSeriesFourNum`,
  `Papers.arxiv_2104_04338.genSeriesFour_ones_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesFourNum_symm`,
  `Papers.arxiv_2104_04338.genSeriesFour_ones_symm`,
  `Papers.arxiv_2104_04338.qtCatalanUnif_four_symm`,
  `Papers.arxiv_2104_04338.qtCatalanVec_four_const_symm`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_replicate_four_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

/-! ### Private Simplicial-Cone and Rational Power-Series Helpers -/

section ConeHelpers

private abbrev AbcFour (k : ℕ) : Type :=
  { abc : ℕ × ℕ × ℕ //
    abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 }

private lemma sum_filter_split₂ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p p₁ p₂ : α → Prop) [DecidablePred p] [DecidablePred p₁] [DecidablePred p₂]
    (f : α → M) (hiff : ∀ x, p x ↔ p₁ x ∨ p₂ x) (hdisj : ∀ x, ¬ (p₁ x ∧ p₂ x)) :
    (∑ x ∈ Finset.univ.filter p, f x) =
      (∑ x ∈ Finset.univ.filter p₁, f x) + (∑ x ∈ Finset.univ.filter p₂, f x) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hi := hiff x; have hd := hdisj x
  by_cases h1 : p₁ x <;> by_cases h2 : p₂ x <;> simp_all

private lemma sum_filter_split₃ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p p₁ p₂ p₃ : α → Prop) [DecidablePred p] [DecidablePred p₁] [DecidablePred p₂]
    [DecidablePred p₃] (f : α → M) (hiff : ∀ x, p x ↔ p₁ x ∨ p₂ x ∨ p₃ x)
    (hd₁₂ : ∀ x, ¬ (p₁ x ∧ p₂ x)) (hd₁₃ : ∀ x, ¬ (p₁ x ∧ p₃ x))
    (hd₂₃ : ∀ x, ¬ (p₂ x ∧ p₃ x)) :
    (∑ x ∈ Finset.univ.filter p, f x) =
      (∑ x ∈ Finset.univ.filter p₁, f x) + (∑ x ∈ Finset.univ.filter p₂, f x) +
        (∑ x ∈ Finset.univ.filter p₃, f x) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hi := hiff x; have h12 := hd₁₂ x; have h13 := hd₁₃ x; have h23 := hd₂₃ x
  by_cases h1 : p₁ x <;> by_cases h2 : p₂ x <;> by_cases h3 : p₃ x <;> simp_all

private lemma monomial_eq_C_mul_X_pow {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (PowerSeries.monomial n) a = PowerSeries.C a * PowerSeries.X ^ n := by
  rw [← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.X_pow_eq,
    PowerSeries.monomial_mul_monomial, zero_add, mul_one]

private lemma monomial_add_mul_four {R : Type*} [CommRing R] (m : ℕ)
    (c c₀ c₁ w₁ w₂ w₃ w₄ : R) (hc : c = c₀ + c₁) :
    (PowerSeries.monomial m) c *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ =
      (PowerSeries.monomial m) c₀ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ +
      (PowerSeries.monomial m) c₁ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ := by
  rw [hc, map_add]; ring

private lemma monomial_add₃_mul_four {R : Type*} [CommRing R] (m : ℕ)
    (c c₀ c₁ c₂ w₁ w₂ w₃ w₄ : R) (hc : c = c₀ + c₁ + c₂) :
    (PowerSeries.monomial m) c *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ =
      (PowerSeries.monomial m) c₀ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ +
      (PowerSeries.monomial m) c₁ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ +
      (PowerSeries.monomial m) c₂ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ := by
  rw [hc, map_add, map_add]; ring

private def coneFwd4 (base r₁ r₂ r₃ r₄ : ℕ × ℕ × ℕ) (n₀ n₁ n₂ n₃ : ℕ) : ℕ × ℕ × ℕ :=
  (base.1 + r₁.1 * n₀ + r₂.1 * n₁ + r₃.1 * n₂ + r₄.1 * n₃,
   base.2.1 + r₁.2.1 * n₀ + r₂.2.1 * n₁ + r₃.2.1 * n₂ + r₄.2.1 * n₃,
   base.2.2 + r₁.2.2 * n₀ + r₂.2.2 * n₁ + r₃.2.2 * n₂ + r₄.2.2 * n₃)

private def coneFwd3 (base r₁ r₂ r₃ : ℕ × ℕ × ℕ) (n₀ n₁ n₂ : ℕ) : ℕ × ℕ × ℕ :=
  (base.1 + r₁.1 * n₀ + r₂.1 * n₁ + r₃.1 * n₂,
   base.2.1 + r₁.2.1 * n₀ + r₂.2.1 * n₁ + r₃.2.1 * n₂,
   base.2.2 + r₁.2.2 * n₀ + r₂.2.2 * n₁ + r₃.2.2 * n₂)

private lemma sum_cone4_eq_coeff {R : Type*} [CommRing R] (y₂ y₃ y₄ q t : R) (k : ℕ)
    (p : ℕ × ℕ × ℕ → Prop) [DecidablePred p] (tExp : ℕ × ℕ × ℕ → ℕ)
    (k₀ : ℕ) (base r₁ r₂ r₃ r₄ : ℕ × ℕ × ℕ)
    (t₀ t₁ t₂ t₃ t₄ : ℕ) (w₀ w₁ w₂ w₃ w₄ : R)
    (inv : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hfwd : ∀ n₀ n₁ n₂ n₃, k₀ + (n₀ + n₁ + n₂ + n₃) = k →
      let abc := coneFwd4 base r₁ r₂ r₃ r₄ n₀ n₁ n₂ n₃
      (abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1) ∧ p abc)
    (hleft : ∀ n₀ n₁ n₂ n₃, k₀ + (n₀ + n₁ + n₂ + n₃) = k →
      let m := inv (coneFwd4 base r₁ r₂ r₃ r₄ n₀ n₁ n₂ n₃)
      m.1 = n₀ ∧ m.2.1 = n₁ ∧ m.2.2.1 = n₂ ∧ m.2.2.2 = n₃)
    (hright : ∀ a b c, a ≤ k → b ≤ 2 * k - a → c ≤ 3 * k - a - b → p (a, b, c) →
      let m := inv (a, b, c)
      let abc := coneFwd4 base r₁ r₂ r₃ r₄ m.1 m.2.1 m.2.2.1 m.2.2.2
      k₀ + (m.1 + m.2.1 + m.2.2.1 + m.2.2.2) = k ∧
        abc.1 = a ∧ abc.2.1 = b ∧ abc.2.2 = c)
    (ht : ∀ n₀ n₁ n₂ n₃, k₀ + (n₀ + n₁ + n₂ + n₃) = k →
      tExp (coneFwd4 base r₁ r₂ r₃ r₄ n₀ n₁ n₂ n₃) =
        t₀ + t₁ * n₀ + t₂ * n₁ + t₃ * n₂ + t₄ * n₃)
    (hq_base : 3 * base.1 + 2 * base.2.1 + base.2.2 ≤ 6 * k₀ := by decide)
    (hq_rays : 3 * r₁.1 + 2 * r₁.2.1 + r₁.2.2 ≤ 6 ∧
      3 * r₂.1 + 2 * r₂.2.1 + r₂.2.2 ≤ 6 ∧
      3 * r₃.1 + 2 * r₃.2.1 + r₃.2.2 ≤ 6 ∧
      3 * r₄.1 + 2 * r₄.2.1 + r₄.2.2 ≤ 6 := by decide)
    (hw₀ : q ^ (6 * k₀ - 3 * base.1 - 2 * base.2.1 - base.2.2) * t ^ t₀ *
      y₂ ^ base.1 * y₃ ^ base.2.1 * y₄ ^ base.2.2 = w₀ := by ring)
    (hw₁ : q ^ (6 - 3 * r₁.1 - 2 * r₁.2.1 - r₁.2.2) * t ^ t₁ *
      y₂ ^ r₁.1 * y₃ ^ r₁.2.1 * y₄ ^ r₁.2.2 = w₁ := by ring)
    (hw₂ : q ^ (6 - 3 * r₂.1 - 2 * r₂.2.1 - r₂.2.2) * t ^ t₂ *
      y₂ ^ r₂.1 * y₃ ^ r₂.2.1 * y₄ ^ r₂.2.2 = w₂ := by ring)
    (hw₃ : q ^ (6 - 3 * r₃.1 - 2 * r₃.2.1 - r₃.2.2) * t ^ t₃ *
      y₂ ^ r₃.1 * y₃ ^ r₃.2.1 * y₄ ^ r₃.2.2 = w₃ := by ring)
    (hw₄ : q ^ (6 - 3 * r₄.1 - 2 * r₄.2.1 - r₄.2.2) * t ^ t₄ *
      y₂ ^ r₄.1 * y₃ ^ r₄.2.1 * y₄ ^ r₄.2.2 = w₄ := by ring) :
    (∑ abc ∈ Finset.univ.filter (fun abc : AbcFour k ↦ p abc.1),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ tExp abc.1 * y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2) =
      PowerSeries.coeff k ((PowerSeries.monomial k₀) w₀ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄) := by
  have hprod : (PowerSeries.monomial k₀) w₀ *
      invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ =
      (PowerSeries.monomial k₀) w₀ * ∏ j : Fin 4, invOneSubCX (![w₁, w₂, w₃, w₄] j) := by
    rw [Fin.prod_univ_four]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hprod, coeff_monomial_mul_prod_invOneSubCX]
  let s : Finset (AbcFour k) := Finset.univ.filter (fun abc : AbcFour k ↦ p abc.1)
  rw [← Finset.sum_attach s, ← Finset.univ_eq_attach]
  have hsum4 (n : Fin 4 → ℕ) : ∑ j : Fin 4, n j = n 0 + n 1 + n 2 + n 3 := Fin.sum_univ_four n
  let eqv : { x : AbcFour k // x ∈ s } ≃ { n : Fin 4 → ℕ // k₀ + ∑ j, n j = k } :=
    { toFun := fun x ↦
        let m := inv x.1.1
        ⟨![m.1, m.2.1, m.2.2.1, m.2.2.2], by
          have hp : p x.1.1 := (Finset.mem_filter.mp x.2).2
          have hr := (hright x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 hp).1
          rw [hsum4]
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hr⟩
      invFun := fun n ↦
        have hn : k₀ + (n.1 0 + n.1 1 + n.1 2 + n.1 3) = k := by
          rw [← hsum4]; exact n.2
        let hf := hfwd (n.1 0) (n.1 1) (n.1 2) (n.1 3) hn
        ⟨⟨coneFwd4 base r₁ r₂ r₃ r₄ (n.1 0) (n.1 1) (n.1 2) (n.1 3), hf.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩⟩
      left_inv := fun x ↦ by
        have hp : p x.1.1 := (Finset.mem_filter.mp x.2).2
        obtain ⟨_, ha, hb, hc⟩ :=
          hright x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 hp
        ext1; ext1
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
          Prod.ext ha (Prod.ext hb hc)
      right_inv := fun n ↦ by
        have hn : k₀ + (n.1 0 + n.1 1 + n.1 2 + n.1 3) = k := by
          rw [← hsum4]; exact n.2
        obtain ⟨h₀, h₁, h₂, h₃⟩ := hleft (n.1 0) (n.1 1) (n.1 2) (n.1 3) hn
        ext j
        fin_cases j <;> simp [h₀, h₁, h₂, h₃] }
  refine Fintype.sum_equiv eqv _ _ fun x ↦ ?_
  obtain ⟨n, rfl⟩ := eqv.symm.surjective x
  rw [eqv.apply_symm_apply]
  have hn : k₀ + (n.1 0 + n.1 1 + n.1 2 + n.1 3) = k := by
    rw [← hsum4]; exact n.2
  let n₀ := n.1 0; let n₁ := n.1 1; let n₂ := n.1 2; let n₃ := n.1 3
  let abc := coneFwd4 base r₁ r₂ r₃ r₄ n₀ n₁ n₂ n₃
  change q ^ (6 * k - 3 * abc.1 - 2 * abc.2.1 - abc.2.2) * t ^ tExp abc *
      y₂ ^ abc.1 * y₃ ^ abc.2.1 * y₄ ^ abc.2.2 = w₀ * ∏ j : Fin 4, (![w₁, w₂, w₃, w₄] j) ^ n.1 j
  have hlin : 3 * abc.1 + 2 * abc.2.1 + abc.2.2 = (3 * base.1 + 2 * base.2.1 + base.2.2) +
      (3 * r₁.1 + 2 * r₁.2.1 + r₁.2.2) * n₀ + (3 * r₂.1 + 2 * r₂.2.1 + r₂.2.2) * n₁ +
      (3 * r₃.1 + 2 * r₃.2.1 + r₃.2.2) * n₂ + (3 * r₄.1 + 2 * r₄.2.1 + r₄.2.2) * n₃ := by
    dsimp only [abc, coneFwd4]; ring
  have hR₁ : (6 - 3 * r₁.1 - 2 * r₁.2.1 - r₁.2.2) * n₀ +
      (3 * r₁.1 + 2 * r₁.2.1 + r₁.2.2) * n₀ = 6 * n₀ := by rw [← add_mul]; congr 1; omega
  have hR₂ : (6 - 3 * r₂.1 - 2 * r₂.2.1 - r₂.2.2) * n₁ +
      (3 * r₂.1 + 2 * r₂.2.1 + r₂.2.2) * n₁ = 6 * n₁ := by rw [← add_mul]; congr 1; omega
  have hR₃ : (6 - 3 * r₃.1 - 2 * r₃.2.1 - r₃.2.2) * n₂ +
      (3 * r₃.1 + 2 * r₃.2.1 + r₃.2.2) * n₂ = 6 * n₂ := by rw [← add_mul]; congr 1; omega
  have hR₄ : (6 - 3 * r₄.1 - 2 * r₄.2.1 - r₄.2.2) * n₃ +
      (3 * r₄.1 + 2 * r₄.2.1 + r₄.2.2) * n₃ = 6 * n₃ := by rw [← add_mul]; congr 1; omega
  have hq : 6 * k - 3 * abc.1 - 2 * abc.2.1 - abc.2.2 =
      (6 * k₀ - 3 * base.1 - 2 * base.2.1 - base.2.2) +
        (6 - 3 * r₁.1 - 2 * r₁.2.1 - r₁.2.2) * n₀ + (6 - 3 * r₂.1 - 2 * r₂.2.1 - r₂.2.2) * n₁ +
        (6 - 3 * r₃.1 - 2 * r₃.2.1 - r₃.2.2) * n₂ + (6 - 3 * r₄.1 - 2 * r₄.2.1 - r₄.2.2) * n₃ := by
    omega
  rw [hq, ht n₀ n₁ n₂ n₃ hn, Fin.prod_univ_four]
  dsimp only [abc, coneFwd4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hw₀, ← hw₁, ← hw₂, ← hw₃, ← hw₄]
  simp only [pow_add, pow_mul, mul_pow]; ring

private lemma sum_cone3_eq_coeff {R : Type*} [CommRing R] (y₂ y₃ y₄ q t : R) (k : ℕ)
    (p : ℕ × ℕ × ℕ → Prop) [DecidablePred p] (tExp : ℕ × ℕ × ℕ → ℕ)
    (k₀ : ℕ) (base r₁ r₂ r₃ : ℕ × ℕ × ℕ)
    (t₀ t₁ t₂ t₃ : ℕ) (w₀ w₁ w₂ w₃ : R)
    (inv : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hfwd : ∀ n₀ n₁ n₂, k₀ + (n₀ + n₁ + n₂) = k →
      let abc := coneFwd3 base r₁ r₂ r₃ n₀ n₁ n₂
      (abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1) ∧ p abc)
    (hleft : ∀ n₀ n₁ n₂, k₀ + (n₀ + n₁ + n₂) = k →
      let m := inv (coneFwd3 base r₁ r₂ r₃ n₀ n₁ n₂)
      m.1 = n₀ ∧ m.2.1 = n₁ ∧ m.2.2 = n₂)
    (hright : ∀ a b c, a ≤ k → b ≤ 2 * k - a → c ≤ 3 * k - a - b → p (a, b, c) →
      let m := inv (a, b, c)
      let abc := coneFwd3 base r₁ r₂ r₃ m.1 m.2.1 m.2.2
      k₀ + (m.1 + m.2.1 + m.2.2) = k ∧
        abc.1 = a ∧ abc.2.1 = b ∧ abc.2.2 = c)
    (ht : ∀ n₀ n₁ n₂, k₀ + (n₀ + n₁ + n₂) = k →
      tExp (coneFwd3 base r₁ r₂ r₃ n₀ n₁ n₂) = t₀ + t₁ * n₀ + t₂ * n₁ + t₃ * n₂)
    (hq_base : 3 * base.1 + 2 * base.2.1 + base.2.2 ≤ 6 * k₀ := by decide)
    (hq_rays : 3 * r₁.1 + 2 * r₁.2.1 + r₁.2.2 ≤ 6 ∧
      3 * r₂.1 + 2 * r₂.2.1 + r₂.2.2 ≤ 6 ∧
      3 * r₃.1 + 2 * r₃.2.1 + r₃.2.2 ≤ 6 := by decide)
    (hw₀ : q ^ (6 * k₀ - 3 * base.1 - 2 * base.2.1 - base.2.2) * t ^ t₀ *
      y₂ ^ base.1 * y₃ ^ base.2.1 * y₄ ^ base.2.2 = w₀ := by ring)
    (hw₁ : q ^ (6 - 3 * r₁.1 - 2 * r₁.2.1 - r₁.2.2) * t ^ t₁ *
      y₂ ^ r₁.1 * y₃ ^ r₁.2.1 * y₄ ^ r₁.2.2 = w₁ := by ring)
    (hw₂ : q ^ (6 - 3 * r₂.1 - 2 * r₂.2.1 - r₂.2.2) * t ^ t₂ *
      y₂ ^ r₂.1 * y₃ ^ r₂.2.1 * y₄ ^ r₂.2.2 = w₂ := by ring)
    (hw₃ : q ^ (6 - 3 * r₃.1 - 2 * r₃.2.1 - r₃.2.2) * t ^ t₃ *
      y₂ ^ r₃.1 * y₃ ^ r₃.2.1 * y₄ ^ r₃.2.2 = w₃ := by ring) :
    (∑ abc ∈ Finset.univ.filter (fun abc : AbcFour k ↦ p abc.1),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ tExp abc.1 * y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2) =
      PowerSeries.coeff k ((PowerSeries.monomial k₀) w₀ *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃) := by
  have hprod : (PowerSeries.monomial k₀) w₀ *
      invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ =
      (PowerSeries.monomial k₀) w₀ * ∏ j : Fin 3, invOneSubCX (![w₁, w₂, w₃] j) := by
    rw [Fin.prod_univ_three]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hprod, coeff_monomial_mul_prod_invOneSubCX]
  let s : Finset (AbcFour k) := Finset.univ.filter (fun abc : AbcFour k ↦ p abc.1)
  rw [← Finset.sum_attach s, ← Finset.univ_eq_attach]
  have hsum3 (n : Fin 3 → ℕ) : ∑ j : Fin 3, n j = n 0 + n 1 + n 2 := Fin.sum_univ_three n
  let eqv : { x : AbcFour k // x ∈ s } ≃ { n : Fin 3 → ℕ // k₀ + ∑ j, n j = k } :=
    { toFun := fun x ↦
        let m := inv x.1.1
        ⟨![m.1, m.2.1, m.2.2], by
          have hp : p x.1.1 := (Finset.mem_filter.mp x.2).2
          have hr := (hright x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 hp).1
          rw [hsum3]
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hr⟩
      invFun := fun n ↦
        have hn : k₀ + (n.1 0 + n.1 1 + n.1 2) = k := by
          rw [← hsum3]; exact n.2
        let hf := hfwd (n.1 0) (n.1 1) (n.1 2) hn
        ⟨⟨coneFwd3 base r₁ r₂ r₃ (n.1 0) (n.1 1) (n.1 2), hf.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩⟩
      left_inv := fun x ↦ by
        have hp : p x.1.1 := (Finset.mem_filter.mp x.2).2
        obtain ⟨_, ha, hb, hc⟩ :=
          hright x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 hp
        ext1; ext1
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
          Prod.ext ha (Prod.ext hb hc)
      right_inv := fun n ↦ by
        have hn : k₀ + (n.1 0 + n.1 1 + n.1 2) = k := by
          rw [← hsum3]; exact n.2
        obtain ⟨h₀, h₁, h₂⟩ := hleft (n.1 0) (n.1 1) (n.1 2) hn
        ext j
        fin_cases j <;> simp [h₀, h₁, h₂] }
  refine Fintype.sum_equiv eqv _ _ fun x ↦ ?_
  obtain ⟨n, rfl⟩ := eqv.symm.surjective x
  rw [eqv.apply_symm_apply]
  have hn : k₀ + (n.1 0 + n.1 1 + n.1 2) = k := by
    rw [← hsum3]; exact n.2
  let n₀ := n.1 0; let n₁ := n.1 1; let n₂ := n.1 2
  let abc := coneFwd3 base r₁ r₂ r₃ n₀ n₁ n₂
  change q ^ (6 * k - 3 * abc.1 - 2 * abc.2.1 - abc.2.2) * t ^ tExp abc *
      y₂ ^ abc.1 * y₃ ^ abc.2.1 * y₄ ^ abc.2.2 = w₀ * ∏ j : Fin 3, (![w₁, w₂, w₃] j) ^ n.1 j
  have hlin : 3 * abc.1 + 2 * abc.2.1 + abc.2.2 = (3 * base.1 + 2 * base.2.1 + base.2.2) +
      (3 * r₁.1 + 2 * r₁.2.1 + r₁.2.2) * n₀ + (3 * r₂.1 + 2 * r₂.2.1 + r₂.2.2) * n₁ +
      (3 * r₃.1 + 2 * r₃.2.1 + r₃.2.2) * n₂ := by dsimp only [abc, coneFwd3]; ring
  have hR₁ : (6 - 3 * r₁.1 - 2 * r₁.2.1 - r₁.2.2) * n₀ +
      (3 * r₁.1 + 2 * r₁.2.1 + r₁.2.2) * n₀ = 6 * n₀ := by rw [← add_mul]; congr 1; omega
  have hR₂ : (6 - 3 * r₂.1 - 2 * r₂.2.1 - r₂.2.2) * n₁ +
      (3 * r₂.1 + 2 * r₂.2.1 + r₂.2.2) * n₁ = 6 * n₁ := by rw [← add_mul]; congr 1; omega
  have hR₃ : (6 - 3 * r₃.1 - 2 * r₃.2.1 - r₃.2.2) * n₂ +
      (3 * r₃.1 + 2 * r₃.2.1 + r₃.2.2) * n₂ = 6 * n₂ := by rw [← add_mul]; congr 1; omega
  have hq : 6 * k - 3 * abc.1 - 2 * abc.2.1 - abc.2.2 =
      (6 * k₀ - 3 * base.1 - 2 * base.2.1 - base.2.2) +
        (6 - 3 * r₁.1 - 2 * r₁.2.1 - r₁.2.2) * n₀ + (6 - 3 * r₂.1 - 2 * r₂.2.1 - r₂.2.2) * n₁ +
        (6 - 3 * r₃.1 - 2 * r₃.2.1 - r₃.2.2) * n₂ := by omega
  rw [hq, ht n₀ n₁ n₂ hn, Fin.prod_univ_three]
  dsimp only [abc, coneFwd3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hw₀, ← hw₁, ← hw₂, ← hw₃]
  simp only [pow_add, pow_mul, mul_pow]; ring

end ConeHelpers

/-! ### Closed-Form Rational Generating Functions $H_{11}, \dots, H_{33}$ -/

section RationalSubseries

variable {R : Type*} [CommRing R]

/-- Closed-form rational generating function identity for $H_{11}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour11_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour11 y₂ y₃ y₄ q t =
      (PowerSeries.C 1 - (PowerSeries.monomial 2) (q ^ 2 * t ^ 8 * y₂ * y₃ ^ 3 * y₄)) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) *
        invOneSubCX (q * t ^ 3 * y₃ ^ 2 * y₄) *
        invOneSubCX (q * t ^ 4 * y₂ * y₄ ^ 2) *
        invOneSubCX (q * t ^ 5 * y₂ * y₃) *
        invOneSubCX (t ^ 6 * y₂ * y₃ * y₄) := by
  let w₁ := q ^ 2 * t ^ 2 * y₃ ^ 2; let w₂ := q * t ^ 3 * y₃ ^ 2 * y₄
  let w₃ := q * t ^ 4 * y₂ * y₄ ^ 2; let w₄ := q * t ^ 5 * y₂ * y₃; let w₅ := t ^ 6 * y₂ * y₃ * y₄
  have halg : (PowerSeries.C 1 - (PowerSeries.monomial 2) (q ^ 2 * t ^ 8 * y₂ * y₃ ^ 3 * y₄)) *
      invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ * invOneSubCX w₅ =
      (PowerSeries.monomial 0) 1 * invOneSubCX w₁ * invOneSubCX w₃ * invOneSubCX w₄ *
        invOneSubCX w₅ +
      (PowerSeries.monomial 1) w₂ * invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ *
        invOneSubCX w₅ := by
    calc _ = (PowerSeries.monomial 0) 1 * ((1 - PowerSeries.C w₂ * PowerSeries.X) *
            invOneSubCX w₂) * invOneSubCX w₁ * invOneSubCX w₃ * invOneSubCX w₄ * invOneSubCX w₅ +
          (PowerSeries.monomial 1) w₂ * ((1 - PowerSeries.C w₄ * PowerSeries.X) * invOneSubCX w₄) *
            invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₅ := by
          dsimp only [w₂, w₄]
          simp only [monomial_eq_C_mul_X_pow, map_mul PowerSeries.C, map_pow PowerSeries.C,
            map_one PowerSeries.C]; ring
      _ = _ := by rw [mul_invOneSubCX w₂, mul_invOneSubCX w₄]; ring
  ext k
  change PowerSeries.coeff k (genSeriesFour11 y₂ y₃ y₄ q t) =
    PowerSeries.coeff k ((PowerSeries.C 1 -
      (PowerSeries.monomial 2) (q ^ 2 * t ^ 8 * y₂ * y₃ ^ 3 * y₄)) *
      invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ * invOneSubCX w₅)
  rw [halg, map_add, coeff_genSeriesFour11]
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * k ≤ 2 * abc.1 + abc.2.1 ∧ 4 * k ≤ 2 * abc.1 + 2 * abc.2.1 + abc.2.2 ∧
      abc.2.1 + abc.2.2 ≤ 2 * k
  let p₂ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * k ≤ 2 * abc.1 + abc.2.1 ∧ 4 * k ≤ 2 * abc.1 + 2 * abc.2.1 + abc.2.2 ∧
      2 * k < abc.2.1 + abc.2.2
  rw [sum_filter_split₂ _ (fun x : AbcFour k ↦ p₁ x.1) (fun x : AbcFour k ↦ p₂ x.1) _
    (fun x ↦ by dsimp only [p₁, p₂]; omega) (fun x ↦ by dsimp only [p₁, p₂]; omega)]
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ (fun abc ↦ 6 * abc.1 + 3 * abc.2.1 + abc.2.2 - 4 * k)
      0 (0, 0, 0) (0, 2, 0) (1, 0, 2) (1, 1, 0) (1, 1, 1) 0 2 4 5 6 1 w₁ w₃ w₄ w₅
      (fun abc ↦ (k - abc.1, 2 * k - abc.1 - abc.2.1, 2 * k - abc.2.1 - abc.2.2,
        2 * abc.1 + 2 * abc.2.1 + abc.2.2 - 4 * k))
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, p₁]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega)
      (fun a b c ha hb hc hp ↦ by dsimp only [coneFwd4, p₁] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₂ (fun abc ↦ 6 * abc.1 + 3 * abc.2.1 + abc.2.2 - 4 * k)
      1 (0, 2, 1) (0, 2, 0) (0, 2, 1) (1, 0, 2) (1, 1, 1) 3 2 3 4 6 w₂ w₁ w₂ w₃ w₅
      (fun abc ↦ (3 * k - abc.1 - abc.2.1 - abc.2.2, abc.2.1 + abc.2.2 - 2 * k - 1,
        2 * k - abc.1 - abc.2.1, 2 * abc.1 + abc.2.1 - 2 * k))
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, p₂]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega)
      (fun a b c ha hb hc hp ↦ by dsimp only [coneFwd4, p₂] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega)]

/-- Closed-form rational generating function identity for $H_{12}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour12_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour12 y₂ y₃ y₄ q t =
      (PowerSeries.monomial 1) (y₂ * q ^ 2 * t ^ 3 * (q + t * y₄)) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 3 * t ^ 3 * y₂) *
        invOneSubCX (q * t ^ 5 * y₂ * y₃) * invOneSubCX (q * t ^ 4 * y₂ * y₄ ^ 2) := by
  ext k
  rw [monomial_add_mul_four 1 _ (q ^ 3 * t ^ 3 * y₂) (q ^ 2 * t ^ 4 * y₂ * y₄) _ _ _ _ (by ring),
    map_add, coeff_genSeriesFour12]
  let p₀ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * k ≤ 2 * abc.1 + abc.2.1 ∧ 2 * abc.1 + 2 * abc.2.1 + abc.2.2 < 4 * k ∧ abc.2.2 % 2 = 0
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * k ≤ 2 * abc.1 + abc.2.1 ∧ 2 * abc.1 + 2 * abc.2.1 + abc.2.2 < 4 * k ∧ abc.2.2 % 2 = 1
  rw [sum_filter_split₂ _ (fun x : AbcFour k ↦ p₀ x.1) (fun x : AbcFour k ↦ p₁ x.1) _
    (fun x ↦ by dsimp only [p₀, p₁]; omega) (fun x ↦ by dsimp only [p₀, p₁]; omega)]
  let tExp : ℕ × ℕ × ℕ → ℕ := fun abc ↦ 5 * abc.1 + 2 * abc.2.1 + (abc.2.2 + 1) / 2 - 2 * k
  let inv : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun abc ↦
    (k - abc.1, 2 * k - abc.1 - abc.2.1 - 1 - abc.2.2 / 2,
      2 * abc.1 + abc.2.1 - 2 * k, abc.2.2 / 2)
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₀ tExp
      1 (1, 0, 0) (0, 2, 0) (1, 0, 0) (1, 1, 0) (1, 0, 2)
      3 2 3 5 4 (q ^ 3 * t ^ 3 * y₂) (q ^ 2 * t ^ 2 * y₃ ^ 2)
      (q ^ 3 * t ^ 3 * y₂) (q * t ^ 5 * y₂ * y₃) (q * t ^ 4 * y₂ * y₄ ^ 2) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, p₀]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by dsimp only [coneFwd4, p₀, inv] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ tExp
      1 (1, 0, 1) (0, 2, 0) (1, 0, 0) (1, 1, 0) (1, 0, 2)
      4 2 3 5 4 (q ^ 2 * t ^ 4 * y₂ * y₄) (q ^ 2 * t ^ 2 * y₃ ^ 2)
      (q ^ 3 * t ^ 3 * y₂) (q * t ^ 5 * y₂ * y₃) (q * t ^ 4 * y₂ * y₄ ^ 2) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, p₁]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by dsimp only [coneFwd4, p₁, inv] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega)]

/-- Closed-form rational generating function identity for $H_{21}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour21_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour21 y₂ y₃ y₄ q t =
      (PowerSeries.monomial 1) (q ^ 3 * t * y₄ ^ 3) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 3 * t * y₄ ^ 3) *
        invOneSubCX (q * t ^ 3 * y₃ ^ 2 * y₄) * invOneSubCX (q * t ^ 4 * y₂ * y₄ ^ 2) := by
  ext k; rw [coeff_genSeriesFour21]
  exact sum_cone4_eq_coeff y₂ y₃ y₄ q t k
    (fun abc ↦ 2 * abc.1 + abc.2.1 < 2 * k ∧ Even abc.2.1 ∧
      6 * k ≤ 2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2)
    (fun abc ↦ 4 * abc.1 + 2 * abc.2.1 + abc.2.2 - 2 * k)
    1 (0, 0, 3) (0, 2, 0) (0, 0, 3) (0, 2, 1) (1, 0, 2)
    1 2 1 3 4 (q ^ 3 * t * y₄ ^ 3) (q ^ 2 * t ^ 2 * y₃ ^ 2)
    (q ^ 3 * t * y₄ ^ 3) (q * t ^ 3 * y₃ ^ 2 * y₄) (q * t ^ 4 * y₂ * y₄ ^ 2)
    (fun abc ↦ (3 * k - abc.1 - abc.2.1 - abc.2.2, k - 1 - abc.1 - abc.2.1 / 2,
      abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 - 3 * k, abc.1))
    (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, Nat.even_iff]; omega)
    (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega)
    (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, Nat.even_iff] at hp ⊢; omega)
    (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega)

/-- Closed-form rational generating function identity for $H_{22}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour22_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour22 y₂ y₃ y₄ q t =
      (PowerSeries.monomial 2) (y₂ * y₄ ^ 3 * t ^ 4 * q ^ 5 * (q + t * y₄)) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 3 * t * y₄ ^ 3) *
        invOneSubCX (q ^ 3 * t ^ 3 * y₂) * invOneSubCX (q * t ^ 4 * y₂ * y₄ ^ 2) := by
  ext k
  rw [monomial_add_mul_four 2 _ (q ^ 6 * t ^ 4 * y₂ * y₄ ^ 3) (q ^ 5 * t ^ 5 * y₂ * y₄ ^ 4)
      _ _ _ _ (by ring), map_add, coeff_genSeriesFour22]
  let p₀ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Even abc.2.1 ∧
      6 * k ≤ 6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 ∧
      2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 < 6 * k ∧
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 - 3 * k) % 2 = 0
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Even abc.2.1 ∧
      6 * k ≤ 6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 ∧
      2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 < 6 * k ∧
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 - 3 * k) % 2 = 1
  rw [sum_filter_split₂ _ (fun x : AbcFour k ↦ p₀ x.1) (fun x : AbcFour k ↦ p₁ x.1) _
    (fun x ↦ by simp only [p₀, p₁, Nat.even_iff]; omega)
    (fun x ↦ by simp only [p₀, p₁, Nat.even_iff]; omega)]
  let tExp : ℕ × ℕ × ℕ → ℕ := fun abc ↦
    2 * abc.1 + abc.2.1 / 2 + k +
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 + 1 - 3 * k) / 2
  let inv : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun abc ↦
    (abc.2.1 / 2, k - 1 - abc.1 - abc.2.1 / 2,
      abc.1 - 1 - (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 - 3 * k) / 2,
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 - 3 * k) / 2)
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₀ tExp
      2 (1, 0, 3) (0, 2, 0) (0, 0, 3) (1, 0, 0) (1, 0, 2)
      4 2 1 3 4 (q ^ 6 * t ^ 4 * y₂ * y₄ ^ 3) (q ^ 2 * t ^ 2 * y₃ ^ 2)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) (q * t ^ 4 * y₂ * y₄ ^ 2) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₀, Nat.even_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₀, inv, Nat.even_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ tExp
      2 (1, 0, 4) (0, 2, 0) (0, 0, 3) (1, 0, 0) (1, 0, 2)
      5 2 1 3 4 (q ^ 5 * t ^ 5 * y₂ * y₄ ^ 4) (q ^ 2 * t ^ 2 * y₃ ^ 2)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) (q * t ^ 4 * y₂ * y₄ ^ 2) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₁, Nat.even_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₁, inv, Nat.even_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega)]

/-- Closed-form rational generating function identity for $H_{23}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour23_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour23 y₂ y₃ y₄ q t =
      (PowerSeries.monomial 1) (q ^ 4 * (q ^ 2 + t * y₄ ^ 2 + q * t * y₄)) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 6) *
        invOneSubCX (q ^ 3 * t * y₄ ^ 3) * invOneSubCX (q ^ 3 * t ^ 3 * y₂) := by
  ext k
  rw [monomial_add₃_mul_four 1 _ (q ^ 6) (q ^ 5 * t * y₄) (q ^ 4 * t * y₄ ^ 2)
      _ _ _ _ (by ring), map_add, map_add, coeff_genSeriesFour23]
  let p₀ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Even abc.2.1 ∧
      6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 < 6 * k ∧ abc.2.2 % 3 = 0
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Even abc.2.1 ∧
      6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 < 6 * k ∧ abc.2.2 % 3 = 1
  let p₂ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Even abc.2.1 ∧
      6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 < 6 * k ∧ abc.2.2 % 3 = 2
  rw [sum_filter_split₃ _ (fun x : AbcFour k ↦ p₀ x.1) (fun x : AbcFour k ↦ p₁ x.1)
    (fun x : AbcFour k ↦ p₂ x.1) _
    (fun x ↦ by simp only [p₀, p₁, p₂, Nat.even_iff]; omega)
    (fun x ↦ by simp only [p₀, p₁]; omega) (fun x ↦ by simp only [p₀, p₂]; omega)
    (fun x ↦ by simp only [p₁, p₂]; omega)]
  let tExp : ℕ × ℕ × ℕ → ℕ := fun abc ↦ 3 * abc.1 + abc.2.1 + (abc.2.2 + 2) / 3
  let inv : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun abc ↦
    (abc.2.1 / 2, k - 1 - abc.1 - abc.2.1 / 2 - abc.2.2 / 3, abc.2.2 / 3, abc.1)
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₀ tExp
      1 (0, 0, 0) (0, 2, 0) (0, 0, 0) (0, 0, 3) (1, 0, 0)
      0 2 0 1 3 (q ^ 6) (q ^ 2 * t ^ 2 * y₃ ^ 2) (q ^ 6)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₀, Nat.even_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₀, inv, Nat.even_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ tExp
      1 (0, 0, 1) (0, 2, 0) (0, 0, 0) (0, 0, 3) (1, 0, 0)
      1 2 0 1 3 (q ^ 5 * t * y₄) (q ^ 2 * t ^ 2 * y₃ ^ 2) (q ^ 6)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₁, Nat.even_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₁, inv, Nat.even_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₂ tExp
      1 (0, 0, 2) (0, 2, 0) (0, 0, 0) (0, 0, 3) (1, 0, 0)
      1 2 0 1 3 (q ^ 4 * t * y₄ ^ 2) (q ^ 2 * t ^ 2 * y₃ ^ 2) (q ^ 6)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₂, Nat.even_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₂, inv, Nat.even_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega)]

/-- Closed-form rational generating function identity for $H_{31}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour31_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour31 y₂ y₃ y₄ q t =
      ((PowerSeries.monomial 1) (q ^ 2 * t ^ 2 * y₄ * y₃ * (q + t * y₄)) -
          (PowerSeries.monomial 2) (q ^ 4 * t ^ 5 * y₄ ^ 2 * y₃ ^ 3)) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 3 * t * y₄ ^ 3) *
        invOneSubCX (q * t ^ 3 * y₃ ^ 2 * y₄) * invOneSubCX (q * t ^ 4 * y₂ * y₄ ^ 2) := by
  let w₁ := q ^ 2 * t ^ 2 * y₃ ^ 2; let w₂ := q ^ 3 * t * y₄ ^ 3
  let w₃ := q * t ^ 3 * y₃ ^ 2 * y₄; let w₄ := q * t ^ 4 * y₂ * y₄ ^ 2
  have halg : ((PowerSeries.monomial 1) (q ^ 2 * t ^ 2 * y₄ * y₃ * (q + t * y₄)) -
        (PowerSeries.monomial 2) (q ^ 4 * t ^ 5 * y₄ ^ 2 * y₃ ^ 3)) *
      invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ =
      (PowerSeries.monomial 1) (q ^ 3 * t ^ 2 * y₃ * y₄) *
        invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ +
      (PowerSeries.monomial 1) (q ^ 2 * t ^ 3 * y₃ * y₄ ^ 2) *
        invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ := by
    calc _ = (PowerSeries.monomial 1) (q ^ 3 * t ^ 2 * y₃ * y₄) *
            invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ +
          (PowerSeries.monomial 1) (q ^ 2 * t ^ 3 * y₃ * y₄ ^ 2) *
            ((1 - PowerSeries.C w₁ * PowerSeries.X) * invOneSubCX w₁) *
            invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄ := by
          dsimp only [w₁]
          simp only [monomial_eq_C_mul_X_pow, map_add PowerSeries.C,
            map_mul PowerSeries.C, map_pow PowerSeries.C]; ring
      _ = _ := by rw [mul_invOneSubCX w₁]; ring
  ext k
  change PowerSeries.coeff k (genSeriesFour31 y₂ y₃ y₄ q t) =
    PowerSeries.coeff k (((PowerSeries.monomial 1) (q ^ 2 * t ^ 2 * y₄ * y₃ * (q + t * y₄)) -
      (PowerSeries.monomial 2) (q ^ 4 * t ^ 5 * y₄ ^ 2 * y₃ ^ 3)) *
      invOneSubCX w₁ * invOneSubCX w₂ * invOneSubCX w₃ * invOneSubCX w₄)
  rw [halg, map_add, coeff_genSeriesFour31]
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * k ≤ 2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 ∧ abc.1 + abc.2.1 + abc.2.2 < 3 * k
  let p₂ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * k ≤ 2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 ∧ abc.1 + abc.2.1 + abc.2.2 = 3 * k
  rw [sum_filter_split₂ _ (fun x : AbcFour k ↦ p₁ x.1) (fun x : AbcFour k ↦ p₂ x.1) _
    (fun x ↦ by have hx := x.2; simp only [p₁, p₂, Nat.odd_iff]; omega)
    (fun x ↦ by simp only [p₁, p₂]; omega)]
  let tExp : ℕ × ℕ × ℕ → ℕ := fun abc ↦ 4 * abc.1 + 2 * abc.2.1 + abc.2.2 + 1 - 2 * k
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ tExp
      1 (0, 1, 1) (0, 2, 0) (0, 0, 3) (0, 2, 1) (1, 0, 2)
      2 2 1 3 4 (q ^ 3 * t ^ 2 * y₃ * y₄) w₁ w₂ w₃ w₄
      (fun abc ↦ (3 * k - abc.1 - abc.2.1 - abc.2.2 - 1, k - 1 - abc.1 - abc.2.1 / 2,
        abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 + 2 - 3 * k, abc.1))
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₁, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₁, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone3_eq_coeff y₂ y₃ y₄ q t k p₂ tExp
      1 (0, 1, 2) (0, 0, 3) (0, 2, 1) (1, 0, 2)
      3 1 3 4 (q ^ 2 * t ^ 3 * y₃ * y₄ ^ 2) w₂ w₃ w₄
      (fun abc ↦ (k - 1 - abc.1 - abc.2.1 / 2, abc.2.1 / 2, abc.1))
      (fun n₀ n₁ n₂ hk ↦ by simp only [coneFwd3, p₂, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ hk ↦ by dsimp only [coneFwd3]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd3, p₂, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ hk ↦ by dsimp only [coneFwd3, tExp]; omega)]

/-- Closed-form rational generating function identity for $H_{32}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour32_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour32 y₂ y₃ y₄ q t =
      (PowerSeries.monomial 2) (y₂ * y₃ * y₄ * t ^ 5 * q ^ 5 * (q + t * y₄)) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 3 * t * y₄ ^ 3) *
        invOneSubCX (q ^ 3 * t ^ 3 * y₂) * invOneSubCX (q * t ^ 4 * y₂ * y₄ ^ 2) := by
  ext k
  rw [monomial_add_mul_four 2 _ (q ^ 6 * t ^ 5 * y₂ * y₃ * y₄) (q ^ 5 * t ^ 6 * y₂ * y₃ * y₄ ^ 2)
      _ _ _ _ (by ring), map_add, coeff_genSeriesFour32]
  let p₀ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * k ≤ 6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 ∧
      2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 < 6 * k ∧
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 + 2 - 3 * k) % 2 = 0
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * k ≤ 6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 ∧
      2 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 < 6 * k ∧
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 + 2 - 3 * k) % 2 = 1
  rw [sum_filter_split₂ _ (fun x : AbcFour k ↦ p₀ x.1) (fun x : AbcFour k ↦ p₁ x.1) _
    (fun x ↦ by simp only [p₀, p₁, Nat.odd_iff]; omega)
    (fun x ↦ by simp only [p₀, p₁, Nat.odd_iff]; omega)]
  let tExp : ℕ × ℕ × ℕ → ℕ := fun abc ↦
    2 * abc.1 + (abc.2.1 + 1) / 2 + k +
      (3 * abc.1 + 3 * ((abc.2.1 + 1) / 2) + abc.2.2 - 3 * k) / 2
  let inv : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun abc ↦
    (abc.2.1 / 2, k - 1 - abc.1 - abc.2.1 / 2,
      abc.1 - 1 - (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 + 2 - 3 * k) / 2,
      (3 * abc.1 + 3 * (abc.2.1 / 2) + abc.2.2 + 2 - 3 * k) / 2)
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₀ tExp
      2 (1, 1, 1) (0, 2, 0) (0, 0, 3) (1, 0, 0) (1, 0, 2)
      5 2 1 3 4 (q ^ 6 * t ^ 5 * y₂ * y₃ * y₄) (q ^ 2 * t ^ 2 * y₃ ^ 2)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) (q * t ^ 4 * y₂ * y₄ ^ 2) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₀, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₀, inv, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ tExp
      2 (1, 1, 2) (0, 2, 0) (0, 0, 3) (1, 0, 0) (1, 0, 2)
      6 2 1 3 4 (q ^ 5 * t ^ 6 * y₂ * y₃ * y₄ ^ 2) (q ^ 2 * t ^ 2 * y₃ ^ 2)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) (q * t ^ 4 * y₂ * y₄ ^ 2) inv
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₁, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₁, inv, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega)]

/-- Closed-form rational generating function identity for $H_{33}(x, y_2, y_3, y_4, q, t)$. -/
theorem genSeriesFour33_eq_rat (y₂ y₃ y₄ q t : R) :
    genSeriesFour33 y₂ y₃ y₄ q t =
      ((PowerSeries.monomial 1) (y₃ * t ^ 2 * q ^ 4) +
          (PowerSeries.monomial 2) (y₃ * t ^ 2 * q ^ 4 * (q ^ 5 * y₄ + q ^ 4 * t * y₄ ^ 2))) *
        invOneSubCX (q ^ 2 * t ^ 2 * y₃ ^ 2) * invOneSubCX (q ^ 6) *
        invOneSubCX (q ^ 3 * t * y₄ ^ 3) * invOneSubCX (q ^ 3 * t ^ 3 * y₂) := by
  ext k
  simp only [add_mul]
  rw [show y₃ * t ^ 2 * q ^ 4 = q ^ 4 * t ^ 2 * y₃ by ring,
    monomial_add_mul_four 2 _ (q ^ 9 * t ^ 2 * y₃ * y₄) (q ^ 8 * t ^ 3 * y₃ * y₄ ^ 2)
      _ _ _ _ (by ring), map_add, map_add, coeff_genSeriesFour33]
  let p₀ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 < 6 * k ∧ abc.2.2 % 3 = 0
  let p₁ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 < 6 * k ∧ abc.2.2 % 3 = 1
  let p₂ : ℕ × ℕ × ℕ → Prop := fun abc ↦
    2 * abc.1 + abc.2.1 < 2 * k ∧ Odd abc.2.1 ∧
      6 * abc.1 + 3 * abc.2.1 + 2 * abc.2.2 + 1 < 6 * k ∧ abc.2.2 % 3 = 2
  rw [sum_filter_split₃ _ (fun x : AbcFour k ↦ p₀ x.1) (fun x : AbcFour k ↦ p₁ x.1)
    (fun x : AbcFour k ↦ p₂ x.1) _
    (fun x ↦ by simp only [p₀, p₁, p₂, Nat.odd_iff]; omega)
    (fun x ↦ by simp only [p₀, p₁]; omega) (fun x ↦ by simp only [p₀, p₂]; omega)
    (fun x ↦ by simp only [p₁, p₂]; omega)]
  let tExp : ℕ × ℕ × ℕ → ℕ := fun abc ↦ 3 * abc.1 + abc.2.1 + 1 + (abc.2.2 + 1) / 3
  let inv₁ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun abc ↦
    (abc.2.1 / 2, k - 1 - abc.1 - abc.2.1 / 2 - abc.2.2 / 3, abc.2.2 / 3, abc.1)
  let inv₂ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun abc ↦
    (abc.2.1 / 2, k - 2 - abc.1 - abc.2.1 / 2 - abc.2.2 / 3, abc.2.2 / 3, abc.1)
  rw [sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₀ tExp
      1 (0, 1, 0) (0, 2, 0) (0, 0, 0) (0, 0, 3) (1, 0, 0)
      2 2 0 1 3 (q ^ 4 * t ^ 2 * y₃) (q ^ 2 * t ^ 2 * y₃ ^ 2) (q ^ 6)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) inv₁
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₀, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv₁]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₀, inv₁, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₁ tExp
      2 (0, 1, 1) (0, 2, 0) (0, 0, 0) (0, 0, 3) (1, 0, 0)
      2 2 0 1 3 (q ^ 9 * t ^ 2 * y₃ * y₄) (q ^ 2 * t ^ 2 * y₃ ^ 2) (q ^ 6)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) inv₂
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₁, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv₂]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₁, inv₂, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega),
    sum_cone4_eq_coeff y₂ y₃ y₄ q t k p₂ tExp
      2 (0, 1, 2) (0, 2, 0) (0, 0, 0) (0, 0, 3) (1, 0, 0)
      3 2 0 1 3 (q ^ 8 * t ^ 3 * y₃ * y₄ ^ 2) (q ^ 2 * t ^ 2 * y₃ ^ 2) (q ^ 6)
      (q ^ 3 * t * y₄ ^ 3) (q ^ 3 * t ^ 3 * y₂) inv₂
      (fun n₀ n₁ n₂ n₃ hk ↦ by simp only [coneFwd4, p₂, Nat.odd_iff]; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, inv₂]; omega)
      (fun a b c ha hb hc hp ↦ by simp only [coneFwd4, p₂, inv₂, Nat.odd_iff] at hp ⊢; omega)
      (fun n₀ n₁ n₂ n₃ hk ↦ by dsimp only [coneFwd4, tExp]; omega)]
  ring

end RationalSubseries

/-! ### Specialized Generating Function $H(x, 1, 1, 1, q, t)$ and Numerator Symmetry -/

section SpecializedGeneratingFunction

variable {R : Type*} [CommRing R]

/-- Degree-$3$ numerator polynomial $N(x, q, t) \in R[[x]]$ of the specialized generating function
$H(x, 1, 1, 1, q, t) = \sum_{k \ge 0} C_{k^4}(q, t) x^k$. -/
noncomputable def genSeriesFourNum (q t : R) : PowerSeries R :=
  1 +
    (PowerSeries.monomial 1)
      (q ^ 5 * t + q ^ 4 * t ^ 2 + q ^ 3 * t ^ 3 + q ^ 2 * t ^ 4 + q * t ^ 5 +
        q ^ 4 * t + q ^ 3 * t ^ 2 + q ^ 2 * t ^ 3 + q * t ^ 4) +
    (PowerSeries.monomial 2)
      (q ^ 6 * t ^ 5 + q ^ 5 * t ^ 6 - q ^ 7 * t ^ 3 - q ^ 6 * t ^ 4 - q ^ 5 * t ^ 5 -
        q ^ 4 * t ^ 6 - t ^ 7 * q ^ 3 - q ^ 5 * t ^ 4 - q ^ 4 * t ^ 5) -
    (PowerSeries.monomial 3)
      (q ^ 8 * t ^ 8 + q ^ 9 * t ^ 6 + q ^ 8 * t ^ 7 + q ^ 7 * t ^ 8 + q ^ 6 * t ^ 9)

/-- Definitional formula for `genSeriesFourNum`. -/
theorem genSeriesFourNum_def (q t : R) :
    genSeriesFourNum q t =
      1 +
        (PowerSeries.monomial 1)
          (q ^ 5 * t + q ^ 4 * t ^ 2 + q ^ 3 * t ^ 3 + q ^ 2 * t ^ 4 + q * t ^ 5 +
            q ^ 4 * t + q ^ 3 * t ^ 2 + q ^ 2 * t ^ 3 + q * t ^ 4) +
        (PowerSeries.monomial 2)
          (q ^ 6 * t ^ 5 + q ^ 5 * t ^ 6 - q ^ 7 * t ^ 3 - q ^ 6 * t ^ 4 - q ^ 5 * t ^ 5 -
            q ^ 4 * t ^ 6 - t ^ 7 * q ^ 3 - q ^ 5 * t ^ 4 - q ^ 4 * t ^ 5) -
        (PowerSeries.monomial 3)
          (q ^ 8 * t ^ 8 + q ^ 9 * t ^ 6 + q ^ 8 * t ^ 7 + q ^ 7 * t ^ 8 + q ^ 6 * t ^ 9) := rfl

/-- The constant term of `genSeriesFourNum q t` is `1`. -/
@[simp, grind =]
theorem constantCoeff_genSeriesFourNum (q t : R) :
    PowerSeries.constantCoeff (genSeriesFourNum q t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, genSeriesFourNum_def,
    map_sub, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_monomial,
    PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
  simp

private noncomputable def linFactor (w : R) : PowerSeries R := 1 - PowerSeries.C w * PowerSeries.X

private lemma mul_prod8_cancel4 (A : PowerSeries R)
    (a b c d x₁ x₂ x₃ x₄ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : R)
    (h : linFactor w₁ * linFactor w₂ * linFactor w₃ * linFactor w₄ *
        linFactor w₅ * linFactor w₆ * linFactor w₇ * linFactor w₈ =
      (linFactor a * linFactor b * linFactor c * linFactor d) *
        (linFactor x₁ * linFactor x₂ * linFactor x₃ * linFactor x₄)) :
    A * invOneSubCX a * invOneSubCX b * invOneSubCX c * invOneSubCX d *
      (linFactor w₁ * linFactor w₂ * linFactor w₃ * linFactor w₄ *
        linFactor w₅ * linFactor w₆ * linFactor w₇ * linFactor w₈) =
    A * (linFactor x₁ * linFactor x₂ * linFactor x₃ * linFactor x₄) := by
  rw [h]
  calc _ = A * (invOneSubCX a * linFactor a) * (invOneSubCX b * linFactor b) *
        (invOneSubCX c * linFactor c) * (invOneSubCX d * linFactor d) *
        (linFactor x₁ * linFactor x₂ * linFactor x₃ * linFactor x₄) := by ring
    _ = _ := by dsimp only [linFactor]; simp only [invOneSubCX_mul, mul_one]

private lemma mul_prod8_cancel5 (A : PowerSeries R)
    (a b c d e x₁ x₂ x₃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : R)
    (h : linFactor w₁ * linFactor w₂ * linFactor w₃ * linFactor w₄ *
        linFactor w₅ * linFactor w₆ * linFactor w₇ * linFactor w₈ =
      (linFactor a * linFactor b * linFactor c * linFactor d * linFactor e) *
        (linFactor x₁ * linFactor x₂ * linFactor x₃)) :
    A * invOneSubCX a * invOneSubCX b * invOneSubCX c * invOneSubCX d * invOneSubCX e *
      (linFactor w₁ * linFactor w₂ * linFactor w₃ * linFactor w₄ *
        linFactor w₅ * linFactor w₆ * linFactor w₇ * linFactor w₈) =
    A * (linFactor x₁ * linFactor x₂ * linFactor x₃) := by
  rw [h]
  calc _ = A * (invOneSubCX a * linFactor a) * (invOneSubCX b * linFactor b) *
        (invOneSubCX c * linFactor c) * (invOneSubCX d * linFactor d) *
        (invOneSubCX e * linFactor e) *
        (linFactor x₁ * linFactor x₂ * linFactor x₃) := by ring
    _ = _ := by dsimp only [linFactor]; simp only [invOneSubCX_mul, mul_one]

/-- Closed-form rational generating function identity for $H(x, 1, 1, 1, q, t)$ over the five
linear factors $(1 - q^3 t x)(1 - q^2 t^2 x)(1 - q t^3 x)(1 - q^6 x)(1 - t^6 x)$. -/
theorem genSeriesFour_ones_eq_rat (q t : R) :
    genSeriesFour (1 : R) 1 1 q t =
      genSeriesFourNum q t * invOneSubCX (q ^ 3 * t) * invOneSubCX (q ^ 2 * t ^ 2) *
        invOneSubCX (q * t ^ 3) * invOneSubCX (q ^ 6) * invOneSubCX (t ^ 6) := by
  let w₁ := q ^ 2 * t ^ 2; let w₂ := q * t ^ 3; let w₃ := q * t ^ 4; let w₄ := q * t ^ 5
  let w₅ := t ^ 6; let w₆ := q ^ 3 * t ^ 3; let w₇ := q ^ 3 * t; let w₈ := q ^ 6
  let M : PowerSeries R :=
    linFactor w₁ * linFactor w₂ * linFactor w₃ * linFactor w₄ *
      linFactor w₅ * linFactor w₆ * linFactor w₇ * linFactor w₈
  have hM : IsUnit M :=
    (((((((isUnit_one_sub_C_mul_X w₁).mul (isUnit_one_sub_C_mul_X w₂)).mul
      (isUnit_one_sub_C_mul_X w₃)).mul (isUnit_one_sub_C_mul_X w₄)).mul
      (isUnit_one_sub_C_mul_X w₅)).mul (isUnit_one_sub_C_mul_X w₆)).mul
      (isUnit_one_sub_C_mul_X w₇)).mul (isUnit_one_sub_C_mul_X w₈)
  refine hM.mul_left_inj.mp ?_
  rw [genSeriesFour_eq_sum_parts]
  simp only [add_mul]
  rw [genSeriesFour11_eq_rat, genSeriesFour12_eq_rat, genSeriesFour21_eq_rat,
    genSeriesFour22_eq_rat, genSeriesFour23_eq_rat, genSeriesFour31_eq_rat,
    genSeriesFour32_eq_rat, genSeriesFour33_eq_rat]
  simp only [one_pow, mul_one, one_mul]
  rw [mul_prod8_cancel5 _ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₆ w₄ w₃ w₂ w₅ w₇ w₈ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₇ w₂ w₃ w₄ w₅ w₆ w₈ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₇ w₆ w₃ w₂ w₄ w₅ w₈ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₈ w₇ w₆ w₂ w₃ w₄ w₅ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₇ w₂ w₃ w₄ w₅ w₆ w₈ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₇ w₆ w₃ w₂ w₄ w₅ w₈ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel4 _ w₁ w₈ w₇ w₆ w₂ w₃ w₄ w₅ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    mul_prod8_cancel5 _ w₇ w₁ w₂ w₈ w₅ w₃ w₄ w₆ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ (by ring),
    genSeriesFourNum_def]
  dsimp only [linFactor, w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈]
  simp only [monomial_eq_C_mul_X_pow, map_add PowerSeries.C, map_sub PowerSeries.C,
    map_mul PowerSeries.C, map_pow PowerSeries.C, map_one PowerSeries.C]
  ring

/-- The numerator formal power series $N(x, q, t)$ is symmetric in $q$ and $t$. -/
theorem genSeriesFourNum_symm (q t : R) :
    genSeriesFourNum q t = genSeriesFourNum t q := by
  rw [genSeriesFourNum_def, genSeriesFourNum_def]
  simp only [monomial_eq_C_mul_X_pow, map_add PowerSeries.C, map_sub PowerSeries.C,
    map_mul PowerSeries.C, map_pow PowerSeries.C]
  ring

/-- The specialized generating function $H(x, 1, 1, 1, q, t)$ is symmetric in $q$ and $t$. -/
theorem genSeriesFour_ones_symm (q t : R) :
    genSeriesFour (1 : R) 1 1 q t = genSeriesFour 1 1 1 t q := by
  rw [genSeriesFour_ones_eq_rat, genSeriesFour_ones_eq_rat, genSeriesFourNum_symm,
    show t ^ 3 * q = q * t ^ 3 by ring, show t ^ 2 * q ^ 2 = q ^ 2 * t ^ 2 by ring,
    show t * q ^ 3 = q ^ 3 * t by ring]
  ring

end SpecializedGeneratingFunction

/-! ### Main Length-$4$ $q,t$-Symmetry Theorems -/

section MainSymmetry

/-- Main length-$4$ uniform $q,t$-symmetry: $C_{k^4}(q, t) = C_{k^4}(t, q)$ for every
$k \in \mathbb{N}$ over any commutative semiring `R`. -/
theorem qtCatalanUnif_four_symm {R : Type*} [CommSemiring R] (k : ℕ) (q t : R) :
    qtCatalanUnif 4 k q t = qtCatalanUnif 4 k t q := by
  have hpoly :
      qtCatalanVec (fun _ : Fin 4 ↦ k)
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) =
      qtCatalanVec (fun _ : Fin 4 ↦ k)
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0) := by
    rw [← qtCatalanUnif_def, ← qtCatalanUnif_def, ← coeff_genSeriesFour_ones,
      ← coeff_genSeriesFour_ones, genSeriesFour_ones_symm]
  rw [qtCatalanUnif_def, qtCatalanUnif_def]
  exact qtCatalanVec_symm_of_poly hpoly q t

/-- Vector specialization of length-$4$ uniform $q,t$-symmetry:
$C_{(k,k,k,k)}(q, t) = C_{(k,k,k,k)}(t, q)$ over any commutative semiring `R`. -/
theorem qtCatalanVec_four_const_symm {R : Type*} [CommSemiring R] (k : ℕ) (q t : R) :
    qtCatalanVec ![k, k, k, k] q t = qtCatalanVec ![k, k, k, k] t q := by
  have hk : (![k, k, k, k] : Fin 4 → ℕ) = fun _ : Fin 4 ↦ k := by
    ext i; fin_cases i <;> rfl
  rw [hk, ← qtCatalanUnif_def, ← qtCatalanUnif_def, qtCatalanUnif_four_symm]

/-- The rectangular integer partition $(k, k, k, k) \vdash 4k$ for a positive integer $k > 0$. -/
def partitionReplicateFour {k : ℕ} (hk : 0 < k) : Nat.Partition (4 * k) where
  parts := Multiset.replicate 4 k
  parts_pos hx := (Multiset.eq_of_mem_replicate hx).symm ▸ hk
  parts_sum := Multiset.sum_replicate 4 k

/-- Definitional constructor equation for `partitionReplicateFour`. -/
theorem partitionReplicateFour_def {k : ℕ} (hk : 0 < k) :
    partitionReplicateFour hk =
      ⟨Multiset.replicate 4 k,
        fun hx ↦ (Multiset.eq_of_mem_replicate hx).symm ▸ hk,
        Multiset.sum_replicate 4 k⟩ := rfl

/-- The multiset of parts of `partitionReplicateFour hk` is `Multiset.replicate 4 k`. -/
@[simp, grind =]
theorem parts_partitionReplicateFour {k : ℕ} (hk : 0 < k) :
    (partitionReplicateFour hk).parts = Multiset.replicate 4 k := rfl

/-- Partition specialization of length-$4$ $q,t$-symmetry: for any partition $\lambda$ whose
multiset of parts is `Multiset.replicate 4 k`, one has
$C_\lambda(q, t) = C_\lambda(t, q)$ over any commutative semiring `R`. -/
theorem qtCatalanPartition_replicate_four_symm {N k : ℕ} (lam : Nat.Partition N)
    (hlam : lam.parts = Multiset.replicate 4 k) {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanPartition lam q t = qtCatalanPartition lam t q := by
  rw [qtCatalanPartition_def, qtCatalanPartition_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : 4 = c.1.length := by
    rw [composition_length_eq_parts_card c.2, hlam, Multiset.card_replicate]
  have hblocks : (c.1.blocks : Multiset ℕ) = Multiset.replicate 4 k := by
    rw [← hlam]
    simpa [Nat.Partition.ofComposition] using congrArg Nat.Partition.parts c.2
  have hconst : c.1.blocksFun ∘ finCongr hlen = fun _ : Fin 4 ↦ k := by
    ext i
    have hmem : c.1.blocksFun (finCongr hlen i) ∈ (c.1.blocks : Multiset ℕ) :=
      Multiset.mem_coe.mpr (Composition.blocksFun_mem_blocks c.1 (finCongr hlen i))
    exact Multiset.eq_of_mem_replicate (hblocks ▸ hmem)
  rw [← qtCatalanVec_congr_finCongr hlen c.1.blocksFun q t,
    ← qtCatalanVec_congr_finCongr hlen c.1.blocksFun t q, hconst,
    ← qtCatalanUnif_def, ← qtCatalanUnif_def, qtCatalanUnif_four_symm]

/-- Concrete $q,t$-symmetry for the canonical rectangular partition
`partitionReplicateFour hk : Nat.Partition (4 * k)` for any $k > 0$. -/
theorem qtCatalanPartition_partitionReplicateFour_symm {k : ℕ} (hk : 0 < k)
    {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanPartition (partitionReplicateFour hk) q t =
      qtCatalanPartition (partitionReplicateFour hk) t q :=
  qtCatalanPartition_replicate_four_symm (partitionReplicateFour hk) rfl q t

end MainSymmetry

end Papers.arxiv_2104_04338
