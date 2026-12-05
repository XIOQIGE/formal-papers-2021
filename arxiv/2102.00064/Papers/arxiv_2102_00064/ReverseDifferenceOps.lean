module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2102_00064.DifferenceOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse Difference-Based Choquet-Like Operator and Duality

This module formalizes the second subsection of Section 4 ("Connection with
$\mathfrak{R}\mathfrak{C}^{\mu,\widehat{\mu}}_{\circ}$") of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- the reverse difference-based operator `fRCCircPerm` / `fRCCirc`
  ($\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$), permutation invariance for injective
  (in particular strictly monotone or strictly antitone) functions, for symmetric monotone
  measures, and in the diagonal case $\widehat{\mu} = \mu$ when $a \circ b = g(a) b$, together
  with a two-point counterexample showing permutation dependence when $\widehat{\mu} \ne \mu$
  even for product $a \circ b = a b$;
- the conjugate (dual) monotone measure `dualMonotoneMeasure` ($\overline{\mu}(D) = \mu(X) -
  \mu(D^c)$), involutivity, preservation of symmetry and dominance, the duality identities
  relating $\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ to
  $\mathfrak{C}_\circ^{\nu, \widehat{\nu}}$, and the resulting chain-operator coincidence
  characterization `csChainPlusOp_dual_eq_fRCCirc_iff`;
- necessary and sufficient Cauchy-additivity characterizations of diagonal permutation invariance
  (`fCCircPerm_diag_eq_iff_of_zero_right` and `fRCCircPerm_diag_eq_iff_of_zero_right`) on finite
  discrete spaces with $|X| \ge 2$ when $a \circ 0 = 0$.

## Main declarations

- `fRCCircPerm`, `fRCCirc`, `fRCCircPerm_def`, `fRCCirc_def`: the reverse difference-based
  operator $\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$.
- `dualMonotoneMeasure`, `dualMonotoneMeasure_apply`, `dualMonotoneMeasure_involutive`,
  `isSymmetric_dualMonotoneMeasure`, `leOnMeas_dualMonotoneMeasure`: conjugate monotone measures.
- `fRCCircPerm_eq_fCCircPerm_dual`, `fRCCirc_eq_fCCirc_dual`: duality identities relating
  `fRCCirc` and `fCCirc`.
- `fRCCircPerm_eq_of_injective`, `fRCCircPerm_eq_of_strictMono`,
  `fRCCircPerm_eq_of_strictAnti`, `fRCCircPerm_eq_of_isSymmetric`,
  `fRCCircPerm_diag_eq_of_mul_right`, `ex_line656_fRCCircPerm_ne`: permutation invariance and
  off-diagonal counterexample.
- `csChainPlusOp_dual_eq_fRCCirc_iff`: duality-induced chain-operator coincidence
  characterization.
- `fCCircPerm_diag_eq_iff_of_zero_right`, `fRCCircPerm_diag_eq_iff_of_zero_right`: diagonal
  permutation-invariance characterizations via Cauchy additivity on $[0, \infty)$.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- `\label{n:c5a}`, `\label{n:c5b}` (Section 4, "Connection with
  $\mathfrak{R}\mathfrak{C}^{\mu,\widehat{\mu}}_{\circ}$", lines 648–665): `fRCCircPerm`,
  `fRCCirc`, `fRCCircPerm_eq_of_injective`, `fRCCircPerm_eq_of_strictMono`,
  `fRCCircPerm_eq_of_strictAnti`, `fRCCircPerm_eq_of_isSymmetric`,
  `fRCCircPerm_diag_eq_of_mul_right`, `ex_line656_fRCCircPerm_ne`, `dualMonotoneMeasure`,
  `isSymmetric_dualMonotoneMeasure`, `leOnMeas_dualMonotoneMeasure`,
  `fRCCircPerm_eq_fCCircPerm_dual`, `fRCCirc_eq_fCCirc_dual`,
  `csChainPlusOp_dual_eq_fRCCirc_iff`.

## Formalization notes

- Line 656 asserts that $\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ is
  permutation-invariant for all $(f, \mu, \widehat{\mu}) \in \mathbf{F} \times \mathbf{M} \times
  \mathbf{M}$ ($\mu \ge \widehat{\mu}$) whenever $a \circ b = g(a) b$; this holds for
  $\widehat{\mu} = \mu$ (`fRCCircPerm_diag_eq_of_mul_right`, with converse
  `fRCCircPerm_diag_eq_iff_of_zero_right` when $a \circ 0 = 0$) and fails when
  $\widehat{\mu} \ne \mu$ (`ex_line656_fRCCircPerm_ne`).
-/

public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Private sorting, symmetric-measure, and Cauchy-additivity helpers -/

section Helpers

private lemma isSortingEquiv_unique_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} (hf : Function.Injective f)
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X} (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    σ₁ = σ₂ :=
  Equiv.ext fun i ↦ hf (apply_eq_of_isSortingEquiv h₁ h₂ i)

private noncomputable def symmCardMeas {X : Type*} [Fintype X] [MeasurableSpace X]
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v) : MonotoneMeasure X where
  toFun D := v D.ncard
  map_empty' := by simp [hv0]
  nonneg' D _ := by linarith [hv_mono (Nat.zero_le D.ncard)]
  mono' _ D _ _ hCD := hv_mono (Set.ncard_le_ncard hCD (Set.toFinite D))

private lemma symmCardMeas_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v) (D : Set X) :
    symmCardMeas (X := X) v hv0 hv_mono D = v D.ncard := rfl

private lemma isSymmetric_symmCardMeas {X : Type*} [Fintype X] [MeasurableSpace X]
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v) :
    (symmCardMeas (X := X) v hv0 hv_mono).IsSymmetric :=
  fun _ _ h ↦ by simp [symmCardMeas_apply, h]

private lemma subadd_of_tail_coinc {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    {a y z : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv1 : v 1 = z) (hv2 : v 2 = y + z) (hv_mono : Monotone v) :
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let f : NonnegBddMeasFun X :=
      NonnegBddMeasFun.ofFinite (fun x ↦ if (e.symm x).1 < Fintype.card X - 2 then 0 else a)
        (fun x ↦ by split_ifs <;> linarith)
    let μ : MonotoneMeasure X := symmCardMeas v hv0 hv_mono
    csChainPlusOp op μ μ f = fCCirc op μ μ f → op a (y + z) ≤ op a y + op a z := by
  intro e f μ heq
  have he_sort : IsSortingEquiv f e := fun i j hij ↦ by
    change (if (e.symm (e i)).1 < Fintype.card X - 2 then (0 : ℝ) else a) ≤
      if (e.symm (e j)).1 < Fintype.card X - 2 then 0 else a
    simp only [Equiv.symm_apply_apply]
    by_cases h1 : i.1 < Fintype.card X - 2 <;> by_cases h2 : j.1 < Fintype.card X - 2
    · simp [h1, h2]
    · simp [h1, h2, ha]
    · exact absurd (lt_of_le_of_lt (show i.1 ≤ j.1 from hij) h2) h1
    · simp [h1, h2]
  have hμ_symm : μ.IsSymmetric := isSymmetric_symmCardMeas v hv0 hv_mono
  rw [← fCCircPerm_eq_fCCirc_of_isSymmetric op hμ_symm hμ_symm he_sort] at heq
  let m := Fintype.card X - 1
  have hm : 0 < m := by omega
  let S : Fin m → Set X := fun i ↦ suffixSet e i.1
  have hS_mem : ∀ i : Fin m, S i ∈ nonemptyMeasurableSets X := fun i ↦
    suffixSet_mem_sigma0 e ⟨i.1, by omega⟩
  have hS_anti : StrictAnti S := fun i j hij ↦
    suffixSet_strictAnti e
      (show (⟨i.1, by omega⟩ : Fin (Fintype.card X)) < ⟨j.1, by omega⟩ from hij)
  have hchain_le : choquetSugenoTerm (relPlus X) (fun x _ z w ↦ op x (posPart (z - w)))
      (infFamily X) (infFamily X) μ μ.toSignedSetFun f (Set.range S) ≤ fCCircPerm op μ μ f e := by
    rw [← heq, csChainPlusOp_def]
    exact choquetSugenoTerm_le_choquetSugenoOp_of_finite
      (mem_decompChain_range_of_strictAnti hm hS_mem hS_anti)
  rw [choquetSugenoTerm_relPlus_range_of_strictAnti _ _ _ _ _ _ hm hS_mem hS_anti] at hchain_le
  have hm1 : m = (Fintype.card X - 2) + 1 := by omega
  have hchain_split :
      (∑ i : Fin m,
          op ((infFamily X).eval (S i) f)
            (posPart (μ (S i) -
              μ.toSignedSetFun (if h : i.1 + 1 < m then S ⟨i.1 + 1, h⟩ else ∅)))) =
        (∑ i : Fin (Fintype.card X - 2),
          op (f (e ⟨i.1, by omega⟩)) (μ (suffixSet e i.1) - μ (suffixSet e (i.1 + 1)))) +
        op a (y + z) := by
    rw [← Equiv.sum_comp (finCongr hm1.symm), Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : i.1 + 1 < m := by omega
      have hi_n : i.1 < Fintype.card X := by omega
      have hSi : S (finCongr hm1.symm i.castSucc) = suffixSet e i.1 := rfl
      have hnext : (if h : (finCongr hm1.symm i.castSucc).1 + 1 < m then
          S ⟨(finCongr hm1.symm i.castSucc).1 + 1, h⟩ else ∅) = suffixSet e (i.1 + 1) := by
        change (if h : i.1 + 1 < m then S ⟨i.1 + 1, h⟩ else ∅) = suffixSet e (i.1 + 1)
        rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
      rw [hSi, hnext, infFamily_eval_suffixSet he_sort ⟨i.1, hi_n⟩,
        MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg (sub_nonneg.mpr
          (μ.mono MeasurableSet.of_discrete MeasurableSet.of_discrete
            (suffixSet_antitone e (Nat.le_succ i.1))))]
    · have hlast_n : Fintype.card X - 2 < Fintype.card X := by omega
      have hinf : (infFamily X).eval (S (finCongr hm1.symm (Fin.last (Fintype.card X - 2)))) f =
          a :=
        (infFamily_eval_suffixSet he_sort ⟨Fintype.card X - 2, hlast_n⟩).trans (by simp [f])
      have hnot : ¬ ((finCongr hm1.symm (Fin.last (Fintype.card X - 2))).1 + 1 < m) := by
        change ¬ (Fintype.card X - 2 + 1 < m); omega
      have hc2 : (S (finCongr hm1.symm (Fin.last (Fintype.card X - 2)))).ncard = 2 := by
        change (suffixSet e (Fintype.card X - 2)).ncard = 2
        rw [ncard_suffixSet e (by omega)]; omega
      rw [hinf, dite_eq_right_of_eq_false (eq_false hnot), MonotoneMeasure.toSignedSetFun_apply,
        MonotoneMeasure.map_empty, sub_zero, symmCardMeas_apply, hc2, hv2,
        posPart_of_nonneg (add_nonneg hy hz)]
  have hn2 : Fintype.card X = (Fintype.card X - 2) + 1 + 1 := by omega
  have hcirc_split :
      fCCircPerm op μ μ f e =
        (∑ i : Fin (Fintype.card X - 2),
          op (f (e ⟨i.1, by omega⟩)) (μ (suffixSet e i.1) - μ (suffixSet e (i.1 + 1)))) +
        op a y + op a z := by
    rw [fCCircPerm_def, ← Equiv.sum_comp (finCongr hn2.symm), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have ht1 :
        op (f (e (finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc)))
            (μ (suffixSet e (finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc).1) -
              μ (suffixSet e
                ((finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc).1 + 1))) =
          op a y := by
      have hfa : f (e (finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc)) = a := by
        change (if (e.symm (e _)).1 < Fintype.card X - 2 then (0 : ℝ) else a) = a; simp
      have hc1 : (suffixSet e (Fintype.card X - 2)).ncard = 2 := by
        rw [ncard_suffixSet e (by omega)]; omega
      have hc2 : (suffixSet e (Fintype.card X - 2 + 1)).ncard = 1 := by
        rw [ncard_suffixSet e (by omega)]; omega
      rw [hfa]
      change op a (μ (suffixSet e (Fintype.card X - 2)) -
        μ (suffixSet e (Fintype.card X - 2 + 1))) = op a y
      rw [symmCardMeas_apply, symmCardMeas_apply, hc1, hc2, hv2, hv1, add_sub_cancel_right]
    have ht2 :
        op (f (e (finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1)))))
            (μ (suffixSet e (finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1))).1) -
              μ (suffixSet e
                ((finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1))).1 + 1))) =
          op a z := by
      have hfa : f (e (finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1)))) = a := by
        change (if (e.symm (e _)).1 < Fintype.card X - 2 then (0 : ℝ) else a) = a; simp
      have hc1 : (suffixSet e ((Fintype.card X - 2) + 1)).ncard = 1 := by
        rw [ncard_suffixSet e (by omega)]; omega
      have hzero : suffixSet e ((Fintype.card X - 2) + 1 + 1) = ∅ :=
        suffixSet_of_card_le e (by omega)
      rw [hfa]
      change op a (μ (suffixSet e ((Fintype.card X - 2) + 1)) -
        μ (suffixSet e ((Fintype.card X - 2) + 1 + 1))) = op a z
      rw [hzero, MonotoneMeasure.map_empty, sub_zero, symmCardMeas_apply, hc1, hv1]
    rw [ht1, ht2]
    rfl
  linarith

private lemma cauchy_nonneg_eq_mul_one {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (hnonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ φ x)
    (hadd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y)
    {b : ℝ} (hb : 0 ≤ b) : φ b = φ 1 * b := by
  have hnat : ∀ (k : ℕ) {x : ℝ}, 0 ≤ x → φ ((k : ℝ) * x) = (k : ℝ) * φ x := by
    intro k x hx
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        hadd (mul_nonneg (Nat.cast_nonneg k) hx) hx, ih]
      ring
  have hmono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → φ x ≤ φ y := by
    intro x y hx hxy
    have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
    rw [← add_sub_cancel x y, hadd hx hd]
    linarith [hnonneg hd]
  have hrat : ∀ (q n : ℕ), 0 < n → φ ((q : ℝ) / (n : ℝ)) = φ 1 * ((q : ℝ) / (n : ℝ)) := by
    intro q n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    apply mul_left_cancel₀ hn_pos.ne'
    calc
      (n : ℝ) * φ ((q : ℝ) / (n : ℝ))
          = φ ((n : ℝ) * ((q : ℝ) / (n : ℝ))) :=
        (hnat n (div_nonneg (Nat.cast_nonneg q) hn_pos.le)).symm
      _ = φ ((q : ℝ) * 1) := by rw [mul_div_cancel₀ _ hn_pos.ne', mul_one]
      _ = (q : ℝ) * φ 1 := hnat q zero_le_one
      _ = (n : ℝ) * (φ 1 * ((q : ℝ) / (n : ℝ))) := by
        rw [mul_left_comm, mul_div_cancel₀ _ hn_pos.ne', mul_comm]
  have h1_nonneg : 0 ≤ φ 1 := hnonneg zero_le_one
  have hbound : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) * (φ b - φ 1 * b) ≤ φ 1 ∧
        ((n + 1 : ℕ) : ℝ) * (φ 1 * b - φ b) ≤ φ 1 := by
    intro n
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    set k : ℕ := Nat.floor (b * (m : ℝ))
    have hk_le : (k : ℝ) ≤ b * (m : ℝ) := Nat.floor_le (mul_nonneg hb hm_pos.le)
    have hlt_k1 : b * (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (b * (m : ℝ))
    have hdiv_le : (k : ℝ) / (m : ℝ) ≤ b := (div_le_iff₀ hm_pos).mpr hk_le
    have hle_div : b ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hlt_k1.le
    have hlo : φ 1 * ((k : ℝ) / (m : ℝ)) ≤ φ b := by
      rw [← hrat k m (Nat.succ_pos n)]
      exact hmono (div_nonneg (Nat.cast_nonneg k) hm_pos.le) hdiv_le
    have hhi : φ b ≤ φ 1 * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [← hrat (k + 1) m (Nat.succ_pos n)]
      exact hmono hb hle_div
    have hmul_lo : φ 1 * ((k : ℝ) / (m : ℝ)) ≤ φ 1 * b :=
      mul_le_mul_of_nonneg_left hdiv_le h1_nonneg
    have hmul_hi : φ 1 * b ≤ φ 1 * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hle_div h1_nonneg
    have hdiff : (m : ℝ) * (φ 1 * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) -
        φ 1 * ((k : ℝ) / (m : ℝ))) = φ 1 := by
      have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by simp
      rw [hcast, ← mul_sub, add_div, add_sub_cancel_left, mul_left_comm,
        mul_div_cancel₀ _ hm_pos.ne', mul_one]
    refine ⟨?_, ?_⟩
    · have hsub : φ b - φ 1 * b ≤
          φ 1 * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - φ 1 * ((k : ℝ) / (m : ℝ)) := by linarith
      exact (mul_le_mul_of_nonneg_left hsub hm_pos.le).trans_eq hdiff
    · have hsub : φ 1 * b - φ b ≤
          φ 1 * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - φ 1 * ((k : ℝ) / (m : ℝ)) := by linarith
      exact (mul_le_mul_of_nonneg_left hsub hm_pos.le).trans_eq hdiff
  have hnonpos : ∀ d : ℝ, (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * d ≤ φ 1) → d ≤ 0 := by
    intro d hd
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (φ 1 / d)
    have hlt : φ 1 < (n : ℝ) * d := (div_lt_iff₀ hpos).mp hn
    have hle1 : (n : ℝ) * d ≤ ((n + 1 : ℕ) : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hpos.le
    linarith [hd n]
  have h1 : φ b - φ 1 * b ≤ 0 := hnonpos _ fun n ↦ (hbound n).1
  have h2 : φ 1 * b - φ b ≤ 0 := hnonpos _ fun n ↦ (hbound n).2
  linarith

private lemma add_right_of_fCCircPerm_diag_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    (hop0 : ∀ ⦃a : ℝ⦄, 0 ≤ a → op a 0 = 0)
    (hperm : ∀ (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
        {σ₁ σ₂ : Fin (Fintype.card X) ≃ X},
        IsSortingEquiv f σ₁ → IsSortingEquiv f σ₂ →
        fCCircPerm op μ μ f σ₁ = fCCircPerm op μ μ f σ₂)
    {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    op a (b₁ + b₂) = op a b₁ + op a b₂ := by
  classical
  let n : ℕ := Fintype.card X
  let σ₁ : Fin n ≃ X := (Fintype.equivFin X).symm
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  let x₀ : X := σ₁ i₀
  let x₁ : X := σ₁ i₁
  let σ₂ : Fin n ≃ X := σ₁.trans (Equiv.swap x₀ x₁)
  let ν : MonotoneMeasure X :=
    { toFun := fun D ↦ if x₀ ∈ D ∧ x₁ ∈ D then b₁ + b₂ else if x₀ ∈ D then b₁ else 0
      map_empty' := by simp
      nonneg' := fun D _ ↦ by
        split_ifs
        · exact add_nonneg hb₁ hb₂
        · exact hb₁
        · exact le_rfl
      mono' := fun C D _ _ hCD ↦ by
        by_cases hx0C : x₀ ∈ C <;> by_cases hx1C : x₁ ∈ C <;>
          by_cases hx0D : x₀ ∈ D <;> by_cases hx1D : x₁ ∈ D <;>
          first
          | exact absurd (hCD hx0C) hx0D
          | exact absurd (hCD hx1C) hx1D
          | (simp only [hx0C, hx1C, hx0D, hx1D, and_self, and_true, and_false,
              ↓reduceIte]; linarith) }
  have hx01 : σ₁.symm x₀ = i₀ := Equiv.symm_apply_apply σ₁ i₀
  have hx11 : σ₁.symm x₁ = i₁ := Equiv.symm_apply_apply σ₁ i₁
  have hx02 : σ₂.symm x₀ = i₁ := by
    change σ₁.symm ((Equiv.swap x₀ x₁).symm x₀) = i₁
    rw [Equiv.symm_swap, Equiv.swap_apply_left, hx11]
  have hx12 : σ₂.symm x₁ = i₀ := by
    change σ₁.symm ((Equiv.swap x₀ x₁).symm x₁) = i₀
    rw [Equiv.symm_swap, Equiv.swap_apply_right, hx01]
  have hν1 : ∀ k : ℕ, ν (suffixSet σ₁ k) = if k ≤ n - 2 then b₁ + b₂ else 0 := by
    intro k
    have hm0 : x₀ ∈ suffixSet σ₁ k ↔ k ≤ n - 2 := by rw [mem_suffixSet_iff, hx01]
    have hm1 : x₁ ∈ suffixSet σ₁ k ↔ k ≤ n - 1 := by rw [mem_suffixSet_iff, hx11]
    change (if x₀ ∈ suffixSet σ₁ k ∧ x₁ ∈ suffixSet σ₁ k then b₁ + b₂
      else if x₀ ∈ suffixSet σ₁ k then b₁ else 0) = if k ≤ n - 2 then b₁ + b₂ else 0
    rw [hm0, hm1]
    by_cases hk : k ≤ n - 2
    · have hk1 : k ≤ n - 1 := by omega
      simp [hk, hk1]
    · simp [hk]
  have hν2 : ∀ k : ℕ,
      ν (suffixSet σ₂ k) = if k ≤ n - 2 then b₁ + b₂ else if k ≤ n - 1 then b₁ else 0 := by
    intro k
    have hm0 : x₀ ∈ suffixSet σ₂ k ↔ k ≤ n - 1 := by rw [mem_suffixSet_iff, hx02]
    have hm1 : x₁ ∈ suffixSet σ₂ k ↔ k ≤ n - 2 := by rw [mem_suffixSet_iff, hx12]
    change (if x₀ ∈ suffixSet σ₂ k ∧ x₁ ∈ suffixSet σ₂ k then b₁ + b₂
      else if x₀ ∈ suffixSet σ₂ k then b₁ else 0) =
        if k ≤ n - 2 then b₁ + b₂ else if k ≤ n - 1 then b₁ else 0
    rw [hm0, hm1]
    by_cases hk : k ≤ n - 2
    · have hk1 : k ≤ n - 1 := by omega
      simp [hk, hk1]
    · by_cases hk1 : k ≤ n - 1 <;> simp [hk, hk1]
  let f : NonnegBddMeasFun X := NonnegBddMeasFun.const a ha
  have hσ₁ : IsSortingEquiv f σ₁ := fun _ _ _ ↦ le_rfl
  have hσ₂ : IsSortingEquiv f σ₂ := fun _ _ _ ↦ le_rfl
  have heq := hperm ν f hσ₁ hσ₂
  have hn2 : n = (n - 2) + 1 + 1 := by omega
  have hsum1 : fCCircPerm op ν ν f σ₁ = op a (b₁ + b₂) := by
    rw [fCCircPerm_def, ← Equiv.sum_comp (finCongr hn2.symm), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hhead : (∑ i : Fin (n - 2),
        op (f (σ₁ (finCongr hn2.symm i.castSucc.castSucc)))
          (ν (suffixSet σ₁ (finCongr hn2.symm i.castSucc.castSucc).1) -
            ν (suffixSet σ₁ ((finCongr hn2.symm i.castSucc.castSucc).1 + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi1 : (finCongr hn2.symm i.castSucc.castSucc).1 ≤ n - 2 := by
        change i.1 ≤ n - 2; omega
      have hi2 : (finCongr hn2.symm i.castSucc.castSucc).1 + 1 ≤ n - 2 := by
        change i.1 + 1 ≤ n - 2; omega
      simp only [f, NonnegBddMeasFun.const_apply, hν1, hi1, hi2, ↓reduceIte, sub_self, hop0 ha]
    have hmid :
        op (f (σ₁ (finCongr hn2.symm (Fin.last (n - 2)).castSucc)))
          (ν (suffixSet σ₁ (finCongr hn2.symm (Fin.last (n - 2)).castSucc).1) -
            ν (suffixSet σ₁ ((finCongr hn2.symm (Fin.last (n - 2)).castSucc).1 + 1))) =
          op a (b₁ + b₂) := by
      have hm1 : (finCongr hn2.symm (Fin.last (n - 2)).castSucc).1 = n - 2 := rfl
      have hm2 : ¬ (n - 2 + 1 ≤ n - 2) := by omega
      simp only [f, NonnegBddMeasFun.const_apply, hν1, hm1, le_rfl, hm2, ↓reduceIte, sub_zero]
    have htail :
        op (f (σ₁ (finCongr hn2.symm (Fin.last ((n - 2) + 1)))))
          (ν (suffixSet σ₁ (finCongr hn2.symm (Fin.last ((n - 2) + 1))).1) -
            ν (suffixSet σ₁ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 + 1))) = 0 := by
      have ht1 : ¬ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 ≤ n - 2) := by
        change ¬ ((n - 2) + 1 ≤ n - 2); omega
      have ht2 : ¬ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 + 1 ≤ n - 2) := by
        change ¬ ((n - 2) + 1 + 1 ≤ n - 2); omega
      simp only [f, NonnegBddMeasFun.const_apply, hν1, ht1, ht2, ↓reduceIte, sub_self, hop0 ha]
    rw [hhead, hmid, htail, zero_add, add_zero]
  have hsum2 : fCCircPerm op ν ν f σ₂ = op a b₂ + op a b₁ := by
    rw [fCCircPerm_def, ← Equiv.sum_comp (finCongr hn2.symm), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hhead : (∑ i : Fin (n - 2),
        op (f (σ₂ (finCongr hn2.symm i.castSucc.castSucc)))
          (ν (suffixSet σ₂ (finCongr hn2.symm i.castSucc.castSucc).1) -
            ν (suffixSet σ₂ ((finCongr hn2.symm i.castSucc.castSucc).1 + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi1 : (finCongr hn2.symm i.castSucc.castSucc).1 ≤ n - 2 := by
        change i.1 ≤ n - 2; omega
      have hi2 : (finCongr hn2.symm i.castSucc.castSucc).1 + 1 ≤ n - 2 := by
        change i.1 + 1 ≤ n - 2; omega
      simp only [f, NonnegBddMeasFun.const_apply, hν2, hi1, hi2, ↓reduceIte, sub_self, hop0 ha]
    have hmid :
        op (f (σ₂ (finCongr hn2.symm (Fin.last (n - 2)).castSucc)))
          (ν (suffixSet σ₂ (finCongr hn2.symm (Fin.last (n - 2)).castSucc).1) -
            ν (suffixSet σ₂ ((finCongr hn2.symm (Fin.last (n - 2)).castSucc).1 + 1))) =
          op a b₂ := by
      have hm1 : (finCongr hn2.symm (Fin.last (n - 2)).castSucc).1 = n - 2 := rfl
      have hm2 : ¬ (n - 2 + 1 ≤ n - 2) := by omega
      have hm3 : n - 2 + 1 ≤ n - 1 := by omega
      simp only [f, NonnegBddMeasFun.const_apply, hν2, hm1, le_rfl, hm2, hm3, ↓reduceIte,
        add_sub_cancel_left]
    have htail :
        op (f (σ₂ (finCongr hn2.symm (Fin.last ((n - 2) + 1)))))
          (ν (suffixSet σ₂ (finCongr hn2.symm (Fin.last ((n - 2) + 1))).1) -
            ν (suffixSet σ₂ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 + 1))) =
          op a b₁ := by
      have ht1 : ¬ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 ≤ n - 2) := by
        change ¬ ((n - 2) + 1 ≤ n - 2); omega
      have ht2 : (finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 ≤ n - 1 := by
        change (n - 2) + 1 ≤ n - 1; omega
      have ht3 : ¬ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 + 1 ≤ n - 2) := by
        change ¬ ((n - 2) + 1 + 1 ≤ n - 2); omega
      have ht4 : ¬ ((finCongr hn2.symm (Fin.last ((n - 2) + 1))).1 + 1 ≤ n - 1) := by
        change ¬ ((n - 2) + 1 + 1 ≤ n - 1); omega
      simp only [f, NonnegBddMeasFun.const_apply, hν2, ht1, ht2, ht3, ht4, ↓reduceIte, sub_zero]
    rw [hhead, hmid, htail, zero_add]
  rw [hsum1, hsum2] at heq
  rw [heq, add_comm]

end Helpers

/-! ### Reverse difference-based operator $\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$
and duality -/

section ReverseOp

/-- Permutation-indexed reverse difference-based Choquet-like sum
$\sum_{i=0}^{n-1} f(\sigma(i)) \circ (\mu(C_{(i+1)}) - \widehat{\mu}(C_{(i)}))$. -/
noncomputable def fRCCircPerm {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    op (f (σ i)) (μ (prefixSet σ (i.1 + 1)) - μhat (prefixSet σ i.1))

/-- Definitional unfolding of `fRCCircPerm`. -/
theorem fRCCircPerm_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    fRCCircPerm op μ μhat f σ =
      ∑ i : Fin (Fintype.card X),
        op (f (σ i)) (μ (prefixSet σ (i.1 + 1)) - μhat (prefixSet σ i.1)) := by
  rfl

/-- The reverse difference-based Choquet-like operator
$\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}(f)$ evaluated via `sortingEquiv f`. -/
noncomputable def fRCCirc {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  fRCCircPerm op μ μhat f (sortingEquiv f)

/-- Definitional unfolding of `fRCCirc`. -/
theorem fRCCirc_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fRCCirc op μ μhat f = fRCCircPerm op μ μhat f (sortingEquiv f) := by
  rfl

/-- The conjugate (dual) monotone measure $\overline{\mu}(D) = \mu(X) - \mu(D^c)$. -/
def dualMonotoneMeasure {X : Type*} [MeasurableSpace X] (μ : MonotoneMeasure X) :
    MonotoneMeasure X where
  toFun D := μ Set.univ - μ Dᶜ
  map_empty' := by simp
  nonneg' D hD := sub_nonneg.mpr (μ.mono hD.compl MeasurableSet.univ (Set.subset_univ _))
  mono' C D hC hD hCD :=
    sub_le_sub_left (μ.mono hD.compl hC.compl (Set.compl_subset_compl.mpr hCD)) _

/-- Evaluation of `dualMonotoneMeasure`. -/
@[simp, grind =]
theorem dualMonotoneMeasure_apply {X : Type*} [MeasurableSpace X] (μ : MonotoneMeasure X)
    (D : Set X) : dualMonotoneMeasure μ D = μ Set.univ - μ Dᶜ := by
  rfl

/-- Double dual of a monotone measure equals the original measure. -/
@[simp]
theorem dualMonotoneMeasure_involutive {X : Type*} [MeasurableSpace X] (μ : MonotoneMeasure X) :
    dualMonotoneMeasure (dualMonotoneMeasure μ) = μ := by
  ext D; simp

/-- The conjugate of a symmetric monotone measure on a finite space is symmetric. -/
theorem isSymmetric_dualMonotoneMeasure {X : Type*} [Finite X] [MeasurableSpace X]
    {μ : MonotoneMeasure X} (hμ : μ.IsSymmetric) : (dualMonotoneMeasure μ).IsSymmetric := by
  intro C D hCD
  simp only [dualMonotoneMeasure_apply]
  congr 1
  exact MonotoneMeasure.isSymmetric_iff.mp hμ (by rw [Set.ncard_compl, Set.ncard_compl, hCD])

/-- When $\widehat{\mu} \le \mu$ on measurable sets and $\mu(X) = \widehat{\mu}(X)$, the
conjugate measures satisfy $\overline{\mu} \le \overline{\widehat{\mu}}$ on measurable sets. -/
theorem leOnMeas_dualMonotoneMeasure {X : Type*} [MeasurableSpace X]
    {μ μhat : MonotoneMeasure X} (hle : μhat.LeOnMeas μ) (huniv : μ Set.univ = μhat Set.univ) :
    (dualMonotoneMeasure μ).LeOnMeas (dualMonotoneMeasure μhat) := fun D hD ↦ by
  simp only [dualMonotoneMeasure_apply, huniv]
  exact sub_le_sub_left (hle hD.compl) _

/-- Duality identity relating `fRCCircPerm` and `fCCircPerm` via `dualMonotoneMeasure` when
$\mu(X) = \widehat{\mu}(X)$. -/
theorem fRCCircPerm_eq_fCCircPerm_dual {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) {μ μhat : MonotoneMeasure X} (huniv : μ Set.univ = μhat Set.univ)
    (f : NonnegBddMeasFun X) (σ : Fin (Fintype.card X) ≃ X) :
    fRCCircPerm op μ μhat f σ =
      fCCircPerm op (dualMonotoneMeasure μhat) (dualMonotoneMeasure μ) f σ := by
  rw [fRCCircPerm_def, fCCircPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dualMonotoneMeasure_apply, compl_suffixSet, huniv]; ring_nf

/-- Duality identity relating `fRCCirc` and `fCCirc` via `dualMonotoneMeasure` when
$\mu(X) = \widehat{\mu}(X)$. -/
theorem fRCCirc_eq_fCCirc_dual {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) {μ μhat : MonotoneMeasure X} (huniv : μ Set.univ = μhat Set.univ)
    (f : NonnegBddMeasFun X) :
    fRCCirc op μ μhat f =
      fCCirc op (dualMonotoneMeasure μhat) (dualMonotoneMeasure μ) f := by
  rw [fRCCirc_def, fCCirc_def]
  exact fRCCircPerm_eq_fCCircPerm_dual op huniv f (sortingEquiv f)

/-- When `f` is injective, `fRCCircPerm` is independent of the choice of sorting bijection. -/
theorem fRCCircPerm_eq_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fRCCircPerm op μ μhat f σ₁ = fRCCircPerm op μ μhat f σ₂ := by
  rw [isSortingEquiv_unique_of_injective hf h₁ h₂]

/-- When `f` is strictly increasing on a linearly ordered finite space, `fRCCircPerm` is
independent of the choice of sorting bijection. -/
theorem fRCCircPerm_eq_of_strictMono {X : Type*} [Fintype X] [LinearOrder X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictMono f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fRCCircPerm op μ μhat f σ₁ = fRCCircPerm op μ μhat f σ₂ :=
  fRCCircPerm_eq_of_injective op μ μhat hf.injective h₁ h₂

/-- When `f` is strictly decreasing on a linearly ordered finite space, `fRCCircPerm` is
independent of the choice of sorting bijection. -/
theorem fRCCircPerm_eq_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictAnti f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fRCCircPerm op μ μhat f σ₁ = fRCCircPerm op μ μhat f σ₂ :=
  fRCCircPerm_eq_of_injective op μ μhat hf.injective h₁ h₂

/-- Whenever $\mu$ and $\widehat{\mu}$ are symmetric monotone measures, `fRCCircPerm` does not
depend on the choice of sorting bijection for `f`. -/
theorem fRCCircPerm_eq_of_isSymmetric {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) {μ μhat : MonotoneMeasure X}
    (hμ : μ.IsSymmetric) (hμhat : μhat.IsSymmetric)
    {f : NonnegBddMeasFun X} {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fRCCircPerm op μ μhat f σ₁ = fRCCircPerm op μ μhat f σ₂ := by
  rw [fRCCircPerm_def, fRCCircPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc1 : (prefixSet σ₁ (i.1 + 1)).ncard = (prefixSet σ₂ (i.1 + 1)).ncard := by
    rw [ncard_prefixSet σ₁ (Nat.succ_le_of_lt i.2), ncard_prefixSet σ₂ (Nat.succ_le_of_lt i.2)]
  have hc2 : (prefixSet σ₁ i.1).ncard = (prefixSet σ₂ i.1).ncard := by
    rw [ncard_prefixSet σ₁ i.2.le, ncard_prefixSet σ₂ i.2.le]
  rw [apply_eq_of_isSortingEquiv h₁ h₂ i,
    MonotoneMeasure.isSymmetric_iff.mp hμ hc1,
    MonotoneMeasure.isSymmetric_iff.mp hμhat hc2]

/-- In the diagonal case $\widehat{\mu} = \mu$, if $a \circ b = g(a) b$ on $[0, \infty)^2$, then
`fRCCircPerm op μ μ f` is independent of the choice of sorting bijection for `f`. -/
theorem fRCCircPerm_diag_eq_of_mul_right {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {op : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hop : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → op a b = g a * b)
    (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X} (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fRCCircPerm op μ μ f σ₁ = fRCCircPerm op μ μ f σ₂ := by
  rw [fRCCircPerm_eq_fCCircPerm_dual op rfl f σ₁, fRCCircPerm_eq_fCCircPerm_dual op rfl f σ₂]
  exact fCCircPerm_diag_eq_of_mul_right hop (dualMonotoneMeasure μ) h₁ h₂

/-- Off-diagonal counterexample on `Fin 2`: even for the product $a \circ b = a b$
($g = \mathrm{id}$) and $\widehat{\mu} \le \mu$ with $\mu(X) = \widehat{\mu}(X)$, `fRCCircPerm`
can depend on the choice of sorting bijection. -/
theorem ex_line656_fRCCircPerm_ne :
    ∃ (μ μhat : MonotoneMeasure (Fin 2)) (f : NonnegBddMeasFun (Fin 2))
      (σ₁ σ₂ : Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      μhat.LeOnMeas μ ∧ μ Set.univ = μhat Set.univ ∧
        IsSortingEquiv f σ₁ ∧ IsSortingEquiv f σ₂ ∧
        fRCCircPerm (· * ·) μ μhat f σ₁ ≠ fRCCircPerm (· * ·) μ μhat f σ₂ := by
  obtain ⟨ν, νhat, f, σ₁, σ₂, hle, huniv, h₁, h₂, hne⟩ := ex_line482_fCCircPerm_ne
  have hdu_univ : (dualMonotoneMeasure νhat) Set.univ = (dualMonotoneMeasure ν) Set.univ := by
    simp [huniv]
  refine ⟨dualMonotoneMeasure νhat, dualMonotoneMeasure ν, f, σ₁, σ₂,
    leOnMeas_dualMonotoneMeasure hle huniv, hdu_univ, h₁, h₂, ?_⟩
  rw [fRCCircPerm_eq_fCCircPerm_dual _ hdu_univ f σ₁,
    fRCCircPerm_eq_fCCircPerm_dual _ hdu_univ f σ₂,
    dualMonotoneMeasure_involutive, dualMonotoneMeasure_involutive]
  exact hne

/-- Duality-induced coincidence characterization for `fRCCirc`: on a finite discrete space with
$|X| \ge 2$ and a nonnegative nondecreasing binary operation $\circ : [0, \infty)^2 \to
[0, \infty)$, `csChainPlusOp op (dualMonotoneMeasure μhat) (dualMonotoneMeasure μ) f` coincides
with `fRCCirc op μ μhat f` for all $f \in \mathbf{F}$ and all symmetric monotone measures
$\mu, \widehat{\mu} \in \mathbf{M}$ with $\widehat{\mu} \le \mu$ and $\mu(X) = \widehat{\mu}(X)$
if and only if $z \mapsto a \circ z$ is subadditive on $[0, \infty)$ for every $a \ge 0$. -/
theorem csChainPlusOp_dual_eq_fRCCirc_iff {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    (hop_nonneg : ∀ ⦃x z : ℝ⦄, 0 ≤ x → 0 ≤ z → 0 ≤ op x z)
    (hop_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄,
      0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → op x₁ z₁ ≤ op x₂ z₂) :
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    (∀ (f : NonnegBddMeasFun X) (μ μhat : MonotoneMeasure X),
        μ.IsSymmetric → μhat.IsSymmetric → μhat.LeOnMeas μ → μ Set.univ = μhat Set.univ →
        csChainPlusOp op (dualMonotoneMeasure μhat) (dualMonotoneMeasure μ) f =
          fRCCirc op μ μhat f) ↔
      ∀ ⦃a y z : ℝ⦄, 0 ≤ a → 0 ≤ y → 0 ≤ z → op a (y + z) ≤ op a y + op a z := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hcoinc a y z ha hy hz
    let v : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then z else y + z
    have hv_mono : Monotone v := fun j k hjk ↦ by
      dsimp only [v]; split_ifs <;> first | exact le_rfl | linarith | omega
    let ν : MonotoneMeasure X := symmCardMeas v (by simp [v]) hv_mono
    have hν_symm : ν.IsSymmetric := isSymmetric_symmCardMeas v (by simp [v]) hv_mono
    let μ := dualMonotoneMeasure ν
    have hμ_symm : μ.IsSymmetric := isSymmetric_dualMonotoneMeasure hν_symm
    have heq := hcoinc
      (NonnegBddMeasFun.ofFinite
        (fun x ↦ if ((Fintype.equivFin X) x).1 < Fintype.card X - 2 then 0 else a)
        (fun x ↦ by split_ifs <;> linarith))
      μ μ hμ_symm hμ_symm (MonotoneMeasure.leOnMeas_refl μ) rfl
    rw [fRCCirc_eq_fCCirc_dual op rfl, dualMonotoneMeasure_involutive] at heq
    exact subadd_of_tail_coinc hcard ha hy hz v (by simp [v]) (by simp [v]) (by simp [v]) hv_mono
      heq
  · intro hsubadd f μ μhat hμ hμhat hle huniv
    rw [fRCCirc_eq_fCCirc_dual op huniv f]
    exact (csChainPlusOp_eq_fCCirc_iff hcard hop_nonneg hop_mono).mpr hsubadd f
      (dualMonotoneMeasure μhat) (dualMonotoneMeasure μ)
      (isSymmetric_dualMonotoneMeasure hμhat) (isSymmetric_dualMonotoneMeasure hμ)
      (leOnMeas_dualMonotoneMeasure hle huniv)

/-- Characterization of permutation invariance for the diagonal difference-based operator
`fCCircPerm op μ μ f`: on a finite discrete space with $|X| \ge 2$, for any binary operation
$\circ : [0, \infty)^2 \to [0, \infty)$ satisfying $a \circ 0 = 0$ for all $a \ge 0$,
`fCCircPerm op μ μ f` is independent of the choice of sorting bijection for all $\mu \in
\mathbf{M}$ and $f \in \mathbf{F}$ if and only if there exists $g : [0, \infty) \to [0, \infty)$
such that $a \circ b = g(a) b$ for all $a, b \ge 0$. -/
theorem fCCircPerm_diag_eq_iff_of_zero_right {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop0 : ∀ ⦃a : ℝ⦄, 0 ≤ a → op a 0 = 0) :
    (∀ (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X},
        IsSortingEquiv f σ₁ → IsSortingEquiv f σ₂ →
        fCCircPerm op μ μ f σ₁ = fCCircPerm op μ μ f σ₂) ↔
      ∃ g : ℝ → ℝ, (∀ ⦃a : ℝ⦄, 0 ≤ a → 0 ≤ g a) ∧
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → op a b = g a * b := by
  constructor
  · intro hperm
    refine ⟨fun a ↦ op a 1, fun a ha ↦ hop_nonneg ha zero_le_one, fun a b ha hb ↦ ?_⟩
    exact cauchy_nonneg_eq_mul_one (hop0 ha) (fun x hx ↦ hop_nonneg ha hx)
      (fun x y hx hy ↦ add_right_of_fCCircPerm_diag_eq hcard hop0 hperm ha hx hy) hb
  · rintro ⟨g, _, hop⟩ μ f σ₁ σ₂ h₁ h₂
    exact fCCircPerm_diag_eq_of_mul_right hop μ h₁ h₂

/-- Characterization of permutation invariance for the diagonal reverse difference-based operator
`fRCCircPerm op μ μ f`: on a finite discrete space with $|X| \ge 2$, for any binary operation
$\circ : [0, \infty)^2 \to [0, \infty)$ satisfying $a \circ 0 = 0$ for all $a \ge 0$,
`fRCCircPerm op μ μ f` is independent of the choice of sorting bijection for all $\mu \in
\mathbf{M}$ and $f \in \mathbf{F}$ if and only if there exists $g : [0, \infty) \to [0, \infty)$
such that $a \circ b = g(a) b$ for all $a, b \ge 0$. -/
theorem fRCCircPerm_diag_eq_iff_of_zero_right {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop0 : ∀ ⦃a : ℝ⦄, 0 ≤ a → op a 0 = 0) :
    (∀ (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X},
        IsSortingEquiv f σ₁ → IsSortingEquiv f σ₂ →
        fRCCircPerm op μ μ f σ₁ = fRCCircPerm op μ μ f σ₂) ↔
      ∃ g : ℝ → ℝ, (∀ ⦃a : ℝ⦄, 0 ≤ a → 0 ≤ g a) ∧
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → op a b = g a * b := by
  have hequiv :
      (∀ (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X},
          IsSortingEquiv f σ₁ → IsSortingEquiv f σ₂ →
          fRCCircPerm op μ μ f σ₁ = fRCCircPerm op μ μ f σ₂) ↔
        (∀ (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X},
          IsSortingEquiv f σ₁ → IsSortingEquiv f σ₂ →
          fCCircPerm op μ μ f σ₁ = fCCircPerm op μ μ f σ₂) := by
    constructor
    · intro hR μ f σ₁ σ₂ h₁ h₂
      have h := hR (dualMonotoneMeasure μ) f h₁ h₂
      rwa [fRCCircPerm_eq_fCCircPerm_dual op rfl f σ₁,
        fRCCircPerm_eq_fCCircPerm_dual op rfl f σ₂,
        dualMonotoneMeasure_involutive] at h
    · intro hC μ f σ₁ σ₂ h₁ h₂
      rw [fRCCircPerm_eq_fCCircPerm_dual op rfl f σ₁,
        fRCCircPerm_eq_fCCircPerm_dual op rfl f σ₂]
      exact hC (dualMonotoneMeasure μ) f h₁ h₂
  exact hequiv.trans (fCCircPerm_diag_eq_iff_of_zero_right hcard hop_nonneg hop0)

end ReverseOp

end Papers.arxiv_2102_00064
