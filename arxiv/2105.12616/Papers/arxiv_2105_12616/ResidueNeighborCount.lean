module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.DegreeFormulas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residue Neighbor Counting and Degree Monotonicity

This module proves the combinatorial neighbor count `natCard_approx_not_perp` for
non-perpendicular hyperplane neighbors (`\approx \setminus \perp`) in finite polar spaces via
residue geometry (Section 3.2), the point-degree identity `chiFormula_zero_eq_delta_sub_one`,
strict monotonicity of the degree sequences `lambdaFormula` ($\lambda_i$), `xiFormula` ($\xi_i$,
Proposition `xi 2`), `nuFormula` ($\nu_i$), and `muFormula` ($\mu_i$, Section 4), and the bridge
inequality `chiFormula_sub_two_lt_kappaFormula` from Antonio Pasini, *"Computations regarding
certain graphs associated to finite polar spaces"*, `arXiv:2105.12616v1`.
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace PolarSpace.SingularSubspace Configuration

section ResidueNeighborCount

private lemma natCard_option {α : Type*} [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit α), Nat.card_sum (α := α) (β := Unit),
    Nat.card_unique (α := Unit)]

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    {d : ℕ} (h : ∀ a, Nat.card (β a) = d) :
    Nat.card (Sigma β) = d * Nat.card α := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun a _ ↦ h a), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private def subtypeNeEquivOption {α : Type*} (P : α → Prop) (a : α) (ha : P a)
    [DecidablePred (· = a)] : Option {x : α // P x ∧ x ≠ a} ≃ {x : α // P x} where
  toFun | none => ⟨a, ha⟩ | some x => ⟨x.1, x.2.1⟩
  invFun x := if hx : x.1 = a then none else some ⟨x.1, x.2, hx⟩
  left_inv | none => by simp | some x => by simp [x.2.2]
  right_inv x := by by_cases hx : x.1 = a <;> simp [hx, Subtype.ext_iff]

private lemma natCard_subtype_erase {α : Type*} (P : α → Prop) (a : α) (ha : P a)
    [Finite {x : α // P x}] {k : ℕ} (hk : Nat.card {x : α // P x} = k + 1) :
    Nat.card {x : α // P x ∧ x ≠ a} = k := by
  classical
  have _ : Finite {x : α // P x ∧ x ≠ a} :=
    Finite.of_injective (fun x : {x : α // P x ∧ x ≠ a} ↦ (⟨x.1, x.2.1⟩ : {x : α // P x}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {x : α // P x} ↦ z.1) h))
  have hcard := Nat.card_congr (subtypeNeEquivOption P a ha)
  rw [natCard_option, hk] at hcard
  omega

private lemma isPerp_iff_collinear_residue {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {K : SingularSubspace P L} (hKn : K.rank + 2 ≤ n)
    (X Y : ResiduePoint K) :
    X.val.IsPerp Y.val ↔ Collinear (ResidueLine K) X Y := by
  have := isPolarSpace_residue K hKn
  constructor
  · intro hperp
    by_cases hXY : X = Y
    · subst hXY
      exact IsPolarSpace.collinear_refl X
    · have hlt : X.val ⊓ Y.val < X.val := lt_of_le_of_ne inf_le_left fun h ↦
        hXY (ResiduePoint.ext (eq_of_le_of_rank_eq (h ▸ inf_le_right)
          (by rw [X.rank_val, Y.rank_val])))
      have hinf : X.val ⊓ Y.val = K := by
        by_contra hne
        exact X.covBy.2 (lt_of_le_of_ne (le_inf X.le Y.le) (Ne.symm hne)) hlt
      have hgr := rank_supOfIsPerp_add_rank_inf_eq hperp
      rw [hinf, X.rank_val, Y.rank_val] at hgr
      let Z : ResidueLine K :=
        ⟨supOfIsPerp hperp, X.le.trans (le_supOfIsPerp_left hperp), by omega⟩
      exact collinear_iff.mpr ⟨Z, le_supOfIsPerp_left hperp, le_supOfIsPerp_right hperp⟩
  · intro hcol
    obtain ⟨Z, hXZ, hYZ⟩ := collinear_iff.mp hcol
    exact Z.val.self_isPerp.mono hXZ hYZ

private lemma inf_eq_of_le_rank_subspace {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {i : ℕ} {I I' : RankSubspace P L i}
    {K : SingularSubspace P L} (hKI : K ≤ I.1) (hKr : K.rank = i) (hKI' : K ≤ I'.1)
    (hne : I'.1 ≠ I.1) :
    I.1 ⊓ I'.1 = K := by
  have hcov : K ⋖ I.1 := covBy_iff_le_and_rank_succ.mpr ⟨hKI, by rw [hKr, I.2]⟩
  have hlt : I.1 ⊓ I'.1 < I.1 := lt_of_le_of_ne inf_le_left fun h ↦
    hne (eq_of_le_of_rank_eq (h ▸ inf_le_right) (by rw [I.2, I'.2])).symm
  by_contra hneK
  exact hcov.2 (lt_of_le_of_ne (le_inf hKI hKI') (Ne.symm hneK)) hlt

/-- Number of non-perpendicular hyperplane-neighbors of an `i`-subspace `I` (`\approx \setminus
\perp`): `lambdaFormula n s t i = s ^ (2 * (n - 1 - i)) * t * qBinom s (i + 1) 1` (Section 3.2).
-/
theorem natCard_approx_not_perp {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n) (I : RankSubspace P L i) :
    Nat.card { I' : RankSubspace P L i //
        (approxGraph P L i).Adj I I' ∧ ¬ (perpGraph P L i).Adj I I' } =
      lambdaFormula n s t i := by
  let H := { K : SingularSubspace P L // K ≤ I.1 ∧ K.rank = i }
  let Fib (K : H) := { I' : RankSubspace P L i // K.1 ≤ I'.1 ∧ ¬ I.1.IsPerp I'.1 }
  have := finite_singularSubspace (P := P) (L := L)
  have _ : Finite H := Subtype.finite
  have _ : ∀ K : H, Finite (Fib K) := fun _ ↦
    Finite.of_injective (fun x ↦ x.1.1) fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let eSig :
      { I' : RankSubspace P L i //
          (approxGraph P L i).Adj I I' ∧ ¬ (perpGraph P L i).Adj I I' } ≃
        Sigma Fib :=
    { toFun := fun ⟨I', hadj, hnperp⟩ ↦
        have hadj' := approxGraph_adj_iff.mp hadj
        ⟨⟨I.1 ⊓ I'.1, inf_le_left, hadj'.2⟩, I', inf_le_right,
          fun hp ↦ hnperp (perpGraph_adj_iff.mpr ⟨hadj'.1, hp⟩)⟩
      invFun := fun ⟨K, I', hKI', hnperp⟩ ↦
        have hne : I'.1 ≠ I.1 := fun h ↦ hnperp (h ▸ self_isPerp I.1)
        have hI : I ≠ I' := fun h ↦ hne (congrArg Subtype.val h).symm
        have hinf : I.1 ⊓ I'.1 = K.1 := inf_eq_of_le_rank_subspace K.2.1 K.2.2 hKI' hne
        ⟨I', approxGraph_adj_iff.mpr ⟨hI, by rw [hinf, K.2.2]⟩,
          fun hp ↦ hnperp (perpGraph_adj_iff.mp hp).2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨K, hKI, hKr⟩, I', hKI', hnperp⟩ ↦ by
        have hne : I'.1 ≠ I.1 := fun h ↦ hnperp (h ▸ self_isPerp I.1)
        have hinf : I.1 ⊓ I'.1 = K := inf_eq_of_le_rank_subspace hKI hKr hKI' hne
        exact Sigma.ext (Subtype.ext hinf) (by cases hinf; rfl) }
  have hfib : ∀ K : H, Nat.card (Fib K) = s ^ (2 * (n - 1 - i)) * t := by
    intro K
    by_cases hlt : i + 1 < n
    · have hKn : K.1.rank + 2 ≤ n := by rw [K.2.2]; omega
      have := isPolarSpace_residue K.1 hKn
      have := isFinitePolarSpace_residue K.1 hKn
      let I_res : ResiduePoint K.1 :=
        ⟨I.1, covBy_iff_le_and_rank_succ.mpr ⟨K.2.1, by rw [K.2.2, I.2]⟩⟩
      let eRes : Fib K ≃ { Y : ResiduePoint K.1 // ¬ Collinear (ResidueLine K.1) I_res Y } :=
        { toFun := fun ⟨I', hKI', hnperp⟩ ↦
            let Y : ResiduePoint K.1 :=
              ⟨I'.1, covBy_iff_le_and_rank_succ.mpr ⟨hKI', by rw [K.2.2, I'.2]⟩⟩
            ⟨Y, fun hcol ↦ hnperp ((isPerp_iff_collinear_residue hKn I_res Y).mpr hcol)⟩
          invFun := fun ⟨Y, hncol⟩ ↦
            ⟨⟨Y.val, by rw [Y.rank_val, K.2.2]⟩, Y.le,
              fun hp ↦ hncol ((isPerp_iff_collinear_residue hKn I_res Y).mp hp)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Nat.card_congr eRes,
        natCard_not_collinear (P := ResiduePoint K.1) (L := ResidueLine K.1),
        K.2.2, show 2 * (n - i) - 2 = 2 * (n - 1 - i) by omega]
    · have hi_eq : i + 1 = n := by omega
      have hbot : perpGraph P L i = ⊥ := perpGraph_rank_sub_one_eq_bot hi_eq
      let eMax : Fib K ≃ { M : SingularSubspace P L // (K.1 ≤ M ∧ IsMax M) ∧ M ≠ I.1 } :=
        { toFun := fun ⟨I', hKI', hnperp⟩ ↦
            ⟨I'.1, ⟨hKI', isMax_iff_rank_eq.mpr (by rw [I'.2, hi_eq])⟩,
              fun h ↦ hnperp (h ▸ self_isPerp I.1)⟩
          invFun := fun ⟨M, ⟨hKM, hMmax⟩, hne⟩ ↦
            ⟨⟨M, by rw [isMax_iff_rank_eq.mp hMmax, hi_eq]⟩, hKM, fun hp ↦ by
              have hI : I ≠ ⟨M, by rw [isMax_iff_rank_eq.mp hMmax, hi_eq]⟩ :=
                fun h ↦ hne (congrArg Subtype.val h).symm
              have hadj : (perpGraph P L i).Adj I ⟨M, _⟩ := perpGraph_adj_iff.mpr ⟨hI, hp⟩
              rw [hbot] at hadj
              exact hadj⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcardM : Nat.card { M : SingularSubspace P L // K.1 ≤ M ∧ IsMax M } = t + 1 :=
        hFPS.submax_max_card K.1 (by rw [K.2.2, hi_eq])
      have _ : Finite { M : SingularSubspace P L // K.1 ≤ M ∧ IsMax M } := Subtype.finite
      have hImax : K.1 ≤ I.1 ∧ IsMax I.1 :=
        ⟨K.2.1, isMax_iff_rank_eq.mpr (by rw [I.2, hi_eq])⟩
      rw [Nat.card_congr eMax,
        natCard_subtype_erase (fun M ↦ K.1 ≤ M ∧ IsMax M) I.1 hImax hcardM,
        show n - 1 - i = 0 by omega, mul_zero, pow_zero, one_mul]
  have hH : Nat.card H = qBinom s (i + 1) 1 := by
    rw [natCard_singularSubspace_le_rank I.1 i, I.2]
    have hsym := qBinom_symm s (by omega : 1 ≤ i + 1)
    rwa [show i + 1 - 1 = i by omega] at hsym
  rw [Nat.card_congr eSig, natCard_sigma_const hfib, hH, lambdaFormula_def]

end ResidueNeighborCount

section ArithmeticIdentities

/-- Point-degree identity: $\chi_0 = \delta_{n,s,t}(0) - 1$ (Section 3). -/
theorem chiFormula_zero_eq_delta_sub_one {n s t : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) :
    chiFormula n s t 0 = delta n s t 0 - 1 := by
  have hpos : 0 < s - 1 := by omega
  have hsn : 1 ≤ s ^ n := Nat.one_le_pow n s (by omega)
  have hsn1 : 1 ≤ s ^ (n - 1) := Nat.one_le_pow (n - 1) s (by omega)
  have hkap0 : kappaFormula n s t 0 = s * (s ^ (n - 2) * t + 1) * qBinom s (n - 1) 1 := by
    rw [kappaFormula_def, rkMin_def, show 2 * 0 + 2 - n = 0 by omega, Finset.Icc_self,
      Finset.sum_singleton, kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
    rw [show n - (2 * 0 + 2 - 0) = n - 2 by omega, show n - 1 - 0 = n - 1 by omega,
      show n - 1 = (n - 2) + 1 by omega, Nat.Ico_succ_singleton, Finset.prod_singleton]
    simp only [Nat.sub_zero, zero_add, one_pow, pow_one, qBinom_zero_right, mul_one]
    ring
  have hlam0 : lambdaFormula n s t 0 = s ^ (2 * n - 2) * t := by
    rw [lambdaFormula_def, show 2 * (n - 1 - 0) = 2 * n - 2 by omega, zero_add, qBinom_self,
      mul_one]
  apply Nat.mul_right_cancel hpos
  rw [show (delta n s t 0 - 1) * (s - 1) = delta n s t 0 * (s - 1) - (s - 1) by
    rw [Nat.sub_mul, one_mul]]
  have hdel : delta n s t 0 * (s - 1) = (s ^ (n - 1) * t + 1) * (s ^ n - 1) := by
    rw [delta_zero_eq (by omega : 1 ≤ n), mul_assoc, qBinom_one_right_mul_sub_one]
  have hsub_le : s - 1 ≤ (s ^ (n - 1) * t + 1) * (s ^ n - 1) := by
    have hs_le : s ≤ s ^ n := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (Nat.sub_le_sub_right hs_le 1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [hdel, chiFormula_def, hkap0, hlam0, add_mul, mul_assoc (s * (s ^ (n - 2) * t + 1)),
    qBinom_one_right_mul_sub_one]
  zify [hsub_le, hsn, hsn1, show 1 ≤ s by omega]
  have hs_n : (s : ℤ) ^ n = (s : ℤ) ^ (n - 1) * s := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hs_n1 : (s : ℤ) ^ (n - 1) = (s : ℤ) ^ (n - 2) * s := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hs_2n : (s : ℤ) ^ (2 * n - 2) = (s : ℤ) ^ (n - 1) * (s : ℤ) ^ (n - 1) := by
    rw [← pow_add, show n - 1 + (n - 1) = 2 * n - 2 by omega]
  rw [hs_2n]; nth_rw 1 [hs_n]; rw [hs_n1]
  ring

end ArithmeticIdentities

section DegreeMonotonicity

/-- Strict decreasing step for `lambdaFormula`: $\lambda_{i+1} < \lambda_i$ for `i + 1 < n`. -/
theorem lambdaFormula_succ_lt {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hi : i + 1 < n) :
    lambdaFormula n s t (i + 1) < lambdaFormula n s t i := by
  apply Nat.lt_of_mul_lt_mul_right (a := s - 1)
  rw [lambdaFormula_def, lambdaFormula_def, mul_assoc _ (qBinom s (i + 2) 1) (s - 1),
    qBinom_one_right_mul_sub_one, mul_assoc _ (qBinom s (i + 1) 1) (s - 1),
    qBinom_one_right_mul_sub_one]
  have hpow_eq : s ^ (2 * (n - 1 - i)) = s ^ (2 * (n - 1 - (i + 1))) * s ^ 2 := by
    rw [← pow_add, show 2 * (n - 1 - (i + 1)) + 2 = 2 * (n - 1 - i) by omega]
  rw [hpow_eq, mul_assoc (s ^ (2 * (n - 1 - (i + 1)))) (s ^ 2) t,
    mul_comm (s ^ 2) t, ← mul_assoc (s ^ (2 * (n - 1 - (i + 1)))) t (s ^ 2),
    mul_assoc (s ^ (2 * (n - 1 - (i + 1))) * t)]
  refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.mul_pos (pow_pos (by omega) _) ht)
  have h1 : 1 ≤ s ^ (i + 1) := Nat.one_le_pow _ s (by omega)
  have h2 : 1 ≤ s ^ (i + 2) := Nat.one_le_pow _ s (by omega)
  have hpow1 : s ^ (i + 3) = s ^ 2 * s ^ (i + 1) := by
    rw [← pow_add, show 2 + (i + 1) = i + 3 by omega]
  have hpow2 : s ^ (i + 3) = s * s ^ (i + 2) := by
    rw [← pow_succ', show i + 2 + 1 = i + 3 by omega]
  have hs2 : s ^ 2 ≤ s ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcmp : s ^ (i + 2) + s ^ 2 ≤ s ^ 2 * s ^ (i + 1) := by
    rw [← hpow1, hpow2]
    calc s ^ (i + 2) + s ^ 2 ≤ s ^ (i + 2) + s ^ (i + 2) := Nat.add_le_add_left hs2 _
      _ = 2 * s ^ (i + 2) := by ring
      _ ≤ s * s ^ (i + 2) := Nat.mul_le_mul_right _ hs
  have hlt1 : s ^ (i + 2) - 1 < s ^ (i + 2) := Nat.sub_lt h2 zero_lt_one
  have hlt2 : s ^ (i + 2) ≤ s ^ 2 * (s ^ (i + 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    exact Nat.le_sub_of_add_le hcmp
  exact lt_of_lt_of_le hlt1 hlt2

/-- Strict monotonicity of `lambdaFormula` for `i < j < n`. -/
theorem lambdaFormula_lt_of_lt {n s t i j : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hij : i < j)
    (hj : j < n) :
    lambdaFormula n s t j < lambdaFormula n s t i := by
  induction j, hij using Nat.le_induction with
  | base => exact lambdaFormula_succ_lt hs ht hj
  | succ k _ ih => exact lt_trans (lambdaFormula_succ_lt hs ht hj) (ih (by omega))

private lemma qBinom_succ_left_mul {s a b : ℕ} (hs : 2 ≤ s) (hb : b ≤ a) :
    qBinom s (a + 1) b * (s ^ (a + 1 - b) - 1) = qBinom s a b * (s ^ (a + 1) - 1) := by
  cases b with
  | zero => simp
  | succ b' =>
    have h1 : 1 ≤ s ^ (a - b') := Nat.one_le_pow _ s (by omega)
    have h2 : 1 ≤ s ^ (b' + 1) := Nat.one_le_pow _ s (by omega)
    have h3 : 1 ≤ s ^ (a + 1) := Nat.one_le_pow _ s (by omega)
    rw [show a + 1 - (b' + 1) = a - b' by omega, qBinom_succ_succ_dual, add_mul, mul_assoc,
      ← qBinom_mul_pow_sub_one, ← mul_assoc]
    zify [h1, h2, h3]
    have hpow : (s : ℤ) ^ (a + 1) = (s : ℤ) ^ (a - b') * (s : ℤ) ^ (b' + 1) := by
      rw [← pow_add, show a - b' + (b' + 1) = a + 1 by omega]
    rw [hpow]
    ring

/-- Strict decreasing step for `xiFormula` (Proposition `xi 2`): $\xi_{i+1} < \xi_i$ for
`(n - 2)/2 ≤ i` and `i + 2 < n`. -/
theorem xiFormula_succ_lt {n s t i : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (h1 : n ≤ 2 * i + 2) (h2 : i + 2 < n) :
    xiFormula n s t (i + 1) < xiFormula n s t i := by
  have _ := hn
  let m := n - 1 - i
  let r := 2 * i + 2 - n
  have hm : 2 ≤ m := by omega
  have hr_le : r ≤ i + 1 := by omega
  have hx1 : xiFormula n s t i =
      s ^ (m ^ 2) * (∏ u ∈ Finset.range m, (s ^ u * t + 1)) * qBinom s (i + 1) r := by
    rw [xiFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hx2 : xiFormula n s t (i + 1) =
      s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) *
        qBinom s (i + 2) (r + 2) := by
    rw [xiFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      show n - 1 - (i + 1) = m - 1 by omega, show 2 * (i + 1) + 2 - n = r + 2 by omega]
  have hden2 : 0 < s ^ (r + 1) - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a := (s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))
  have hq : qBinom s (i + 2) (r + 2) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1)) =
      qBinom s (i + 1) r * ((s ^ m - 1) * (s ^ (i + 2) - 1)) := by
    have hsym2 : qBinom s (i + 2) (r + 2) = qBinom s (i + 2) (m - 1) := by
      have h := qBinom_symm s (by omega : m - 1 ≤ i + 2)
      rwa [show i + 2 - (m - 1) = r + 2 by omega] at h
    have hsym1 : qBinom s (i + 1) r = qBinom s (i + 1) m := by
      have h := qBinom_symm s (by omega : m ≤ i + 1)
      rwa [show i + 1 - m = r by omega] at h
    have hstep1 := qBinom_succ_left_mul (a := i + 1) (b := m - 1) hs (by omega)
    rw [show i + 1 + 1 - (m - 1) = r + 2 by omega, show i + 1 + 1 = i + 2 by omega] at hstep1
    have hstep2 := qBinom_mul_pow_sub_one s (i + 1) (m - 1)
    rw [show m - 1 + 1 = m by omega, show i + 1 - (m - 1) = r + 1 by omega] at hstep2
    calc
      qBinom s (i + 2) (r + 2) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))
          = (qBinom s (i + 2) (m - 1) * (s ^ (r + 2) - 1)) * (s ^ (r + 1) - 1) := by
            rw [hsym2]; ring
      _ = (qBinom s (i + 1) (m - 1) * (s ^ (i + 2) - 1)) * (s ^ (r + 1) - 1) := by rw [hstep1]
      _ = (qBinom s (i + 1) (m - 1) * (s ^ (r + 1) - 1)) * (s ^ (i + 2) - 1) := by ring
      _ = (qBinom s (i + 1) m * (s ^ m - 1)) * (s ^ (i + 2) - 1) := by rw [← hstep2]
      _ = qBinom s (i + 1) r * ((s ^ m - 1) * (s ^ (i + 2) - 1)) := by rw [hsym1]; ring
  have hprod : (∏ u ∈ Finset.range m, (s ^ u * t + 1)) =
      (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) * (s ^ (m - 1) * t + 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, Finset.prod_range_succ]
  have hexp : (m - 1) ^ 2 + (2 * m - 1) = m ^ 2 := by
    zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]
    ring
  have hsq : s ^ (m ^ 2) = s ^ ((m - 1) ^ 2) * s ^ (2 * m - 1) := by
    rw [← pow_add, hexp]
  rw [hx2, hx1, mul_assoc (s ^ ((m - 1) ^ 2) * _), hq, hprod, hsq]
  have hcom_pos : 0 < s ^ ((m - 1) ^ 2) *
      (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) * qBinom s (i + 1) r :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _))
      (Nat.qBinom_pos s hr_le)
  have hL : s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) *
      (qBinom s (i + 1) r * ((s ^ m - 1) * (s ^ (i + 2) - 1))) =
      (s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) * qBinom s (i + 1) r) *
        ((s ^ m - 1) * (s ^ (i + 2) - 1)) := by ring
  have hR : s ^ ((m - 1) ^ 2) * s ^ (2 * m - 1) *
      ((∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) * (s ^ (m - 1) * t + 1)) *
      qBinom s (i + 1) r * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1)) =
      (s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) * qBinom s (i + 1) r) *
        (s ^ (2 * m - 1) * (s ^ (m - 1) * t + 1) *
          ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))) := by ring
  rw [hL, hR]
  refine Nat.mul_lt_mul_of_pos_left ?_ hcom_pos
  have hlhs_lt : (s ^ m - 1) * (s ^ (i + 2) - 1) < s ^ (2 * m + r + 1) := by
    have ha : s ^ m - 1 < s ^ m := Nat.sub_lt (pow_pos (by omega) _) zero_lt_one
    have hb : s ^ (i + 2) - 1 < s ^ (i + 2) := Nat.sub_lt (pow_pos (by omega) _) zero_lt_one
    calc
      (s ^ m - 1) * (s ^ (i + 2) - 1) < s ^ m * s ^ (i + 2) :=
        Nat.mul_lt_mul_of_le_of_lt ha.le hb (pow_pos (by omega) _)
      _ = s ^ (2 * m + r + 1) := by
        rw [← pow_add, show m + (i + 2) = 2 * m + r + 1 by omega]
  have hmid : s ^ (r + 2) < (s ^ (m - 1) * t + 1) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1)) := by
    have ht1 : s + 1 ≤ s ^ (m - 1) * t + 1 := by
      have hs_pow : s ≤ s ^ (m - 1) := by
        calc s = s ^ 1 := (pow_one s).symm
          _ ≤ s ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.add_le_add_right (le_trans hs_pow (Nat.le_mul_of_pos_right _ ht)) 1
    have hr1 : 1 ≤ s ^ (r + 1) - 1 := hden2
    have hsr : s ^ (r + 2) < (s + 1) * (s ^ (r + 2) - 1) := by
      have h1_le : 1 ≤ s ^ (r + 2) := Nat.one_le_pow _ s (by omega)
      have hs3 : s + 1 < s * s ^ (r + 2) := by
        have h4 : 4 * s ≤ s * s ^ (r + 2) := by
          have : 4 ≤ s ^ (r + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
              _ ≤ s ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        omega
      zify [h1_le]
      linarith
    calc
      s ^ (r + 2) < (s + 1) * (s ^ (r + 2) - 1) := hsr
      _ ≤ (s ^ (m - 1) * t + 1) * (s ^ (r + 2) - 1) := Nat.mul_le_mul_right _ ht1
      _ ≤ (s ^ (m - 1) * t + 1) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1)) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr1)
  have hpow_tot : s ^ (2 * m + r + 1) = s ^ (2 * m - 1) * s ^ (r + 2) := by
    rw [← pow_add, show 2 * m - 1 + (r + 2) = 2 * m + r + 1 by omega]
  calc
    (s ^ m - 1) * (s ^ (i + 2) - 1) < s ^ (2 * m - 1) * s ^ (r + 2) :=
      hpow_tot ▸ hlhs_lt
    _ < s ^ (2 * m - 1) *
          ((s ^ (m - 1) * t + 1) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))) :=
      Nat.mul_lt_mul_of_pos_left hmid (pow_pos (by omega) _)
    _ = s ^ (2 * m - 1) * (s ^ (m - 1) * t + 1) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1)) := by
      ring

private lemma xiFormula_lt_of_lt_aux {n s t i j : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (h1 : n ≤ 2 * i + 2) (hij : i < j) (hj2 : j + 1 < n) :
    xiFormula n s t j < xiFormula n s t i := by
  induction j, hij using Nat.le_induction with
  | base => exact xiFormula_succ_lt hn hs ht h1 hj2
  | succ k _ ih =>
    exact lt_trans (xiFormula_succ_lt hn hs ht (by omega) hj2) (ih (by omega))

/-- Strict monotonicity of `xiFormula` (Proposition `xi 2`) for `(n - 2)/2 ≤ i < j < n`. -/
theorem xiFormula_lt_of_lt {n s t i j : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (h1 : n ≤ 2 * i + 2) (hij : i < j) (hj : j < n) :
    xiFormula n s t j < xiFormula n s t i := by
  by_cases hj_top : j = n - 1
  · subst hj_top
    rw [xiFormula_top (by omega)]
    exact xiFormula_pos hs h1 (by omega)
  · exact xiFormula_lt_of_lt_aux hn hs ht h1 hij (by omega)

/-- Strict decreasing step for `nuFormula`: $\nu_{i+1} < \nu_i$ for `i + 1 < n` (Section 4). -/
theorem nuFormula_succ_lt {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hi : i + 1 < n) :
    nuFormula n s t (i + 1) < nuFormula n s t i := by
  by_cases htop : n ≤ i + 2
  · rw [nuFormula_top htop]
    exact nuFormula_pos hs hi
  · have hlt : i + 2 < n := by omega
    apply Nat.lt_of_mul_lt_mul_right (a := (s - 1) ^ 2)
    rw [nuFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      nuFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have hL : s * (s ^ (n - 2 - (i + 1)) * t + 1) *
        qBinom s (n - 1 - (i + 1)) 1 * qBinom s (i + 2) 1 * (s - 1) ^ 2 =
        s * ((s ^ (n - 3 - i) * t + 1) * (qBinom s (n - 2 - i) 1 * (s - 1)) *
          (qBinom s (i + 2) 1 * (s - 1))) := by
      rw [show n - 2 - (i + 1) = n - 3 - i by omega, show n - 1 - (i + 1) = n - 2 - i by omega]
      ring
    have hR : s * (s ^ (n - 2 - i) * t + 1) * qBinom s (n - 1 - i) 1 *
        qBinom s (i + 1) 1 * (s - 1) ^ 2 =
        s * ((s ^ (n - 2 - i) * t + 1) * (qBinom s (n - 1 - i) 1 * (s - 1)) *
          (qBinom s (i + 1) 1 * (s - 1))) := by
      ring
    rw [hL, hR, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one,
      qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
    refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
    let A := s ^ (n - 3 - i)
    let B := s ^ (i + 1)
    have hA : 1 ≤ A := Nat.one_le_pow _ s (by omega)
    have hB : s ≤ B := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB1 : 1 ≤ B := by omega
    have hsA1 : 1 ≤ s * A := by nlinarith
    have hsA2 : 1 ≤ s ^ 2 * A := by nlinarith
    have hsB1 : 1 ≤ s * B := by nlinarith
    have h1 : s ^ (n - 2 - i) = s * A := by
      rw [← pow_succ', show n - 3 - i + 1 = n - 2 - i by omega]
    have h2 : s ^ (n - 1 - i) = s ^ 2 * A := by
      rw [← pow_add, show 2 + (n - 3 - i) = n - 1 - i by omega]
    have h3 : s ^ (i + 2) = s * B := by
      rw [← pow_succ', show i + 1 + 1 = i + 2 by omega]
    rw [h1, h2, h3]
    change (A * t + 1) * (s * A - 1) * (s * B - 1) <
      (s * A * t + 1) * (s ^ 2 * A - 1) * (B - 1)
    zify [hA, hB1, hsA1, hsA2, hsB1, show 1 ≤ s by omega]
    have hs_ge2 : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hsB : (s : ℤ) * (s : ℤ) ≤ (s : ℤ) * (B : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left s hB
    have hstep1 : (1 : ℤ) ≤ (s : ℤ) * (B : ℤ) - (s : ℤ) - 1 := by
      nlinarith [hs_ge2, hsB]
    have hAt : (1 : ℤ) ≤ (A : ℤ) * (t : ℤ) := by
      exact_mod_cast Nat.mul_pos hA ht
    have hAt_mul : (1 : ℤ) ≤ (A : ℤ) * (t : ℤ) * ((s : ℤ) * (B : ℤ) - (s : ℤ) - 1) :=
      one_le_mul_of_one_le_of_one_le hAt hstep1
    have hstep2 : (0 : ℤ) ≤ (s : ℤ) * (A : ℤ) *
        ((A : ℤ) * (t : ℤ) * ((s : ℤ) * (B : ℤ) - (s : ℤ) - 1) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hAt_mul)
    have hdiff : ((s : ℤ) * (A : ℤ) * (t : ℤ) + 1) * ((s : ℤ) ^ 2 * (A : ℤ) - 1) *
        ((B : ℤ) - 1) -
        ((A : ℤ) * (t : ℤ) + 1) * ((s : ℤ) * (A : ℤ) - 1) * ((s : ℤ) * (B : ℤ) - 1) =
        ((s : ℤ) - 1) * ((s : ℤ) * (A : ℤ) *
          ((A : ℤ) * (t : ℤ) * ((s : ℤ) * (B : ℤ) - (s : ℤ) - 1) - 1) +
          (A : ℤ) * (t : ℤ) + (B : ℤ)) := by
      ring
    have hpos_rhs : (0 : ℤ) < ((s : ℤ) - 1) * ((s : ℤ) * (A : ℤ) *
        ((A : ℤ) * (t : ℤ) * ((s : ℤ) * (B : ℤ) - (s : ℤ) - 1) - 1) +
        (A : ℤ) * (t : ℤ) + (B : ℤ)) :=
      mul_pos (by linarith [hs_ge2])
        (by linarith [hstep2, hAt, show (1 : ℤ) ≤ (B : ℤ) by exact_mod_cast hB1])
    linarith [hdiff, hpos_rhs]

/-- Strict monotonicity of `nuFormula` for `i < j < n` (Section 4). -/
theorem nuFormula_lt_of_lt {n s t i j : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hij : i < j)
    (hj : j < n) :
    nuFormula n s t j < nuFormula n s t i := by
  induction j, hij using Nat.le_induction with
  | base => exact nuFormula_succ_lt hs ht hj
  | succ k _ ih => exact lt_trans (nuFormula_succ_lt hs ht hj) (ih (by omega))

/-- Strict decreasing step for `muFormula`: $\mu_{i+1} < \mu_i$ for `i + 1 < n` (Section 4). -/
theorem muFormula_succ_lt {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hi : i + 1 < n) :
    muFormula n s t (i + 1) < muFormula n s t i := by
  rw [muFormula_eq_lambdaFormula_add_nuFormula hs hi,
    muFormula_eq_lambdaFormula_add_nuFormula hs (by omega)]
  exact Nat.add_lt_add (lambdaFormula_succ_lt hs ht hi) (nuFormula_succ_lt hs ht hi)

/-- Strict monotonicity of `muFormula` for `i < j < n` (Section 4). -/
theorem muFormula_lt_of_lt {n s t i j : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hij : i < j)
    (hj : j < n) :
    muFormula n s t j < muFormula n s t i := by
  induction j, hij using Nat.le_induction with
  | base => exact muFormula_succ_lt hs ht hj
  | succ k _ ih => exact lt_trans (muFormula_succ_lt hs ht hj) (ih (by omega))

end DegreeMonotonicity

section BridgeInequality

private lemma pow_le_qBinom (s m : ℕ) :
    ∀ r ≤ m, s ^ (r * (m - r)) ≤ qBinom s m r := by
  induction m with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ m ih =>
    intro r hr
    cases r with
    | zero => simp
    | succ r =>
      by_cases htop : r = m
      · subst htop
        rw [Nat.sub_self, mul_zero, pow_zero, qBinom_self]
      · have hrm : r ≤ m := by omega
        rw [qBinom_succ_succ_dual, show m + 1 - (r + 1) = m - r by omega,
          show (r + 1) * (m - r) = (m - r) + r * (m - r) by ring, pow_add]
        exact le_trans (Nat.mul_le_mul_left _ (ih r hrm)) (Nat.le_add_right _ _)

/-- Bridge inequality for Corollary `N 2 bis` (`h = 2, j = n - 2, 0 < i`):
$\chi_{n-2} < \kappa_i$ for `5 ≤ n`, `1 ≤ i`, and `i < (n - 2)/2`. -/
theorem chiFormula_sub_two_lt_kappaFormula {n s t i : ℕ} (hn : 5 ≤ n) (hs : 2 ≤ s)
    (ht : 1 ≤ t) (hi1 : 1 ≤ i) (hi2 : 2 * i + 2 < n) :
    chiFormula n s t (n - 2) < kappaFormula n s t i := by
  have hchi_eq : chiFormula n s t (n - 2) = s * (s * t + t + 1) * qBinom s (n - 1) 1 := by
    rw [chiFormula_def, kappaFormula_def, rkMin_def, show 2 * (n - 2) + 2 - n = n - 2 by omega,
      Finset.Icc_self, Finset.sum_singleton, kappaTerm_def, kappaFactorF_def, kappaFactorG_def,
      lambdaFormula_def]
    rw [show n - (2 * (n - 2) + 2 - (n - 2)) = 0 by omega,
      show n - 2 + 1 = n - 1 by omega, show n - 1 - (n - 2) = 1 by omega]
    have hsym : qBinom s (n - 1) (n - 2) = qBinom s (n - 1) 1 := by
      have h := qBinom_symm s (by omega : 1 ≤ n - 1)
      rwa [show n - 1 - 1 = n - 2 by omega] at h
    rw [hsym, Nat.Ico_zero_eq_range, Finset.prod_range_one, pow_zero, one_mul, one_pow,
      pow_one, qBinom_self, mul_one, mul_one]
    ring
  have hq_lt : qBinom s (n - 1) 1 < s ^ (n - 1) := by
    have h1 : qBinom s (n - 1) 1 ≤ qBinom s (n - 1) 1 * (s - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [qBinom_one_right_mul_sub_one] at h1
    exact lt_of_le_of_lt h1 (Nat.sub_lt (pow_pos (by omega) _) zero_lt_one)
  have hst : s * t + t + 1 ≤ 2 * s * t := by nlinarith
  have hchi_lt : chiFormula n s t (n - 2) < 2 * s ^ (n + 1) * t := by
    rw [hchi_eq]
    calc
      s * (s * t + t + 1) * qBinom s (n - 1) 1
          ≤ s * (2 * s * t) * qBinom s (n - 1) 1 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hst)
      _ < s * (2 * s * t) * s ^ (n - 1) :=
        Nat.mul_lt_mul_of_pos_left hq_lt (by nlinarith)
      _ = 2 * (s ^ 2 * s ^ (n - 1)) * t := by ring
      _ = 2 * s ^ (n + 1) * t := by
        rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
  have hrk0 : rkMin n i = 0 := by rw [rkMin_def]; omega
  have hmem0 : 0 ∈ Finset.Icc (rkMin n i) i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hkap_term : kappaTerm n s t i 0 ≤ kappaFormula n s t i := by
    rw [kappaFormula_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem0
  have hmemF : n - 2 - i ∈ Finset.Ico (n - (2 * i + 2 - 0)) (n - 1 - i) := by
    rw [Finset.mem_Ico]; omega
  have hF_ge : s ^ (n - 2 - i) * t ≤ kappaFactorF n s t i 0 := by
    rw [kappaFactorF_def]
    have h1 : s ^ (n - 2 - i) * t + 1 ≤
        ∏ u ∈ Finset.Ico (n - (2 * i + 2 - 0)) (n - 1 - i), (s ^ u * t + 1) :=
      Finset.single_le_prod (f := fun u ↦ s ^ u * t + 1) (fun _ _ ↦ Nat.succ_pos _) hmemF
    exact le_trans (Nat.le_succ _) h1
  have hG_ge : s ^ ((i + 1) * (n - 1 - i)) ≤ kappaFactorG n s i 0 := by
    rw [kappaFactorG_def, Nat.sub_zero, qBinom_zero_right, mul_one]
    have hqb := pow_le_qBinom s (n - 1 - i) (i + 1) (by omega)
    have hle := Nat.mul_le_mul_left (s ^ ((i + 1) ^ 2)) hqb
    rw [← pow_add, show (i + 1) ^ 2 + (i + 1) * (n - 1 - i - (i + 1)) =
      (i + 1) * (n - 1 - i) by
      zify [show i + 1 ≤ n - 1 - i by omega]; ring] at hle
    exact hle
  have hexp_ge : n + 3 ≤ (n - 2 - i) + (i + 1) * (n - 1 - i) := by
    have hmul : 2 * (n - 1 - i) ≤ (i + 1) * (n - 1 - i) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hpow_ge : 4 * s ^ (n + 1) * t ≤ kappaFormula n s t i := by
    have hs4 : 4 ≤ s ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
    calc
      4 * s ^ (n + 1) * t ≤ s ^ 2 * s ^ (n + 1) * t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs4)
      _ = s ^ (n + 3) * t := by rw [← pow_add, show 2 + (n + 1) = n + 3 by omega]
      _ ≤ s ^ ((n - 2 - i) + (i + 1) * (n - 1 - i)) * t :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp_ge)
      _ = (s ^ (n - 2 - i) * t) * s ^ ((i + 1) * (n - 1 - i)) := by rw [pow_add]; ring
      _ ≤ kappaFactorF n s t i 0 * kappaFactorG n s i 0 := Nat.mul_le_mul hF_ge hG_ge
      _ = kappaTerm n s t i 0 := (kappaTerm_def n s t i 0).symm
      _ ≤ kappaFormula n s t i := hkap_term
  have hpow_pos : 0 < s ^ (n + 1) * t := Nat.mul_pos (pow_pos (by omega) _) ht
  nlinarith

end BridgeInequality

end Papers.arxiv_2105_12616
