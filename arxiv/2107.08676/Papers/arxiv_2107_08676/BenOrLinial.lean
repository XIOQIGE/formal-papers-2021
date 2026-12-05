module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Influence
   of a Set of Variables on a Boolean Function", arXiv:2107.08676,
   https://arxiv.org/abs/2107.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08676.TotalInfluence

/-!
# Ben-Or–Linial Set-Variable Influence and Comparison with Auto-Correlation Influence

Basic properties and normalized $t$-average $t\text{-}\mathcal{I}(f)$ of Ben-Or–Linial
set-variable influence $\mathcal{I}_f(T)$ (`\eqref{eqn-BL-inf-t}` and Remark `\label{rem-Teq1}`),
zero-frequency Walsh-transform characterizations (Proposition `\label{prop-BL-alt}`),
monotonicity, degeneracy, and maximal characterizations (Theorem `\label{thm-basic-BL}`, including
the source erratum on $T = \iota$ and its sharp non-constancy repair), failure of sub-additivity
(Remark `\label{rem-BL-sub-additivity}`), the comparison inequality
$\mathrm{inf}_f(T) \le \mathcal{I}_f(T)$ with equality criterion (Theorem `\label{thm-at-most}`)
and transfer of upper bounds (Remark `\label{rem-AL}`), coarse comparison witnesses
(`Papers.arxiv_2107_08676.andFinFun` and `Papers.arxiv_2107_08676.andXorBalancedFun`), and extremal
characterizations of $t\text{-}\mathcal{I}(f)$ (Theorem `\label{thm-I-t-max-min}`).

## Main declarations

- `Papers.arxiv_2107_08676.benOrLinialInf_empty`,
  `Papers.arxiv_2107_08676.benOrLinialInf_singleton`,
  `Papers.arxiv_2107_08676.benOrLinialInf_singleton_eq_setInf`,
  `Papers.arxiv_2107_08676.benOrLinialInf_add_const`: empty, singleton, and constant-shift
  identities for `Papers.arxiv_2107_08676.benOrLinialInf`.
- `Papers.arxiv_2107_08676.tBenOrLinialInf`, `Papers.arxiv_2107_08676.tBenOrLinialInf_def`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_zero`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_nonneg`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_le_one`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_one_eq_totalVarInf_div_card`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_card_eq_benOrLinialInf_univ`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_add_const`: normalized $t$-average
  $t\text{-}\mathcal{I}(f)$, $[0, 1]$-bounds, boundary evaluations at $t = 0, 1, |\iota|$, and
  constant-shift invariance.
- `Papers.arxiv_2107_08676.benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one`,
  `Papers.arxiv_2107_08676.benOrLinialInf_eq_card_walsh_zero_sq_ne_one`: subfunction zero-frequency
  Walsh-transform counting formulas for `Papers.arxiv_2107_08676.benOrLinialInf`.
- `Papers.arxiv_2107_08676.benOrLinialInf_eq_zero_iff_isDegenerateOn`,
  `Papers.arxiv_2107_08676.benOrLinialInf_eq_one_iff_forall_restrictZMod_nonconst`,
  `Papers.arxiv_2107_08676.benOrLinialInf_eq_one_iff_forall_restrictZMod_not_const`,
  `Papers.arxiv_2107_08676.benOrLinialInf_univ_eq_one_iff_nonconst`,
  `Papers.arxiv_2107_08676.erratum_benOrLinialInf_univ_const_zero_witness`,
  `Papers.arxiv_2107_08676.not_forall_benOrLinialInf_univ_eq_one`,
  `Papers.arxiv_2107_08676.benOrLinialInf_mono`: degeneracy and maximal-value characterizations,
  monotonicity under subset inclusion, and the compiling erratum disproof + sharp repair for
  $T = \iota$.
- `Papers.arxiv_2107_08676.blSubaddCounterexampleFun`,
  `Papers.arxiv_2107_08676.blSubaddCounterexampleFun_def`,
  `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_three_four_five`,
  `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_one_two_five`,
  `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_union`,
  `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_not_subadd`: six-variable
  witness refuting sub-additivity of `Papers.arxiv_2107_08676.benOrLinialInf`.
- `Papers.arxiv_2107_08676.setInf_le_benOrLinialInf`,
  `Papers.arxiv_2107_08676.setInf_eq_benOrLinialInf_iff`,
  `Papers.arxiv_2107_08676.tInf_le_tBenOrLinialInf`,
  `Papers.arxiv_2107_08676.setInf_le_of_benOrLinialInf_le`: comparison inequalities
  $\mathrm{inf}_f(T) \le \mathcal{I}_f(T)$ and $t\text{-}\mathrm{inf}(f) \le
  t\text{-}\mathcal{I}(f)$,
  equality characterization, and upper-bound transfer.
- `Papers.arxiv_2107_08676.andFinFun`, `Papers.arxiv_2107_08676.andFinFun_def`,
  `Papers.arxiv_2107_08676.benOrLinialInf_andFinFun_univ`,
  `Papers.arxiv_2107_08676.setInf_andFinFun_univ`, `Papers.arxiv_2107_08676.andXorBalancedFun`,
  `Papers.arxiv_2107_08676.andXorBalancedFun_def`,
  `Papers.arxiv_2107_08676.isZModBalanced_andXorBalancedFun`,
  `Papers.arxiv_2107_08676.benOrLinialInf_andXorBalancedFun`,
  `Papers.arxiv_2107_08676.setInf_andXorBalancedFun`: coarse separation witnesses comparing
  `Papers.arxiv_2107_08676.benOrLinialInf` and `Papers.arxiv_2107_08676.setInf` on `Fin n → ZMod 2`.
- `Papers.arxiv_2107_08676.tBenOrLinialInf_eq_one_iff`,
  `Papers.arxiv_2107_08676.tBenOrLinialInf_eq_zero_iff_const`: extremal characterizations of
  $t\text{-}\mathcal{I}(f) = 1$ and $t\text{-}\mathcal{I}(f) = 0$.

## Source correspondence

- `output.tex`:
  - Remark `\label{rem-Teq1}` (lines 397–400): `Papers.arxiv_2107_08676.benOrLinialInf_singleton`,
    `Papers.arxiv_2107_08676.benOrLinialInf_singleton_eq_setInf`.
  - Section `\label{sec-BL}`:
    - `\eqref{eqn-BL-inf-t}` (lines 1160–1163): `Papers.arxiv_2107_08676.tBenOrLinialInf`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_def`, `Papers.arxiv_2107_08676.tBenOrLinialInf_zero`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_nonneg`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_le_one`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_one_eq_totalVarInf_div_card`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_card_eq_benOrLinialInf_univ`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_add_const`.
    - Proposition `\label{prop-BL-alt}` (`\eqref{eqn-BL-alt}`, `\eqref{eqn-BL-alt-1}`):
      `Papers.arxiv_2107_08676.benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one`,
      `Papers.arxiv_2107_08676.benOrLinialInf_eq_card_walsh_zero_sq_ne_one`.
    - Theorem `\label{thm-basic-BL}` (lines 1191–1230): items 1 (`benOrLinialInf_nonneg`,
      `benOrLinialInf_le_one` in `Preliminaries`), 2
      (`Papers.arxiv_2107_08676.benOrLinialInf_eq_zero_iff_isDegenerateOn`), 3
      (`Papers.arxiv_2107_08676.benOrLinialInf_eq_one_iff_forall_restrictZMod_nonconst`,
      `Papers.arxiv_2107_08676.benOrLinialInf_eq_one_iff_forall_restrictZMod_not_const`, repaired
      full-set characterization `Papers.arxiv_2107_08676.benOrLinialInf_univ_eq_one_iff_nonconst`,
      and disproof `Papers.arxiv_2107_08676.erratum_benOrLinialInf_univ_const_zero_witness`), and 4
      (`Papers.arxiv_2107_08676.benOrLinialInf_mono`).
    - Remark `\label{rem-BL-sub-additivity}` (lines 1232–1236):
      `Papers.arxiv_2107_08676.blSubaddCounterexampleFun`,
      `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_three_four_five`,
      `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_one_two_five`,
      `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_union`,
      `Papers.arxiv_2107_08676.benOrLinialInf_blSubaddCounterexampleFun_not_subadd`.
    - Theorem `\label{thm-at-most}` (lines 1239–1256):
      `Papers.arxiv_2107_08676.setInf_le_benOrLinialInf`,
      `Papers.arxiv_2107_08676.setInf_eq_benOrLinialInf_iff`,
      `Papers.arxiv_2107_08676.tInf_le_tBenOrLinialInf`.
    - Coarse comparison witnesses (lines 1280–1290): `Papers.arxiv_2107_08676.andFinFun`,
      `Papers.arxiv_2107_08676.benOrLinialInf_andFinFun_univ`,
      `Papers.arxiv_2107_08676.setInf_andFinFun_univ`, `Papers.arxiv_2107_08676.andXorBalancedFun`,
      `Papers.arxiv_2107_08676.isZModBalanced_andXorBalancedFun`,
      `Papers.arxiv_2107_08676.benOrLinialInf_andXorBalancedFun`,
      `Papers.arxiv_2107_08676.setInf_andXorBalancedFun`.
    - Theorem `\label{thm-I-t-max-min}` (lines 1292–1306):
      `Papers.arxiv_2107_08676.tBenOrLinialInf_eq_one_iff`,
      `Papers.arxiv_2107_08676.tBenOrLinialInf_eq_zero_iff_const`.
    - Remark `\label{rem-AL}` (lines 1308–1311):
      `Papers.arxiv_2107_08676.setInf_le_of_benOrLinialInf_le`.

## Formalization Notes

- `output.tex:1198`: Theorem `\label{thm-basic-BL}` item 3 states "In particular, if $T=[n]$, then
  $\mathcal{I}_f(T)=1$." This fails on constant functions (where $\mathcal{I}_f([n]) = 0$).
  Falsified by `Papers.arxiv_2107_08676.erratum_benOrLinialInf_univ_const_zero_witness` and
  `Papers.arxiv_2107_08676.not_forall_benOrLinialInf_univ_eq_one` on
  `fun _ : Fin 1 → ZMod 2 ↦ 0`, and repaired sharply in
  `Papers.arxiv_2107_08676.benOrLinialInf_univ_eq_one_iff_nonconst` via non-constancy of $f$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma card_zmodCube_any (κ : Type*) [Fintype κ] {inst : Fintype (κ → ZMod 2)} :
    @Fintype.card (κ → ZMod 2) inst = 2 ^ Fintype.card κ := by
  classical
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, ZMod.card]

private lemma card_univ_subtype_notMem_cube (ι : Type*) [Fintype ι] (T : Finset ι)
    {inst2 : Fintype ({i : ι // i ∉ T} → ZMod 2)} :
    (@Finset.univ ({i : ι // i ∉ T} → ZMod 2) inst2).card =
      2 ^ (Fintype.card ι - T.card) := by
  classical
  rw [Finset.card_univ, card_zmodCube_any {i : ι // i ∉ T}, Fintype.card_subtype_compl,
    Fintype.card_coe]

private lemma card_filter_univ_congr {α : Type*} {inst1 inst2 : Fintype α}
    (p q : α → Prop) {dp : DecidablePred p} {dq : DecidablePred q}
    (h : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp (@Finset.univ α inst1)).card =
      (@Finset.filter α q dq (@Finset.univ α inst2)).card := by
  rw [Subsingleton.elim inst1 inst2, Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : p a
  · have hq : q a := (h a).mp hp
    simp [hp, hq]
  · have hq : ¬ q a := fun hqa ↦ hp ((h a).mpr hqa)
    simp [hp, hq]

private lemma restrictZMod_add_const {ι : Type*} (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2)
    (T : Finset ι) (α : {i : ι // i ∉ T} → ZMod 2) (x : {i : ι // i ∈ T} → ZMod 2) :
    restrictZMod (fun z ↦ f z + c) T α x = restrictZMod f T α x + c := by
  classical
  rw [restrictZMod_apply, restrictZMod_apply]

private lemma exists_ne_iff_not_exists_const {κ : Type*} (g : (κ → ZMod 2) → ZMod 2) :
    (∃ x y : κ → ZMod 2, g x ≠ g y) ↔ ¬ ∃ c : ZMod 2, ∀ x : κ → ZMod 2, g x = c := by
  constructor
  · rintro ⟨x, y, hxy⟩ ⟨c, hc⟩
    exact hxy ((hc x).trans (hc y).symm)
  · intro hnc
    by_contra! hconst
    exact hnc ⟨g 0, fun x ↦ hconst x 0⟩

private lemma exists_ne_iff_walsh_zero_sq_ne_one {κ : Type*} [Fintype κ]
    (g : (κ → ZMod 2) → ZMod 2) :
    (∃ x y : κ → ZMod 2, g x ≠ g y) ↔ zmodWalshTransform g 0 ^ 2 ≠ 1 := by
  rw [exists_ne_iff_not_exists_const, not_iff_not]
  exact (zmodWalshTransform_zero_sq_eq_one_iff g).symm

private lemma zmodWalshTransform_zero_sq_singleton_eq_zero_or_one {ι : Type*} {i : ι}
    (g : ({j : ι // j ∈ ({i} : Finset ι)} → ZMod 2) → ZMod 2) :
    zmodWalshTransform g 0 ^ 2 = 0 ∨ zmodWalshTransform g 0 ^ 2 = 1 := by
  let e : ZMod 2 ≃ ({j : ι // j ∈ ({i} : Finset ι)} → ZMod 2) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun j ↦
        congrArg x (Subtype.ext (Finset.mem_singleton.mp j.2).symm) }
  have hcard : Fintype.card {j : ι // j ∈ ({i} : Finset ι)} = 1 := by
    rw [Fintype.card_coe, Finset.card_singleton]
  have hsum :
      ∀ {inst : Fintype ({j : ι // j ∈ ({i} : Finset ι)} → ZMod 2)},
        (@Finset.univ ({j : ι // j ∈ ({i} : Finset ι)} → ZMod 2) inst).sum
            (fun x ↦ zmod2Sign (g x)) =
          zmod2Sign (g (fun _ ↦ 0)) + zmod2Sign (g (fun _ ↦ 1)) := by
    intro inst
    classical
    have h1 :
        (@Finset.univ ({j : ι // j ∈ ({i} : Finset ι)} → ZMod 2) inst).sum
            (fun x ↦ zmod2Sign (g x)) =
          ∑ b : ZMod 2, zmod2Sign (g (e b)) := by
      convert (Equiv.sum_comp e (fun x ↦ zmod2Sign (g x))).symm
    rw [h1]
    have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hz2, Finset.sum_pair (by decide)]
    rfl
  have hw :
      zmodWalshTransform g 0 =
        (2 : ℝ)⁻¹ * (zmod2Sign (g (fun _ ↦ 0)) + zmod2Sign (g (fun _ ↦ 1))) := by
    rw [zmodWalshTransform_apply, zmodFourier_apply, hcard, pow_one]
    congr 1
    simp_rw [dotProduct_zero, zmod2Sign_zero, mul_one]
    exact hsum
  rw [hw]
  rcases zmod2_eq_zero_or_one (g (fun _ ↦ 0)) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (g (fun _ ↦ 1)) with h1 | h1 <;>
    simp [h0, h1, zmod2Sign_zero, zmod2Sign_one] <;> norm_num

/-- Scoped decidability for `zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1` without
requiring `[DecidableEq ι]`. -/
scoped instance (priority := 900) instDecidableWalshZeroSqEqOne
    {ι : Type*} (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι)
    (α : {i : ι // i ∉ T} → ZMod 2) :
    Decidable (zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1) := by
  classical exact inferInstance

private lemma setInf_eq_avg_one_sub_walsh_zero_sq {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ α : {i : ι // i ∉ T} → ZMod 2,
          (1 - zmodWalshTransform (restrictZMod f T α) 0 ^ 2) := by
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  have hone :
      (1 : ℝ) = ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ _α : {i : ι // i ∉ T} → ZMod 2, (1 : ℝ) := by
    rw [Finset.sum_const, card_univ_subtype_notMem_cube, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ hpow]
  rw [setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq]
  conv_lhs => rw [hone]
  rw [← mul_sub, ← Finset.sum_sub_distrib]

private lemma benOrLinialInf_eq_card_walsh_zero_sq_ne_one_aux {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T =
      ((Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
          zmodWalshTransform (restrictZMod f T α) 0 ^ 2 ≠ 1).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card ι - T.card) := by
  rw [benOrLinialInf_def]
  congr 2
  exact card_filter_univ_congr _ _ fun α ↦ exists_ne_iff_walsh_zero_sq_ne_one (restrictZMod f T α)

private lemma benOrLinialInf_eq_avg_ite_walsh_zero_sq_ne_one {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ α : {i : ι // i ∉ T} → ZMod 2,
          (if zmodWalshTransform (restrictZMod f T α) 0 ^ 2 ≠ 1 then (1 : ℝ) else 0) := by
  rw [benOrLinialInf_eq_card_walsh_zero_sq_ne_one_aux, div_eq_inv_mul, Finset.card_filter,
    Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs <;> simp

private lemma setInf_eq_benOrLinialInf_iff_aux {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T = benOrLinialInf f T ↔
      ∀ α : {i : ι // i ∉ T} → ZMod 2,
        zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 0 ∨
          zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1 := by
  have hpow : ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ ≠ 0 := by positivity
  rw [setInf_eq_avg_one_sub_walsh_zero_sq, benOrLinialInf_eq_avg_ite_walsh_zero_sq_ne_one,
    eq_comm, ← sub_eq_zero, ← mul_sub, mul_eq_zero, or_iff_right hpow, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg]
  · simp_rw [Finset.mem_univ, forall_true_left, sub_eq_zero]
    refine forall_congr' fun α ↦ ?_
    split_ifs with hne
    · constructor
      · intro h
        exact Or.inl (by linarith)
      · intro h
        rcases h with h0 | h1
        · linarith
        · exact absurd h1 hne
    · simp [not_ne_iff.mp hne]
  · intro α _
    have hsq_nn : 0 ≤ zmodWalshTransform (restrictZMod f T α) 0 ^ 2 := sq_nonneg _
    split_ifs with hne
    · linarith
    · rw [not_ne_iff.mp hne]; norm_num

/-! ### Basic Properties and $t$-Average of Ben-Or–Linial Influence -/

section BasicAndTBenOrLinial

variable {ι : Type*} [Fintype ι]

/-- Ben-Or–Linial influence of the empty coordinate set vanishes. -/
@[simp] theorem benOrLinialInf_empty (f : (ι → ZMod 2) → ZMod 2) :
    benOrLinialInf f ∅ = 0 := by
  rw [benOrLinialInf_def]
  have hcard :
      ∀ {inst : Fintype ({i : ι // i ∉ (∅ : Finset ι)} → ZMod 2)}
        {dp : DecidablePred fun α : {i : ι // i ∉ (∅ : Finset ι)} → ZMod 2 ↦
          ∃ x y : {i : ι // i ∈ (∅ : Finset ι)} → ZMod 2,
            restrictZMod f ∅ α x ≠ restrictZMod f ∅ α y},
        (@Finset.filter ({i : ι // i ∉ (∅ : Finset ι)} → ZMod 2) _ dp
          (@Finset.univ _ inst)).card = 0 := by
    intro inst dp
    trans (Finset.univ.filter fun _ : {i : ι // i ∉ (∅ : Finset ι)} → ZMod 2 ↦ False).card
    · refine card_filter_univ_congr _ (fun _ ↦ False) fun α ↦ ⟨?_, False.elim⟩
      rintro ⟨x, y, hxy⟩
      exact hxy (congrArg (restrictZMod f ∅ α)
        (funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim))
    · rw [Finset.filter_false, Finset.card_empty]
  rw [hcard, Nat.cast_zero, zero_div]

/-- On a singleton coordinate set $\{i\}$, Ben-Or–Linial influence agrees with auto-correlation
set-variable influence. -/
theorem benOrLinialInf_singleton_eq_setInf (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    benOrLinialInf f {i} = setInf f {i} := by
  symm
  rw [setInf_eq_benOrLinialInf_iff_aux]
  intro α
  exact zmodWalshTransform_zero_sq_singleton_eq_zero_or_one (restrictZMod f {i} α)

/-- On a singleton coordinate set $\{i\}$, Ben-Or–Linial influence agrees with
`BooleanFunction.singleVarInf`. -/
theorem benOrLinialInf_singleton (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    benOrLinialInf f {i} = singleVarInf f i := by
  rw [benOrLinialInf_singleton_eq_setInf, setInf_singleton]

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.benOrLinialInf` invariant. -/
theorem benOrLinialInf_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) (T : Finset ι) :
    benOrLinialInf (fun x ↦ f x + c) T = benOrLinialInf f T := by
  rw [benOrLinialInf_def, benOrLinialInf_def]
  congr 2
  refine card_filter_univ_congr _ _ fun α ↦ ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, y, fun heq ↦ hxy ?_⟩
    rw [restrictZMod_add_const, restrictZMod_add_const, heq]
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, y, fun heq ↦ hxy ?_⟩
    rw [restrictZMod_add_const, restrictZMod_add_const] at heq
    exact add_right_cancel heq

/-- Normalized $t$-average Ben-Or–Linial influence of a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$:
$t\text{-}\mathcal{I}(f) = \binom{|\iota|}{t}^{-1} \sum_{T \subseteq \iota,\, |T| = t}
\mathcal{I}_f(T)$. -/
def tBenOrLinialInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, benOrLinialInf f T) /
    (Nat.choose (Fintype.card ι) t : ℝ)

/-- Definitional unfolding of `BooleanFunction.tBenOrLinialInf`. -/
lemma tBenOrLinialInf_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tBenOrLinialInf f t =
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, benOrLinialInf f T) /
        (Nat.choose (Fintype.card ι) t : ℝ) := rfl

/-- Zero-order $t$-average Ben-Or–Linial influence vanishes for every Boolean function. -/
@[simp] theorem tBenOrLinialInf_zero (f : (ι → ZMod 2) → ZMod 2) :
    tBenOrLinialInf f 0 = 0 := by
  simp [tBenOrLinialInf_def]

/-- Nonnegativity of `BooleanFunction.tBenOrLinialInf` for all $t \in \mathbb{N}$. -/
theorem tBenOrLinialInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    0 ≤ tBenOrLinialInf f t :=
  div_nonneg (Finset.sum_nonneg fun T _ ↦ benOrLinialInf_nonneg f T) (Nat.cast_nonneg _)

/-- `BooleanFunction.tBenOrLinialInf` is at most $1$ for all $t \in \mathbb{N}$. -/
theorem tBenOrLinialInf_le_one (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tBenOrLinialInf f t ≤ 1 := by
  rw [tBenOrLinialInf_def]
  have hsum :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, benOrLinialInf f T) ≤
        (Nat.choose (Fintype.card ι) t : ℝ) := by
    calc (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, benOrLinialInf f T)
        ≤ ∑ _T ∈ (Finset.univ : Finset ι).powersetCard t, (1 : ℝ) :=
          Finset.sum_le_sum fun T _ ↦ benOrLinialInf_le_one f T
      _ = (Nat.choose (Fintype.card ι) t : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]
  by_cases h0 : (Nat.choose (Fintype.card ι) t : ℝ) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    exact (div_le_one hpos).mpr hsum

/-- At $t = 1$, `BooleanFunction.tBenOrLinialInf` equals total individual-variable influence
divided by $|\iota|$. -/
theorem tBenOrLinialInf_one_eq_totalVarInf_div_card (f : (ι → ZMod 2) → ZMod 2) :
    tBenOrLinialInf f 1 = totalVarInf f / (Fintype.card ι : ℝ) := by
  have hsum :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard 1, benOrLinialInf f T) = totalVarInf f := by
    rw [Finset.powersetCard_one, Finset.sum_map, totalVarInf_def]
    exact Finset.sum_congr rfl fun i _ ↦ benOrLinialInf_singleton f i
  rw [tBenOrLinialInf_def, hsum, Nat.choose_one_right]

/-- Full-order $|\iota|$-average Ben-Or–Linial influence equals `BooleanFunction.benOrLinialInf`
on `Finset.univ`. -/
theorem tBenOrLinialInf_card_eq_benOrLinialInf_univ (f : (ι → ZMod 2) → ZMod 2) :
    tBenOrLinialInf f (Fintype.card ι) = benOrLinialInf f Finset.univ := by
  rw [tBenOrLinialInf_def, ← Finset.card_univ (α := ι), Finset.powersetCard_self,
    Finset.sum_singleton, Nat.choose_self, Nat.cast_one, div_one]

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.tBenOrLinialInf` invariant. -/
theorem tBenOrLinialInf_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) (t : ℕ) :
    tBenOrLinialInf (fun x ↦ f x + c) t = tBenOrLinialInf f t := by
  simp_rw [tBenOrLinialInf_def, benOrLinialInf_add_const]

end BasicAndTBenOrLinial

/-! ### Walsh-Transform Characterizations and Basic Theorems -/

section PropAltAndBasicThm

variable {ι : Type*} [Fintype ι]

/-- Walsh-transform counting formula for Ben-Or–Linial influence:
$\mathcal{I}_f(T) = 2^{-(|\iota| - |T|)}
\#\{\alpha : W_{f_{\overline{T} \leftarrow \alpha}}(0)^2 \ne 1\}$. -/
theorem benOrLinialInf_eq_card_walsh_zero_sq_ne_one
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T =
      ((Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
          zmodWalshTransform (restrictZMod f T α) 0 ^ 2 ≠ 1).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card ι - T.card) :=
  benOrLinialInf_eq_card_walsh_zero_sq_ne_one_aux f T

/-- Complementary Walsh-transform counting formula for Ben-Or–Linial influence:
$\mathcal{I}_f(T) = 1 - 2^{-(|\iota| - |T|)}
\#\{\alpha : W_{f_{\overline{T} \leftarrow \alpha}}(0)^2 = 1\}$. -/
theorem benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T =
      1 - ((Finset.univ.filter fun α : {i : ι // i ∉ T} → ZMod 2 ↦
          zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card ι - T.card) := by
  rw [benOrLinialInf_eq_card_walsh_zero_sq_ne_one]
  let P : ({i : ι // i ∉ T} → ZMod 2) → Prop := fun α ↦
    zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1
  have hsum :
      (Finset.univ.filter P).card + (Finset.univ.filter fun α ↦ ¬ P α).card =
        2 ^ (Fintype.card ι - T.card) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ({i : ι // i ∉ T} → ZMod 2))) P
    rwa [Finset.card_univ, card_zmodCube_any, Fintype.card_subtype_compl, Fintype.card_coe] at
      hpart
  have hreal :
      ((Finset.univ.filter fun α ↦ ¬ P α).card : ℝ) =
        (2 : ℝ) ^ (Fintype.card ι - T.card) - ((Finset.univ.filter P).card : ℝ) := by
    have hR : ((Finset.univ.filter P).card : ℝ) +
        ((Finset.univ.filter fun α ↦ ¬ P α).card : ℝ) =
        (2 : ℝ) ^ (Fintype.card ι - T.card) := by
      exact_mod_cast hsum
    linarith
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  change ((Finset.univ.filter fun α ↦ ¬ P α).card : ℝ) /
      (2 : ℝ) ^ (Fintype.card ι - T.card) =
    1 - ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (Fintype.card ι - T.card)
  rw [hreal, sub_div, div_self hpow]

/-- Ben-Or–Linial influence $\mathcal{I}_f(T)$ vanishes if and only if $f$ is degenerate on
$T$. -/
theorem benOrLinialInf_eq_zero_iff_isDegenerateOn (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T = 0 ↔ IsDegenerateOn f T := by
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  rw [benOrLinialInf_eq_card_walsh_zero_sq_ne_one, div_eq_zero_iff, or_iff_left hpow,
    Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    isDegenerateOn_iff_forall_restrictZMod_walsh_zero_sq_eq_one]
  refine ⟨fun h α ↦ by_contra fun hne ↦ h (Finset.mem_univ α) hne,
    fun h α _ hne ↦ hne (h α)⟩

/-- Ben-Or–Linial influence $\mathcal{I}_f(T)$ equals $1$ if and only if every restriction
$f_{\overline{T} \leftarrow \alpha}$ takes at least two distinct values. -/
theorem benOrLinialInf_eq_one_iff_forall_restrictZMod_nonconst
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T = 1 ↔
      ∀ α : {i : ι // i ∉ T} → ZMod 2,
        ∃ x y : {i : ι // i ∈ T} → ZMod 2,
          restrictZMod f T α x ≠ restrictZMod f T α y := by
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  rw [benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one, sub_eq_self, div_eq_zero_iff,
    or_iff_left hpow, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp_rw [Finset.mem_univ, forall_true_left, exists_ne_iff_walsh_zero_sq_ne_one]

/-- Ben-Or–Linial influence $\mathcal{I}_f(T)$ equals $1$ if and only if no restriction
$f_{\overline{T} \leftarrow \alpha}$ is constant. -/
theorem benOrLinialInf_eq_one_iff_forall_restrictZMod_not_const
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    benOrLinialInf f T = 1 ↔
      ∀ α : {i : ι // i ∉ T} → ZMod 2,
        ¬ ∃ c : ZMod 2, ∀ x : {i : ι // i ∈ T} → ZMod 2, restrictZMod f T α x = c := by
  rw [benOrLinialInf_eq_one_iff_forall_restrictZMod_nonconst]
  exact forall_congr' fun α ↦ exists_ne_iff_not_exists_const (restrictZMod f T α)

/-- Full-set characterization of Ben-Or–Linial influence: $\mathcal{I}_f(\iota) = 1$ if and only
if $f$ is not constant. -/
theorem benOrLinialInf_univ_eq_one_iff_nonconst (f : (ι → ZMod 2) → ZMod 2) :
    benOrLinialInf f Finset.univ = 1 ↔ ¬ ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = c := by
  rw [benOrLinialInf_eq_one_iff_forall_restrictZMod_not_const]
  constructor
  · intro h ⟨c, hc⟩
    refine h (fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))) ⟨c, fun x ↦ ?_⟩
    rw [restrictZMod_eq_of_eq f Finset.univ _ x (y := fun i ↦ x ⟨i, Finset.mem_univ i⟩)
      (fun _ _ ↦ rfl) (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))]
    exact hc _
  · intro hnc α ⟨c, hc⟩
    refine hnc ⟨c, fun y ↦ ?_⟩
    have hy : f y = restrictZMod f Finset.univ α (fun i ↦ y i.1) := by
      symm
      exact restrictZMod_eq_of_eq f Finset.univ α (fun i ↦ y i.1)
        (fun _ _ ↦ rfl) (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
    rw [hy]
    exact hc _

/-- Constant-function witness on `Fin 1`: `Finset.univ` is nonempty, yet the constant zero
function satisfies $\mathcal{I}_f(\iota) = 0 \ne 1$, refuting the unconditional equality
$\mathcal{I}_f(\iota) = 1$. -/
theorem erratum_benOrLinialInf_univ_const_zero_witness :
    (Finset.univ : Finset (Fin 1)).Nonempty ∧
      benOrLinialInf (fun _ : Fin 1 → ZMod 2 ↦ 0) Finset.univ = 0 ∧
      benOrLinialInf (fun _ : Fin 1 → ZMod 2 ↦ 0) Finset.univ ≠ 1 := by
  refine ⟨⟨0, Finset.mem_univ 0⟩, ?_, ?_⟩
  · rw [benOrLinialInf_eq_zero_iff_isDegenerateOn, isDegenerateOn_iff_eq_of_notMem]
    intro _ _ _
    rfl
  · rw [ne_eq, benOrLinialInf_univ_eq_one_iff_nonconst, not_not]
    exact ⟨0, fun _ ↦ rfl⟩

/-- Direct refutation of the unconditional claim that $\mathcal{I}_f(\iota) = 1$ holds for every
Boolean function on a nonempty coordinate set. -/
theorem not_forall_benOrLinialInf_univ_eq_one :
    ¬ ∀ f : (Fin 1 → ZMod 2) → ZMod 2, benOrLinialInf f Finset.univ = 1 := by
  intro hall
  exact erratum_benOrLinialInf_univ_const_zero_witness.2.2
    (hall (fun _ : Fin 1 → ZMod 2 ↦ 0))

/-- Monotonicity of Ben-Or–Linial influence under subset inclusion: if $T \subseteq S$, then
$\mathcal{I}_f(T) \le \mathcal{I}_f(S)$. -/
theorem benOrLinialInf_mono (f : (ι → ZMod 2) → ZMod 2) {T S : Finset ι} (hTS : T ⊆ S) :
    benOrLinialInf f T ≤ benOrLinialInf f S := by
  rw [benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one,
    benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one, sub_le_sub_iff_left]
  let A : Finset ({i : ι // i ∉ T} → ZMod 2) :=
    Finset.univ.filter fun α ↦ zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1
  let B : Finset ({i : ι // i ∉ S} → ZMod 2) :=
    Finset.univ.filter fun β ↦ zmodWalshTransform (restrictZMod f S β) 0 ^ 2 = 1
  let ψ : ({i : ι // i ∉ S} → ZMod 2) × ({i : ι // i ∈ S ∧ i ∉ T} → ZMod 2) →
      ({i : ι // i ∉ T} → ZMod 2) :=
    fun p i ↦ by classical exact if hiS : i.1 ∈ S then p.2 ⟨i.1, hiS, i.2⟩ else p.1 ⟨i.1, hiS⟩
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    ext j
    · have hjT : j.1 ∉ T := fun hT ↦ j.2 (hTS hT)
      have hval := congrFun hpq ⟨j.1, hjT⟩
      simpa [ψ, j.2] using hval
    · have hval := congrFun hpq ⟨j.1, j.2.2⟩
      simpa [ψ, j.2.1] using hval
  have hψ_mem : ∀ p, p.1 ∈ B → ψ p ∈ A := by
    intro p hpB
    have hconstS : ∃ c : ZMod 2,
        ∀ y : {i : ι // i ∈ S} → ZMod 2, restrictZMod f S p.1 y = c :=
      (zmodWalshTransform_zero_sq_eq_one_iff _).mp (Finset.mem_filter.mp hpB).2
    rcases hconstS with ⟨c, hc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (zmodWalshTransform_zero_sq_eq_one_iff _).mpr ⟨c, fun x ↦ ?_⟩⟩
    let y : {i : ι // i ∈ S} → ZMod 2 :=
      fun i ↦ by classical exact if hiT : i.1 ∈ T then x ⟨i.1, hiT⟩ else p.2 ⟨i.1, i.2, hiT⟩
    have hxy : restrictZMod f T (ψ p) x = restrictZMod f S p.1 y := by
      classical
      rw [restrictZMod_apply, restrictZMod_apply]
      congr 1
      ext j
      by_cases hjT : j ∈ T
      · have hjS : j ∈ S := hTS hjT
        simp [hjT, hjS, y]
      · by_cases hjS : j ∈ S
        · simp [hjT, hjS, ψ, y]
        · simp [hjT, hjS, ψ]
    rw [hxy, hc y]
  have hcard_le : B.card * 2 ^ (S.card - T.card) ≤ A.card := by
    classical
    have hdiff_card : (S \ T).card = S.card - T.card := by
      have hu := Finset.union_sdiff_of_subset hTS
      have hd : Disjoint T (S \ T) := disjoint_sdiff_self_right
      have hc := Finset.card_union_of_disjoint hd
      rw [hu] at hc
      omega
    have hcube_diff :
        Fintype.card ({i : ι // i ∈ S ∧ i ∉ T} → ZMod 2) = 2 ^ (S.card - T.card) := by
      rw [card_zmodCube_any]
      congr 1
      rw [← hdiff_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun i ↦ ⟨i.1, Finset.mem_sdiff.mpr i.2⟩
          invFun := fun i ↦ ⟨i.1, Finset.mem_sdiff.mp i.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hprod_le :
        (B ×ˢ (Finset.univ : Finset ({i : ι // i ∈ S ∧ i ∉ T} → ZMod 2))).card ≤ A.card := by
      calc (B ×ˢ (Finset.univ : Finset ({i : ι // i ∈ S ∧ i ∉ T} → ZMod 2))).card
          = ((B ×ˢ (Finset.univ : Finset ({i : ι // i ∈ S ∧ i ∉ T} → ZMod 2))).image ψ).card :=
            (Finset.card_image_of_injective _ hψ_inj).symm
        _ ≤ A.card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr fun p hp ↦
              hψ_mem p (Finset.mem_product.mp hp).1)
    rw [Finset.card_product, Finset.card_univ, hcube_diff] at hprod_le
    exact hprod_le
  have hreal_le : (B.card : ℝ) * (2 : ℝ) ^ (S.card - T.card) ≤ (A.card : ℝ) := by
    exact_mod_cast hcard_le
  have hS_le_n : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hT_le_S : T.card ≤ S.card := Finset.card_le_card hTS
  have hpow_split :
      (2 : ℝ) ^ (Fintype.card ι - T.card) =
        (2 : ℝ) ^ (Fintype.card ι - S.card) * (2 : ℝ) ^ (S.card - T.card) := by
    rw [← pow_add]
    congr 1
    omega
  have h2_diff_ne : (2 : ℝ) ^ (S.card - T.card) ≠ 0 := by positivity
  have h2_nT_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - T.card) := by positivity
  calc
    (B.card : ℝ) / (2 : ℝ) ^ (Fintype.card ι - S.card)
        = ((B.card : ℝ) * (2 : ℝ) ^ (S.card - T.card)) /
            ((2 : ℝ) ^ (Fintype.card ι - S.card) * (2 : ℝ) ^ (S.card - T.card)) := by
          rw [mul_div_mul_right _ _ h2_diff_ne]
    _ = ((B.card : ℝ) * (2 : ℝ) ^ (S.card - T.card)) /
            (2 : ℝ) ^ (Fintype.card ι - T.card) := by
          rw [← hpow_split]
    _ ≤ (A.card : ℝ) / (2 : ℝ) ^ (Fintype.card ι - T.card) :=
          div_le_div_of_nonneg_right hreal_le h2_nT_pos.le

end PropAltAndBasicThm

/-! ### Sub-Additivity Counterexample Witness (`\label{rem-BL-sub-additivity}`) -/

section SubaddCounterexample

/-- Six-variable indicator Boolean function taking value $1$ at $0$ and $0$ elsewhere,
witnessing the failure of sub-additivity for Ben-Or–Linial influence. -/
def blSubaddCounterexampleFun (x : Fin 6 → ZMod 2) : ZMod 2 :=
  if x = 0 then 1 else 0

/-- Definitional unfolding of `BooleanFunction.blSubaddCounterexampleFun`. -/
lemma blSubaddCounterexampleFun_def (x : Fin 6 → ZMod 2) :
    blSubaddCounterexampleFun x = if x = 0 then 1 else 0 := rfl

private lemma benOrLinialInf_blSubaddCounterexampleFun_of_nonempty
    {T : Finset (Fin 6)} (hT : T.Nonempty) :
    benOrLinialInf blSubaddCounterexampleFun T = 1 / (2 : ℝ) ^ (6 - T.card) := by
  rcases hT with ⟨i₀, hi₀⟩
  rw [benOrLinialInf_def, Fintype.card_fin]
  have hcard :
      (Finset.univ.filter fun α : {i : Fin 6 // i ∉ T} → ZMod 2 ↦ α = 0).card = 1 := by
    simp [Finset.filter_eq']
  have hbridge : ∀ α : {i : Fin 6 // i ∉ T} → ZMod 2,
      (∃ x y : {i : Fin 6 // i ∈ T} → ZMod 2,
        restrictZMod blSubaddCounterexampleFun T α x ≠
          restrictZMod blSubaddCounterexampleFun T α y) ↔ α = 0 := by
    intro α
    constructor
    · rintro ⟨x, y, hxy⟩
      by_contra hα0
      have hex : ∃ j : {i : Fin 6 // i ∉ T}, α j ≠ 0 := by
        by_contra! hall
        exact hα0 (funext hall)
      rcases hex with ⟨j, hj⟩
      have hzero : ∀ z : {i : Fin 6 // i ∈ T} → ZMod 2,
          restrictZMod blSubaddCounterexampleFun T α z = 0 := by
        intro z
        rw [restrictZMod_apply, blSubaddCounterexampleFun_def]
        split_ifs with heq
        · have hv := congrFun heq j.1
          simp only [Pi.zero_apply, j.2, ↓reduceDIte] at hv
          exact absurd hv hj
        · rfl
      exact hxy ((hzero x).trans (hzero y).symm)
    · rintro rfl
      refine ⟨0, fun _ ↦ 1, ?_⟩
      have h0 : restrictZMod blSubaddCounterexampleFun T 0 0 = 1 := by
        rw [restrictZMod_apply, blSubaddCounterexampleFun_def]
        split_ifs with heq
        · rfl
        · exact absurd (funext fun i ↦ by split_ifs <;> rfl) heq
      have h1 : restrictZMod blSubaddCounterexampleFun T 0 (fun _ ↦ 1) = 0 := by
        rw [restrictZMod_apply, blSubaddCounterexampleFun_def]
        split_ifs with heq
        · have hv := congrFun heq i₀
          simp only [Pi.zero_apply, hi₀, ↓reduceDIte] at hv
          exact absurd hv one_ne_zero
        · rfl
      rw [h0, h1]
      exact one_ne_zero
  have hcard_one :
      ∀ {inst : Fintype ({i : Fin 6 // i ∉ T} → ZMod 2)}
        {dp : DecidablePred fun α : {i : Fin 6 // i ∉ T} → ZMod 2 ↦
          ∃ x y : {i : Fin 6 // i ∈ T} → ZMod 2,
            restrictZMod blSubaddCounterexampleFun T α x ≠
              restrictZMod blSubaddCounterexampleFun T α y},
        (@Finset.filter ({i : Fin 6 // i ∉ T} → ZMod 2) _ dp (@Finset.univ _ inst)).card = 1 := by
    intro inst dp
    rw [← hcard]
    exact card_filter_univ_congr _ _ hbridge
  rw [hcard_one, Nat.cast_one]

/-- For `BooleanFunction.blSubaddCounterexampleFun`, $\mathcal{I}_f(\{3, 4, 5\}) = 1/8$. -/
theorem benOrLinialInf_blSubaddCounterexampleFun_three_four_five :
    benOrLinialInf blSubaddCounterexampleFun {3, 4, 5} = 1 / 8 := by
  rw [benOrLinialInf_blSubaddCounterexampleFun_of_nonempty ⟨3, by decide⟩,
    show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide]
  norm_num

/-- For `BooleanFunction.blSubaddCounterexampleFun`, $\mathcal{I}_f(\{1, 2, 5\}) = 1/8$. -/
theorem benOrLinialInf_blSubaddCounterexampleFun_one_two_five :
    benOrLinialInf blSubaddCounterexampleFun {1, 2, 5} = 1 / 8 := by
  rw [benOrLinialInf_blSubaddCounterexampleFun_of_nonempty ⟨1, by decide⟩,
    show ({1, 2, 5} : Finset (Fin 6)).card = 3 by decide]
  norm_num

/-- For `BooleanFunction.blSubaddCounterexampleFun`,
$\mathcal{I}_f(\{3, 4, 5\} \cup \{1, 2, 5\}) = 1/2$. -/
theorem benOrLinialInf_blSubaddCounterexampleFun_union :
    benOrLinialInf blSubaddCounterexampleFun ({3, 4, 5} ∪ {1, 2, 5}) = 1 / 2 := by
  rw [benOrLinialInf_blSubaddCounterexampleFun_of_nonempty ⟨3, by decide⟩,
    show ({3, 4, 5} ∪ {1, 2, 5} : Finset (Fin 6)).card = 5 by decide]
  norm_num

/-- Strict failure of sub-additivity for `BooleanFunction.benOrLinialInf` on
`BooleanFunction.blSubaddCounterexampleFun` at $\{3, 4, 5\}$ and $\{1, 2, 5\}$. -/
theorem benOrLinialInf_blSubaddCounterexampleFun_not_subadd :
    benOrLinialInf blSubaddCounterexampleFun {3, 4, 5} +
        benOrLinialInf blSubaddCounterexampleFun {1, 2, 5} <
      benOrLinialInf blSubaddCounterexampleFun ({3, 4, 5} ∪ {1, 2, 5}) := by
  rw [benOrLinialInf_blSubaddCounterexampleFun_three_four_five,
    benOrLinialInf_blSubaddCounterexampleFun_one_two_five,
    benOrLinialInf_blSubaddCounterexampleFun_union]
  norm_num

end SubaddCounterexample

/-! ### Comparison Between Auto-Correlation and Ben-Or–Linial Influence -/

section ComparisonWithSetInf

variable {ι : Type*} [Fintype ι]

/-- Auto-correlation set-variable influence never exceeds Ben-Or–Linial influence:
$\mathrm{inf}_f(T) \le \mathcal{I}_f(T)$. -/
theorem setInf_le_benOrLinialInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T ≤ benOrLinialInf f T := by
  rw [setInf_eq_avg_one_sub_walsh_zero_sq, benOrLinialInf_eq_avg_ite_walsh_zero_sq_ne_one]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) (by positivity)
  have hsq_nn : 0 ≤ zmodWalshTransform (restrictZMod f T α) 0 ^ 2 := sq_nonneg _
  split_ifs with hne
  · linarith
  · rw [not_ne_iff.mp hne, sub_self]

/-- Characterization of equality between auto-correlation and Ben-Or–Linial influence:
$\mathrm{inf}_f(T) = \mathcal{I}_f(T)$ if and only if $W_{f_{\overline{T} \leftarrow \alpha}}(0)^2
\in \{0, 1\}$ for every $\alpha$. -/
theorem setInf_eq_benOrLinialInf_iff (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T = benOrLinialInf f T ↔
      ∀ α : {i : ι // i ∉ T} → ZMod 2,
        zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 0 ∨
          zmodWalshTransform (restrictZMod f T α) 0 ^ 2 = 1 :=
  setInf_eq_benOrLinialInf_iff_aux f T

/-- Normalized $t$-influence never exceeds $t$-average Ben-Or–Linial influence:
$t\text{-}\mathrm{inf}(f) \le t\text{-}\mathcal{I}(f)$. -/
theorem tInf_le_tBenOrLinialInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tInf f t ≤ tBenOrLinialInf f t := by
  rw [tInf_def, tBenOrLinialInf_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun T _ ↦ setInf_le_benOrLinialInf f T) (Nat.cast_nonneg _)

/-- Transfer of upper bounds from Ben-Or–Linial influence to auto-correlation set-variable
influence: if $\mathcal{I}_f(T) \le B$, then $\mathrm{inf}_f(T) \le B$. -/
theorem setInf_le_of_benOrLinialInf_le (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) {B : ℝ}
    (hB : benOrLinialInf f T ≤ B) :
    setInf f T ≤ B :=
  (setInf_le_benOrLinialInf f T).trans hB

end ComparisonWithSetInf

/-! ### Coarse Comparison Witnesses (`andFinFun` and `andXorBalancedFun`) -/

section CoarseWitnesses

private lemma zmodWalshTransform_prod_zero_sq {κ : Type*} [Fintype κ]
    (hk : 1 ≤ Fintype.card κ) :
    zmodWalshTransform (fun x : κ → ZMod 2 ↦ ∏ i : κ, x i) 0 ^ 2 =
      (1 - 1 / (2 : ℝ) ^ (Fintype.card κ - 1)) ^ 2 := by
  let p : (κ → ZMod 2) → ZMod 2 := fun x ↦ ∏ i : κ, x i
  have hsupp : zmodFunSupport p = {1} := by
    ext x
    simp only [mem_zmodFunSupport, Finset.mem_singleton, p]
    constructor
    · intro hprod
      ext i
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · have hprod0 : (∏ j : κ, x j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        rw [hprod0] at hprod
        exact absurd hprod zero_ne_one
      · exact h1
    · intro hx
      rw [hx]
      simp
  have hexp : zmodExpect p = 1 / (2 : ℝ) ^ Fintype.card κ := by
    rw [zmodExpect_def, hsupp, Finset.card_singleton, Nat.cast_one]
  have hpow : (2 : ℝ) ^ Fintype.card κ = 2 * (2 : ℝ) ^ (Fintype.card κ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have h2ne : (2 : ℝ) ^ (Fintype.card κ - 1) ≠ 0 := by positivity
  rw [zmodWalshTransform_zero_eq_one_sub_two_mul_zmodExpect, hexp, hpow]
  congr 1
  field_simp [h2ne]

/-- The $n$-variable Boolean AND function $\mathrm{AND}_n(x) = \prod_{i=0}^{n-1} x_i$ over
$\mathrm{ZMod}\,2$. -/
def andFinFun (n : ℕ) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∏ i : Fin n, x i

/-- Definitional unfolding of `BooleanFunction.andFinFun`. -/
lemma andFinFun_def (n : ℕ) (x : Fin n → ZMod 2) :
    andFinFun n x = ∏ i : Fin n, x i := rfl

/-- For $1 \le n$, the Ben-Or–Linial influence of the full variable set on
`BooleanFunction.andFinFun` equals $1$. -/
theorem benOrLinialInf_andFinFun_univ (n : ℕ) (hn : 1 ≤ n) :
    benOrLinialInf (andFinFun n) Finset.univ = 1 := by
  rw [benOrLinialInf_univ_eq_one_iff_nonconst]
  rintro ⟨c, hc⟩
  have h0 : andFinFun n (fun _ ↦ 0) = 0 := by
    rw [andFinFun_def]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
  have h1 : andFinFun n (fun _ ↦ 1) = 1 := by
    rw [andFinFun_def]
    simp
  have heq : (0 : ZMod 2) = 1 := by rw [← h0, ← h1, hc _, hc _]
  exact zero_ne_one heq

/-- For $1 \le n$, the auto-correlation influence of the full variable set on
`BooleanFunction.andFinFun` equals $1 - (1 - 2^{-(n-1)})^2$. -/
theorem setInf_andFinFun_univ (n : ℕ) (hn : 1 ≤ n) :
    setInf (andFinFun n) Finset.univ = 1 - (1 - 1 / (2 : ℝ) ^ (n - 1)) ^ 2 := by
  have heq : andFinFun n = fun x : Fin n → ZMod 2 ↦ ∏ i : Fin n, x i :=
    funext fun x ↦ andFinFun_def n x
  rw [← tInf_card_eq_setInf_univ, tInf_card_eq_four_mul_zmodVar, four_mul_zmodVar_eq, heq,
    zmodWalshTransform_prod_zero_sq (by simpa [Fintype.card_fin] using hn), Fintype.card_fin]

/-- Balanced hybrid Boolean function
$f(x) = \prod_{i < t} x_i + \sum_{t \le i < n} x_i$ over $\mathrm{ZMod}\,2$, exhibiting the full
$0$-vs-$1$ gap between `BooleanFunction.setInf` and `BooleanFunction.benOrLinialInf` on a
balanced function. -/
def andXorBalancedFun (n t : ℕ) (x : Fin n → ZMod 2) : ZMod 2 :=
  (∏ i : {i : Fin n // i.1 < t}, x i.1) + ∑ i : {i : Fin n // t ≤ i.1}, x i.1

/-- Definitional unfolding of `BooleanFunction.andXorBalancedFun`. -/
lemma andXorBalancedFun_def (n t : ℕ) (x : Fin n → ZMod 2) :
    andXorBalancedFun n t x =
      (∏ i : {i : Fin n // i.1 < t}, x i.1) + ∑ i : {i : Fin n // t ≤ i.1}, x i.1 := rfl

private lemma card_filter_lt_eq {n t : ℕ} (htn : t ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < t).card = t := by
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < t).card = (Finset.range t).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro k hk
      have hkt : k < t := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hkt htn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma restrictZMod_andXorBalancedFun (n t : ℕ)
    (α : {i : Fin n // i ∉ Finset.univ.filter fun j : Fin n ↦ j.1 < t} → ZMod 2) :
    restrictZMod (andXorBalancedFun n t) (Finset.univ.filter fun j : Fin n ↦ j.1 < t) α =
      fun x ↦
        (∏ j : {i : Fin n // i ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < t}, x j) +
          ∑ i : {i : Fin n // t ≤ i.1},
            α ⟨i.1, by simp [Finset.mem_filter, not_lt.mpr i.2]⟩ := by
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < t
  let e : {i : Fin n // i.1 < t} ≃ {i : Fin n // i ∈ T} :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      invFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ext x
  rw [restrictZMod_apply, andXorBalancedFun_def]
  congr 1
  · rw [← Equiv.prod_comp e (fun j ↦ x j)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hiT : i.1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    simp [T, hiT, e]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiT : i.1 ∉ T := by simp [T, Finset.mem_filter, not_lt.mpr i.2]
    simp [T, hiT]

/-- For $t < n$, `BooleanFunction.andXorBalancedFun n t` is balanced. -/
theorem isZModBalanced_andXorBalancedFun (n t : ℕ) (htn : t < n) :
    IsZModBalanced (andXorBalancedFun n t) := by
  let j₀ : Fin n := ⟨t, htn⟩
  have hshift : ∀ x : Fin n → ZMod 2,
      andXorBalancedFun n t (x + singleOne j₀) = andXorBalancedFun n t x + 1 := by
    intro x
    rw [andXorBalancedFun_def, andXorBalancedFun_def]
    have hprod :
        (∏ i : {i : Fin n // i.1 < t}, (x + singleOne j₀) i.1) =
          ∏ i : {i : Fin n // i.1 < t}, x i.1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : i.1 ≠ j₀ := by
        intro heq
        have hlt : i.1.1 < t := i.2
        rw [heq] at hlt
        exact Nat.lt_irrefl t hlt
      simp [Pi.add_apply, singleOne_apply_ne hne]
    have hsum :
        (∑ i : {i : Fin n // t ≤ i.1}, (x + singleOne j₀) i.1) =
          (∑ i : {i : Fin n // t ≤ i.1}, x i.1) + 1 := by
      simp_rw [Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨j₀, le_rfl⟩]
      · simp [singleOne_apply_same]
      · intro i _ hi
        have hne : i.1 ≠ j₀ := fun heq ↦ hi (Subtype.ext heq)
        simp [singleOne_apply_ne hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hprod, hsum, add_assoc]
  have hwalsh_shift :
      zmodWalshTransform (fun x ↦ andXorBalancedFun n t (x + singleOne j₀)) 0 =
        zmodWalshTransform (andXorBalancedFun n t) 0 := by
    rw [zmodWalshTransform_apply, zmodFourier_apply, zmodWalshTransform_apply, zmodFourier_apply]
    congr 1
    simp_rw [dotProduct_zero, zmod2Sign_zero, mul_one]
    convert Equiv.sum_comp (Equiv.addRight (singleOne j₀))
      (fun x ↦ zmod2Sign (andXorBalancedFun n t x))
    · rfl
  have hwalsh_neg :
      zmodWalshTransform (fun x ↦ andXorBalancedFun n t (x + singleOne j₀)) 0 =
        -zmodWalshTransform (andXorBalancedFun n t) 0 := by
    have hfun : (fun x ↦ andXorBalancedFun n t (x + singleOne j₀)) =
        fun x ↦ andXorBalancedFun n t x + 1 := funext hshift
    rw [hfun, zmodWalshTransform_add_const, zmod2Sign_one, neg_one_mul]
  rw [isZModBalanced_iff]
  linarith

/-- For $1 \le t \le n$, the Ben-Or–Linial influence of `{i : Fin n | i < t}` on
`BooleanFunction.andXorBalancedFun n t` equals $1$. -/
theorem benOrLinialInf_andXorBalancedFun (n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    benOrLinialInf (andXorBalancedFun n t) (Finset.univ.filter fun i : Fin n ↦ i.1 < t) = 1 := by
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < t
  have hi₀ : (⟨0, lt_of_lt_of_le ht htn⟩ : Fin n) ∈ T := by
    simpa [T, Finset.mem_filter] using Nat.pos_of_ne_zero (by omega)
  rw [benOrLinialInf_eq_one_iff_forall_restrictZMod_nonconst]
  intro α
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  rw [restrictZMod_andXorBalancedFun]
  dsimp only
  have hprod0 : (∏ j : {i : Fin n // i ∈ T}, (0 : ZMod 2)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨⟨0, lt_of_lt_of_le ht htn⟩, hi₀⟩) rfl
  have hprod1 : (∏ j : {i : Fin n // i ∈ T}, (1 : ZMod 2)) = 1 := by simp
  rw [hprod0, hprod1, zero_add]
  intro heq
  have h01 : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2)
        = (∑ i : {i : Fin n // t ≤ i.1},
            α ⟨i.1, by simp [Finset.mem_filter, not_lt.mpr i.2]⟩) -
          (∑ i : {i : Fin n // t ≤ i.1},
            α ⟨i.1, by simp [Finset.mem_filter, not_lt.mpr i.2]⟩) := (sub_self _).symm
      _ = (1 + ∑ i : {i : Fin n // t ≤ i.1},
            α ⟨i.1, by simp [Finset.mem_filter, not_lt.mpr i.2]⟩) -
          (∑ i : {i : Fin n // t ≤ i.1},
            α ⟨i.1, by simp [Finset.mem_filter, not_lt.mpr i.2]⟩) := by rw [← heq]
      _ = 1 := add_sub_cancel_right _ _
  exact zero_ne_one h01

/-- For $1 \le t \le n$, the auto-correlation influence of `{i : Fin n | i < t}` on
`BooleanFunction.andXorBalancedFun n t` equals $1 - (1 - 2^{-(t - 1)})^2$. -/
theorem setInf_andXorBalancedFun (n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    setInf (andXorBalancedFun n t) (Finset.univ.filter fun i : Fin n ↦ i.1 < t) =
      1 - (1 - 1 / (2 : ℝ) ^ (t - 1)) ^ 2 := by
  have hcard_coe :
      ∀ {inst : Fintype {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < t}},
        @Fintype.card {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < t} inst = t := by
    intro inst
    have heq :
        @Fintype.card {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < t} inst =
          (Finset.univ.filter fun i : Fin n ↦ i.1 < t).card := by
      convert Fintype.card_coe (Finset.univ.filter fun i : Fin n ↦ i.1 < t)
    rw [heq, card_filter_lt_eq htn]
  have hwalsh_const :
      ∀ α : {i : Fin n // i ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < t} → ZMod 2,
        zmodWalshTransform
            (restrictZMod (andXorBalancedFun n t) (Finset.univ.filter fun i : Fin n ↦ i.1 < t) α)
            0 ^ 2 =
          (1 - 1 / (2 : ℝ) ^ (t - 1)) ^ 2 := by
    intro α
    rw [restrictZMod_andXorBalancedFun, zmodWalshTransform_add_const, mul_pow,
      ← sq_abs (zmod2Sign _), abs_zmod2Sign, one_pow, one_mul,
      zmodWalshTransform_prod_zero_sq (by rw [hcard_coe]; exact ht), hcard_coe]
  have hpow :
      (2 : ℝ) ^ (Fintype.card (Fin n) - (Finset.univ.filter fun i : Fin n ↦ i.1 < t).card) ≠ 0 := by
    positivity
  rw [setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq]
  simp_rw [hwalsh_const]
  rw [Finset.sum_const, card_univ_subtype_notMem_cube, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]

end CoarseWitnesses

/-! ### Extremal Characterizations of $t$-Average Ben-Or–Linial Influence -/

section ExtremalTBenOrLinial

variable {ι : Type*} [Fintype ι]

/-- Characterization of maximal $t$-average Ben-Or–Linial influence: for $t \le |\iota|$,
$t\text{-}\mathcal{I}(f) = 1$ if and only if for every $t$-element subset $T \subseteq \iota$
and every assignment $\alpha$ outside $T$, the restriction $f_{\overline{T} \leftarrow \alpha}$
is non-constant. -/
theorem tBenOrLinialInf_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    tBenOrLinialInf f t = 1 ↔
      ∀ T : Finset ι, T.card = t →
        ∀ α : {i : ι // i ∉ T} → ZMod 2,
          ∃ x y : {i : ι // i ∈ T} → ZMod 2,
            restrictZMod f T α x ≠ restrictZMod f T α y := by
  let P := (Finset.univ : Finset ι).powersetCard t
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) := by
    exact_mod_cast Nat.choose_pos ht
  have hcardP : (P.card : ℝ) = (Nat.choose (Fintype.card ι) t : ℝ) := by
    dsimp [P]
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hsum1 : (P.card : ℝ) = ∑ _T ∈ P, (1 : ℝ) := by
    simp
  have hdiff :
      tBenOrLinialInf f t = 1 ↔ ∑ T ∈ P, (1 - benOrLinialInf f T) = 0 := by
    rw [tBenOrLinialInf_def, div_eq_one_iff_eq hchoose_pos.ne', ← hcardP, hsum1, eq_comm,
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦
    sub_nonneg.mpr (benOrLinialInf_le_one f T)]
  dsimp [P]
  simp_rw [sub_eq_zero, eq_comm (a := (1 : ℝ)), Finset.mem_powersetCard, Finset.subset_univ,
    true_and, benOrLinialInf_eq_one_iff_forall_restrictZMod_nonconst]

/-- Characterization of minimal $t$-average Ben-Or–Linial influence: for $1 \le t \le |\iota|$,
$t\text{-}\mathcal{I}(f) = 0$ if and only if $f$ is constant. -/
theorem tBenOrLinialInf_eq_zero_iff_const (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card ι) :
    tBenOrLinialInf f t = 0 ↔ ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = c := by
  constructor
  · intro h0
    have htinf0 : tInf f t = 0 :=
      le_antisymm (h0 ▸ tInf_le_tBenOrLinialInf f t) (tInf_nonneg f t)
    exact (tInf_eq_zero_iff_const f ht₁ ht₂).mp htinf0
  · rintro ⟨c, hc⟩
    rw [tBenOrLinialInf_def]
    have hsum0 : ∑ T ∈ (Finset.univ : Finset ι).powersetCard t, benOrLinialInf f T = 0 := by
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      rw [benOrLinialInf_eq_zero_iff_isDegenerateOn, isDegenerateOn_iff_eq_of_notMem]
      intro x y _
      rw [hc x, hc y]
    rw [hsum0, zero_div]

end ExtremalTBenOrLinial

end Papers.arxiv_2107_08676
