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

public import Papers.arxiv_2107_08676.Preliminaries

/-!
# Auto-Correlation Set-Variable Influence on Boolean Functions

Auto-correlation set-variable influence $\mathrm{inf}_f(T)$ and $t$-influence
$t\text{-}\mathrm{inf}(f)$, Walsh–Fourier spectral characterizations, restriction-variance
formulas, monotonicity, sub-additivity, extremal characterizations via degeneracy and
balancedness, and the Gangopadhyay–Stănică counterexample separating positivity from
non-degeneracy.

## Main declarations

- `Papers.arxiv_2107_08676.setInf`, `Papers.arxiv_2107_08676.setInf_def`,
  `Papers.arxiv_2107_08676.setInf_empty`, `Papers.arxiv_2107_08676.setInf_singleton`,
  `Papers.arxiv_2107_08676.setInf_add_const`,
  `Papers.arxiv_2107_08676.setInf_eq_two_pow_sum_gangopadhyayStanicaInf`: auto-correlation
  set-variable influence $\mathrm{inf}_f(T)$, empty/singleton/constant-shift evaluations, and
  expansion in terms of Gangopadhyay–Stănică influence.
- `Papers.arxiv_2107_08676.tInf`, `Papers.arxiv_2107_08676.tInf_def`,
  `Papers.arxiv_2107_08676.tInf_zero`,
  `Papers.arxiv_2107_08676.tInf_one_eq_totalVarInf_div_card`,
  `Papers.arxiv_2107_08676.tInf_card_eq_setInf_univ`, `Papers.arxiv_2107_08676.tInf_add_const`,
  `Papers.arxiv_2107_08676.tInf_nonneg`, `Papers.arxiv_2107_08676.tInf_le_one`: normalized
  $t$-influence and its boundary evaluations at $t = 0, 1, |\iota|$.
- `Papers.arxiv_2107_08676.setInf_eq_sum_walshTransform_sq`,
  `Papers.arxiv_2107_08676.setInf_eq_sum_not_disjoint_walshTransform_sq`: Walsh–Fourier
  characterization of $\mathrm{inf}_f(T)$ as the total squared spectral weight on frequencies
  meeting $T$.
- `Papers.arxiv_2107_08676.setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq`,
  `Papers.arxiv_2107_08676.setInf_eq_four_div_two_pow_sum_zmodVar_restrictZMod`,
  `Papers.arxiv_2107_08676.setInf_eq_zpow_sum_zmodVar_restrictZMod`: subfunction zero-frequency
  Walsh and average restriction-variance formulas for $\mathrm{inf}_f(T)$.
- `Papers.arxiv_2107_08676.setInf_nonneg`, `Papers.arxiv_2107_08676.setInf_le_one`,
  `Papers.arxiv_2107_08676.setInf_eq_zero_iff_isDegenerateOn`,
  `Papers.arxiv_2107_08676.setInf_eq_one_iff_forall_restrictZMod_balanced`,
  `Papers.arxiv_2107_08676.setInf_mono`, `Papers.arxiv_2107_08676.setInf_le_setInf_union_left`,
  `Papers.arxiv_2107_08676.setInf_le_setInf_union_right`,
  `Papers.arxiv_2107_08676.setInf_union_eq`, `Papers.arxiv_2107_08676.setInf_union_le_add`:
  $[0, 1]$-boundedness, zero/one characterizations via degeneracy and subfunction balancedness,
  monotonicity, and sub-additivity.
- `Papers.arxiv_2107_08676.gsCounterexampleFun`, `Papers.arxiv_2107_08676.gsCounterexampleFun_def`,
  `Papers.arxiv_2107_08676.gangopadhyayStanicaInf_gsCounterexampleFun_eq_zero`,
  `Papers.arxiv_2107_08676.not_isDegenerateOn_gsCounterexampleFun`,
  `Papers.arxiv_2107_08676.setInf_gsCounterexampleFun_pos`: four-variable witness showing
  $\mathcal{J}_f(\{2, 3\}) = 0$ while $f$ is non-degenerate on $\{2, 3\}$ and
  $\mathrm{inf}_f(\{2, 3\}) > 0$.

## Source correspondence

- `output.tex`: Section `\label{sec-inf-set}`:
  - `\eqref{eqn-inf-set}` and line 395: `Papers.arxiv_2107_08676.setInf`,
    `Papers.arxiv_2107_08676.setInf_def`, `Papers.arxiv_2107_08676.setInf_empty`,
    `Papers.arxiv_2107_08676.setInf_singleton`, `Papers.arxiv_2107_08676.setInf_add_const`,
    `Papers.arxiv_2107_08676.setInf_eq_two_pow_sum_gangopadhyayStanicaInf`.
  - `\eqref{eqn-t-inf}`: `Papers.arxiv_2107_08676.tInf`, `Papers.arxiv_2107_08676.tInf_def`,
    `Papers.arxiv_2107_08676.tInf_one_eq_totalVarInf_div_card`,
    `Papers.arxiv_2107_08676.tInf_card_eq_setInf_univ`, `Papers.arxiv_2107_08676.tInf_add_const`.
  - Theorem `\label{thm-inf-fourier}` (`\eqref{eqn-inf-fourier}`):
    `Papers.arxiv_2107_08676.setInf_eq_sum_walshTransform_sq`,
    `Papers.arxiv_2107_08676.setInf_eq_sum_not_disjoint_walshTransform_sq`.
  - Theorem `\label{thm-inf-ac-exp}` (`\eqref{eqn-inf-ac-exp}`):
    `Papers.arxiv_2107_08676.setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq`.
  - Corollary `\label{cor-inf-ac-exp}` (`\eqref{eqn-inf-ac-exp-var}`):
    `Papers.arxiv_2107_08676.setInf_eq_zpow_sum_zmodVar_restrictZMod`,
    `Papers.arxiv_2107_08676.setInf_eq_four_div_two_pow_sum_zmodVar_restrictZMod`.
  - Theorem `\label{thm-inf-basic}`: `Papers.arxiv_2107_08676.setInf_nonneg`,
    `Papers.arxiv_2107_08676.setInf_le_one`,
    `Papers.arxiv_2107_08676.setInf_eq_zero_iff_isDegenerateOn`,
    `Papers.arxiv_2107_08676.setInf_eq_one_iff_forall_restrictZMod_balanced`,
    `Papers.arxiv_2107_08676.setInf_le_setInf_union_right`,
    `Papers.arxiv_2107_08676.setInf_le_setInf_union_left`, `Papers.arxiv_2107_08676.setInf_mono`,
    `Papers.arxiv_2107_08676.setInf_union_eq`, `Papers.arxiv_2107_08676.setInf_union_le_add`.
  - Remark `\label{rem-GS}`: `Papers.arxiv_2107_08676.gsCounterexampleFun`,
    `Papers.arxiv_2107_08676.gangopadhyayStanicaInf_gsCounterexampleFun_eq_zero`,
    `Papers.arxiv_2107_08676.not_isDegenerateOn_gsCounterexampleFun`,
    `Papers.arxiv_2107_08676.setInf_gsCounterexampleFun_pos`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma card_subtype_notMem_cube (ι : Type*) [Fintype ι] (T : Finset ι) :
    Fintype.card ({i : ι // i ∉ T} → ZMod 2) = 2 ^ (Fintype.card ι - T.card) := by
  classical
  rw [← @Nat.card_eq_fintype_card _ (instFintypeZModCube (κ := {i : ι // i ∉ T})), Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, @Nat.card_eq_fintype_card _ (Subtype.fintype (· ∉ T)),
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Scoped decidability for `((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty` without
requiring `[DecidableEq ι]`. -/
scoped instance (priority := 900) instDecidableInterZModVecSupportNonempty
    {ι : Type*} [Fintype ι] (u : ι → ZMod 2) (T : Finset ι) :
    Decidable (((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty) := by
  classical exact inferInstance

/-- Scoped decidability for `Disjoint (zmodVecSupport u) T` without requiring
`[DecidableEq ι]`. -/
scoped instance (priority := 900) instDecidableDisjointZModVecSupport
    {ι : Type*} [Fintype ι] (u : ι → ZMod 2) (T : Finset ι) :
    Decidable (Disjoint (zmodVecSupport u) T) := by
  classical exact inferInstance

/-! ### Auto-Correlation Set-Variable Influence and $t$-Influence -/

section SetAndTInfluence

variable {ι : Type*} [Fintype ι]

/-- Auto-correlation influence of a set of variables $T \subseteq \iota$ on a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$:
$\mathrm{inf}_f(T) = 1 - 2^{-|T|} \sum_{\alpha \le \chi_T} C_f(\alpha)$. -/
def setInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ :=
  1 - ((2 : ℝ) ^ T.card)⁻¹ *
    ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
      zmodAutoCorr f α

/-- Definitional unfolding of `BooleanFunction.setInf`. -/
lemma setInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      1 - ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
          zmodAutoCorr f α := rfl

/-- Auto-correlation influence of the empty coordinate set vanishes. -/
@[simp] theorem setInf_empty (f : (ι → ZMod 2) → ZMod 2) :
    setInf f ∅ = 0 := by
  have hfilt :
      Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec (∅ : Finset ι))) = {0} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      coordLE_chiVec_iff_forall_notMem, Finset.notMem_empty, not_false_eq_true, forall_true_left]
    exact funext_iff.symm
  rw [setInf_def, hfilt, Finset.sum_singleton, zmodAutoCorr_zero, Finset.card_empty]
  norm_num

/-- On a singleton coordinate set $\{i\}$, auto-correlation set influence agrees with
`BooleanFunction.singleVarInf`. -/
theorem setInf_singleton (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    setInf f {i} = singleVarInf f i := by
  have hne : (0 : ι → ZMod 2) ≠ singleOne i := by
    intro h
    have hi := congrFun h i
    simp [singleOne_apply_same] at hi
  have hfilt :
      Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec {i})) =
        {0, singleOne i} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, coordLE_chiVec_iff_forall_notMem, Finset.mem_singleton]
    constructor
    · intro h
      rcases zmod2_eq_zero_or_one (α i) with h0 | h1
      · refine Or.inl (funext fun j ↦ ?_)
        by_cases hj : j = i
        · exact hj ▸ h0
        · exact h j hj
      · refine Or.inr (funext fun j ↦ ?_)
        by_cases hj : j = i
        · rw [hj, h1, singleOne_apply_same]
        · rw [h j hj, singleOne_apply_ne hj]
    · rintro (rfl | rfl) j hj
      · rfl
      · exact singleOne_apply_ne hj
  rw [setInf_def, hfilt, Finset.sum_pair hne, zmodAutoCorr_zero, Finset.card_singleton,
    singleVarInf_eq_half_one_sub_zmodAutoCorr]
  ring

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.setInf` invariant. -/
theorem setInf_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) (T : Finset ι) :
    setInf (fun x ↦ f x + c) T = setInf f T := by
  simp_rw [setInf_def, zmodAutoCorr_apply, autoCorrG_add_const]

/-- Expansion of `BooleanFunction.setInf` in terms of Gangopadhyay–Stănică set influences over
all subsets $S \subseteq T$:
$\mathrm{inf}_f(T) = 2^{1 - |T|} \sum_{S \subseteq T} \mathcal{J}_f(S)$. -/
theorem setInf_eq_two_pow_sum_gangopadhyayStanicaInf
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      (2 : ℝ) ^ ((1 : ℤ) - (T.card : ℤ)) *
        ∑ S ∈ T.powerset, gangopadhyayStanicaInf f S := by
  have hsum_eq :
      (∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
          zmodAutoCorr f α) =
        ∑ S ∈ T.powerset, zmodAutoCorr f (chiVec S) := by
    refine (Finset.sum_bij (fun S _ ↦ chiVec S) ?_ ?_ ?_ ?_).symm
    · intro S hS
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, chiVec_coordLE_chiVec_iff.mpr (Finset.mem_powerset.mp hS)⟩
    · intro _ _ _ _ h
      exact chiVec_inj h
    · intro α hα
      refine ⟨zmodVecSupport α, Finset.mem_powerset.mpr ?_, chiVec_zmodVecSupport α⟩
      exact coordLE_chiVec_iff_subset.mp (Finset.mem_filter.mp hα).2
    · intro _ _
      rfl
  have hgs : ∀ S : Finset ι, zmodAutoCorr f (chiVec S) = 1 - 2 * gangopadhyayStanicaInf f S := by
    intro S
    rw [gangopadhyayStanicaInf_eq_half_one_sub_zmodAutoCorr]
    ring
  rw [setInf_def, hsum_eq]
  simp_rw [hgs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ T.card ≠ 0 := by positivity
  have hzpow : (2 : ℝ) ^ ((1 : ℤ) - (T.card : ℤ)) = 2 * ((2 : ℝ) ^ T.card)⁻¹ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, div_eq_mul_inv]
  rw [hzpow]
  field_simp [hpow]
  ring

/-- Normalized $t$-influence of a Boolean function $f : (\iota \to \mathrm{ZMod}\,2) \to
\mathrm{ZMod}\,2$:
$t\text{-}\mathrm{inf}(f) = \binom{|\iota|}{t}^{-1} \sum_{T \subseteq \iota,\, |T| = t}
\mathrm{inf}_f(T)$. -/
def tInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) /
    (Nat.choose (Fintype.card ι) t : ℝ)

/-- Definitional unfolding of `BooleanFunction.tInf`. -/
lemma tInf_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tInf f t =
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) /
        (Nat.choose (Fintype.card ι) t : ℝ) := rfl

/-- Zero-order $t$-influence vanishes for every Boolean function. -/
@[simp] theorem tInf_zero (f : (ι → ZMod 2) → ZMod 2) :
    tInf f 0 = 0 := by
  simp [tInf_def]

/-- For every finite coordinate type $\iota$, $1$-influence equals total individual-variable
influence divided by $|\iota|$ (with both sides equal to $0$ when $\iota$ is empty). -/
theorem tInf_one_eq_totalVarInf_div_card (f : (ι → ZMod 2) → ZMod 2) :
    tInf f 1 = totalVarInf f / (Fintype.card ι : ℝ) := by
  have hsum :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard 1, setInf f T) = totalVarInf f := by
    rw [Finset.powersetCard_one, Finset.sum_map, totalVarInf_def]
    exact Finset.sum_congr rfl fun i _ ↦ setInf_singleton f i
  rw [tInf_def, hsum, Nat.choose_one_right]

/-- Full-order $|\iota|$-influence equals `BooleanFunction.setInf` on the full coordinate set
`Finset.univ`. -/
theorem tInf_card_eq_setInf_univ (f : (ι → ZMod 2) → ZMod 2) :
    tInf f (Fintype.card ι) = setInf f Finset.univ := by
  rw [tInf_def, ← Finset.card_univ (α := ι), Finset.powersetCard_self, Finset.sum_singleton,
    Nat.choose_self, Nat.cast_one, div_one]

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.tInf` invariant. -/
theorem tInf_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) (t : ℕ) :
    tInf (fun x ↦ f x + c) t = tInf f t := by
  simp_rw [tInf_def, setInf_add_const]

/-! ### Walsh–Fourier and Restriction-Variance Characterizations -/

/-- Walsh–Fourier characterization of set-variable influence: for every subset $T \subseteq \iota$,
$\mathrm{inf}_f(T) = \sum_{u : \mathrm{supp}(u) \cap T \ne \emptyset} W_f(u)^2$. -/
theorem setInf_eq_sum_walshTransform_sq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      ∑ u ∈ Finset.univ.filter
          (fun u : ι → ZMod 2 ↦ ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty),
        zmodWalshTransform f u ^ 2 := by
  rw [setInf_def, ← sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq f T,
    ← sum_zmodWalshTransform_sq f]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → ZMod 2))
    (fun u ↦ coordLE u (chiVec (complFinset T))) (fun u ↦ zmodWalshTransform f u ^ 2)
  have hfilt :
      Finset.univ.filter (fun u : ι → ZMod 2 ↦ ¬ coordLE u (chiVec (complFinset T))) =
        Finset.univ.filter
          (fun u : ι → ZMod 2 ↦ ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_coordLE_chiVec_complFinset_iff
  rw [← hfilt]
  linarith

/-- Walsh–Fourier characterization of set-variable influence expressed via `¬ Disjoint`:
for every $T \subseteq \iota$,
$\mathrm{inf}_f(T) = \sum_{u : \neg \mathrm{Disjoint}(\mathrm{supp}(u), T)} W_f(u)^2$. -/
theorem setInf_eq_sum_not_disjoint_walshTransform_sq (f : (ι → ZMod 2) → ZMod 2)
    (T : Finset ι) :
    setInf f T =
      ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ ¬ Disjoint (zmodVecSupport u) T),
        zmodWalshTransform f u ^ 2 := by
  rw [setInf_eq_sum_walshTransform_sq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [not_disjoint_zmodVecSupport_iff, not_coordLE_chiVec_complFinset_iff]

/-- Restriction zero-frequency Walsh characterization of set-variable influence: for every
$T \subseteq \iota$,
$\mathrm{inf}_f(T) = 1 - 2^{-(|\iota| - |T|)}
\sum_{\alpha} W_{f_{\overline{T} \leftarrow \alpha}}(0)^2$. -/
theorem setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      1 - ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ α : {i : ι // i ∉ T} → ZMod 2,
          zmodWalshTransform (restrictZMod f T α) 0 ^ 2 := by
  rw [setInf_def, ← sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq f T,
    sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq_eq_restrict f T]

/-- Average restriction-variance characterization of set-variable influence in fraction form:
for every $T \subseteq \iota$,
$\mathrm{inf}_f(T) = \frac{4}{2^{|\iota| - |T|}} \sum_{\alpha}
\mathrm{Var}(f_{\overline{T} \leftarrow \alpha})$. -/
theorem setInf_eq_four_div_two_pow_sum_zmodVar_restrictZMod
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      4 / (2 : ℝ) ^ (Fintype.card ι - T.card) *
        ∑ α : {i : ι // i ∉ T} → ZMod 2, zmodVar (restrictZMod f T α) := by
  have hcard : Fintype.card ({i : ι // i ∉ T} → ZMod 2) = 2 ^ (Fintype.card ι - T.card) :=
    card_subtype_notMem_cube ι T
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  have hone :
      (1 : ℝ) = ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ _α : {i : ι // i ∉ T} → ZMod 2, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ hpow]
  rw [setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq]
  conv_lhs => rw [hone]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hvar :
      (∑ α : {i : ι // i ∉ T} → ZMod 2, (1 - zmodWalshTransform (restrictZMod f T α) 0 ^ 2)) =
        4 * ∑ α : {i : ι // i ∉ T} → ZMod 2, zmodVar (restrictZMod f T α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ (four_mul_zmodVar_eq (restrictZMod f T α)).symm
  rw [hvar]
  ring

/-- Average restriction-variance characterization of set-variable influence with integer exponent:
for every $T \subseteq \iota$,
$\mathrm{inf}_f(T) = (2^{|\iota| - 2 - |T|})^{-1} \sum_{\alpha}
\mathrm{Var}(f_{\overline{T} \leftarrow \alpha})$. -/
theorem setInf_eq_zpow_sum_zmodVar_restrictZMod
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2 - (T.card : ℤ)))⁻¹ *
        ∑ α : {i : ι // i ∉ T} → ZMod 2, zmodVar (restrictZMod f T α) := by
  rw [setInf_eq_four_div_two_pow_sum_zmodVar_restrictZMod]
  have hle : (T.card : ℤ) ≤ (Fintype.card ι : ℤ) := Int.ofNat_le.mpr (Finset.card_le_univ T)
  have hexp :
      ((Fintype.card ι : ℤ) - 2 - (T.card : ℤ)) =
        ((Fintype.card ι - T.card : ℕ) : ℤ) - (2 : ℤ) := by
    omega
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hcoef :
      ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2 - (T.card : ℤ)))⁻¹ =
        4 / (2 : ℝ) ^ (Fintype.card ι - T.card) := by
    rw [hexp, zpow_sub₀ h2ne, zpow_natCast, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, inv_div]
  rw [hcoef]

/-! ### Basic Properties: Bounds, Degeneracy, Balancedness, Monotonicity, Sub-Additivity -/

/-- Set-variable influence is always nonnegative. -/
theorem setInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    0 ≤ setInf f T := by
  rw [setInf_eq_sum_walshTransform_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Set-variable influence is at most $1$. -/
theorem setInf_le_one (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T ≤ 1 := by
  rw [setInf_eq_sum_walshTransform_sq, ← sum_zmodWalshTransform_sq f]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of $t$-influence for all $t \in \mathbb{N}$. -/
theorem tInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    0 ≤ tInf f t :=
  div_nonneg (Finset.sum_nonneg fun T _ ↦ setInf_nonneg f T) (Nat.cast_nonneg _)

/-- $t$-influence is at most $1$ for all $t \in \mathbb{N}$. -/
theorem tInf_le_one (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tInf f t ≤ 1 := by
  rw [tInf_def]
  have hsum :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) ≤
        (Nat.choose (Fintype.card ι) t : ℝ) := by
    calc (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T)
        ≤ ∑ _T ∈ (Finset.univ : Finset ι).powersetCard t, (1 : ℝ) :=
          Finset.sum_le_sum fun T _ ↦ setInf_le_one f T
      _ = (Nat.choose (Fintype.card ι) t : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]
  by_cases h0 : (Nat.choose (Fintype.card ι) t : ℝ) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    exact (div_le_one hpos).mpr hsum

/-- Set-variable influence $\mathrm{inf}_f(T)$ vanishes if and only if $f$ is degenerate on $T$. -/
theorem setInf_eq_zero_iff_isDegenerateOn (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T = 0 ↔ IsDegenerateOn f T := by
  let s : Finset (ι → ZMod 2) := Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T))
  have hs_card : (s.card : ℝ) = (2 : ℝ) ^ T.card := by
    dsimp [s]
    rw [pow_card_eq_card_coordLE_chiVec, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ T.card ≠ 0 := by positivity
  rw [setInf_def, sub_eq_zero, eq_comm, inv_mul_eq_one₀ hpow, ← hs_card]
  change ((s.card : ℝ) = ∑ α ∈ s, zmodAutoCorr f α) ↔ IsDegenerateOn f T
  have hsum_zero :
      ((s.card : ℝ) = ∑ α ∈ s, zmodAutoCorr f α) ↔
        ∑ α ∈ s, (1 - zmodAutoCorr f α) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_eq_zero]
  rw [hsum_zero, Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
      sub_nonneg.mpr (abs_le.mp (abs_zmodAutoCorr_le_one f α)).2]
  simp_rw [sub_eq_zero, s, Finset.mem_filter, Finset.mem_univ, true_and,
    isDegenerateOn_iff_forall_coordLE_zmodAutoCorr_eq_one]
  exact ⟨fun h γ hγ ↦ (h γ hγ).symm, fun h γ hγ ↦ (h γ hγ).symm⟩

/-- Set-variable influence $\mathrm{inf}_f(T)$ attains its maximum value $1$ if and only if every
restriction $f_{\overline{T} \leftarrow \alpha}$ is balanced. -/
theorem setInf_eq_one_iff_forall_restrictZMod_balanced
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T = 1 ↔
      ∀ α : {i : ι // i ∉ T} → ZMod 2, IsZModBalanced (restrictZMod f T α) := by
  have hpow : ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ ≠ 0 := by positivity
  rw [setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq, sub_eq_self, mul_eq_zero,
    or_iff_right hpow, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp_rw [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, isZModBalanced_iff]

/-- Monotonicity of set-variable influence: if $S \subseteq T$, then
$\mathrm{inf}_f(S) \le \mathrm{inf}_f(T)$. -/
theorem setInf_mono (f : (ι → ZMod 2) → ZMod 2) {S T : Finset ι} (hST : S ⊆ T) :
    setInf f S ≤ setInf f T := by
  rw [setInf_eq_sum_walshTransform_sq, setInf_eq_sum_walshTransform_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hu.2 with ⟨i, hiU, hiS⟩
  exact ⟨i, hiU, hST hiS⟩

/-- Monotonicity with respect to union on the left:
$\mathrm{inf}_f(S) \le \mathrm{inf}_f(S \cup T)$. -/
theorem setInf_le_setInf_union_left [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    setInf f S ≤ setInf f (S ∪ T) :=
  setInf_mono f Finset.subset_union_left

/-- Monotonicity with respect to union on the right:
$\mathrm{inf}_f(T) \le \mathrm{inf}_f(S \cup T)$. -/
theorem setInf_le_setInf_union_right [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    setInf f T ≤ setInf f (S ∪ T) :=
  setInf_mono f Finset.subset_union_right

/-- Exact inclusion–exclusion formula for set-variable influence of a union:
$\mathrm{inf}_f(S \cup T) = \mathrm{inf}_f(S) + \mathrm{inf}_f(T) -
\sum_{u : \mathrm{supp}(u) \cap S \ne \emptyset \ne \mathrm{supp}(u) \cap T} W_f(u)^2$. -/
theorem setInf_union_eq [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    setInf f (S ∪ T) =
      setInf f S + setInf f T -
        ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦
            ((zmodVecSupport u : Set ι) ∩ (S : Set ι)).Nonempty ∧
              ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty),
          zmodWalshTransform f u ^ 2 := by
  let A : Finset (ι → ZMod 2) := Finset.univ.filter
    (fun u : ι → ZMod 2 ↦ ((zmodVecSupport u : Set ι) ∩ (S : Set ι)).Nonempty)
  let B : Finset (ι → ZMod 2) := Finset.univ.filter
    (fun u : ι → ZMod 2 ↦ ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty)
  have hunion :
      Finset.univ.filter (fun u : ι → ZMod 2 ↦
          ((zmodVecSupport u : Set ι) ∩ ((S ∪ T : Finset ι) : Set ι)).Nonempty) =
        A ∪ B := by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiU, hiST⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hiST) with hiS | hiT
      · exact Or.inl ⟨i, hiU, hiS⟩
      · exact Or.inr ⟨i, hiU, hiT⟩
    · rintro (⟨i, hiU, hiS⟩ | ⟨i, hiU, hiT⟩)
      · exact ⟨i, hiU, Finset.mem_union_left T hiS⟩
      · exact ⟨i, hiU, Finset.mem_union_right S hiT⟩
  have hinter :
      A ∩ B =
        Finset.univ.filter (fun u : ι → ZMod 2 ↦
          ((zmodVecSupport u : Set ι) ∩ (S : Set ι)).Nonempty ∧
            ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty) := by
    ext u
    simp [A, B]
  have hsum := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun u ↦ zmodWalshTransform f u ^ 2)
  have hsum_inter :
      ∑ u ∈ A ∩ B, zmodWalshTransform f u ^ 2 =
        ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦
            ((zmodVecSupport u : Set ι) ∩ (S : Set ι)).Nonempty ∧
              ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty),
          zmodWalshTransform f u ^ 2 :=
    Finset.sum_congr hinter fun _ _ ↦ rfl
  rw [setInf_eq_sum_walshTransform_sq f (S ∪ T), setInf_eq_sum_walshTransform_sq f S,
    setInf_eq_sum_walshTransform_sq f T,
    Subsingleton.elim (instFintypeZModCube (κ := ι)) Pi.instFintype, hunion, ← hsum_inter]
  change ∑ u ∈ A ∪ B, zmodWalshTransform f u ^ 2 =
    ∑ u ∈ A, zmodWalshTransform f u ^ 2 + ∑ u ∈ B, zmodWalshTransform f u ^ 2 -
      ∑ u ∈ A ∩ B, zmodWalshTransform f u ^ 2
  linarith

/-- Sub-additivity of set-variable influence:
$\mathrm{inf}_f(S \cup T) \le \mathrm{inf}_f(S) + \mathrm{inf}_f(T)$. -/
theorem setInf_union_le_add [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    setInf f (S ∪ T) ≤ setInf f S + setInf f T := by
  rw [setInf_union_eq]
  have hnonneg :
      0 ≤ ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦
          ((zmodVecSupport u : Set ι) ∩ (S : Set ι)).Nonempty ∧
            ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty),
        zmodWalshTransform f u ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end SetAndTInfluence

/-! ### Gangopadhyay–Stănică Counterexample Witness -/

section GSCounterexample

/-- Four-variable counterexample $f(X_0, X_1, X_2, X_3) = (1 + X_0) X_1 (X_2 + X_3)$ showing that
Gangopadhyay–Stănică influence can vanish on a non-degenerate coordinate set. -/
def gsCounterexampleFun (x : Fin 4 → ZMod 2) : ZMod 2 :=
  (1 + x 0) * x 1 * (x 2 + x 3)

/-- Definitional unfolding of `BooleanFunction.gsCounterexampleFun`. -/
lemma gsCounterexampleFun_def (x : Fin 4 → ZMod 2) :
    gsCounterexampleFun x = (1 + x 0) * x 1 * (x 2 + x 3) := rfl

/-- The Gangopadhyay–Stănică influence of `{2, 3}` on `BooleanFunction.gsCounterexampleFun`
is zero. -/
theorem gangopadhyayStanicaInf_gsCounterexampleFun_eq_zero :
    gangopadhyayStanicaInf gsCounterexampleFun {2, 3} = 0 := by
  have hinv : ∀ x : Fin 4 → ZMod 2,
      gsCounterexampleFun x = gsCounterexampleFun (x + chiVec {2, 3}) := by
    intro x
    have h0 : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
    have h1 : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
    have h2 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
    have h3 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
    simp only [gsCounterexampleFun_def, Pi.add_apply, chiVec_apply_mem h0, chiVec_apply_mem h1,
      chiVec_apply_notMem h2, chiVec_apply_notMem h3, add_zero]
    rw [show x 2 + 1 + (x 3 + 1) = x 2 + x 3 + ((1 : ZMod 2) + 1) by ring,
      show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
  rw [gangopadhyayStanicaInf_eq_half_one_sub_zmodAutoCorr,
    (zmodAutoCorr_eq_one_iff gsCounterexampleFun (chiVec {2, 3})).mpr hinv]
  norm_num

/-- `BooleanFunction.gsCounterexampleFun` is not degenerate on `{2, 3}`. -/
theorem not_isDegenerateOn_gsCounterexampleFun :
    ¬ IsDegenerateOn gsCounterexampleFun {2, 3} := by
  rw [isDegenerateOn_iff_eq_of_notMem]
  intro hdeg
  let x : Fin 4 → ZMod 2 := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0
  let y : Fin 4 → ZMod 2 := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
  have hagree : ∀ i : Fin 4, i ∉ ({2, 3} : Finset (Fin 4)) → x i = y i := by
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact absurd (by decide : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4))) hi
    · exact absurd (by decide : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4))) hi
  have heq := hdeg x y hagree
  have hx : gsCounterexampleFun x = 0 := by decide
  have hy : gsCounterexampleFun y = 1 := by decide
  rw [hx, hy] at heq
  exact zero_ne_one heq

/-- Auto-correlation set-variable influence of `{2, 3}` on `BooleanFunction.gsCounterexampleFun`
is strictly positive. -/
theorem setInf_gsCounterexampleFun_pos :
    0 < setInf gsCounterexampleFun {2, 3} := by
  have hne : setInf gsCounterexampleFun {2, 3} ≠ 0 := by
    rw [ne_eq, setInf_eq_zero_iff_isDegenerateOn]
    exact not_isDegenerateOn_gsCounterexampleFun
  exact lt_of_le_of_ne (setInf_nonneg gsCounterexampleFun {2, 3}) hne.symm

end GSCounterexample

end Papers.arxiv_2107_08676
