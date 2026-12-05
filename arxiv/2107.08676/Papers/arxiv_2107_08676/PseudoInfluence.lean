module
/- Source paper attribution (adapted work):
   Adapted from Aniruddha Biswas, Palash Sarkar (https://arxiv.org/abs/2107.08676); copyright
   (c) 2021 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import Papers.arxiv_2107_08676.SetInfluence
/-!
# Pseudo-Influence and Tal's Set-Variable Influence on Boolean Functions

Pseudo-influence $\mathrm{PI}_f(T)$ and $t$-pseudo-influence $t\text{-}\mathrm{PI}(f)$,
Walsh–Fourier spectral characterizations, monotonicity, non-degeneracy vs. vanishing witnesses,
sub-additivity via anti-monotonicity (refuting Remark `\label{rem-PI}`), comparison with
auto-correlation influence $\mathrm{inf}_f(T)$, extremal characterizations via affine-all-ones and
resilient functions (repairing Theorem `\label{thm-max-t-PI}` item 1), identification with Tal's
influence $J_f(T)$, and repaired unnormalized Tal Lemmas 31 and 34 with compiling counterexamples
to the mis-normalized statements in `output.tex`.

## Main declarations

- `Papers.arxiv_2107_08676.pseudoInf`, `pseudoInf_def`, `pseudoInf_empty`, `pseudoInf_singleton`,
  `pseudoInf_add_const`, `gangopadhyayStanicaInf_singleton`: pseudo-influence $\mathrm{PI}_f(T)$,
  boundary/shift evaluations, and singleton agreement for Gangopadhyay–Stănică influence.
- `Papers.arxiv_2107_08676.tPseudoInf`, `tPseudoInf_def`, `tPseudoInf_zero`,
  `tPseudoInf_one_eq_totalVarInf_div_card`, `tPseudoInf_card_eq_pseudoInf_univ`,
  `tPseudoInf_add_const`: normalized $t$-pseudo-influence and boundary evaluations.
- `Papers.arxiv_2107_08676.pseudoInf_eq_sum_walshTransform_sq`,
  `pseudoInf_eq_sum_subset_walshTransform_sq`, `tPseudoInf_eq_sum_zmodFourierLevelWeight`:
  Walsh–Fourier characterizations of $\mathrm{PI}_f(T)$ and $t\text{-}\mathrm{PI}(f)$.
- `Papers.arxiv_2107_08676.pseudoInf_nonneg`, `pseudoInf_le_one`, `tPseudoInf_nonneg`,
  `tPseudoInf_le_one`, `pseudoInf_eq_zero_of_isDegenerateOn`, `pseudoInf_anti`,
  `pseudoInf_union_le_add`: $[0, 1]$-bounds, degeneracy vanishing, anti-monotonicity, and
  sub-additivity.
- `Papers.arxiv_2107_08676.pseudoInf_linear_add_eq_zero_of_isResilient`,
  `piNonDegenerateZeroWitness`, `not_isDegenerateOn_piNonDegenerateZeroWitness`,
  `pseudoInf_piNonDegenerateZeroWitness_univ`: non-degenerate vanishing witnesses.
- `Papers.arxiv_2107_08676.pseudoInf_le_setInf`, `tPseudoInf_le_tInf`: domination of
  pseudo-influence by auto-correlation set influence.
- `Papers.arxiv_2107_08676.erratum_tPseudoInf_eq_one_complement_witness`,
  `tPseudoInf_eq_one_iff_walshTransform_one_sq`, `tPseudoInf_eq_one_iff`,
  `tPseudoInf_eq_zero_iff`, `tPseudoInf_eq_zero_iff_exists_isResilient`: extremal
  characterizations of $t\text{-}\mathrm{PI}(f) = 1$ and $t\text{-}\mathrm{PI}(f) = 0$.
- `Papers.arxiv_2107_08676.tTalInf`, `talInf_eq_pseudoInf`, `tTalInf_eq_tPseudoInf`,
  `talInf_singleton`, `fourierL1At`, `fourierWeightGe`,
  `erratum_tal_lemma34_normalized_pseudoInf_witness`,
  `erratum_tal_lemma34_normalized_tInf_witness`, `erratum_tal_lemma31_normalized_witness`,
  `fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf`,
  `fourierL1At_le_two_pow_mul_choose_mul_tPseudoInf`,
  `fourierL1At_le_two_pow_sub_one_mul_choose_mul_tInf`,
  `fourierL1At_le_two_pow_mul_choose_mul_tInf`,
  `fourierWeightGe_le_of_choose_mul_tPseudoInf_le`, `fourierWeightGe_le_of_choose_mul_tInf_le`:
  Tal equivalence and repaired unnormalized Tal Lemmas 31 and 34 with counterexamples.

## Source correspondence

- `output.tex`:
  - Remark `\label{rem-Teq1}` (lines 397–400): `gangopadhyayStanicaInf_singleton`,
    `pseudoInf_singleton`, `talInf_singleton`.
  - Section `\label{sec-PI}` (`\eqref{eqn-inf-set-PI}`, `\eqref{eqn-t-PI}`): `pseudoInf`,
    `tPseudoInf`.
  - Theorem `\label{thm-inf-fourier-PI}` (`\eqref{eqn-inf-fourier-PI}`, `\eqref{eqn-PI-fourier-t}`):
    `pseudoInf_eq_sum_walshTransform_sq`, `tPseudoInf_eq_sum_zmodFourierLevelWeight`.
  - Theorem `\label{thm-inf-basic-PI}`: `pseudoInf_nonneg`, `pseudoInf_le_one`,
    `pseudoInf_eq_zero_of_isDegenerateOn`, `pseudoInf_anti`.
  - Remark `\label{rem-PI}`: `pseudoInf_linear_add_eq_zero_of_isResilient`,
    `piNonDegenerateZeroWitness`, `pseudoInf_union_le_add`.
  - Proposition `\label{prop-inf-gt-PI}`: `pseudoInf_le_setInf`, `tPseudoInf_le_tInf`.
  - Theorem `\label{thm-max-t-PI}`: `tPseudoInf_eq_one_iff`, `tPseudoInf_eq_zero_iff`.
  - Remark `\label{rem-Tal}` and Tal Lemmas 31 & 34 (lines 1130–1149): `talInf_eq_pseudoInf`,
    `tTalInf_eq_tPseudoInf`, `fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf`,
    `fourierWeightGe_le_of_choose_mul_tPseudoInf_le`.

## Formalization Notes

1. Remark 9 (`output.tex:1089`) claims sub-additivity fails for $\mathrm{PI}_f(T)$ because it is
   anti-monotone; in fact anti-monotonicity and nonnegativity imply
   $\mathrm{PI}_f(S \cup T) \le \mathrm{PI}_f(S) + \mathrm{PI}_f(T)$ (`pseudoInf_union_le_add`).
2. Theorem 13 item 1 (`output.tex:1105`) characterizes $t\text{-}\mathrm{PI}(f) = 1$ as
   $f(\mathbf{X}) = \langle \mathbf{1}, \mathbf{X} \rangle$, omitting the complement
   $\langle \mathbf{1}, \mathbf{X} \rangle \oplus 1$
   (`erratum_tPseudoInf_eq_one_complement_witness`,
   repaired in `tPseudoInf_eq_one_iff`).
3. Lines 1142–1149 (`output.tex:1142-1149`) misquote Tal Lemmas 31 and 34 using normalized
   $t\text{-}\mathrm{PI}(f)$ and $t\text{-}\mathrm{inf}(f)$ instead of the unnormalized sum
   $\binom{n}{t} \cdot t\text{-}\mathrm{PI}(f)$ (witnesses
   `erratum_tal_lemma34_normalized_pseudoInf_witness`,
   `erratum_tal_lemma34_normalized_tInf_witness`,
   `erratum_tal_lemma31_normalized_witness`; repaired unnormalized bounds in
   `fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf` and
   `fourierWeightGe_le_of_choose_mul_tPseudoInf_le`, also requiring $1 \le \mathrm{e}\ell$ and
   $1 \le k$ in Lemma 31).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

private lemma zmod2_add_add_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private lemma filter_coordLE_chiVec_empty {ι : Type*} [Fintype ι] :
    Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec (∅ : Finset ι))) = {0} := by
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    coordLE_chiVec_iff_forall_notMem, Finset.notMem_empty, not_false_eq_true, forall_true_left]
  exact funext_iff.symm

private lemma filter_coordLE_chiVec_singleton {ι : Type*} [Fintype ι] (i : ι) :
    Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec {i})) = {0, singleOne i} := by
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, coordLE_chiVec_iff_forall_notMem]
  constructor
  · intro h
    rcases zmod2_eq_zero_or_one (α i) with h0 | h1
    · exact Or.inl (funext fun j ↦ by by_cases hj : j = i <;> [exact hj ▸ h0; exact h j hj])
    · exact Or.inr (funext fun j ↦ by
        by_cases hj : j = i
        · rw [hj, h1, singleOne_apply_same]
        · rw [h j hj, singleOne_apply_ne hj])
  · rintro (rfl | rfl) j hj <;> [rfl; exact singleOne_apply_ne hj]

/-- Scoped decidability for `T ⊆ zmodVecSupport u` without requiring `[DecidableEq ι]`. -/
scoped instance (priority := 900) instDecidableSubsetZModVecSupport
    {ι : Type*} [Fintype ι] (T : Finset ι) (u : ι → ZMod 2) :
    Decidable (T ⊆ zmodVecSupport u) := by
  classical exact inferInstance

/-! ### Pseudo-Influence and $t$-Pseudo-Influence -/

section PseudoInfluenceDefs

variable {ι : Type*} [Fintype ι]

/-- Pseudo-influence of a set of variables $T \subseteq \iota$ on a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$:
$\mathrm{PI}_f(T) = 2^{-|T|} \sum_{\alpha \le \chi_T} (-1)^{\mathrm{wt}(\alpha)} C_f(\alpha)$. -/
def pseudoInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ *
    ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
      (-1 : ℝ) ^ hammingNorm α * zmodAutoCorr f α

/-- Definitional unfolding of `BooleanFunction.pseudoInf`. -/
lemma pseudoInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    pseudoInf f T =
      ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
          (-1 : ℝ) ^ hammingNorm α * zmodAutoCorr f α := rfl

/-- Pseudo-influence of the empty coordinate set equals $1$. -/
@[simp] theorem pseudoInf_empty (f : (ι → ZMod 2) → ZMod 2) : pseudoInf f ∅ = 1 := by
  rw [pseudoInf_def, filter_coordLE_chiVec_empty, Finset.sum_singleton, hammingNorm_zero,
    zmodAutoCorr_zero, Finset.card_empty]
  norm_num

/-- On a singleton coordinate set $\{i\}$, pseudo-influence agrees with
`BooleanFunction.singleVarInf`. -/
theorem pseudoInf_singleton (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    pseudoInf f {i} = singleVarInf f i := by
  have hne : (0 : ι → ZMod 2) ≠ singleOne i := by
    intro h
    have hi := congrFun h i
    simp [singleOne_apply_same] at hi
  rw [pseudoInf_def, filter_coordLE_chiVec_singleton, Finset.sum_pair hne, hammingNorm_zero,
    hammingNorm_singleOne, zmodAutoCorr_zero, Finset.card_singleton,
    singleVarInf_eq_half_one_sub_zmodAutoCorr]
  ring

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.pseudoInf` invariant. -/
theorem pseudoInf_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) (T : Finset ι) :
    pseudoInf (fun x ↦ f x + c) T = pseudoInf f T := by
  simp_rw [pseudoInf_def, zmodAutoCorr_apply, autoCorrG_add_const]

/-- On a singleton coordinate set $\{i\}$, Gangopadhyay–Stănică influence agrees with
`BooleanFunction.singleVarInf`. -/
theorem gangopadhyayStanicaInf_singleton (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    gangopadhyayStanicaInf f {i} = singleVarInf f i := by
  rw [gangopadhyayStanicaInf_eq_half_one_sub_zmodAutoCorr, ← singleOne_eq_chiVec_singleton,
    singleVarInf_eq_half_one_sub_zmodAutoCorr]

/-- Normalized $t$-pseudo-influence of a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$:
$t\text{-}\mathrm{PI}(f) = \binom{|\iota|}{t}^{-1} \sum_{T \subseteq \iota,\, |T| = t}
\mathrm{PI}_f(T)$. -/
def tPseudoInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, pseudoInf f T) /
    (Nat.choose (Fintype.card ι) t : ℝ)

/-- Definitional unfolding of `BooleanFunction.tPseudoInf`. -/
lemma tPseudoInf_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tPseudoInf f t =
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, pseudoInf f T) /
        (Nat.choose (Fintype.card ι) t : ℝ) := rfl

/-- Zero-order $t$-pseudo-influence equals $1$ for every Boolean function. -/
@[simp] theorem tPseudoInf_zero (f : (ι → ZMod 2) → ZMod 2) : tPseudoInf f 0 = 1 := by
  simp [tPseudoInf_def]

/-- For every finite coordinate type $\iota$, $1$-pseudo-influence equals total
individual-variable influence divided by $|\iota|$. -/
theorem tPseudoInf_one_eq_totalVarInf_div_card (f : (ι → ZMod 2) → ZMod 2) :
    tPseudoInf f 1 = totalVarInf f / (Fintype.card ι : ℝ) := by
  rw [tPseudoInf_def, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map,
    totalVarInf_def]
  exact congrArg (· / (Fintype.card ι : ℝ))
    (Finset.sum_congr rfl fun i _ ↦ pseudoInf_singleton f i)

/-- Full-order $|\iota|$-pseudo-influence equals `BooleanFunction.pseudoInf` on the full
coordinate set `Finset.univ`. -/
theorem tPseudoInf_card_eq_pseudoInf_univ (f : (ι → ZMod 2) → ZMod 2) :
    tPseudoInf f (Fintype.card ι) = pseudoInf f Finset.univ := by
  rw [tPseudoInf_def, ← Finset.card_univ (α := ι), Finset.powersetCard_self, Finset.sum_singleton,
    Nat.choose_self, Nat.cast_one, div_one]

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.tPseudoInf` invariant. -/
theorem tPseudoInf_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) (t : ℕ) :
    tPseudoInf (fun x ↦ f x + c) t = tPseudoInf f t := by
  simp_rw [tPseudoInf_def, pseudoInf_add_const]

end PseudoInfluenceDefs

/-! ### Walsh–Fourier Characterizations of Pseudo-Influence -/

section WalshFourierPI

variable {ι : Type*} [Fintype ι]

/-- Walsh–Fourier characterization of pseudo-influence: for every $T \subseteq \iota$,
$\mathrm{PI}_f(T) = \sum_{u : \chi_T \le u} W_f(u)^2$. -/
theorem pseudoInf_eq_sum_walshTransform_sq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    pseudoInf f T =
      ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ coordLE (chiVec T) u),
        zmodWalshTransform f u ^ 2 := by
  rw [pseudoInf_def, ← sum_chiVec_coordLE_zmodWalshTransform_sq f T]

/-- Walsh–Fourier characterization of pseudo-influence in subset form: for every
$T \subseteq \iota$, $\mathrm{PI}_f(T) = \sum_{u : T \subseteq \mathrm{supp}(u)} W_f(u)^2$. -/
theorem pseudoInf_eq_sum_subset_walshTransform_sq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    pseudoInf f T =
      ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ T ⊆ zmodVecSupport u),
        zmodWalshTransform f u ^ 2 := by
  rw [pseudoInf_eq_sum_walshTransform_sq]
  exact Finset.sum_congr (by ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    chiVec_coordLE_iff_subset]) fun _ _ ↦ rfl

/-- Pseudo-influence on the full coordinate set equals $W_f(\mathbf{1})^2$. -/
@[simp] theorem pseudoInf_univ (f : (ι → ZMod 2) → ZMod 2) :
    pseudoInf f Finset.univ = zmodWalshTransform f 1 ^ 2 := by
  classical
  rw [pseudoInf_eq_sum_walshTransform_sq,
    Subsingleton.elim (instFintypeZModCube (κ := ι)) Pi.instFintype]
  have hfilt : Finset.univ.filter (fun u : ι → ZMod 2 ↦ coordLE (chiVec Finset.univ) u) =
      {(1 : ι → ZMod 2)} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      chiVec_univ, coordLE_iff]
    exact ⟨fun h ↦ funext fun i ↦ h i rfl, fun h ↦ by subst h; exact fun _ _ ↦ rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- Unnormalized sum of pseudo-influences over all $t$-element subsets $T \subseteq \iota$:
$\sum_{|T| = t} \mathrm{PI}_f(T) = \sum_{k = t}^{|\iota|} \binom{k}{t} \widehat{p}_f(k)$. -/
theorem sum_powersetCard_pseudoInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    ∑ T ∈ (Finset.univ : Finset ι).powersetCard t, pseudoInf f T =
      ∑ k ∈ Finset.Icc t (Fintype.card ι), (Nat.choose k t : ℝ) * zmodFourierLevelWeight f k := by
  classical
  simp_rw [pseudoInf_eq_sum_subset_walshTransform_sq, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hu_term :
      (∑ u : ι → ZMod 2, ∑ T ∈ (Finset.univ : Finset ι).powersetCard t,
          if T ⊆ zmodVecSupport u then zmodWalshTransform f u ^ 2 else 0) =
        ∑ u : ι → ZMod 2, (Nat.choose (hammingNorm u) t : ℝ) * zmodWalshTransform f u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt : ((Finset.univ : Finset ι).powersetCard t).filter (· ⊆ zmodVecSupport u) =
        (zmodVecSupport u).powersetCard t := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard,
      card_zmodVecSupport_eq_hammingNorm, nsmul_eq_mul]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (ι → ZMod 2)),
      hammingNorm u ∈ Finset.range (Fintype.card ι + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by rw [← hammingDist_zero_eq_hammingNorm]; exact hammingDist_le_card_fintype))
  rw [hu_term, ← Finset.sum_fiberwise_of_maps_to hmaps
    (fun u ↦ (Nat.choose (hammingNorm u) t : ℝ) * zmodWalshTransform f u ^ 2)]
  have hrange :
      (∑ k ∈ Finset.range (Fintype.card ι + 1),
          ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = k),
            (Nat.choose (hammingNorm u) t : ℝ) * zmodWalshTransform f u ^ 2) =
        ∑ k ∈ Finset.range (Fintype.card ι + 1),
          (Nat.choose k t : ℝ) * zmodFourierLevelWeight f k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [zmodFourierLevelWeight_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hrange]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_).symm
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [Finset.mem_Icc, not_and_or] at hnot
  rw [Nat.choose_eq_zero_of_lt (hnot.elim Nat.lt_of_not_ge (absurd hk)), Nat.cast_zero, zero_mul]

/-- Spectral level-weight formula for $t$-pseudo-influence:
$t\text{-}\mathrm{PI}(f) = \binom{|\iota|}{t}^{-1} \sum_{k = t}^{|\iota|}
\binom{k}{t} \widehat{p}_f(k)$. -/
theorem tPseudoInf_eq_sum_zmodFourierLevelWeight (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tPseudoInf f t =
      (∑ k ∈ Finset.Icc t (Fintype.card ι),
          (Nat.choose k t : ℝ) * zmodFourierLevelWeight f k) /
        (Nat.choose (Fintype.card ι) t : ℝ) := by
  rw [tPseudoInf_def, sum_powersetCard_pseudoInf]

end WalshFourierPI

/-! ### Basic Properties, Non-Degenerate Vanishing Witnesses, and Sub-Additivity -/

section BasicPropertiesPI

variable {ι : Type*} [Fintype ι]

/-- Pseudo-influence is always nonnegative. -/
theorem pseudoInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : 0 ≤ pseudoInf f T := by
  rw [pseudoInf_eq_sum_walshTransform_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pseudo-influence is at most $1$. -/
theorem pseudoInf_le_one (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : pseudoInf f T ≤ 1 := by
  rw [pseudoInf_eq_sum_walshTransform_sq, ← sum_zmodWalshTransform_sq f]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of $t$-pseudo-influence for all $t \in \mathbb{N}$. -/
theorem tPseudoInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    0 ≤ tPseudoInf f t :=
  div_nonneg (Finset.sum_nonneg fun T _ ↦ pseudoInf_nonneg f T) (Nat.cast_nonneg _)

/-- $t$-pseudo-influence is at most $1$ for all $t \in \mathbb{N}$. -/
theorem tPseudoInf_le_one (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tPseudoInf f t ≤ 1 := by
  rw [tPseudoInf_def]
  have hsum :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, pseudoInf f T) ≤
        (Nat.choose (Fintype.card ι) t : ℝ) :=
    (Finset.sum_le_sum fun T _ ↦ pseudoInf_le_one f T).trans_eq (by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one])
  by_cases h0 : (Nat.choose (Fintype.card ι) t : ℝ) = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))).mpr hsum

/-- On every nonempty subset $T \subseteq \iota$, pseudo-influence is bounded above by
auto-correlation set-variable influence: $\mathrm{PI}_f(T) \le \mathrm{inf}_f(T)$.
Nonemptiness of $T$ is sharp since $\mathrm{PI}_f(\emptyset) = 1 > 0 =
\mathrm{inf}_f(\emptyset)$. -/
theorem pseudoInf_le_setInf (f : (ι → ZMod 2) → ZMod 2) {T : Finset ι} (hT : T.Nonempty) :
    pseudoInf f T ≤ setInf f T := by
  rcases hT with ⟨i, hi⟩
  rw [pseudoInf_eq_sum_walshTransform_sq, setInf_eq_sum_walshTransform_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨i, mem_zmodVecSupport.mpr (chiVec_coordLE_iff_forall_mem.mp (Finset.mem_filter.mp hu).2 i hi),
      hi⟩⟩) fun _ _ _ ↦ sq_nonneg _

/-- For $1 \le t \le |\iota|$, $t$-pseudo-influence is bounded above by $t$-influence:
$t\text{-}\mathrm{PI}(f) \le t\text{-}\mathrm{inf}(f)$. -/
theorem tPseudoInf_le_tInf (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t ≤ Fintype.card ι) :
    tPseudoInf f t ≤ tInf f t := by
  rw [tPseudoInf_def, tInf_def,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos htn))]
  exact Finset.sum_le_sum fun T hT ↦ pseudoInf_le_setInf f
    (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT).2]; exact ht1))

/-- If $f$ is degenerate on a nonempty coordinate subset $T$, then $\mathrm{PI}_f(T) = 0$.
Nonemptiness of $T$ is strictly required since $\mathrm{PI}_f(\emptyset) = 1$. -/
theorem pseudoInf_eq_zero_of_isDegenerateOn (f : (ι → ZMod 2) → ZMod 2) {T : Finset ι}
    (hT : T.Nonempty) (hdeg : IsDegenerateOn f T) :
    pseudoInf f T = 0 :=
  le_antisymm
    ((pseudoInf_le_setInf f hT).trans_eq ((setInf_eq_zero_iff_isDegenerateOn f T).mpr hdeg))
    (pseudoInf_nonneg f T)

/-- Anti-monotonicity of pseudo-influence: if $T \subseteq S$, then
$\mathrm{PI}_f(S) \le \mathrm{PI}_f(T)$. -/
theorem pseudoInf_anti (f : (ι → ZMod 2) → ZMod 2) {T S : Finset ι} (hTS : T ⊆ S) :
    pseudoInf f S ≤ pseudoInf f T := by
  rw [pseudoInf_eq_sum_walshTransform_sq, pseudoInf_eq_sum_walshTransform_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.mem_filter] at hu ⊢
  exact ⟨Finset.mem_univ _, coordLE_trans (chiVec_coordLE_chiVec_iff.mpr hTS) hu.2⟩

/-- Sub-additivity of pseudo-influence: anti-monotonicity and nonnegativity imply
$\mathrm{PI}_f(S \cup T) \le \mathrm{PI}_f(S) + \mathrm{PI}_f(T)$ for all
$S, T \subseteq \iota$. -/
theorem pseudoInf_union_le_add [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2)
    (S T : Finset ι) :
    pseudoInf f (S ∪ T) ≤ pseudoInf f S + pseudoInf f T :=
  (pseudoInf_anti f Finset.subset_union_left).trans
    (le_add_of_nonneg_right (pseudoInf_nonneg f T))

private lemma zmodVecSupport_one_add (u : ι → ZMod 2) :
    zmodVecSupport (1 + u) = complFinset (zmodVecSupport u) := by
  ext i
  simp only [mem_zmodVecSupport, Pi.add_apply, Pi.one_apply, mem_complFinset]
  rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h, zmod2_add_self]

/-- If $g$ is $m$-resilient and $f(x) = \mathbf{1} \cdot x + g(x)$, then $\mathrm{PI}_f(T) = 0$
for every coordinate subset $T$ of cardinality $|T| \ge |\iota| - m$. -/
theorem pseudoInf_linear_add_eq_zero_of_isResilient (f g : (ι → ZMod 2) → ZMod 2) (m : ℕ)
    (hg : IsResilient m g) (hf : ∀ x : ι → ZMod 2, f x = dotProduct 1 x + g x)
    {T : Finset ι} (hT : Fintype.card ι - m ≤ T.card) :
    pseudoInf f T = 0 := by
  have hfeq : f = fun x ↦ dotProduct (1 : ι → ZMod 2) x + g x := funext hf
  rw [pseudoInf_eq_sum_subset_walshTransform_sq]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hsub : T ⊆ zmodVecSupport u := (Finset.mem_filter.mp hu).2
  have hTle : T.card ≤ hammingNorm u :=
    (Finset.card_le_card hsub).trans_eq (card_zmodVecSupport_eq_hammingNorm u)
  have hdist : hammingDist (1 + u) 0 = Fintype.card ι - hammingNorm u := by
    rw [hammingDist_zero_eq_hammingNorm, ← card_zmodVecSupport_eq_hammingNorm,
      zmodVecSupport_one_add, card_complFinset, card_zmodVecSupport_eq_hammingNorm]
  have hm : hammingDist (1 + u) 0 ≤ m := by omega
  rw [hfeq, zmodWalshTransform_dotProduct_add, hg (1 + u) hm, sq, zero_mul]

/-- Three-variable non-degenerate Boolean function $(x_0 + x_1) x_2 + x_0$ whose full-set
pseudo-influence vanishes. -/
def piNonDegenerateZeroWitness (x : Fin 3 → ZMod 2) : ZMod 2 :=
  (x 0 + x 1) * x 2 + x 0

/-- Definitional unfolding of `BooleanFunction.piNonDegenerateZeroWitness`. -/
lemma piNonDegenerateZeroWitness_def (x : Fin 3 → ZMod 2) :
    piNonDegenerateZeroWitness x = (x 0 + x 1) * x 2 + x 0 := rfl

/-- `BooleanFunction.piNonDegenerateZeroWitness` is not degenerate on `Finset.univ` (in fact it
depends nontrivially on every coordinate). -/
theorem not_isDegenerateOn_piNonDegenerateZeroWitness :
    ¬ IsDegenerateOn piNonDegenerateZeroWitness Finset.univ := by
  rw [isDegenerateOn_iff_eq_of_notMem]
  intro hdeg
  have h01 := hdeg 0 (singleOne 0) fun i hi ↦ absurd (Finset.mem_univ i) hi
  have hv0 : piNonDegenerateZeroWitness 0 = 0 := by simp [piNonDegenerateZeroWitness_def]
  have hv1 : piNonDegenerateZeroWitness (singleOne 0) = 1 := by
    simp [piNonDegenerateZeroWitness_def]
  rw [hv0, hv1] at h01
  exact zero_ne_one h01

private lemma sum_zmod2 (g : ZMod 2 → ℝ) : ∑ c : ZMod 2, g c = g 0 + g 1 := Fin.sum_univ_two g
private lemma zmod2Sign_two : zmod2Sign (2 : ZMod 2) = 1 := by
  rw [show (2 : ZMod 2) = 0 by decide, zmod2Sign_zero]

private lemma zmod2Sign_three : zmod2Sign (3 : ZMod 2) = -1 := by
  rw [show (3 : ZMod 2) = 1 by decide, zmod2Sign_one]

/-- The full-set pseudo-influence of `BooleanFunction.piNonDegenerateZeroWitness` vanishes. -/
theorem pseudoInf_piNonDegenerateZeroWitness_univ :
    pseudoInf piNonDegenerateZeroWitness Finset.univ = 0 := by
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  have hsum : zmodWalshTransform piNonDegenerateZeroWitness 1 = 0 := by
    rw [zmodWalshTransform_apply, zmodFourier_apply, Fintype.card_fin,
      @Subsingleton.elim _ _ instFintypeZModCube Pi.instFintype, ← Equiv.sum_comp e,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, piNonDegenerateZeroWitness_def, dotProduct, Fin.sum_univ_three,
      e, Equiv.coe_fn_mk, Pi.one_apply, mul_one, ← zmod2Sign_add, sum_zmod2]
    norm_num [zmod2Sign_zero, zmod2Sign_one, zmod2Sign_two, zmod2Sign_three]
    rw [show (4 : ZMod 2) = 0 by decide, show (6 : ZMod 2) = 0 by decide, zmod2Sign_zero]
    norm_num
  rw [pseudoInf_univ, hsum, sq, zero_mul]

end BasicPropertiesPI

/-! ### Extremal Characterizations of $t$-Pseudo-Influence -/

section MaxMinTPI

variable {ι : Type*} [Fintype ι]

private lemma filter_hammingNorm_eq_card :
    Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = Fintype.card ι) =
      {(1 : ι → ZMod 2)} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    ← card_zmodVecSupport_eq_hammingNorm]
  refine ⟨fun hcard ↦ funext fun i ↦ mem_zmodVecSupport.mp ?_, fun h ↦ by subst h; simp⟩
  exact (Finset.eq_univ_of_card _ (hcard.trans Finset.card_univ.symm)) ▸ Finset.mem_univ i

private lemma zmodFourierLevelWeight_card (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierLevelWeight f (Fintype.card ι) = zmodWalshTransform f 1 ^ 2 := by
  rw [zmodFourierLevelWeight_def, filter_hammingNorm_eq_card, Finset.sum_singleton]

private lemma zmodFourierLevelWeight_dotProduct_one_add (f : (ι → ZMod 2) → ZMod 2) {j : ℕ}
    (hj : j ≤ Fintype.card ι) :
    zmodFourierLevelWeight (fun x ↦ dotProduct 1 x + f x) j =
      zmodFourierLevelWeight f (Fintype.card ι - j) := by
  rw [zmodFourierLevelWeight_def, zmodFourierLevelWeight_def]
  refine Finset.sum_bij (fun u _ ↦ 1 + u) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_
    (fun u _ ↦ by rw [zmodWalshTransform_dotProduct_add])
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← card_zmodVecSupport_eq_hammingNorm, zmodVecSupport_one_add, card_complFinset,
      card_zmodVecSupport_eq_hammingNorm, (Finset.mem_filter.mp hu).2]
  · intro v hv
    refine ⟨1 + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, zmod2_add_add_cancel 1 v⟩
    rw [← card_zmodVecSupport_eq_hammingNorm, zmodVecSupport_one_add, card_complFinset,
      card_zmodVecSupport_eq_hammingNorm, (Finset.mem_filter.mp hv).2]; omega

private lemma choose_lt_choose_of_lt {t k n : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k < n) :
    Nat.choose k t < Nat.choose n t := by
  have hn1 : 1 ≤ n := ht.trans (htk.trans hkn.le)
  have hle : Nat.choose k t ≤ Nat.choose (n - 1) t := Nat.choose_le_choose t (by omega)
  have hpas : Nat.choose n t = Nat.choose (n - 1) (t - 1) + Nat.choose (n - 1) t := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, ← Nat.sub_add_cancel ht, Nat.choose_succ_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  have hpos : 0 < Nat.choose (n - 1) (t - 1) := Nat.choose_pos (by omega)
  omega

/-- Affine-complement witness showing $f(x) = x_0 + 1$ on $\mathrm{Fin}\,1 \to \mathrm{ZMod}\,2$
attains $1\text{-}\mathrm{PI}(f) = 1$ despite $f \ne (x \mapsto \mathbf{1} \cdot x)$. -/
theorem erratum_tPseudoInf_eq_one_complement_witness :
    ∃ f : (Fin 1 → ZMod 2) → ZMod 2,
      tPseudoInf f 1 = 1 ∧ f ≠ fun x ↦ dotProduct 1 x := by
  refine ⟨fun x ↦ x 0 + 1, ?_, fun heq ↦ ?_⟩
  · have hcard : tPseudoInf (fun x : Fin 1 → ZMod 2 ↦ x 0 + 1) 1 =
        pseudoInf (fun x : Fin 1 → ZMod 2 ↦ x 0 + 1) Finset.univ :=
      tPseudoInf_card_eq_pseudoInf_univ _
    have hw : zmodWalshTransform (fun x : Fin 1 → ZMod 2 ↦ x 0 + 1) 1 = -1 := by
      rw [zmodWalshTransform_apply, zmodFourier_apply, Fintype.card_fin,
        @Subsingleton.elim _ _ instFintypeZModCube Pi.instFintype,
        ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod 2)).symm]
      simp_rw [dotProduct, Fin.sum_univ_one, Equiv.funUnique_symm_apply, Pi.one_apply, mul_one,
        ← zmod2Sign_add, sum_zmod2]
      norm_num [zmod2Sign_zero, zmod2Sign_one, zmod2Sign_two, zmod2Sign_three]
    rw [hcard, pseudoInf_univ, hw]; norm_num
  · have h0 := congrFun heq 0
    simp only [Pi.zero_apply, zero_add, dotProduct_zero] at h0
    exact one_ne_zero h0

/-- For $1 \le t \le |\iota|$, $t$-pseudo-influence equals $1$ if and only if
$W_f(\mathbf{1})^2 = 1$. -/
theorem tPseudoInf_eq_one_iff_walshTransform_one_sq (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    tPseudoInf f t = 1 ↔ zmodWalshTransform f 1 ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos htn)
  rw [tPseudoInf_eq_sum_zmodFourierLevelWeight, div_eq_one_iff_eq hpos.ne',
    ← zmodFourierLevelWeight_card]
  have hrange := sum_zmodFourierLevelWeight_eq_one f
  rw [Finset.sum_range_succ] at hrange
  have hsplit : Finset.Icc t (Fintype.card ι) =
      insert (Fintype.card ι) (Finset.Ico t (Fintype.card ι)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  constructor
  · intro hsum; by_contra hne
    have hle1 : zmodFourierLevelWeight f (Fintype.card ι) ≤ 1 := by
      rw [zmodFourierLevelWeight_card, ← sum_zmodWalshTransform_sq f]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 1)
    have hrest_pos : 0 < 1 - zmodFourierLevelWeight f (Fintype.card ι) :=
      sub_pos.mpr (lt_of_le_of_ne hle1 hne)
    have hIco_sub : Finset.Ico t (Fintype.card ι) ⊆ Finset.range (Fintype.card ι) :=
      fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hsum_Ico_le :
        (∑ k ∈ Finset.Ico t (Fintype.card ι),
            (Nat.choose k t : ℝ) * zmodFourierLevelWeight f k) ≤
          (Nat.choose (Fintype.card ι - 1) t : ℝ) *
            (1 - zmodFourierLevelWeight f (Fintype.card ι)) := by
      calc (∑ k ∈ Finset.Ico t (Fintype.card ι),
              (Nat.choose k t : ℝ) * zmodFourierLevelWeight f k)
          ≤ ∑ k ∈ Finset.Ico t (Fintype.card ι),
              (Nat.choose (Fintype.card ι - 1) t : ℝ) * zmodFourierLevelWeight f k := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_
              (zmodFourierLevelWeight_nonneg f k)
            exact Nat.cast_le.mpr (Nat.choose_le_choose t
              (by have := (Finset.mem_Ico.mp hk).2; omega))
        _ ≤ (Nat.choose (Fintype.card ι - 1) t : ℝ) *
              ∑ k ∈ Finset.range (Fintype.card ι), zmodFourierLevelWeight f k := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
              fun _ _ _ ↦ zmodFourierLevelWeight_nonneg f _) (Nat.cast_nonneg _)
        _ = (Nat.choose (Fintype.card ι - 1) t : ℝ) *
              (1 - zmodFourierLevelWeight f (Fintype.card ι)) := by congr 1; linarith
    have hchoose_lt : (Nat.choose (Fintype.card ι - 1) t : ℝ) <
        (Nat.choose (Fintype.card ι) t : ℝ) := by
      by_cases hteq : t = Fintype.card ι
      · rw [hteq, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]; norm_num
      · exact_mod_cast choose_lt_choose_of_lt ht1 (by omega) (by omega)
    linarith [mul_lt_mul_of_pos_right hchoose_lt hrest_pos]
  · intro h1
    have hsum_range : ∑ j ∈ Finset.range (Fintype.card ι), zmodFourierLevelWeight f j = 0 := by
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ zmodFourierLevelWeight_nonneg f _).mp
      hsum_range
    have hsum_ico :
        ∑ k ∈ Finset.Ico t (Fintype.card ι),
          (Nat.choose k t : ℝ) * zmodFourierLevelWeight f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hzero k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2), mul_zero]
    rw [h1, hsum_ico, mul_one, add_zero]

/-- Characterization of maximal $t$-pseudo-influence: for $1 \le t \le |\iota|$,
$t\text{-}\mathrm{PI}(f) = 1$ if and only if $f(x) = \mathbf{1} \cdot x + c$ for some constant
$c \in \mathrm{ZMod}\,2$. -/
theorem tPseudoInf_eq_one_iff (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    tPseudoInf f t = 1 ↔ ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = dotProduct 1 x + c := by
  rw [tPseudoInf_eq_one_iff_walshTransform_one_sq f ht1 htn, zmodWalshTransform_sq_eq_one_iff]

/-- Characterization of minimal $t$-pseudo-influence: for $t \le |\iota|$,
$t\text{-}\mathrm{PI}(f) = 0$ if and only if $x \mapsto \mathbf{1} \cdot x + f(x)$ is
$(|\iota| - t)$-resilient. -/
theorem tPseudoInf_eq_zero_iff (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (htn : t ≤ Fintype.card ι) :
    tPseudoInf f t = 0 ↔
      IsResilient (Fintype.card ι - t) (fun x : ι → ZMod 2 ↦ dotProduct 1 x + f x) := by
  have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos htn)
  rw [tPseudoInf_eq_sum_zmodFourierLevelWeight, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (zmodFourierLevelWeight_nonneg f k),
    isResilient_iff_forall_zmodFourierLevelWeight_eq_zero]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [zmodFourierLevelWeight_dotProduct_one_add f (hk.trans (Nat.sub_le _ _))]
    have hcpos : (0 : ℝ) < (Nat.choose (Fintype.card ι - k) t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact (mul_eq_zero.mp (h (Fintype.card ι - k) (Finset.mem_Icc.mpr (by omega)))).resolve_left
      hcpos.ne'
  · rw [Finset.mem_Icc] at hk
    have h0 := h (Fintype.card ι - k) (by omega)
    rw [zmodFourierLevelWeight_dotProduct_one_add f (by omega),
      show Fintype.card ι - (Fintype.card ι - k) = k by omega] at h0
    rw [h0, mul_zero]

/-- Existential characterization of minimal $t$-pseudo-influence: for $t \le |\iota|$,
$t\text{-}\mathrm{PI}(f) = 0$ if and only if $f(x) = \mathbf{1} \cdot x + g(x)$ for some
$(|\iota| - t)$-resilient function $g$. -/
theorem tPseudoInf_eq_zero_iff_exists_isResilient (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (htn : t ≤ Fintype.card ι) :
    tPseudoInf f t = 0 ↔
      ∃ g : (ι → ZMod 2) → ZMod 2,
        IsResilient (Fintype.card ι - t) g ∧ ∀ x : ι → ZMod 2, f x = dotProduct 1 x + g x := by
  rw [tPseudoInf_eq_zero_iff f htn]
  refine ⟨fun hres ↦ ⟨fun x ↦ dotProduct 1 x + f x, hres, fun x ↦ by
      rw [← add_assoc, zmod2_add_self, zero_add]⟩,
    fun ⟨g, hres, hf⟩ ↦ by
      have heq : (fun x : ι → ZMod 2 ↦ dotProduct 1 x + f x) = g :=
        funext fun x ↦ by rw [hf x, ← add_assoc, zmod2_add_self, zero_add]
      rwa [heq]⟩

end MaxMinTPI

/-! ### Tal's Influence Equivalence and Spectral Tail / $L_1$ Bounds -/

section TalEquivalenceAndBounds

private lemma sum_zmodCube_eq_pi {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (κ → ZMod 2) → ℝ) :
    (@Finset.univ (κ → ZMod 2) instFintypeZModCube).sum g =
      (@Finset.univ (κ → ZMod 2) Pi.instFintype).sum g := by
  rw [Subsingleton.elim (instFintypeZModCube (κ := κ)) Pi.instFintype]

private lemma dotProduct_one_eq_natCast_hammingNorm {κ : Type*} [Fintype κ] (x : κ → ZMod 2) :
    dotProduct (1 : κ → ZMod 2) x = (hammingNorm x : ZMod 2) := by
  have hnorm : hammingNorm x = (Finset.univ.filter fun i : κ ↦ x i = 1).card := by
    rw [← hammingDist_zero_right]
    change (Finset.univ.filter fun i : κ ↦ x i ≠ 0).card =
      (Finset.univ.filter fun i : κ ↦ x i = 1).card
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
  rw [dotProduct, hnorm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]

private lemma talDeriv_eq_zmodWalshTransform_restrictZMod {ι : Type*}
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) (y : {i : ι // i ∉ T} → ZMod 2) :
    talDeriv f T y = zmodWalshTransform (restrictZMod f T y) 1 := by
  classical
  rw [talDeriv_def, zmodWalshTransform_apply, zmodFourier_apply, Fintype.card_coe,
    sum_zmodCube_eq_pi]
  congr 1
  refine Finset.sum_congr (congrArg (@Finset.univ ({i : ι // i ∈ T} → ZMod 2))
    (Subsingleton.elim _ _)) fun β _ ↦ ?_
  rw [restrictInZMod_eq_restrictZMod, ← dotProduct_one_eq_natCast_hammingNorm, dotProduct_comm 1 β,
    add_comm (dotProduct β 1), zmod2Sign_add]

private lemma restrictZMod_dotProduct_one_add {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) (y : {i : ι // i ∉ T} → ZMod 2)
    (β : {i : ι // i ∈ T} → ZMod 2) :
    restrictZMod (fun x ↦ dotProduct 1 x + f x) T y β =
      dotProduct 1 β + restrictZMod f T y β + ∑ j : {i : ι // i ∉ T}, y j := by
  classical
  rw [restrictZMod_apply, restrictZMod_apply, dotProduct,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (· ∈ T)]
  have h1 :
      (∑ i ∈ Finset.univ.filter (· ∈ T),
          (1 : ι → ZMod 2) i * if hi : i ∈ T then β ⟨i, hi⟩ else y ⟨i, hi⟩) = dotProduct 1 β := by
    rw [dotProduct]
    exact Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
  have h2 :
      (∑ j ∈ Finset.univ.filter (· ∉ T),
          (1 : ι → ZMod 2) j * if hj : j ∈ T then β ⟨j, hj⟩ else y ⟨j, hj⟩) =
        ∑ j : {i : ι // i ∉ T}, y j :=
    Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
  rw [h1, h2]; ring

section TalDefinitions

variable {ι : Type*} [Fintype ι]

/-- Normalized $t$-Tal-influence of a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$:
$t\text{-}J(f) = \binom{|\iota|}{t}^{-1} \sum_{T \subseteq \iota,\, |T| = t} J_f(T)$. -/
def tTalInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, talInf f T) /
    (Nat.choose (Fintype.card ι) t : ℝ)

/-- Definitional unfolding of `BooleanFunction.tTalInf`. -/
lemma tTalInf_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tTalInf f t =
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, talInf f T) /
        (Nat.choose (Fintype.card ι) t : ℝ) := rfl

/-- Tal's set-variable influence $J_f(T)$ coincides identically with pseudo-influence
$\mathrm{PI}_f(T)$ for every $T \subseteq \iota$. -/
theorem talInf_eq_pseudoInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    talInf f T = pseudoInf f T := by
  classical
  let g : (ι → ZMod 2) → ZMod 2 := fun x ↦ dotProduct 1 x + f x
  have hsq : ∀ y : {i : ι // i ∉ T} → ZMod 2,
      talDeriv f T y ^ 2 = zmodWalshTransform (restrictZMod g T y) 0 ^ 2 := fun y ↦ by
    have hrestrict :
        restrictZMod g T y =
          fun β ↦ (dotProduct 1 β + restrictZMod f T y β) + ∑ j : {i : ι // i ∉ T}, y j :=
      funext fun β ↦ restrictZMod_dotProduct_one_add f T y β
    rw [talDeriv_eq_zmodWalshTransform_restrictZMod, hrestrict, zmodWalshTransform_add_const,
      zmodWalshTransform_dotProduct_add, add_zero, mul_pow,
      sq (zmod2Sign (∑ j : {i : ι // i ∉ T}, y j)), zmod2Sign_mul_self, one_mul]
  rw [talInf_def]
  simp_rw [hsq]
  rw [← sum_coordLE_chiVec_complFinset_zmodWalshTransform_sq_eq_restrict g T]
  simp_rw [show ∀ w : ι → ZMod 2, zmodWalshTransform g w = zmodWalshTransform f (1 + w) from
    fun w ↦ zmodWalshTransform_dotProduct_add 1 f w]
  rw [pseudoInf_eq_sum_walshTransform_sq]
  refine Finset.sum_bij (fun w _ ↦ 1 + w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h)
    (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      chiVec_coordLE_iff_forall_mem.mpr fun i hi ↦ ?_⟩
    simp [coordLE_chiVec_complFinset_iff.mp (Finset.mem_filter.mp hw).2 i hi]
  · refine ⟨1 + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      coordLE_chiVec_complFinset_iff.mpr fun i hi ↦ ?_⟩, zmod2_add_add_cancel 1 u⟩
    simp [chiVec_coordLE_iff_forall_mem.mp (Finset.mem_filter.mp hu).2 i hi, zmod2_add_self]

/-- Normalized $t$-Tal-influence agrees identically with $t$-pseudo-influence for all
$t \in \mathbb{N}$. -/
theorem tTalInf_eq_tPseudoInf (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tTalInf f t = tPseudoInf f t := by simp_rw [tTalInf_def, tPseudoInf_def, talInf_eq_pseudoInf]

/-- On a singleton coordinate set $\{i\}$, Tal's influence agrees with
`BooleanFunction.singleVarInf`. -/
theorem talInf_singleton (f : (ι → ZMod 2) → ZMod 2) (i : ι) :
    talInf f {i} = singleVarInf f i := by rw [talInf_eq_pseudoInf, pseudoInf_singleton]

/-- Level-$t$ Fourier $L_1$-norm
$L_{1, t}(f) = \sum_{\mathrm{wt}(u) = t} |W_f(u)|$. -/
def fourierL1At (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = t),
    |zmodWalshTransform f u|

/-- Definitional unfolding of `BooleanFunction.fourierL1At`. -/
lemma fourierL1At_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    fourierL1At f t =
      ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = t),
        |zmodWalshTransform f u| := rfl

private lemma fourierL1At_eq_sum_powersetCard (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    fourierL1At f t =
      ∑ T ∈ (Finset.univ : Finset ι).powersetCard t, |zmodWalshTransform f (chiVec T)| := by
  classical
  rw [fourierL1At_def]
  refine Finset.sum_bij (fun u _ ↦ zmodVecSupport u)
    (fun u hu ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [card_zmodVecSupport_eq_hammingNorm, (Finset.mem_filter.mp hu).2]⟩)
    (fun u _ v _ h ↦ by rw [← chiVec_zmodVecSupport u, ← chiVec_zmodVecSupport v, h])
    (fun S hS ↦ ⟨chiVec S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hammingNorm_chiVec, (Finset.mem_powersetCard.mp hS).2]⟩, zmodVecSupport_chiVec S⟩)
    (fun u _ ↦ by rw [chiVec_zmodVecSupport])

/-- Upper-tail Fourier spectral weight
$W^{\ge k}(f) = \sum_{i = k}^{|\iota|} \widehat{p}_f(i)$. -/
def fourierWeightGe (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k (Fintype.card ι), zmodFourierLevelWeight f i

/-- Definitional unfolding of `BooleanFunction.fourierWeightGe`. -/
lemma fourierWeightGe_def (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    fourierWeightGe f k =
      ∑ i ∈ Finset.Icc k (Fintype.card ι), zmodFourierLevelWeight f i := rfl

end TalDefinitions

section TalLemmas

private lemma zmodWalshTransform_chiVec_eq_avg_talDeriv {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    zmodWalshTransform f (chiVec T) =
      ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
        ∑ y : {i : ι // i ∉ T} → ZMod 2, talDeriv f T y := by
  classical
  let e : ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∉ T} → ZMod 2) ≃ (ι → ZMod 2) :=
    { toFun := fun p i ↦ if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      invFun := fun z ↦ (fun i ↦ z i.1, fun j ↦ z j.1)
      left_inv := fun ⟨x, α⟩ ↦ by ext i <;> simp [i.2]
      right_inv := fun z ↦ by ext i; dsimp only; split_ifs <;> rfl }
  have hdot : ∀ (β : {i : ι // i ∈ T} → ZMod 2) (y : {i : ι // i ∉ T} → ZMod 2),
      dotProduct (e (β, y)) (chiVec T) = (hammingNorm β : ZMod 2) := fun β y ↦ by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (· ∈ T)]
    have h1 :
        (∑ i ∈ Finset.univ.filter (· ∈ T), e (β, y) i * chiVec T i) = dotProduct 1 β := by
      rw [dotProduct]
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun i hi ↦ by simp [e, (Finset.mem_filter.mp hi).2])
    have h2 : (∑ j ∈ Finset.univ.filter (· ∉ T), e (β, y) j * chiVec T j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [chiVec_apply_notMem (Finset.mem_filter.mp hj).2]
    rw [h1, h2, add_zero, dotProduct_one_eq_natCast_hammingNorm]
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card =
      (2 : ℝ) ^ Fintype.card ι := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ T)]
  rw [zmodWalshTransform_apply, zmodFourier_apply, sum_zmodCube_eq_pi, ← Equiv.sum_comp e,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [talDeriv_def, ← Finset.mul_sum, ← mul_assoc]
  rw [← hpow, mul_inv_rev, mul_comm ((2 : ℝ) ^ T.card)⁻¹]
  congr 1
  refine Finset.sum_congr (by ext; simp) fun y _ ↦ Finset.sum_congr (by ext; simp) fun β _ ↦ ?_
  rw [hdot, restrictInZMod_def, ← zmod2Sign_add, add_comm (f _)]
  rfl

private lemma abs_talDeriv_le_two_pow_sub_one_mul_sq {ι : Type*}
    (f : (ι → ZMod 2) → ZMod 2) {T : Finset ι} (hT : 1 ≤ T.card)
    (y : {i : ι // i ∉ T} → ZMod 2) :
    |talDeriv f T y| ≤ (2 : ℝ) ^ (T.card - 1) * talDeriv f T y ^ 2 := by
  classical
  have hsign : ∀ a : ZMod 2, zmod2Sign a = 1 - 2 * if a = 1 then (1 : ℝ) else 0 := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]
  have hex : ∃ c : ℕ, talDeriv f T y = ((2 : ℝ) ^ T.card)⁻¹ * ((2 : ℝ) ^ T.card - 2 * (c : ℝ)) :=
    ⟨_, by
      rw [talDeriv_def]
      simp_rw [hsign, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_coe, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat]
      rfl⟩
  obtain ⟨c, hc⟩ := hex
  let m : ℤ := (2 : ℤ) ^ (T.card - 1) - (c : ℤ)
  have htd : talDeriv f T y = ((2 : ℝ) ^ (T.card - 1))⁻¹ * (m : ℝ) := by
    have h2t : (2 : ℝ) ^ T.card = 2 * (2 : ℝ) ^ (T.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hT, pow_add, pow_one, mul_comm]
    have hm : (2 : ℝ) ^ T.card - 2 * (c : ℝ) = 2 * (m : ℝ) := by
      dsimp [m]; push_cast; rw [h2t]; ring
    rw [hc, hm, h2t, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [htd]
  have hm_sq : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      calc |(m : ℝ)| = |(m : ℝ)| * 1 := (mul_one _).symm
        _ ≤ |(m : ℝ)| * |(m : ℝ)| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (m : ℝ) ^ 2 := by rw [← sq, sq_abs]
  have hd_pos : (0 : ℝ) < (2 : ℝ) ^ (T.card - 1) := by positivity
  calc |((2 : ℝ) ^ (T.card - 1))⁻¹ * (m : ℝ)|
      = ((2 : ℝ) ^ (T.card - 1))⁻¹ * |(m : ℝ)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    _ ≤ ((2 : ℝ) ^ (T.card - 1))⁻¹ * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hm_sq (inv_pos.mpr hd_pos).le
    _ = (2 : ℝ) ^ (T.card - 1) * (((2 : ℝ) ^ (T.card - 1))⁻¹ * (m : ℝ)) ^ 2 := by
        field_simp [hd_pos.ne']

/-- Sharp $2^{t-1}$ level-$t$ Fourier $L_1$-bound from unnormalized $t$-pseudo-influence:
for $1 \le t \le |\iota|$,
$L_{1, t}(f) \le 2^{t - 1} \binom{|\iota|}{t} t\text{-}\mathrm{PI}(f)$. -/
theorem fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    fourierL1At f t ≤
      (2 : ℝ) ^ (t - 1) * (Nat.choose (Fintype.card ι) t : ℝ) * tPseudoInf f t := by
  have hpos : (Nat.choose (Fintype.card ι) t : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos htn)).ne'
  rw [fourierL1At_eq_sum_powersetCard, tPseudoInf_def, mul_assoc, mul_div_cancel₀ _ hpos,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - t) := by positivity
  rw [← talInf_eq_pseudoInf, talInf_def, zmodWalshTransform_chiVec_eq_avg_talDeriv, hTc, abs_mul,
    abs_of_pos (inv_pos.mpr hpow_pos)]
  calc ((2 : ℝ) ^ (Fintype.card ι - t))⁻¹ * |∑ y : {i : ι // i ∉ T} → ZMod 2, talDeriv f T y|
      ≤ ((2 : ℝ) ^ (Fintype.card ι - t))⁻¹ * ∑ y : {i : ι // i ∉ T} → ZMod 2, |talDeriv f T y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hpow_pos).le
    _ ≤ ((2 : ℝ) ^ (Fintype.card ι - t))⁻¹ *
          ∑ y : {i : ι // i ∉ T} → ZMod 2, (2 : ℝ) ^ (t - 1) * talDeriv f T y ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ by
          simpa [hTc] using abs_talDeriv_le_two_pow_sub_one_mul_sq f (hTc ▸ ht1) y)
          (inv_pos.mpr hpow_pos).le
    _ = (2 : ℝ) ^ (t - 1) * (((2 : ℝ) ^ (Fintype.card ι - t))⁻¹ *
          ∑ y : {i : ι // i ∉ T} → ZMod 2, talDeriv f T y ^ 2) := by rw [← Finset.mul_sum]; ring

/-- Level-$t$ Fourier $L_1$-bound from unnormalized $t$-pseudo-influence ($2^t$ form):
for $1 \le t \le |\iota|$,
$L_{1, t}(f) \le 2^t \binom{|\iota|}{t} t\text{-}\mathrm{PI}(f)$. -/
theorem fourierL1At_le_two_pow_mul_choose_mul_tPseudoInf {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    fourierL1At f t ≤ (2 : ℝ) ^ t * (Nat.choose (Fintype.card ι) t : ℝ) * tPseudoInf f t := by
  refine (fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf f ht1 htn).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le t 1))
    (mul_nonneg (Nat.cast_nonneg _) (tPseudoInf_nonneg f t))

/-- Sharp $2^{t-1}$ level-$t$ Fourier $L_1$-bound from unnormalized $t$-influence:
for $1 \le t \le |\iota|$,
$L_{1, t}(f) \le 2^{t - 1} \binom{|\iota|}{t} t\text{-}\mathrm{inf}(f)$. -/
theorem fourierL1At_le_two_pow_sub_one_mul_choose_mul_tInf {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    fourierL1At f t ≤ (2 : ℝ) ^ (t - 1) * (Nat.choose (Fintype.card ι) t : ℝ) * tInf f t := by
  refine (fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf f ht1 htn).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tPseudoInf_le_tInf f ht1 htn) (Nat.cast_nonneg _)) (by positivity)

/-- Level-$t$ Fourier $L_1$-bound from unnormalized $t$-influence ($2^t$ form):
for $1 \le t \le |\iota|$,
$L_{1, t}(f) \le 2^t \binom{|\iota|}{t} t\text{-}\mathrm{inf}(f)$. -/
theorem fourierL1At_le_two_pow_mul_choose_mul_tInf {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    fourierL1At f t ≤ (2 : ℝ) ^ t * (Nat.choose (Fintype.card ι) t : ℝ) * tInf f t := by
  refine (fourierL1At_le_two_pow_mul_choose_mul_tPseudoInf f ht1 htn).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tPseudoInf_le_tInf f ht1 htn) (Nat.cast_nonneg _)) (by positivity)

private lemma factorial_eq_prod_range_sub (n : ℕ) :
    n.factorial = ∏ i ∈ Finset.range n, (n - i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; rw [mul_comm, ← ih]

private lemma pow_div_pow_le_choose {k t : ℕ} (htk : t ≤ k) :
    (k : ℝ) ^ t / (t : ℝ) ^ t ≤ (Nat.choose k t : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hprod_choose : ((t.factorial : ℝ) * (Nat.choose k t : ℝ)) =
        ∏ i ∈ Finset.range t, ((k - i : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range])
    have hprod_fac : (t.factorial : ℝ) = ∏ i ∈ Finset.range t, ((t - i : ℕ) : ℝ) := by
      exact_mod_cast factorial_eq_prod_range_sub t
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hchoose_eq : (Nat.choose k t : ℝ) =
        ∏ i ∈ Finset.range t, (((k - i : ℕ) : ℝ) / ((t - i : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib, ← hprod_choose, ← hprod_fac, mul_div_cancel_left₀ _ hfac_pos.ne']
    rw [hchoose_eq, show (k : ℝ) ^ t / (t : ℝ) ^ t = ∏ _i ∈ Finset.range t, ((k : ℝ) / (t : ℝ)) by
      rw [Finset.prod_const, Finset.card_range, div_pow]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hi_lt : i < t := Finset.mem_range.mp hi
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (calc k * (t - i) = k * t - k * i := Nat.mul_sub k t i
      _ ≤ k * t - t * i := Nat.sub_le_sub_left (Nat.mul_le_mul_right i htk) (k * t)
      _ = (k - i) * t := by rw [Nat.sub_mul, mul_comm i t])

private lemma fourierWeightGe_le_choose_bound {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) {k t : ℕ} {C ℓ : ℝ} (ht1 : 1 ≤ t) (htk : t ≤ k)
    (hkn : k ≤ Fintype.card ι)
    (hbound : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card ι →
      (Nat.choose (Fintype.card ι) m : ℝ) * tPseudoInf f m ≤ C * ℓ ^ m) :
    fourierWeightGe f k ≤ C * ℓ ^ t / (Nat.choose k t : ℝ) := by
  have htn : t ≤ Fintype.card ι := htk.trans hkn
  have hchoose_pos : (0 : ℝ) < (Nat.choose k t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk)
  have hchoose_n_ne : (Nat.choose (Fintype.card ι) t : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos htn)).ne'
  rw [le_div_iff₀' hchoose_pos]
  calc (Nat.choose k t : ℝ) * fourierWeightGe f k
      = ∑ m ∈ Finset.Icc k (Fintype.card ι), (Nat.choose k t : ℝ) * zmodFourierLevelWeight f m := by
        rw [fourierWeightGe_def, Finset.mul_sum]
    _ ≤ ∑ m ∈ Finset.Icc k (Fintype.card ι), (Nat.choose m t : ℝ) * zmodFourierLevelWeight f m :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_choose t (Finset.mem_Icc.mp hm).1)
          (zmodFourierLevelWeight_nonneg f m)
    _ ≤ ∑ m ∈ Finset.Icc t (Fintype.card ι), (Nat.choose m t : ℝ) * zmodFourierLevelWeight f m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left htk) fun _ _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (zmodFourierLevelWeight_nonneg f _)
    _ = (Nat.choose (Fintype.card ι) t : ℝ) * tPseudoInf f t := by
        rw [tPseudoInf_eq_sum_zmodFourierLevelWeight, mul_div_cancel₀ _ hchoose_n_ne]
    _ ≤ C * ℓ ^ t := hbound t ht1 htn

/-- Exponential Fourier tail bound from geometric growth of unnormalized $t$-pseudo-influence:
for nonempty $\iota$, $k \ge 1$, and $\ell > 0$ with $1 \le \mathrm{e}\ell$, if
$\binom{|\iota|}{t}\,t\text{-}\mathrm{PI}(f) \le C \ell^t$ for all $1 \le t \le |\iota|$, then
$W^{\ge k}(f) \le C\,\mathrm{e}\,\ell\,\exp\bigl(-(k - 1)/(\mathrm{e}\ell)\bigr)$. -/
theorem fourierWeightGe_le_of_choose_mul_tPseudoInf_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : (ι → ZMod 2) → ZMod 2) {k : ℕ} {C ℓ : ℝ} (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (heℓ : 1 ≤ Real.exp 1 * ℓ)
    (hbound : ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card ι →
      (Nat.choose (Fintype.card ι) t : ℝ) * tPseudoInf f t ≤ C * ℓ ^ t) :
    fourierWeightGe f k ≤ C * Real.exp 1 * ℓ * Real.exp (-((k : ℝ) - 1) / (Real.exp 1 * ℓ)) := by
  have hC : 0 ≤ C := by
    have h1 := hbound 1 le_rfl Fintype.card_pos
    have hnn : 0 ≤ (Nat.choose (Fintype.card ι) 1 : ℝ) * tPseudoInf f 1 :=
      mul_nonneg (Nat.cast_nonneg _) (tPseudoInf_nonneg f 1)
    exact nonneg_of_mul_nonneg_left (by simpa using hnn.trans h1) hℓ
  by_cases hkn : Fintype.card ι < k
  · rw [fourierWeightGe_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hkn' : k ≤ Fintype.card ι := Nat.le_of_not_lt hkn
    let u : ℝ := Real.exp 1 * ℓ
    have hu_pos : 0 < u := by dsimp [u]; positivity
    by_cases hku : (k : ℝ) < u
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have h1 := fourierWeightGe_le_choose_bound f le_rfl hk hkn' hbound
      rw [pow_one, Nat.choose_one_right] at h1
      have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-((k : ℝ) - 1) / u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by
          rw [neg_div, le_add_neg_iff_add_le, zero_add, div_le_one hu_pos]; linarith)
      calc fourierWeightGe f k ≤ C * ℓ / (k : ℝ) := h1
        _ ≤ C * ℓ := div_le_self (mul_nonneg hC hℓ.le) hk1
        _ ≤ C * ℓ * (Real.exp 1 * Real.exp (-((k : ℝ) - 1) / u)) := by
            conv_lhs => rw [← mul_one (C * ℓ)]
            exact mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hC hℓ.le)
        _ = C * Real.exp 1 * ℓ * Real.exp (-((k : ℝ) - 1) / u) := by ring
    · have huk : u ≤ (k : ℝ) := le_of_not_gt hku
      let t : ℕ := Nat.floor ((k : ℝ) / u)
      have ht1 : 1 ≤ t :=
        Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hu_pos, one_mul]; exact huk)
      have htu_le : (t : ℝ) ≤ (k : ℝ) / u := Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hu_pos.le)
      have htk : t ≤ k := by exact_mod_cast htu_le.trans (div_le_self (Nat.cast_nonneg k) heℓ)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hchoose_pow :
          C * ℓ ^ t / (Nat.choose k t : ℝ) ≤ C * (ℓ * (t : ℝ) / (k : ℝ)) ^ t := by
        have hle_choose := pow_div_pow_le_choose htk
        have hpow_pos : 0 < (k : ℝ) ^ t / (t : ℝ) ^ t := by positivity
        rw [mul_div_assoc, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact (div_le_div_of_nonneg_left (pow_nonneg hℓ.le t) hpow_pos hle_choose).trans_eq (by
          rw [mul_pow, div_pow]; field_simp [hk_pos.ne', ht_pos.ne'])
      have hbase_le : ℓ * (t : ℝ) / (k : ℝ) ≤ Real.exp (-1) := by
        calc ℓ * (t : ℝ) / (k : ℝ)
            ≤ ℓ * ((k : ℝ) / u) / (k : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htu_le hℓ.le) hk_pos.le
          _ = Real.exp (-1) := by
              dsimp [u]; rw [Real.exp_neg]; field_simp [hk_pos.ne', hℓ.ne']
      have hpow_exp : (ℓ * (t : ℝ) / (k : ℝ)) ^ t ≤ Real.exp (-(t : ℝ)) := by
        calc (ℓ * (t : ℝ) / (k : ℝ)) ^ t
            ≤ (Real.exp (-1)) ^ t := pow_le_pow_left₀ (by positivity) hbase_le t
          _ = Real.exp (-(t : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_inv_u : Real.exp (1 - 1 / u) ≤ u := by
        have h1 : 1 / u ≤ Real.exp (1 / u - 1) := by linarith [Real.add_one_le_exp (1 / u - 1)]
        simpa [one_div, ← Real.exp_neg, neg_sub] using inv_anti₀ (by positivity) h1
      have hexp_t_le : Real.exp (-(t : ℝ)) ≤ u * Real.exp (-((k : ℝ) - 1) / u) := by
        have hlt_floor : (k : ℝ) / u - 1 < (t : ℝ) := by
          linarith [Nat.lt_floor_add_one ((k : ℝ) / u)]
        have hle_arg : -(t : ℝ) ≤ (1 - 1 / u) + -((k : ℝ) - 1) / u := by
          have hring : (1 - 1 / u) + -((k : ℝ) - 1) / u = 1 - (k : ℝ) / u := by
            field_simp [hu_pos.ne']; ring
          linarith
        calc Real.exp (-(t : ℝ))
            ≤ Real.exp ((1 - 1 / u) + -((k : ℝ) - 1) / u) := Real.exp_le_exp.mpr hle_arg
          _ = Real.exp (1 - 1 / u) * Real.exp (-((k : ℝ) - 1) / u) := Real.exp_add _ _
          _ ≤ u * Real.exp (-((k : ℝ) - 1) / u) :=
              mul_le_mul_of_nonneg_right hexp_inv_u (Real.exp_pos _).le
      calc fourierWeightGe f k
          ≤ C * ℓ ^ t / (Nat.choose k t : ℝ) :=
            fourierWeightGe_le_choose_bound f ht1 htk hkn' hbound
        _ ≤ C * (ℓ * (t : ℝ) / (k : ℝ)) ^ t := hchoose_pow
        _ ≤ C * Real.exp (-(t : ℝ)) := mul_le_mul_of_nonneg_left hpow_exp hC
        _ ≤ C * (u * Real.exp (-((k : ℝ) - 1) / u)) := mul_le_mul_of_nonneg_left hexp_t_le hC
        _ = C * Real.exp 1 * ℓ * Real.exp (-((k : ℝ) - 1) / (Real.exp 1 * ℓ)) := by
            dsimp [u]; ring

/-- Exponential Fourier tail bound from geometric growth of unnormalized $t$-influence:
for nonempty $\iota$, $k \ge 1$, and $\ell > 0$ with $1 \le \mathrm{e}\ell$, if
$\binom{|\iota|}{t}\,t\text{-}\mathrm{inf}(f) \le C \ell^t$ for all $1 \le t \le |\iota|$, then
$W^{\ge k}(f) \le C\,\mathrm{e}\,\ell\,\exp\bigl(-(k - 1)/(\mathrm{e}\ell)\bigr)$. -/
theorem fourierWeightGe_le_of_choose_mul_tInf_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : (ι → ZMod 2) → ZMod 2) {k : ℕ} {C ℓ : ℝ} (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (heℓ : 1 ≤ Real.exp 1 * ℓ)
    (hbound : ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card ι →
      (Nat.choose (Fintype.card ι) t : ℝ) * tInf f t ≤ C * ℓ ^ t) :
    fourierWeightGe f k ≤ C * Real.exp 1 * ℓ * Real.exp (-((k : ℝ) - 1) / (Real.exp 1 * ℓ)) :=
  fourierWeightGe_le_of_choose_mul_tPseudoInf_le f hk hℓ heℓ fun t ht1 htn ↦
    (mul_le_mul_of_nonneg_left (tPseudoInf_le_tInf f ht1 htn) (Nat.cast_nonneg _)).trans
      (hbound t ht1 htn)

end TalLemmas

section TalCounterexamples

private lemma sum_zmod2_bilinear (p q : ZMod 2) :
    |∑ a : ZMod 2, ∑ b : ZMod 2, zmod2Sign (a * b + p * a + q * b)| = 2 := by
  simp_rw [sum_zmod2]
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q with rfl | rfl <;>
    norm_num [zmod2Sign_zero, zmod2Sign_one, zmod2Sign_two, zmod2Sign_three]

private lemma zmodWalshTransform_const_zero {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    zmodWalshTransform (fun _ : ι → ZMod 2 ↦ (0 : ZMod 2)) u = if u = 0 then 1 else 0 := by
  classical
  have h0 : zmodWalshTransform (fun _ : ι → ZMod 2 ↦ (0 : ZMod 2)) 0 = 1 := by
    rw [zmodWalshTransform_zero_eq_one_sub_two_mul_prob]; simp [zero_ne_one]
  by_cases hu : u = 0
  · subst hu; simp [h0]
  · simp only [hu, ↓reduceIte]
    have hsum := sum_zmodWalshTransform_sq (fun _ : ι → ZMod 2 ↦ (0 : ZMod 2))
    rw [← Finset.add_sum_erase Finset.univ
      (fun α ↦ zmodWalshTransform (fun _ : ι → ZMod 2 ↦ (0 : ZMod 2)) α ^ 2)
      (Finset.mem_univ (0 : ι → ZMod 2)), h0, one_pow, add_eq_left] at hsum
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum u
      (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩))

private lemma zmodWalshTransform_coord {ι : Type*} [Fintype ι] (i₀ : ι) (u : ι → ZMod 2) :
    zmodWalshTransform (fun x : ι → ZMod 2 ↦ x i₀) u = if u = singleOne i₀ then 1 else 0 := by
  have hfun : (fun x : ι → ZMod 2 ↦ x i₀) =
      fun x ↦ dotProduct (singleOne i₀) x + (fun _ ↦ (0 : ZMod 2)) x := by
    ext x; rw [singleOne_dotProduct, add_zero]
  rw [hfun, zmodWalshTransform_dotProduct_add, zmodWalshTransform_const_zero]
  by_cases hu : u = singleOne i₀
  · subst hu; simp [zmod2_vec_add_self]
  · have hne : singleOne i₀ + u ≠ 0 := fun h ↦ hu (by
      have := congrArg (singleOne i₀ + ·) h; rwa [zmod2_add_add_cancel, add_zero] at this)
    simp [hu, hne]

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hle : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [Real.exp_neg] at h1; simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h1
  have hpow : Real.exp 1 = Real.exp (1 / 4 : ℝ) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 4, show (4 / 3 : ℝ) ^ 4 < 4 by norm_num]

/-- Counterexample refuting $L_{1, t}(f) \le 2^t \cdot t\text{-}\mathrm{PI}(f)$ without
$\binom{|\iota|}{t}$: for $f(x) = x_0 x_1 + x_2 x_3$ on $\mathrm{Fin}\,4 \to \mathrm{ZMod}\,2$ at
$t = 2$, $L_{1, 2}(f) = 3/2 > 1 = 2^2 \cdot 2\text{-}\mathrm{PI}(f)$. -/
theorem erratum_tal_lemma34_normalized_pseudoInf_witness :
    ∃ f : (Fin 4 → ZMod 2) → ZMod 2, (2 : ℝ) ^ 2 * tPseudoInf f 2 < fourierL1At f 2 := by
  let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1 + x 2 * x 3
  refine ⟨f, ?_⟩
  let e : (Fin 4 → ZMod 2) ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ ((x 0, x 1), (x 2, x 3))
      invFun := fun p i ↦ match i with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2.1 | 3 => p.2.2
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hwalsh_abs : ∀ u : Fin 4 → ZMod 2, |zmodWalshTransform f u| = 1 / 4 := fun u ↦ by
    rw [zmodWalshTransform_apply, zmodFourier_apply, Fintype.card_fin, sum_zmodCube_eq_pi,
      ← Equiv.sum_comp e.symm]
    have hprod :
        (∑ p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
            zmod2Sign (f (e.symm p)) * zmod2Sign (dotProduct (e.symm p) u)) =
          (∑ a : ZMod 2, ∑ b : ZMod 2, zmod2Sign (a * b + u 0 * a + u 1 * b)) *
            (∑ c : ZMod 2, ∑ d : ZMod 2, zmod2Sign (c * d + u 2 * c + u 3 * d)) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← zmod2Sign_add, ← zmod2Sign_add]; congr 1
      change (a * b + c * d) + dotProduct (e.symm ((a, b), (c, d))) u =
        (a * b + u 0 * a + u 1 * b) + (c * d + u 2 * c + u 3 * d)
      simp only [dotProduct, Fin.sum_univ_four, e, Equiv.coe_fn_symm_mk]; ring
    rw [hprod, abs_mul, abs_mul, sum_zmod2_bilinear (u 0) (u 1), sum_zmod2_bilinear (u 2) (u 3)]
    norm_num
  have hwalsh_sq : ∀ u : Fin 4 → ZMod 2, zmodWalshTransform f u ^ 2 = 1 / 16 := fun u ↦ by
    rw [← sq_abs, hwalsh_abs u]; norm_num
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  have hl1 : fourierL1At f 2 = 3 / 2 := by
    rw [fourierL1At_eq_sum_powersetCard]; simp_rw [hwalsh_abs, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hc2, nsmul_eq_mul]; norm_num
  have hpi : tPseudoInf f 2 = 1 / 4 := by
    have hwt : ∀ k : ℕ, k ≤ 4 →
        zmodFourierLevelWeight f k = (Nat.choose 4 k : ℝ) / 16 := fun k _ ↦ by
      rw [zmodFourierLevelWeight_eq_sum_powersetCard]; simp_rw [hwalsh_sq, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [tPseudoInf_eq_sum_zmodFourierLevelWeight, Fintype.card_fin,
      show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hwt 2 (by decide), hwt 3 (by decide),
      hwt 4 (by decide), hc2, hc3, Nat.choose_self]; norm_num
  rw [hl1, hpi]; norm_num

private lemma card_fin16_powersetCard_two_filter (i₀ : Fin 16) :
    (((Finset.univ : Finset (Fin 16)).powersetCard 2).filter fun T ↦ i₀ ∈ T).card = 15 := by
  have hbij :
      (((Finset.univ : Finset (Fin 16)).powersetCard 2).filter fun T ↦ i₀ ∈ T).card =
        ((Finset.univ.erase i₀).powersetCard 1).card :=
    Finset.card_bij (fun T _ ↦ T.erase i₀)
      (fun T hT ↦ Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset_erase i₀ (Finset.subset_univ _)).trans (by simp),
          by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hT).2,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]⟩)
      (fun T₁ hT₁ T₂ hT₂ h ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, h])
      (fun S hS ↦ by
        have hS' := Finset.mem_powersetCard.mp hS
        have hi₀n : i₀ ∉ S := fun h0 ↦ (Finset.mem_erase.mp (hS'.1 h0)).1 rfl
        exact ⟨insert i₀ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi₀n, hS'.2]⟩,
          Finset.mem_insert_self _ _⟩, Finset.erase_insert hi₀n⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]; decide

private lemma sum_addRight_zmodCube {ι : Type*} [Fintype ι] (v : ι → ZMod 2)
    (g : (ι → ZMod 2) → ℝ) :
    (@Finset.univ (ι → ZMod 2) instFintypeZModCube).sum (fun x ↦ g (x + v)) =
      (@Finset.univ (ι → ZMod 2) instFintypeZModCube).sum g :=
  Equiv.sum_comp (Equiv.addRight v) g

private lemma zmodAutoCorr_andFirstTwo_eq {n : ℕ} (α : Fin (n + 2) → ZMod 2) :
    zmodAutoCorr (fun x : Fin (n + 2) → ZMod 2 ↦ x 0 * x 1) α =
      if α 0 = 0 ∧ α 1 = 0 then 1 else 0 := by
  let f : (Fin (n + 2) → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  change zmodAutoCorr f α = _
  have h01_ne : (0 : Fin (n + 2)) ≠ 1 := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_one] at hv; omega
  by_cases h01 : α 0 = 0 ∧ α 1 = 0
  · simp only [h01, and_self, ↓reduceIte]
    exact (zmodAutoCorr_eq_one_iff f α).mpr fun x ↦ by simp [f, h01.1, h01.2]
  · simp only [h01, ↓reduceIte]
    have hshift : ∃ i : Fin (n + 2), ∀ x : Fin (n + 2) → ZMod 2,
        f (x + singleOne i) + f (x + singleOne i + α) = (f x + f (x + α)) + 1 := by
      by_cases ha1 : α 1 = 1
      · refine ⟨0, fun x ↦ ?_⟩
        simp only [f, Pi.add_apply, singleOne_apply_same, singleOne_apply_ne h01_ne.symm,
          add_zero, ha1]
        exact (by decide : ∀ a b c : ZMod 2,
          (a + 1) * b + (a + 1 + c) * (b + 1) = a * b + (a + c) * (b + 1) + 1) (x 0) (x 1) (α 0)
      · have ha1_0 : α 1 = 0 := (zmod2_eq_zero_or_one (α 1)).resolve_right ha1
        have ha0_1 : α 0 = 1 := (zmod2_eq_zero_or_one (α 0)).resolve_left fun h0 ↦ h01 ⟨h0, ha1_0⟩
        refine ⟨1, fun x ↦ ?_⟩
        simp only [f, Pi.add_apply, singleOne_apply_same, singleOne_apply_ne h01_ne,
          add_zero, ha0_1, ha1_0]
        exact (by decide : ∀ a b : ZMod 2,
          a * (b + 1) + (a + 1) * (b + 1) = a * b + (a + 1) * b + 1) (x 0) (x 1)
    obtain ⟨i, hflip⟩ := hshift
    have hneg : zmodAutoCorr f α = -zmodAutoCorr f α := by
      rw [zmodAutoCorr_apply, @autoCorrG_apply _ _ instFintypeZModCube]
      conv_lhs =>
        rw [← sum_addRight_zmodCube (singleOne i) (fun x ↦ zmod2Sign (f x + f (x + α)))]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by
        rw [hflip x, zmod2Sign_add, zmod2Sign_one, mul_neg_one])
    linarith

private lemma setInf_andFirstTwo_le {n : ℕ} {T : Finset (Fin (n + 2))} (hTc : T.card = 2) :
    setInf (fun x : Fin (n + 2) → ZMod 2 ↦ x 0 * x 1) T ≤
      (if (0 : Fin (n + 2)) ∈ T then (1 / 2 : ℝ) else 0) +
        (if (1 : Fin (n + 2)) ∈ T then (1 / 2 : ℝ) else 0) -
        (if (0 : Fin (n + 2)) ∈ T ∧ (1 : Fin (n + 2)) ∈ T then (1 / 4 : ℝ) else 0) := by
  let f : (Fin (n + 2) → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  change setInf f T ≤ _
  have h01_ne : (0 : Fin (n + 2)) ≠ 1 := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_one] at hv; omega
  by_cases h01 : (0 : Fin (n + 2)) ∈ T ∧ (1 : Fin (n + 2)) ∈ T
  · have hT01 : T = {0, 1} := (Finset.eq_of_subset_of_card_le (fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj' <;>
        [exact h01.1; exact (Finset.mem_singleton.mp hj') ▸ h01.2])
      (by rw [hTc, Finset.card_pair h01_ne])).symm
    subst hT01
    have hm0 : (0 : Fin (n + 2)) ∈ ({0, 1} : Finset (Fin (n + 2))) := by simp
    have hm1 : (1 : Fin (n + 2)) ∈ ({0, 1} : Finset (Fin (n + 2))) := by simp
    rw [setInf_def, Finset.card_pair h01_ne]
    simp only [hm0, hm1, and_self, ↓reduceIte]
    have hsum :
        (∑ α ∈ (@Finset.univ (Fin (n + 2) → ZMod 2) instFintypeZModCube).filter
            (fun α ↦ coordLE α (chiVec {0, 1})), zmodAutoCorr f α) = 1 := by
      simp_rw [f, zmodAutoCorr_andFirstTwo_eq]
      rw [Finset.sum_eq_single (0 : Fin (n + 2) → ZMod 2)]
      · simp
      · intro α hα hne
        split_ifs with h01'
        · exfalso; apply hne; ext i
          have hle := coordLE_chiVec_iff_forall_notMem.mp (Finset.mem_filter.mp hα).2
          rcases eq_or_ne i 0 with rfl | hi0
          · exact h01'.1
          · rcases eq_or_ne i 1 with rfl | hi1
            · exact h01'.2
            · exact hle i (fun hm ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> contradiction)
        · rfl
      · intro h0; rw [Finset.mem_filter] at h0; exact absurd ⟨by simp, zero_coordLE _⟩ h0
    rw [show (∑ α ∈ _, zmodAutoCorr f α) = 1 from hsum]; norm_num
  · simp only [h01, ↓reduceIte, sub_zero]
    by_cases hor : (0 : Fin (n + 2)) ∈ T ∨ (1 : Fin (n + 2)) ∈ T
    · have hex : ∃ j ∈ T, j ≠ (0 : Fin (n + 2)) ∧ j ≠ (1 : Fin (n + 2)) := by
        by_contra! hall
        rcases hor with h0 | h1
        · obtain ⟨j, hjT, hj0⟩ := Finset.exists_mem_ne (by rw [hTc]; decide : 1 < T.card) 0
          exact h01 ⟨h0, hall j hjT hj0 ▸ hjT⟩
        · obtain ⟨j, hjT, hj1⟩ := Finset.exists_mem_ne (by rw [hTc]; decide : 1 < T.card) 1
          exact hj1 (hall j hjT (fun hj0 ↦ h01 ⟨hj0 ▸ hjT, h1⟩))
      rcases hex with ⟨j, hjT, hj0, hj1⟩
      have hne : (0 : Fin (n + 2) → ZMod 2) ≠ singleOne j := by
        intro h; have hj := congrFun h j; simp [singleOne_apply_same] at hj
      have hpair : ({0, singleOne j} : Finset (Fin (n + 2) → ZMod 2)) ⊆
          (@Finset.univ (Fin (n + 2) → ZMod 2) instFintypeZModCube).filter
            (fun α ↦ coordLE α (chiVec T)) := by
        intro α hα; rw [Finset.mem_filter]; refine ⟨by simp, ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hα'
        · exact zero_coordLE _
        · rw [Finset.mem_singleton.mp hα']
          exact coordLE_chiVec_iff_forall_notMem.mpr
            fun i hi ↦ singleOne_apply_ne (fun heq ↦ hi (heq ▸ hjT))
      have hsum2 :
          (∑ α ∈ ({0, singleOne j} : Finset (Fin (n + 2) → ZMod 2)), zmodAutoCorr f α) ≤
            ∑ α ∈ (@Finset.univ (Fin (n + 2) → ZMod 2) instFintypeZModCube).filter
              (fun α ↦ coordLE α (chiVec T)), zmodAutoCorr f α :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair fun α _ _ ↦ by
          dsimp only [f]; rw [zmodAutoCorr_andFirstTwo_eq]; split_ifs <;> norm_num
      rw [Finset.sum_pair hne, zmodAutoCorr_zero] at hsum2
      dsimp only [f] at hsum2
      rw [zmodAutoCorr_andFirstTwo_eq] at hsum2
      have h01j : singleOne j 0 = 0 ∧ singleOne j 1 = 0 :=
        ⟨singleOne_apply_ne hj0.symm, singleOne_apply_ne hj1.symm⟩
      simp only [h01j, and_self, ↓reduceIte] at hsum2
      have hle_half : setInf f T ≤ 1 / 2 := by rw [setInf_def, hTc]; linarith
      rcases hor with h0 | h1
      · have h1n : (1 : Fin (n + 2)) ∉ T := fun h1 ↦ h01 ⟨h0, h1⟩
        simp only [h0, h1n, ↓reduceIte, add_zero]; exact hle_half
      · have h0n : (0 : Fin (n + 2)) ∉ T := fun h0 ↦ h01 ⟨h0, h1⟩
        simp only [h0n, h1, ↓reduceIte, zero_add]; exact hle_half
    · push Not at hor
      have hdeg : IsDegenerateOn f T := (isDegenerateOn_iff_eq_of_notMem).mpr fun x y hxy ↦ by
        simp [f, hxy 0 hor.1, hxy 1 hor.2]
      rw [(setInf_eq_zero_iff_isDegenerateOn f T).mpr hdeg]; simp [hor.1, hor.2]

/-- Counterexample refuting $L_{1, t}(f) \le 2^t \cdot t\text{-}\mathrm{inf}(f)$ without
$\binom{|\iota|}{t}$: for $f(x) = x_0 x_1$ on $\mathrm{Fin}\,16 \to \mathrm{ZMod}\,2$ at $t = 2$,
$L_{1, 2}(f) \ge 1/2 > 59/120 \ge 2^2 \cdot 2\text{-}\mathrm{inf}(f)$. -/
theorem erratum_tal_lemma34_normalized_tInf_witness :
    ∃ f : (Fin 16 → ZMod 2) → ZMod 2, (2 : ℝ) ^ 2 * tInf f 2 < fourierL1At f 2 := by
  let f : (Fin 16 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  refine ⟨f, ?_⟩
  let T01 : Finset (Fin 16) := {0, 1}
  have hT01_card : T01.card = 2 := Finset.card_pair (by decide)
  have hl1_ge : 1 / 2 ≤ fourierL1At f 2 := by
    have huniv : (Finset.univ : Finset {i : Fin 16 // i ∈ T01}) =
        {⟨0, by simp [T01]⟩, ⟨1, by simp [T01]⟩} := by
      ext ⟨i, hi⟩; simp [T01, eq_comm] at hi ⊢
    let e2 : ZMod 2 × ZMod 2 ≃ ({i : Fin 16 // i ∈ T01} → ZMod 2) :=
      { toFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
        invFun := fun β ↦ (β ⟨0, by simp [T01]⟩, β ⟨1, by simp [T01]⟩)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun β ↦ funext fun ⟨i, hi⟩ ↦ by
          have hi' : i = 0 ∨ i = 1 := by
            simp only [T01, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
          rcases hi' with rfl | rfl <;> rfl }
    have htd : ∀ y : {i : Fin 16 // i ∉ T01} → ZMod 2, talDeriv f T01 y = -1 / 2 := fun y ↦ by
      rw [talDeriv_def, hT01_card, sum_zmodCube_eq_pi, ← Equiv.sum_comp e2, Fintype.sum_prod_type]
      have hpt : ∀ a b : ZMod 2, zmod2Sign ((hammingNorm (e2 (a, b)) : ZMod 2) +
          restrictInZMod f T01 (e2 (a, b)) y) = zmod2Sign (a * b + a + b) := fun a b ↦ by
        congr 1
        rw [← dotProduct_one_eq_natCast_hammingNorm, dotProduct, huniv,
          Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
          restrictInZMod_apply]
        dsimp [f, e2]; simp [T01]; ring
      simp_rw [hpt, sum_zmod2]
      norm_num [zmod2Sign_zero, zmod2Sign_one, zmod2Sign_two, zmod2Sign_three]
    have hval : zmodWalshTransform f (chiVec T01) = -1 / 2 := by
      rw [zmodWalshTransform_chiVec_eq_avg_talDeriv]
      simp_rw [htd, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hT01_card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    rw [fourierL1At_eq_sum_powersetCard]
    have hle := Finset.single_le_sum
      (fun T (_ : T ∈ _) ↦ abs_nonneg (zmodWalshTransform f (chiVec T)))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT01_card⟩)
    rw [hval, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at hle; exact hle
  let P2 : Finset (Finset (Fin 16)) := (Finset.univ : Finset (Fin 16)).powersetCard 2
  have hsum_mem : ∀ i₀ : Fin 16,
      (∑ T ∈ P2, if i₀ ∈ T then (1 / 2 : ℝ) else 0) = 15 / 2 := fun i₀ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_fin16_powersetCard_two_filter i₀, nsmul_eq_mul]
    norm_num
  have hsum_01 :
      (∑ T ∈ P2, if (0 : Fin 16) ∈ T ∧ (1 : Fin 16) ∈ T then (1 / 4 : ℝ) else 0) = 1 / 4 := by
    have hfilt : P2.filter (fun T ↦ (0 : Fin 16) ∈ T ∧ (1 : Fin 16) ∈ T) = {T01} := by
      ext T; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hT, h0, h1⟩ ↦ (Finset.eq_of_subset_of_card_le (fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj' <;>
          [exact h0; exact (Finset.mem_singleton.mp hj') ▸ h1])
        (by rw [hT01_card, (Finset.mem_powersetCard.mp hT).2])).symm,
        fun h ↦ by subst h; exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT01_card⟩,
          by simp [T01]⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  have hsum_le : (∑ T ∈ P2, setInf f T) ≤ 59 / 4 :=
    (Finset.sum_le_sum fun T hT ↦ setInf_andFirstTwo_le (Finset.mem_powersetCard.mp hT).2).trans_eq
      (by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_mem 0, hsum_mem 1, hsum_01]
          norm_num)
  have hc16 : Nat.choose 16 2 = 120 := by decide
  have htinf_le : tInf f 2 ≤ 59 / 480 := by
    rw [tInf_def, Fintype.card_fin, hc16]; norm_num; linarith
  linarith

/-- Counterexample refuting the normalized exponential Fourier tail inequality without the
$\binom{|\iota|}{t}$ factor: for $f(x) = x_0$ on $\mathrm{Fin}\,4 \to \mathrm{ZMod}\,2$ with
$C = 1$, $\ell = 1/4$, and $k = 1$, every $t \in [1, 4]$ satisfies
$t\text{-}\mathrm{PI}(f) \le C \ell^t$, yet
$W^{\ge 1}(f) = 1 > \mathrm{e}/4 = C\,\mathrm{e}\,\ell\,\mathrm{e}^{-(1-1)/(\mathrm{e}\ell)}$. -/
theorem erratum_tal_lemma31_normalized_witness :
    ∃ (f : (Fin 4 → ZMod 2) → ZMod 2) (C ℓ : ℝ) (k : ℕ),
      1 ≤ k ∧ 0 < ℓ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card (Fin 4) → tPseudoInf f t ≤ C * ℓ ^ t) ∧
        C * Real.exp 1 * ℓ * Real.exp (-((k : ℝ) - 1) / (Real.exp 1 * ℓ)) <
          fourierWeightGe f k := by
  let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0
  refine ⟨f, 1, 1 / 4, 1, le_rfl, by norm_num, ?_, ?_⟩
  · have hwt1 : zmodFourierLevelWeight f 1 = 1 := by
      rw [zmodFourierLevelWeight_eq_sum_powersetCard, Finset.powersetCard_one, Finset.sum_map]
      simp_rw [Function.Embedding.coeFn_mk, ← singleOne_eq_chiVec_singleton]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp [f, zmodWalshTransform_coord]
      · intro i _ hi
        have hne : singleOne i ≠ singleOne (0 : Fin 4) := fun h ↦ by
          have hi0 := congrFun h i; simp [singleOne_apply_same, singleOne_apply_ne hi] at hi0
        simp [f, zmodWalshTransform_coord, hne]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin 4)) h
    have hwt_ne : ∀ m : ℕ, m ≠ 1 → zmodFourierLevelWeight f m = 0 := fun m hm ↦ by
      rw [zmodFourierLevelWeight_eq_sum_powersetCard]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hne : chiVec T ≠ singleOne (0 : Fin 4) := fun h ↦
        hm (by rw [← (Finset.mem_powersetCard.mp hT).2, ← hammingNorm_chiVec T, h,
          hammingNorm_singleOne])
      rw [show zmodWalshTransform f (chiVec T) = 0 by simp [f, zmodWalshTransform_coord, hne],
        sq, zero_mul]
    intro t ht1 _
    rcases eq_or_lt_of_le ht1 with rfl | ht2
    · rw [tPseudoInf_eq_sum_zmodFourierLevelWeight, Fintype.card_fin,
        show Finset.Icc 1 4 = insert 1 (Finset.Icc 2 4) by decide,
        Finset.sum_insert (by decide), hwt1, Finset.sum_eq_zero fun m hm ↦ by
          rw [hwt_ne m (by have := (Finset.mem_Icc.mp hm).1; omega), mul_zero], add_zero]
      norm_num
    · rw [tPseudoInf_eq_sum_zmodFourierLevelWeight, Fintype.card_fin,
        Finset.sum_eq_zero fun m hm ↦ by
          rw [hwt_ne m (by have := (Finset.mem_Icc.mp hm).1; omega), mul_zero], zero_div]
      positivity
  · have hge : fourierWeightGe f 1 = 1 := by
      rw [fourierWeightGe_def, Fintype.card_fin, ← sum_zmodFourierLevelWeight_eq_one f,
        Fintype.card_fin, show Finset.range 5 = insert 0 (Finset.Icc 1 4) by decide,
        Finset.sum_insert (by decide)]
      have hne : (0 : Fin 4 → ZMod 2) ≠ singleOne 0 := by
        intro h; have h0 := congrFun h 0; simp [singleOne_apply_same] at h0
      rw [zmodFourierLevelWeight_zero,
        show zmodWalshTransform f 0 = 0 by simp [f, zmodWalshTransform_coord, hne],
        sq, zero_mul, zero_add]
    rw [hge]; simp only [Nat.cast_one, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one,
      one_mul]; linarith [exp_one_lt_four]

end TalCounterexamples
end TalEquivalenceAndBounds
end Papers.arxiv_2107_08676
