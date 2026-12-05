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

public import Papers.arxiv_2107_08676.SetInfluence

/-!
# Probabilistic Interpretations and Junta Bounds for Set-Variable Influence

Probabilistic interpretations $\mu_f(T)$ and $I_f(T)$ of set-variable influence
$\mathrm{inf}_f(T)$, the equality $\mu_f(T) = I_f(T) = \mathrm{inf}_f(T)/2$ and its spectral,
degeneracy, monotonicity, and sub-additivity consequences, $t$-influence upper bounds for
$s$-juntas, $\varepsilon$-farness from $s$-juntas with lower bounds on
$\mathrm{inf}_f(\overline{S})$ and $I_f(\overline{S})$, and separating witnesses on
$\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$.

## Main declarations

- `Papers.arxiv_2107_08676.probShiftInf`, `Papers.arxiv_2107_08676.probShiftInf_def`,
  `Papers.arxiv_2107_08676.probShiftInf_nonneg`, `Papers.arxiv_2107_08676.probShiftInf_le_one`,
  `Papers.arxiv_2107_08676.probShiftInf_empty`: probabilistic shift-disagreement influence
  $\mu_f(T)$, $[0, 1]$-boundedness, and empty-set evaluation.
- `Papers.arxiv_2107_08676.blaisInf_eq_prob_restrictZMod`: restricted-cube representation of Blais
  influence $I_f(T)$ in terms of `BooleanFunction.restrictZMod`.
- `Papers.arxiv_2107_08676.probShiftInf_eq_half_setInf`,
  `Papers.arxiv_2107_08676.blaisInf_eq_half_setInf`,
  `Papers.arxiv_2107_08676.probShiftInf_eq_blaisInf`: equality
  $\mu_f(T) = I_f(T) = \mathrm{inf}_f(T) / 2$.
- `Papers.arxiv_2107_08676.probShiftInf_le_half`, `Papers.arxiv_2107_08676.blaisInf_le_half`,
  `Papers.arxiv_2107_08676.blaisInf_empty`,
  `Papers.arxiv_2107_08676.blaisInf_eq_half_sum_walshTransform_sq`,
  `Papers.arxiv_2107_08676.blaisInf_eq_zero_iff_isDegenerateOn`,
  `Papers.arxiv_2107_08676.blaisInf_mono`,
  `Papers.arxiv_2107_08676.blaisInf_le_blaisInf_union_left`,
  `Papers.arxiv_2107_08676.blaisInf_le_blaisInf_union_right`,
  `Papers.arxiv_2107_08676.blaisInf_union_le_add`: $1/2$-upper bounds, empty evaluation, spectral
  formula, degeneracy characterization, monotonicity, and sub-additivity of
  `Papers.arxiv_2107_08676.blaisInf`.
- `Papers.arxiv_2107_08676.tInf_le_of_isZModJunta`,
  `Papers.arxiv_2107_08676.tInf_one_le_of_isZModJunta`,
  `Papers.arxiv_2107_08676.totalVarInf_le_of_isZModJunta`: $t$-influence and total-influence upper
  bounds for $s$-juntas.
- `Papers.arxiv_2107_08676.IsFarFromZModJunta`, `Papers.arxiv_2107_08676.isFarFromZModJunta_def`,
  `Papers.arxiv_2107_08676.isFarFromZModJunta_iff`,
  `Papers.arxiv_2107_08676.two_mul_le_setInf_complFinset_of_isFarFromZModJunta`,
  `Papers.arxiv_2107_08676.le_blaisInf_complFinset_of_isFarFromZModJunta`: $\varepsilon$-farness
  from $s$-juntas and lower bounds $2\varepsilon \le \mathrm{inf}_f(\overline{S})$ and
  $\varepsilon \le I_f(\overline{S})$ for $|S| \le s$.
- `Papers.arxiv_2107_08676.dictatorZMod`, `Papers.arxiv_2107_08676.dictatorZMod_def`,
  `Papers.arxiv_2107_08676.isZModJunta_dictatorZMod`,
  `Papers.arxiv_2107_08676.isFarFromZModJunta_andTwoZMod`,
  `Papers.arxiv_2107_08676.not_isZModJunta_andTwoZMod`,
  `Papers.arxiv_2107_08676.isFarFromZModJunta_xorTwoZMod`,
  `Papers.arxiv_2107_08676.not_isZModJunta_xorTwoZMod`,
  `Papers.arxiv_2107_08676.not_isFarFromZModJunta_dictatorZMod_fin_two`: concrete junta,
  far-from-junta, and sharpness witnesses on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$.

## Source correspondence

- `output.tex`:
  - Subsection `\label{subsec-prob}`:
    - `\eqref{eqn-mu}`: `Papers.arxiv_2107_08676.probShiftInf`,
      `Papers.arxiv_2107_08676.probShiftInf_def`, `Papers.arxiv_2107_08676.probShiftInf_nonneg`,
      `Papers.arxiv_2107_08676.probShiftInf_le_one`, `Papers.arxiv_2107_08676.probShiftInf_empty`.
    - `\eqref{eqn-nu}`: `Papers.arxiv_2107_08676.blaisInf_eq_prob_restrictZMod`.
    - Theorem `\label{thm-inf-prob}`: `Papers.arxiv_2107_08676.probShiftInf_eq_half_setInf`,
      `Papers.arxiv_2107_08676.blaisInf_eq_half_setInf`,
      `Papers.arxiv_2107_08676.probShiftInf_eq_blaisInf`.
    - Line 857: `Papers.arxiv_2107_08676.probShiftInf_le_half`,
      `Papers.arxiv_2107_08676.blaisInf_le_half`.
    - Remark `\label{rem-blais}`: `Papers.arxiv_2107_08676.blaisInf_eq_half_sum_walshTransform_sq`,
      `Papers.arxiv_2107_08676.blaisInf_eq_zero_iff_isDegenerateOn`,
      `Papers.arxiv_2107_08676.blaisInf_mono`,
      `Papers.arxiv_2107_08676.blaisInf_le_blaisInf_union_left`,
      `Papers.arxiv_2107_08676.blaisInf_le_blaisInf_union_right`,
      `Papers.arxiv_2107_08676.blaisInf_union_le_add`.
  - Subsection `\label{subsec-junta}`:
    - Proposition `\label{prop-junta-upp-bnd}`: `Papers.arxiv_2107_08676.tInf_le_of_isZModJunta`,
      `Papers.arxiv_2107_08676.tInf_one_le_of_isZModJunta`,
      `Papers.arxiv_2107_08676.totalVarInf_le_of_isZModJunta`.
    - Lines 894–896: `Papers.arxiv_2107_08676.IsFarFromZModJunta`,
      `Papers.arxiv_2107_08676.isFarFromZModJunta_def`,
      `Papers.arxiv_2107_08676.isFarFromZModJunta_iff`,
      `Papers.arxiv_2107_08676.le_blaisInf_complFinset_of_isFarFromZModJunta`.
    - Proposition `\label{prop-junta}`:
      `Papers.arxiv_2107_08676.two_mul_le_setInf_complFinset_of_isFarFromZModJunta`.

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

private lemma sum_zmod2 (g : ZMod 2 → ℝ) : ∑ c : ZMod 2, g c = g 0 + g 1 :=
  Fin.sum_univ_two g

private lemma card_zmodCube_fintype (κ : Type*) [Fintype κ] :
    Fintype.card (κ → ZMod 2) = 2 ^ Fintype.card κ := by
  classical
  rw [Subsingleton.elim instFintypeZModCube Pi.instFintype, Fintype.card_fun, ZMod.card]

private lemma card_subtype_notMem_cube (ι : Type*) [Fintype ι] (T : Finset ι) :
    Fintype.card ({i : ι // i ∉ T} → ZMod 2) = 2 ^ (Fintype.card ι - T.card) := by
  classical
  rw [card_zmodCube_fintype, Fintype.card_subtype_compl, Fintype.card_coe]

private lemma card_subtype_mem_cube {ι : Type*} (T : Finset ι) :
    Fintype.card ({i : ι // i ∈ T} → ZMod 2) = 2 ^ T.card := by
  rw [card_zmodCube_fintype, Fintype.card_coe]

private lemma card_coordLE_chiVec_subtype {ι : Type*} [Fintype ι] (T : Finset ι) :
    Fintype.card {α : ι → ZMod 2 // coordLE α (chiVec T)} = 2 ^ T.card := by
  rw [Fintype.card_subtype, pow_card_eq_card_coordLE_chiVec]

private def zmodSplitEquiv {ι : Type*} (T : Finset ι) :
    (ι → ZMod 2) ≃ ({i : ι // i ∉ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) := by
  classical exact
    { toFun := fun x ↦ (fun i ↦ x i.1, fun i ↦ x i.1)
      invFun := fun p i ↦ if hi : i ∈ T then p.2 ⟨i, hi⟩ else p.1 ⟨i, hi⟩
      left_inv := fun x ↦ funext fun i ↦ by by_cases hi : i ∈ T <;> simp [hi]
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.2])
        (funext fun i ↦ by simp [i.2]) }

private lemma card_filter_prod_ne_div_eq_two_mul_zmodVar {κ : Type*} [Fintype κ]
    (g : (κ → ZMod 2) → ZMod 2) :
    ((Finset.univ.filter fun p : (κ → ZMod 2) × (κ → ZMod 2) ↦ g p.1 ≠ g p.2).card : ℝ) /
        ((2 : ℝ) ^ Fintype.card κ * (2 : ℝ) ^ Fintype.card κ) =
      2 * zmodVar g := by
  let A : Finset (κ → ZMod 2) := zmodFunSupport g
  let B : Finset (κ → ZMod 2) := Finset.univ.filter fun w : κ → ZMod 2 ↦ g w = 0
  have hpart_AB : (Finset.univ.filter fun p : (κ → ZMod 2) × (κ → ZMod 2) ↦ g p.1 ≠ g p.2) =
      (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
      A, B, mem_zmodFunSupport]
    rcases zmod2_eq_zero_or_one (g p.1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (g p.2) with h2 | h2 <;>
      simp [h1, h2]
  have hdisj : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B,
      mem_zmodFunSupport] at hp1 hp2
    rw [hp1.1] at hp2
    exact one_ne_zero hp2.1
  have hAB_sum : A.card + B.card = 2 ^ Fintype.card κ := by
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      have h1 : g w = 1 := mem_zmodFunSupport.mp hwA
      have h0 : g w = 0 := by
        dsimp [B] at hwB
        exact (Finset.mem_filter.mp hwB).2
      rw [h1] at h0
      exact one_ne_zero h0
    have hunion : A ∪ B = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true, true_and,
        A, B, mem_zmodFunSupport]
      exact (zmod2_eq_zero_or_one (g w)).symm
    have hcard := Finset.card_union_of_disjoint hdisjAB
    rw [hunion, Finset.card_univ, card_zmodCube_fintype] at hcard
    exact hcard.symm
  have hcard_eq : (Finset.univ.filter fun p : (κ → ZMod 2) × (κ → ZMod 2) ↦ g p.1 ≠ g p.2).card =
      2 * A.card * B.card := by
    rw [hpart_AB, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
    ring
  have hB_real : (B.card : ℝ) = (2 : ℝ) ^ Fintype.card κ - (A.card : ℝ) := by
    have hR : (A.card : ℝ) + (B.card : ℝ) = (2 : ℝ) ^ Fintype.card κ := by exact_mod_cast hAB_sum
    linarith
  have hpow : (2 : ℝ) ^ Fintype.card κ ≠ 0 := by positivity
  rw [hcard_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hB_real, zmodVar_def, zmodExpect_def]
  change 2 * ((zmodFunSupport g).card : ℝ) *
      ((2 : ℝ) ^ Fintype.card κ - ((zmodFunSupport g).card : ℝ)) /
      ((2 : ℝ) ^ Fintype.card κ * (2 : ℝ) ^ Fintype.card κ) =
    2 * (((zmodFunSupport g).card : ℝ) / (2 : ℝ) ^ Fintype.card κ *
      (1 - ((zmodFunSupport g).card : ℝ) / (2 : ℝ) ^ Fintype.card κ))
  field_simp [hpow]

/-! ### Probabilistic Interpretations of Set-Variable Influence -/

section ProbabilisticInfluence

variable {ι : Type*} [Fintype ι]

/-- Shift-disagreement probability interpretation of set-variable influence:
$\mu_f(T) = \Pr_{\alpha \le \chi_T,\, u \in (\mathrm{ZMod}\,2)^\iota}[f(u) \ne f(u + \alpha)]$. -/
def probShiftInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) : ℝ :=
  ((Finset.univ.filter fun p : {α : ι → ZMod 2 // coordLE α (chiVec T)} × (ι → ZMod 2) ↦
      f p.2 ≠ f (p.2 + p.1.1)).card : ℝ) /
    ((2 : ℝ) ^ T.card * (2 : ℝ) ^ Fintype.card ι)

/-- Definitional unfolding of `BooleanFunction.probShiftInf`. -/
lemma probShiftInf_def (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    probShiftInf f T =
      ((Finset.univ.filter fun p : {α : ι → ZMod 2 // coordLE α (chiVec T)} × (ι → ZMod 2) ↦
          f p.2 ≠ f (p.2 + p.1.1)).card : ℝ) /
        ((2 : ℝ) ^ T.card * (2 : ℝ) ^ Fintype.card ι) := rfl

/-- `BooleanFunction.probShiftInf` is always nonnegative. -/
theorem probShiftInf_nonneg (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    0 ≤ probShiftInf f T :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- `BooleanFunction.probShiftInf` is at most $1$. -/
theorem probShiftInf_le_one (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    probShiftInf f T ≤ 1 := by
  rw [probShiftInf_def, div_le_one (by positivity)]
  have hle :
      (Finset.univ.filter fun p : {α : ι → ZMod 2 // coordLE α (chiVec T)} × (ι → ZMod 2) ↦
          f p.2 ≠ f (p.2 + p.1.1)).card ≤
        2 ^ T.card * 2 ^ Fintype.card ι := by
    calc
      (Finset.univ.filter fun p : {α : ι → ZMod 2 // coordLE α (chiVec T)} × (ι → ZMod 2) ↦
          f p.2 ≠ f (p.2 + p.1.1)).card
          ≤ Fintype.card ({α : ι → ZMod 2 // coordLE α (chiVec T)} × (ι → ZMod 2)) :=
            (Finset.card_filter_le _ _).trans_eq Finset.card_univ
      _ = 2 ^ T.card * 2 ^ Fintype.card ι := by
            rw [Fintype.card_prod, card_coordLE_chiVec_subtype, card_zmodCube_fintype]
  exact_mod_cast hle

/-- On the empty coordinate set, `BooleanFunction.probShiftInf` vanishes. -/
@[simp] theorem probShiftInf_empty (f : (ι → ZMod 2) → ZMod 2) :
    probShiftInf f ∅ = 0 := by
  have hfilt :
      (Finset.univ.filter fun p :
          {α : ι → ZMod 2 // coordLE α (chiVec (∅ : Finset ι))} × (ι → ZMod 2) ↦
          f p.2 ≠ f (p.2 + p.1.1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨⟨α, hα⟩, u⟩ _ hne
    have h0 : α = 0 := funext fun i ↦
      (coordLE_chiVec_iff_forall_notMem.mp hα) i (Finset.notMem_empty i)
    apply hne
    simp [h0]
  rw [probShiftInf_def, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Restricted-cube probability interpretation of Blais influence:
$I_f(T) = \Pr_{\beta,\, w,\, z}[f_{\overline{T} \leftarrow \beta}(w) \ne
f_{\overline{T} \leftarrow \beta}(z)]$. -/
theorem blaisInf_eq_prob_restrictZMod (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    blaisInf f T =
      ((Finset.univ.filter fun p :
          ({i : ι // i ∉ T} → ZMod 2) ×
            ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
          restrictZMod f T p.1 p.2.1 ≠ restrictZMod f T p.1 p.2.2).card : ℝ) /
        ((2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card) := by
  let e :
      ((ι → ZMod 2) × (ι → ZMod 2)) ≃
        (({i : ι // i ∉ T} → ZMod 2) ×
          ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2)) ×
          ({i : ι // i ∉ T} → ZMod 2) :=
    { toFun := fun p ↦
        (((zmodSplitEquiv T p.1).1, (zmodSplitEquiv T p.1).2, (zmodSplitEquiv T p.2).2),
          (zmodSplitEquiv T p.2).1)
      invFun := fun q ↦
        ((zmodSplitEquiv T).symm (q.1.1, q.1.2.1), (zmodSplitEquiv T).symm (q.2, q.1.2.2))
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext
        ((zmodSplitEquiv T).left_inv x) ((zmodSplitEquiv T).left_inv y)
      right_inv := fun ⟨⟨β, w, z⟩, β'⟩ ↦ by simp only [Equiv.apply_symm_apply] }
  have hpred : ∀ q :
      (({i : ι // i ∉ T} → ZMod 2) ×
        ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2)) ×
        ({i : ι // i ∉ T} → ZMod 2),
      f (e.symm q).1 ≠ f (zReplace T (e.symm q).1 (e.symm q).2) ↔
        restrictZMod f T q.1.1 q.1.2.1 ≠ restrictZMod f T q.1.1 q.1.2.2 := by
    rintro ⟨⟨β, w, z⟩, β'⟩
    have h1 : f ((zmodSplitEquiv T).symm (β, w)) = restrictZMod f T β w := by
      symm
      refine restrictZMod_eq_of_eq f T β w ?_ ?_
      · intro i hi; simp [zmodSplitEquiv, hi]
      · intro i hi; simp [zmodSplitEquiv, hi]
    have h2 : f (zReplace T ((zmodSplitEquiv T).symm (β, w))
        ((zmodSplitEquiv T).symm (β', z))) = restrictZMod f T β z := by
      symm
      refine restrictZMod_eq_of_eq f T β z ?_ ?_
      · intro i hi; rw [zReplace_apply_mem _ _ hi]; simp [zmodSplitEquiv, hi]
      · intro i hi; rw [zReplace_apply_notMem _ _ hi]; simp [zmodSplitEquiv, hi]
    have he : e.symm ((β, w, z), β') =
        ((zmodSplitEquiv T).symm (β, w), (zmodSplitEquiv T).symm (β', z)) := rfl
    rw [he, h1, h2]
  have hcard_num :
      ((Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
          f p.1 ≠ f (zReplace T p.1 p.2)).card : ℝ) =
        (2 : ℝ) ^ (Fintype.card ι - T.card) *
          ((Finset.univ.filter fun p :
              ({i : ι // i ∉ T} → ZMod 2) ×
                ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
              restrictZMod f T p.1 p.2.1 ≠ restrictZMod f T p.1 p.2.2).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Fintype.sum_equiv e.symm
      (fun q ↦ if f (e.symm q).1 ≠ f (zReplace T (e.symm q).1 (e.symm q).2) then (1 : ℝ) else 0)
      (fun p ↦ if f p.1 ≠ f (zReplace T p.1 p.2) then (1 : ℝ) else 0)
      (fun _ ↦ rfl)]
    have hcond :
        (∑ q, if f (e.symm q).1 ≠ f (zReplace T (e.symm q).1 (e.symm q).2) then (1 : ℝ) else 0) =
          ∑ q : (({i : ι // i ∉ T} → ZMod 2) ×
              ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2)) ×
              ({i : ι // i ∉ T} → ZMod 2),
            if restrictZMod f T q.1.1 q.1.2.1 ≠ restrictZMod f T q.1.1 q.1.2.2
            then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : restrictZMod f T q.1.1 q.1.2.1 ≠ restrictZMod f T q.1.1 q.1.2.2
      · simp [(hpred q).mpr hq, hq]
      · simp [mt (hpred q).mp hq, hq]
    rw [hcond, Fintype.sum_prod_type]
    have hconst : ∀ p : ({i : ι // i ∉ T} → ZMod 2) ×
        ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2),
        (∑ _β' : {i : ι // i ∉ T} → ZMod 2,
          if restrictZMod f T p.1 p.2.1 ≠ restrictZMod f T p.1 p.2.2 then (1 : ℝ) else 0) =
          (2 : ℝ) ^ (Fintype.card ι - T.card) *
            (if restrictZMod f T p.1 p.2.1 ≠ restrictZMod f T p.1 p.2.2 then (1 : ℝ) else 0) :=
      fun p ↦ by
        rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem_cube, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hconst, ← Finset.mul_sum]
  have hpow_den :
      (2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι =
        (2 : ℝ) ^ (Fintype.card ι - T.card) *
          ((2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card) := by
    have hpow1 : (2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card =
        (2 : ℝ) ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ T)]
    rw [← hpow1]
    ring
  have hpos_notMem : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  rw [blaisInf_def, hcard_num, hpow_den, mul_div_mul_left _ _ hpos_notMem]

/-- The shift-disagreement probability $\mu_f(T)$ equals half of the auto-correlation
set-variable influence $\mathrm{inf}_f(T)$. -/
theorem probShiftInf_eq_half_setInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    probShiftInf f T = setInf f T / 2 := by
  let S : Finset (ι → ZMod 2) :=
    Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T))
  have hcard_num :
      ((Finset.univ.filter fun p : {α : ι → ZMod 2 // coordLE α (chiVec T)} × (ι → ZMod 2) ↦
          f p.2 ≠ f (p.2 + p.1.1)).card : ℝ) =
        ∑ α ∈ S,
          ((Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_bij (fun α _ ↦ α.1) ?_ ?_ ?_ ?_
    · intro α _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro α hα; exact ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hcard_S : (S.card : ℝ) = (2 : ℝ) ^ T.card := by
    dsimp [S]
    rw [pow_card_eq_card_coordLE_chiVec, Nat.cast_pow, Nat.cast_ofNat]
  have hterm : ∀ α : ι → ZMod 2,
      ((Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι =
        (1 - zmodAutoCorr f α) / 2 := fun α ↦ by
    rw [zmodAutoCorr_eq_one_sub_two_mul_prob]
    ring
  have h2T : (2 : ℝ) ^ T.card ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hdiv : ∀ α : ι → ZMod 2,
      ((Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)).card : ℝ) /
          ((2 : ℝ) ^ T.card * (2 : ℝ) ^ Fintype.card ι) =
        ((2 : ℝ) ^ T.card)⁻¹ *
          (((Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)).card : ℝ) /
            (2 : ℝ) ^ Fintype.card ι) := fun α ↦ by
    field_simp [h2T, h2n]
  calc
    probShiftInf f T
        = ((2 : ℝ) ^ T.card)⁻¹ *
            ∑ α ∈ S,
              ((Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)).card : ℝ) /
                (2 : ℝ) ^ Fintype.card ι := by
          rw [probShiftInf_def, hcard_num, Finset.sum_div]
          simp_rw [hdiv, ← Finset.mul_sum]
    _ = ((2 : ℝ) ^ T.card)⁻¹ * ∑ α ∈ S, (1 - zmodAutoCorr f α) / 2 := by
          congr 1
          exact Finset.sum_congr rfl fun α _ ↦ hterm α
    _ = (1 - ((2 : ℝ) ^ T.card)⁻¹ * ∑ α ∈ S, zmodAutoCorr f α) / 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, hcard_S]
          field_simp [h2T]
    _ = setInf f T / 2 := by
          rw [setInf_def]

/-- Blais set-variable influence $I_f(T)$ equals half of the auto-correlation set-variable
influence $\mathrm{inf}_f(T)$. -/
theorem blaisInf_eq_half_setInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    blaisInf f T = setInf f T / 2 := by
  have hcard_num :
      ((Finset.univ.filter fun p :
          ({i : ι // i ∉ T} → ZMod 2) ×
            ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
          restrictZMod f T p.1 p.2.1 ≠ restrictZMod f T p.1 p.2.2).card : ℝ) =
        ∑ β : {i : ι // i ∉ T} → ZMod 2,
          ((Finset.univ.filter fun p :
              ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
              restrictZMod f T β p.1 ≠ restrictZMod f T β p.2).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_prod_type]
  have hterm : ∀ β : {i : ι // i ∉ T} → ZMod 2,
      ((Finset.univ.filter fun p :
          ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
          restrictZMod f T β p.1 ≠ restrictZMod f T β p.2).card : ℝ) /
          ((2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card) =
        2 * zmodVar (restrictZMod f T β) := fun β ↦ by
    have hvar := card_filter_prod_ne_div_eq_two_mul_zmodVar (restrictZMod f T β)
    rw [Fintype.card_coe] at hvar
    exact hvar
  have h2Tc : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
  have h2T : (2 : ℝ) ^ T.card ≠ 0 := by positivity
  have hdiv : ∀ β : {i : ι // i ∉ T} → ZMod 2,
      ((Finset.univ.filter fun p :
          ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
          restrictZMod f T β p.1 ≠ restrictZMod f T β p.2).card : ℝ) /
          ((2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card) =
        ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
          (((Finset.univ.filter fun p :
              ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
              restrictZMod f T β p.1 ≠ restrictZMod f T β p.2).card : ℝ) /
            ((2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card)) := fun β ↦ by
    field_simp [h2Tc, h2T]
  rw [blaisInf_eq_prob_restrictZMod]
  calc
    ((Finset.univ.filter fun p :
        ({i : ι // i ∉ T} → ZMod 2) ×
          ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
        restrictZMod f T p.1 p.2.1 ≠ restrictZMod f T p.1 p.2.2).card : ℝ) /
        ((2 : ℝ) ^ (Fintype.card ι - T.card) * (2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card)
      = ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
          ∑ β : {i : ι // i ∉ T} → ZMod 2,
            ((Finset.univ.filter fun p :
                ({i : ι // i ∈ T} → ZMod 2) × ({i : ι // i ∈ T} → ZMod 2) ↦
                restrictZMod f T β p.1 ≠ restrictZMod f T β p.2).card : ℝ) /
              ((2 : ℝ) ^ T.card * (2 : ℝ) ^ T.card) := by
          rw [hcard_num, Finset.sum_div]
          simp_rw [hdiv, ← Finset.mul_sum]
    _ = ((2 : ℝ) ^ (Fintype.card ι - T.card))⁻¹ *
          ∑ β : {i : ι // i ∉ T} → ZMod 2, 2 * zmodVar (restrictZMod f T β) := by
          congr 1
          exact Finset.sum_congr rfl fun β _ ↦ hterm β
    _ = setInf f T / 2 := by
          rw [setInf_eq_four_div_two_pow_sum_zmodVar_restrictZMod, ← Finset.mul_sum]
          ring

/-- Equality between the shift-disagreement probability $\mu_f(T)$ and Blais influence
$I_f(T)$. -/
theorem probShiftInf_eq_blaisInf (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    probShiftInf f T = blaisInf f T := by
  rw [probShiftInf_eq_half_setInf, blaisInf_eq_half_setInf]

/-- The shift-disagreement probability $\mu_f(T)$ is at most $1/2$. -/
theorem probShiftInf_le_half (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    probShiftInf f T ≤ 1 / 2 := by
  rw [probShiftInf_eq_half_setInf]
  linarith [setInf_le_one f T]

/-- Blais set-variable influence $I_f(T)$ is at most $1/2$. -/
theorem blaisInf_le_half (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    blaisInf f T ≤ 1 / 2 := by
  rw [blaisInf_eq_half_setInf]
  linarith [setInf_le_one f T]

/-- On the empty coordinate set, `BooleanFunction.blaisInf` vanishes. -/
@[simp] theorem blaisInf_empty (f : (ι → ZMod 2) → ZMod 2) :
    blaisInf f ∅ = 0 := by
  rw [blaisInf_eq_half_setInf, setInf_empty, zero_div]

/-- Walsh–Fourier characterization of Blais set-variable influence:
$I_f(T) = \frac{1}{2} \sum_{u : \mathrm{supp}(u) \cap T \ne \emptyset} W_f(u)^2$. -/
theorem blaisInf_eq_half_sum_walshTransform_sq (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    blaisInf f T =
      (1 / 2) *
        ∑ u ∈ Finset.univ.filter
            (fun u : ι → ZMod 2 ↦ ((zmodVecSupport u : Set ι) ∩ (T : Set ι)).Nonempty),
          zmodWalshTransform f u ^ 2 := by
  rw [blaisInf_eq_half_setInf, setInf_eq_sum_walshTransform_sq]
  ring

/-- Blais set-variable influence $I_f(T)$ vanishes if and only if $f$ is degenerate on $T$. -/
theorem blaisInf_eq_zero_iff_isDegenerateOn (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    blaisInf f T = 0 ↔ IsDegenerateOn f T := by
  rw [blaisInf_eq_half_setInf, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    setInf_eq_zero_iff_isDegenerateOn]

/-- Monotonicity of Blais set-variable influence: if $S \subseteq T$, then
$I_f(S) \le I_f(T)$. -/
theorem blaisInf_mono (f : (ι → ZMod 2) → ZMod 2) {S T : Finset ι} (hST : S ⊆ T) :
    blaisInf f S ≤ blaisInf f T := by
  rw [blaisInf_eq_half_setInf, blaisInf_eq_half_setInf]
  exact div_le_div_of_nonneg_right (setInf_mono f hST) (by norm_num)

/-- Monotonicity of `BooleanFunction.blaisInf` with respect to union on the left:
$I_f(S) \le I_f(S \cup T)$. -/
theorem blaisInf_le_blaisInf_union_left [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    blaisInf f S ≤ blaisInf f (S ∪ T) :=
  blaisInf_mono f Finset.subset_union_left

/-- Monotonicity of `BooleanFunction.blaisInf` with respect to union on the right:
$I_f(T) \le I_f(S \cup T)$. -/
theorem blaisInf_le_blaisInf_union_right [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    blaisInf f T ≤ blaisInf f (S ∪ T) :=
  blaisInf_mono f Finset.subset_union_right

/-- Sub-additivity of Blais set-variable influence:
$I_f(S \cup T) \le I_f(S) + I_f(T)$. -/
theorem blaisInf_union_le_add [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2) (S T : Finset ι) :
    blaisInf f (S ∪ T) ≤ blaisInf f S + blaisInf f T := by
  rw [blaisInf_eq_half_setInf, blaisInf_eq_half_setInf, blaisInf_eq_half_setInf]
  linarith [setInf_union_le_add f S T]

end ProbabilisticInfluence

/-! ### Junta Upper Bounds on $t$-Influence and Lower Bounds from Farness -/

section OptJuntaHelpers

private def optJuntaVal {ι : Type*} (f : (ι → ZMod 2) → ZMod 2)
    (T : Finset ι) (α : {i : ι // i ∉ T} → ZMod 2) : ZMod 2 := by
  classical exact if zmodExpect (restrictZMod f T α) ≤ 1 / 2 then 0 else 1

private lemma optJuntaVal_of_le {ι : Type*} (f : (ι → ZMod 2) → ZMod 2)
    (T : Finset ι) {α : {i : ι // i ∉ T} → ZMod 2}
    (hle : zmodExpect (restrictZMod f T α) ≤ 1 / 2) :
    optJuntaVal f T α = 0 := by
  classical
  rw [optJuntaVal]
  split_ifs with h
  · rfl
  · exact absurd hle h

private lemma optJuntaVal_of_gt {ι : Type*} (f : (ι → ZMod 2) → ZMod 2)
    (T : Finset ι) {α : {i : ι // i ∉ T} → ZMod 2}
    (hgt : ¬ zmodExpect (restrictZMod f T α) ≤ 1 / 2) :
    optJuntaVal f T α = 1 := by
  classical
  rw [optJuntaVal]
  split_ifs with h
  · exact absurd h hgt
  · rfl

private lemma min_one_sub_le_two_mul_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min p (1 - p) ≤ 2 * (p * (1 - p)) := by
  by_cases hp : p ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    nlinarith
  · rw [min_eq_right (by linarith)]
    nlinarith

private lemma disagree_prob_optJunta_eq {ι : Type*} [Fintype ι]
    (f : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    let g : (ι → ZMod 2) → ZMod 2 := fun x ↦
      optJuntaVal f (complFinset S) fun i : {i : ι // i ∉ complFinset S} ↦ x i.1
    ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ g x).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι =
      ((2 : ℝ) ^ S.card)⁻¹ *
        ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
          min (zmodExpect (restrictZMod f (complFinset S) α))
            (1 - zmodExpect (restrictZMod f (complFinset S) α)) := by
  intro g
  have hTcard_compl : Fintype.card ι - (complFinset S).card = S.card := by
    have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    rw [card_complFinset]
    omega
  have hnum_eq :
      ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ g x).card : ℝ) =
        ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
          ∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
            if restrictZMod f (complFinset S) α y ≠ optJuntaVal f (complFinset S) α
            then (1 : ℝ) else 0 := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Fintype.sum_equiv (zmodSplitEquiv (complFinset S)).symm
      (fun p ↦ if f ((zmodSplitEquiv (complFinset S)).symm p) ≠
          g ((zmodSplitEquiv (complFinset S)).symm p)
        then (1 : ℝ) else 0)
      (fun x ↦ if f x ≠ g x then (1 : ℝ) else 0)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hf_eq : f ((zmodSplitEquiv (complFinset S)).symm (α, y)) =
        restrictZMod f (complFinset S) α y := by
      symm
      refine restrictZMod_eq_of_eq f (complFinset S) α y ?_ ?_
      · intro i hi; simp [zmodSplitEquiv, hi]
      · intro i hi; simp [zmodSplitEquiv, hi]
    have hg_eq : g ((zmodSplitEquiv (complFinset S)).symm (α, y)) =
        optJuntaVal f (complFinset S) α := by
      have hα : (fun i : {i : ι // i ∉ complFinset S} ↦
          ((zmodSplitEquiv (complFinset S)).symm (α, y)) i.1) = α :=
        funext fun i ↦ by simp [zmodSplitEquiv, i.2]
      simp only [g, hα]
    rw [hf_eq, hg_eq]
  have hinner : ∀ α : {i : ι // i ∉ complFinset S} → ZMod 2,
      (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
          if restrictZMod f (complFinset S) α y ≠ optJuntaVal f (complFinset S) α
          then (1 : ℝ) else 0) / (2 : ℝ) ^ (complFinset S).card =
        min (zmodExpect (restrictZMod f (complFinset S) α))
          (1 - zmodExpect (restrictZMod f (complFinset S) α)) := fun α ↦ by
    let h := restrictZMod f (complFinset S) α
    by_cases hle : zmodExpect h ≤ 1 / 2
    · have hmin : min (zmodExpect h) (1 - zmodExpect h) = zmodExpect h :=
        min_eq_left (by linarith)
      have hsum :
          (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2, if h y ≠ 0 then (1 : ℝ) else 0) =
            ((zmodFunSupport h).card : ℝ) := by
        rw [zmodFunSupport_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rcases zmod2_eq_zero_or_one (h y) with hy | hy <;> simp [hy]
      rw [optJuntaVal_of_le f (complFinset S) hle]
      change (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
          if h y ≠ 0 then (1 : ℝ) else 0) / (2 : ℝ) ^ (complFinset S).card =
        min (zmodExpect h) (1 - zmodExpect h)
      rw [hsum, hmin, zmodExpect_def, Fintype.card_coe]
    · have hmin : min (zmodExpect h) (1 - zmodExpect h) = 1 - zmodExpect h :=
        min_eq_right (by linarith)
      have hsum :
          (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2, if h y ≠ 1 then (1 : ℝ) else 0) =
            (2 : ℝ) ^ (complFinset S).card - ((zmodFunSupport h).card : ℝ) := by
        have hpt : ∀ y : {i : ι // i ∈ complFinset S} → ZMod 2,
            (if h y ≠ 1 then (1 : ℝ) else 0) = 1 - (if h y = 1 then (1 : ℝ) else 0) :=
          fun y ↦ by by_cases hy : h y = 1 <;> simp [hy]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          card_subtype_mem_cube, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [zmodFunSupport_def, Finset.card_filter, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : h y = 1 <;> simp [hy]
      have h2T : (2 : ℝ) ^ (complFinset S).card ≠ 0 := by positivity
      rw [optJuntaVal_of_gt f (complFinset S) hle]
      change (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
          if h y ≠ 1 then (1 : ℝ) else 0) / (2 : ℝ) ^ (complFinset S).card =
        min (zmodExpect h) (1 - zmodExpect h)
      rw [hsum, hmin, zmodExpect_def, Fintype.card_coe]
      field_simp [h2T]
  have hpow : (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ S.card * (2 : ℝ) ^ (complFinset S).card := by
    rw [← pow_add, ← hTcard_compl, Nat.sub_add_cancel (Finset.card_le_univ (complFinset S))]
  have h2S : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  have h2T : (2 : ℝ) ^ (complFinset S).card ≠ 0 := by positivity
  have hdiv : ∀ α : {i : ι // i ∉ complFinset S} → ZMod 2,
      (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
          if restrictZMod f (complFinset S) α y ≠ optJuntaVal f (complFinset S) α
          then (1 : ℝ) else 0) / ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (complFinset S).card) =
        ((2 : ℝ) ^ S.card)⁻¹ *
          ((∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
              if restrictZMod f (complFinset S) α y ≠ optJuntaVal f (complFinset S) α
              then (1 : ℝ) else 0) / (2 : ℝ) ^ (complFinset S).card) := fun α ↦ by
    field_simp [h2S, h2T]
  rw [hnum_eq, hpow]
  calc
    (∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
        ∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
          if restrictZMod f (complFinset S) α y ≠ optJuntaVal f (complFinset S) α
          then (1 : ℝ) else 0) / ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (complFinset S).card)
      = ((2 : ℝ) ^ S.card)⁻¹ *
          ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
            (∑ y : {i : ι // i ∈ complFinset S} → ZMod 2,
                if restrictZMod f (complFinset S) α y ≠ optJuntaVal f (complFinset S) α
                then (1 : ℝ) else 0) / (2 : ℝ) ^ (complFinset S).card := by
        rw [Finset.sum_div]
        simp_rw [hdiv, ← Finset.mul_sum]
    _ = ((2 : ℝ) ^ S.card)⁻¹ *
          ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
            min (zmodExpect (restrictZMod f (complFinset S) α))
              (1 - zmodExpect (restrictZMod f (complFinset S) α)) := by
        congr 1
        exact Finset.sum_congr rfl fun α _ ↦ hinner α

end OptJuntaHelpers

section JuntaBounds

variable {ι : Type*} [Fintype ι]

/-- Upper bound on $t$-influence of an $s$-junta: for any $s$-junta $f$ and $1 \le t \le |\iota|$,
$t\text{-}\mathrm{inf}(f) \le 1 - \binom{|\iota| - s}{t} / \binom{|\iota|}{t}$. -/
theorem tInf_le_of_isZModJunta {f : (ι → ZMod 2) → ZMod 2} {s t : ℕ}
    (hf : IsZModJunta f s) (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    tInf f t ≤
      1 - (Nat.choose (Fintype.card ι - s) t : ℝ) / (Nat.choose (Fintype.card ι) t : ℝ) := by
  by_cases hs : s ≤ Fintype.card ι
  · classical
    obtain ⟨S, hScard, hSdeg⟩ := (isZModJunta_iff).mp hf
    let U : Finset ι := complFinset S
    have hUcard : Fintype.card ι - s ≤ U.card := by
      rw [card_complFinset]
      omega
    have hsub : U.powersetCard t ⊆ (Finset.univ : Finset ι).powersetCard t :=
      Finset.powersetCard_mono (Finset.subset_univ U)
    have hzero : ∑ T ∈ U.powersetCard t, setInf f T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [setInf_eq_zero_iff_isDegenerateOn]
      exact isDegenerateOn_anti (Finset.mem_powersetCard.mp hT).1 hSdeg
    have hsplit := Finset.sum_sdiff hsub (f := fun T ↦ setInf f T)
    rw [hzero, add_zero] at hsplit
    have hsum_le :
        (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) ≤
          (Nat.choose (Fintype.card ι) t : ℝ) - (Nat.choose (Fintype.card ι - s) t : ℝ) := by
      calc
        ∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T
            = ∑ T ∈ (Finset.univ : Finset ι).powersetCard t \ U.powersetCard t, setInf f T :=
              hsplit.symm
        _ ≤ ∑ _T ∈ (Finset.univ : Finset ι).powersetCard t \ U.powersetCard t, (1 : ℝ) :=
              Finset.sum_le_sum fun T _ ↦ setInf_le_one f T
        _ = (((Finset.univ : Finset ι).powersetCard t \ U.powersetCard t).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (Nat.choose (Fintype.card ι) t : ℝ) - (Nat.choose U.card t : ℝ) := by
              have hcard_eq :
                  ((Finset.univ : Finset ι).powersetCard t \ U.powersetCard t).card +
                      (U.powersetCard t).card =
                    ((Finset.univ : Finset ι).powersetCard t).card :=
                Finset.card_sdiff_add_card_eq_card hsub
              rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ] at hcard_eq
              have hcast :
                  (((Finset.univ : Finset ι).powersetCard t \ U.powersetCard t).card : ℝ) +
                      (Nat.choose U.card t : ℝ) =
                    (Nat.choose (Fintype.card ι) t : ℝ) := by
                exact_mod_cast hcard_eq
              linarith
        _ ≤ (Nat.choose (Fintype.card ι) t : ℝ) - (Nat.choose (Fintype.card ι - s) t : ℝ) := by
              have hch : Nat.choose (Fintype.card ι - s) t ≤ Nat.choose U.card t :=
                Nat.choose_le_choose t hUcard
              have hchR : (Nat.choose (Fintype.card ι - s) t : ℝ) ≤ (Nat.choose U.card t : ℝ) := by
                exact_mod_cast hch
              linarith
    have hpos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) := by
      exact_mod_cast Nat.choose_pos htn
    rw [tInf_def]
    calc
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) /
          (Nat.choose (Fintype.card ι) t : ℝ)
        ≤ ((Nat.choose (Fintype.card ι) t : ℝ) - (Nat.choose (Fintype.card ι - s) t : ℝ)) /
            (Nat.choose (Fintype.card ι) t : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hpos.le
      _ = 1 - (Nat.choose (Fintype.card ι - s) t : ℝ) / (Nat.choose (Fintype.card ι) t : ℝ) := by
          field_simp [hpos.ne']
  · have hsub0 : Fintype.card ι - s = 0 := by omega
    have hch0 : Nat.choose (Fintype.card ι - s) t = 0 := by
      rw [hsub0]
      exact Nat.choose_eq_zero_of_lt ht1
    rw [hch0, Nat.cast_zero, zero_div, sub_zero]
    exact tInf_le_one f t

/-- Specialization at $t = 1$ of the junta $t$-influence bound: for $|\iota| > 0$ and an
$s$-junta $f$, $1\text{-}\mathrm{inf}(f) \le s / |\iota|$. -/
theorem tInf_one_le_of_isZModJunta {f : (ι → ZMod 2) → ZMod 2} {s : ℕ}
    (hcard : 0 < Fintype.card ι) (hf : IsZModJunta f s) :
    tInf f 1 ≤ (s : ℝ) / (Fintype.card ι : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  by_cases hs : s ≤ Fintype.card ι
  · have hbound := tInf_le_of_isZModJunta hf le_rfl hcard
    rw [Nat.choose_one_right, Nat.choose_one_right] at hbound
    have hcast : ((Fintype.card ι - s : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (s : ℝ) := by
      rw [Nat.cast_sub hs]
    rw [hcast] at hbound
    have hrhs : 1 - ((Fintype.card ι : ℝ) - (s : ℝ)) / (Fintype.card ι : ℝ) =
        (s : ℝ) / (Fintype.card ι : ℝ) := by
      field_simp [hpos.ne']
      ring
    linarith
  · have hle : (Fintype.card ι : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : Fintype.card ι ≤ s)
    exact (tInf_le_one f 1).trans ((one_le_div hpos).mpr hle)

/-- Total individual-variable influence of an $s$-junta is at most $s$. -/
theorem totalVarInf_le_of_isZModJunta {f : (ι → ZMod 2) → ZMod 2} {s : ℕ}
    (hf : IsZModJunta f s) :
    totalVarInf f ≤ (s : ℝ) := by
  by_cases hcard : Fintype.card ι = 0
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    rw [totalVarInf_def, Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.cast_nonneg s
  · have hposN : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
    have hposR : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hposN
    have h1 := tInf_one_le_of_isZModJunta hposN hf
    rw [tInf_one_eq_totalVarInf_div_card] at h1
    exact (div_le_div_iff_of_pos_right hposR).mp h1

/-- Predicate asserting that $f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ is
$\varepsilon$-far from being an $s$-junta: every $s$-junta $g$ disagrees with $f$ on at least an
$\varepsilon$-fraction of $(\mathrm{ZMod}\,2)^\iota$. -/
def IsFarFromZModJunta (f : (ι → ZMod 2) → ZMod 2) (s : ℕ) (ε : ℝ) : Prop :=
  ∀ g : (ι → ZMod 2) → ZMod 2, IsZModJunta g s →
    ε ≤ ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ g x).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι

/-- Definitional unfolding of `BooleanFunction.IsFarFromZModJunta`. -/
lemma isFarFromZModJunta_def (f : (ι → ZMod 2) → ZMod 2) (s : ℕ) (ε : ℝ) :
    IsFarFromZModJunta f s ε =
      (∀ g : (ι → ZMod 2) → ZMod 2, IsZModJunta g s →
        ε ≤ ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ g x).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι) := rfl

/-- Equivalent characterization of `BooleanFunction.IsFarFromZModJunta`. -/
@[simp, grind =] lemma isFarFromZModJunta_iff {f : (ι → ZMod 2) → ZMod 2} {s : ℕ} {ε : ℝ} :
    IsFarFromZModJunta f s ε ↔
      ∀ g : (ι → ZMod 2) → ZMod 2, IsZModJunta g s →
        ε ≤ ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ g x).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι := Iff.rfl

/-- If $f$ is $\varepsilon$-far from being an $s$-junta, then for every $S \subseteq \iota$ with
$|S| \le s$, $\mathrm{inf}_f(\overline{S}) \ge 2\varepsilon$. -/
theorem two_mul_le_setInf_complFinset_of_isFarFromZModJunta
    {f : (ι → ZMod 2) → ZMod 2} {s : ℕ} {ε : ℝ} {S : Finset ι}
    (hf : IsFarFromZModJunta f s ε) (hS : S.card ≤ s) :
    2 * ε ≤ setInf f (complFinset S) := by
  let g : (ι → ZMod 2) → ZMod 2 := fun x ↦
    optJuntaVal f (complFinset S) fun i : {i : ι // i ∉ complFinset S} ↦ x i.1
  have hg_deg : IsDegenerateOn g (complFinset S) := by
    rw [isDegenerateOn_iff_eq_of_notMem]
    intro x y hxy
    have heq : (fun i : {i : ι // i ∉ complFinset S} ↦ x i.1) =
        (fun i : {i : ι // i ∉ complFinset S} ↦ y i.1) :=
      funext fun i ↦ hxy i.1 i.2
    simp only [g, heq]
  have hg_junta : IsZModJunta g s := ⟨S, hS, hg_deg⟩
  have hfar : ε ≤ ((Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ g x).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι := (isFarFromZModJunta_iff.mp hf) g hg_junta
  have hprob_sum := disagree_prob_optJunta_eq f S
  have hmin_le_var :
      ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
          min (zmodExpect (restrictZMod f (complFinset S) α))
            (1 - zmodExpect (restrictZMod f (complFinset S) α)) ≤
        ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
          2 * zmodVar (restrictZMod f (complFinset S) α) := by
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [zmodVar_def]
    exact min_one_sub_le_two_mul_mul
      (zmodExpect_nonneg (restrictZMod f (complFinset S) α))
      (zmodExpect_le_one (restrictZMod f (complFinset S) α))
  have hbound :
      ε ≤ ((2 : ℝ) ^ S.card)⁻¹ *
        ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
          2 * zmodVar (restrictZMod f (complFinset S) α) :=
    hfar.trans (hprob_sum ▸ mul_le_mul_of_nonneg_left hmin_le_var (by positivity))
  have hTcard_compl : Fintype.card ι - (complFinset S).card = S.card := by
    have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    rw [card_complFinset]
    omega
  have hsetInf :
      setInf f (complFinset S) =
        4 * ((2 : ℝ) ^ S.card)⁻¹ *
          ∑ α : {i : ι // i ∉ complFinset S} → ZMod 2,
            zmodVar (restrictZMod f (complFinset S) α) := by
    rw [setInf_eq_four_div_two_pow_sum_zmodVar_restrictZMod, hTcard_compl, div_eq_mul_inv]
  rw [← Finset.mul_sum] at hbound
  rw [hsetInf]
  linarith

/-- Blais corollary for $\varepsilon$-farness from $s$-juntas: if $f$ is $\varepsilon$-far from
being an $s$-junta, then for every $S \subseteq \iota$ with $|S| \le s$,
$I_f(\overline{S}) \ge \varepsilon$. -/
theorem le_blaisInf_complFinset_of_isFarFromZModJunta
    {f : (ι → ZMod 2) → ZMod 2} {s : ℕ} {ε : ℝ} {S : Finset ι}
    (hf : IsFarFromZModJunta f s ε) (hS : S.card ≤ s) :
    ε ≤ blaisInf f (complFinset S) := by
  rw [blaisInf_eq_half_setInf]
  linarith [two_mul_le_setInf_complFinset_of_isFarFromZModJunta hf hS]

end JuntaBounds

/-! ### Concrete Witnesses on `Fin 2 → ZMod 2` -/

section ConcreteWitnesses

/-- Coordinate dictator function $\mathbf{x} \mapsto x_i$ on $\iota \to \mathrm{ZMod}\,2$. -/
def dictatorZMod {ι : Type*} (i : ι) (x : ι → ZMod 2) : ZMod 2 := x i

/-- Definitional unfolding of `BooleanFunction.dictatorZMod`. -/
lemma dictatorZMod_def {ι : Type*} (i : ι) (x : ι → ZMod 2) :
    dictatorZMod i x = x i := rfl

/-- `BooleanFunction.dictatorZMod i` is degenerate outside `{i}`. -/
lemma isDegenerateOn_dictatorZMod_complFinset_singleton {ι : Type*} [Fintype ι] (i : ι) :
    IsDegenerateOn (dictatorZMod i) (complFinset {i}) := by
  rw [isDegenerateOn_iff_eq_of_notMem]
  intro x y hxy
  have hi : i ∉ complFinset ({i} : Finset ι) := by simp
  exact hxy i hi

/-- Every `BooleanFunction.dictatorZMod i` is a $1$-junta. -/
theorem isZModJunta_dictatorZMod {ι : Type*} [Fintype ι] (i : ι) :
    IsZModJunta (dictatorZMod i) 1 :=
  ⟨{i}, by simp, isDegenerateOn_dictatorZMod_complFinset_singleton i⟩

private lemma fin2_not_mem_of_card_le_one {S : Finset (Fin 2)} (hS : S.card ≤ 1) :
    (0 : Fin 2) ∉ S ∨ (1 : Fin 2) ∉ S := by
  by_contra! h
  have hsub : Finset.univ ⊆ S := fun i _ ↦ by fin_cases i <;> [exact h.1; exact h.2]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma zmodAutoCorr_fin2_eq_of_add_const (f : (Fin 2 → ZMod 2) → ZMod 2)
    (α : Fin 2 → ZMod 2) (c : ZMod 2) (hc : ∀ x : Fin 2 → ZMod 2, f x + f (x + α) = c) :
    zmodAutoCorr f α = zmod2Sign c := by
  rw [zmodAutoCorr_apply, @autoCorrG_apply _ _ instFintypeZModCube,
    Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

private lemma zmodAutoCorr_fin2_eq_zero_of_add_coord (f : (Fin 2 → ZMod 2) → ZMod 2)
    (α : Fin 2 → ZMod 2) (j : Fin 2)
    (hj : ∀ x : Fin 2 → ZMod 2, f x + f (x + α) = x j) :
    zmodAutoCorr f α = 0 := by
  rw [zmodAutoCorr_apply, @autoCorrG_apply _ _ instFintypeZModCube,
    Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype]
  simp_rw [hj]
  have hsum : ∑ x : Fin 2 → ZMod 2, zmod2Sign (x j) = 0 := by
    rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
    have hz : ∑ b : ZMod 2, zmod2Sign b = 0 := by
      rw [sum_zmod2]
      norm_num [zmod2Sign_zero, zmod2Sign_one]
    have hj01 : j = 0 ∨ j = 1 := by
      rcases j with ⟨k, hk⟩
      rcases k with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj01 with rfl | rfl
    · simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, hz, mul_zero]
    · simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hz, Finset.sum_const_zero]
  rw [hsum, mul_zero]

private lemma card_filter_fin2_ge_one_of_ne {g : (Fin 2 → ZMod 2) → ZMod 2}
    (f : (Fin 2 → ZMod 2) → ZMod 2) {a b : Fin 2 → ZMod 2}
    (hf : f a ≠ f b) (hg : g a = g b) :
    1 ≤ (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ f x ≠ g x).card := by
  by_cases ha : f a = g a
  · have hb : f b ≠ g b := fun h ↦ hf (ha.trans (hg.trans h.symm))
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  · exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

/-- Concrete witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$: `BooleanFunction.andTwoZMod` is
$(1/4)$-far from being a $1$-junta. -/
theorem isFarFromZModJunta_andTwoZMod : IsFarFromZModJunta andTwoZMod 1 (1 / 4) := by
  rw [isFarFromZModJunta_iff]
  rintro g ⟨S, hScard, hSdeg⟩
  rw [isDegenerateOn_iff_eq_of_notMem] at hSdeg
  have hcard1 :
      1 ≤ (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ andTwoZMod x ≠ g x).card := by
    rcases fin2_not_mem_of_card_le_one hScard with h0 | h1
    · let a : Fin 2 → ZMod 2 := fun | 0 => 0 | 1 => 1
      let b : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 1
      refine card_filter_fin2_ge_one_of_ne andTwoZMod (a := a) (b := b) (by decide) ?_
      refine hSdeg a b fun i hi ↦ ?_
      have hi' : i ∈ S := by simpa [mem_complFinset] using hi
      fin_cases i
      · exact absurd hi' h0
      · rfl
    · let a : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 0
      let b : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 1
      refine card_filter_fin2_ge_one_of_ne andTwoZMod (a := a) (b := b) (by decide) ?_
      refine hSdeg a b fun i hi ↦ ?_
      have hi' : i ∈ S := by simpa [mem_complFinset] using hi
      fin_cases i
      · rfl
      · exact absurd hi' h1
  rw [Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype, Fintype.card_fin]
  have hR : (1 : ℝ) ≤
      ((Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ andTwoZMod x ≠ g x).card : ℝ) := by
    exact_mod_cast hcard1
  linarith

/-- `BooleanFunction.andTwoZMod` is not a $1$-junta on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$. -/
theorem not_isZModJunta_andTwoZMod : ¬ IsZModJunta andTwoZMod 1 := by
  intro hj
  have hfar := (isFarFromZModJunta_iff.mp isFarFromZModJunta_andTwoZMod) andTwoZMod hj
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
    zero_div] at hfar
  norm_num at hfar

/-- Exact set-variable influence `setInf andTwoZMod {1} = 1 / 2` (matching equality in
$2\varepsilon \le \mathrm{inf}_f(\overline{\{0\}})$ at $\varepsilon = 1/4$). -/
theorem setInf_andTwoZMod_singleton_one : setInf andTwoZMod {1} = 1 / 2 := by
  rw [setInf_singleton, singleVarInf_eq_half_one_sub_zmodAutoCorr]
  have hac : zmodAutoCorr andTwoZMod (singleOne 1) = 0 := by
    refine zmodAutoCorr_fin2_eq_zero_of_add_coord andTwoZMod (singleOne 1) 0 fun x ↦ ?_
    simp [andTwoZMod_def, Pi.add_apply, singleOne_apply_same, show (0 : Fin 2) ≠ 1 by decide]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  rw [hac]
  norm_num

/-- Exact Blais influence `blaisInf andTwoZMod {1} = 1 / 4`. -/
theorem blaisInf_andTwoZMod_singleton_one : blaisInf andTwoZMod {1} = 1 / 4 := by
  rw [blaisInf_eq_half_setInf, setInf_andTwoZMod_singleton_one]
  norm_num

/-- Exact shift-disagreement influence `probShiftInf andTwoZMod {1} = 1 / 4`. -/
theorem probShiftInf_andTwoZMod_singleton_one : probShiftInf andTwoZMod {1} = 1 / 4 := by
  rw [probShiftInf_eq_blaisInf, blaisInf_andTwoZMod_singleton_one]

/-- Concrete witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$: `BooleanFunction.xorTwoZMod` is
$(1/2)$-far from being a $1$-junta. -/
theorem isFarFromZModJunta_xorTwoZMod : IsFarFromZModJunta xorTwoZMod 1 (1 / 2) := by
  rw [isFarFromZModJunta_iff]
  rintro g ⟨S, hScard, hSdeg⟩
  rw [isDegenerateOn_iff_eq_of_notMem] at hSdeg
  let filt := Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ xorTwoZMod x ≠ g x
  have hpair : ∀ (a₁ b₁ a₂ b₂ : Fin 2 → ZMod 2),
      a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ →
      xorTwoZMod a₁ ≠ xorTwoZMod b₁ → g a₁ = g b₁ →
      xorTwoZMod a₂ ≠ xorTwoZMod b₂ → g a₂ = g b₂ →
      2 ≤ filt.card := by
    intro a₁ b₁ a₂ b₂ h11 h12 h21 h22 hf1 hg1 hf2 hg2
    have hm1 : a₁ ∈ filt ∨ b₁ ∈ filt := by
      by_cases ha : xorTwoZMod a₁ = g a₁
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ hf1 (ha.trans (hg1.trans h.symm))⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    have hm2 : a₂ ∈ filt ∨ b₂ ∈ filt := by
      by_cases ha : xorTwoZMod a₂ = g a₂
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ hf2 (ha.trans (hg2.trans h.symm))⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    rcases hm1 with h₁ | h₁ <;> rcases hm2 with h₂ | h₂
    · exact Finset.one_lt_card.mpr ⟨a₁, h₁, a₂, h₂, h11⟩
    · exact Finset.one_lt_card.mpr ⟨a₁, h₁, b₂, h₂, h12⟩
    · exact Finset.one_lt_card.mpr ⟨b₁, h₁, a₂, h₂, h21⟩
    · exact Finset.one_lt_card.mpr ⟨b₁, h₁, b₂, h₂, h22⟩
  have hcard2 : 2 ≤ filt.card := by
    rcases fin2_not_mem_of_card_le_one hScard with h0 | h1
    · let a₁ : Fin 2 → ZMod 2 := fun | 0 => 0 | 1 => 0
      let b₁ : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 0
      let a₂ : Fin 2 → ZMod 2 := fun | 0 => 0 | 1 => 1
      let b₂ : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 1
      refine hpair a₁ b₁ a₂ b₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) ?_ (by decide) ?_
      · refine hSdeg a₁ b₁ fun i hi ↦ ?_
        have hi' : i ∈ S := by simpa [mem_complFinset] using hi
        fin_cases i
        · exact absurd hi' h0
        · rfl
      · refine hSdeg a₂ b₂ fun i hi ↦ ?_
        have hi' : i ∈ S := by simpa [mem_complFinset] using hi
        fin_cases i
        · exact absurd hi' h0
        · rfl
    · let a₁ : Fin 2 → ZMod 2 := fun | 0 => 0 | 1 => 0
      let b₁ : Fin 2 → ZMod 2 := fun | 0 => 0 | 1 => 1
      let a₂ : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 0
      let b₂ : Fin 2 → ZMod 2 := fun | 0 => 1 | 1 => 1
      refine hpair a₁ b₁ a₂ b₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) ?_ (by decide) ?_
      · refine hSdeg a₁ b₁ fun i hi ↦ ?_
        have hi' : i ∈ S := by simpa [mem_complFinset] using hi
        fin_cases i
        · rfl
        · exact absurd hi' h1
      · refine hSdeg a₂ b₂ fun i hi ↦ ?_
        have hi' : i ∈ S := by simpa [mem_complFinset] using hi
        fin_cases i
        · rfl
        · exact absurd hi' h1
  rw [Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype, Fintype.card_fin]
  have hR : (2 : ℝ) ≤ (filt.card : ℝ) := by exact_mod_cast hcard2
  linarith

/-- `BooleanFunction.xorTwoZMod` is not a $1$-junta on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$. -/
theorem not_isZModJunta_xorTwoZMod : ¬ IsZModJunta xorTwoZMod 1 := by
  intro hj
  have hfar := (isFarFromZModJunta_iff.mp isFarFromZModJunta_xorTwoZMod) xorTwoZMod hj
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
    zero_div] at hfar
  norm_num at hfar

/-- Exact set-variable influence `setInf xorTwoZMod {1} = 1` (matching equality in
$2\varepsilon \le \mathrm{inf}_f(\overline{\{0\}})$ at $\varepsilon = 1/2$). -/
theorem setInf_xorTwoZMod_singleton_one : setInf xorTwoZMod {1} = 1 := by
  rw [setInf_singleton, singleVarInf_eq_half_one_sub_zmodAutoCorr]
  have hac : zmodAutoCorr xorTwoZMod (singleOne 1) = -1 := by
    have h1 := zmodAutoCorr_fin2_eq_of_add_const xorTwoZMod (singleOne 1) 1 fun x ↦ by
      simp [xorTwoZMod_def, Pi.add_apply, singleOne_apply_same, show (0 : Fin 2) ≠ 1 by decide]
      ring_nf
      simp [show (2 : ZMod 2) = 0 by decide]
    rw [h1, zmod2Sign_one]
  rw [hac]
  norm_num

/-- Exact Blais influence `blaisInf xorTwoZMod {1} = 1 / 2`. -/
theorem blaisInf_xorTwoZMod_singleton_one : blaisInf xorTwoZMod {1} = 1 / 2 := by
  rw [blaisInf_eq_half_setInf, setInf_xorTwoZMod_singleton_one]

/-- Exact shift-disagreement influence `probShiftInf xorTwoZMod {1} = 1 / 2`. -/
theorem probShiftInf_xorTwoZMod_singleton_one : probShiftInf xorTwoZMod {1} = 1 / 2 := by
  rw [probShiftInf_eq_blaisInf, blaisInf_xorTwoZMod_singleton_one]

/-- Exact total variable influence of the dictator `BooleanFunction.dictatorZMod (0 : Fin 2)`:
$\mathrm{inf}(\mathrm{dictatorZMod}\,0) = 1$ (sharpness witness for
`BooleanFunction.totalVarInf_le_of_isZModJunta` at $s = 1$). -/
theorem totalVarInf_dictatorZMod_fin_two :
    totalVarInf (dictatorZMod (0 : Fin 2)) = 1 := by
  have hac0 : zmodAutoCorr (dictatorZMod (0 : Fin 2)) (singleOne 0) = -1 := by
    have h1 := zmodAutoCorr_fin2_eq_of_add_const (dictatorZMod (0 : Fin 2)) (singleOne 0) 1
      fun x ↦ by
        simp [dictatorZMod_def, Pi.add_apply, singleOne_apply_same]
        ring_nf
        simp [show (2 : ZMod 2) = 0 by decide]
    rw [h1, zmod2Sign_one]
  have hac1 : zmodAutoCorr (dictatorZMod (0 : Fin 2)) (singleOne 1) = 1 := by
    have h0 := zmodAutoCorr_fin2_eq_of_add_const (dictatorZMod (0 : Fin 2)) (singleOne 1) 0
      fun x ↦ by
        simp [dictatorZMod_def, Pi.add_apply, show (0 : Fin 2) ≠ 1 by decide]
        ring_nf
        simp [show (2 : ZMod 2) = 0 by decide]
    rw [h0, zmod2Sign_zero]
  rw [totalVarInf_def, Fin.sum_univ_two, singleVarInf_eq_half_one_sub_zmodAutoCorr,
    singleVarInf_eq_half_one_sub_zmodAutoCorr, hac0, hac1]
  norm_num

/-- Exact $1$-influence of the dictator `BooleanFunction.dictatorZMod (0 : Fin 2)`:
$1\text{-}\mathrm{inf}(\mathrm{dictatorZMod}\,0) = 1 / 2$ (sharpness witness for
`BooleanFunction.tInf_one_le_of_isZModJunta` at $s = 1$, $|\iota| = 2$). -/
theorem tInf_one_dictatorZMod_fin_two :
    tInf (dictatorZMod (0 : Fin 2)) 1 = 1 / 2 := by
  rw [tInf_one_eq_totalVarInf_div_card, totalVarInf_dictatorZMod_fin_two, Fintype.card_fin]
  norm_num

/-- Vanishing Blais influence of `{1}` on the dictator `BooleanFunction.dictatorZMod (0 : Fin 2)`:
$I_{\mathrm{dictatorZMod}\,0}(\{1\}) = 0$. -/
theorem blaisInf_dictatorZMod_fin_two_singleton_one :
    blaisInf (dictatorZMod (0 : Fin 2)) {1} = 0 := by
  rw [blaisInf_eq_zero_iff_isDegenerateOn]
  refine isDegenerateOn_anti ?_ (isDegenerateOn_dictatorZMod_complFinset_singleton 0)
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  simp [mem_complFinset]

/-- `BooleanFunction.dictatorZMod (0 : Fin 2)` is not $(1/4)$-far from being a $1$-junta. -/
theorem not_isFarFromZModJunta_dictatorZMod_fin_two :
    ¬ IsFarFromZModJunta (dictatorZMod (0 : Fin 2)) 1 (1 / 4) := by
  intro hfar
  have h0 := (isFarFromZModJunta_iff.mp hfar) (dictatorZMod (0 : Fin 2))
    (isZModJunta_dictatorZMod 0)
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
    zero_div] at h0
  norm_num at h0

end ConcreteWitnesses

end Papers.arxiv_2107_08676
