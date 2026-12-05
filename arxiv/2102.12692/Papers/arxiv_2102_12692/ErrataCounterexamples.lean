module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12692.EntropyPrelims

/-!
# Errata Counterexamples and Sharp Repairs

Compiling counterexamples and sharp repairs for the two statement discrepancies in
`BruenNewIdentities.tex` (`arXiv:2102.12692v1`):

1. Theorem `\label{theorem:z;xy}` part (b) (lines 411–412) prints
   $H(\mathbf{X} \mid \mathbf{Y}) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) +
   H(\mathbf{Y} \mid \mathbf{Z})$ instead of the intended final summand
   $H(\mathbf{Z} \mid \mathbf{Y})$ proved on line 433 and used in `\label{equation:BasicIdentity}`
   (repaired in `condEntropyRVBits_eq_add_of_cond_eq_zero`).
2. Concluding Remarks item 2 (line 899) asserts that $\frac{p^2}{p^2 + q^2} < p$ when $p$ is
   close to $1$; in fact $\frac{p^2}{p^2 + q^2} > p$ for every $p \in (1/2, 1)$, while
   $p^2 + q^2 < p$ and $\frac{q^2}{p^2 + q^2} < q$ hold on $(1/2, 1)$.

## Main declarations

- `Papers.«arxiv-2102.12692».erratum_theorem_zxy_b_counterexample`.
- `Papers.«arxiv-2102.12692».erratum_remark2_counterexample`,
  `Papers.«arxiv-2102.12692».remark2_sharp_inequalities`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open MeasureTheory ProbabilityTheory InformationTheory

/-- Counterexample to the literal printed statement of Theorem `\label{theorem:z;xy}` part (b)
(`BruenNewIdentities.tex` lines 411–412): on a fair coin space with $\mathbf{X} \equiv 0$,
$\mathbf{Z} \equiv 0$, and $\mathbf{Y} = \mathrm{id}$, the hypothesis
$H(\mathbf{Z} \mid \mathbf{X}, \mathbf{Y}) = 0$ holds, yet
$H(\mathbf{X} \mid \mathbf{Y}) = 0 \neq 1 = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) +
H(\mathbf{Y} \mid \mathbf{Z})$. The repaired identity with $H(\mathbf{Z} \mid \mathbf{Y})$
holds in `condEntropyRVBits_eq_add_of_cond_eq_zero`. -/
theorem erratum_theorem_zxy_b_counterexample :
    ∃ (P : Measure Bool) (X Y Z : Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      condEntropyRVBits Z (fun ω ↦ (X ω, Y ω)) P = 0 ∧
      condEntropyRVBits X Y P ≠
        condEntropyRVBits X (fun ω ↦ (Y ω, Z ω)) P + condEntropyRVBits Y Z P := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let X : Bool → Bool := fun _ ↦ false
  let Y : Bool → Bool := id
  let Z : Bool → Bool := fun _ ↦ false
  refine ⟨P, X, Y, Z, inferInstance, measurable_const, measurable_id, measurable_const, ?_, ?_⟩
  · exact condEntropyRVBits_const_left false (measurable_const.prodMk measurable_id).aemeasurable
  · have hxy : condEntropyRVBits X Y P = 0 :=
      condEntropyRVBits_const_left false measurable_id.aemeasurable
    have hxyz : condEntropyRVBits X (fun ω ↦ (Y ω, Z ω)) P = 0 :=
      condEntropyRVBits_const_left false (measurable_id.prodMk measurable_const).aemeasurable
    have hyz : condEntropyRVBits Y Z P = 1 := by
      rw [show Z = fun _ : Bool ↦ false from rfl,
        condEntropyRVBits_const_right false measurable_id.aemeasurable,
        shannonEntropyRVBits_id_toMeasure, pmfEntropyBase_two_bool,
        PMF.uniformFintype_apply, Fintype.card_bool]
      norm_num [Real.qaryEntropyBase_two_half]
    rw [hxy, hxyz, hyz]
    norm_num

/-- Counterexample to Concluding Remarks item 2 (`BruenNewIdentities.tex` line 899), which states
that $\frac{p^2}{p^2 + q^2} < p$ when $p$ is close to $1$: for $p = 7/10 \in (1/2, 1)$ and
$q = 1 - p = 3/10$, we have $\frac{p^2}{p^2 + q^2} = \frac{49}{58} > \frac{7}{10} = p$, and
indeed $p < \frac{p^2}{p^2 + q^2}$ for all $p \in (1/2, 1)$. -/
theorem erratum_remark2_counterexample :
    let p : ℝ := 7 / 10
    let q : ℝ := 1 - p
    1 / 2 < p ∧ p < 1 ∧ ¬ (p ^ 2 / (p ^ 2 + q ^ 2) < p) ∧ p < p ^ 2 / (p ^ 2 + q ^ 2) := by
  norm_num

/-- Sharp repair for Concluding Remarks item 2 (`BruenNewIdentities.tex` line 899): for
$p \in (0, 1)$ and $q = 1 - p$, $\frac{p^2}{p^2 + q^2} < p$ holds iff $p \in (0, 1/2)$, whereas
for $p \in (1/2, 1)$ (i.e. $p$ near $1$), one has $p < \frac{p^2}{p^2 + q^2}$ alongside
$p^2 + q^2 < p$ and $\frac{q^2}{p^2 + q^2} < q$. -/
theorem remark2_sharp_inequalities {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    (p ^ 2 / (p ^ 2 + q ^ 2) < p ↔ p < 1 / 2) ∧
    (p < p ^ 2 / (p ^ 2 + q ^ 2) ↔ 1 / 2 < p) ∧
    (p ^ 2 + q ^ 2 < p ↔ 1 / 2 < p) ∧
    (q ^ 2 / (p ^ 2 + q ^ 2) < q ↔ 1 / 2 < p) := by
  intro q
  have hden : 0 < p ^ 2 + q ^ 2 := by positivity
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hid1 : p ^ 2 - p * (p ^ 2 + q ^ 2) = p * q * (2 * p - 1) := by dsimp [q]; ring
  have hid2 : p ^ 2 + q ^ 2 - p = (2 * p - 1) * (p - 1) := by dsimp [q]; ring
  have hid3 : q ^ 2 - q * (p ^ 2 + q ^ 2) = p * q * (1 - 2 * p) := by dsimp [q]; ring
  have hpq : 0 < p * q := mul_pos hp0 hq0
  have h1 : p ^ 2 / (p ^ 2 + q ^ 2) < p ↔ p < 1 / 2 := by
    rw [div_lt_iff₀ hden, ← sub_neg, hid1]
    constructor
    · intro h
      have hneg : 2 * p - 1 < 0 := by nlinarith
      linarith
    · intro hp
      nlinarith
  have h2 : p < p ^ 2 / (p ^ 2 + q ^ 2) ↔ 1 / 2 < p := by
    rw [lt_div_iff₀ hden, ← sub_pos, hid1]
    constructor
    · intro h
      have hpos : 0 < 2 * p - 1 := by nlinarith
      linarith
    · intro hp
      nlinarith
  have h3 : p ^ 2 + q ^ 2 < p ↔ 1 / 2 < p := by
    rw [← sub_neg, hid2]
    have hqneg : p - 1 < 0 := sub_neg.mpr hp1
    constructor
    · intro h
      have hpos : 0 < 2 * p - 1 := by nlinarith
      linarith
    · intro hp
      nlinarith
  have h4 : q ^ 2 / (p ^ 2 + q ^ 2) < q ↔ 1 / 2 < p := by
    rw [div_lt_iff₀ hden, ← sub_neg, hid3]
    constructor
    · intro h
      have hneg : 1 - 2 * p < 0 := by nlinarith
      linarith
    · intro hp
      nlinarith
  exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_2102_12692

end
