module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park, "Dimorphic properties of Bernoulli
random variable", arXiv:2112.14886 (v1), https://arxiv.org/abs/2112.14886. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_14886.BernoulliSums

/-!
# Canonical Joint Product Space and Non-Vacuity Witnesses (`arXiv:2112.14886` §§1–2)

This module instantiates the canonical joint product probability space carrying both the harmonic
Bernoulli family $(X_j)_{1 \le j \le n}$ (success probability $1 / j$) and the deformed Bernoulli
family $(X_{j,\lambda}(\alpha))_{1 \le j \le n}$ (success probability $\alpha / (\alpha + \lambda
j)$) from `arXiv:2112.14886v1`, proves mutual independence and Bernoulli laws for all coordinates,
and verifies joint non-vacuity of Lemma 1 and Theorem 2 at $n = 2, \alpha = 1, \lambda = 1 / 2$.

## Main declarations

- `Papers.arxiv_2112_14886.canonicalHarmonicMeasure`,
  `Papers.arxiv_2112_14886.canonicalDeformedMeasure`,
  `Papers.arxiv_2112_14886.canonicalJointMeasure`: canonical product probability measures.
- `Papers.arxiv_2112_14886.canonicalHarmonicVar`,
  `Papers.arxiv_2112_14886.canonicalDeformedVar`: canonical coordinate random variables.
- `Papers.arxiv_2112_14886.iIndepFun_canonicalHarmonicVar`,
  `Papers.arxiv_2112_14886.hasLaw_canonicalHarmonicVar`,
  `Papers.arxiv_2112_14886.iIndepFun_canonicalDeformedVar`,
  `Papers.arxiv_2112_14886.hasLaw_canonicalDeformedVar`: mutual independence and Bernoulli laws
  on `canonicalJointMeasure`.
- `Papers.arxiv_2112_14886.exists_canonical_dimorphic_witness`: joint satisfiability and exact
  evaluations of Lemma 1 and Theorem 2 at $n = 2, \alpha = 1, \lambda = 1 / 2, z = 2$.

## Source correspondence

- Instantiates the independent Bernoulli sequences of Section 1 (Eqs. (8)–(9)) and
  Section 2 (Eqs. (12)–(13), Lemma 1, Theorem 2) of
  `main.tex` (`arXiv:2112.14886v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace Papers.arxiv_2112_14886

/-- Canonical product probability measure for $(X_j)_{1 \le j \le n}$ on
`↥(Finset.Icc 1 n) → ℕ`. -/
def canonicalHarmonicMeasure (n : ℕ) : Measure (Finset.Icc 1 n → ℕ) :=
  Measure.pi fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, harmonicSuccessProb j.1)

/-- Unfolding identity for `canonicalHarmonicMeasure`. -/
theorem canonicalHarmonicMeasure_def (n : ℕ) :
    canonicalHarmonicMeasure n =
      Measure.pi fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, harmonicSuccessProb j.1) := by rfl

/-- Canonical product probability measure for $(X_{j,\lambda}(\alpha))_{1 \le j \le n}$ on
`↥(Finset.Icc 1 n) → ℕ`. -/
def canonicalDeformedMeasure (α lam : ℝ) (n : ℕ) : Measure (Finset.Icc 1 n → ℕ) :=
  Measure.pi fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, deformedSuccessProb α lam j.1)

/-- Unfolding identity for `canonicalDeformedMeasure`. -/
theorem canonicalDeformedMeasure_def (α lam : ℝ) (n : ℕ) :
    canonicalDeformedMeasure α lam n =
      Measure.pi fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, deformedSuccessProb α lam j.1) := by rfl

/-- Canonical joint probability measure supporting both independent Bernoulli families
simultaneously on `(↥(Finset.Icc 1 n) → ℕ) × (↥(Finset.Icc 1 n) → ℕ)`. -/
def canonicalJointMeasure (α lam : ℝ) (n : ℕ) :
    Measure ((Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) :=
  (canonicalHarmonicMeasure n).prod (canonicalDeformedMeasure α lam n)

/-- Unfolding identity for `canonicalJointMeasure`. -/
theorem canonicalJointMeasure_def (α lam : ℝ) (n : ℕ) :
    canonicalJointMeasure α lam n =
      (canonicalHarmonicMeasure n).prod (canonicalDeformedMeasure α lam n) := by rfl

instance instIsProbabilityMeasureCanonicalHarmonic (n : ℕ) :
    IsProbabilityMeasure (canonicalHarmonicMeasure n) := by
  rw [canonicalHarmonicMeasure_def]
  infer_instance

instance instIsProbabilityMeasureCanonicalDeformed (α lam : ℝ) (n : ℕ) :
    IsProbabilityMeasure (canonicalDeformedMeasure α lam n) := by
  rw [canonicalDeformedMeasure_def]
  infer_instance

instance instIsProbabilityMeasureCanonicalJoint (α lam : ℝ) (n : ℕ) :
    IsProbabilityMeasure (canonicalJointMeasure α lam n) := by
  rw [canonicalJointMeasure_def]
  infer_instance

/-- Canonical coordinate $X_j$ on the joint product space. -/
def canonicalHarmonicVar (n j : ℕ)
    (ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) : ℕ :=
  if h : j ∈ Finset.Icc 1 n then ω.1 ⟨j, h⟩ else 0

/-- Unfolding identity for `canonicalHarmonicVar`. -/
theorem canonicalHarmonicVar_def (n j : ℕ) :
    canonicalHarmonicVar n j =
      fun ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ) ↦
        if h : j ∈ Finset.Icc 1 n then ω.1 ⟨j, h⟩ else 0 := by rfl

/-- Evaluation of `canonicalHarmonicVar` on indices in `Finset.Icc 1 n`. -/
@[simp, grind =] theorem canonicalHarmonicVar_apply {n j : ℕ} (hj : j ∈ Finset.Icc 1 n)
    (ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) :
    canonicalHarmonicVar n j ω = ω.1 ⟨j, hj⟩ := by
  simp [canonicalHarmonicVar_def, hj]

/-- Canonical coordinate $X_{j,\lambda}(\alpha)$ on the joint product space. -/
def canonicalDeformedVar (n j : ℕ)
    (ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) : ℕ :=
  if h : j ∈ Finset.Icc 1 n then ω.2 ⟨j, h⟩ else 0

/-- Unfolding identity for `canonicalDeformedVar`. -/
theorem canonicalDeformedVar_def (n j : ℕ) :
    canonicalDeformedVar n j =
      fun ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ) ↦
        if h : j ∈ Finset.Icc 1 n then ω.2 ⟨j, h⟩ else 0 := by rfl

/-- Evaluation of `canonicalDeformedVar` on indices in `Finset.Icc 1 n`. -/
@[simp, grind =] theorem canonicalDeformedVar_apply {n j : ℕ} (hj : j ∈ Finset.Icc 1 n)
    (ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) :
    canonicalDeformedVar n j ω = ω.2 ⟨j, hj⟩ := by
  simp [canonicalDeformedVar_def, hj]

/-- On the canonical joint space, the coordinate maps $(X_j)_{1 \le j \le n}$ are mutually
independent. -/
theorem iIndepFun_canonicalHarmonicVar (α lam : ℝ) (n : ℕ) :
    iIndepFun (fun j : Finset.Icc 1 n ↦ canonicalHarmonicVar n j.1)
      (canonicalJointMeasure α lam n) := by
  have hcomp :
      iIndepFun (fun (j : Finset.Icc 1 n)
          (ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) ↦ ω.1 j)
        (canonicalJointMeasure α lam n) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).aemeasurable).mpr ?_
    change Measure.map Prod.fst (canonicalJointMeasure α lam n) = _
    rw [canonicalJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    symm
    have heval : ∀ j : Finset.Icc 1 n,
        Measure.map ((fun x : Finset.Icc 1 n → ℕ ↦ x j) ∘ Prod.fst)
          (canonicalJointMeasure α lam n) = Ber((1 : ℕ), 0, harmonicSuccessProb j.1) := by
      intro j
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, canonicalJointMeasure_def,
        Measure.map_fst_prod, measure_univ, one_smul, canonicalHarmonicMeasure_def]
      exact (measurePreserving_eval
        (fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, harmonicSuccessProb j.1)) j).map_eq
    congr 1
    funext j
    exact heval j
  refine hcomp.congr fun j ↦ ae_of_all _ fun ω ↦ ?_
  simp [j.2]

/-- On the canonical joint space, each $X_j$ ($1 \le j \le n$) has Bernoulli law with success
probability `harmonicSuccessProb j`. -/
theorem hasLaw_canonicalHarmonicVar (α lam : ℝ) (n : ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    HasLaw (canonicalHarmonicVar n j) Ber((1 : ℕ), 0, harmonicSuccessProb j)
      (canonicalJointMeasure α lam n) := by
  have heq : canonicalHarmonicVar n j = (fun x : Finset.Icc 1 n → ℕ ↦ x ⟨j, hj⟩) ∘ Prod.fst := by
    funext ω; simp [hj]
  rw [heq]
  refine ⟨((measurable_pi_apply _).comp measurable_fst).aemeasurable, ?_⟩
  rw [← Measure.map_map (measurable_pi_apply _) measurable_fst, canonicalJointMeasure_def,
    Measure.map_fst_prod, measure_univ, one_smul, canonicalHarmonicMeasure_def]
  exact (measurePreserving_eval
    (fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, harmonicSuccessProb j.1)) ⟨j, hj⟩).map_eq

/-- On the canonical joint space, the coordinate maps $(X_{j,\lambda}(\alpha))_{1 \le j \le n}$
are mutually independent. -/
theorem iIndepFun_canonicalDeformedVar (α lam : ℝ) (n : ℕ) :
    iIndepFun (fun j : Finset.Icc 1 n ↦ canonicalDeformedVar n j.1)
      (canonicalJointMeasure α lam n) := by
  have hcomp :
      iIndepFun (fun (j : Finset.Icc 1 n)
          (ω : (Finset.Icc 1 n → ℕ) × (Finset.Icc 1 n → ℕ)) ↦ ω.2 j)
        (canonicalJointMeasure α lam n) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mpr ?_
    change Measure.map Prod.snd (canonicalJointMeasure α lam n) = _
    rw [canonicalJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
    symm
    have heval : ∀ j : Finset.Icc 1 n,
        Measure.map ((fun x : Finset.Icc 1 n → ℕ ↦ x j) ∘ Prod.snd)
          (canonicalJointMeasure α lam n) =
          Ber((1 : ℕ), 0, deformedSuccessProb α lam j.1) := by
      intro j
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, canonicalJointMeasure_def,
        Measure.map_snd_prod, measure_univ, one_smul, canonicalDeformedMeasure_def]
      exact (measurePreserving_eval
        (fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, deformedSuccessProb α lam j.1)) j).map_eq
    congr 1
    funext j
    exact heval j
  refine hcomp.congr fun j ↦ ae_of_all _ fun ω ↦ ?_
  simp [j.2]

/-- On the canonical joint space, each $X_{j,\lambda}(\alpha)$ ($1 \le j \le n$) has Bernoulli law
with success probability `deformedSuccessProb α lam j`. -/
theorem hasLaw_canonicalDeformedVar (α lam : ℝ) (n : ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    HasLaw (canonicalDeformedVar n j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j)
      (canonicalJointMeasure α lam n) := by
  have heq : canonicalDeformedVar n j = (fun x : Finset.Icc 1 n → ℕ ↦ x ⟨j, hj⟩) ∘ Prod.snd := by
    funext ω; simp [hj]
  rw [heq]
  refine ⟨((measurable_pi_apply _).comp measurable_snd).aemeasurable, ?_⟩
  rw [← Measure.map_map (measurable_pi_apply _) measurable_snd, canonicalJointMeasure_def,
    Measure.map_snd_prod, measure_univ, one_smul, canonicalDeformedMeasure_def]
  exact (measurePreserving_eval
    (fun j : Finset.Icc 1 n ↦ Ber((1 : ℕ), 0, deformedSuccessProb α lam j.1)) ⟨j, hj⟩).map_eq

/-- Non-vacuity witness on `canonicalJointMeasure 1 (1 / 2) 2`: verifies that the joint hypotheses
of Lemma 1 and Theorem 2 hold simultaneously with nontrivial means $\mu_2 = 3/2$,
$\mu_{2, 1/2}(1) = 7/6$, nontrivial variances $\sigma_2^2 = 1/4$, $\sigma_{2, 1/2}^2(1) = 17/36$,
and exact dimorphic evaluation at $z = 2$. -/
theorem exists_canonical_dimorphic_witness :
    let P := canonicalJointMeasure (1 : ℝ) (1 / 2) 2
    let Y := bernoulliPartialSum (canonicalHarmonicVar 2) 2
    let Z := bernoulliPartialSum (canonicalDeformedVar 2) 2
    IsProbabilityMeasure P ∧
      (∫ ω, (Y ω : ℝ) ∂P = 3 / 2) ∧
      (Var[fun ω ↦ (Y ω : ℝ); P] = 1 / 4) ∧
      (∫ ω, (Z ω : ℝ) ∂P = 7 / 6) ∧
      (Var[fun ω ↦ (Z ω : ℝ); P] = 17 / 36) ∧
      ((∫ ω, (1 + (1 : ℝ) / (1 / 2)) ^ Y ω ∂P) * (∫ ω, (2 : ℝ) ^ Z ω ∂P) =
        ∫ ω, (1 + (1 : ℝ) * 2 / (1 / 2)) ^ Y ω ∂P) ∧
      (∫ ω, (1 + (1 : ℝ) * 2 / (1 / 2)) ^ Y ω ∂P = 15) := by
  dsimp only
  have hIX := iIndepFun_canonicalHarmonicVar (1 : ℝ) (1 / 2) 2
  have hX : ∀ j ∈ Finset.Icc 1 2,
      HasLaw (canonicalHarmonicVar 2 j) Ber((1 : ℕ), 0, harmonicSuccessProb j)
        (canonicalJointMeasure 1 (1 / 2) 2) :=
    fun _ hj ↦ hasLaw_canonicalHarmonicVar 1 (1 / 2) 2 hj
  have hIZ := iIndepFun_canonicalDeformedVar (1 : ℝ) (1 / 2) 2
  have hZ : ∀ j ∈ Finset.Icc 1 2,
      HasLaw (canonicalDeformedVar 2 j) Ber((1 : ℕ), 0, deformedSuccessProb 1 (1 / 2) j)
        (canonicalJointMeasure 1 (1 / 2) 2) :=
    fun _ hj ↦ hasLaw_canonicalDeformedVar 1 (1 / 2) 2 hj
  refine ⟨inferInstance, ?_, ?_, ?_, ?_,
    theorem2_dimorphic 2 (by norm_num) (by norm_num) hIX hX hIZ hZ 2, ?_⟩
  · rw [integral_harmonicSum hIX hX]; norm_num [Finset.sum_Icc_succ_top]
  · rw [variance_harmonicSum hIX hX]; norm_num [Finset.sum_Icc_succ_top]
  · rw [integral_deformedSum (by norm_num) (by norm_num) hIZ hZ]
    norm_num [Finset.sum_Icc_succ_top]
  · rw [variance_deformedSum (by norm_num) (by norm_num) hIZ hZ]
    norm_num [Finset.sum_Icc_succ_top]
  · rw [integral_one_add_div_pow_harmonicSum_real (by norm_num) hIX hX (1 * 2)]
    norm_num [Finset.prod_Icc_succ_top]

end Papers.arxiv_2112_14886
