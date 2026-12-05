module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Shu, "Causal Channels",
   arXiv:2103.02834 (v1), https://arxiv.org/abs/2103.02834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Causal Channels: Core Definitions and Simplex Operators

Core probabilistic, causal-graphical, and polyhedral definitions from Kevin Shu,
*Causal Channels* (`arXiv:2103.02834v1`, Section 2 and Sections 3–6), formalized on
canonical `Convexity.StdSimplex ℝ` carriers.

## Main declarations

* `JointDist`, `CondDist`: joint distributions `\Delta(S_1 \times S_2)` and conditional
  distributions `\Delta(S_1)^{S_2}` over finite alphabets.
* `mkSimplex`, `marginalX`, `marginalU`, `prodJoint`: simplex constructor, marginal
  distributions, and product joint distributions.
* `obsDist`, `compatibleModels`, `intDist`, `interventionalSet`: observational distribution,
  compatible causal model set `M_\pi`, interventional map `\phi_{\mathrm{int}}`, and
  interventional set `I_\pi` for the three-variable confounding DAG `U \to X`, `U \to Z`,
  `X \to Z` (`fig:name`).
* `muSlice`, `nuSlice`: fixed-parameter slices `M_{\pi, \mu}` and `M_{\pi, \nu}`.
* `evalLinear`, `l1DistCond`, `corrDist`, `obsCondDist`: linear functionals on conditional
  distributions, `\ell_1` distance, correlation distance `\delta(\mu)`, and observational
  conditional distribution `\eta`.
* `IsPerfectChannel`, `supportSet`, `sigmaSet`, `nuSet`, `polytopeSet`, `fiberSet`,
  `fiberPolytope`, `muPoint`, `nuPoint`: perfect-channel polytope decomposition objects.
* `IsDiagonalFunctional`, `diagSupp`, `IsIndependentOfX`: diagonal functionals and causal
  independence predicates.

## Source correspondence

* `causal2.tex`, Section 2 (`sec:setup`, lines 127–207, including
  Figure 1 `\label{fig:name}`), Section 2.1 (lines 213–239), Section 2.2 (lines 240–276),
  Section 2.3 (lines 289–316), Section 3 (lines 349–405), Section 4 (lines 410–596),
  Section 5 (lines 647–733), and Section 6 (lines 908–951).

## Formalization notes

* None in this file; see `README.md#formalization-notes` for discrepancies in downstream
  lemmas (`\label{lmma:bound_feas}` and the Pinsker-inequality constant in Section 2.3/5.1).
-/

@[expose] public section

namespace Papers.arxiv_2103_02834

open Convexity Finset

/-- The space `\mathcal{J}(S_1, S_2) = \Delta(S_1 \times S_2)` of joint probability
distributions on two finite sets `S₁` and `S₂`. -/
abbrev JointDist (S₁ S₂ : Type*) : Type _ :=
  StdSimplex ℝ (S₁ × S₂)

/-- The space `\mathcal{C}(S_1 \mid S_2) = \Delta(S_1)^{S_2}` of conditional probability
distributions on `S₁` conditioned on `S₂`. -/
abbrev CondDist (S₁ S₂ : Type*) : Type _ :=
  S₂ → StdSimplex ℝ S₁

section Constructors

/-- Construct an element of `StdSimplex ℝ ι` from a nonnegative function on a finite type `ι`
summing to `1`. -/
noncomputable def mkSimplex {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := by simpa using hnonneg i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hsum

@[simp]
lemma mkSimplex_weights {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = 1) (i : ι) :
    (mkSimplex f hnonneg hsum).weights i = f i :=
  Finsupp.equivFunOnFinite_symm_apply_apply f i

/-- Pointwise probability mass embedding of a joint distribution
`\mu \in \mathcal{J}(\Omega, \Gamma)` into `\Omega \times \Gamma \to \mathbb{R}`. -/
def jointWeights {Ω Γ : Type*} (μ : JointDist Ω Γ) : Ω × Γ → ℝ :=
  fun p ↦ μ.weights p

lemma jointWeights_def {Ω Γ : Type*} (μ : JointDist Ω Γ) :
    jointWeights μ = fun p ↦ μ.weights p :=
  rfl

@[simp]
lemma jointWeights_apply {Ω Γ : Type*} (μ : JointDist Ω Γ) (p : Ω × Γ) :
    jointWeights μ p = μ.weights p :=
  rfl

lemma jointWeights_injective {Ω Γ : Type*} :
    Function.Injective (jointWeights (Ω := Ω) (Γ := Γ)) :=
  fun _ _ h ↦ by ext p; exact congr_fun h p

/-- Pointwise conditional probability embedding of `\zeta \in \mathcal{C}(\Omega \mid \Omega)`
into `\Omega \to \Omega \to \mathbb{R}`. -/
def condWeights {Ω : Type*} (ζ : CondDist Ω Ω) : Ω → Ω → ℝ :=
  fun x z ↦ (ζ x).weights z

lemma condWeights_def {Ω : Type*} (ζ : CondDist Ω Ω) :
    condWeights ζ = fun x z ↦ (ζ x).weights z :=
  rfl

@[simp]
lemma condWeights_apply {Ω : Type*} (ζ : CondDist Ω Ω) (x z : Ω) :
    condWeights ζ x z = (ζ x).weights z :=
  rfl

lemma condWeights_injective {Ω : Type*} :
    Function.Injective (condWeights (Ω := Ω)) :=
  fun _ _ h ↦ by ext x z; exact congr_fun (congr_fun h x) z

/-- Pointwise conditional probability embedding of
`\nu \in \mathcal{C}(\Omega \mid \Gamma \times \Omega)` into
`\Gamma \times \Omega \to \Omega \to \mathbb{R}`. -/
def cond3Weights {Ω Γ : Type*} (ν : CondDist Ω (Γ × Ω)) : Γ × Ω → Ω → ℝ :=
  fun p z ↦ (ν p).weights z

lemma cond3Weights_def {Ω Γ : Type*} (ν : CondDist Ω (Γ × Ω)) :
    cond3Weights ν = fun p z ↦ (ν p).weights z :=
  rfl

@[simp]
lemma cond3Weights_apply {Ω Γ : Type*} (ν : CondDist Ω (Γ × Ω)) (p : Γ × Ω) (z : Ω) :
    cond3Weights ν p z = (ν p).weights z :=
  rfl

lemma cond3Weights_injective {Ω Γ : Type*} :
    Function.Injective (cond3Weights (Ω := Ω) (Γ := Γ)) :=
  fun _ _ h ↦ by ext p z; exact congr_fun (congr_fun h p) z

end Constructors

section Marginals

/-- The first marginal `\mu_X \in \Delta(\Omega)` of a joint distribution
`\mu \in \mathcal{J}(\Omega, \Gamma)`. -/
noncomputable def marginalX {Ω Γ : Type*} (μ : JointDist Ω Γ) : StdSimplex ℝ Ω :=
  StdSimplex.map Prod.fst μ

lemma marginalX_def {Ω Γ : Type*} (μ : JointDist Ω Γ) :
    marginalX μ = StdSimplex.map Prod.fst μ :=
  rfl

@[simp]
lemma marginalX_apply {Ω Γ : Type*} [Finite Ω] [Fintype Γ] (μ : JointDist Ω Γ) (x : Ω) :
    (marginalX μ).weights x = ∑ u : Γ, μ.weights (x, u) := by
  classical
  have := Fintype.ofFinite Ω
  simp only [marginalX, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.single_apply]
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  rw [Fintype.sum_prod_type (f := fun p : Ω × Γ ↦ if p.1 = x then μ.weights p else 0)]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · simp
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun u _ ↦ by simp [hx']

/-- The second marginal `\mu_U \in \Delta(\Gamma)` of a joint distribution
`\mu \in \mathcal{J}(\Omega, \Gamma)`. -/
noncomputable def marginalU {Ω Γ : Type*} (μ : JointDist Ω Γ) : StdSimplex ℝ Γ :=
  StdSimplex.map Prod.snd μ

lemma marginalU_def {Ω Γ : Type*} (μ : JointDist Ω Γ) :
    marginalU μ = StdSimplex.map Prod.snd μ :=
  rfl

@[simp]
lemma marginalU_apply {Ω Γ : Type*} [Fintype Ω] [Finite Γ] (μ : JointDist Ω Γ) (u : Γ) :
    (marginalU μ).weights u = ∑ x : Ω, μ.weights (x, u) := by
  classical
  have := Fintype.ofFinite Γ
  simp only [marginalU, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.single_apply]
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  rw [Fintype.sum_prod_type_right (f := fun p : Ω × Γ ↦ if p.2 = u then μ.weights p else 0)]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · simp
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun x _ ↦ by simp [hu']

/-- The independent product joint distribution `A \otimes B \in \mathcal{J}(S_1, S_2)` defined by
`(A \otimes B)_{i, j} = A_i B_j`. -/
noncomputable def prodJoint {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (A : StdSimplex ℝ S₁) (B : StdSimplex ℝ S₂) : JointDist S₁ S₂ :=
  mkSimplex (fun p ↦ A.weights p.1 * B.weights p.2)
    (fun p ↦ mul_nonneg (A.weights_nonneg p.1) (B.weights_nonneg p.2))
    (by
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum,
        A.total_of_fintype, B.total_of_fintype, mul_one])

@[simp]
lemma prodJoint_apply {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (A : StdSimplex ℝ S₁) (B : StdSimplex ℝ S₂) (x : S₁) (u : S₂) :
    (prodJoint A B).weights (x, u) = A.weights x * B.weights u :=
  mkSimplex_weights _ _ _ (x, u)

/-- The observational distribution `\mathrm{Obs}(\mu, \nu) \in \mathcal{J}(\Omega, \Omega)`
associated to causal model parameters `(\mu, \nu)` over the DAG `U \to X`, `U \to Z`, `X \to Z`:
`\pi(X = x, Z = z) = \sum_{u \in \Gamma} \mu(X = x, U = u) \nu(Z = z \mid X = x, U = u)`. -/
noncomputable def obsDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)) : JointDist Ω Ω :=
  mkSimplex (fun p ↦ ∑ u : Γ, μ.weights (p.1, u) * (ν (u, p.1)).weights p.2)
    (fun p ↦ Finset.sum_nonneg fun u _ ↦
      mul_nonneg (μ.weights_nonneg _) ((ν _).weights_nonneg _))
    (by
      simp only [Fintype.sum_prod_type]
      calc
        ∑ x : Ω, ∑ z : Ω, ∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z
          = ∑ x : Ω, ∑ u : Γ, ∑ z : Ω, μ.weights (x, u) * (ν (u, x)).weights z :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x : Ω, ∑ u : Γ, μ.weights (x, u) * ∑ z : Ω, (ν (u, x)).weights z := by
              simp only [Finset.mul_sum]
        _ = ∑ x : Ω, ∑ u : Γ, μ.weights (x, u) := by
              simp only [StdSimplex.total_of_fintype, mul_one]
        _ = 1 := by
              have htot := μ.total_of_fintype
              rwa [Fintype.sum_prod_type] at htot)

@[simp]
lemma obsDist_apply {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)) (x z : Ω) :
    (obsDist μ ν).weights (x, z) = ∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z :=
  mkSimplex_weights _ _ _ (x, z)

/-- The set `M_\pi` of causal model parameters `(\mu, \nu)` compatible with an observed
distribution `\pi`. -/
def compatibleModels {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (π : JointDist Ω Ω) :
    Set (JointDist Ω Γ × CondDist Ω (Γ × Ω)) :=
  {p | obsDist p.1 p.2 = π}

lemma compatibleModels_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (π : JointDist Ω Ω) :
    compatibleModels (Γ := Γ) π = {p | obsDist p.1 p.2 = π} :=
  rfl

@[simp]
lemma mem_compatibleModels_iff {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {π : JointDist Ω Ω}
    {p : JointDist Ω Γ × CondDist Ω (Γ × Ω)} :
    p ∈ compatibleModels π ↔ obsDist p.1 p.2 = π :=
  Iff.rfl

/-- The interventional map `\phi_{\mathrm{int}}(\mu, \nu) \in \mathcal{C}(\Omega \mid \Omega)`
defined by `\zeta(Z = z \mid \mathrm{do}(X = x)) =
\sum_{u \in \Gamma} \mu(U = u) \nu(Z = z \mid X = x, U = u)`. -/
noncomputable def intDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)) : CondDist Ω Ω :=
  fun x ↦ mkSimplex (fun z ↦ ∑ u : Γ, (marginalU μ).weights u * (ν (u, x)).weights z)
    (fun z ↦ Finset.sum_nonneg fun u _ ↦
      mul_nonneg ((marginalU μ).weights_nonneg u) ((ν _).weights_nonneg z))
    (by
      calc
        ∑ z : Ω, ∑ u : Γ, (marginalU μ).weights u * (ν (u, x)).weights z
          = ∑ u : Γ, ∑ z : Ω, (marginalU μ).weights u * (ν (u, x)).weights z :=
              Finset.sum_comm
        _ = ∑ u : Γ, (marginalU μ).weights u * ∑ z : Ω, (ν (u, x)).weights z := by
              simp only [Finset.mul_sum]
        _ = ∑ u : Γ, (marginalU μ).weights u := by
              simp only [StdSimplex.total_of_fintype, mul_one]
        _ = 1 := (marginalU μ).total_of_fintype)

@[simp]
lemma intDist_apply {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)) (x z : Ω) :
    (intDist μ ν x).weights z = ∑ u : Γ, (marginalU μ).weights u * (ν (u, x)).weights z :=
  mkSimplex_weights _ _ _ z

/-- The set `I_\pi \subseteq \mathcal{C}(\Omega \mid \Omega)` of all interventional
distributions compatible with an observed distribution `\pi`. -/
noncomputable def interventionalSet {Ω : Type*} [Fintype Ω] (Γ : Type*) [Fintype Γ]
    (π : JointDist Ω Ω) : Set (CondDist Ω Ω) :=
  (fun p : JointDist Ω Γ × CondDist Ω (Γ × Ω) ↦ intDist p.1 p.2) '' compatibleModels π

lemma interventionalSet_def {Ω : Type*} [Fintype Ω] (Γ : Type*) [Fintype Γ]
    (π : JointDist Ω Ω) :
    interventionalSet Γ π =
      (fun p : JointDist Ω Γ × CondDist Ω (Γ × Ω) ↦ intDist p.1 p.2) '' compatibleModels π :=
  rfl

lemma mem_interventionalSet_iff {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    {π : JointDist Ω Ω} {ζ : CondDist Ω Ω} :
    ζ ∈ interventionalSet Γ π ↔
      ∃ (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)),
        (μ, ν) ∈ compatibleModels π ∧ intDist μ ν = ζ := by
  simp [interventionalSet]

/-- The fixed-`\mu` slice `M_{\pi, \mu} = \{\nu \in \mathcal{C}(\Omega \mid \Gamma \times \Omega) :
(\mu, \nu) \in M_\pi\}`. -/
def muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) : Set (CondDist Ω (Γ × Ω)) :=
  {ν | (μ, ν) ∈ compatibleModels π}

lemma muSlice_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) :
    muSlice π μ = {ν | (μ, ν) ∈ compatibleModels π} :=
  rfl

@[simp]
lemma mem_muSlice_iff {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {π : JointDist Ω Ω}
    {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)} :
    ν ∈ muSlice π μ ↔ obsDist μ ν = π :=
  Iff.rfl

/-- The fixed-`\nu` slice `M_{\pi, \nu} = \{\mu \in \mathcal{J}(\Omega, \Gamma) :
(\mu, \nu) \in M_\pi\}`. -/
def nuSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (ν : CondDist Ω (Γ × Ω)) : Set (JointDist Ω Γ) :=
  {μ | (μ, ν) ∈ compatibleModels π}

lemma nuSlice_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (ν : CondDist Ω (Γ × Ω)) :
    nuSlice π ν = {μ | (μ, ν) ∈ compatibleModels π} :=
  rfl

@[simp]
lemma mem_nuSlice_iff {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {π : JointDist Ω Ω}
    {ν : CondDist Ω (Γ × Ω)} {μ : JointDist Ω Γ} :
    μ ∈ nuSlice π ν ↔ obsDist μ ν = π :=
  Iff.rfl

/-- If `(\mu, \nu) \in M_\pi`, then `\mu_X = \pi_X`. -/
lemma marginalX_eq_of_mem_compatibleModels {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)}
    (h : (μ, ν) ∈ compatibleModels π) (x : Ω) :
    (marginalX μ).weights x = (marginalX π).weights x := by
  have hobs : ∀ z : Ω, ∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z = π.weights (x, z) :=
    fun z ↦ by
      have hz := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) h
      simpa [obsDist_apply] using hz
  calc
    (marginalX μ).weights x = ∑ u : Γ, μ.weights (x, u) := marginalX_apply μ x
    _ = ∑ u : Γ, μ.weights (x, u) * ∑ z : Ω, (ν (u, x)).weights z := by
          simp only [StdSimplex.total_of_fintype, mul_one]
    _ = ∑ u : Γ, ∑ z : Ω, μ.weights (x, u) * (ν (u, x)).weights z := by
          simp only [Finset.mul_sum]
    _ = ∑ z : Ω, ∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z := Finset.sum_comm
    _ = ∑ z : Ω, π.weights (x, z) := Finset.sum_congr rfl fun z _ ↦ hobs z
    _ = (marginalX π).weights x := (marginalX_apply π x).symm

/-- Linear functional evaluation `L(\zeta) = \sum_{x, z \in \Omega} \ell_{x, z} \zeta(x)(z)`
on conditional distributions `\zeta \in \mathcal{C}(\Omega \mid \Omega)`. -/
def evalLinear {Ω : Type*} [Fintype Ω] (ℓ : Ω → Ω → ℝ) (ζ : CondDist Ω Ω) : ℝ :=
  ∑ x : Ω, ∑ z : Ω, ℓ x z * (ζ x).weights z

lemma evalLinear_def {Ω : Type*} [Fintype Ω] (ℓ : Ω → Ω → ℝ) (ζ : CondDist Ω Ω) :
    evalLinear ℓ ζ = ∑ x : Ω, ∑ z : Ω, ℓ x z * (ζ x).weights z :=
  rfl

/-- The entrywise `\ell_1` distance `\|\zeta_1 - \zeta_2\|_1 =
\sum_{x, z \in \Omega} |\zeta_1(x)(z) - \zeta_2(x)(z)|`
between two conditional distributions in `\mathcal{C}(\Omega \mid \Omega)`. -/
def l1DistCond {Ω : Type*} [Fintype Ω] (ζ₁ ζ₂ : CondDist Ω Ω) : ℝ :=
  ∑ x : Ω, ∑ z : Ω, |(ζ₁ x).weights z - (ζ₂ x).weights z|

lemma l1DistCond_def {Ω : Type*} [Fintype Ω] (ζ₁ ζ₂ : CondDist Ω Ω) :
    l1DistCond ζ₁ ζ₂ = ∑ x : Ω, ∑ z : Ω, |(ζ₁ x).weights z - (ζ₂ x).weights z| :=
  rfl

/-- The correlation distance `\delta(\mu) = \|\mu - \mu_X \otimes \mu_U\|_1` of a joint
distribution `\mu \in \mathcal{J}(\Omega, \Gamma)`. -/
noncomputable def corrDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (μ : JointDist Ω Γ) : ℝ :=
  ∑ x : Ω, ∑ u : Γ, |μ.weights (x, u) - (marginalX μ).weights x * (marginalU μ).weights u|

lemma corrDist_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (μ : JointDist Ω Γ) :
    corrDist μ =
      ∑ x : Ω, ∑ u : Γ, |μ.weights (x, u) - (marginalX μ).weights x * (marginalU μ).weights u| :=
  rfl

/-- The observational conditional distribution `\eta \in \mathcal{C}(\Omega \mid \Omega)`
defined by `\eta(Z = z \mid X = x) = \pi(X = x, Z = z) / \pi(X = x)` when `\pi(X = x) > 0`
(defaulting to the point mass at `x` if `\pi(X = x) = 0`). -/
noncomputable def obsCondDist {Ω : Type*} [Fintype Ω]
    (π : JointDist Ω Ω) : CondDist Ω Ω :=
  fun x ↦ if hx : (marginalX π).weights x = 0 then StdSimplex.single x
    else mkSimplex (fun z ↦ π.weights (x, z) / (marginalX π).weights x)
      (fun z ↦ div_nonneg (π.weights_nonneg _) ((marginalX π).weights_nonneg x))
      (by
        rw [← Finset.sum_div, ← marginalX_apply π x]
        exact div_self hx)

lemma obsCondDist_apply_of_pos {Ω : Type*} [Fintype Ω]
    {π : JointDist Ω Ω} {x : Ω} (hx : 0 < (marginalX π).weights x) (z : Ω) :
    (obsCondDist π x).weights z = π.weights (x, z) / (marginalX π).weights x := by
  rw [obsCondDist]
  split_ifs with h0
  · exact (ne_of_gt hx h0).elim
  · exact mkSimplex_weights _ _ _ z

/-- An observed distribution `\pi \in \mathcal{J}(\Omega, \Omega)` is a perfect channel if
`\pi(X = x, Z = z) = 0` for all `x \neq z`. -/
def IsPerfectChannel {Ω : Type*} (π : JointDist Ω Ω) : Prop :=
  ∀ x z : Ω, x ≠ z → π.weights (x, z) = 0

lemma isPerfectChannel_def {Ω : Type*} (π : JointDist Ω Ω) :
    IsPerfectChannel π ↔ ∀ x z : Ω, x ≠ z → π.weights (x, z) = 0 :=
  Iff.rfl

/-- The positive support `\sigma(\mu) = \{(x, u) \in \Omega \times \Gamma : \mu_{x, u} > 0\}`
of `\mu \in \mathcal{J}(\Omega, \Gamma)`. -/
def supportSet {Ω Γ : Type*} (μ : JointDist Ω Γ) : Set (Ω × Γ) :=
  {p | 0 < μ.weights p}

lemma supportSet_def {Ω Γ : Type*} (μ : JointDist Ω Γ) :
    supportSet μ = {p | 0 < μ.weights p} :=
  rfl

@[simp]
lemma mem_supportSet_iff {Ω Γ : Type*} {μ : JointDist Ω Γ} {p : Ω × Γ} :
    p ∈ supportSet μ ↔ 0 < μ.weights p :=
  Iff.rfl

/-- The polytope face `\Sigma_S` of joint distributions with `X`-marginal `\pi_X` and support
contained in `S`. -/
def sigmaSet {Ω Γ : Type*} (π : JointDist Ω Ω) (S : Set (Ω × Γ)) : Set (JointDist Ω Γ) :=
  {μ | (∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x) ∧ supportSet μ ⊆ S}

lemma sigmaSet_def {Ω Γ : Type*} (π : JointDist Ω Ω) (S : Set (Ω × Γ)) :
    sigmaSet π S =
      {μ | (∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x) ∧ supportSet μ ⊆ S} :=
  rfl

@[simp]
lemma mem_sigmaSet_iff {Ω Γ : Type*} {π : JointDist Ω Ω} {S : Set (Ω × Γ)}
    {μ : JointDist Ω Γ} :
    μ ∈ sigmaSet π S ↔
      (∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x) ∧ supportSet μ ⊆ S :=
  Iff.rfl

/-- The conditional polytope `N_S` of conditional distributions concentrated on `z = x`
whenever `(x, u) \in S`. -/
def nuSet {Ω Γ : Type*} [DecidableEq Ω] (S : Set (Ω × Γ)) : Set (CondDist Ω (Γ × Ω)) :=
  {ν | ∀ x : Ω, ∀ u : Γ, (x, u) ∈ S → ∀ z : Ω, (ν (u, x)).weights z = if z = x then 1 else 0}

lemma nuSet_def {Ω Γ : Type*} [DecidableEq Ω] (S : Set (Ω × Γ)) :
    nuSet S =
      {ν | ∀ x : Ω, ∀ u : Γ, (x, u) ∈ S →
        ∀ z : Ω, (ν (u, x)).weights z = if z = x then 1 else 0} :=
  rfl

@[simp]
lemma mem_nuSet_iff {Ω Γ : Type*} [DecidableEq Ω] {S : Set (Ω × Γ)}
    {ν : CondDist Ω (Γ × Ω)} :
    ν ∈ nuSet S ↔
      ∀ x : Ω, ∀ u : Γ, (x, u) ∈ S → ∀ z : Ω, (ν (u, x)).weights z = if z = x then 1 else 0 :=
  Iff.rfl

/-- The image polytope `Q_S = \{\phi_{\mathrm{int}}(\mu, \nu) : \mu \in \Sigma_S, \nu \in N_S\}`. -/
noncomputable def polytopeSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) : Set (CondDist Ω Ω) :=
  {ζ | ∃ μ ∈ sigmaSet π S, ∃ ν ∈ nuSet S, intDist μ ν = ζ}

lemma polytopeSet_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) :
    polytopeSet π S = {ζ | ∃ μ ∈ sigmaSet π S, ∃ ν ∈ nuSet S, intDist μ ν = ζ} :=
  rfl

@[simp]
lemma mem_polytopeSet_iff {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    {π : JointDist Ω Ω} {S : Set (Ω × Γ)} {ζ : CondDist Ω Ω} :
    ζ ∈ polytopeSet π S ↔ ∃ μ ∈ sigmaSet π S, ∃ ν ∈ nuSet S, intDist μ ν = ζ :=
  Iff.rfl

/-- The graph support `S_f = \{(x, f(x)) : x \in \Omega\}` of a function `f : \Omega \to \Gamma`. -/
def fiberSet {Ω Γ : Type*} (f : Ω → Γ) : Set (Ω × Γ) :=
  {p | p.2 = f p.1}

lemma fiberSet_def {Ω Γ : Type*} (f : Ω → Γ) :
    fiberSet f = {p | p.2 = f p.1} :=
  rfl

@[simp]
lemma mem_fiberSet_iff {Ω Γ : Type*} {f : Ω → Γ} {p : Ω × Γ} :
    p ∈ fiberSet f ↔ p.2 = f p.1 :=
  Iff.rfl

/-- The polytope `Q_f = \phi_{\mathrm{int}}(\Sigma_{S_f}, N_{S_f})` indexed by
`f : \Omega \to \Gamma`. -/
noncomputable def fiberPolytope {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    (π : JointDist Ω Ω) (f : Ω → Γ) : Set (CondDist Ω Ω) :=
  polytopeSet π (fiberSet f)

lemma fiberPolytope_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    (π : JointDist Ω Ω) (f : Ω → Γ) :
    fiberPolytope π f = polytopeSet π (fiberSet f) :=
  rfl

/-- Extreme point `\mu^f \in \mathcal{J}(\Omega, \Gamma)` defined by
`(\mu^f)_{x, u} = \pi_X(x) \mathbf{1}_{u = f(x)}`. -/
noncomputable def muPoint {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (π : JointDist Ω Ω) (f : Ω → Γ) : JointDist Ω Γ :=
  mkSimplex (fun p ↦ if p.2 = f p.1 then (marginalX π).weights p.1 else 0)
    (fun p ↦ by
      by_cases h : p.2 = f p.1
      · simp only [h, ↓reduceIte]
        exact (marginalX π).weights_nonneg p.1
      · simp [h])
    (by
      simp only [Fintype.sum_prod_type]
      calc
        ∑ x : Ω, ∑ u : Γ, (if u = f x then (marginalX π).weights x else 0)
          = ∑ x : Ω, (marginalX π).weights x := by simp
        _ = 1 := (marginalX π).total_of_fintype)

@[simp]
lemma muPoint_apply {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (π : JointDist Ω Ω) (f : Ω → Γ) (x : Ω) (u : Γ) :
    (muPoint π f).weights (x, u) = if u = f x then (marginalX π).weights x else 0 :=
  mkSimplex_weights _ _ _ (x, u)

/-- Deterministic conditional distribution `\nu^g \in \mathcal{C}(\Omega \mid \Gamma \times \Omega)`
defined by `(\nu^g)_{(u, x), z} = \mathbf{1}_{z = g(x, u)}`. -/
noncomputable def nuPoint {Ω Γ : Type*} (g : Ω × Γ → Ω) : CondDist Ω (Γ × Ω) :=
  fun p ↦ StdSimplex.single (g (p.2, p.1))

@[simp]
lemma nuPoint_apply {Ω Γ : Type*} [DecidableEq Ω] (g : Ω × Γ → Ω) (u : Γ) (x z : Ω) :
    (nuPoint g (u, x)).weights z = if z = g (x, u) then 1 else 0 := by
  simp [nuPoint, Finsupp.single_apply, eq_comm]

/-- A diagonal functional weight vector `\ell : \Omega \to \mathbb{R}` has nonnegative entries
`\ell_x \ge 0` and acts on `\zeta \in \mathcal{C}(\Omega \mid \Omega)` via
`L(\zeta) = \sum_{x \in \Omega} \ell_x \zeta(x)(x)`. -/
def IsDiagonalFunctional {Ω : Type*} (ℓ : Ω → ℝ) : Prop :=
  ∀ x : Ω, 0 ≤ ℓ x

/-- The support `\mathrm{supp}(L) = \{x \in \Omega : \ell_x > 0\}` of a diagonal functional. -/
noncomputable def diagSupp {Ω : Type*} [Fintype Ω] (ℓ : Ω → ℝ) : Finset Ω :=
  by classical exact Finset.univ.filter fun x ↦ 0 < ℓ x

lemma mem_diagSupp_iff {Ω : Type*} [Fintype Ω] {ℓ : Ω → ℝ} {x : Ω} :
    x ∈ diagSupp ℓ ↔ 0 < ℓ x := by
  classical
  simp [diagSupp]

/-- An interventional distribution `\zeta \in \mathcal{C}(\Omega \mid \Omega)` is independent of `X`
if `\zeta(Z = z \mid \mathrm{do}(X = x)) = \zeta(Z = z \mid \mathrm{do}(X = x'))` for all
`x, x', z \in \Omega`. -/
def IsIndependentOfX {Ω : Type*} (ζ : CondDist Ω Ω) : Prop :=
  ∀ x x' z : Ω, (ζ x).weights z = (ζ x').weights z

/-- Intended-domain inhabitation witness: on `Fin 2`, the uniform diagonal joint distribution
belongs to a nonempty `compatibleModels` set. -/
noncomputable def witnessUniformDiagJoint : JointDist (Fin 2) (Fin 2) :=
  mkSimplex (fun p ↦ if p.1 = p.2 then (1 / 2 : ℝ) else 0)
    (fun p ↦ by
      by_cases h : p.1 = p.2 <;> simp [h])
    (by simp [Fintype.sum_prod_type])

lemma exists_compatibleModels_fin_two :
    ∃ (π : JointDist (Fin 2) (Fin 2)) (μ : JointDist (Fin 2) (Fin 2))
      (ν : CondDist (Fin 2) (Fin 2 × Fin 2)),
      (μ, ν) ∈ compatibleModels π := by
  let μ := witnessUniformDiagJoint
  let ν : CondDist (Fin 2) (Fin 2 × Fin 2) := fun p ↦ StdSimplex.single p.2
  exact ⟨obsDist μ ν, μ, ν, rfl⟩

end Marginals

end Papers.arxiv_2103_02834
