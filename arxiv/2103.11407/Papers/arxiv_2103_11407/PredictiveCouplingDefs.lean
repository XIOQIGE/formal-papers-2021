module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.UnseenPredictive

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Split Maps, Coupling Kernels, and Slice Disintegrations for Multi-Group Prediction

Shared definitions and lemmas for multi-group `(M_{j₀} + 1)` and `(J + 1)` Bayes predictive
couplings: customer/group split-join measurable maps, `coupledSubclusterLaw` probability and
measurability API, `groupPredictiveCouplingKernel`, Laplace determination on split triples, and the
shared slice disintegration onto observed cluster counts and posterior base CRM.

## Main declarations

- Split/join maps: `splitCustomerZ`, `joinCustomerZ`, `splitGroupZ`, `joinGroupZ`,
  `lintegral_sum_splitCustomerZ`, `lintegral_sum_splitGroupZ`.
- Subcluster coupling API: `measurable_coupledBaseCRM_sub`, `measurable_coupledIBP_sub`,
  `isProbabilityMeasure_coupledSubclusterLaw`, `ae_isFiniteMeasure_coupledBaseCRM_sub`,
  `measure_hibp_split_eq_of_joint_laplaceFunctional_eq`, `map_infinitePi_sigma_emb`,
  `coupledSubclusterLaw_slice_midProj_eq`.
- Customer predictive coupling kernel: `groupPredictiveCouplingKernel`,
  `groupPredictiveCouplingKernel_apply`, `isMarkovKernel_groupPredictiveCouplingKernel`.

## Source correspondence

Supports the multi-group Bayes predictive conditioning claims of Section 3.5 Proposition 3.5
(``) and Corollary 3.3 of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`)
under standard Lean axioms.

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

/-! ### Section 1: Customer-Split and Group-Split Maps -/

/-- Drops the last customer of group `j₀`, splitting
`∀ j, Fin (Function.update M j₀ (M j₀ + 1) j) → Measure X` into
`(∀ j, Fin (M j) → Measure X) × Measure X`. -/
def splitCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ} (M : Fin J → ℕ) (j₀ : Fin J)
    (Z : ∀ j : Fin J, Fin (Function.update M j₀ (M j₀ + 1) j) → Measure X) :
    (∀ j : Fin J, Fin (M j) → Measure X) × Measure X :=
  (fun j i ↦ if h : j = j₀ then Z j₀ (Fin.cast (by simp [h]) i.castSucc)
    else Z j (Fin.cast (by simp [h]) i),
    Z j₀ (Fin.cast (by simp) (Fin.last (M j₀))))

/-- Inverse of `splitCustomerZ`, appending a new `(M j₀ + 1)`-th customer process `Z_next` onto
group `j₀`. -/
def joinCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ} (M : Fin J → ℕ) (j₀ : Fin J)
    (p : (∀ j : Fin J, Fin (M j) → Measure X) × Measure X) (j : Fin J)
    (i : Fin (Function.update M j₀ (M j₀ + 1) j)) : Measure X :=
  if h : j = j₀ then Fin.snoc (α := fun _ ↦ Measure X) (p.1 j₀) p.2 (Fin.cast (by simp [h]) i)
  else p.1 j (Fin.cast (by simp [h]) i)

@[simp] theorem splitCustomerZ_joinCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) (j₀ : Fin J) (p : (∀ j : Fin J, Fin (M j) → Measure X) × Measure X) :
    splitCustomerZ M j₀ (joinCustomerZ M j₀ p) = p := by
  rcases p with ⟨Z, z⟩
  ext1
  · funext j i
    dsimp only [splitCustomerZ, joinCustomerZ]
    by_cases h : j = j₀
    · subst h
      simp only [↓reduceDIte]
      have hcast : Fin.cast (by simp : Function.update M j (M j + 1) j = M j + 1)
          (Fin.cast (by simp : M j + 1 = Function.update M j (M j + 1) j) i.castSucc) =
          i.castSucc := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
    · simp only [h, ↓reduceDIte]
      have hcast : Fin.cast (by simp [h])
          (Fin.cast (by simp [h] : M j = Function.update M j₀ (M j₀ + 1) j) i) = i :=
        Fin.ext rfl
      rw [hcast]
  · dsimp only [splitCustomerZ, joinCustomerZ]
    simp only [↓reduceDIte]
    have hcast : Fin.cast (by simp : Function.update M j₀ (M j₀ + 1) j₀ = M j₀ + 1)
        (Fin.cast (by simp : M j₀ + 1 = Function.update M j₀ (M j₀ + 1) j₀)
          (Fin.last (M j₀))) = Fin.last (M j₀) := Fin.ext rfl
    rw [hcast, Fin.snoc_last]

@[simp] theorem joinCustomerZ_splitCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) (j₀ : Fin J)
    (Z : ∀ j : Fin J, Fin (Function.update M j₀ (M j₀ + 1) j) → Measure X) :
    joinCustomerZ M j₀ (splitCustomerZ M j₀ Z) = Z := by
  funext j i
  dsimp only [joinCustomerZ, splitCustomerZ]
  by_cases h : j = j₀
  · subst h
    simp only [↓reduceDIte]
    let i' : Fin (M j + 1) := Fin.cast (by simp) i
    change Fin.snoc (α := fun _ ↦ Measure X)
      (fun l : Fin (M j) ↦ Z j (Fin.cast (by simp) l.castSucc))
      (Z j (Fin.cast (by simp) (Fin.last (M j)))) i' = Z j i
    have hi : i = Fin.cast (by simp) i' := Fin.ext rfl
    rw [hi]
    induction i' using Fin.lastCases with
    | last => simp
    | cast l => simp
  · simp only [h, ↓reduceDIte]
    exact congrArg (Z j) (Fin.ext rfl)

@[fun_prop] theorem measurable_splitCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) (j₀ : Fin J) :
    Measurable (splitCustomerZ (X := X) M j₀) := by
  refine (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_).prodMk ?_
  · by_cases h : j = j₀
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_pi_apply j₀)
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_pi_apply j)
  · exact (measurable_pi_apply _).comp (measurable_pi_apply j₀)

@[fun_prop] theorem measurable_joinCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) (j₀ : Fin J) :
    Measurable (joinCustomerZ (X := X) M j₀) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [joinCustomerZ]
  by_cases h : j = j₀
  · simp only [h, ↓reduceDIte]
    let i' : Fin (M j₀ + 1) := Fin.cast (by simp [h]) i
    change Measurable fun p : (∀ j : Fin J, Fin (M j) → Measure X) × Measure X ↦
      Fin.snoc (α := fun _ ↦ Measure X) (p.1 j₀) p.2 i'
    induction i' using Fin.lastCases with
    | last => simpa using measurable_snd
    | cast l =>
      simp_rw [Fin.snoc_castSucc]
      exact (measurable_pi_apply l).comp ((measurable_pi_apply j₀).comp measurable_fst)
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)

/-- Rewrites the sum of customer `lintegral`s across `splitCustomerZ` using `joinCustomerZ` on
test functions `(f, g)` (in `Measure X` carrier, specializing `joinCustomerZ` cleanly). -/
theorem lintegral_sum_splitCustomerZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) (j₀ : Fin J) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (Z : ∀ j : Fin J, Fin (Function.update M j₀ (M j₀ + 1) j) → Measure X) :
    (∑ j : Fin J, ∑ i : Fin (M j), ∫⁻ x, f j i x ∂(splitCustomerZ M j₀ Z).1 j i) +
        ∫⁻ x, g x ∂(splitCustomerZ M j₀ Z).2 =
      ∑ j : Fin J, ∑ i : Fin (Function.update M j₀ (M j₀ + 1) j),
        ∫⁻ x,
          (if h : j = j₀ then
              Fin.snoc (α := fun _ ↦ X → ℝ≥0∞) (f j₀) g (Fin.cast (by simp [h]) i)
            else f j (Fin.cast (by simp [h]) i)) x ∂Z j i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hne : (∑ j ∈ Finset.univ.erase j₀,
      ∑ i : Fin (M j), ∫⁻ x, f j i x ∂(splitCustomerZ M j₀ Z).1 j i) =
      ∑ j ∈ Finset.univ.erase j₀,
        ∑ i : Fin (Function.update M j₀ (M j₀ + 1) j),
          ∫⁻ x,
            (if h : j = j₀ then
                Fin.snoc (α := fun _ ↦ X → ℝ≥0∞) (f j₀) g (Fin.cast (by simp [h]) i)
              else f j (Fin.cast (by simp [h]) i)) x ∂Z j i := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne0 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hm : Function.update M j₀ (M j₀ + 1) j = M j := by simp [hne0]
    refine Fintype.sum_equiv (finCongr hm.symm) _ _ fun i ↦ ?_
    simp [splitCustomerZ, hne0, finCongr]
  rw [add_right_comm, hne]
  congr 1
  have hm0 : Function.update M j₀ (M j₀ + 1) j₀ = M j₀ + 1 := by simp
  symm
  rw [Fintype.sum_equiv (finCongr hm0) _
    (fun i : Fin (M j₀ + 1) ↦
      ∫⁻ x, Fin.snoc (α := fun _ ↦ X → ℝ≥0∞) (f j₀) g i x ∂Z j₀ (Fin.cast hm0.symm i))
    fun i ↦ by
      simp only [↓reduceDIte, finCongr, Equiv.coe_fn_mk]
      congr 1,
    Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [splitCustomerZ]
  · simp [splitCustomerZ]

/-- Extracts the `(J, Fin.snoc M 1)` unseen-group split
`(fun j : Fin J ↦ Z j.castSucc, Z (Fin.last J) 0)` across a `(J + 1)`-group HIBP sample. -/
def splitGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ} (M : Fin J → ℕ)
    (Z : ∀ j : Fin (J + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) j) → Measure X) :
    (∀ j : Fin J, Fin (M j) → Measure X) × Measure X :=
  (fun j i ↦
    Z j.castSucc (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) j).symm i),
    Z (Fin.last J)
      (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) (p := M) (x := 1)).symm (0 : Fin 1)))

/-- Inverse of `splitGroupZ`, appending a single-customer unseen group `Z_new` at `Fin.last J`. -/
def joinGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ} (M : Fin J → ℕ)
    (p : (∀ j : Fin J, Fin (M j) → Measure X) × Measure X)
    (j : Fin (J + 1)) : Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) j) → Measure X :=
  Fin.snoc (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → Measure X)
    (fun l i ↦ p.1 l (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) l) i))
    (fun _ ↦ p.2) j

@[simp] theorem splitGroupZ_joinGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ} (M : Fin J → ℕ)
    (p : (∀ j : Fin J, Fin (M j) → Measure X) × Measure X) :
    splitGroupZ M (joinGroupZ M p) = p := by
  rcases p with ⟨Z, z⟩
  ext1
  · funext j i
    dsimp only [splitGroupZ, joinGroupZ]
    rw [Fin.snoc_castSucc]; simp
  · dsimp only [splitGroupZ, joinGroupZ]
    rw [Fin.snoc_last]

@[simp] theorem joinGroupZ_splitGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ} (M : Fin J → ℕ)
    (Z : ∀ j : Fin (J + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) j) → Measure X) :
    joinGroupZ M (splitGroupZ M Z) = Z := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    funext i
    dsimp only [joinGroupZ, splitGroupZ]
    rw [Fin.snoc_last]
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) (Fin.last J) = 1 :=
      Fin.snoc_last (α := fun _ ↦ ℕ) (p := M) (x := (1 : ℕ))
    exact congrArg (Z (Fin.last J)) (Fin.ext (by
      simp only [Fin.val_cast, Fin.coe_ofNat_eq_mod, Nat.zero_mod]
      omega))
  | cast l =>
    funext i
    dsimp only [joinGroupZ, splitGroupZ]
    rw [Fin.snoc_castSucc]
    exact congrArg (Z l.castSucc) (Fin.ext rfl)

@[fun_prop] theorem measurable_splitGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) : Measurable (splitGroupZ (X := X) M) := by
  refine (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_).prodMk ?_
  · exact (measurable_pi_apply _).comp (measurable_pi_apply j.castSucc)
  · exact (measurable_pi_apply
      (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) (p := M) (x := 1)).symm (0 : Fin 1))).comp
      (measurable_pi_apply (Fin.last J))

@[fun_prop] theorem measurable_joinGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) : Measurable (joinGroupZ (X := X) M) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  induction j using Fin.lastCases with
  | last =>
    refine measurable_pi_iff.mpr fun _ ↦ ?_
    dsimp only [joinGroupZ]; simp_rw [Fin.snoc_last]; exact measurable_snd
  | cast l =>
    refine measurable_pi_iff.mpr fun i ↦ ?_
    dsimp only [joinGroupZ]; simp_rw [Fin.snoc_castSucc]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply l).comp measurable_fst)

/-- Rewrites the sum of customer `lintegral`s across `splitGroupZ`. -/
theorem lintegral_sum_splitGroupZ {X : Type*} [MeasurableSpace X] {J : ℕ}
    (M : Fin J → ℕ) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (Z : ∀ j : Fin (J + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) j) → Measure X) :
    (∑ j : Fin J, ∑ i : Fin (M j), ∫⁻ x, f j i x ∂(splitGroupZ M Z).1 j i) +
        ∫⁻ x, g x ∂(splitGroupZ M Z).2 =
      ∑ j : Fin (J + 1), ∑ i : Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) j),
        ∫⁻ x, (Fin.snoc (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
          (fun l u ↦ f l
            (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) l) u))
          (fun _ ↦ g) j i) x ∂Z j i := by
  symm
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) j
    refine Fintype.sum_equiv (finCongr hm) _ _ fun i ↦ ?_
    dsimp only [splitGroupZ]
    rw [Fin.snoc_castSucc]; simp [finCongr]
  · have hm := Fin.snoc_last (α := fun _ ↦ ℕ) (p := M) (x := 1)
    rw [Fintype.sum_equiv (finCongr hm) _
      (fun i : Fin 1 ↦ ∫⁻ x,
        Fin.snoc (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
          (fun l u ↦ f l
            (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) l) u))
          (fun _ ↦ g) (Fin.last J) (Fin.cast hm.symm i) x
        ∂Z (Fin.last J) (Fin.cast hm.symm i))
      fun i ↦ by simp [finCongr], Fin.sum_univ_one]
    dsimp only [splitGroupZ]
    have hlast := Fin.snoc_last
      (α := fun k ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) M (1 : ℕ) k) → X → ℝ≥0∞)
      (p := fun l u ↦ f l (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := M) (x := 1) l) u))
      (x := fun _ ↦ g)
    rw [hlast]

/-! ### Section 2: Subcluster Coupling API, Kernel, and Slice Disintegration -/

private lemma measurable_smul_dirac_pc {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma measurable_sum_range_fun_pc {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [AddCommMonoid G] [MeasurableAdd₂ G] {N : Ω → ℕ} (hN : Measurable N)
    {g : ℕ → Ω → G} (hg : ∀ k, Measurable (g k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω), g k ω :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range p.1, g k p.2) fun n ↦ by
    dsimp only; exact Finset.measurable_sum (Finset.range n) fun k _ ↦ hg k).comp
    (hN.prodMk measurable_id)

private lemma measurable_sum_range_dirac_pc {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {N : Ω → ℕ} (hN : Measurable N) {M : Ω → ℕ → ℕ} (hM : ∀ k, Measurable (M · k))
    {A : Ω → ℕ → ℕ → ℝ≥0} (hA : ∀ k l, Measurable (A · k l))
    {Y : Ω → ℕ → X} (hY : ∀ k, Measurable (Y · k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω),
      (∑ l ∈ Finset.range (M ω k), (A ω k l : ℝ≥0∞)) • Measure.dirac (Y ω k) :=
  measurable_sum_range_fun_pc hN fun k ↦ measurable_smul_dirac_pc
    (measurable_sum_range_fun_pc (hM k) fun l ↦ measurable_coe_nnreal_ennreal.comp (hA k l))
    (hY k)

private lemma isFiniteMeasure_finset_dirac_pc {X : Type*} [MeasurableSpace X] {r : ℕ}
    (Y : ℕ → X) (L : ℕ → ℝ≥0) :
    IsFiniteMeasure (∑ k ∈ Finset.range r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) :=
  ⟨by
    rw [← Fin.sum_univ_eq_sum_range, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.coe_lt_top⟩

/-- Measurability of the coupled base CRM projection on the subcluster space of
`coupledSubclusterLaw`. -/
theorem measurable_coupledBaseCRM_sub {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} :
    Measurable fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
      coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2) := by
  simp_rw [coupledBaseCRM_def]
  have hm_base : Measurable fun p : ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))) ↦
      ∑ k ∈ Finset.range p.1, ((p.2.2.1 k).2 : ℝ≥0∞) • Measure.dirac (p.2.1 k) :=
    measurable_sum_range_fun_pc measurable_fst fun k ↦
      measurable_smul_dirac_pc
        (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp ((measurable_pi_apply k).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  exact measurable_fst.add (hm_base.comp measurable_snd)

/-- Measurability of the coupled IBP projection on the subcluster space of
`coupledSubclusterLaw`. -/
theorem measurable_coupledIBP_sub {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} :
    Measurable fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
      coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2 := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
  simp_rw [coupledIBP_def]
  exact measurable_sum_range_dirac_pc (measurable_fst.comp measurable_snd)
    (fun k ↦ (measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    (fun k l ↦ (measurable_pi_apply i).comp ((measurable_pi_apply (k, l)).comp
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))))
    (fun k ↦ (measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))

/-- Every `coupledSubclusterLaw G₀ τ₀ ν G M` (together with its normalized factor measures) is a
probability measure under the standard Lévy and rate conditions. -/
theorem isProbabilityMeasure_coupledSubclusterLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) ∧
      IsProbabilityMeasure (coupledMarkArrayLaw ν G M) ∧
      IsProbabilityMeasure ((G₀ Set.univ)⁻¹ • G₀) ∧
      IsProbabilityMeasure ((mtpTotalRate τ₀
        (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal))⁻¹ •
        activeBaseClusterJoint τ₀ fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal) := by
  let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
  let κ : ℝ≥0 := ∑ j, ψ j
  let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
  let J_law : Measure ((Fin J → ℕ) × ℝ≥0) := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  have hG0 : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  have hJ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  have _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  have hMark : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := by
    rw [coupledMarkArrayLaw_def]; infer_instance
  have hSub : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := by
    rw [coupledSubclusterLaw_def]; infer_instance
  exact ⟨hSub, hMark, hG0, hJ⟩

/-- Almost surely under `coupledSubclusterLaw G₀ τ₀ ν G M`, `coupledBaseCRM` is a finite measure. -/
theorem ae_isFiniteMeasure_coupledBaseCRM_sub {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    ∀ᵐ ω ∂coupledSubclusterLaw G₀ τ₀ ν G M,
      IsFiniteMeasure (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)) := by
  obtain ⟨_, hMark, hG0, hJ⟩ :=
    isProbabilityMeasure_coupledSubclusterLaw G₀ hG₀ τ₀ ν G M hψ hmtp0 hmtptop
  let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
  let κ : ℝ≥0 := ∑ j, ψ j
  let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
  let _ : IsProbabilityMeasure
      ((poissonMeasure rate).prod ((Measure.infinitePi fun _ : ℕ ↦ (G₀ Set.univ)⁻¹ • G₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦
          (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ).prod
          (coupledMarkArrayLaw ν G M)))) :=
    inferInstance
  have hmSet : MeasurableSet {B : Measure X | IsFiniteMeasure B} := by
    rw [show {B : Measure X | IsFiniteMeasure B} =
      (fun B : Measure X ↦ B Set.univ) ⁻¹' Iio ∞ from Set.ext fun B ↦ isFiniteMeasure_iff B]
    exact (Measure.measurable_coe MeasurableSet.univ) measurableSet_Iio
  have h_tau : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂tiltedLevyMeasure τ₀ κ < ∞ := by
    simpa [mtpTotalRate_def] using mtpTotalRate_tiltedLevyMeasure_lt_top τ₀ hτ₀ κ 1
  have hfst : ∀ᵐ ω ∂coupledSubclusterLaw G₀ τ₀ ν G M, IsFiniteMeasure ω.1 := by
    rw [← ae_map_iff measurable_fst.aemeasurable hmSet, coupledSubclusterLaw_def]
    change ∀ᵐ B ∂((crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod _).fst, IsFiniteMeasure B
    rw [Measure.fst_prod]
    exact ae_isFiniteMeasure_crmLaw (tiltedLevyMeasure τ₀ κ) G₀ h_tau
  refine hfst.mono fun ω hω1 ↦ ?_
  rw [coupledBaseCRM_def]
  let _ : IsFiniteMeasure ω.1 := hω1
  let _ : IsFiniteMeasure (∑ k ∈ Finset.range ω.2.1,
      ((ω.2.2.2.1 k).2 : ℝ≥0∞) • Measure.dirac (ω.2.2.1 k)) :=
    isFiniteMeasure_finset_dirac_pc ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)
  infer_instance

/-- Giry-measurable Markov kernel sampling `Z_{j₀}^{(M_{j₀} + 1)}` on the subcluster space of
`coupledSubclusterLaw`, combining an independent fresh post-thinned IBP draw given
`coupledBaseCRM` with i.i.d. `(groupJumpPosteriorKernel ...).bind (G j₀)` jump draws over all
`(k, l) : ℕ × ℕ`. -/
def groupPredictiveCouplingKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J) :
    Kernel (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) (Measure X) where
  toFun ω :=
    let B₀ := coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)
    ((((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1 B₀).map
        (fun z ↦ z 0)).prod
      (Measure.infinitePi fun p : ℕ × ℕ ↦
        (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (ω.2.2.2.2 j₀ p)).bind (G j₀))).map
      (fun r ↦ r.1 + ∑ k ∈ Finset.range ω.2.1,
        (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
          Measure.dirac (ω.2.2.1 k)))
  measurable' := by
    let Ω_sub := Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))
    let K₁ : Kernel Ω_sub (Measure X) :=
      ((ibpKernel (X := X) (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1).map
        (fun z ↦ z 0)).comap
        (fun ω : Ω_sub ↦ coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
        measurable_coupledBaseCRM_sub
    let K_post : Kernel (Fin (M j₀) → ℝ≥0) ℝ≥0 :=
      (G j₀).comp (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀))
    let K₂ : Kernel Ω_sub (ℕ × ℕ → ℝ≥0) :=
      { toFun := fun ω ↦ Measure.infinitePi fun p : ℕ × ℕ ↦ K_post (ω.2.2.2.2 j₀ p)
        measurable' := by
          let q (p : ℕ × ℕ) (ω : Ω_sub) : ProbabilityMeasure ℝ≥0 :=
            ⟨K_post (ω.2.2.2.2 j₀ p), inferInstance⟩
          have hq (p : ℕ × ℕ) : Measurable (q p) :=
            (K_post.measurable.comp ((measurable_pi_apply p).comp ((measurable_pi_apply j₀).comp
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
                measurable_snd)))))).subtype_mk
          exact TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hq) }
    have _ : IsMarkovKernel K₂ := ⟨fun ω ↦ by
      change IsProbabilityMeasure (Measure.infinitePi fun p : ℕ × ℕ ↦ K_post (ω.2.2.2.2 j₀ p))
      infer_instance⟩
    let Φ : Ω_sub × (Measure X × (ℕ × ℕ → ℝ≥0)) → Measure X := fun q ↦
      q.2.1 + ∑ k ∈ Finset.range q.1.2.1,
        (∑ l ∈ Finset.range ((q.1.2.2.2.1 k).1 j₀), (q.2.2 (k, l) : ℝ≥0∞)) •
          Measure.dirac (q.1.2.2.1 k)
    have hΦ : Measurable Φ :=
      (measurable_fst.comp measurable_snd).add
        (measurable_sum_range_dirac_pc (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (fun k ↦ (measurable_pi_apply j₀).comp (measurable_fst.comp ((measurable_pi_apply k).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
              (measurable_snd.comp measurable_fst)))))))
          (fun k l ↦ (measurable_pi_apply (k, l)).comp (measurable_snd.comp measurable_snd))
          (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp
            (measurable_snd.comp measurable_fst)))))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (ω : Ω_sub) :
        ((((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1
            (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))).map
              (fun z ↦ z 0)).prod
          (Measure.infinitePi fun p : ℕ × ℕ ↦
            (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
              (ω.2.2.2.2 j₀ p)).bind (G j₀))).map
          (fun r ↦ r.1 + ∑ k ∈ Finset.range ω.2.1,
            (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
              Measure.dirac (ω.2.2.1 k))) S =
          ∫⁻ q, S.indicator 1 (Φ (ω, q)) ∂((K₁ ×ₖ K₂) ω) := by
      have hK : (K₁ ×ₖ K₂) ω =
          ((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1
            (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))).map
              (fun z ↦ z 0)).prod
            (Measure.infinitePi fun p : ℕ × ℕ ↦
              (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                (ω.2.2.2.2 j₀ p)).bind (G j₀)) := by
        rw [Kernel.prod_apply]
        dsimp only [K₁, K₂, K_post]
        rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1))]
        rfl
      have hfp : Measurable (Φ ∘ Prod.mk ω) := hΦ.comp measurable_prodMk_left
      rw [← hK]
      change (Measure.map (Φ ∘ Prod.mk ω) ((K₁ ×ₖ K₂) ω)) S = _
      rw [Measure.map_apply hfp hS, ← lintegral_indicator_one (hfp hS)]; rfl
    simp_rw [heq]
    exact ((measurable_const.indicator hS).comp hΦ).lintegral_kernel_prod_right'

/-- Evaluation of `groupPredictiveCouplingKernel`. -/
@[simp, grind =] theorem groupPredictiveCouplingKernel_apply {X : Type*} [MeasurableSpace X]
    {J : ℕ} (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J)
    (ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) :
    groupPredictiveCouplingKernel ν G M j₀ ω =
      ((((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1
          (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))).map
            (fun z ↦ z 0)).prod
        (Measure.infinitePi fun p : ℕ × ℕ ↦
          (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (ω.2.2.2.2 j₀ p)).bind (G j₀))).map
        (fun r ↦ r.1 + ∑ k ∈ Finset.range ω.2.1,
          (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
            Measure.dirac (ω.2.2.1 k))) := (rfl)

/-- `groupPredictiveCouplingKernel` is a Markov kernel. -/
instance isMarkovKernel_groupPredictiveCouplingKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J) :
    IsMarkovKernel (groupPredictiveCouplingKernel (X := X) ν G M j₀) := by
  refine ⟨fun ω ↦ ?_⟩
  rw [groupPredictiveCouplingKernel_apply]
  have hm : Measurable fun r : Measure X × (ℕ × ℕ → ℝ≥0) ↦
      r.1 + ∑ k ∈ Finset.range ω.2.1,
        (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
          Measure.dirac (ω.2.2.1 k) :=
    measurable_fst.add (Finset.measurable_sum (Finset.range ω.2.1) fun k _ ↦
      measurable_smul_dirac_pc
        (Finset.measurable_sum (Finset.range ((ω.2.2.2.1 k).1 j₀)) fun l _ ↦
          measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply (k, l)).comp measurable_snd))
        measurable_const)
  have _ : IsProbabilityMeasure
      ((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1
        (coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))).map (fun z ↦ z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
  have _ (p : ℕ × ℕ) : IsProbabilityMeasure
      ((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (ω.2.2.2.2 j₀ p)).bind (G j₀)) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (G j₀).measurable.aemeasurable]; simp⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Joint Laplace determinacy on `(B₀, (Z, z_next))` triples. -/
theorem measure_hibp_split_eq_of_joint_laplaceFunctional_eq {X : Type*} [MeasurableSpace X]
    {J : ℕ} {M : Fin J → ℕ}
    {P Q : Measure (Measure X × ((∀ j : Fin J, Fin (M j) → Measure X) × Measure X))}
    [IsFiniteMeasure P]
    (h : ∀ (f₀ : X → ℝ≥0∞) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞) (g : X → ℝ≥0∞),
      Measurable f₀ → (∀ j i, Measurable (f j i)) → Measurable g →
      ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2.1 j i +
          ∫⁻ x, g x ∂p.2.2) : ℝ≥0∞) ∂P =
        ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2.1 j i +
          ∫⁻ x, g x ∂p.2.2) : ℝ≥0∞) ∂Q) :
    P = Q := by
  let idx := Option (Option (Σ j : Fin J, Fin (M j)))
  let toOpt : Measure X × ((∀ j : Fin J, Fin (M j) → Measure X) × Measure X) →
      idx → Measure X := fun p o ↦ match o with
    | none => p.1
    | some none => p.2.2
    | some (some s) => p.2.1 s.1 s.2
  let fromOpt : (idx → Measure X) →
      Measure X × ((∀ j : Fin J, Fin (M j) → Measure X) × Measure X) :=
    fun W ↦ (W none, (fun j i ↦ W (some (some ⟨j, i⟩)), W (some none)))
  have hto : Measurable toOpt := measurable_pi_iff.mpr fun o ↦ by
    rcases o with _ | (_ | s)
    · exact measurable_fst
    · exact measurable_snd.comp measurable_snd
    · exact (measurable_pi_apply s.2).comp
        ((measurable_pi_apply s.1).comp (measurable_fst.comp measurable_snd))
  have hfrom : Measurable fromOpt := by fun_prop
  have hinv : fromOpt ∘ toOpt = id := rfl
  let e := Fintype.equivFin idx
  have hmap : P.map toOpt = Q.map toOpt := by
    let toF (W : idx → Measure X) k := W (e.symm k)
    let fromF (U : Fin (Fintype.card idx) → Measure X) o := U (e o)
    have htF : Measurable toF := by fun_prop
    have hfF : Measurable fromF := by fun_prop
    have hlF : fromF ∘ toF = id := by funext W o; dsimp [fromF, toF]; rw [e.symm_apply_apply]
    have hF : (P.map toOpt).map toF = (Q.map toOpt).map toF :=
      map_pi_eq_of_joint_laplaceFunctional_eq htF.aemeasurable htF.aemeasurable fun hTest hh ↦ by
        have hsum (p : Measure X × ((∀ j : Fin J, Fin (M j) → Measure X) × Measure X)) :
            (∑ k, ∫⁻ x, hTest k x ∂toOpt p (e.symm k)) =
              ∫⁻ x, hTest (e none) x ∂p.1 +
                (∑ j, ∑ i, ∫⁻ x, hTest (e (some (some ⟨j, i⟩))) x ∂p.2.1 j i) +
                ∫⁻ x, hTest (e (some none)) x ∂p.2.2 := by
          rw [← Equiv.sum_comp e fun k ↦ ∫⁻ x, hTest k x ∂toOpt p (e.symm k), Fintype.sum_option,
            Fintype.sum_option, Fintype.sum_sigma]
          simp only [Equiv.symm_apply_apply]; ring
        rw [lintegral_map (by fun_prop) hto, lintegral_map (by fun_prop) hto]
        simpa only [toF, Function.comp_apply, hsum] using
          h (hTest (e none)) (fun j i ↦ hTest (e (some (some ⟨j, i⟩))))
            (hTest (e (some none))) (hh _) (fun j i ↦ hh _) (hh _)
    rw [← Measure.map_id (μ := P.map toOpt), ← Measure.map_id (μ := Q.map toOpt), ← hlF,
      ← Measure.map_map hfF htF, ← Measure.map_map hfF htF, hF]
  rw [← Measure.map_id (μ := P), ← Measure.map_id (μ := Q), ← hinv,
    ← Measure.map_map hfrom hto, ← Measure.map_map hfrom hto, hmap]

private lemma map_infinitePi_injective_pc {ι ι' β : Type*} [Fintype ι']
    [MeasurableSpace β] (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι' → ι) (hf : Function.Injective f) :
    (Measure.infinitePi μ).map (fun x i' ↦ x (f i')) = Measure.pi fun i' ↦ μ (f i') := by
  classical
  have hm : Measurable fun (x : ι → β) i' ↦ x (f i') :=
    measurable_pi_iff.mpr fun i' ↦ measurable_pi_apply (f i')
  symm; refine Measure.pi_eq fun T hT ↦ ?_
  let S : Finset ι := Finset.univ.image f
  let T' (i : ι) : Set β := if h : ∃ i', f i' = i then T h.choose else Set.univ
  have hT' (i : ι) (_ : i ∈ S) : MeasurableSet (T' i) := by
    dsimp only [T']; split_ifs with h
    · exact hT h.choose
    · exact MeasurableSet.univ
  have hT'_eq (i' : ι') : T' (f i') = T i' := by
    dsimp only [T']
    have hex : ∃ j, f j = f i' := ⟨i', rfl⟩
    rw [dite_eq_left hex, hf hex.choose_spec]
  have hpre : (fun (x : ι → β) i' ↦ x (f i')) ⁻¹' Set.pi Set.univ T = Set.pi (S : Set ι) T' := by
    ext x; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Finset.mem_coe, S]
    constructor
    · intro hx i hi
      rcases Finset.mem_image.mp hi with ⟨i', _, rfl⟩
      rw [hT'_eq i']; exact hx i'
    · intro hx i'; rw [← hT'_eq i']
      exact hx (f i') (Finset.mem_image_of_mem f (Finset.mem_univ i'))
  rw [Measure.map_apply hm (.univ_pi hT), hpre, Measure.infinitePi_pi μ hT',
    Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
  exact Finset.prod_congr rfl fun i' _ ↦ by rw [hT'_eq i']

/-- Finite-sigma marginal projection of an infinite product measure along an injective
embedding `emb : (Σ k : Fin r, Fin (n k)) → ι`. -/
theorem map_infinitePi_sigma_emb {ι : Type*} {α : Type*}
    [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {r : ℕ} (n : Fin r → ℕ) (emb : (Σ k : Fin r, Fin (n k)) → ι)
    (hemb : Function.Injective emb) :
    (Measure.infinitePi μ).map (fun B k l ↦ B (emb ⟨k, l⟩)) =
      Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n k) ↦ μ (emb ⟨k, l⟩) := by
  have hm1 : Measurable fun (B : ι → α) (p : Σ k : Fin r, Fin (n k)) ↦ B (emb p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (emb p)
  have heq : (fun (B : ι → α) (k : Fin r) (l : Fin (n k)) ↦ B (emb ⟨k, l⟩)) =
      (MeasurableEquiv.piCurry (fun _ _ ↦ α)) ∘ (fun B p ↦ B (emb p)) := rfl
  have _ : ∀ (k : Fin r) (l : Fin (n k)), SigmaFinite (μ (emb ⟨k, l⟩)) := fun _ _ ↦ inferInstance
  rw [heq, ← Measure.map_map (MeasurableEquiv.piCurry _).measurable hm1,
    map_infinitePi_injective_pc μ emb hemb]
  exact (TauCeti.measurePreserving_piCurry
    (fun (k : Fin r) (l : Fin (n k)) ↦ μ (emb ⟨k, l⟩))).map_eq

/-- Shared slice projection of `coupledSubclusterLaw` onto `(obsProj, coupledBaseCRM)` restricted
to `{ξ = r ∧ ∀ k, X_k = fun j ↦ n j k}`. -/
theorem coupledSubclusterLaw_slice_midProj_eq {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) (∑ j, n j k))] :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    let S_sl : Set (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) :=
      {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}
    let midProj : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) →
        ((Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)) ×
          Measure X := fun ω ↦
      (((fun k : Fin r ↦ ω.2.2.1 k),
        fun j (k : Fin r) (l : Fin (n j k)) ↦ ω.2.2.2.2 j (k.val, l.val)),
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
    (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl).map midProj) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        ((posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst measurable_fst) := by
  intro ψ κ G0_bar rate S_sl midProj
  obtain ⟨_, hMark, hG0, _⟩ :=
    isProbabilityMeasure_coupledSubclusterLaw G₀ hG₀ τ₀ ν G M hψ hmtp0 hmtptop
  have _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  have _ : IsProbabilityMeasure G0_bar := hG0
  have _ : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := hMark
  let restrictA : (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) →
      (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :=
    fun A j k l ↦ A j (k.val, l.val)
  have hm_rA : Measurable restrictA :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun (k : Fin r) ↦
      measurable_pi_iff.mpr fun (l : Fin (n j k)) ↦
        (measurable_pi_apply (k.val, l.val)).comp (measurable_pi_apply j)
  have hslice := coupledSubclusterLaw_slice_eq_compProd_posteriorBaseCRM G₀ hG₀ τ₀ ν G M hψ n hn
    hmtp0 hmtptop
  have hcomp_mid : midProj = (Prod.map (Prod.map id restrictA) id) ∘
      fun ω ↦ (((fun k : Fin r ↦ ω.2.2.1 k), ω.2.2.2.2),
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)) := rfl
  have hmap_rA : (coupledMarkArrayLaw ν G M).map restrictA =
      Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
        jointTruncMarkMeasure (ν j) (G j) (M j) := by
    rw [coupledMarkArrayLaw_def, Measure.pi_map_pi fun j ↦ (measurable_pi_iff.mpr fun (k : Fin r) ↦
      measurable_pi_iff.mpr fun (l : Fin (n j k)) ↦
        measurable_pi_apply (k.val, l.val)).aemeasurable]
    refine congrArg Measure.pi (funext fun j ↦ ?_)
    exact map_infinitePi_sigma_emb (fun _ : ℕ × ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j))
      (n j) (fun p ↦ (p.1.val, p.2.val)) fun ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h ↦ by
        dsimp only at h
        obtain ⟨hk, hl⟩ := Prod.mk.inj h
        have hk' : k₁ = k₂ := Fin.ext hk
        subst hk'
        exact congrArg (Sigma.mk k₁) (Fin.ext hl)
  have hm_mid0 : Measurable fun ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))) ↦
      (((fun k : Fin r ↦ ω.2.2.1 k), ω.2.2.2.2),
        coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)) :=
    ((measurable_pi_iff.mpr fun k : Fin r ↦ (measurable_pi_apply (k : ℕ)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))).prodMk measurable_coupledBaseCRM_sub
  rw [hcomp_mid, ← Measure.map_map ((measurable_id.prodMap hm_rA).prodMap measurable_id)
    hm_mid0, hslice, Measure.compProd_smul_left,
    Measure.map_smul _ ((measurable_id.prodMap hm_rA).prodMap measurable_id).aemeasurable,
    Measure.compProd_smul_left]
  congr 1
  let Obs_n := (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
  let P_base := (Measure.pi fun _ : Fin r ↦ G0_bar).prod (coupledMarkArrayLaw ν G M)
  let K_crm : Kernel ((Fin r → X) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)) (Measure X) :=
    (posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst measurable_fst
  let _ : IsProbabilityMeasure P_base := inferInstance
  let P_obs := (Measure.pi fun _ : Fin r ↦ G0_bar).prod
    (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
      jointTruncMarkMeasure (ν j) (G j) (M j))
  let _ : IsProbabilityMeasure P_obs := inferInstance
  let _ : IsProbabilityMeasure ((P_base ⊗ₘ K_crm).map (Prod.map (Prod.map id restrictA) id)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_id.prodMap hm_rA).prodMap measurable_id).aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  rw [Measure.map_apply ((measurable_id.prodMap hm_rA).prodMap measurable_id) (hE.prod hF),
    Measure.compProd_apply (((measurable_id.prodMap hm_rA).prodMap measurable_id) (hE.prod hF)),
    Measure.compProd_apply_prod hE hF]
  have hpt (p : (Fin r → X) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)) :
      K_crm p (Prod.mk p ⁻¹' (Prod.map (Prod.map id restrictA) id ⁻¹' (E ×ˢ F))) =
        ((Prod.map id restrictA ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) *
          (posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k) p.1 F) := by
    by_cases hp : Prod.map id restrictA p ∈ E
    · have hpre : Prod.mk p ⁻¹' (Prod.map (Prod.map id restrictA) id ⁻¹' (E ×ˢ F)) = F := by
        ext B; simp [hp]
      rw [hpre, Set.indicator_of_mem (Set.mem_preimage.mpr hp), one_mul]
      rfl
    · have hpre : Prod.mk p ⁻¹' (Prod.map (Prod.map id restrictA) id ⁻¹' (E ×ˢ F)) = ∅ := by
        ext B; simp [hp]
      rw [hpre, measure_empty,
        Set.indicator_of_notMem (show p ∉ Prod.map id restrictA ⁻¹' E from hp), zero_mul]
  change ∫⁻ p,
      K_crm p (Prod.mk p ⁻¹' (Prod.map (Prod.map id restrictA) id ⁻¹' (E ×ˢ F))) ∂P_base = _
  simp_rw [hpt]
  rw [show (∫⁻ p, (Prod.map id restrictA ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
        posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k) p.1 F ∂P_base) =
      ∫⁻ p, E.indicator (fun q : Obs_n ↦
        posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k) q.1 F)
          (Prod.map id restrictA p) ∂P_base from
      lintegral_congr fun p ↦ by by_cases hp : Prod.map id restrictA p ∈ E <;> simp [hp],
    ← lintegral_map (f := fun q : Obs_n ↦
      E.indicator (fun q ↦ posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k) q.1 F) q)
    (((Kernel.measurable_coe (posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)) hF).comp
      measurable_fst).indicator hE) (measurable_id.prodMap hm_rA)]
  rw [show P_base.map (Prod.map id restrictA) = P_obs by
    dsimp only [P_base, P_obs]
    rw [← hmap_rA, ← Measure.map_prod_map _ _ measurable_id hm_rA, Measure.map_id],
    ← lintegral_indicator hE]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ E <;> simp [hq, Kernel.comap_apply]

end Papers.arxiv_2103_11407
