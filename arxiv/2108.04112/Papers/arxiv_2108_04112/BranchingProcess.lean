module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution
public import PaperLib.Probability.RandomWalk.LatticeWalk.LazyLocalLimit
public import Papers.arxiv_2108_04112.Model
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Multitype Multinomial Branching Processes and Diffusive Lattice Spreading

This module formalizes the inhomogeneous multitype multinomial branching process framework,
Proposition 3.1 (together with its counterexample and Many-to-One repair), and Lemma 3.2 from
Section 3 (``, L380–557) of Ivan Kryven and Rik Versendaal, *Giant
component in the configuration model under geometric constraints* (`arXiv:2108.04112`), under
standard Lean axioms:

1. **Inhomogeneous multitype multinomial branching processes and Many-to-One repair**:
   - `multitypeMultinomialStepPMF`, `multitypeMultinomialGenPMF`, `inhomogWalkPMF`, and
     `independentWalkHistPMF`, together with the multinomial bridge
     `toMeasure_map_multinomialCountPMF` to `TauCeti.Probability.multinomialMeasure`.
   - Counterexample `exists_prop_branching_process_rw_counterexample` refuting Proposition 3.1
     at generation `n = 2` (`1 / 729` vs `1 / 6561` at `2 · e_0`).
   - Exact single-root `n = 1` equality
     `multitypeMultinomialGenPMF_one_single_eq_independentWalkHistPMF` and the general-`n`
     Many-to-One first-moment identity `tsum_multitypeMultinomialGenPMF_count_eq`.
2. **Lazy lattice walk spreading lower bounds (``)**:
   - `exists_lazy_walk_spreading_prob` on `ℓ_1` spheres of radius `n` at time `n ^ 2` and `ℓ_1`
     balls of radius `√n` at time `n`.

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 3 ``, L380–557):
- Proposition 3.1 (``, L425–439): refuted at `n ≥ 2` by
  `exists_prop_branching_process_rw_counterexample`; repaired at `n = 1` by
  `multitypeMultinomialGenPMF_one_single_eq_independentWalkHistPMF` and in first moment by
  `tsum_multitypeMultinomialGenPMF_count_eq`.
- Lemma 3.2 (``, L471–481): `exists_lazy_walk_spreading_prob`.

## Formalization Notes

- Proposition 3.1 (``) is false for `n ≥ 2` due to ancestral
  correlations; repaired via Many-to-One first moments.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Inhomogeneous Multitype Multinomial Branching Process and Many-to-One -/

section MultitypePMF

private lemma tsum_pmfBind_mul {α β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' b : β, (p.bind f) b * g b = ∑' a : α, p a * ∑' b : β, f a b * g b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  exact tsum_congr fun a ↦ by rw [ENNReal.tsum_mul_left]

private lemma tsum_pmfMap_mul {α β : Type*} (h : α → β) (p : PMF α) (g : β → ℝ≥0∞) :
    ∑' b : β, (p.map h) b * g b = ∑' a : α, p a * g (h a) := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [tsum_comm]
  exact tsum_congr fun a ↦ by rw [tsum_eq_single (h a) (fun b hb ↦ by simp [hb])]; simp

private lemma tsum_addConvPMF_mul_of_add {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    {g : M → ℝ≥0∞} (hg : ∀ x y, g (x + y) = g x + g y) :
    ∑' z : M, addConvPMF μ ν z * g z = (∑' x : M, μ x * g x) + (∑' y : M, ν y * g y) := by
  rw [addConvPMF_def, tsum_pmfBind_mul]
  have hinner (x : M) : ∑' z, (ν.map (x + ·)) z * g z = g x + ∑' y, ν y * g y := by
    rw [tsum_pmfMap_mul]
    simp_rw [hg x, mul_add, tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
  simp_rw [hinner, mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private lemma tsum_natConvPMF_mul_of_add {M : Type*} [AddCommMonoid M] (m : ℕ) (ν : PMF M)
    {g : M → ℝ≥0∞} (hg0 : g 0 = 0) (hg : ∀ x y, g (x + y) = g x + g y) :
    ∑' z : M, natConvPMF m ν z * g z = (m : ℝ≥0∞) * ∑' x : M, ν x * g x := by
  induction m with
  | zero =>
    rw [natConvPMF_zero, tsum_eq_single 0 (fun z hz ↦ by simp [PMF.pure_apply_of_ne _ _ hz])]
    simp [hg0]
  | succ m ih =>
    rw [natConvPMF_succ, tsum_addConvPMF_mul_of_add _ _ hg, ih, Nat.cast_succ, add_mul, one_mul]

private lemma tsum_fold_addConvPMF_mul_of_add {ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → PMF M) {g : M → ℝ≥0∞} (hg0 : g 0 = 0) (hg : ∀ x y, g (x + y) = g x + g y) :
    ∑' z : M, (s.fold addConvPMF (PMF.pure 0) f) z * g z = ∑ i ∈ s, ∑' x : M, f i x * g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty, Finset.sum_empty, tsum_eq_single 0 (fun z hz ↦ by simp [hz])]
    simp [hg0]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha, tsum_addConvPMF_mul_of_add _ _ hg, ih]

/-- Multinomial count `PMF (I →₀ ℕ)` obtained by summing `r` independent samples from
`q : PMF I`. -/
noncomputable def multinomialCountPMF {I : Type*} [DecidableEq I] : ℕ → PMF I → PMF (I →₀ ℕ)
  | 0, _ => PMF.pure 0
  | r + 1, q => (multinomialCountPMF r q).bind fun c ↦ q.map fun j ↦ c + Finsupp.single j 1

@[simp]
theorem multinomialCountPMF_zero {I : Type*} [DecidableEq I] (q : PMF I) :
    multinomialCountPMF 0 q = PMF.pure 0 := by rfl

@[simp]
theorem multinomialCountPMF_succ {I : Type*} [DecidableEq I] (r : ℕ) (q : PMF I) :
    multinomialCountPMF (r + 1) q =
      (multinomialCountPMF r q).bind fun c ↦ q.map fun j ↦ c + Finsupp.single j 1 := by rfl

private lemma multinomialCountPMF_eq_natConvPMF {I : Type*} [DecidableEq I] (r : ℕ) (q : PMF I) :
    multinomialCountPMF r q = natConvPMF r (q.map fun j ↦ Finsupp.single j 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [multinomialCountPMF_succ, natConvPMF_succ, addConvPMF_def, ih]
    refine congr_arg _ (funext fun c ↦ ?_)
    rw [PMF.map_comp]; rfl

theorem sum_of_mem_support_multinomialCountPMF {I : Type*} [DecidableEq I] {r : ℕ} {q : PMF I}
    {Z : I →₀ ℕ} (hZ : Z ∈ (multinomialCountPMF r q).support) :
    Z.sum (fun _ c ↦ c) = r := by
  induction r generalizing Z with
  | zero =>
    simp only [multinomialCountPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hZ
    simp [hZ]
  | succ r ih =>
    rw [multinomialCountPMF_succ, PMF.mem_support_bind_iff] at hZ
    rcases hZ with ⟨c, hc, hZ'⟩; rw [PMF.mem_support_map_iff] at hZ'
    rcases hZ' with ⟨j, _, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih hc,
      Finsupp.sum_single_index rfl]

private lemma eq_single_of_support_subset {I : Type*} {W : I →₀ ℕ} {y : I} {m : ℕ}
    (hsub : ∀ x ∈ W.support, x = y) (hsum : W.sum (fun _ c ↦ c) = m) :
    W = Finsupp.single y m := by
  classical
  ext x
  by_cases hx : x = y
  · subst hx; rw [Finsupp.single_eq_same, ← hsum, Finsupp.sum]
    by_cases hm : x ∈ W.support
    · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hm, hsub⟩]; simp
    · simp [Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hm (hsub a ha ▸ ha),
        Finsupp.notMem_support_iff.mp hm]
  · rw [Finsupp.single_eq_of_ne hx]
    exact Finsupp.notMem_support_iff.mp fun hm ↦ hx (hsub x hm)

theorem multinomialCountPMF_single {I : Type*} [DecidableEq I] (r : ℕ) (q : PMF I) (y : I) :
    multinomialCountPMF r q (Finsupp.single y r) = q y ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [multinomialCountPMF_succ, PMF.bind_apply, tsum_eq_single (Finsupp.single y r)]
    · rw [PMF.map_apply, tsum_eq_single y]
      · rw [Finsupp.single_add]
        split_ifs with heq
        · rw [ih, pow_succ]
        · exact (heq rfl).elim
      · intro j hj
        have hne : Finsupp.single y (r + 1) ≠ Finsupp.single y r + Finsupp.single j 1 :=
          fun h ↦ by
            have hv := DFunLike.congr_fun h j
            simp [hj] at hv
        split_ifs with h
        · exact (hne h).elim
        · rfl
    · intro c hc
      by_cases hsum : c.sum (fun _ m ↦ m) = r
      · suffices h0 :
            (q.map fun j ↦ c + Finsupp.single j 1) (Finsupp.single y (r + 1)) = 0 by
          rw [h0, mul_zero]
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro j
        split_ifs with heq
        · exfalso
          refine hc (eq_single_of_support_subset (fun x hx ↦ ?_) hsum)
          have hpos : 0 < c x + (Finsupp.single j 1) x :=
            Nat.add_pos_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) _
          rw [← Finsupp.add_apply, ← heq] at hpos
          by_contra hxy
          simp [Finsupp.single_eq_of_ne hxy] at hpos
        · rfl
      · have hc0 : multinomialCountPMF r q c = 0 := by
          by_contra hne0
          exact hsum (sum_of_mem_support_multinomialCountPMF ((PMF.mem_support_iff _ _).mpr hne0))
        rw [hc0, zero_mul]

/-- Canonical `Convexity.StdSimplex ℝ≥0 I` associated to a `PMF I` on a finite type `I`. -/
noncomputable def pmfToStdSimplex {I : Type*} [Fintype I] (q : PMF I) :
    Convexity.StdSimplex ℝ≥0 I :=
  ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (q i).toNNReal, fun _ ↦ NNReal.coe_nonneg _, by
    have hsum : HasSum (fun i : I ↦ (q i).toNNReal) 1 := by
      rw [← ENNReal.hasSum_coe]
      simpa [ENNReal.coe_toNNReal (q.apply_ne_top _)] using q.hasSum_coe_one
    simpa [Finsupp.sum_fintype] using hsum.tsum_eq⟩

private lemma multinomial_update_sum {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    {k : I → ℕ} (hk : ∑ i, k i = r + 1) :
    ∑ j : I, (if 0 < k j then Nat.multinomial Finset.univ (Function.update k j (k j - 1))
        else 0) = Nat.multinomial Finset.univ k := by
  have hprod_ne : (∏ i : I, (k i).factorial) ≠ 0 := by positivity
  apply Nat.mul_right_cancel (Nat.pos_of_ne_zero hprod_ne)
  rw [Finset.sum_mul, mul_comm (Nat.multinomial Finset.univ k), Nat.multinomial_spec, hk]
  have hterm (j : I) :
      (if 0 < k j then Nat.multinomial Finset.univ (Function.update k j (k j - 1)) else 0) *
          (∏ i : I, (k i).factorial) = r.factorial * k j := by
    split_ifs with hkj
    · have hfac : ∏ i : I, (k i).factorial =
          k j * ∏ i : I, (Function.update k j (k j - 1) i).factorial := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (k i).factorial) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ (Function.update k j (k j - 1) i).factorial) (Finset.mem_univ j),
          Function.update_self, ← mul_assoc, Nat.mul_factorial_pred hkj.ne']
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ congrArg Nat.factorial
          (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ k).symm)
      have hsum_upd : ∑ i : I, Function.update k j (k j - 1) i = r := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        have h1 : k j + ∑ i ∈ Finset.univ.erase j, k i = r + 1 := by
          simpa [Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)] using hk
        have h2 : ∑ i ∈ Finset.univ.erase j, Function.update k j (k j - 1) i =
            ∑ i ∈ Finset.univ.erase j, k i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ k
        omega
      rw [hfac, mul_left_comm, mul_comm (Nat.multinomial _ _), Nat.multinomial_spec, hsum_upd,
        mul_comm]
    · simp [Nat.eq_zero_of_not_pos hkj]
  simp_rw [hterm, ← Finset.mul_sum, hk, Nat.factorial_succ, mul_comm (r + 1)]

/-- Bridge lemma: on a finite type `I`, the count vector law of `multinomialCountPMF r q` agrees
with `TauCeti.Probability.multinomialMeasure r (pmfToStdSimplex q)`. -/
theorem toMeasure_map_multinomialCountPMF {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) (q : PMF I) :
    ((multinomialCountPMF r q).map fun (Z : I →₀ ℕ) (i : I) ↦ Z i).toMeasure =
      TauCeti.Probability.multinomialMeasure r (pmfToStdSimplex q) := by
  suffices hpmf : ∀ (m : ℕ) (k : I → ℕ),
      ((multinomialCountPMF m q).map fun (Z : I →₀ ℕ) (i : I) ↦ Z i) k =
        TauCeti.Probability.multinomialMeasure m (pmfToStdSimplex q) {k} by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
    exact hpmf r k
  intro m
  induction m with
  | zero =>
    intro k; rw [multinomialCountPMF_zero, PMF.pure_map, PMF.pure_apply,
      TauCeti.Probability.multinomialMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hk : k = 0
    · simp [hk]; rfl
    · simp [hk, show k ≠ fun _ ↦ 0 from hk]
  | succ m ih =>
    intro k
    rw [multinomialCountPMF_succ, PMF.map_bind, show (multinomialCountPMF m q).bind
        (fun c ↦ (q.map fun j ↦ c + Finsupp.single j 1).map fun Z i ↦ Z i) =
        ((multinomialCountPMF m q).map fun (Z : I →₀ ℕ) (i : I) ↦ Z i).bind
          fun v ↦ q.map fun j ↦ v + Pi.single j 1 from by
        rw [PMF.bind_map]; refine congr_arg _ (funext fun c ↦ ?_); rw [PMF.map_comp]
        exact congrArg (PMF.map · q) (funext fun j ↦ funext fun i ↦ by
          by_cases hij : i = j <;> simp [hij]),
      PMF.bind_apply, TauCeti.Probability.multinomialMeasure_singleton]
    simp_rw [ih, PMF.map_apply]
    split_ifs with hk
    · have hsum_v (j : I) (hj : 0 < k j) : ∑ i : I, Function.update k j (k j - 1) i = m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        have h1 : k j + ∑ i ∈ Finset.univ.erase j, k i = m + 1 := by
          simpa [Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)] using hk
        have h2 : ∑ i ∈ Finset.univ.erase j, Function.update k j (k j - 1) i =
            ∑ i ∈ Finset.univ.erase j, k i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ k
        omega
      have hprod_eq (j : I) (hj : 0 < k j) :
          (∏ i : I, ((pmfToStdSimplex q).weights i : ℝ≥0∞) ^ Function.update k j (k j - 1) i) *
              q j = ∏ i : I, ((pmfToStdSimplex q).weights i : ℝ≥0∞) ^ k i := by
        have hw (i : I) : ((pmfToStdSimplex q).weights i : ℝ≥0∞) = q i := by
          simp [pmfToStdSimplex, ENNReal.coe_toNNReal (q.apply_ne_top i)]
        simp_rw [hw]
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ q i ^ Function.update k j (k j - 1) i)
            (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i ↦ q i ^ k i)
            (Finset.mem_univ j), Function.update_self, mul_assoc, mul_comm _ (q j), ← mul_assoc,
          ← pow_succ, Nat.sub_add_cancel hj]
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ congrArg (q i ^ ·)
          (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ k))
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm, tsum_fintype]
      trans ∑ j : I, if 0 < k j then
          TauCeti.Probability.multinomialMeasure m (pmfToStdSimplex q)
            {Function.update k j (k j - 1)} * q j else 0
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hkj : 0 < k j
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkj).elim),
            tsum_eq_single (Function.update k j (k j - 1))]
          · have heq : k = Function.update k j (k j - 1) + Pi.single j 1 := by
              ext i; by_cases hij : i = j
              · subst hij; simp; omega
              · simp [hij]
            split_ifs
            · rfl
          · intro v hv
            have hne : k ≠ v + Pi.single j 1 := fun h ↦ hv (by
              ext i; have hi := congrFun h i; by_cases hij : i = j
              · subst hij
                simp only [Pi.add_apply, Pi.single_eq_same] at hi
                rw [Function.update_self]; omega
              · rw [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hi
                rw [Function.update_of_ne hij]; exact hi.symm)
            split_ifs with h
            · exact (hne h).elim
            · rw [mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim), tsum_eq_zero_iff]
          intro v; have hne : k ≠ v + Pi.single j 1 := fun h ↦ by
            have hj := congrFun h j; simp [Nat.eq_zero_of_not_pos hkj] at hj
          split_ifs with h
          · exact (hne h).elim
          · rw [mul_zero]
      · rw [TauCeti.Probability.multinomialWeight_def]
        calc ∑ j : I, (if 0 < k j then
              TauCeti.Probability.multinomialMeasure m (pmfToStdSimplex q)
                {Function.update k j (k j - 1)} * q j else 0)
            = (∑ j : I, if 0 < k j then (Nat.multinomial Finset.univ
                (Function.update k j (k j - 1)) : ℝ≥0∞) else 0) *
                ∏ i : I, ((pmfToStdSimplex q).weights i : ℝ≥0∞) ^ k i := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with hkj
              · rw [TauCeti.Probability.multinomialMeasure_singleton,
                  ite_eq_left_iff.mpr (fun h ↦ (h (hsum_v j hkj)).elim),
                  TauCeti.Probability.multinomialWeight_def, mul_assoc, hprod_eq j hkj]
              · simp
          _ = (Nat.multinomial Finset.univ k : ℝ≥0∞) *
                ∏ i : I, ((pmfToStdSimplex q).weights i : ℝ≥0∞) ^ k i := by
              congr 1
              simpa [apply_ite] using congrArg (Nat.cast (R := ℝ≥0∞)) (multinomial_update_sum hk)
    · rw [tsum_eq_zero_iff]; intro v; rw [TauCeti.Probability.multinomialMeasure_singleton]
      split_ifs with hv
      · have hzero : ∀ j : I, k ≠ v + Pi.single j 1 := fun j hkv ↦ by
          apply hk; rw [hkv]; simp [Finset.sum_add_distrib, hv]
        simp [hzero]
      · simp

/-- Single-parent multinomial offspring `PMF (I →₀ ℕ)` from parent type `i`. -/
noncomputable def singleParentOffspringPMF {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (i : I) : PMF (I →₀ ℕ) :=
  ν.bind fun r ↦ multinomialCountPMF r (p i)

theorem singleParentOffspringPMF_def {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I)
    (i : I) : singleParentOffspringPMF ν p i = ν.bind fun r ↦ multinomialCountPMF r (p i) := by
  rfl

/-- One-step transition kernel `PMF (I →₀ ℕ)` of the inhomogeneous multitype multinomial
branching process from population count `Z : I →₀ ℕ`. -/
noncomputable def multitypeMultinomialStepPMF {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z : I →₀ ℕ) : PMF (I →₀ ℕ) :=
  Z.support.fold addConvPMF (PMF.pure 0) fun i ↦ natConvPMF (Z i) (singleParentOffspringPMF ν p i)

theorem multitypeMultinomialStepPMF_def {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I)
    (Z : I →₀ ℕ) :
    multitypeMultinomialStepPMF ν p Z =
      Z.support.fold addConvPMF (PMF.pure 0)
        fun i ↦ natConvPMF (Z i) (singleParentOffspringPMF ν p i) := by rfl

@[simp]
theorem multitypeMultinomialStepPMF_zero {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I) :
    multitypeMultinomialStepPMF ν p 0 = PMF.pure 0 := by simp [multitypeMultinomialStepPMF_def]

@[simp]
theorem multitypeMultinomialStepPMF_single_one {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (i : I) :
    multitypeMultinomialStepPMF ν p (Finsupp.single i 1) = singleParentOffspringPMF ν p i := by
  simp [multitypeMultinomialStepPMF_def]

/-- Generation-`n` population law `PMF (I →₀ ℕ)` of the multitype multinomial branching process
started from `Z₀`. -/
noncomputable def multitypeMultinomialGenPMF {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z₀ : I →₀ ℕ) : ℕ → PMF (I →₀ ℕ)
  | 0 => PMF.pure Z₀
  | n + 1 => (multitypeMultinomialGenPMF ν p Z₀ n).bind (multitypeMultinomialStepPMF ν p)

@[simp]
theorem multitypeMultinomialGenPMF_zero {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I)
    (Z₀ : I →₀ ℕ) : multitypeMultinomialGenPMF ν p Z₀ 0 = PMF.pure Z₀ := by rfl

@[simp]
theorem multitypeMultinomialGenPMF_succ {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I)
    (Z₀ : I →₀ ℕ) (n : ℕ) :
    multitypeMultinomialGenPMF ν p Z₀ (n + 1) =
      (multitypeMultinomialGenPMF ν p Z₀ n).bind (multitypeMultinomialStepPMF ν p) := by rfl

private lemma sum_pos_of_ne_zero {I : Type*} {Z₀ : I →₀ ℕ} (hZ₀ : Z₀ ≠ 0) :
    0 < Z₀.sum (fun _ c ↦ c) := by
  by_contra h0; have hz : Z₀.sum (fun _ c ↦ c) = 0 := Nat.eq_zero_of_not_pos h0
  apply hZ₀; ext i; by_cases hi : i ∈ Z₀.support
  · exact Finset.sum_eq_zero_iff.mp hz i hi
  · exact Finsupp.notMem_support_iff.mp hi

/-- Associated inhomogeneous Markov walk started by choosing an individual uniformly from `Z₀` and
stepping via `p`. -/
noncomputable def inhomogWalkPMF {I : Type*} [DecidableEq I] (p : I → PMF I) (Z₀ : I →₀ ℕ)
    (hZ₀ : Z₀ ≠ 0) : ℕ → PMF I
  | 0 => PMF.ofFinset (fun i ↦ (Z₀ i : ℝ≥0∞) / ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞)) Z₀.support
      (by
        have hpos : 0 < Z₀.sum (fun _ c ↦ c) := sum_pos_of_ne_zero hZ₀
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [show (∑ i ∈ Z₀.support, (Z₀ i : ℝ≥0∞)) = ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) by
          rw [Finsupp.sum, Nat.cast_sum]]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _))
      (fun i hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])
  | n + 1 => (inhomogWalkPMF p Z₀ hZ₀ n).bind p

@[simp]
theorem inhomogWalkPMF_zero_apply {I : Type*} [DecidableEq I] (p : I → PMF I) (Z₀ : I →₀ ℕ)
    (hZ₀ : Z₀ ≠ 0) (i : I) :
    inhomogWalkPMF p Z₀ hZ₀ 0 i = (Z₀ i : ℝ≥0∞) / ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) := by rfl

@[simp]
theorem inhomogWalkPMF_succ {I : Type*} [DecidableEq I] (p : I → PMF I) (Z₀ : I →₀ ℕ)
    (hZ₀ : Z₀ ≠ 0) (n : ℕ) :
    inhomogWalkPMF p Z₀ hZ₀ (n + 1) = (inhomogWalkPMF p Z₀ hZ₀ n).bind p := by rfl

@[simp]
theorem inhomogWalkPMF_zero_single {I : Type*} [DecidableEq I] (p : I → PMF I) (i₀ : I)
    (hZ₀ : Finsupp.single i₀ 1 ≠ 0) :
    inhomogWalkPMF p (Finsupp.single i₀ 1) hZ₀ 0 = PMF.pure i₀ := by
  ext j; rw [inhomogWalkPMF_zero_apply, Finsupp.sum_single_index (by rfl)]
  by_cases hj : j = i₀ <;> simp [hj]

/-- Independent-walk histogram `PMF (I →₀ ℕ)` from Proposition 3.1: draw population size
`|Z_n|` from `multitypeMultinomialGenPMF` and sum `|Z_n|` independent copies of
`inhomogWalkPMF`. -/
noncomputable def independentWalkHistPMF {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I)
    (Z₀ : I →₀ ℕ) (hZ₀ : Z₀ ≠ 0) (n : ℕ) : PMF (I →₀ ℕ) :=
  (multitypeMultinomialGenPMF ν p Z₀ n).bind fun Z ↦
    multinomialCountPMF (Z.sum fun _ c ↦ c) (inhomogWalkPMF p Z₀ hZ₀ n)

theorem independentWalkHistPMF_def {I : Type*} [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I)
    (Z₀ : I →₀ ℕ) (hZ₀ : Z₀ ≠ 0) (n : ℕ) :
    independentWalkHistPMF ν p Z₀ hZ₀ n =
      (multitypeMultinomialGenPMF ν p Z₀ n).bind fun Z ↦
        multinomialCountPMF (Z.sum fun _ c ↦ c) (inhomogWalkPMF p Z₀ hZ₀ n) := by rfl

private lemma support_multinomialCountPMF_prop {I : Type*} [DecidableEq I] {r : ℕ} {q : PMF I}
    {P : I → Prop} (hq : ∀ y ∈ q.support, P y) {W : I →₀ ℕ}
    (hW : W ∈ (multinomialCountPMF r q).support) : ∀ y ∈ W.support, P y := by
  induction r generalizing W with
  | zero =>
    simp only [multinomialCountPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hW
    simp [hW]
  | succ r ih =>
    rw [multinomialCountPMF_succ, PMF.mem_support_bind_iff] at hW
    rcases hW with ⟨c, hc, hW'⟩; rw [PMF.mem_support_map_iff] at hW'
    rcases hW' with ⟨j, hj, rfl⟩; intro y hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with hyc | hyj
    · exact ih hc y hyc
    · exact (by simpa using Finsupp.support_single_subset hyj : y = j) ▸ hq j hj

private lemma support_multitypeMultinomialStepPMF_sum {I : Type*} [DecidableEq I] {ν : PMF ℕ}
    {p : I → PMF I} {Z W : I →₀ ℕ} (hconst : ∀ r ∈ ν.support, r = 2)
    (hW : W ∈ (multitypeMultinomialStepPMF ν p Z).support) :
    W.sum (fun _ c ↦ c) = 2 * Z.sum (fun _ c ↦ c) := by
  have hsingle (i : I) {U : I →₀ ℕ} (hU : U ∈ (singleParentOffspringPMF ν p i).support) :
      U.sum (fun _ c ↦ c) = 2 := by
    rw [singleParentOffspringPMF, PMF.mem_support_bind_iff] at hU; rcases hU with ⟨r, hr, hU'⟩
    rw [hconst r hr] at hU'; exact sum_of_mem_support_multinomialCountPMF hU'
  have hnat (m : ℕ) (i : I) {U : I →₀ ℕ}
      (hU : U ∈ (natConvPMF m (singleParentOffspringPMF ν p i)).support) :
      U.sum (fun _ c ↦ c) = 2 * m := by
    induction m generalizing U with
    | zero =>
      simp only [natConvPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hU
      simp [hU]
    | succ m ih =>
      rw [natConvPMF_succ, addConvPMF_def, PMF.mem_support_bind_iff] at hU
      rcases hU with ⟨U₁, hU₁, hU₂⟩; rw [PMF.mem_support_map_iff] at hU₂
      rcases hU₂ with ⟨U₂, hU₂, rfl⟩
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih hU₁, hsingle i hU₂]; ring
  have hfold (s : Finset I) {U : I →₀ ℕ} (hU : U ∈ (s.fold addConvPMF (PMF.pure 0)
        fun i ↦ natConvPMF (Z i) (singleParentOffspringPMF ν p i)).support) :
      U.sum (fun _ c ↦ c) = 2 * ∑ i ∈ s, Z i := by
    classical
    induction s using Finset.induction_on generalizing U with
    | empty =>
      simp only [Finset.fold_empty, PMF.support_pure, Set.mem_singleton_iff] at hU
      simp [hU]
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, addConvPMF_def, PMF.mem_support_bind_iff] at hU
      rcases hU with ⟨U₁, hU₁, hU₂⟩; rw [PMF.mem_support_map_iff] at hU₂
      rcases hU₂ with ⟨U₂, hU₂, rfl⟩
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hnat (Z a) a hU₁, ih hU₂,
        Finset.sum_insert ha]; ring
  rw [multitypeMultinomialStepPMF_def] at hW; simpa [Finsupp.sum] using hfold Z.support hW

/-- **Erratum #1 (Proposition 3.1 counterexample)**: for binary deterministic reproduction
(`ν = PMF.pure 2`) and 1D lazy random-walk types starting at `Finsupp.single 0 1`, at generation
`n = 2` the multitype branching law assigns `(1 / 3) ^ 6 = 1 / 729` to
`Finsupp.single (fun _ ↦ 2) 4`, whereas the independent-walk histogram assigns
`(1 / 9) ^ 4 = 1 / 6561`. -/
theorem exists_prop_branching_process_rw_counterexample :
    ∃ (p : (Fin 1 → ℤ) → PMF (Fin 1 → ℤ)) (ν : PMF ℕ) (Z₀ : (Fin 1 → ℤ) →₀ ℕ)
      (hZ₀ : Z₀ ≠ 0),
      (multitypeMultinomialGenPMF ν p Z₀ 2) (Finsupp.single (fun _ ↦ 2) 4) = (1 / 3 : ℝ≥0∞) ^ 6 ∧
      (independentWalkHistPMF ν p Z₀ hZ₀ 2) (Finsupp.single (fun _ ↦ 2) 4) = (1 / 9 : ℝ≥0∞) ^ 4 ∧
      multitypeMultinomialGenPMF ν p Z₀ 2 ≠ independentWalkHistPMF ν p Z₀ hZ₀ 2 := by
  let I := Fin 1 → ℤ
  let stepSet : Finset I := {fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1}
  have hstep_card : #stepSet = 3 := by decide
  have hstep_ne : stepSet.Nonempty := ⟨fun _ ↦ 0, by simp [stepSet]⟩
  let p : I → PMF I := fun i ↦ (uniformFinsetPMF stepSet hstep_ne).map (fun s ↦ i + s)
  let ν : PMF ℕ := PMF.pure 2
  let Z₀ : I →₀ ℕ := Finsupp.single 0 1
  have hZ₀ : Z₀ ≠ 0 := by simp [Z₀]
  let onePt : I := fun _ ↦ 1; let twoPt : I := fun _ ↦ 2
  let target : I →₀ ℕ := Finsupp.single twoPt 4
  have hp_eval (i j : I) :
      p i j = if j 0 - i 0 ∈ ({-1, 0, 1} : Finset ℤ) then (1 / 3 : ℝ≥0∞) else 0 := by
    classical
    rw [PMF.map_apply, tsum_eq_single (j - i)]
    · have hid : ∀ (d : Decidable (j = i + (j - i))) (x : ℝ≥0∞),
          @ite ℝ≥0∞ (j = i + (j - i)) d x 0 = x := fun d x ↦ by
        split_ifs with heq
        · rfl
        · exact (heq (add_sub_cancel i j).symm).elim
      rw [hid, uniformFinsetPMF_apply, hstep_card]
      have hmem : j - i ∈ stepSet ↔ j 0 - i 0 ∈ ({-1, 0, 1} : Finset ℤ) := by
        simp only [stepSet, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro (h | h | h)
          · left; exact (congrFun h 0 : (j - i) 0 = -1)
          · right; left; exact (congrFun h 0 : (j - i) 0 = 0)
          · right; right; exact (congrFun h 0 : (j - i) 0 = 1)
        · rintro (h | h | h)
          · left; ext k; rw [Fin.fin_one_eq_zero k]; exact h
          · right; left; ext k; rw [Fin.fin_one_eq_zero k]; exact h
          · right; right; ext k; rw [Fin.fin_one_eq_zero k]; exact h
      by_cases hm : j 0 - i 0 ∈ ({-1, 0, 1} : Finset ℤ)
      · simp [hm, hmem.mpr hm, one_div]
      · simp [hm, mt hmem.mp hm]
    · intro s hs; split_ifs with h
      · exact (hs (by rw [h]; simp)).elim
      · rfl
  have hp01 : p 0 onePt = (1 / 3 : ℝ≥0∞) := by
    rw [hp_eval, ite_eq_left_iff.mpr]; intro h; exact (h (by decide)).elim
  have hp12 : p onePt twoPt = (1 / 3 : ℝ≥0∞) := by
    rw [hp_eval, ite_eq_left_iff.mpr]; intro h; exact (h (by decide)).elim
  have hp_le (i y : I) (hy : y ∈ (p i).support) : y 0 ≤ i 0 + 1 := by
    have h0 := (PMF.mem_support_iff _ _).mp hy; rw [hp_eval] at h0
    split_ifs at h0 with hm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    · exact (h0 rfl).elim
  have hgen1_sum {Z₁ : I →₀ ℕ} (hZ₁ : Z₁ ∈ (multitypeMultinomialGenPMF ν p Z₀ 1).support) :
      Z₁.sum (fun _ c ↦ c) = 2 := by
    simp only [multitypeMultinomialGenPMF_succ, multitypeMultinomialGenPMF_zero, PMF.pure_bind,
      Z₀, multitypeMultinomialStepPMF_single_one, singleParentOffspringPMF, ν] at hZ₁
    exact sum_of_mem_support_multinomialCountPMF hZ₁
  have hgen1_bound {Z₁ : I →₀ ℕ} (hZ₁ : Z₁ ∈ (multitypeMultinomialGenPMF ν p Z₀ 1).support) :
      ∀ x ∈ Z₁.support, x 0 ≤ 1 := by
    simp only [multitypeMultinomialGenPMF_succ, multitypeMultinomialGenPMF_zero, PMF.pure_bind,
      Z₀, multitypeMultinomialStepPMF_single_one, singleParentOffspringPMF, ν] at hZ₁
    exact support_multinomialCountPMF_prop (fun y hy ↦ by
      simpa [show (0 : I) 0 = 0 from rfl] using hp_le 0 y hy) hZ₁
  have hstep_only_one (Z₁ : I →₀ ℕ) (hZ₁ : Z₁ ∈ (multitypeMultinomialGenPMF ν p Z₀ 1).support)
      (hne : Z₁ ≠ Finsupp.single onePt 2) :
      multitypeMultinomialStepPMF ν p Z₁ target = 0 := by
    by_contra h0; have hmem := (PMF.mem_support_iff _ _).mpr h0
    have hex : ∃ x ∈ Z₁.support, x ≠ onePt := by
      by_contra hall; push Not at hall
      exact hne (eq_single_of_support_subset hall (hgen1_sum hZ₁))
    rcases hex with ⟨x, hx, hnx⟩
    have hx0 : x 0 ≤ 0 := by
      have := hgen1_bound hZ₁ x hx
      have hne0 : x 0 ≠ 1 := fun h ↦ hnx (by ext k; simp [onePt, Fin.fin_one_eq_zero k, h])
      omega
    rw [multitypeMultinomialStepPMF_def] at hmem
    have hsplit : Z₁.support.fold addConvPMF (PMF.pure 0)
        (fun i ↦ natConvPMF (Z₁ i) (singleParentOffspringPMF ν p i)) =
        addConvPMF (natConvPMF (Z₁ x) (singleParentOffspringPMF ν p x))
          ((Z₁.support.erase x).fold addConvPMF (PMF.pure 0)
            fun i ↦ natConvPMF (Z₁ i) (singleParentOffspringPMF ν p i)) := by
      rw [← Finset.insert_erase hx, Finset.fold_insert (Finset.notMem_erase x _)]
      simp [Finset.insert_erase hx]
    rw [hsplit, addConvPMF_def, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨W₁, hW₁, hW₂⟩; rw [PMF.mem_support_map_iff] at hW₂
    rcases hW₂ with ⟨W₂, _, hsum_eq⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    rw [hm, natConvPMF_succ, addConvPMF_def, PMF.mem_support_bind_iff] at hW₁
    rcases hW₁ with ⟨U₁, _, hU₂⟩; rw [PMF.mem_support_map_iff] at hU₂
    rcases hU₂ with ⟨U₂, hU₂, rfl⟩
    simp only [singleParentOffspringPMF, ν, PMF.pure_bind] at hU₂
    have hU₂_ne : U₂ ≠ 0 := fun h ↦ by
      have := sum_of_mem_support_multinomialCountPMF hU₂; simp [h] at this
    obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hU₂_ne
    have hy0 : y 0 ≤ 1 := (support_multinomialCountPMF_prop (hp_le x) hU₂ y hy).trans (by omega)
    have hyt : y ∈ target.support := Finsupp.mem_support_iff.mpr (by
      rw [← hsum_eq]; have := Finsupp.mem_support_iff.mp hy; simp; omega)
    have hyt_eq : y = twoPt := by simpa [target] using Finsupp.support_single_subset hyt
    simp [hyt_eq, twoPt] at hy0
  have hstep_single_one :
      multitypeMultinomialStepPMF ν p (Finsupp.single onePt 2) target = (1 / 3 : ℝ≥0∞) ^ 4 := by
    classical
    have h2 : (Finsupp.single onePt 2) onePt = 2 := Finsupp.single_eq_same
    rw [multitypeMultinomialStepPMF_def, show (Finsupp.single onePt 2).support = {onePt} by simp,
      Finset.fold_singleton, h2, addConvPMF_pure_zero]
    have hs1 : singleParentOffspringPMF ν p onePt = multinomialCountPMF 2 (p onePt) := by
      simp [singleParentOffspringPMF, ν]
    rw [natConvPMF_succ, natConvPMF_one, hs1, addConvPMF_def, PMF.bind_apply,
      tsum_eq_single (Finsupp.single twoPt 2)]
    · rw [PMF.map_apply, tsum_eq_single (Finsupp.single twoPt 2)]
      · have hs2 : Finsupp.single twoPt 2 + Finsupp.single twoPt 2 = target := by
          ext i; simp [target, Finsupp.single_apply]; split_ifs <;> omega
        split_ifs with heq
        · rw [multinomialCountPMF_single, hp12]; ring
        · exact (heq hs2.symm).elim
      · intro W₂ hW₂
        have hne : target ≠ Finsupp.single twoPt 2 + W₂ := fun h ↦ hW₂ (by
          ext i; have hi := DFunLike.congr_fun h i
          simp [target, Finsupp.single_apply] at hi ⊢; split_ifs at hi ⊢ <;> omega)
        split_ifs with h
        · exact (hne h).elim
        · rfl
    · intro W₁ hW₁; by_cases hsum1 : W₁.sum (fun _ c ↦ c) = 2
      · suffices h0 : (multinomialCountPMF 2 (p onePt)).map (W₁ + ·) target = 0 by
          rw [h0, mul_zero]
        rw [PMF.map_apply, tsum_eq_zero_iff]; intro W₂
        split_ifs with heq
        · by_cases hsum2 : W₂.sum (fun _ c ↦ c) = 2
          · exfalso; by_cases hsupp1 : ∀ y ∈ W₁.support, y = twoPt
            · exact hW₁ (eq_single_of_support_subset hsupp1 hsum1)
            · push Not at hsupp1; rcases hsupp1 with ⟨y, hy, hny⟩
              have hyt : y ∈ target.support := Finsupp.mem_support_iff.mpr (by
                rw [heq]; have := Finsupp.mem_support_iff.mp hy; simp; omega)
              exact hny (by simpa [target] using Finsupp.support_single_subset hyt)
          · by_contra hmul; exact hsum2
              (sum_of_mem_support_multinomialCountPMF ((PMF.mem_support_iff _ _).mpr hmul))
        · rfl
      · have h0 : multinomialCountPMF 2 (p onePt) W₁ = 0 := by
          by_contra hne0
          exact hsum1
            (sum_of_mem_support_multinomialCountPMF ((PMF.mem_support_iff _ _).mpr hne0))
        rw [h0, zero_mul]
  have hgen2 : multitypeMultinomialGenPMF ν p Z₀ 2 target = (1 / 3 : ℝ≥0∞) ^ 6 := by
    rw [multitypeMultinomialGenPMF_succ, PMF.bind_apply, tsum_eq_single (Finsupp.single onePt 2)]
    · have hg1 : multitypeMultinomialGenPMF ν p Z₀ 1 (Finsupp.single onePt 2) =
          (1 / 3 : ℝ≥0∞) ^ 2 := by
        simp only [multitypeMultinomialGenPMF_succ, multitypeMultinomialGenPMF_zero,
          PMF.pure_bind, Z₀, multitypeMultinomialStepPMF_single_one, singleParentOffspringPMF, ν]
        rw [multinomialCountPMF_single, hp01]
      rw [hstep_single_one, hg1]; ring
    · intro Z₁ hZ₁; by_cases hm : Z₁ ∈ (multitypeMultinomialGenPMF ν p Z₀ 1).support
      · rw [hstep_only_one Z₁ hm hZ₁, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hm; rw [hm, zero_mul]
  have hwalk2 : inhomogWalkPMF p Z₀ hZ₀ 2 twoPt = (1 / 9 : ℝ≥0∞) := by
    rw [inhomogWalkPMF_succ, inhomogWalkPMF_succ, inhomogWalkPMF_zero_single, PMF.pure_bind,
      PMF.bind_apply, tsum_eq_single onePt]
    · rw [hp01, hp12]; simp only [one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    · intro x hx; by_cases h0x : p 0 x = 0
      · rw [h0x, zero_mul]
      · have hmem : x 0 ∈ ({-1, 0, 1} : Finset ℤ) := by
          rw [hp_eval] at h0x; split_ifs at h0x with hm
          · simpa [show (0 : I) 0 = 0 from rfl] using hm
          · exact (h0x rfl).elim
        have hx0_ne : x 0 ≠ 1 := fun h ↦ hx (by ext k; simp [onePt, Fin.fin_one_eq_zero k, h])
        have hpx2 : p x twoPt = 0 := by
          rw [hp_eval]; split_ifs with hm2
          · simp only [twoPt, Finset.mem_insert, Finset.mem_singleton] at hm2 hmem; omega
          · rfl
        rw [hpx2, mul_zero]
  have hindep2 : independentWalkHistPMF ν p Z₀ hZ₀ 2 target = (1 / 9 : ℝ≥0∞) ^ 4 := by
    rw [independentWalkHistPMF_def, PMF.bind_apply]
    have hsum4 (Z : I →₀ ℕ) (hZ : Z ∈ (multitypeMultinomialGenPMF ν p Z₀ 2).support) :
        Z.sum (fun _ c ↦ c) = 4 := by
      rw [multitypeMultinomialGenPMF_succ, PMF.mem_support_bind_iff] at hZ
      rcases hZ with ⟨Z₁, hZ₁, hZ₂⟩
      rw [support_multitypeMultinomialStepPMF_sum (fun r hr ↦ by simpa [ν] using hr) hZ₂,
        hgen1_sum hZ₁]
    have hcongr : (fun Z : I →₀ ℕ ↦ multitypeMultinomialGenPMF ν p Z₀ 2 Z *
        multinomialCountPMF (Z.sum fun _ c ↦ c) (inhomogWalkPMF p Z₀ hZ₀ 2) target) =
        fun Z : I →₀ ℕ ↦ multitypeMultinomialGenPMF ν p Z₀ 2 Z * (1 / 9 : ℝ≥0∞) ^ 4 := by
      funext Z; by_cases hZ : Z ∈ (multitypeMultinomialGenPMF ν p Z₀ 2).support
      · rw [hsum4 Z hZ, show target = Finsupp.single twoPt 4 from rfl, multinomialCountPMF_single,
          hwalk2]
      · rw [PMF.mem_support_iff, not_not] at hZ; rw [hZ, zero_mul, zero_mul]
    rw [hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine ⟨p, ν, Z₀, hZ₀, hgen2, hindep2, fun heq ↦ ?_⟩
  have hval := congrArg (fun m : PMF (I →₀ ℕ) ↦ m target) heq
  rw [hgen2, hindep2] at hval
  have hval' : (1 / 3 : ℝ≥0∞) ^ 6 = (1 / 9 : ℝ≥0∞) ^ 4 := hval
  have h1 : (1 / 3 : ℝ≥0∞) ^ 6 = ((3 ^ 6 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [one_div, ← ENNReal.inv_pow]; norm_cast
  have h2 : (1 / 9 : ℝ≥0∞) ^ 4 = ((9 ^ 4 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [one_div, ← ENNReal.inv_pow]; norm_cast
  rw [h1, h2, inv_inj] at hval'
  norm_cast at hval'

theorem multitypeMultinomialGenPMF_one_single_eq_independentWalkHistPMF {I : Type*}
    [DecidableEq I] (ν : PMF ℕ) (p : I → PMF I) (i₀ : I) (hZ₀ : Finsupp.single i₀ 1 ≠ 0) :
    multitypeMultinomialGenPMF ν p (Finsupp.single i₀ 1) 1 =
      independentWalkHistPMF ν p (Finsupp.single i₀ 1) hZ₀ 1 := by
  rw [independentWalkHistPMF_def, inhomogWalkPMF_succ, inhomogWalkPMF_zero_single, PMF.pure_bind,
    multitypeMultinomialGenPMF_succ, multitypeMultinomialGenPMF_zero, PMF.pure_bind,
    multitypeMultinomialStepPMF_single_one, singleParentOffspringPMF, PMF.bind_bind]
  congr 1; funext r; ext W; rw [PMF.bind_apply]
  have hcongr : (fun Z : I →₀ ℕ ↦ multinomialCountPMF r (p i₀) Z *
      multinomialCountPMF (Z.sum fun _ c ↦ c) (p i₀) W) =
      fun Z : I →₀ ℕ ↦ multinomialCountPMF r (p i₀) Z * multinomialCountPMF r (p i₀) W := by
    funext Z; by_cases hZ : Z ∈ (multinomialCountPMF r (p i₀)).support
    · rw [sum_of_mem_support_multinomialCountPMF hZ]
    · rw [PMF.mem_support_iff, not_not] at hZ; simp [hZ]
  rw [hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma tsum_multinomialCountPMF_mul_count {I : Type*} [DecidableEq I] (r : ℕ) (q : PMF I)
    (k : I) :
    ∑' Z : I →₀ ℕ, multinomialCountPMF r q Z * (Z k : ℝ≥0∞) = (r : ℝ≥0∞) * q k := by
  rw [multinomialCountPMF_eq_natConvPMF]
  rw [tsum_natConvPMF_mul_of_add r _ (by simp) (fun x y ↦ by simp), tsum_pmfMap_mul]
  exact congrArg _ (by rw [tsum_eq_single k (fun j hj ↦ by simp [hj])]; simp)

private lemma tsum_multitypeMultinomialStepPMF_mul_count {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z : I →₀ ℕ) (k : I) :
    ∑' W : I →₀ ℕ, multitypeMultinomialStepPMF ν p Z W * (W k : ℝ≥0∞) =
      (∑' r : ℕ, ν r * (r : ℝ≥0∞)) * ∑' i : I, (Z i : ℝ≥0∞) * p i k := by
  have hg0 : ((0 : I →₀ ℕ) k : ℝ≥0∞) = 0 := by simp
  have hg (x y : I →₀ ℕ) : ((x + y) k : ℝ≥0∞) = (x k : ℝ≥0∞) + (y k : ℝ≥0∞) := by simp
  rw [multitypeMultinomialStepPMF_def, tsum_fold_addConvPMF_mul_of_add _ _ hg0 hg]
  have hterm (i : I) : ∑' x : I →₀ ℕ, natConvPMF (Z i) (singleParentOffspringPMF ν p i) x *
      (x k : ℝ≥0∞) = (Z i : ℝ≥0∞) * (∑' r : ℕ, ν r * (r : ℝ≥0∞)) * p i k := by
    rw [tsum_natConvPMF_mul_of_add (Z i) _ hg0 hg, singleParentOffspringPMF, tsum_pmfBind_mul]
    simp_rw [tsum_multinomialCountPMF_mul_count, ← mul_assoc, ENNReal.tsum_mul_right]; ring
  have hsum : (∑ i ∈ Z.support, ∑' x : I →₀ ℕ,
      natConvPMF (Z i) (singleParentOffspringPMF ν p i) x * (x k : ℝ≥0∞)) =
      (∑' r : ℕ, ν r * (r : ℝ≥0∞)) * ∑ i ∈ Z.support, (Z i : ℝ≥0∞) * p i k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm i]; ring
  rw [hsum]
  exact congrArg _ ((tsum_eq_sum (s := Z.support) fun i hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]).symm)

private lemma tsum_multitypeMultinomialGenPMF_mul_sum {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z₀ : I →₀ ℕ) (n : ℕ) :
    ∑' Z : I →₀ ℕ, multitypeMultinomialGenPMF ν p Z₀ n Z *
        ((Z.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) =
      ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) * (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n := by
  let S (x : I →₀ ℕ) : ℝ≥0∞ := ((x.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞)
  change ∑' Z, multitypeMultinomialGenPMF ν p Z₀ n Z * S Z = S Z₀ * _
  induction n with
  | zero =>
    rw [multitypeMultinomialGenPMF_zero, tsum_eq_single Z₀ (fun Z hZ ↦ by
      simp [PMF.pure_apply_of_ne _ _ hZ])]; simp
  | succ n ih =>
    rw [multitypeMultinomialGenPMF_succ, tsum_pmfBind_mul]
    have hg0 : S 0 = 0 := by simp [S]
    have hg (x y : I →₀ ℕ) : S (x + y) = S x + S y := by
      dsimp only [S]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Nat.cast_add]
    have hstep (Z : I →₀ ℕ) : ∑' W : I →₀ ℕ, multitypeMultinomialStepPMF ν p Z W * S W =
        S Z * ∑' r : ℕ, ν r * (r : ℝ≥0∞) := by
      rw [multitypeMultinomialStepPMF_def, tsum_fold_addConvPMF_mul_of_add _ _ hg0 hg]
      have hsingle (i : I) : ∑' x : I →₀ ℕ, singleParentOffspringPMF ν p i x * S x =
          ∑' r : ℕ, ν r * (r : ℝ≥0∞) := by
        rw [singleParentOffspringPMF, tsum_pmfBind_mul]
        refine tsum_congr fun r ↦ congrArg (ν r * ·) ?_
        have hcongr : (fun W : I →₀ ℕ ↦ multinomialCountPMF r (p i) W * S W) =
            fun W : I →₀ ℕ ↦ multinomialCountPMF r (p i) W * (r : ℝ≥0∞) := funext fun W ↦ by
          by_cases hW : W ∈ (multinomialCountPMF r (p i)).support
          · rw [show S W = (r : ℝ≥0∞) from congrArg (Nat.cast (R := ℝ≥0∞))
              (sum_of_mem_support_multinomialCountPMF hW)]
          · rw [PMF.mem_support_iff, not_not] at hW; simp [hW]
        rw [hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hterm (i : I) : ∑' x : I →₀ ℕ, natConvPMF (Z i) (singleParentOffspringPMF ν p i) x *
          S x = (Z i : ℝ≥0∞) * ∑' r : ℕ, ν r * (r : ℝ≥0∞) := by
        rw [tsum_natConvPMF_mul_of_add (Z i) _ hg0 hg, hsingle]
      simp_rw [hterm, ← Finset.sum_mul, S, Finsupp.sum, Nat.cast_sum]
    simp_rw [hstep, ← mul_assoc, ENNReal.tsum_mul_right, ih, pow_succ, mul_assoc]

private lemma tsum_multitypeMultinomialGenPMF_mul_count_ennreal {I : Type*} [DecidableEq I]
    (ν : PMF ℕ) (p : I → PMF I) (Z₀ : I →₀ ℕ) (hZ₀ : Z₀ ≠ 0) (n : ℕ) (k : I) :
    ∑' Z : I →₀ ℕ, multitypeMultinomialGenPMF ν p Z₀ n Z * (Z k : ℝ≥0∞) =
      ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) * (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n *
        inhomogWalkPMF p Z₀ hZ₀ n k := by
  induction n generalizing k with
  | zero =>
    rw [multitypeMultinomialGenPMF_zero, tsum_eq_single Z₀ (fun Z hZ ↦ by
      simp [PMF.pure_apply_of_ne _ _ hZ]), PMF.pure_apply_self, one_mul,
      inhomogWalkPMF_zero_apply, pow_zero, mul_one]
    have hpos : 0 < Z₀.sum (fun _ c ↦ c) := sum_pos_of_ne_zero hZ₀
    exact (ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)).symm
  | succ n ih =>
    rw [multitypeMultinomialGenPMF_succ, tsum_pmfBind_mul]
    simp_rw [tsum_multitypeMultinomialStepPMF_mul_count]
    rw [show (∑' Z : I →₀ ℕ, multitypeMultinomialGenPMF ν p Z₀ n Z *
          ((∑' r : ℕ, ν r * (r : ℝ≥0∞)) * ∑' i : I, (Z i : ℝ≥0∞) * p i k)) =
        (∑' r : ℕ, ν r * (r : ℝ≥0∞)) *
          ∑' Z : I →₀ ℕ, multitypeMultinomialGenPMF ν p Z₀ n Z *
            ∑' i : I, (Z i : ℝ≥0∞) * p i k by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun Z ↦ mul_left_comm _ _ _]
    rw [pow_succ', show ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) *
          ((∑' r : ℕ, ν r * (r : ℝ≥0∞)) * (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n) *
          inhomogWalkPMF p Z₀ hZ₀ (n + 1) k =
        (∑' r : ℕ, ν r * (r : ℝ≥0∞)) *
          (((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) *
            (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n * inhomogWalkPMF p Z₀ hZ₀ (n + 1) k) by ring]
    congr 1
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have hswap (i : I) : (∑' Z : I →₀ ℕ, multitypeMultinomialGenPMF ν p Z₀ n Z *
          ((Z i : ℝ≥0∞) * p i k)) = (((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) *
          (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n * inhomogWalkPMF p Z₀ hZ₀ n i) * p i k := by
      simp_rw [← mul_assoc, ENNReal.tsum_mul_right, ih i]
    simp_rw [hswap, mul_assoc, ENNReal.tsum_mul_left, ← mul_assoc, inhomogWalkPMF_succ,
      PMF.bind_apply]

/-- **Many-to-One first-moment identity (expected counts formula)**: for all `n : ℕ`, `Z₀ ≠ 0`,
and `k : I`, when `ν` has finite mean `μ`, both `multitypeMultinomialGenPMF` and
`independentWalkHistPMF` have expected type-`k` count `(Z₀.sum _) * μ ^ n * inhomogWalkPMF ...`.
-/
theorem tsum_multitypeMultinomialGenPMF_count_eq_mean {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z₀ : I →₀ ℕ) (hZ₀ : Z₀ ≠ 0)
    (_hmean : Summable fun r : ℕ ↦ (ν r).toReal * (r : ℝ)) (n : ℕ) (k : I) :
    (∑' Z : I →₀ ℕ, (multitypeMultinomialGenPMF ν p Z₀ n Z).toReal * (Z k : ℝ) =
      (Z₀.sum fun _ c ↦ (c : ℝ)) * (∑' r : ℕ, (ν r).toReal * (r : ℝ)) ^ n *
        (inhomogWalkPMF p Z₀ hZ₀ n k).toReal) ∧
    (∑' Z : I →₀ ℕ, (independentWalkHistPMF ν p Z₀ hZ₀ n Z).toReal * (Z k : ℝ) =
      (Z₀.sum fun _ c ↦ (c : ℝ)) * (∑' r : ℕ, (ν r).toReal * (r : ℝ)) ^ n *
        (inhomogWalkPMF p Z₀ hZ₀ n k).toReal) := by
  have hmean_enn_eq : (∑' r : ℕ, ν r * (r : ℝ≥0∞)).toReal = ∑' r : ℕ, (ν r).toReal * (r : ℝ) := by
    rw [ENNReal.tsum_toReal_eq fun r ↦ ENNReal.mul_ne_top (ν.apply_ne_top r)
      (ENNReal.natCast_ne_top r)]
    simp [ENNReal.toReal_mul]
  have hsum_eq : (Z₀.sum fun _ c ↦ (c : ℝ)) = ((Z₀.sum fun _ c ↦ c : ℕ) : ℝ) := by
    simp [Finsupp.sum]
  have henn1 := tsum_multitypeMultinomialGenPMF_mul_count_ennreal ν p Z₀ hZ₀ n k
  have henn2 : ∑' W : I →₀ ℕ, independentWalkHistPMF ν p Z₀ hZ₀ n W * (W k : ℝ≥0∞) =
      ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) * (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n *
        inhomogWalkPMF p Z₀ hZ₀ n k := by
    rw [independentWalkHistPMF_def, tsum_pmfBind_mul]
    simp_rw [tsum_multinomialCountPMF_mul_count, ← mul_assoc, ENNReal.tsum_mul_right]
    exact congrArg (· * inhomogWalkPMF p Z₀ hZ₀ n k)
      (tsum_multitypeMultinomialGenPMF_mul_sum ν p Z₀ n)
  have htoReal (P : PMF (I →₀ ℕ)) (hP : ∑' Z : I →₀ ℕ, P Z * (Z k : ℝ≥0∞) =
        ((Z₀.sum (fun _ c ↦ c) : ℕ) : ℝ≥0∞) * (∑' r : ℕ, ν r * (r : ℝ≥0∞)) ^ n *
          inhomogWalkPMF p Z₀ hZ₀ n k) :
      ∑' Z : I →₀ ℕ, (P Z).toReal * (Z k : ℝ) =
        (Z₀.sum fun _ c ↦ (c : ℝ)) * (∑' r : ℕ, (ν r).toReal * (r : ℝ)) ^ n *
          (inhomogWalkPMF p Z₀ hZ₀ n k).toReal := by
    have hf : ∀ Z : I →₀ ℕ, P Z * (Z k : ℝ≥0∞) ≠ ⊤ :=
      fun Z ↦ ENNReal.mul_ne_top (P.apply_ne_top Z) (ENNReal.natCast_ne_top _)
    have hcongr : (fun Z : I →₀ ℕ ↦ (P Z).toReal * (Z k : ℝ)) =
        fun Z : I →₀ ℕ ↦ (P Z * (Z k : ℝ≥0∞)).toReal :=
      funext fun Z ↦ by simp [ENNReal.toReal_mul]
    rw [hcongr, ← ENNReal.tsum_toReal_eq hf, hP, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, hmean_enn_eq, hsum_eq]
  exact ⟨htoReal _ henn1, htoReal _ henn2⟩

/-- **Many-to-One first-moment identity**: for all `n : ℕ`, `Z₀ ≠ 0`, and `k : I`, when `ν` has
finite mean, `multitypeMultinomialGenPMF` and `independentWalkHistPMF` agree in expectation. -/
theorem tsum_multitypeMultinomialGenPMF_count_eq {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z₀ : I →₀ ℕ) (hZ₀ : Z₀ ≠ 0)
    (hmean : Summable fun r : ℕ ↦ (ν r).toReal * (r : ℝ)) (n : ℕ) (k : I) :
    ∑' Z : I →₀ ℕ, (multitypeMultinomialGenPMF ν p Z₀ n Z).toReal * (Z k : ℝ) =
      ∑' Z : I →₀ ℕ, (independentWalkHistPMF ν p Z₀ hZ₀ n Z).toReal * (Z k : ℝ) :=
  let h := tsum_multitypeMultinomialGenPMF_count_eq_mean ν p Z₀ hZ₀ hmean n k
  h.1.trans h.2.symm

end MultitypePMF

/-! ### 2. Diffusive Spreading Lower Bound (``) -/

section SpreadingProb

/-- **Lemma 3.2 (``)**: for an i.i.d. sequence of `d`-dimensional lazy
lattice steps (`1 ≤ d`), there exists `δ > 0` such that eventually
`P(S_{n^2} = v) ≥ δ P(S_{n^2} = 0)` uniformly over the `ℓ_1` sphere `‖v‖_1 = n`, and eventually
`P(S_n = v) ≥ δ P(S_n = 0)` uniformly over the `ℓ_1` ball `‖v‖_1 ≤ √n`. -/
theorem exists_lazy_walk_spreading_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {X : ℕ → Ω → Fin d → ℤ} (hindep : iIndepFun X P)
    (hlaw : ∀ t : ℕ, HasLaw (X t) (ProbabilityTheory.lazyLatticeStepMeasure d) P) :
    let S : ℕ → Ω → Fin d → ℤ := fun n ω ↦ ∑ t ∈ Finset.range n, X t ω
    ∃ δ > 0,
      (∀ᶠ n : ℕ in Filter.atTop, ∀ v : Fin d → ℤ,
        (∑ j : Fin d, (v j).natAbs) = n →
          δ * P.real {ω | S (n ^ 2) ω = 0} ≤ P.real {ω | S (n ^ 2) ω = v}) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∀ v : Fin d → ℤ,
        ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) →
          δ * P.real {ω | S n ω = 0} ≤ P.real {ω | S n ω = v}) := by
  intro S
  obtain ⟨δ₁, hδ₁, hsphere⟩ := ProbabilityTheory.exists_lazyLatticeWalk_sphere_lower hd
  obtain ⟨δ₂, hδ₂, hball⟩ := ProbabilityTheory.exists_lazyLatticeWalk_ball_lower hd
  have hprob (m : ℕ) (v : Fin d → ℤ) :
      P.real {ω | S m ω = v} = (ProbabilityTheory.lazyLatticePositionMeasure d m).real {v} :=
    (ProbabilityTheory.hasLaw_sum_range_lazyLatticePositionMeasure hindep hlaw m).measureReal_eq
      (measurableSet_singleton v)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · filter_upwards [hsphere] with n hn v hv
    rw [hprob, hprob]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans (hn v hv)
  · filter_upwards [hball] with n hn v hv
    rw [hprob, hprob]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg).trans (hn v hv)

end SpreadingProb

end Papers.arxiv_2108_04112
