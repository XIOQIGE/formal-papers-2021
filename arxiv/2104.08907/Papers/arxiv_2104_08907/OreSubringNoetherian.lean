module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import Mathlib.Algebra.Field.Opposite
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2104_08907.ClosureRings

/-!
# Left- and Right-Noetherianity of Differential Ore Subrings (`ℚ + A * X`)

This module proves that for any differential field `(K, δ')` over `ℚ` (`σ = AlgHom.id ℚ K`,
`ker δ' = ℚ`, and `∃ t, δ' t = 1`), the subring
`leftConstSubring hσ δ' = ℚ + OreExtension σ δ' * X` of Ore polynomials with degree-0 left
coefficient in `ℚ` is left Noetherian (`IsNoetherianRing`).

This provides the noncommutative local-like Noetherian building block used in
`Papers.arxiv_2104_08907.NoetherianCounterexample` for the counterexample to noncommutative
Example 3.11(1) of `arXiv:2104.08907`.

## Main declarations

- `Papers.arxiv_2104_08907.leftConstSubring`: subring `ℚ + OreExtension σ δ' * X`.
- `Papers.arxiv_2104_08907.leftConstProj`: canonical ring homomorphism
  `leftConstSubring hσ δ' →+* ℚ`.
- `Papers.arxiv_2104_08907.isNoetherian_leftConstSubring_module`:
  `IsNoetherian (leftConstSubring hσ δ') (OreExtension σ δ')`.
- `Papers.arxiv_2104_08907.isNoetherianRing_leftConstSubring`:
  `IsNoetherianRing (leftConstSubring hσ δ')`.

## Formalization Notes

Used in the Example 3.11(1) counterexample (`README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

noncomputable section OreSubringNoetherian

open TauCeti TauCeti.OreExtension

section LeftConstSubring

private lemma monomial_mul_X_eq {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (δ' : SigmaDerivation σ) (n : ℕ) (a : K) :
    monomial (σ := σ) (δ := δ') n a * X = monomial (n + 1) a := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, C_mul_X_pow_eq_monomial]

private lemma coeff_C_zero' {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (δ' : SigmaDerivation σ) (a : K) :
    coeff (C (σ := σ) (δ := δ') a) 0 = a := by
  simp [coeff_C]

/-- Degree-0 left coefficient of `u * X` vanishes. -/
theorem coeff_mul_X_zero {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (δ' : SigmaDerivation σ) (u : OreExtension σ δ') :
    coeff (u * X) 0 = 0 := by
  induction u using induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    rw [add_mul, coeff_add, monomial_mul_X_eq, coeff_monomial]
    simp [ih]

/-- Decomposition `p = C c + u * X` for any Ore polynomial `p`. -/
theorem exists_add_mul_X {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (δ' : SigmaDerivation σ) (p : OreExtension σ δ') :
    ∃ (c : K) (u : OreExtension σ δ'), p = C c + u * X := by
  induction p using induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add n a q _ _ ih =>
    rcases ih with ⟨cq, uq, hq⟩
    cases n with
    | zero =>
      refine ⟨a + cq, uq, ?_⟩
      rw [hq, monomial_zero_left, map_add, add_assoc]
    | succ m =>
      refine ⟨cq, monomial m a + uq, ?_⟩
      rw [hq, ← monomial_mul_X_eq, add_mul]
      abel

private lemma coeff_mul_zero_of_coeff0_rat {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    {a b : OreExtension σ δ'}
    (_ha : ∃ q : ℚ, algebraMap ℚ K q = coeff a 0)
    (hb : ∃ q : ℚ, algebraMap ℚ K q = coeff b 0) :
    coeff (a * b) 0 = coeff a 0 * coeff b 0 := by
  rcases hb with ⟨qb, hqb⟩
  have ha_eq : a = C (coeff a 0) + (a - C (coeff a 0)) := (add_sub_cancel _ _).symm
  have hb_eq : b = C (coeff b 0) + (b - C (coeff b 0)) := (add_sub_cancel _ _).symm
  have hsub_coeff : ∀ z : OreExtension σ δ', coeff (z - C (coeff z 0)) 0 = 0 := fun z ↦ by
    rw [coeff_sub, coeff_C_zero', sub_self]
  have hmul_X : ∀ p : OreExtension σ δ', coeff p 0 = 0 →
      ∃ p' : OreExtension σ δ', p = p' * X := by
    intro p hp0
    obtain ⟨c, u, hpu⟩ := exists_add_mul_X δ' p
    have hc0 : c = 0 := by
      have := congrArg (fun z ↦ coeff z 0) hpu
      rw [hp0, coeff_add, coeff_C_zero', coeff_mul_X_zero, add_zero] at this
      exact this.symm
    refine ⟨u, ?_⟩
    rw [hpu, hc0, map_zero, zero_add]
  obtain ⟨a', ha'⟩ := hmul_X (a - C (coeff a 0)) (hsub_coeff a)
  obtain ⟨b', hb'⟩ := hmul_X (b - C (coeff b 0)) (hsub_coeff b)
  have hcomm_b : (X : OreExtension σ δ') * C (coeff b 0) = C (coeff b 0) * X := by
    have hbσ : σ (coeff b 0) = coeff b 0 := AlgHom.congr_fun hσ (coeff b 0)
    have hbδ : δ' (coeff b 0) = 0 := by
      rw [← hqb]
      exact SigmaDerivation.map_algebraMap δ' qb
    rw [X_mul_C, hbσ, hbδ, map_zero, add_zero]
  have hdecomp : a * b = C (coeff a 0 * coeff b 0) +
      (a' * C (coeff b 0) + C (coeff a 0) * b' + a' * (X * b')) * X := by
    calc
      a * b = (C (coeff a 0) + a' * X) * (C (coeff b 0) + b' * X) := by
        conv_lhs => rw [ha_eq, hb_eq, ha', hb']
      _ = C (coeff a 0 * coeff b 0) + a' * C (coeff b 0) * X +
          (C (coeff a 0) * b' * X + a' * (X * b') * X) := by
        rw [add_mul, mul_add, mul_add, ← C_mul]
        simp only [mul_assoc]
        rw [hcomm_b]
        abel
      _ = C (coeff a 0 * coeff b 0) +
          (a' * C (coeff b 0) + C (coeff a 0) * b' + a' * (X * b')) * X := by
        rw [add_mul, add_mul]
        simp only [add_assoc]
  rw [hdecomp, coeff_add, coeff_C_zero', coeff_mul_X_zero, add_zero]

variable {K : Type*} [DivisionRing K] [Algebra ℚ K]
  {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)

/-- The subring `ℚ + OreExtension σ δ' * X` consisting of Ore polynomials whose degree-0 left
coefficient lies in `ℚ`. -/
def leftConstSubring : Subring (OreExtension σ δ') where
  carrier := {p | ∃ q : ℚ, algebraMap ℚ K q = coeff p 0}
  one_mem' := ⟨1, by rw [map_one, ← C_one, coeff_C_zero']⟩
  mul_mem' {a b} ha hb := by
    have hmul0 := coeff_mul_zero_of_coeff0_rat hσ δ' ha hb
    rcases ha with ⟨qa, hqa⟩
    rcases hb with ⟨qb, hqb⟩
    exact ⟨qa * qb, by rw [hmul0, ← hqa, ← hqb, map_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨qa, hqa⟩
    rcases hb with ⟨qb, hqb⟩
    exact ⟨qa + qb, by rw [map_add, coeff_add, hqa, hqb]⟩
  neg_mem' {a} ha := by
    rcases ha with ⟨qa, hqa⟩
    exact ⟨-qa, by rw [map_neg, coeff_neg, hqa]⟩

/-- Any left multiple `u * X` belongs to `leftConstSubring hσ δ'`. -/
theorem mul_X_mem_leftConstSubring (u : OreExtension σ δ') :
    u * X ∈ leftConstSubring hσ δ' :=
  ⟨0, by rw [map_zero, coeff_mul_X_zero]⟩

/-- Every rational scalar `C (algebraMap ℚ K q)` belongs to `leftConstSubring hσ δ'`. -/
theorem algebraMap_rat_mem_leftConstSubring (q : ℚ) :
    C (σ := σ) (δ := δ') (algebraMap ℚ K q) ∈ leftConstSubring hσ δ' :=
  ⟨q, by rw [coeff_C_zero']⟩

/-- Canonical projection `leftConstSubring hσ δ' →+* ℚ` extracting the constant `ℚ`-term. -/
def leftConstProj : leftConstSubring hσ δ' →+* ℚ where
  toFun a := a.2.choose
  map_one' := (algebraMap ℚ K).injective <| by
    have h1 := (1 : leftConstSubring hσ δ').2.choose_spec
    change algebraMap ℚ K _ = coeff (1 : OreExtension σ δ') 0 at h1
    rw [h1, ← C_one, coeff_C_zero', map_one]
  map_mul' a b := (algebraMap ℚ K).injective <| by
    have ha := a.2.choose_spec
    have hb := b.2.choose_spec
    have hab := (a * b).2.choose_spec
    change algebraMap ℚ K _ = coeff (a.1 * b.1) 0 at hab
    change algebraMap ℚ K _ = coeff a.1 0 at ha
    change algebraMap ℚ K _ = coeff b.1 0 at hb
    rw [map_mul, ha, hb, hab]
    exact coeff_mul_zero_of_coeff0_rat hσ δ' a.2 b.2
  map_zero' := (algebraMap ℚ K).injective <| by
    have h0 := (0 : leftConstSubring hσ δ').2.choose_spec
    change algebraMap ℚ K _ = coeff (0 : OreExtension σ δ') 0 at h0
    rw [h0, coeff_zero, map_zero]
  map_add' a b := (algebraMap ℚ K).injective <| by
    have ha := a.2.choose_spec
    have hb := b.2.choose_spec
    have hab := (a + b).2.choose_spec
    change algebraMap ℚ K _ = coeff (a.1 + b.1) 0 at hab
    change algebraMap ℚ K _ = coeff a.1 0 at ha
    change algebraMap ℚ K _ = coeff b.1 0 at hb
    rw [map_add, ha, hb, hab, coeff_add]

/-- Characterization of `ker (leftConstProj hσ δ')` via vanishing of the degree-0 coefficient. -/
theorem leftConstProj_eq_zero_iff (a : leftConstSubring hσ δ') :
    leftConstProj hσ δ' a = 0 ↔ coeff a.1 0 = 0 := by
  have hspec := a.2.choose_spec
  change algebraMap ℚ K (leftConstProj hσ δ' a) = coeff a.1 0 at hspec
  constructor
  · intro h0
    rw [← hspec, h0, map_zero]
  · intro hc0
    exact (algebraMap ℚ K).injective (by rw [hspec, hc0, map_zero])

/-- `leftConstProj` sends `C (algebraMap ℚ K q)` to `q`. -/
theorem leftConstProj_C_rat (q : ℚ) :
    leftConstProj hσ δ' ⟨C (algebraMap ℚ K q), algebraMap_rat_mem_leftConstSubring hσ δ' q⟩ = q :=
  (algebraMap ℚ K).injective <|
    ((algebraMap_rat_mem_leftConstSubring hσ δ' q).choose_spec).trans
      (coeff_C_zero' δ' (algebraMap ℚ K q))

private lemma eq_add_mul_C_of_delta_eq_one {t : K} (ht : δ' t = 1)
    (b : OreExtension σ δ') :
    ∃ r₁ r₂ : leftConstSubring hσ δ', b = r₁.1 + r₂.1 * C t := by
  obtain ⟨c, u, rfl⟩ := exists_add_mul_X δ' b
  have hXt : (X : OreExtension σ δ') * C t = C (σ t) * X + 1 := by
    rw [X_mul_C, ht, C_one]
  have hC : (C (σ := σ) (δ := δ') c * X) * C t - C (c * σ t) * X = C c := by
    calc
      (C (σ := σ) (δ := δ') c * X) * C t - C (c * σ t) * X
        = C c * (X * C t) - C (c * σ t) * X := by rw [mul_assoc]
      _ = C c * (C (σ t) * X + 1) - C (c * σ t) * X := by rw [hXt]
      _ = C (c * σ t) * X + C c - C (c * σ t) * X := by
        rw [mul_add, mul_one, ← mul_assoc, ← C_mul]
      _ = C c := add_sub_cancel_left _ _
  refine ⟨⟨(u - C (c * σ t)) * X, mul_X_mem_leftConstSubring hσ δ' _⟩,
    ⟨C c * X, mul_X_mem_leftConstSubring hσ δ' _⟩, ?_⟩
  calc
    C c + u * X = ((C c * X) * C t - C (c * σ t) * X) + u * X := by rw [hC]
    _ = (u - C (c * σ t)) * X + (C c * X) * C t := by
      rw [sub_mul]; abel

private lemma wronskian_linear_bound
    (hker : ∀ x : K, δ' x = 0 → ∃ q : ℚ, algebraMap ℚ K q = x)
    {w : OreExtension σ δ'} (hw : w ≠ 0)
    {m : ℕ} (v : Fin m → OreExtension σ δ')
    (hvX : ∀ i : Fin m, X * v i ∈ Ideal.span {w})
    (hli : LinearIndependent ℚ
      (fun i : Fin m ↦ Submodule.Quotient.mk (p := Ideal.span {w}) (v i))) :
    m ≤ w.natDegree := by
  have hindepK : ∀ (s : Finset (Fin m)) (f : Fin m → K),
      ∑ i ∈ s, C (σ := σ) (δ := δ') (f i) * v i ∈ Ideal.span {w} →
      ∀ i ∈ s, f i = 0 := by
    intro s
    induction hcard : s.card using Nat.strong_induction_on generalizing s with
    | ind k ih =>
      intro f hsum i hi
      by_contra hfi
      let g : Fin m → K := fun j ↦ (f i)⁻¹ * f j
      have hsum_g : ∑ j ∈ s, C (σ := σ) (δ := δ') (g j) * v j ∈ Ideal.span {w} := by
        have heq : ∑ j ∈ s, C (σ := σ) (δ := δ') (g j) * v j =
            C (f i)⁻¹ * ∑ j ∈ s, C (f j) * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← C_mul]
        rw [heq]
        exact (Ideal.span {w}).mul_mem_left _ hsum
      have hsum_X : X * ∑ j ∈ s, C (σ := σ) (δ := δ') (g j) * v j ∈ Ideal.span {w} :=
        (Ideal.span {w}).mul_mem_left X hsum_g
      have hX_expand :
          X * ∑ j ∈ s, C (σ := σ) (δ := δ') (g j) * v j =
            ∑ j ∈ s, C (σ (g j)) * (X * v j) +
              ∑ j ∈ s, C (δ' (g j)) * v j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, X_mul_C, add_mul, mul_assoc]
      have hXv_mem : ∑ j ∈ s, C (σ (g j)) * (X * v j) ∈ Ideal.span {w} :=
        Submodule.sum_mem _ fun j _ ↦ (Ideal.span {w}).mul_mem_left _ (hvX j)
      have hdelta_mem : ∑ j ∈ s, C (σ := σ) (δ := δ') (δ' (g j)) * v j ∈ Ideal.span {w} := by
        have hsub := (Ideal.span {w}).sub_mem hsum_X hXv_mem
        rwa [hX_expand, add_sub_cancel_left] at hsub
      have hgi : g i = 1 := inv_mul_cancel₀ hfi
      have hdi0 : δ' (g i) = 0 := by rw [hgi, SigmaDerivation.map_one]
      have hdelta_erase :
          ∑ j ∈ s.erase i, C (σ := σ) (δ := δ') (δ' (g j)) * v j ∈ Ideal.span {w} := by
        have heq : ∑ j ∈ s, C (σ := σ) (δ := δ') (δ' (g j)) * v j =
            C (δ' (g i)) * v i + ∑ j ∈ s.erase i, C (δ' (g j)) * v j :=
          (Finset.add_sum_erase s _ hi).symm
        rwa [heq, hdi0, map_zero, zero_mul, zero_add] at hdelta_mem
      have hcard_lt : (s.erase i).card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hi
      have hδ_zero : ∀ j ∈ s, δ' (g j) = 0 := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; exact hdi0
        · exact ih (s.erase i).card hcard_lt (s.erase i) rfl (fun t ↦ δ' (g t))
            hdelta_erase j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      choose q hq using fun j (hj : j ∈ s) ↦ hker (g j) (hδ_zero j hj)
      let q' : Fin m → ℚ := fun j ↦ if hj : j ∈ s then q j hj else 0
      have hq_rel : ∑ j ∈ s, q' j • Submodule.Quotient.mk (p := Ideal.span {w}) (v j) = 0 := by
        change ∑ j ∈ s, (Ideal.span {w}).mkQ (q' j • v j) = 0
        rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have heq : ∑ j ∈ s, q' j • v j = ∑ j ∈ s, C (σ := σ) (δ := δ') (g j) * v j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [q', hj, ↓reduceDIte]
          have hsmul : q j hj • v j = C (algebraMap ℚ K (q j hj)) * v j := by
            rw [← smul_eq_C_mul, IsScalarTower.algebraMap_smul]
          rw [hsmul, hq j hj]
        rw [heq]
        exact hsum_g
      have hq'0 := (linearIndependent_iff'.mp hli) s q' hq_rel i hi
      have h10 : (1 : K) = 0 := by
        calc
          (1 : K) = g i := hgi.symm
          _ = algebraMap ℚ K (q i hi) := (hq i hi).symm
          _ = algebraMap ℚ K (q' i) := by simp [q', hi]
          _ = 0 := by rw [hq'0, map_zero]
      exact one_ne_zero h10
  have hw_unit : IsUnit w.leadingCoeff :=
    Ne.isUnit (leadingCoeff_eq_zero.not.mpr hw)
  let r : Fin m → OreExtension σ δ' := fun i ↦ modByUnit (v i) hw_unit
  have hr_deg : ∀ i : Fin m, r i = 0 ∨ (r i).natDegree < w.natDegree :=
    fun i ↦ modByUnit_eq_zero_or_natDegree_lt (v i) hw_unit
  have hr_eq : ∀ i : Fin m,
      Submodule.Quotient.mk (p := Ideal.span {w}) (r i) =
        Submodule.Quotient.mk (p := Ideal.span {w}) (v i) := fun i ↦ by
    rw [Submodule.Quotient.eq]
    have hdiv := divByUnit_mul_add_modByUnit (v i) hw_unit
    have hsub : r i - v i = -(divByUnit (v i) hw_unit * w) := by
      have : divByUnit (v i) hw_unit * w + r i = v i := hdiv
      calc
        r i - v i = r i - (divByUnit (v i) hw_unit * w + r i) := by rw [this]
        _ = -(divByUnit (v i) hw_unit * w) := by abel
    rw [hsub]
    exact (Ideal.span {w}).neg_mem (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
  by_cases hwd : w.natDegree = 0
  · by_contra hm0
    have hm_pos : 0 < m := by omega
    have hr0 : r ⟨0, hm_pos⟩ = 0 := by
      rcases hr_deg ⟨0, hm_pos⟩ with h | h <;> [exact h; omega]
    have hv0 : v ⟨0, hm_pos⟩ ∈ Ideal.span {w} := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hr_eq ⟨0, hm_pos⟩, hr0, Submodule.Quotient.mk_zero]
    have hmem : ∑ i ∈ ({⟨0, hm_pos⟩} : Finset (Fin m)),
        C (σ := σ) (δ := δ') (1 : K) * v i ∈ Ideal.span {w} := by
      simpa using hv0
    exact one_ne_zero (hindepK {⟨0, hm_pos⟩} (fun _ ↦ 1) hmem ⟨0, hm_pos⟩
      (Finset.mem_singleton_self _))
  · have hwd_pos : 0 < w.natDegree := Nat.pos_of_ne_zero hwd
    let row : Fin m → (Fin w.natDegree → K) := fun i j ↦ coeff (r i) j.1
    have hrow_indep : LinearIndependent K row := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      have hr_sum_zero : ∑ t : Fin m, C (σ := σ) (δ := δ') (f t) * r t = 0 := by
        ext n
        rw [finsetSum_coeff, coeff_zero]
        have hcoeff_sum : ∀ (t : Fin m),
            coeff (C (σ := σ) (δ := δ') (f t) * r t) n = f t * coeff (r t) n := by
          intro t
          rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul]
        simp_rw [hcoeff_sum]
        by_cases hn : n < w.natDegree
        · simpa [row] using congrFun hf ⟨n, hn⟩
        · refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hrt0 : coeff (r t) n = 0 := by
            rcases hr_deg t with hrt | hlt
            · rw [hrt, coeff_zero]
            · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (Nat.le_of_not_lt hn))
          rw [hrt0, mul_zero]
      have hv_sum_mem : ∑ t : Fin m, C (σ := σ) (δ := δ') (f t) * v t ∈ Ideal.span {w} := by
        have hdiff : ∑ t : Fin m, C (σ := σ) (δ := δ') (f t) * (v t - r t) ∈ Ideal.span {w} := by
          refine Submodule.sum_mem _ fun t _ ↦ (Ideal.span {w}).mul_mem_left _ ?_
          rw [← Submodule.Quotient.mk_eq_zero]
          change (Ideal.span {w}).mkQ (v t - r t) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr (hr_eq t).symm
        have heq : ∑ t : Fin m, C (σ := σ) (δ := δ') (f t) * v t =
            ∑ t : Fin m, C (σ := σ) (δ := δ') (f t) * (v t - r t) +
              ∑ t : Fin m, C (σ := σ) (δ := δ') (f t) * r t := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← mul_add, sub_add_cancel]
        rw [heq, hr_sum_zero, add_zero]
        exact hdiff
      exact hindepK Finset.univ f hv_sum_mem i (Finset.mem_univ i)
    simpa [Module.finrank_pi] using hrow_indep.fintype_card_le_finrank

/-- Finite-dimensionality bound in a `ℚ`-quotient implies finite generation over `ℚ`. -/
theorem isFG_rat_quotient_of_bound {B : Type*} [AddCommGroup B] [Module ℚ B]
    {J : Submodule ℚ B} {V : Submodule ℚ B} {N : ℕ}
    (hbound : ∀ (m : ℕ) (v : Fin m → B), (∀ i, v i ∈ V) →
      LinearIndependent ℚ (fun i ↦ J.mkQ (v i)) → m ≤ N) :
    (V.map J.mkQ).FG := by
  classical
  let Q : Submodule ℚ (B ⧸ J) := V.map J.mkQ
  by_contra hnotfg
  have hex : ∀ k : ℕ, ∃ u : Fin k → B ⧸ J, (∀ i, u i ∈ Q) ∧ LinearIndependent ℚ u := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨u, huQ, huli⟩ := ih
      have hle : Submodule.span ℚ (Set.range u) ≤ Q :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr huQ)
      have hne : Submodule.span ℚ (Set.range u) ≠ Q := fun heq ↦ by
        apply hnotfg
        change Q.FG
        rw [← heq]
        exact Submodule.fg_span (Set.finite_range u)
      have hlt : Submodule.span ℚ (Set.range u) < Q := lt_of_le_of_ne hle hne
      obtain ⟨y, hyQ, hynot⟩ := IsConcreteLE.exists_of_lt hlt
      refine ⟨Fin.cons y u, fun i ↦ ?_, LinearIndependent.finCons huli hynot⟩
      refine Fin.cases ?_ huQ i
      exact hyQ
  obtain ⟨u, huQ, huli⟩ := hex (N + 1)
  have hv_ex : ∀ i : Fin (N + 1), ∃ v : B, v ∈ V ∧ J.mkQ v = u i :=
    fun i ↦ Submodule.mem_map.mp (huQ i)
  choose v hvV hvu using hv_ex
  have hli' : LinearIndependent ℚ (fun i ↦ J.mkQ (v i)) := by
    simpa only [hvu] using huli
  have hle := hbound (N + 1) v hvV hli'
  omega

/-- `OreExtension σ δ'` is a Noetherian left module over `leftConstSubring hσ δ'` whenever
`σ = id`, `ker δ' = ℚ`, and `∃ t, δ' t = 1`. -/
theorem isNoetherian_leftConstSubring_module
    (hker : ∀ x : K, δ' x = 0 → ∃ q : ℚ, algebraMap ℚ K q = x)
    {t : K} (ht : δ' t = 1) :
    IsNoetherian (leftConstSubring hσ δ') (OreExtension σ δ') := by
  classical
  let R₂ := leftConstSubring hσ δ'
  let B := OreExtension σ δ'
  refine ⟨fun V ↦ ?_⟩
  by_cases hV : V = ⊥
  · rw [hV]; exact Submodule.fg_bot
  · obtain ⟨v₀, hv₀V, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    let S : Set B := {z : B | ∃ (b v : B), v ∈ V ∧ z = (b * X) * v}
    let G : AddSubgroup B := AddSubgroup.closure S
    have hG_mul : ∀ (c z : B), z ∈ G → c * z ∈ G := by
      intro c z hz
      induction hz using AddSubgroup.closure_induction with
      | mem _ hx =>
        rcases hx with ⟨b, v, hv, rfl⟩
        rw [← mul_assoc c (b * X) v, ← mul_assoc c b X]
        exact AddSubgroup.subset_closure ⟨c * b, v, hv, rfl⟩
      | zero => rw [mul_zero]; exact G.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact G.add_mem hx hy
      | neg x _ hx => rw [mul_neg]; exact G.neg_mem hx
    let J : Ideal B :=
      { carrier := G
        zero_mem' := G.zero_mem
        add_mem' := G.add_mem
        smul_mem' := fun c _ hx ↦ hG_mul c _ hx }
    have hJ_le_V : (J : Set B) ⊆ V := by
      have hG_V : ∀ z ∈ G, z ∈ V := by
        intro z hzG
        induction hzG using AddSubgroup.closure_induction with
        | mem _ hx =>
          rcases hx with ⟨b, v, hv, rfl⟩
          exact V.smul_mem ⟨b * X, mul_X_mem_leftConstSubring hσ δ' b⟩ hv
        | zero => exact V.zero_mem
        | add _ _ _ _ hx hy => exact V.add_mem hx hy
        | neg _ _ hx => exact V.neg_mem hx
      exact fun z hz ↦ hG_V z hz
    have hJ_ne : J ≠ ⊥ := by
      intro hbot
      have hXv : X * v₀ ∈ J :=
        AddSubgroup.subset_closure ⟨1, v₀, hv₀V, by rw [one_mul]⟩
      rw [hbot, Submodule.mem_bot] at hXv
      have hX_ne : (X : B) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : B ↦ coeff p 1) h0
        simp at this
      exact (mul_eq_zero.mp hXv).elim hX_ne hv₀_ne
    obtain ⟨w, hw_monic, hJw⟩ := exists_monic_span_singleton_of_ne_bot hJ_ne
    have hw_ne : w ≠ 0 := hw_monic.ne_zero
    have hsmul_rat : ∀ (q : ℚ) (v : B),
        q • v = (⟨C (algebraMap ℚ K q), algebraMap_rat_mem_leftConstSubring hσ δ' q⟩ : R₂) • v :=
      fun q v ↦ by
        change q • v = C (algebraMap ℚ K q) * v
        rw [← smul_eq_C_mul, IsScalarTower.algebraMap_smul]
    let V_Q : Submodule ℚ B :=
      { carrier := (V : Set B)
        zero_mem' := V.zero_mem
        add_mem' := V.add_mem
        smul_mem' := fun q v hv ↦ by
          change q • v ∈ V
          rw [hsmul_rat q v]
          exact V.smul_mem _ hv }
    let J_Q : Submodule ℚ B := J.restrictScalars ℚ
    have hQ_fg : (V_Q.map J_Q.mkQ).FG := by
      refine isFG_rat_quotient_of_bound (N := w.natDegree) fun m v hvV hli ↦ ?_
      have hvX : ∀ i : Fin m, X * v i ∈ Ideal.span {w} := fun i ↦ by
        rw [← hJw]
        exact AddSubgroup.subset_closure ⟨1, v i, hvV i, by rw [one_mul]⟩
      have hli' : LinearIndependent ℚ
          (fun i ↦ Submodule.Quotient.mk (p := Ideal.span {w}) (v i)) := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        have hf' : ∑ i, f i • J_Q.mkQ (v i) = 0 := by
          change ∑ i : Fin m, J_Q.mkQ (f i • v i) = 0
          rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change ∑ i, f i • v i ∈ J
          rw [hJw]
          have hf0 : (Ideal.span {w}).mkQ (∑ i, f i • v i) = 0 := by
            rw [map_sum]
            exact hf
          exact (Submodule.Quotient.mk_eq_zero (Ideal.span {w})).mp hf0
        exact (Fintype.linearIndependent_iff.mp hli) f hf'
      exact wronskian_linear_bound δ' hker hw_ne v hvX hli'
    rcases hQ_fg with ⟨s, hs⟩
    let lift : (B ⧸ J_Q) → B :=
      fun x ↦ if hx : x ∈ V_Q.map J_Q.mkQ then (Submodule.mem_map.mp hx).choose else 0
    have hlift_mem : ∀ x ∈ s, lift x ∈ V := by
      intro x hx
      have hxQ : x ∈ V_Q.map J_Q.mkQ := by rw [← hs]; exact Submodule.subset_span hx
      simp only [lift, hxQ, ↓reduceDIte]
      exact (Submodule.mem_map.mp hxQ).choose_spec.1
    have hlift_mk : ∀ x ∈ s, J_Q.mkQ (lift x) = x := by
      intro x hx
      have hxQ : x ∈ V_Q.map J_Q.mkQ := by rw [← hs]; exact Submodule.subset_span hx
      simp only [lift, hxQ, ↓reduceDIte]
      exact (Submodule.mem_map.mp hxQ).choose_spec.2
    let gens : Finset B := s.image lift ∪ {w, C t * w}
    have hgens_V : (gens : Set B) ⊆ V := by
      intro x hx
      simp only [gens, Finset.coe_union, Finset.coe_image, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_union, Set.mem_image, Finset.mem_coe,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩ | hx | hx
      · exact hlift_mem y hy
      · rw [hx]; exact hJ_le_V (hJw ▸ Ideal.subset_span (Set.mem_singleton w))
      · rw [hx]
        exact hJ_le_V (hJw ▸ Ideal.mul_mem_left _ (C t) (Ideal.subset_span (Set.mem_singleton w)))
    refine ⟨gens, le_antisymm (Submodule.span_le.mpr hgens_V) fun v hvV ↦ ?_⟩
    have hvQ : J_Q.mkQ v ∈ Submodule.span ℚ (s : Set (B ⧸ J_Q)) := by
      rw [hs]; exact Submodule.mem_map_of_mem hvV
    have hs_eq : (s : Set (B ⧸ J_Q)) = J_Q.mkQ '' (s.image lift : Set B) := by
      ext x; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun hx ↦ ⟨lift x, ⟨x, hx, rfl⟩, hlift_mk x hx⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ by rwa [← hxy, hlift_mk y hy]⟩
    rw [hs_eq, ← Submodule.map_span] at hvQ
    obtain ⟨z, hz_span, hzv⟩ := Submodule.mem_map.mp hvQ
    have hspan_rat_to_R2 : ∀ y ∈ Submodule.span ℚ (s.image lift : Set B),
        y ∈ Submodule.span R₂ (gens : Set B) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_coe.mp hx))
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul q x _ ha =>
        rw [hsmul_rat q x]
        exact Submodule.smul_mem _ _ ha
    have hz_R2 : z ∈ Submodule.span R₂ (gens : Set B) := hspan_rat_to_R2 z hz_span
    have hvz_J : v - z ∈ J := by
      change v - z ∈ J_Q
      rw [← Submodule.Quotient.mk_eq_zero J_Q]
      change J_Q.mkQ (v - z) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hzv.symm
    rw [hJw] at hvz_J
    obtain ⟨b, hbw⟩ := Ideal.mem_span_singleton'.mp hvz_J
    obtain ⟨r₁, r₂, rfl⟩ := eq_add_mul_C_of_delta_eq_one hσ δ' ht b
    have hvz_R2 : v - z ∈ Submodule.span R₂ (gens : Set B) := by
      rw [← hbw, add_mul, mul_assoc]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ r₁
          (Submodule.subset_span (Finset.mem_union_right _ (by simp)))
      · exact Submodule.smul_mem _ r₂
          (Submodule.subset_span (Finset.mem_union_right _ (by simp)))
    simpa only [add_sub_cancel] using Submodule.add_mem _ hz_R2 hvz_R2

/-- `leftConstSubring hσ δ'` is a left Noetherian ring whenever `σ = id`, `ker δ' = ℚ`, and
`∃ t, δ' t = 1`. -/
theorem isNoetherianRing_leftConstSubring
    (hker : ∀ x : K, δ' x = 0 → ∃ q : ℚ, algebraMap ℚ K q = x)
    {t : K} (ht : δ' t = 1) :
    IsNoetherianRing (leftConstSubring hσ δ') := by
  classical
  let R₂ := leftConstSubring hσ δ'
  let B := OreExtension σ δ'
  let M : Ideal R₂ := RingHom.ker (leftConstProj hσ δ')
  rw [isNoetherianRing_iff, isNoetherian_iff_submodule_quotient (S := M)]
  refine ⟨?_, ?_⟩
  · let φ : B →ₗ[R₂] M :=
      { toFun := fun b ↦
          ⟨⟨b * X, mul_X_mem_leftConstSubring hσ δ' b⟩,
            RingHom.mem_ker.mpr ((leftConstProj_eq_zero_iff hσ δ' _).mpr
              (coeff_mul_X_zero δ' b))⟩
        map_add' := fun a b ↦ Subtype.ext <| Subtype.ext <| add_mul a b X
        map_smul' := fun r b ↦ Subtype.ext <| Subtype.ext <| by
          change (r.1 * b) * X = r.1 * (b * X)
          rw [mul_assoc] }
    have hbij : Function.Bijective φ := by
      refine ⟨fun a b hab ↦ ?_, fun ⟨⟨m, hm⟩, hm_ker⟩ ↦ ?_⟩
      · have h0 : (a - b) * X = 0 := by
          have := congrArg (fun z : M ↦ z.1.1) hab
          dsimp [φ] at this
          rw [sub_mul, this, sub_self]
        have hX_ne : (X : B) ≠ 0 := fun hX0 ↦ by
          have := congrArg (fun p : B ↦ coeff p 1) hX0
          simp at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hX_ne)
      · have hc0 : coeff m 0 = 0 :=
          (leftConstProj_eq_zero_iff hσ δ' ⟨m, hm⟩).mp (RingHom.mem_ker.mp hm_ker)
        obtain ⟨c, u, hcu⟩ := exists_add_mul_X δ' m
        have hc : c = 0 := by
          have := congrArg (fun p : B ↦ coeff p 0) hcu
          rw [hc0, coeff_add, coeff_C_zero', coeff_mul_X_zero, add_zero] at this
          exact this.symm
        refine ⟨u, Subtype.ext <| Subtype.ext ?_⟩
        change u * X = m
        rw [hcu, hc, map_zero, zero_add]
    exact (LinearEquiv.isNoetherian_iff (LinearEquiv.ofBijective φ hbij)).mp
      (isNoetherian_leftConstSubring_module hσ δ' hker ht)
  · refine ⟨fun U ↦ ?_⟩
    by_cases hU : U = ⊥
    · rw [hU]; exact Submodule.fg_bot
    · obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective M u
      have hrM : r ∉ M := fun hr ↦ hu0 ((Submodule.Quotient.mk_eq_zero M).mpr hr)
      have hq0 : leftConstProj hσ δ' r ≠ 0 := fun h0 ↦ hrM (RingHom.mem_ker.mpr h0)
      let q : ℚ := leftConstProj hσ δ' r
      let qC : R₂ := ⟨C (algebraMap ℚ K q), algebraMap_rat_mem_leftConstSubring hσ δ' q⟩
      let qInvC : R₂ := ⟨C (algebraMap ℚ K q⁻¹), algebraMap_rat_mem_leftConstSubring hσ δ' q⁻¹⟩
      have hsubM : r - qC ∈ M := by
        rw [RingHom.mem_ker, map_sub, leftConstProj_C_rat, sub_self]
      have hmk_eq : Submodule.Quotient.mk (p := M) qC = Submodule.Quotient.mk r := by
        rw [Submodule.Quotient.eq, ← neg_sub]
        exact M.neg_mem hsubM
      have h1U : (Submodule.Quotient.mk (p := M) 1) ∈ U := by
        have hmul_eq : qInvC * qC = 1 := Subtype.ext <| by
          change C (algebraMap ℚ K q⁻¹) * C (algebraMap ℚ K q) = 1
          rw [← C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one, C_one]
        have hqU : Submodule.Quotient.mk (p := M) qC ∈ U := hmk_eq ▸ huU
        have := U.smul_mem qInvC hqU
        rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, hmul_eq] at this
      refine ⟨{Submodule.Quotient.mk (p := M) 1}, le_antisymm
        (Submodule.span_le.mpr (by simpa using h1U)) fun x _ ↦ ?_⟩
      obtain ⟨r', rfl⟩ := Submodule.Quotient.mk_surjective M x
      have hmk_smul : Submodule.Quotient.mk (p := M) r' =
          r' • Submodule.Quotient.mk (p := M) 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hmk_smul]
      exact Submodule.smul_mem _ r' (Submodule.subset_span (by simp))

end LeftConstSubring

end OreSubringNoetherian

end Papers.arxiv_2104_08907
