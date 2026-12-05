module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Bovdi, Attila Maroti, "On partial
   augmentations of elements in integral group rings", arXiv:2108.06977,
   https://arxiv.org/abs/2108.06977, DOI: https://doi.org/10.1142/s0219498823501724. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06977.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Conjugacy-Class Inner Sums, Tuple Expansions, and Cyclic-Shift Orbits

This module develops the conjugacy-class partial-augmentation sum infrastructure, double-divisor
Möbius telescoping, ordered tuple expansions of group-ring powers, and cyclic-shift orbit-length
divisibility from Sections 1 and 2 of Victor Bovdi and Attila Maróti,
*On partial augmentations of elements in integral group rings* (`arXiv:2108.06977`,
`main.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06977.hasRootPowConj`,
  `Papers.arxiv_2108_06977.hasRootPowConj_isConj`: conjugacy-invariant root-and-power predicate
  `IsConj (x ^ b) s ∧ ∃ y : G, y ^ a = x ^ b`.
* `Papers.arxiv_2108_06977.conjClassSumWhere`,
  `Papers.arxiv_2108_06977.conjClassSumWhere_eq_sum_fintype`,
  `Papers.arxiv_2108_06977.conjClassSumWhere_eq_partialAugmentation`,
  `Papers.arxiv_2108_06977.sum_divisors_moebius_conjClassSumWhere_eq`: inner conjugacy-class
  partial-augmentation sum over arbitrary groups and double-divisor Möbius telescoping.
* `Papers.arxiv_2108_06977.tupleProd`,
  `Papers.arxiv_2108_06977.pow_eq_sum_tuples`,
  `Papers.arxiv_2108_06977.conjClassSumWhere_pow_eq_sum_tuples`: ordered tuple products and
  expansion of `conjClassSumWhere P (u ^ k)` over `k`-tuples in `u.coeff.support`.
* `Papers.arxiv_2108_06977.cyclicShiftAction`,
  `Papers.arxiv_2108_06977.orbit_card_dvd_of_fin`,
  `Papers.arxiv_2108_06977.orbit_card_dvd_iff_periodic`: cyclic-shift action of `Fin q` on
  `q`-tuples and characterization of orbit-length divisibility via periodicity.

## Source correspondence

* Section 1, lines 105–151 (``, ``, ``):
  `hasRootPowConj`, `conjClassSumWhere`, `sum_divisors_moebius_conjClassSumWhere_eq`.
* Section 2, lines 158–196 (`\mathcal{K}`, `\mathcal{K}_t`, `\mathcal{K}_t^*`, ``):
  `tupleProd`, `conjClassSumWhere_pow_eq_sum_tuples`, `cyclicShiftAction`,
  `orbit_card_dvd_of_fin`, `orbit_card_dvd_iff_periodic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06977

open MonoidAlgebra

/-! ### 1. Conjugacy-Class Inner Sums and Möbius Telescoping -/

section InnerSum

/-- Condition on `x : G` stating that `x ^ b` is conjugate to `s` and admits an `a`-th root
`y : G` (`y ^ a = x ^ b`). -/
def hasRootPowConj {G : Type*} [Group G] (s : G) (a b : ℕ) (x : G) : Prop :=
  IsConj (x ^ b) s ∧ ∃ y : G, y ^ a = x ^ b

/-- Explicit conjunction formula for `hasRootPowConj`. -/
theorem hasRootPowConj_def {G : Type*} [Group G] (s : G) (a b : ℕ) (x : G) :
    hasRootPowConj s a b x ↔ IsConj (x ^ b) s ∧ ∃ y : G, y ^ a = x ^ b := by
  rfl

/-- `hasRootPowConj s a b` is invariant under group conjugacy. -/
theorem hasRootPowConj_isConj {G : Type*} [Group G] (s : G) (a b : ℕ) {x₁ x₂ : G}
    (h : IsConj x₁ x₂) : hasRootPowConj s a b x₁ ↔ hasRootPowConj s a b x₂ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have hpow : (c * x₁ * c⁻¹) ^ b = c * x₁ ^ b * c⁻¹ := by
    simp
  have hconj : IsConj (x₁ ^ b) (c * x₁ ^ b * c⁻¹) := isConj_iff.mpr ⟨c, rfl⟩
  simp only [hasRootPowConj_def, hpow]
  refine ⟨fun ⟨hs, y, hy⟩ ↦ ⟨hconj.symm.trans hs, c * y * c⁻¹, ?_⟩,
    fun ⟨hs, y, hy⟩ ↦ ⟨hconj.trans hs, c⁻¹ * y * c, ?_⟩⟩
  · simp [hy]
  · have hcp : (c⁻¹ * y * (c⁻¹)⁻¹) ^ a = c⁻¹ * y ^ a * (c⁻¹)⁻¹ := conj_pow
    rw [inv_inv] at hcp
    rw [hcp, hy]
    group

/-- For a predicate `P : G → Prop` and an element `w : MonoidAlgebra R G`,
`conjClassSumWhere P w` sums `classTraceLinearMap R G w C` over all conjugacy classes `C` in the
support of `classTraceLinearMap R G w` that possess a representative satisfying `P`. -/
noncomputable def conjClassSumWhere {R G : Type*} [Semiring R] [Group G]
    (P : G → Prop) (w : MonoidAlgebra R G) : R :=
  let _ : DecidablePred (fun C : ConjClasses G ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x) :=
    Classical.decPred _
  ∑ C ∈ (classTraceLinearMap R G w).support with
    ∃ x : G, ConjClasses.mk x = C ∧ P x, classTraceLinearMap R G w C

/-- Explicit support-sum formula for `conjClassSumWhere`. -/
theorem conjClassSumWhere_def {R G : Type*} [Semiring R] [Group G]
    (P : G → Prop)
    [DecidablePred (fun C : ConjClasses G ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x)]
    (w : MonoidAlgebra R G) :
    conjClassSumWhere P w =
      ∑ C ∈ (classTraceLinearMap R G w).support with
        ∃ x : G, ConjClasses.mk x = C ∧ P x, classTraceLinearMap R G w C := by
  change ∑ C ∈ _, _ = ∑ C ∈ _, _
  congr 1
  exact Finset.filter_congr_decidable _ _ _

private lemma conjClassSumWhere_eq_sum_of_support_subset {R G : Type*} [Semiring R] [Group G]
    (P : G → Prop)
    [DecidablePred (fun C : ConjClasses G ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x)]
    {w : MonoidAlgebra R G} {s : Finset (ConjClasses G)}
    (hsub : (classTraceLinearMap R G w).support ⊆ s) :
    conjClassSumWhere P w =
      ∑ C ∈ s with ∃ x : G, ConjClasses.mk x = C ∧ P x, classTraceLinearMap R G w C := by
  rw [conjClassSumWhere_def]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun C hC hnot ↦ ?_
  rw [Finset.mem_filter] at hC hnot
  exact Finsupp.notMem_support_iff.mp fun hmem ↦ hnot ⟨hmem, hC.2⟩

/-- When `G` has finitely many conjugacy classes, `conjClassSumWhere P w` equals the sum over all
`C : ConjClasses G` whose representatives satisfy `P`. -/
theorem conjClassSumWhere_eq_sum_fintype {R G : Type*} [Semiring R] [Group G]
    [Fintype (ConjClasses G)] (P : G → Prop)
    [DecidablePred (fun C : ConjClasses G ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x)]
    (w : MonoidAlgebra R G) :
    conjClassSumWhere P w =
      ∑ C : ConjClasses G with ∃ x : G, ConjClasses.mk x = C ∧ P x,
        classTraceLinearMap R G w C :=
  conjClassSumWhere_eq_sum_of_support_subset P (fun _ _ ↦ Finset.mem_univ _)

/-- Pointwise congruence of `conjClassSumWhere` with respect to the predicate `P`. -/
theorem conjClassSumWhere_congr {R G : Type*} [Semiring R] [Group G]
    {P Q : G → Prop} (hPQ : ∀ x, P x ↔ Q x) (w : MonoidAlgebra R G) :
    conjClassSumWhere P w = conjClassSumWhere Q w := by
  classical
  rw [conjClassSumWhere_def, conjClassSumWhere_def]
  refine Finset.sum_congr (Finset.filter_congr fun _ _ ↦ ?_) fun _ _ ↦ rfl
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ hPQ x

/-- Filtering by `fun x ↦ IsConj x s` recovers `MonoidAlgebra.partialAugmentation s w`. -/
theorem conjClassSumWhere_eq_partialAugmentation {R G : Type*} [Semiring R] [Group G]
    (s : G) (w : MonoidAlgebra R G) :
    conjClassSumWhere (fun x ↦ IsConj x s) w = MonoidAlgebra.partialAugmentation s w := by
  classical
  rw [conjClassSumWhere_def, MonoidAlgebra.partialAugmentation_def]
  by_cases hmem : ConjClasses.mk s ∈ (classTraceLinearMap R G w).support
  · refine Finset.sum_eq_single (ConjClasses.mk s) (fun C hC hne ↦ ?_) (fun hnot ↦ ?_)
    · rw [Finset.mem_filter] at hC
      obtain ⟨x, hx, hxs⟩ := hC.2
      exact (hne (hx.symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr hxs))).elim
    · exact (hnot (Finset.mem_filter.mpr ⟨hmem, ⟨s, rfl, IsConj.refl s⟩⟩)).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    rw [Finset.mem_filter] at hC
    obtain ⟨x, hx, hxs⟩ := hC.2
    have hC_eq : C = ConjClasses.mk s :=
      hx.symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr hxs)
    exact (hmem (hC_eq ▸ hC.1)).elim

@[simp]
theorem conjClassSumWhere_zero {R G : Type*} [Semiring R] [Group G] (P : G → Prop) :
    conjClassSumWhere P (0 : MonoidAlgebra R G) = 0 := by
  classical
  simp [conjClassSumWhere_def]

@[simp]
theorem conjClassSumWhere_add {R G : Type*} [Semiring R] [Group G]
    (P : G → Prop) (w₁ w₂ : MonoidAlgebra R G) :
    conjClassSumWhere P (w₁ + w₂) = conjClassSumWhere P w₁ + conjClassSumWhere P w₂ := by
  classical
  let s := (classTraceLinearMap R G w₁).support ∪ (classTraceLinearMap R G w₂).support
  rw [conjClassSumWhere_eq_sum_of_support_subset P (s := s)
      (by rw [map_add]; exact Finsupp.support_add),
    conjClassSumWhere_eq_sum_of_support_subset P (s := s) Finset.subset_union_left,
    conjClassSumWhere_eq_sum_of_support_subset P (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [map_add, Finsupp.add_apply]

@[simp]
theorem conjClassSumWhere_smul {R G : Type*} [Semiring R] [Group G]
    (P : G → Prop) (r : R) (w : MonoidAlgebra R G) :
    conjClassSumWhere P (r • w) = r * conjClassSumWhere P w := by
  classical
  rw [conjClassSumWhere_eq_sum_of_support_subset P (s := (classTraceLinearMap R G w).support)
      (by rw [map_smul]; exact Finsupp.support_smul), conjClassSumWhere_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

@[simp]
theorem conjClassSumWhere_neg {R G : Type*} [Ring R] [Group G]
    (P : G → Prop) (w : MonoidAlgebra R G) :
    conjClassSumWhere P (-w) = -conjClassSumWhere P w := by
  classical
  rw [conjClassSumWhere_eq_sum_of_support_subset P (s := (classTraceLinearMap R G w).support)
      (by rw [map_neg, Finsupp.support_neg]), conjClassSumWhere_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [map_neg, Finsupp.neg_apply]

/-- **Double-divisor Möbius telescoping for `conjClassSumWhere`**: for `q = q' * m` with `0 < q'`,
summing `μ(r) * conjClassSumWhere (hasRootPowConj s (q * r / t) m) w` over `t ∣ q'` and `r ∣ t`
collapses to `conjClassSumWhere (fun x ↦ IsConj (x ^ m) s) w`. -/
theorem sum_divisors_moebius_conjClassSumWhere_eq {G : Type*} [Group G]
    (w : MonoidAlgebra ℤ G) {q q' m : ℕ} (hq' : 0 < q') (hqm : q = q' * m) (s : G) :
    (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
      ArithmeticFunction.moebius r *
        conjClassSumWhere (hasRootPowConj s (q * r / t) m) w) =
      conjClassSumWhere (fun x ↦ IsConj (x ^ m) s) w := by
  let g_rhs : ℕ → ℤ := fun d ↦ conjClassSumWhere (hasRootPowConj s (q / d) m) w
  have hrew : ∀ t ∈ q'.divisors, ∀ r ∈ t.divisors,
      conjClassSumWhere (hasRootPowConj s (q * r / t) m) w = g_rhs (t / r) := by
    intro t ht r hr; dsimp only [g_rhs]
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_divisors hr
    obtain ⟨k, rfl⟩ := dvd_trans (Nat.dvd_of_mem_divisors ht) ⟨m, hqm⟩
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht
    have hnum : r * c * k * r / (r * c) = k * r := by
      rw [show r * c * k * r = (r * c) * (k * r) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hr_pos hc_pos)]
    have hden : r * c * k / c = k * r := by
      rw [show r * c * k = c * (k * r) by ring, Nat.mul_div_cancel_left _ hc_pos]
    rw [Nat.mul_div_cancel_left c hr_pos, hnum, hden]
  rw [Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun r hr ↦ by rw [hrew t ht r hr],
    sum_divisors_sum_divisors_moebius_mul hq' g_rhs]
  dsimp only [g_rhs]; rw [hqm, Nat.mul_div_cancel_left m hq']
  exact conjClassSumWhere_congr
    (fun x ↦ (hasRootPowConj_def s m m x).trans (and_iff_left_of_imp fun _ ↦ ⟨x, rfl⟩)) w

end InnerSum

/-! ### 2. Ordered Tuple Products and Group-Ring Power Expansions -/

section TupleProducts

/-- Ordered product `f 0 * f 1 * ... * f (k - 1)` of a `k`-tuple of elements in a monoid `M`. -/
def tupleProd {M : Type*} [Monoid M] {k : ℕ} (f : Fin k → M) : M :=
  (List.ofFn f).prod

/-- Explicit `List.ofFn` product formula for `tupleProd`. -/
theorem tupleProd_def {M : Type*} [Monoid M] {k : ℕ} (f : Fin k → M) :
    tupleProd f = (List.ofFn f).prod := by
  rfl

@[simp]
theorem tupleProd_zero {M : Type*} [Monoid M] (f : Fin 0 → M) :
    tupleProd f = 1 := by
  simp [tupleProd_def]

theorem tupleProd_succ {M : Type*} [Monoid M] {k : ℕ} (f : Fin (k + 1) → M) :
    tupleProd f = tupleProd (fun i : Fin k ↦ f i.castSucc) * f (Fin.last k) := by
  rw [tupleProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, ← tupleProd_def]

theorem tupleProd_cons {M : Type*} [Monoid M] {k : ℕ} (f : Fin (k + 1) → M) :
    tupleProd f = f 0 * tupleProd (fun i : Fin k ↦ f i.succ) := by
  simp [tupleProd_def, List.ofFn_succ]

private lemma isConj_tupleProd_shift_one {G : Type*} [Group G] {q : ℕ} [NeZero q]
    (f : Fin q → G) :
    IsConj (tupleProd (fun i : Fin q ↦ f (i + 1))) (tupleProd f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [tupleProd_cons f, tupleProd_succ (fun i : Fin (k + 1) ↦ f (i + 1))]
  rcases eq_or_ne k 0 with rfl | hk
  · have hlast : f (Fin.last 0 + 1) = f 0 := congrArg f (Subsingleton.elim _ _)
    change IsConj (tupleProd (fun i : Fin 0 ↦ _) * f (Fin.last 0 + 1))
      (f 0 * tupleProd (fun i : Fin 0 ↦ f i.succ))
    rw [hlast, tupleProd_zero, tupleProd_zero, one_mul, mul_one]
  · have hk1 : 1 < k + 1 := by omega
    have hcast : (fun i : Fin k ↦ f (i.castSucc + 1)) = fun i : Fin k ↦ f i.succ := by
      funext i; congr 1; ext
      simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one', Fin.val_succ, Nat.mod_eq_of_lt hk1]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.2)
    have hlast : f (Fin.last k + 1) = f 0 := by
      congr 1; ext
      simp only [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hk1,
        Nat.mod_self]
    rw [hcast, hlast]
    exact isConj_iff.mpr ⟨f 0, by simp [mul_assoc]⟩

private lemma isConj_tupleProd_add_nat {G : Type*} [Group G] {q : ℕ} [NeZero q]
    (m : ℕ) (f : Fin q → G) :
    IsConj (tupleProd (fun i : Fin q ↦ f (i + Fin.ofNat q m))) (tupleProd f) := by
  induction m with
  | zero => simpa using IsConj.refl (tupleProd f)
  | succ m ih =>
    have hstep : (fun i : Fin q ↦ f (i + Fin.ofNat q (m + 1))) =
        fun i : Fin q ↦ (fun j : Fin q ↦ f (j + Fin.ofNat q m)) (i + 1) := by
      funext i; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
      calc (i.val + (m + 1) % q) % q
        _ = (i.val + (1 + m)) % q := by rw [Nat.add_mod_mod, add_comm m 1]
        _ = (i.val + ((1 % q + m % q) % q)) % q := by rw [← Nat.add_mod, Nat.add_mod_mod]
        _ = ((i.val + 1 % q) % q + m % q) % q := by
          rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
    rw [hstep]
    exact (isConj_tupleProd_shift_one (fun j : Fin q ↦ f (j + Fin.ofNat q m))).trans ih

/-- Cyclically shifting a `q`-tuple in `G` by `r : Fin q` conjugates its ordered product. -/
theorem isConj_tupleProd_add {G : Type*} [Group G] {q : ℕ} [NeZero q]
    (r : Fin q) (f : Fin q → G) :
    IsConj (tupleProd (fun i : Fin q ↦ f (i + r))) (tupleProd f) := by
  have hr : Fin.ofNat q r.val = r := Fin.ext (Nat.mod_eq_of_lt r.2)
  simpa [hr] using isConj_tupleProd_add_nat r.val f

/-- For a `d`-periodic `(d * c)`-tuple `f` in a monoid `M` agreeing with `g : Fin d → M` modulo
`d`, `tupleProd f` equals `(tupleProd g) ^ c`. -/
theorem tupleProd_eq_pow_of_periodic {M : Type*} [Monoid M] {d : ℕ} (hd : 0 < d)
    (g : Fin d → M) :
    ∀ (c : ℕ) (f : Fin (d * c) → M),
      (∀ i : Fin (d * c), f i = g ⟨i.1 % d, Nat.mod_lt i.1 hd⟩) →
      tupleProd f = (tupleProd g) ^ c
  | 0, _, _ => by simp
  | c + 1, f, hf => by
    have hmul : d * (c + 1) = d * c + d := Nat.mul_succ d c
    let f' : Fin (d * c + d) → M := fun i ↦ f (Fin.cast hmul.symm i)
    have hf' : tupleProd f = tupleProd f' := by
      rw [tupleProd_def, tupleProd_def]
      exact congrArg List.prod (List.ext_getElem (by simp [hmul]) fun n hn₁ hn₂ ↦ by simp [f'])
    let f₁ : Fin (d * c) → M := fun i ↦ f' (Fin.castLE (Nat.le_add_right _ d) i)
    let f₂ : Fin d → M := fun j ↦ f' (Fin.natAdd (d * c) j)
    have hsplit : tupleProd f' = tupleProd f₁ * tupleProd f₂ := by
      rw [tupleProd_def, tupleProd_def, tupleProd_def, List.ofFn_add, List.prod_append]
    have hper₁ : ∀ i : Fin (d * c), f₁ i = g ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ := fun i ↦ by
      dsimp only [f₁, f']; rw [hf]; rfl
    have ih := tupleProd_eq_pow_of_periodic hd g c f₁ hper₁
    have hf₂_eq : f₂ = g := by
      funext j; dsimp only [f₂, f']; rw [hf]; congr 1; ext
      simp only [Fin.val_cast, Fin.val_natAdd, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.2]
    rw [hf', hsplit, ih, hf₂_eq, pow_succ]

/-- Expansion of `u ^ k` in `MonoidAlgebra R G` over `k`-tuples in `u.coeff.support`. -/
theorem pow_eq_sum_tuples {R G : Type*} [CommSemiring R] [Group G]
    (u : MonoidAlgebra R G) (k : ℕ) :
    u ^ k = ∑ f : Fin k → u.coeff.support,
      single (tupleProd fun j ↦ (f j : G)) (∏ j : Fin k, u.coeff (f j : G)) := by
  let S := u.coeff.support
  change u ^ k = ∑ f : Fin k → S,
    single (tupleProd fun j ↦ (f j : G)) (∏ j : Fin k, u.coeff (f j : G))
  induction k with
  | zero => rw [pow_zero, one_def, Fintype.sum_unique]; simp
  | succ k ih =>
    have hu : u = ∑ x : S, single (x : G) (u.coeff (x : G)) := by
      rw [Finset.sum_coe_sort S (fun x ↦ single x (u.coeff x))]
      exact (sum_coeff_single u).symm
    rw [pow_succ, ih]
    conv_lhs => rhs; rw [hu]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, single_mul_single]
    rw [← Finset.sum_product']
    let e : (Fin k → S) × S ≃ (Fin (k + 1) → S) :=
      (Equiv.prodComm (Fin k → S) S).trans (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ S))
    refine Finset.sum_bij (fun p _ ↦ e p) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun f _ ↦ ⟨e.symm f, Finset.mem_univ _, e.apply_symm_apply f⟩) fun ⟨f, x⟩ _ ↦ ?_
    have he_cast : ∀ j : Fin k, e (f, x) j.castSucc = f j := fun j ↦ by simp [e]
    have he_last : e (f, x) (Fin.last k) = x := by simp [e]
    congr 1
    · rw [tupleProd_succ, he_last]; congr 2; funext j; exact (he_cast j).symm ▸ rfl
    · rw [Fin.prod_univ_castSucc, he_last]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ by rw [he_cast])

/-- Expansion of `conjClassSumWhere P (u ^ k)` over `k`-tuples in `u.coeff.support` whose ordered
product satisfies a conjugacy-invariant predicate `P`. -/
theorem conjClassSumWhere_pow_eq_sum_tuples {R G : Type*} [CommSemiring R] [Group G]
    {P : G → Prop} [DecidablePred P] (hP : ∀ x y, IsConj x y → (P x ↔ P y))
    (u : MonoidAlgebra R G) (k : ℕ) :
    conjClassSumWhere P (u ^ k) =
      ∑ f : Fin k → u.coeff.support with P (tupleProd fun j ↦ (f j : G)),
        ∏ j : Fin k, u.coeff (f j : G) := by
  classical
  let φ : (Fin k → u.coeff.support) → ConjClasses G :=
    fun f ↦ ConjClasses.mk (tupleProd fun j ↦ (f j : G))
  have htrace : classTraceLinearMap R G (u ^ k) =
      ∑ f : Fin k → u.coeff.support, Finsupp.single (φ f) (∏ j : Fin k, u.coeff (f j : G)) := by
    rw [pow_eq_sum_tuples, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ classTraceLinearMap_single _ _
  have hsum_apply : ∀ C : ConjClasses G,
      (∑ f : Fin k → u.coeff.support, Finsupp.single (φ f) (∏ j : Fin k, u.coeff (f j : G))) C =
      ∑ f : Fin k → u.coeff.support, Finsupp.single (φ f) (∏ j : Fin k, u.coeff (f j : G)) C :=
    fun C ↦ map_sum (Finsupp.lapply (R := ℕ) C) _ _
  let target : Finset (ConjClasses G) :=
    (Finset.univ.image φ).filter fun C ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x
  have hsupp : (classTraceLinearMap R G (u ^ k)).support ⊆ Finset.univ.image φ := by
    intro C hC
    rw [Finsupp.mem_support_iff, htrace, hsum_apply] at hC
    obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
    rw [Finsupp.single_apply] at hf
    by_cases hEq : φ f = C
    · exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hEq⟩
    · exact (hf (ite_eq_right_iff.mpr fun h ↦ (hEq h).elim)).elim
  rw [conjClassSumWhere_eq_sum_of_support_subset P hsupp, htrace]
  simp_rw [hsum_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin k → u.coeff.support,
      (∑ C ∈ target, if φ f = C then (∏ j : Fin k, u.coeff (f j : G)) else 0) =
        if P (tupleProd fun j ↦ (f j : G)) then (∏ j : Fin k, u.coeff (f j : G)) else 0 := by
    intro f
    rw [Finset.sum_ite_eq target (φ f)]
    by_cases hPf : P (tupleProd fun j ↦ (f j : G))
    · have hmem : φ f ∈ target := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩, ⟨_, rfl, hPf⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, ite_eq_left_iff.mpr fun h ↦ (h hPf).elim]
    · have hnot : φ f ∉ target := fun hmem ↦ by
        obtain ⟨_, ⟨x, hx, hPx⟩⟩ := Finset.mem_filter.mp hmem
        exact hPf ((hP x _ (ConjClasses.mk_eq_mk_iff_isConj.mp hx)).mp hPx)
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_right_iff.mpr fun h ↦ (hPf h).elim]
  change ∑ f : Fin k → u.coeff.support,
      (∑ C ∈ target, if φ f = C then (∏ j : Fin k, u.coeff (f j : G)) else 0) = _
  simp_rw [hinner]
  rw [← Finset.sum_filter]

end TupleProducts

/-! ### 3. Cyclic Shift Action and Orbit-Length Divisibility -/

section CyclicAction

/-- Cyclic-shift additive action of `Fin q` on `q`-tuples `Fin q → α` given by
`(r +ᵥ f) i = f (i + r)`. -/
@[instance_reducible]
def cyclicShiftAction (q : ℕ) [NeZero q] (α : Type*) : AddAction (Fin q) (Fin q → α) where
  vadd r f i := f (i + r)
  zero_vadd f := by
    funext i
    exact congrArg f (add_zero i)
  add_vadd r₁ r₂ f := by
    funext i
    exact congrArg f (add_assoc i r₁ r₂).symm

attribute [local instance] cyclicShiftAction

@[simp]
theorem cyclicShiftAction_vadd {q : ℕ} [NeZero q] {α : Type*}
    (r : Fin q) (f : Fin q → α) (i : Fin q) :
    (r +ᵥ f) i = f (i + r) := by
  rfl

private lemma val_nsmul_fin {q : ℕ} [NeZero q] (k : ℕ) (x : Fin q) :
    (k • x).val = (k * x.val) % q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul]

private lemma dvd_val_zsmul_fin {q d : ℕ} [NeZero q] (hd : d ∣ q) (m : ℤ) (x : Fin q)
    (hx : d ∣ x.val) : d ∣ (m • x).val := by
  have hd_nsmul : ∀ k : ℕ, d ∣ (k • x).val := fun k ↦ by
    rw [val_nsmul_fin]
    exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_of_dvd_right hx k)
  cases m with
  | ofNat k =>
    simpa using hd_nsmul k
  | negSucc k =>
    rw [negSucc_zsmul]
    set y : Fin q := (k + 1) • x
    have hy : d ∣ y.val := hd_nsmul (k + 1)
    have hzero : (y + (-y)).val = 0 := by simp
    rw [Fin.val_add] at hzero
    have hsum_dvd : d ∣ y.val + (-y).val :=
      dvd_trans hd (Nat.dvd_of_mod_eq_zero hzero)
    exact (Nat.dvd_add_right hy).mp hsum_dvd

private lemma card_orbit_mul_card_stabilizer_eq {q : ℕ} [NeZero q] {α : Type*}
    (f : Fin q → α) :
    Nat.card (AddAction.orbit (Fin q) f) * Nat.card (AddAction.stabilizer (Fin q) f) = q := by
  rw [← Nat.card_prod, Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup (Fin q) f),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every cyclic-shift orbit of `Fin q` on `Fin q → α` has cardinality dividing `q`. -/
theorem orbit_card_dvd_of_fin {q : ℕ} [NeZero q] {α : Type*} (f : Fin q → α) :
    Nat.card (AddAction.orbit (Fin q) f) ∣ q :=
  ⟨Nat.card (AddAction.stabilizer (Fin q) f), (card_orbit_mul_card_stabilizer_eq f).symm⟩

private lemma zmultiples_eq_stabilizer_of_fin {q : ℕ} [NeZero q] {α : Type*}
    (f : Fin q → α) :
    AddSubgroup.zmultiples (Fin.ofNat q (Nat.card (AddAction.orbit (Fin q) f))) =
      AddAction.stabilizer (Fin q) f := by
  set H := AddAction.stabilizer (Fin q) f
  set d := Nat.card (AddAction.orbit (Fin q) f)
  set c := Nat.card H
  have hcard : d * c = q := card_orbit_mul_card_stabilizer_eq f
  have hd_dvd : d ∣ q := ⟨c, hcard.symm⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hc_pos : 0 < c := Nat.card_pos
  let g₀ : Fin q := Fin.ofNat q d
  have hsub : H ≤ AddSubgroup.zmultiples g₀ := by
    intro h hh
    have hnsmul : c • h = 0 :=
      congrArg Subtype.val (card_nsmul_eq_zero' (G := H) (x := ⟨h, hh⟩))
    have hq_dvd : q ∣ c * h.val := by
      have hv := congrArg Fin.val hnsmul
      rw [val_nsmul_fin, Fin.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have hcd_dvd : c * d ∣ c * h.val :=
      dvd_trans ⟨1, by rw [mul_one, mul_comm c d, hcard]⟩ hq_dvd
    obtain ⟨m, hm⟩ := (Nat.mul_dvd_mul_iff_left hc_pos).mp hcd_dvd
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(m : ℤ), ?_⟩
    ext
    rw [natCast_zsmul, val_nsmul_fin, Fin.val_ofNat, Nat.mul_mod_mod, mul_comm m d, ← hm,
      Nat.mod_eq_of_lt h.2]
  have hc_g₀ : (c : ℤ) • g₀ = 0 := by
    ext
    rw [natCast_zsmul, val_nsmul_fin, Fin.val_ofNat, Nat.mul_mod_mod, mul_comm c d, hcard,
      Nat.mod_self, Fin.val_zero]
  let Z := AddSubgroup.zmultiples g₀
  let surj : Fin c → Z := fun j ↦
    ⟨j.1 • g₀, AddSubgroup.mem_zmultiples_iff.mpr ⟨(j.1 : ℤ), natCast_zsmul g₀ j.1⟩⟩
  have hsurj : Function.Surjective surj := by
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hc_zpos : (0 : ℤ) < c := Nat.cast_pos.mpr hc_pos
    have hmod_nonneg : 0 ≤ m % (c : ℤ) := Int.emod_nonneg m hc_zpos.ne'
    have hmod_lt : (m % (c : ℤ)).toNat < c := by
      have hlt : m % (c : ℤ) < c := Int.emod_lt_of_pos m hc_zpos
      omega
    refine ⟨⟨(m % (c : ℤ)).toNat, hmod_lt⟩, Subtype.ext ?_⟩
    dsimp only [surj]
    have hdecomp := (Int.mul_ediv_add_emod m c).symm
    conv_rhs => rw [hdecomp]
    rw [add_zsmul, mul_comm (c : ℤ) (m / c), mul_zsmul, hc_g₀, zsmul_zero, zero_add,
      ← natCast_zsmul, Int.toNat_of_nonneg hmod_nonneg]
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype Z := Fintype.ofFinite Z
  have hZ_le : Fintype.card Z ≤ Fintype.card H := by
    have h1 := Fintype.card_le_of_surjective surj hsurj
    rw [Fintype.card_fin] at h1
    rwa [← Nat.card_eq_fintype_card (α := H)]
  have hfin_eq : (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (Finset.univ : Finset Z).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simpa using hZ_le)
    rw [Finset.mem_map] at hx ⊢
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨⟨y.1, hsub y.2⟩, Finset.mem_univ _, rfl⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hsub hx⟩
  have hx' : x ∈ (Finset.univ : Finset Z).map ⟨Subtype.val, Subtype.val_injective⟩ :=
    Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  rw [← hfin_eq, Finset.mem_map] at hx'
  obtain ⟨y, _, hy⟩ := hx'
  exact hy ▸ y.2

/-- For a divisor `t ∣ q`, the cyclic-shift orbit cardinality of `f : Fin q → α` divides `t` if
and only if `f` is `t`-periodic (`∀ i, f (i + Fin.ofNat q t) = f i`). -/
theorem orbit_card_dvd_iff_periodic {q : ℕ} [NeZero q] {α : Type*}
    (f : Fin q → α) {t : ℕ} (ht : t ∣ q) :
    Nat.card (AddAction.orbit (Fin q) f) ∣ t ↔
      ∀ i : Fin q, f (i + Fin.ofNat q t) = f i := by
  set d := Nat.card (AddAction.orbit (Fin q) f)
  have hd_dvd : d ∣ q := orbit_card_dvd_of_fin f
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmem_iff : Fin.ofNat q t ∈ AddAction.stabilizer (Fin q) f ↔
      ∀ i : Fin q, f (i + Fin.ofNat q t) = f i := by
    simp [AddAction.mem_stabilizer_iff, funext_iff]
  rw [← hmem_iff, ← zmultiples_eq_stabilizer_of_fin f, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun hdt ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hdt
    refine ⟨(m : ℤ), ?_⟩
    ext
    change ((m : ℤ) • Fin.ofNat q d).val = (Fin.ofNat q (d * m)).val
    rw [natCast_zsmul, val_nsmul_fin, Fin.val_ofNat, Fin.val_ofNat, Nat.mul_mod_mod, mul_comm]
  · obtain ⟨m, hm⟩ := hmem
    change m • Fin.ofNat q d = Fin.ofNat q t at hm
    rcases eq_or_ne t 0 with rfl | ht0
    · exact dvd_zero d
    · have ht_le : t ≤ q := Nat.le_of_dvd hq_pos ht
      rcases eq_or_lt_of_le ht_le with rfl | htlt
      · exact hd_dvd
      · have hd_g₀ : d ∣ (Fin.ofNat q d).val :=
          (Nat.dvd_mod_iff hd_dvd).mpr (dvd_refl d)
        have hd_m := dvd_val_zsmul_fin hd_dvd m (Fin.ofNat q d) hd_g₀
        rw [hm, Fin.val_ofNat, Nat.mod_eq_of_lt htlt] at hd_m
        exact hd_m

/-- Iterated Frobenius identity in `ZMod p`: for prime `p`, `x ^ (p ^ a) = x`. -/
theorem pow_prime_pow_eq_self_zmod {p : ℕ} [Fact p.Prime] (x : ZMod p) (a : ℕ) :
    x ^ (p ^ a) = x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

end CyclicAction

end Papers.arxiv_2108_06977
