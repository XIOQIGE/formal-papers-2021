module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sidon sets for linear
   forms", arXiv:2101.01034 (v3), https://arxiv.org/abs/2101.01034 (DOI:
   https://doi.org/10.1016/j.jnt.2021.08.005). Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01034.Basic

/-!
# Logarithm of Primes as an Infinite $\varphi$-Sidon Set

This module formalizes Section 7, Item 1 (`LinearPerturb:section:OpenProblems`,
`main.tex`, lines 1243–1260) of Melvyn B. Nathanson,
*Sidon sets for linear forms* (`arXiv:2101.01034`): the set $A = \{\log p : p \in \mathbb{P}\}$
of natural logarithms of prime numbers is an infinite $\varphi$-Sidon set for every linear form
$\varphi = \sum_{i=1}^h c_i x_i$ satisfying property $N$ (with integer, coerced real, or rational
coefficients), together with a concrete $3$-element witness for $x_1 + 2x_2 + 4x_3$.

## Main declarations

* `Papers.«arxiv-2101.01034».logPrimesSet`, `Papers.«arxiv-2101.01034».logPrimesSet_def`,
  `Papers.«arxiv-2101.01034».mem_logPrimesSet_iff`,
  `Papers.«arxiv-2101.01034».infinite_logPrimesSet`:
  the set `{Real.log p | p.Prime}`, its definitional and membership API, and its infinitude via
  injectivity of `Real.log` on `(0, ∞)` and infinitude of primes.
* `Papers.«arxiv-2101.01034».isLinearFormSidon_logPrimesSet_int`:
  if `c : Fin h → ℤ` has property $N$, then `logPrimesSet` is `c`-Sidon over `ℤ`, proved by
  grouping prime-index fibers `I_r`, `J_r`, splitting positive and negative exponent differences
  before exponentiating to `ℕ`, and invoking unique prime factorization (`Nat.factorization`) and
  `Finset.hasPropertyN_iff_injective_sum`.
* `Papers.«arxiv-2101.01034».isLinearFormSidon_logPrimesSet_coe`:
  transfer of the `ℤ`-coefficient result to coerced real coefficients `fun i ↦ (c i : ℝ)`.
* `Papers.«arxiv-2101.01034».isLinearFormSidon_logPrimesSet_rat`:
  extension to rational coefficients `c : Fin h → ℚ` satisfying property $N$ by clearing a common
  positive integer denominator `Finset.univ.prod fun i ↦ (c i).den` and using scaling invariance.
* `Papers.«arxiv-2101.01034».exists_isLinearFormSidon_logPrimesSet_witness`:
  non-vacuity witness with `c = fun i : Fin 3 ↦ (2 : ℤ) ^ (i : ℕ)`, `logPrimesSet.Infinite`,
  `Set.IsLinearFormSidon c logPrimesSet`, and the `3`-element Sidon subset
  `{Real.log 2, Real.log 3, Real.log 5} ⊆ logPrimesSet`.

## Source correspondence

Section 7, Item 1 (`LinearPerturb:section:OpenProblems`,
`main.tex`, lines 1243–1260):
* Set $A = \{\log p : p \in \mathbb{P}\}$ (line 1245): `logPrimesSet`, `infinite_logPrimesSet`.
* Prime-fiber decomposition and $\varphi$-Sidon theorem for linear forms with property $N$
  (lines 1246–1260): `isLinearFormSidon_logPrimesSet_int`, `isLinearFormSidon_logPrimesSet_coe`,
  `isLinearFormSidon_logPrimesSet_rat`.
* Non-vacuity witness: `exists_isLinearFormSidon_logPrimesSet_witness`.

## Formalization notes

* `main.tex:1256` writes
  $\log \prod_{p \in \mathbb{P}_0} p^{S(I_p)}$ (also writing capital $S(I_p)$ instead of $s(I_p)$
  from line 1251, and $\varphi(p_1, \dots, p_h)$ instead of
  $\varphi(\log p_1, \dots, \log p_h)$ at line 1255) before equating two prime-power products and
  splitting negative exponents. When comparing two tuples $(p_1, \dots, p_h)$ and
  $(q_1, \dots, q_h)$, the exponent differences $e_r = s(I_r) - s(J_r)$ may be negative; in
  `isLinearFormSidon_logPrimesSet_int` we cleanly split $P_0$ into `0 ≤ e r` and `e r < 0` in `ℕ`
  before applying `Real.exp` and `Nat.factorization`.
* `main.tex:1259` has the typographical error "$\varphi$-Sidon se."
-/

public section

namespace Papers.arxiv_2101_01034

open PaperLib

/-- The set `{Real.log p | p.Prime}` of natural logarithms of prime numbers. -/
@[expose] def logPrimesSet : Set ℝ :=
  {x : ℝ | ∃ p : ℕ, p.Prime ∧ Real.log (p : ℝ) = x}

/-- Definitional equality unfolding `Papers.«arxiv-2101.01034».logPrimesSet`. -/
theorem logPrimesSet_def :
    logPrimesSet = {x : ℝ | ∃ p : ℕ, p.Prime ∧ Real.log (p : ℝ) = x} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2101.01034».logPrimesSet`. -/
@[simp, grind =]
theorem mem_logPrimesSet_iff {x : ℝ} :
    x ∈ logPrimesSet ↔ ∃ p : ℕ, p.Prime ∧ Real.log (p : ℝ) = x :=
  Iff.rfl

/-- The set `logPrimesSet` is infinite, since `Real.log` is injective on `(0, ∞)` and there are
infinitely many prime numbers. -/
theorem infinite_logPrimesSet : logPrimesSet.Infinite := by
  have himg : (fun p : ℕ ↦ Real.log (p : ℝ)) '' {p : ℕ | p.Prime} = logPrimesSet := by
    ext x
    simp [mem_logPrimesSet_iff]
  have hinj : Set.InjOn (fun p : ℕ ↦ Real.log (p : ℝ)) {p : ℕ | p.Prime} := by
    intro p hp q hq hpq
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
    exact Nat.cast_injective (Real.log_injOn_pos hp_pos hq_pos hpq)
  rw [← himg]
  exact Nat.infinite_setOfPred_prime.image hinj

private lemma linearFormEval_log_eq_sum_fiber {h : ℕ} (c : Fin h → ℤ) (a : Fin h → ℝ)
    (p : Fin h → ℕ) (hp : ∀ i, Real.log (p i : ℝ) = a i) (P₀ : Finset ℕ)
    (hpP₀ : ∀ i, p i ∈ P₀) :
    Finset.linearFormEval c a =
      ∑ r ∈ P₀, ((∑ i ∈ Finset.univ.filter (fun i ↦ p i = r), c i : ℤ) : ℝ) *
        Real.log (r : ℝ) := by
  rw [Finset.linearFormEval_def]
  have ha_eq :
      (∑ i : Fin h, c i • a i) = ∑ i : Fin h, (c i : ℝ) * Real.log (p i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, hp i]
  rw [ha_eq, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P₀) (g := p)
    (fun i _ ↦ hpP₀ i)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner :
      ∑ i ∈ Finset.univ.filter (fun i ↦ p i = r), (c i : ℝ) * Real.log (p i : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ p i = r), (c i : ℝ) * Real.log (r : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hinner, ← Finset.sum_mul, Int.cast_sum]

private lemma exp_sum_nat_mul_log {S : Finset ℕ} (hS : ∀ r ∈ S, 0 < r) (k : ℕ → ℕ) :
    Real.exp (∑ r ∈ S, (k r : ℝ) * Real.log (r : ℝ)) = ((∏ r ∈ S, r ^ k r : ℕ) : ℝ) := by
  have hlog : ∀ r ∈ S, (k r : ℝ) * Real.log (r : ℝ) = Real.log (((r ^ k r : ℕ) : ℝ)) := by
    intro r _
    rw [Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hlog, Real.exp_sum]
  have hexp : ∀ r ∈ S, Real.exp (Real.log (((r ^ k r : ℕ) : ℝ))) = ((r ^ k r : ℕ) : ℝ) := by
    intro r hr
    exact Real.exp_log (Nat.cast_pos.mpr (pow_pos (hS r hr) _))
  rw [Finset.prod_congr rfl hexp, Nat.cast_prod]

private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime)
    (k : ℕ → ℕ) (r : ℕ) :
    (∏ x ∈ S, x ^ k x).factorization r = if r ∈ S then k r else 0 := by
  have hne : ∀ x ∈ S, x ^ k x ≠ 0 := fun x hx ↦ pow_ne_zero _ (hS x hx).ne_zero
  rw [Nat.factorization_prod_apply hne]
  have hterm : ∀ x ∈ S, (x ^ k x).factorization r = if x = r then k x else 0 := fun x hx ↦ by
    rw [(hS x hx).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_ite_eq']

/-- For any integer linear form `c : Fin h → ℤ` satisfying property $N$, the set `logPrimesSet`
is a `c`-Sidon set (under `Module ℤ ℝ`). -/
theorem isLinearFormSidon_logPrimesSet_int {h : ℕ} {c : Fin h → ℤ}
    (hc : Finset.HasPropertyN c) :
    Set.IsLinearFormSidon c logPrimesSet := by
  classical
  rw [Set.isLinearFormSidon_iff]
  intro a b ha hb hab
  choose p hp_prime hp_log using fun i ↦ mem_logPrimesSet_iff.mp (ha i)
  choose q hq_prime hq_log using fun i ↦ mem_logPrimesSet_iff.mp (hb i)
  let P₀ : Finset ℕ := Finset.univ.image p ∪ Finset.univ.image q
  have hP₀_prime : ∀ r ∈ P₀, r.Prime := by
    intro r hr
    rcases Finset.mem_union.mp hr with hrp | hrq
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hrp
      exact hp_prime i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hrq
      exact hq_prime i
  let I : ℕ → Finset (Fin h) := fun r ↦ Finset.univ.filter fun i ↦ p i = r
  let J : ℕ → Finset (Fin h) := fun r ↦ Finset.univ.filter fun i ↦ q i = r
  have hpP₀ : ∀ i : Fin h, p i ∈ P₀ := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have hqP₀ : ∀ i : Fin h, q i ∈ P₀ := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))
  have ha_sum := linearFormEval_log_eq_sum_fiber c a p hp_log P₀ hpP₀
  have hb_sum := linearFormEval_log_eq_sum_fiber c b q hq_log P₀ hqP₀
  let e : ℕ → ℤ := fun r ↦ (∑ i ∈ I r, c i) - ∑ i ∈ J r, c i
  have he_sum : ∑ r ∈ P₀, (e r : ℝ) * Real.log (r : ℝ) = 0 := by
    have hdiff : Finset.linearFormEval c a - Finset.linearFormEval c b = 0 := sub_eq_zero.mpr hab
    rw [ha_sum, hb_sum, ← Finset.sum_sub_distrib] at hdiff
    rw [← hdiff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [e, I, J, Int.cast_sub, sub_mul]
  let Ppos : Finset ℕ := P₀.filter fun r ↦ 0 ≤ e r
  let Pneg : Finset ℕ := P₀.filter fun r ↦ ¬ 0 ≤ e r
  have hsplit :
      ∑ r ∈ Ppos, (e r : ℝ) * Real.log (r : ℝ) + ∑ r ∈ Pneg, (e r : ℝ) * Real.log (r : ℝ) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not P₀ (fun r ↦ 0 ≤ e r)
      (fun r ↦ (e r : ℝ) * Real.log (r : ℝ)), he_sum]
  have hlog_eq :
      ∑ r ∈ Ppos, ((e r).natAbs : ℝ) * Real.log (r : ℝ) =
        ∑ r ∈ Pneg, ((e r).natAbs : ℝ) * Real.log (r : ℝ) := by
    have hpos_cast :
        ∑ r ∈ Ppos, (e r : ℝ) * Real.log (r : ℝ) =
          ∑ r ∈ Ppos, ((e r).natAbs : ℝ) * Real.log (r : ℝ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have h0 : 0 ≤ e r := (Finset.mem_filter.mp hr).2
      have hnat : ((e r).natAbs : ℤ) = e r := Int.natAbs_of_nonneg h0
      have hcast : ((e r).natAbs : ℝ) = (e r : ℝ) := by
        rw [← Int.cast_natCast, hnat]
      rw [hcast]
    have hneg_cast :
        ∑ r ∈ Pneg, (e r : ℝ) * Real.log (r : ℝ) =
          - ∑ r ∈ Pneg, ((e r).natAbs : ℝ) * Real.log (r : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have h0 : e r < 0 := lt_of_not_ge (Finset.mem_filter.mp hr).2
      have hnat : ((e r).natAbs : ℤ) = -e r := by omega
      have hcast : ((e r).natAbs : ℝ) = -(e r : ℝ) := by
        rw [← Int.cast_natCast, hnat, Int.cast_neg]
      rw [hcast, neg_mul, neg_neg]
    linarith [hsplit, hpos_cast, hneg_cast]
  have hPpos_prime : ∀ r ∈ Ppos, r.Prime := fun r hr ↦ hP₀_prime r (Finset.filter_subset _ _ hr)
  have hPneg_prime : ∀ r ∈ Pneg, r.Prime := fun r hr ↦ hP₀_prime r (Finset.filter_subset _ _ hr)
  have hprod_eq :
      ∏ r ∈ Ppos, r ^ (e r).natAbs = ∏ r ∈ Pneg, r ^ (e r).natAbs := by
    apply Nat.cast_injective (R := ℝ)
    rw [← exp_sum_nat_mul_log (fun r hr ↦ (hPpos_prime r hr).pos) (fun r ↦ (e r).natAbs),
      ← exp_sum_nat_mul_log (fun r hr ↦ (hPneg_prime r hr).pos) (fun r ↦ (e r).natAbs), hlog_eq]
  have he_zero : ∀ r ∈ P₀, e r = 0 := by
    intro r hr
    have hfac := congrArg (fun n : ℕ ↦ n.factorization r) hprod_eq
    rw [factorization_prod_prime_pow hPpos_prime, factorization_prod_prime_pow hPneg_prime] at hfac
    by_cases hr_nonneg : 0 ≤ e r
    · have hr_pos : r ∈ Ppos := Finset.mem_filter.mpr ⟨hr, hr_nonneg⟩
      have hr_nneg : r ∉ Pneg := fun h ↦ (Finset.mem_filter.mp h).2 hr_nonneg
      simp only [hr_pos, hr_nneg, ↓reduceIte] at hfac
      exact Int.natAbs_eq_zero.mp hfac
    · have hr_npos : r ∉ Ppos := fun h ↦ hr_nonneg (Finset.mem_filter.mp h).2
      have hr_neg : r ∈ Pneg := Finset.mem_filter.mpr ⟨hr, hr_nonneg⟩
      simp only [hr_npos, hr_neg, ↓reduceIte] at hfac
      exact Int.natAbs_eq_zero.mp hfac.symm
  have hIJ : ∀ r ∈ P₀, I r = J r := fun r hr ↦
    (Finset.hasPropertyN_iff_injective_sum.mp hc) (sub_eq_zero.mp (he_zero r hr))
  ext i
  have hiI : i ∈ I (p i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hiJ : i ∈ J (p i) := hIJ (p i) (hpP₀ i) ▸ hiI
  have hpi_qi : p i = q i := (Finset.mem_filter.mp hiJ).2.symm
  rw [← hp_log i, ← hq_log i, hpi_qi]

/-- Coerced real version: if `c : Fin h → ℤ` satisfies property $N$, then `logPrimesSet` is a
`φ`-Sidon set for `fun i ↦ (c i : ℝ)`. -/
theorem isLinearFormSidon_logPrimesSet_coe {h : ℕ} {c : Fin h → ℤ}
    (hc : Finset.HasPropertyN c) :
    Set.IsLinearFormSidon (fun i ↦ (c i : ℝ)) logPrimesSet := by
  have hsid := isLinearFormSidon_logPrimesSet_int hc
  rw [Set.isLinearFormSidon_iff] at hsid ⊢
  intro a b ha hb hab
  refine hsid ha hb ?_
  simpa only [Finset.linearFormEval_def, zsmul_eq_mul, smul_eq_mul] using hab

/-- Rational version: for any rational linear form `c : Fin h → ℚ` satisfying property $N$, the
set `logPrimesSet` is a `c`-Sidon set (under `Module ℚ ℝ`). -/
theorem isLinearFormSidon_logPrimesSet_rat {h : ℕ} {c : Fin h → ℚ}
    (hc : Finset.HasPropertyN c) :
    Set.IsLinearFormSidon c logPrimesSet := by
  let D : ℕ := Finset.univ.prod fun i ↦ (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let cInt : Fin h → ℤ := fun i ↦ (c i).num * ((D / (c i).den : ℕ) : ℤ)
  have hcInt_eq : (fun i ↦ (cInt i : ℚ)) = (fun i ↦ (D : ℚ) * c i) := by
    ext i
    have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    apply mul_right_cancel₀ hden_ne
    calc
      (cInt i : ℚ) * ((c i).den : ℚ)
          = ((c i).num : ℚ) * (((D / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) := by
            simp only [cInt, Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((c i).num : ℚ) * (D : ℚ) := by
            rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      _ = (D : ℚ) * (c i * ((c i).den : ℚ)) := by
            rw [Rat.mul_den_eq_num, mul_comm]
      _ = (D : ℚ) * c i * ((c i).den : ℚ) := by ring
  have hcInt_rat : Finset.HasPropertyN (fun i ↦ (cInt i : ℚ)) := by
    rw [hcInt_eq]
    exact (hasPropertyN_smul_iff hD_ne).mpr hc
  have hcInt : Finset.HasPropertyN cInt := by
    rw [Finset.hasPropertyN_iff]
    intro I₁ I₂ hdisj hne hsum
    have hsum_rat : (∑ i ∈ I₁, (cInt i : ℚ)) = ∑ i ∈ I₂, (cInt i : ℚ) := by
      simp only [← Int.cast_sum, hsum]
    exact hcInt_rat hdisj hne hsum_rat
  have hsid_int := isLinearFormSidon_logPrimesSet_int hcInt
  have hsid_rat_scaled : Set.IsLinearFormSidon (fun i ↦ (cInt i : ℚ)) logPrimesSet := by
    rw [Set.isLinearFormSidon_iff] at hsid_int ⊢
    intro a b ha hb hab
    refine hsid_int ha hb ?_
    simpa only [Finset.linearFormEval_def, zsmul_eq_mul, Rat.smul_def, Rat.cast_intCast] using hab
  rw [hcInt_eq] at hsid_rat_scaled
  exact (isLinearFormSidon_smul_iff (F := ℚ) (V := ℝ) hD_ne).mp hsid_rat_scaled

/-- Non-vacuity witness: `c = fun i : Fin 3 ↦ (2 : ℤ) ^ (i : ℕ)` satisfies property $N$,
`logPrimesSet` is infinite and `c`-Sidon, and `{Real.log 2, Real.log 3, Real.log 5}` is a concrete
`3`-element `c`-Sidon subset of `logPrimesSet`. -/
theorem exists_isLinearFormSidon_logPrimesSet_witness :
    ∃ (c : Fin 3 → ℤ) (A : Finset ℝ),
      c = (fun i : Fin 3 ↦ (2 : ℤ) ^ (i : ℕ)) ∧
      Finset.HasPropertyN c ∧
      logPrimesSet.Infinite ∧
      Set.IsLinearFormSidon c logPrimesSet ∧
      A = {Real.log 2, Real.log 3, Real.log 5} ∧
      A.card = 3 ∧
      (A : Set ℝ) ⊆ logPrimesSet ∧
      Set.IsLinearFormSidon c (A : Set ℝ) := by
  classical
  let c : Fin 3 → ℤ := fun i ↦ (2 : ℤ) ^ (i : ℕ)
  let A : Finset ℝ := {Real.log 2, Real.log 3, Real.log 5}
  have hc : Finset.HasPropertyN c := hasPropertyN_two_pow (R := ℤ) 3
  have hsid : Set.IsLinearFormSidon c logPrimesSet := isLinearFormSidon_logPrimesSet_int hc
  have hsub : (A : Set ℝ) ⊆ logPrimesSet := by
    intro x hx
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_logPrimesSet_iff.mpr ⟨2, Nat.prime_two, rfl⟩
    · exact mem_logPrimesSet_iff.mpr ⟨3, Nat.prime_three, rfl⟩
    · exact mem_logPrimesSet_iff.mpr ⟨5, Nat.prime_five, rfl⟩
  have hlog_ne : ∀ {m n : ℕ}, 0 < m → 0 < n → m ≠ n →
      Real.log (m : ℝ) ≠ Real.log (n : ℝ) := fun hm hn hmn hlog ↦
    hmn (Nat.cast_injective
      (Real.log_injOn_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn) hlog))
  have h23 : Real.log (2 : ℝ) ≠ Real.log 3 := hlog_ne (by decide) (by decide) (by decide)
  have h25 : Real.log (2 : ℝ) ≠ Real.log 5 := hlog_ne (by decide) (by decide) (by decide)
  have h35 : Real.log (3 : ℝ) ≠ Real.log 5 := hlog_ne (by decide) (by decide) (by decide)
  have hcard : A.card = 3 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h35
    · simp [h23, h25]
  exact ⟨c, A, rfl, hc, infinite_logPrimesSet, hsid, rfl, hcard, hsub, hsid.mono hsub⟩

end Papers.arxiv_2101_01034
