module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manoranjan Singha, Sima Roy, "Compactness
   with ideals", arXiv:2107.00050, https://arxiv.org/abs/2107.00050. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2107_00050.BlockIdealsAndDensity
public import Papers.arxiv_2107_00050.CompactnessBasic
public import Papers.arxiv_2107_00050.UnitIntervalExamples

import Papers.arxiv_2107_00050.ProductsAndShrinking

/-!
# Product Separation Examples and Metric Space Implications (Figure 1)

This module formalizes the countable-product separation examples on `ℕ → Bool` ($\{0, 1\}^{\omega}$)
and the full metric-space implication and separation summary depicted in Figure 1
from Manoranjan Singha and Sima Roy, *Compactness with ideals* (`arXiv:2107.00050`,
`main.tex`), under standard Lean axioms:

- Each factor `Bool` is $\mathcal{I}_d$-compact, yet `ℕ → Bool` is not $\mathcal{I}_d$-compact
  (`densityProductWitnessSeq` and `dyadicBitCode`).
- Each factor `Bool` and `ℕ → Bool` are $\mathcal{I}_1$-compact (via shrinking condition (B)), yet
  `ℕ → Bool` is not $\mathcal{I}_1^*$-compact (`blockProductWitnessSeq`).
- In metric spaces over admissible ideals on `ℕ`, all three positive implications and all three
  strict non-implications of Figure 1 hold
  (`metricSpace_compactness_implications_fig1`, `metricSpace_compactness_separations_fig1`,
  `exists_metricSpace_compactness_separations`).

## Main declarations

- **Countable product `ℕ → Bool` under $\mathcal{I}_d$** (`Papers.arxiv_2107_00050`):
  `densityProductWitnessSeq`, `densityProductWitnessSeq_def`,
  `densityProductWitnessSeq_eq_true_iff`, `densityProductWitnessSeq_eq_false_iff`, `dyadicBitCode`,
  `dyadicBitCode_lt`, `densityProductWitnessSeq_dyadic_tuple_eq_iff`,
  `hasAsymptoticDensity_densityProductWitnessSeq_dyadic_tuple`,
  `mem_asymptoticDensityZero_of_densityProductWitnessSeq_tendsto`,
  `iCompactSpace_asymptoticDensityZero_bool`, `not_iCompactSpace_asymptoticDensityZero_pi_bool`.
- **Countable product `ℕ → Bool` under $\mathcal{I}_1$** (`Papers.arxiv_2107_00050`):
  `blockProductWitnessSeq`, `blockProductWitnessSeq_def`, `blockProductWitnessSeq_eq_false_iff`,
  `blockProductWitnessSeq_eq_true_iff`, `iStarCompactSpace_infiniteBlockIdeal_bool`,
  `iCompactSpace_infiniteBlockIdeal_pi_bool`, `not_iStarCompactSpace_infiniteBlockIdeal_pi_bool`.
- **Figure 1 metric-space implications and separations** (`Papers.arxiv_2107_00050`):
  `metricSpace_compactness_implications_fig1`, `metricSpace_compactness_separations_fig1`,
  `exists_metricSpace_compactness_separations`.

## Source correspondence

- `main.tex`:
  - Section 2, Note 7 and Figure 1 (`\label{fig}`, lines 216–238):
    `metricSpace_compactness_implications_fig1`, `metricSpace_compactness_separations_fig1`,
    `exists_metricSpace_compactness_separations`.
  - Section 3, lines 309–318 (`ℕ → Bool` is not $\mathcal{I}_d$-compact):
    `densityProductWitnessSeq`, `dyadicBitCode`, `densityProductWitnessSeq_dyadic_tuple_eq_iff`,
    `hasAsymptoticDensity_densityProductWitnessSeq_dyadic_tuple`,
    `mem_asymptoticDensityZero_of_densityProductWitnessSeq_tendsto`,
    `iCompactSpace_asymptoticDensityZero_bool`, `not_iCompactSpace_asymptoticDensityZero_pi_bool`.
  - Section 3, lines 329–344 (`ℕ → Bool` is $\mathcal{I}_1$-compact but not
    $\mathcal{I}_1^*$-compact): `blockProductWitnessSeq`,
    `iStarCompactSpace_infiniteBlockIdeal_bool`, `iCompactSpace_infiniteBlockIdeal_pi_bool`,
    `not_iStarCompactSpace_infiniteBlockIdeal_pi_bool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

private lemma biUnion_finset_mem_ideal {α ι : Type*} (I : Order.Ideal (Set α)) (s : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ s, f i ∈ I) : (⋃ i ∈ s, f i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), f i) = ∅ by simp, ← Set.bot_eq_empty]
    exact I.bot_mem
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact I.sup_mem (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_gt_of_infinite {A : Set ℕ} (hA : A.Infinite) (N : ℕ) : ∃ n ∈ A, N < n := by
  obtain ⟨n, hn⟩ := (hA.sdiff (Set.finite_Iic N)).nonempty
  exact ⟨n, hn.1, not_le.mp hn.2⟩

private lemma not_infinite_inter_of_tendsto_atTop_subtype {X : Type*} [TopologicalSpace X]
    {P S : Set ℕ} {f : ℕ → X} {ξ : X} {U : Set X} (hU : U ∈ 𝓝 ξ)
    (hlim : Filter.Tendsto (fun k : P ↦ f k.1) Filter.atTop (𝓝 ξ))
    (hout : ∀ n ∈ P ∩ S, f n ∉ U) : ¬ (P ∩ S).Infinite := by
  intro hinf
  obtain ⟨m₀, hm₀P, _⟩ := hinf.nonempty
  have : Nonempty P := ⟨⟨m₀, hm₀P⟩⟩
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (hlim hU)
  obtain ⟨n, hnPS, hlt⟩ := exists_gt_of_infinite hinf N.1
  exact hout n hnPS (hN ⟨n, hnPS.1⟩ hlt.le)

/-! ### Countable product `ℕ → Bool` is not $\mathcal{I}_d$-compact -/

/-- The periodic dyadic-block sequence `z : ℕ → (ℕ → Bool)` on `ℕ → Bool`: in `1`-based indices
`n' = n + 1` and `m' = m + 1`, `densityProductWitnessSeq n m = true` iff
`n' ≤ m' ∨ (1 ≤ n' % (2 * m') ∧ n' % (2 * m') ≤ m')`. -/
def densityProductWitnessSeq (n m : ℕ) : Bool :=
  decide (n + 1 ≤ m + 1 ∨ (1 ≤ (n + 1) % (2 * (m + 1)) ∧ (n + 1) % (2 * (m + 1)) ≤ m + 1))

/-- Definitional formula for `densityProductWitnessSeq`. -/
theorem densityProductWitnessSeq_def (n m : ℕ) :
    densityProductWitnessSeq n m =
      decide (n + 1 ≤ m + 1 ∨
        (1 ≤ (n + 1) % (2 * (m + 1)) ∧ (n + 1) % (2 * (m + 1)) ≤ m + 1)) := by
  rfl

@[simp, grind =]
theorem densityProductWitnessSeq_eq_true_iff {n m : ℕ} :
    densityProductWitnessSeq n m = true ↔
      n + 1 ≤ m + 1 ∨ (1 ≤ (n + 1) % (2 * (m + 1)) ∧ (n + 1) % (2 * (m + 1)) ≤ m + 1) := by
  rw [densityProductWitnessSeq_def]
  exact decide_eq_true_iff

@[simp, grind =]
theorem densityProductWitnessSeq_eq_false_iff {n m : ℕ} :
    densityProductWitnessSeq n m = false ↔
      ¬ (n + 1 ≤ m + 1 ∨ (1 ≤ (n + 1) % (2 * (m + 1)) ∧ (n + 1) % (2 * (m + 1)) ≤ m + 1)) := by
  rw [densityProductWitnessSeq_def]
  exact decide_eq_false_iff_not

private lemma add_one_mod_two_mul_in_Icc_iff {n M : ℕ} (hM : 1 ≤ M) :
    (1 ≤ (n + 1) % (2 * M) ∧ (n + 1) % (2 * M) ≤ M) ↔ n % (2 * M) < M := by
  have h2M : 0 < 2 * M := by omega
  have hdiv := Nat.div_add_mod n (2 * M)
  have hrem := Nat.mod_lt n h2M
  rcases lt_or_ge (n % (2 * M)) M with hlt | hge
  · have heq : n + 1 = (n % (2 * M) + 1) + (2 * M) * (n / (2 * M)) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hlt ↦ (not_lt_of_ge hge hlt).elim⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrem) with heq | hlt2
    · have hmul : n + 1 = (2 * M) * (n / (2 * M) + 1) := by nlinarith
      rw [hmul, Nat.mul_mod_right] at h1
      omega
    · have heq : n + 1 = (n % (2 * M) + 1) + (2 * M) * (n / (2 * M)) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2] at h2
      omega

private lemma add_one_mod_eq_iff {n c M : ℕ} (hM : 1 ≤ M) :
    (n + 1) % M = (c + 1) % M ↔ n % M = c % M := by
  have hmod_succ : ∀ x : ℕ, (x + 1) % M = if x % M + 1 = M then 0 else x % M + 1 := fun x ↦ by
    have hdx := Nat.div_add_mod x M
    have hrx := Nat.mod_lt x hM
    split_ifs with hxM
    · have hmul : x + 1 = M * (x / M + 1) := by nlinarith
      rw [hmul, Nat.mul_mod_right]
    · have heq : x + 1 = (x % M + 1) + M * (x / M) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_succ n, hmod_succ c]
  generalize n % M = rn
  generalize c % M = rc
  split_ifs with h1 h2 <;> simp_all <;> omega

/-- Canonical residue in `{0, …, 2^(r+1) - 1}` encoding a Boolean pattern `α : Fin (r + 1) → Bool`
along the dyadic coordinates `m = 2^j - 1` of `densityProductWitnessSeq`. -/
def dyadicBitCode : ∀ r : ℕ, (Fin (r + 1) → Bool) → ℕ
  | 0, α => if α 0 then 0 else 1
  | r + 1, α =>
    dyadicBitCode r (α ∘ Fin.castSucc) + if α (Fin.last (r + 1)) then 0 else 2 ^ (r + 1)

/-- `dyadicBitCode r α` is strictly bounded by `2 ^ (r + 1)`. -/
theorem dyadicBitCode_lt : ∀ (r : ℕ) (α : Fin (r + 1) → Bool), dyadicBitCode r α < 2 ^ (r + 1)
  | 0, α => by
    dsimp only [dyadicBitCode]
    split_ifs <;> omega
  | r + 1, α => by
    have ih := dyadicBitCode_lt r (α ∘ Fin.castSucc)
    dsimp only [dyadicBitCode]
    rw [pow_succ]
    split_ifs <;> omega

private lemma forall_mod_lt_two_pow_iff :
    ∀ (r : ℕ) (α : Fin (r + 1) → Bool) (n : ℕ),
      (∀ j : Fin (r + 1), decide (n % 2 ^ ((j : ℕ) + 1) < 2 ^ (j : ℕ)) = α j) ↔
        n % 2 ^ (r + 1) = dyadicBitCode r α
  | 0, α, n => by
    rw [Fin.forall_fin_one]
    simp only [Fin.val_zero, zero_add, pow_one, pow_zero, dyadicBitCode]
    have hrem : n % 2 < 2 := Nat.mod_lt n two_pos
    cases α 0 <;> simp
  | r + 1, α, n => by
    rw [Fin.forall_fin_succ']
    simp_rw [Fin.val_castSucc, Fin.val_last]
    change ((∀ j : Fin (r + 1), decide (n % 2 ^ ((j : ℕ) + 1) < 2 ^ (j : ℕ)) =
        (α ∘ Fin.castSucc) j) ∧ decide (n % 2 ^ (r + 2) < 2 ^ (r + 1)) = α (Fin.last (r + 1))) ↔
      n % 2 ^ (r + 2) = dyadicBitCode (r + 1) α
    rw [forall_mod_lt_two_pow_iff r (α ∘ Fin.castSucc) n]
    set c := dyadicBitCode r (α ∘ Fin.castSucc)
    have hc : c < 2 ^ (r + 1) := dyadicBitCode_lt r (α ∘ Fin.castSucc)
    set u := n % 2 ^ (r + 2)
    have hu_lt : u < 2 * 2 ^ (r + 1) := by
      have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ]; ring
      exact hpow ▸ Nat.mod_lt n (by positivity)
    have hmod_u : n % 2 ^ (r + 1) = u % 2 ^ (r + 1) :=
      (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (Nat.le_succ (r + 1)))).symm
    rw [hmod_u]
    dsimp only [dyadicBitCode]
    change (u % 2 ^ (r + 1) = c ∧ decide (u < 2 ^ (r + 1)) = α (Fin.last (r + 1))) ↔
      u = c + if α (Fin.last (r + 1)) then 0 else 2 ^ (r + 1)
    cases α (Fin.last (r + 1))
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hu_eq ↦ ⟨?_, by omega⟩⟩
      · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rw [hu_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    · simp only [↓reduceIte, add_zero, decide_eq_true_eq]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hu_eq ↦ ⟨?_, hu_eq ▸ hc⟩⟩
      · rwa [Nat.mod_eq_of_lt h2] at h1
      · rw [hu_eq, Nat.mod_eq_of_lt hc]

/-- For `n + 1 > 2 ^ r` and any tuple `α : Fin (r + 1) → Bool`, the dyadic coordinates
`fun j : Fin (r + 1) ↦ densityProductWitnessSeq n (2 ^ (j : ℕ) - 1)` equal `α` if and only if
`n + 1` lies in the single residue class `(dyadicBitCode r α + 1) % 2 ^ (r + 1)` modulo
`2 ^ (r + 1)`. -/
theorem densityProductWitnessSeq_dyadic_tuple_eq_iff {r n : ℕ} (hn : 2 ^ r < n + 1)
    (α : Fin (r + 1) → Bool) :
    (fun j : Fin (r + 1) ↦ densityProductWitnessSeq n (2 ^ (j : ℕ) - 1)) = α ↔
      (n + 1) % 2 ^ (r + 1) = (dyadicBitCode r α + 1) % 2 ^ (r + 1) := by
  rw [funext_iff, add_one_mod_eq_iff Nat.one_le_two_pow,
    Nat.mod_eq_of_lt (dyadicBitCode_lt r α), ← forall_mod_lt_two_pow_iff r α n]
  refine forall_congr' fun j ↦ ?_
  have hj_le : 2 ^ (j : ℕ) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (Fin.is_le j)
  have hm_succ : 2 ^ (j : ℕ) - 1 + 1 = 2 ^ (j : ℕ) := Nat.sub_add_cancel Nat.one_le_two_pow
  have h2pow : 2 * 2 ^ (j : ℕ) = 2 ^ ((j : ℕ) + 1) := by rw [pow_succ]; ring
  have hbeq : densityProductWitnessSeq n (2 ^ (j : ℕ) - 1) =
      decide (n % 2 ^ ((j : ℕ) + 1) < 2 ^ (j : ℕ)) := by
    apply Bool.eq_iff_iff.mpr
    rw [densityProductWitnessSeq_eq_true_iff, hm_succ, or_iff_right (by omega),
      add_one_mod_two_mul_in_Icc_iff Nat.one_le_two_pow, h2pow, decide_eq_true_iff]
  rw [hbeq]

/-- For every `r : ℕ` and `α : Fin (r + 1) → Bool`, the residue class of `1`-based indices
`n + 1 ≡ dyadicBitCode r α + 1 [MOD 2 ^ (r + 1)]` has asymptotic natural density
`1 / 2 ^ (r + 1)`. -/
theorem hasAsymptoticDensity_densityProductWitnessSeq_dyadic_tuple (r : ℕ)
    (α : Fin (r + 1) → Bool) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | (n + 1) % 2 ^ (r + 1) = (dyadicBitCode r α + 1) % 2 ^ (r + 1)}
      (1 / (2 ^ (r + 1) : ℝ)) := by
  have hset : {n : ℕ | (n + 1) % 2 ^ (r + 1) = (dyadicBitCode r α + 1) % 2 ^ (r + 1)} =
      {n : ℕ | n % 2 ^ (r + 1) = dyadicBitCode r α % 2 ^ (r + 1)} :=
    Set.ext fun _ ↦ add_one_mod_eq_iff Nat.one_le_two_pow
  rw [hset]
  simpa using ProbabilityTheory.hasAsymptoticDensity_mod (pow_ne_zero (r + 1) two_ne_zero)
    (dyadicBitCode r α)

/-- Any subsequence of `densityProductWitnessSeq` over `K : Set ℕ` that converges along
`(asymptoticDensityZero.trace K).toFilter` has `K ∈ asymptoticDensityZero`. -/
theorem mem_asymptoticDensityZero_of_densityProductWitnessSeq_tendsto {K : Set ℕ} {ξ : ℕ → Bool}
    (hlim : Filter.Tendsto (fun k : K ↦ densityProductWitnessSeq k.1)
      (asymptoticDensityZero.trace K).toFilter (𝓝 ξ)) :
    K ∈ asymptoticDensityZero := by
  refine mem_asymptoticDensityZero_of_forall_pos fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hr' : 1 / (2 ^ (r + 1) : ℝ) < ε / 2 := by
    have hle : 1 / (2 ^ (r + 1) : ℝ) ≤ 1 / (2 ^ r : ℝ) := by
      gcongr
      · norm_num
      · exact Nat.le_succ r
    exact hle.trans_lt (by simpa [one_div, inv_pow] using hr)
  let α : Fin (r + 1) → Bool := fun j ↦ ξ (2 ^ (j : ℕ) - 1)
  let E : Fin (r + 1) → Set ℕ := fun j ↦
    Subtype.val '' {k : K | densityProductWitnessSeq k.1 (2 ^ (j : ℕ) - 1) ≠ α j}
  have hE_mem : ∀ j : Fin (r + 1), E j ∈ asymptoticDensityZero := fun j ↦
    Order.Ideal.mem_trace_iff.mp <|
      (Order.Ideal.tendsto_toFilter_iff.mp
        ((continuous_apply (2 ^ (j : ℕ) - 1)).tendsto ξ |>.comp hlim)) {α j}
        (IsOpen.mem_nhds (isOpen_discrete {α j}) rfl)
  let F : Set ℕ := (⋃ j ∈ (Finset.univ : Finset (Fin (r + 1))), E j) ∪ Set.Iio (2 ^ r)
  have hF : F ∈ asymptoticDensityZero :=
    asymptoticDensityZero.sup_mem
      (biUnion_finset_mem_ideal asymptoticDensityZero Finset.univ E fun j _ ↦ hE_mem j)
      (mem_asymptoticDensityZero_iff.mpr (Set.finite_Iio _).hasAsymptoticDensity_zero)
  refine ⟨F, hF, {n : ℕ | (n + 1) % 2 ^ (r + 1) = (dyadicBitCode r α + 1) % 2 ^ (r + 1)},
    1 / (2 ^ (r + 1) : ℝ), hr', hasAsymptoticDensity_densityProductWitnessSeq_dyadic_tuple r α, ?_⟩
  intro n hnK
  rcases lt_or_ge n (2 ^ r) with hlt | hge
  · exact Or.inl (Or.inr hlt)
  · by_cases hall : ∀ j : Fin (r + 1), densityProductWitnessSeq n (2 ^ (j : ℕ) - 1) = α j
    · exact Or.inr ((densityProductWitnessSeq_dyadic_tuple_eq_iff (by omega) α).mp (funext hall))
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_univ j) ⟨⟨n, hnK⟩, hj, rfl⟩))

/-- Every factor `Bool` of `ℕ → Bool` is `asymptoticDensityZero`-compact. -/
theorem iCompactSpace_asymptoticDensityZero_bool (_ : ℕ) :
    ICompactSpace asymptoticDensityZero Bool :=
  iCompactSpace_of_finite

/-- The countable product `ℕ → Bool` is not `asymptoticDensityZero`-compact, even though each
factor `Bool` is `asymptoticDensityZero`-compact. -/
theorem not_iCompactSpace_asymptoticDensityZero_pi_bool :
    ¬ ICompactSpace asymptoticDensityZero (ℕ → Bool) := by
  intro hcpt
  obtain ⟨M, _, hM_notMem, _, hlim⟩ := iCompactSpace_iff_forall_seq.mp hcpt Set.univ
    instIsAdmissibleAsymptoticDensityZero.isProper.top_notMem densityProductWitnessSeq
  exact hM_notMem (mem_asymptoticDensityZero_of_densityProductWitnessSeq_tendsto hlim)

/-! ### Countable product `ℕ → Bool` under $\mathcal{I}_1$ and Figure 1 summary -/

/-- Sequence `(z_n)_{n ∈ ℕ}` in `ℕ → Bool` taking `false` on `⋃_{j ≤ i} Δ j` and `true` otherwise,
witnessing that `ℕ → Bool` fails to be `(infiniteBlockIdeal Δ)`-star compact. -/
noncomputable def blockProductWitnessSeq (Δ : ℕ → Set ℕ) (n i : ℕ) : Bool := by
  classical exact !decide (∃ j ≤ i, n ∈ Δ j)

/-- Definitional formula for `blockProductWitnessSeq`. -/
theorem blockProductWitnessSeq_def (Δ : ℕ → Set ℕ) (n i : ℕ) :
    blockProductWitnessSeq Δ n i = (by classical exact !decide (∃ j ≤ i, n ∈ Δ j)) := by
  rfl

@[simp, grind =]
theorem blockProductWitnessSeq_eq_false_iff {Δ : ℕ → Set ℕ} {n i : ℕ} :
    blockProductWitnessSeq Δ n i = false ↔ ∃ j ≤ i, n ∈ Δ j := by
  rw [blockProductWitnessSeq_def]
  classical simp

@[simp, grind =]
theorem blockProductWitnessSeq_eq_true_iff {Δ : ℕ → Set ℕ} {n i : ℕ} :
    blockProductWitnessSeq Δ n i = true ↔ ∀ j ≤ i, n ∉ Δ j := by
  rw [blockProductWitnessSeq_def]
  classical simp

/-- For any infinite partition `Δ` of `ℕ`, every factor `Bool` of `ℕ → Bool` is
`(infiniteBlockIdeal Δ)`-star compact. -/
theorem iStarCompactSpace_infiniteBlockIdeal_bool {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) (_ : ℕ) :
    IStarCompactSpace (infiniteBlockIdeal Δ) Bool := by
  have := hΔ.isAdmissible_infiniteBlockIdeal
  exact iStarCompactSpace_of_finite

/-- For any infinite partition `Δ` of `ℕ`, the countable product `ℕ → Bool` is
`(infiniteBlockIdeal Δ)`-compact. -/
theorem iCompactSpace_infiniteBlockIdeal_pi_bool {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) :
    ICompactSpace (infiniteBlockIdeal Δ) (ℕ → Bool) := by
  have := hΔ.isAdmissible_infiniteBlockIdeal
  let m : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  exact @ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB (infiniteBlockIdeal Δ)
    (ℕ → Bool) m inferInstance hΔ.hasShrinkingCondB_infiniteBlockIdeal

/-- For any infinite partition `Δ` of `ℕ`, the countable product `ℕ → Bool` is not
`(infiniteBlockIdeal Δ)`-star compact. -/
theorem not_iStarCompactSpace_infiniteBlockIdeal_pi_bool {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) :
    ¬ IStarCompactSpace (infiniteBlockIdeal Δ) (ℕ → Bool) := by
  have hAdm := hΔ.isAdmissible_infiniteBlockIdeal
  intro hstar
  obtain ⟨M, _, hM_notMem, ξ, hlim⟩ := iStarCompactSpace_iff_forall_seq.mp hstar Set.univ
    hAdm.isProper.top_notMem (blockProductWitnessSeq Δ)
  obtain ⟨P, _, hdiff, hP_lim⟩ := (tendstoStar_trace_iff hM_notMem).mp hlim
  have hP_notMem : P ∉ infiniteBlockIdeal Δ := fun hPI ↦
    hM_notMem ((infiniteBlockIdeal Δ).lower (Set.subset_sdiff_union M P)
      ((infiniteBlockIdeal Δ).sup_mem hdiff hPI))
  have hinf_blocks : {i : ℕ | (P ∩ Δ i).Infinite}.Infinite := fun hfin ↦
    hP_notMem (mem_infiniteBlockIdeal_iff.mpr hfin)
  obtain ⟨i₁, hi₁⟩ := hinf_blocks.nonempty
  obtain ⟨i₂, hi₂, hlt12⟩ := exists_gt_of_infinite hinf_blocks i₁
  have hcoord : Filter.Tendsto (fun k : P ↦ blockProductWitnessSeq Δ k.1 i₁)
      Filter.atTop (𝓝 (ξ i₁)) := (continuous_apply i₁).tendsto ξ |>.comp hP_lim
  cases hξ : ξ i₁
  · rw [hξ] at hcoord
    refine not_infinite_inter_of_tendsto_atTop_subtype
      (f := fun n ↦ blockProductWitnessSeq Δ n i₁)
      (IsOpen.mem_nhds (isOpen_discrete {false}) rfl) hcoord (fun n hn hf ↦ ?_) hi₂
    obtain ⟨j, hji₁, hnj⟩ := blockProductWitnessSeq_eq_false_iff.mp hf
    have := hΔ.eq_of_mem hnj hn.2
    omega
  · rw [hξ] at hcoord
    refine not_infinite_inter_of_tendsto_atTop_subtype
      (f := fun n ↦ blockProductWitnessSeq Δ n i₁)
      (IsOpen.mem_nhds (isOpen_discrete {true}) rfl) hcoord (fun n hn ht ↦ ?_) hi₁
    exact blockProductWitnessSeq_eq_true_iff.mp ht i₁ le_rfl hn.2

/-- All three solid implication arrows in Figure 1 for metric spaces over an
admissible ideal `I` on `ℕ`:
1. `IStarCompactSpace I X → ICompactSpace I X`;
2. `IStarCompactSpace I X → CompactSpace X`;
3. `ICompactSpace I X → CompactSpace X`. -/
theorem metricSpace_compactness_implications_fig1 {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [MetricSpace X] :
    (IStarCompactSpace I X → ICompactSpace I X) ∧
      (IStarCompactSpace I X → CompactSpace X) ∧
      (ICompactSpace I X → CompactSpace X) :=
  ⟨IStarCompactSpace.iCompactSpace, IStarCompactSpace.compactSpace_of_metric,
   ICompactSpace.compactSpace_of_metric⟩

/-- Concrete metric-space witnesses for all three strict non-implications among compactness,
$\mathcal{I}$-compactness, and $\mathcal{I}^*$-compactness depicted in Figure 1:
1. `(ℕ → Bool, PiNat.metricSpace)` under `infiniteBlockIdeal natUnpairPartition` is
   $\mathcal{I}$-compact but not $\mathcal{I}^*$-compact;
2. `unitInterval` ($[0, 1]$) under `infiniteBlockIdeal natUnpairPartition` is compact (and
   $\mathcal{I}$-compact) but not $\mathcal{I}^*$-compact;
3. `unitInterval` ($[0, 1]$) under `asymptoticDensityZero` ($\mathcal{I}_d$) is compact but not
   $\mathcal{I}$-compact. -/
theorem metricSpace_compactness_separations_fig1 :
    (let m : MetricSpace (ℕ → Bool) := PiNat.metricSpace
     @ICompactSpace (infiniteBlockIdeal natUnpairPartition)
         (ℕ → Bool) m.toUniformSpace.toTopologicalSpace ∧
       ¬ @IStarCompactSpace (infiniteBlockIdeal natUnpairPartition)
         (ℕ → Bool) m.toUniformSpace.toTopologicalSpace) ∧
      (CompactSpace unitInterval ∧
        ICompactSpace (infiniteBlockIdeal natUnpairPartition) unitInterval ∧
        ¬ IStarCompactSpace (infiniteBlockIdeal natUnpairPartition) unitInterval) ∧
      (CompactSpace unitInterval ∧
        ¬ ICompactSpace asymptoticDensityZero unitInterval) :=
  ⟨⟨iCompactSpace_infiniteBlockIdeal_pi_bool isInfiniteNatPartition_natUnpairPartition,
      not_iStarCompactSpace_infiniteBlockIdeal_pi_bool isInfiniteNatPartition_natUnpairPartition⟩,
    ⟨inferInstance,
      iCompactSpace_infiniteBlockIdeal_unitInterval isInfiniteNatPartition_natUnpairPartition,
      not_iStarCompactSpace_infiniteBlockIdeal_unitInterval
        isInfiniteNatPartition_natUnpairPartition⟩,
    ⟨inferInstance, not_iCompactSpace_asymptoticDensityZero_unitInterval⟩⟩

/-- Existential metric-space separation summary: in metric spaces over admissible ideals on `ℕ`,
$\mathcal{I}$-compactness does not imply $\mathcal{I}^*$-compactness, compactness does not imply
$\mathcal{I}^*$-compactness, and compactness does not imply $\mathcal{I}$-compactness. -/
theorem exists_metricSpace_compactness_separations :
    (∃ (I : Order.Ideal (Set ℕ)) (_ : IsAdmissible I) (X : Type) (_ : MetricSpace X),
        ICompactSpace I X ∧ ¬ IStarCompactSpace I X) ∧
      (∃ (I : Order.Ideal (Set ℕ)) (_ : IsAdmissible I) (X : Type) (_ : MetricSpace X),
          CompactSpace X ∧ ¬ IStarCompactSpace I X) ∧
      (∃ (I : Order.Ideal (Set ℕ)) (_ : IsAdmissible I) (X : Type) (_ : MetricSpace X),
          CompactSpace X ∧ ¬ ICompactSpace I X) := by
  obtain ⟨h₁, h₂, h₃⟩ := metricSpace_compactness_separations_fig1
  exact ⟨⟨_, inferInstance, ℕ → Bool, PiNat.metricSpace, h₁⟩,
    ⟨_, inferInstance, unitInterval, inferInstance, h₂.1, h₂.2.2⟩,
    ⟨_, inferInstance, unitInterval, inferInstance, h₃⟩⟩

end Papers.arxiv_2107_00050
