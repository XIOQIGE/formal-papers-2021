module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Boruvka
public import Papers.arxiv_2109_02115.Counting
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master Model & Matrix-Vector Multiplication Queries (Sections 4 & 5.1 of Auza–Lee)

Unconditional proofs (under standard Lean axioms) of Algorithm 3, Lemma 3 (`lem:recover`),
Theorem 8 (`thm:con_master`), and Corollary 9 (`cor:mv`) from Arinta Auza and Troy Lee,
*On the query complexity of connectivity with global queries* (`arXiv:2109.02115`).

## Main definitions

* `Papers.arxiv_2109_02115.recoverAlg`, `recoverQueries`: Algorithm 3, implementing
  $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ on disjoint $R, S$ using $[A v]_{>0} \circ (1 - v)$
  master-model queries.
* `Papers.arxiv_2109_02115.masterSpanningForestAlg`, `masterConQueries`: randomized adaptive
  master-model spanning-forest algorithm obtained by compiling Algorithm 2 (`findSpanningForestAlg`)
  with Algorithm 3 (`recoverAlg`).
* `Papers.arxiv_2109_02115.mvSpanningForestAlg`: randomized adaptive matrix-vector
  multiplication spanning-forest algorithm (Corollary 9).

## Main results

* `Papers.arxiv_2109_02115.lem_recover_general`: general $\delta \in (0, 1)$ query bound and
  correctness of Algorithm 3.
* `Papers.arxiv_2109_02115.lem_recover`: Lemma 3 (`lem:recover`), $O(\log^3 n)$ master-model
  queries for $\delta = 1/n^2$.
* `Papers.arxiv_2109_02115.thm_con_master`: Theorem 8 (`thm:con_master`), $O(\log^4 n)$
  master-model queries outputting a spanning forest with probability at least $49/50$ (hence
  at least $4/5$).
* `Papers.arxiv_2109_02115.cor_mv`: Corollary 9 (`cor:mv`), $O(\log^4 n)$ matrix-vector
  multiplication queries outputting a spanning forest with probability at least $49/50$.

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021), Sections 4 and 5.1.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Probability Matrix
open scoped ENNReal

/-! ### Row restriction, masking, and master-model OR-query simulation -/

/-- Row $i$ of a Boolean matrix $B$ masked to column subset $S$. -/
def maskedRow {n : ℕ} (B : Matrix (Fin n) (Fin n) Bool) (S : Finset (Fin n)) (i : Fin n) :
    Fin n → Bool :=
  fun j => decide (j ∈ S ∧ B i j = true)

/-- Mask a query vector $q \in \{0, 1\}^n$ to support inside $S$. -/
def maskQuery {n : ℕ} (S : Finset (Fin n)) (q : Fin n → Bool) : Fin n → Bool :=
  fun j => decide (j ∈ S ∧ q j = true)

theorem maskedRow_inter {n : ℕ} (B : Matrix (Fin n) (Fin n) Bool)
    (H S : Finset (Fin n)) (i : Fin n) :
    hammingWeight (maskedRow B (H ∩ S) i) = restrictedWeight (maskedRow B S i) H := by
  rw [hammingWeight_eq_card, restrictedWeight_eq_card]
  congr 1
  ext j
  simp only [maskedRow, mem_filter, mem_univ, true_and, mem_inter, decide_eq_true_eq]
  tauto

/-- On disjoint $R, S \subseteq [n]$ and any non-negative $A \in \mathbb{R}^{n \times n}$,
a masked master-model query $[A (q|_S)]_{>0} \circ (1 - q|_S)$ evaluated at $i \in R$ equals
the OR query `orQuery (maskedRow [A]_{>0} S i) q`. -/
theorem masterQuery_maskQuery_eq_orQuery {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {R S : Finset (Fin n)} (hdisj : Disjoint R S)
    {i : Fin n} (hi : i ∈ R) (q : Fin n → Bool) :
    masterQuery A (maskQuery S q) i = orQuery (maskedRow (matPosIndicator A) S i) q := by
  rw [masterQuery_eq_boolMasterQuery A hA]
  have hiS : i ∉ S := Finset.disjoint_left.mp hdisj hi
  have hmi : maskQuery S q i = false := by
    simp [maskQuery, hiS]
  simp only [boolMasterQuery_apply, boolHadamard_apply, boolComplement_apply, hmi, Bool.not_false,
    Bool.and_true, boolMatVec_apply, orQuery_apply, maskedRow]
  simp only [maskQuery]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, hBij, hqj⟩
    simp only [decide_eq_true_eq] at hqj
    exact ⟨j, hqj.2, by simp [hqj.1, hBij]⟩
  · rintro ⟨j, hqj, hrow⟩
    simp only [decide_eq_true_eq] at hrow
    exact ⟨j, hrow.2, by simp [hrow.1, hqj]⟩

theorem masterQuery_maskQuery_subset_eq_orQuery {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {R S H : Finset (Fin n)} (hdisj : Disjoint R S)
    {i : Fin n} (hi : i ∈ R) (q : Fin n → Bool) :
    masterQuery A (maskQuery (H ∩ S) q) i =
      orQuery (maskedRow (matPosIndicator A) (H ∩ S) i) q :=
  masterQuery_maskQuery_eq_orQuery A hA
    (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj) hi q

/-! ### Algorithm 3 (`alg:recover`): parameters, buckets, seed distribution, and decoder -/

/-- Dyadic bucket count $B(n) = \lceil \log_2(\max(n, 1)) \rceil$ (buckets $0, 1, \dots, B$). -/
noncomputable def numBuckets (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (max n 1 : ℕ))

/-- Scale $t_b = 2^b$ of bucket $b$. -/
def bucketScale (b : ℕ) : ℝ :=
  (2 : ℝ) ^ b

private theorem bucketScale_pos (b : ℕ) : 0 < bucketScale b := by
  unfold bucketScale; positivity

/-- Membership of an estimate `est` in bucket `b`: `[1/2, 1]` for `b = 0` and `(2^(b-1), 2^b]`
for `b ≥ 1`. -/
def inBucket (b : ℕ) (est : ℝ) : Prop :=
  if b = 0 then (1 / 2 : ℝ) ≤ est ∧ est ≤ 1
  else (2 : ℝ) ^ (b - 1) < est ∧ est ≤ (2 : ℝ) ^ b

private theorem inBucket_true_range {b c : ℕ} {est : ℝ}
    (hgood : IsGoodScalarEstimate est (c : ℝ)) (hb : inBucket b est) :
    bucketScale b / 8 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 2 * bucketScale b := by
  rw [isGoodScalarEstimate_iff] at hgood
  unfold inBucket at hb
  unfold bucketScale
  split_ifs at hb with hb0
  · subst hb0
    simp only [pow_zero]
    constructor <;> linarith [hgood.1, hgood.2, hb.1, hb.2]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hpow : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (b - 1) := by positivity
    constructor <;> linarith [hgood.1, hgood.2]

private theorem exists_bucket_of_good {n c : ℕ} {est : ℝ} (hc1 : 1 ≤ c) (hcn : c ≤ n)
    (hgood : IsGoodScalarEstimate est (c : ℝ)) :
    ∃ b : Fin (numBuckets n + 1), inBucket b.1 est := by
  classical
  rw [isGoodScalarEstimate_iff] at hgood
  have hc_pos : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hc_le : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
  have hest_lo : (1 / 2 : ℝ) ≤ est := by linarith [hgood.2]
  have hn1 : 1 ≤ n := le_trans hc1 hcn
  have h2B : (n : ℝ) ≤ (2 : ℝ) ^ numBuckets n := by
    have hmax : (max n 1 : ℕ) = n := max_eq_left hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hceil : Real.logb 2 (n : ℝ) ≤ (numBuckets n : ℝ) := by
      simpa [numBuckets, hmax] using Nat.le_ceil (Real.logb 2 (max n 1 : ℕ))
    calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hnpos).symm
      _ ≤ (2 : ℝ) ^ (numBuckets n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = (2 : ℝ) ^ numBuckets n := Real.rpow_natCast 2 (numBuckets n)
  have hest_hi : est ≤ (2 : ℝ) ^ numBuckets n := le_trans hgood.1 (le_trans hc_le h2B)
  let S : Finset (Fin (numBuckets n + 1)) :=
    Finset.univ.filter fun b : Fin (numBuckets n + 1) => est ≤ (2 : ℝ) ^ b.1
  have hne : S.Nonempty := ⟨⟨numBuckets n, Nat.lt_succ_self _⟩, by
    simp [S, hest_hi]⟩
  let b := S.min' hne
  have hb_le : est ≤ (2 : ℝ) ^ b.1 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  refine ⟨b, ?_⟩
  unfold inBucket
  split_ifs with hb0
  · rw [hb0, pow_zero] at hb_le
    exact ⟨hest_lo, hb_le⟩
  · have hb1 : 1 ≤ b.1 := Nat.pos_of_ne_zero hb0
    let bprev : Fin (numBuckets n + 1) := ⟨b.1 - 1, by omega⟩
    have hnot : bprev ∉ S := by
      intro hmem
      have hle := Finset.min'_le S bprev hmem
      change b.1 ≤ b.1 - 1 at hle
      omega
    have hgt : (2 : ℝ) ^ (b.1 - 1) < est := by
      simp only [S, mem_filter, mem_univ, true_and, not_le] at hnot
      exact hnot
    exact ⟨hgt, hb_le⟩

/-- Per-row counting error budget $\delta / (3 \max(n, 1))$. -/
noncomputable def recoverDeltaCount (n : ℕ) (δ : ℝ) : ℝ :=
  δ / (3 * (max n 1 : ℕ))

/-- Per-bucket sampling error budget $\delta / (6 (B(n) + 1))$. -/
noncomputable def recoverDeltaSamp (n : ℕ) (δ : ℝ) : ℝ :=
  δ / (6 * ((numBuckets n + 1 : ℕ) : ℝ))

/-- Sample count $s_b = \lceil 8 n \ln(\max(n, 1) / \delta_{\mathrm{samp}}) / 2^b \rceil$. -/
noncomputable def recoverSampleSize (n : ℕ) (δ : ℝ) (b : ℕ) : ℕ :=
  Nat.ceil (8 * (n : ℝ) * Real.log ((max n 1 : ℝ) / recoverDeltaSamp n δ) / bucketScale b)

/-- Sparsity threshold $d_{\mathrm{cgt}}$ for CGT recovery in each bucket. -/
noncomputable def recoverCgtSparsity (n : ℕ) (δ : ℝ) : ℕ :=
  min (max n 1) (max 1 (Nat.floor (64 * Real.log ((max n 1 : ℝ) / recoverDeltaSamp n δ))))

/-- Per-bucket per-row CGT error budget $\delta / (3 (B(n) + 1) \max(n, 1))$. -/
noncomputable def recoverDeltaCgt (n : ℕ) (δ : ℝ) : ℝ :=
  δ / (3 * ((numBuckets n + 1 : ℕ) : ℝ) * (max n 1 : ℕ))

/-- Number of CGT tests per bucket. -/
noncomputable def recoverCgtTests (n : ℕ) (δ : ℝ) : ℕ :=
  cgtTests n (recoverCgtSparsity n δ) (recoverDeltaCgt n δ)

/-- Total number of master-model queries made by Algorithm 3 (`recoverAlg n R S δ`). -/
noncomputable def recoverQueries (n : ℕ) (δ : ℝ) : ℕ :=
  if n = 0 then 0
  else countingQueries n (recoverDeltaCount n δ) +
    (numBuckets n + 1) * recoverCgtTests n δ

/-- Random seed for one invocation of Algorithm 3 (`recoverAlg`), independent of `(R, S)`. -/
structure RecoverSeed (n : ℕ) (δ : ℝ) where
  /-- Non-adaptive OR queries for Step 1 (counting). -/
  countQs : List (Fin n → Bool)
  /-- Independent column draws for each dyadic bucket in Step 3. -/
  draws : (b : Fin (numBuckets n + 1)) → Fin (recoverSampleSize n δ b.1) → Fin n
  /-- Random group-testing matrices for each dyadic bucket in Step 4. -/
  cgtMats : Fin (numBuckets n + 1) → Matrix (Fin n) (Fin (recoverCgtTests n δ)) Bool

private theorem recoverCgtSparsity_pos (n : ℕ) (δ : ℝ) : 0 < recoverCgtSparsity n δ := by
  unfold recoverCgtSparsity
  exact lt_min (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))

private theorem recoverCgtSparsity_le {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    recoverCgtSparsity n δ ≤ n := by
  have hmax : max n 1 = n := max_eq_left hn
  unfold recoverCgtSparsity
  rw [hmax]
  exact min_le_left _ _

/-- Product distribution over `RecoverSeed n δ` (independent of $R, S, A$). -/
noncomputable def recoverSeedDist (n : ℕ) (δ : ℝ) : PMF (RecoverSeed n δ) :=
  if hn : 0 < n then
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let d := recoverCgtSparsity n δ
    let hd : 0 < d := recoverCgtSparsity_pos n δ
    (countingQueryList n (recoverDeltaCount n δ)).bind fun countQs =>
      (PMF.pi fun b : Fin (numBuckets n + 1) =>
          PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).bind fun draws =>
        (PMF.piFin fun _ : Fin (numBuckets n + 1) =>
            cgtMatrixDist n (recoverCgtTests n δ) d hd).map fun cgtMats =>
          ⟨countQs, draws, cgtMats⟩
  else
    PMF.pure ⟨[], fun _ r => False.elim (by
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
      have hr := r.2
      simp [recoverSampleSize, h0] at hr),
      fun _ i _ => False.elim (by
        have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
        have hi := i.2
        omega)⟩

/-- Query list issued to the master model for fixed seed `ω` and column set `S`. -/
noncomputable def recoverQueryList (n : ℕ) (δ : ℝ) (S : Finset (Fin n)) (ω : RecoverSeed n δ) :
    List (Fin n → Bool) :=
  ω.countQs.map (maskQuery S) ++
    (List.finRange (numBuckets n + 1)).flatMap fun b =>
      (List.finRange (recoverCgtTests n δ)).map fun t =>
        maskQuery (sampleSet (ω.draws b) ∩ S) (fun j => ω.cgtMats b j t)

/-- Deterministic post-processing of master-model query answers in Algorithm 3. -/
noncomputable def recoverDecode (n : ℕ) (δ : ℝ) (R S : Finset (Fin n)) (ω : RecoverSeed n δ)
    (ans : List (Fin n → Bool)) : Finset (Fin n × Fin n) := by
  classical
  let Qc := countingQueries n (recoverDeltaCount n δ)
  let kc := recoverCgtTests n δ
  let countAns := ans.take Qc
  let cgtAns := ans.drop Qc
  let est : Fin n → ℝ := fun i =>
    countingListDecode n (recoverDeltaCount n δ) (countAns.map fun v => v i)
  let xhat : Fin (numBuckets n + 1) → Fin n → Fin n → Bool := fun b i =>
    compDecode (ω.cgtMats b) fun t : Fin kc =>
      (cgtAns.getD (b.1 * kc + t.1) (fun _ => false)) i
  exact (R ×ˢ S).filter fun p =>
    ∃ b : Fin (numBuckets n + 1),
      inBucket b.1 (est p.1) ∧ p.2 ∈ sampleSet (ω.draws b) ∧ xhat b p.1 p.2 = true

/-- Deterministic query tree of Algorithm 3 for a fixed seed `ω`. -/
noncomputable def recoverTree (n : ℕ) (δ : ℝ) (R S : Finset (Fin n)) (ω : RecoverSeed n δ) :
    QueryTree (Fin n → Bool) (Fin n → Bool) (Finset (Fin n × Fin n)) :=
  if n = 0 then .leaf ∅
  else QueryTree.nonAdaptive (recoverQueryList n δ S ω) (recoverDecode n δ R S ω)

/-- **Algorithm 3 (`main.tex:437-452`)**: Randomized non-adaptive implementation of
$\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ using master-model queries. -/
noncomputable def recoverAlg (n : ℕ) (R S : Finset (Fin n)) (δ : ℝ) :
    RandQueryAlg (Fin n → Bool) (Fin n → Bool) (Finset (Fin n × Fin n)) :=
  (recoverSeedDist n δ).map (recoverTree n δ R S)

/-! ### Correctness and query-complexity analysis of Algorithm 3 (Lemma 3) -/

private theorem list_getD_flatMap_finRange' {α : Type*} (B m : ℕ)
    (f : Fin B → Fin m → α) (d : α) (b : Fin B) (t : Fin m) :
    ((List.finRange B).flatMap fun b' => (List.finRange m).map fun t' => f b' t').getD
      (b.1 * m + t.1) d = f b t := by
  have hget : ∀ (k : ℕ) (g : Fin k → Fin m → α) (b' : Fin k) (t' : Fin m),
      ((List.finRange k).flatMap fun a => (List.finRange m).map fun c => g a c)[b'.1 * m + t'.1]? =
        some (g b' t') := by
    intro k
    induction k with
    | zero => intro _ b'; exact Fin.elim0 b'
    | succ k ih =>
      intro g b' t'
      rw [List.finRange_succ, List.flatMap_cons]
      have hlen : ((List.finRange m).map fun c => g 0 c).length = m := by simp
      refine Fin.cases ?_ ?_ b'
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hlen]; exact t'.2)]
        simp
      · intro b0
        simp only [Fin.val_succ]
        rw [List.getElem?_append_right (by rw [hlen]; nlinarith)]
        have hsub : (b0.1 + 1) * m + t'.1 - ((List.finRange m).map fun c => g 0 c).length =
            b0.1 * m + t'.1 := by rw [hlen]; ring_nf; omega
        rw [hsub]
        have hshift : ((List.finRange k).map Fin.succ).flatMap
              (fun a => (List.finRange m).map fun c => g a c) =
            (List.finRange k).flatMap (fun a => (List.finRange m).map fun c => g a.succ c) := by
          rw [List.flatMap_map]
        rw [hshift]
        exact ih (fun a c => g a.succ c) b0 t'
  simp [List.getD_eq_getElem?_getD, hget B f b t]

theorem recoverTree_costLe {n : ℕ} {δ : ℝ} (R S : Finset (Fin n)) {ω : RecoverSeed n δ}
    (hω : ω ∈ (recoverSeedDist n δ).support) :
    (recoverTree n δ R S ω).CostLe (recoverQueries n δ) := by
  by_cases hn0 : n = 0
  · simp [recoverTree, recoverQueries, hn0]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [recoverTree, recoverQueries, hn0, ↓reduceIte]
    have hlen_c : ω.countQs.length = countingQueries n (recoverDeltaCount n δ) := by
      simp only [recoverSeedDist, hn, ↓reduceDIte, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff] at hω
      obtain ⟨countQs, hcount, _, _, _, _, hEq⟩ := hω
      rw [← hEq]
      exact countingQueryList_length hcount
    have hlen : (recoverQueryList n δ S ω).length =
        countingQueries n (recoverDeltaCount n δ) +
          (numBuckets n + 1) * recoverCgtTests n δ := by
      simp only [recoverQueryList, List.length_append, List.length_map, hlen_c,
        List.length_flatMap, List.length_finRange, List.map_const', List.sum_replicate,
        smul_eq_mul]
    rw [← hlen]
    exact QueryTree.costLe_nonAdaptive _ _

theorem recoverAlg_usesAtMost (n : ℕ) (R S : Finset (Fin n)) (δ : ℝ) :
    (recoverAlg n R S δ).UsesAtMost (recoverQueries n δ) := by
  rw [RandQueryAlg.usesAtMost_iff]
  intro t ht
  rw [recoverAlg, PMF.mem_support_map_iff] at ht
  obtain ⟨ω, hω, rfl⟩ := ht
  exact recoverTree_costLe R S hω

/-- Deterministic sufficiency: if counting, sampling, and CGT succeed on `ω`, then
`recoverTree n δ R S ω` outputs a valid `RecoverOneFromAll` answer for `(A, R, S)`. -/
private theorem recoverTree_valid_of_good {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {R S : Finset (Fin n)} (hdisj : Disjoint R S)
    (ω : RecoverSeed n δ)
    (hlen : ω.countQs.length = countingQueries n (recoverDeltaCount n δ))
    (hGoodCount : ∀ i ∈ R,
      IsGoodScalarEstimate
        (countingListDecode n (recoverDeltaCount n δ)
          (ω.countQs.map (orQuery (maskedRow (matPosIndicator A) S i))))
        (hammingWeight (maskedRow (matPosIndicator A) S i) : ℝ))
    (hGoodSamp : ∀ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R →
      bucketScale b.1 / 8 ≤ (hammingWeight (maskedRow (matPosIndicator A) S i) : ℝ) →
      (hammingWeight (maskedRow (matPosIndicator A) S i) : ℝ) ≤ 2 * bucketScale b.1 →
      1 ≤ restrictedWeight (maskedRow (matPosIndicator A) S i) (sampleSet (ω.draws b)) ∧
      restrictedWeight (maskedRow (matPosIndicator A) S i) (sampleSet (ω.draws b)) ≤
        recoverCgtSparsity n δ)
    (hGoodCgt : ∀ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R →
      hammingWeight (maskedRow (matPosIndicator A) (sampleSet (ω.draws b) ∩ S) i) ≤
        recoverCgtSparsity n δ →
      compDecode (ω.cgtMats b)
        (cgtOutcome (ω.cgtMats b)
          (maskedRow (matPosIndicator A) (sampleSet (ω.draws b) ∩ S) i)) =
        maskedRow (matPosIndicator A) (sampleSet (ω.draws b) ∩ S) i) :
    IsValidRecoverOutput A R S ((recoverTree n δ R S ω).eval (masterQuery A)) := by
  classical
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  set Bmat := matPosIndicator A
  set Qc := countingQueries n (recoverDeltaCount n δ)
  set kc := recoverCgtTests n δ
  simp only [recoverTree, hn0, ↓reduceIte, QueryTree.eval_nonAdaptive, recoverDecode]
  set ans := (recoverQueryList n δ S ω).map (masterQuery A)
  have htake : ans.take Qc = (ω.countQs.map (maskQuery S)).map (masterQuery A) := by
    simp only [ans, recoverQueryList, List.map_append]
    have hlen1 : ((ω.countQs.map (maskQuery S)).map (masterQuery A)).length = Qc := by
      simp [Qc, hlen]
    rw [← hlen1, List.take_left]
  have hdrop : ans.drop Qc =
      (List.finRange (numBuckets n + 1)).flatMap fun b =>
        (List.finRange kc).map fun t =>
          masterQuery A (maskQuery (sampleSet (ω.draws b) ∩ S) (fun j => ω.cgtMats b j t)) := by
    simp only [ans, recoverQueryList, List.map_append]
    have hlen1 : ((ω.countQs.map (maskQuery S)).map (masterQuery A)).length = Qc := by
      simp [Qc, hlen]
    rw [← hlen1, List.drop_left, List.map_flatMap]
    simp only [List.map_map]
    rfl
  have hest_eq : ∀ i ∈ R,
      countingListDecode n (recoverDeltaCount n δ) ((ans.take Qc).map fun v => v i) =
        countingListDecode n (recoverDeltaCount n δ)
          (ω.countQs.map (orQuery (maskedRow Bmat S i))) := by
    intro i hi
    congr 1
    rw [htake, List.map_map, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    exact masterQuery_maskQuery_eq_orQuery A hA hdisj hi q
  have hcgt_eq : ∀ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R →
      (fun t : Fin kc => ((ans.drop Qc).getD (b.1 * kc + t.1) (fun _ => false)) i) =
        cgtOutcome (ω.cgtMats b) (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i) := by
    intro b i hi
    funext t
    rw [hdrop]
    have hget := list_getD_flatMap_finRange' (numBuckets n + 1) kc
      (fun b' t' => masterQuery A
        (maskQuery (sampleSet (ω.draws b') ∩ S) (fun j => ω.cgtMats b' j t')))
      (fun _ => false) b t
    rw [hget, masterQuery_maskQuery_subset_eq_orQuery A hA hdisj hi]
    simp only [orQuery_apply, cgtOutcome_apply]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, h1, h2⟩; exact ⟨j, h2, h1⟩
    · rintro ⟨j, h1, h2⟩; exact ⟨j, h2, h1⟩
  rw [isValidRecoverOutput_iff]
  constructor
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨hiR, hjS⟩, b, hb_in, hjH, hdec⟩ := hp
    refine ⟨hiR, hjS, ?_⟩
    rw [hest_eq p.1 hiR] at hb_in
    have hrange := inBucket_true_range (hGoodCount p.1 hiR) hb_in
    have hsamp := hGoodSamp b p.1 hiR hrange.1 hrange.2
    have hwt_le : hammingWeight (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) p.1) ≤
        recoverCgtSparsity n δ := by
      rw [maskedRow_inter]; exact hsamp.2
    have hrec := hGoodCgt b p.1 hiR hwt_le
    rw [hcgt_eq b p.1 hiR, hrec] at hdec
    simp only [maskedRow, Bmat, decide_eq_true_eq] at hdec
    exact (matPosIndicator_eq_true_iff A p.1 p.2).mp hdec.2
  · intro i hiR ⟨j₀, hj₀S, hApos⟩
    have hc_pos : 1 ≤ hammingWeight (maskedRow Bmat S i) := by
      rw [hammingWeight_eq_card]
      exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [maskedRow, Bmat, hj₀S, (matPosIndicator_eq_true_iff A i j₀).mpr hApos]⟩⟩
    have hc_le : hammingWeight (maskedRow Bmat S i) ≤ n := hammingWeight_le _
    obtain ⟨b, hb_in⟩ := exists_bucket_of_good hc_pos hc_le (hGoodCount i hiR)
    have hrange := inBucket_true_range (hGoodCount i hiR) hb_in
    have hsamp := hGoodSamp b i hiR hrange.1 hrange.2
    have hwt_ge : 1 ≤ hammingWeight (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i) := by
      rw [maskedRow_inter]; exact hsamp.1
    have hwt_le : hammingWeight (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i) ≤
        recoverCgtSparsity n δ := by
      rw [maskedRow_inter]; exact hsamp.2
    rw [hammingWeight_eq_card] at hwt_ge
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hwt_ge
    simp only [mem_filter, mem_univ, true_and, maskedRow, mem_inter, decide_eq_true_eq] at hj
    obtain ⟨⟨hjH, hjS⟩, hBij⟩ := hj
    refine ⟨j, hjS, ?_, (matPosIndicator_eq_true_iff A i j).mp hBij⟩
    simp only [mem_filter, mem_product]
    refine ⟨⟨hiR, hjS⟩, b, ?_, hjH, ?_⟩
    · rwa [hest_eq i hiR]
    · rw [hcgt_eq b i hiR, hGoodCgt b i hiR hwt_le]
      simp [maskedRow, hjH, hjS, hBij]

private theorem pmf_map_const {α β : Type*} (μ : PMF α) (b : β) :
    μ.map (fun _ => b) = PMF.pure b := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hy : y = b
  · subst hy; simp [PMF.tsum_coe]
  · simp [hy]

/-- General $\delta \in (0, 1)$ correctness theorem for Algorithm 3 (`recoverAlg`):
implements $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ on all disjoint $R, S$. -/
theorem recoverAlg_implements {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ImplementsRecover A δ (fun p => (recoverAlg n p.1 p.2 δ).run (masterQuery A)) := by
  classical
  rw [implementsRecover_iff]
  intro R S hdisj
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : {T : Finset (Fin 0 × Fin 0) | ¬ IsValidRecoverOutput A R S T} = ∅ := by
      ext T
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      apply h
      rw [isValidRecoverOutput_iff]
      exact ⟨fun p => Fin.elim0 p.1, fun i => Fin.elim0 i⟩
    simp [hempty]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hmax : max n 1 = n := max_eq_left hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hBpos : (0 : ℝ) < ((numBuckets n + 1 : ℕ) : ℝ) := by positivity
    set Bmat := matPosIndicator A
    set δc := recoverDeltaCount n δ
    set δs := recoverDeltaSamp n δ
    set δg := recoverDeltaCgt n δ
    set d := recoverCgtSparsity n δ
    have hd_pos : 0 < d := recoverCgtSparsity_pos n δ
    have hd_le : d ≤ n := recoverCgtSparsity_le hn δ
    have hδc0 : 0 < δc := by simp only [δc, recoverDeltaCount]; positivity
    have hδc1 : δc < 1 := by
      simp only [δc, recoverDeltaCount, hmax]
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hδs0 : 0 < δs := by simp only [δs, recoverDeltaSamp]; positivity
    have hδs1 : δs < 1 := by
      simp only [δs, recoverDeltaSamp]
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ ((numBuckets n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      linarith
    have hδg0 : 0 < δg := by simp only [δg, recoverDeltaCgt]; positivity
    have hδg1 : δg < 1 := by
      simp only [δg, recoverDeltaCgt, hmax]
      rw [div_lt_one (by positivity)]
      have h1 : (1 : ℝ) ≤ ((numBuckets n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    -- Rewrite via the seed distribution.
    have hrun : (recoverAlg n R S δ).run (masterQuery A) =
        (recoverSeedDist n δ).map fun ω => (recoverTree n δ R S ω).eval (masterQuery A) := by
      rw [RandQueryAlg.run_eq_map, recoverAlg, PMF.map_comp]
      rfl
    rw [hrun, PMF.toOuterMeasure_map_apply]
    -- Define the three failure events on `RecoverSeed n δ`.
    let Ecount : Set (RecoverSeed n δ) :=
      {ω | ω.countQs.length ≠ countingQueries n δc ∨
        ∃ i ∈ R, ¬ IsGoodScalarEstimate
          (countingListDecode n δc (ω.countQs.map (orQuery (maskedRow Bmat S i))))
          (hammingWeight (maskedRow Bmat S i) : ℝ)}
    let Esamp : Set (RecoverSeed n δ) :=
      {ω | ∃ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R ∧
        bucketScale b.1 / 8 ≤ (hammingWeight (maskedRow Bmat S i) : ℝ) ∧
        (hammingWeight (maskedRow Bmat S i) : ℝ) ≤ 2 * bucketScale b.1 ∧
        (restrictedWeight (maskedRow Bmat S i) (sampleSet (ω.draws b)) = 0 ∨
          recoverCgtSparsity n δ <
            restrictedWeight (maskedRow Bmat S i) (sampleSet (ω.draws b)))}
    let Ecgt : Set (RecoverSeed n δ) :=
      {ω | ∃ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R ∧
        hammingWeight (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i) ≤ d ∧
        compDecode (ω.cgtMats b)
          (cgtOutcome (ω.cgtMats b) (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i)) ≠
          maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i}
    have hsub : (fun ω => (recoverTree n δ R S ω).eval (masterQuery A)) ⁻¹'
          {T | ¬ IsValidRecoverOutput A R S T} ⊆ Ecount ∪ (Esamp ∪ Ecgt) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨hnc, hns, hng⟩ := hnot
      apply hω
      have hlen : ω.countQs.length = countingQueries n δc := by
        by_contra hne; exact hnc (Or.inl hne)
      have hgc : ∀ i ∈ R,
          IsGoodScalarEstimate
            (countingListDecode n δc (ω.countQs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ) := by
        intro i hi
        by_contra hbad
        exact hnc (Or.inr ⟨i, hi, hbad⟩)
      have hgs : ∀ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R →
          bucketScale b.1 / 8 ≤ (hammingWeight (maskedRow Bmat S i) : ℝ) →
          (hammingWeight (maskedRow Bmat S i) : ℝ) ≤ 2 * bucketScale b.1 →
          1 ≤ restrictedWeight (maskedRow Bmat S i) (sampleSet (ω.draws b)) ∧
          restrictedWeight (maskedRow Bmat S i) (sampleSet (ω.draws b)) ≤ d := by
        intro b i hi hlo hhi
        by_contra hbad
        apply hns
        refine ⟨b, i, hi, hlo, hhi, ?_⟩
        by_cases h0 : restrictedWeight (maskedRow Bmat S i) (sampleSet (ω.draws b)) = 0
        · exact Or.inl h0
        · right; omega
      have hgg : ∀ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R →
          hammingWeight (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i) ≤ d →
          compDecode (ω.cgtMats b)
            (cgtOutcome (ω.cgtMats b) (maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i)) =
            maskedRow Bmat (sampleSet (ω.draws b) ∩ S) i := by
        intro b i hi hle
        by_contra hbad
        exact hng ⟨b, i, hi, hle, hbad⟩
      exact recoverTree_valid_of_good hn A hA hdisj ω hlen hgc hgs hgg
    -- Marginal distributions of the three components of `recoverSeedDist`.
    let μCount := countingQueryList n δc
    let μDraws := PMF.pi fun b : Fin (numBuckets n + 1) =>
      PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)
    let μCgt := PMF.piFin fun _ : Fin (numBuckets n + 1) =>
      cgtMatrixDist n (recoverCgtTests n δ) d hd_pos
    have hseed_eq : recoverSeedDist n δ =
        μCount.bind fun c => μDraws.bind fun dr => μCgt.map fun cm => ⟨c, dr, cm⟩ := by
      simp [recoverSeedDist, hn, μCount, μDraws, μCgt, δc, d]
    have hmap_count : (recoverSeedDist n δ).map (fun ω => ω.countQs) = μCount := by
      rw [hseed_eq, PMF.map_bind]
      have h1 : ∀ c, ((μDraws.bind fun dr => μCgt.map fun cm =>
          (⟨c, dr, cm⟩ : RecoverSeed n δ)).map fun ω => ω.countQs) = PMF.pure c := by
        intro c
        rw [PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def, pmf_map_const, PMF.bind_const]
      simp_rw [h1]
      exact PMF.bind_pure μCount
    have hmap_draws : (recoverSeedDist n δ).map (fun ω => ω.draws) = μDraws := by
      rw [hseed_eq, PMF.map_bind]
      have h1 : ∀ c, ((μDraws.bind fun dr => μCgt.map fun cm =>
          (⟨c, dr, cm⟩ : RecoverSeed n δ)).map fun ω => ω.draws) = μDraws := by
        intro c
        rw [PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def, pmf_map_const]
        exact PMF.bind_pure μDraws
      simp_rw [h1]
      exact PMF.bind_const μCount μDraws
    -- Bound 1: Counting error ≤ δ / 3.
    have hErrCount : ((recoverSeedDist n δ).toOuterMeasure Ecount).toReal ≤ δ / 3 := by
      let Ecount' : Set (List (Fin n → Bool)) :=
        {qs | qs.length ≠ countingQueries n δc ∨
          ∃ i ∈ R, ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)}
      have hpre : Ecount = (fun ω : RecoverSeed n δ => ω.countQs) ⁻¹' Ecount' := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap_count]
      have hsub1 : Ecount' ⊆ {qs | qs.length ≠ countingQueries n δc} ∪
          ⋃ i ∈ R, {qs | ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)} := by
        rintro qs (h | ⟨i, hi, hb⟩)
        · exact Or.inl h
        · exact Or.inr (Set.mem_biUnion hi hb)
      have hzero_len : μCount.toOuterMeasure {qs | qs.length ≠ countingQueries n δc} = 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_eq_zero_iff.mpr fun qs => ?_
        by_cases hmem : qs ∈ μCount.support
        · have hlen := countingQueryList_length hmem
          simp [Set.indicator, hlen]
        · have hz : μCount qs = 0 := by simpa [PMF.mem_support_iff] using hmem
          simp [hz]
      have hle_u : μCount.toOuterMeasure Ecount' ≤
          ∑ i ∈ R, μCount.toOuterMeasure {qs | ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)} := by
        calc μCount.toOuterMeasure Ecount'
            ≤ μCount.toOuterMeasure ({qs | qs.length ≠ countingQueries n δc} ∪
                ⋃ i ∈ R, {qs | ¬ IsGoodScalarEstimate
                  (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
                  (hammingWeight (maskedRow Bmat S i) : ℝ)}) := μCount.toOuterMeasure.mono hsub1
          _ ≤ μCount.toOuterMeasure {qs | qs.length ≠ countingQueries n δc} +
                μCount.toOuterMeasure (⋃ i ∈ R, {qs | ¬ IsGoodScalarEstimate
                  (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
                  (hammingWeight (maskedRow Bmat S i) : ℝ)}) :=
              MeasureTheory.measure_union_le _ _
          _ ≤ 0 + ∑ i ∈ R, μCount.toOuterMeasure {qs | ¬ IsGoodScalarEstimate
                  (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
                  (hammingWeight (maskedRow Bmat S i) : ℝ)} := by
              rw [hzero_len]
              exact add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le _ _)
          _ = _ := zero_add _
      have hne : ∀ i ∈ R, μCount.toOuterMeasure {qs | ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)} ≠ ⊤ :=
        fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have htoReal : (μCount.toOuterMeasure Ecount').toReal ≤
          ∑ i ∈ R, (μCount.toOuterMeasure {qs | ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)}).toReal := by
        rw [← ENNReal.toReal_sum hne]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle_u
      have hterm : ∀ i ∈ R, (μCount.toOuterMeasure {qs | ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)}).toReal ≤ δc := by
        intro i _
        have hpre_i : {qs : List (Fin n → Bool) | ¬ IsGoodScalarEstimate
            (countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i))))
            (hammingWeight (maskedRow Bmat S i) : ℝ)} =
            (fun qs => countingListDecode n δc (qs.map (orQuery (maskedRow Bmat S i)))) ⁻¹'
              {b : ℝ | ¬ IsGoodScalarEstimate b (hammingWeight (maskedRow Bmat S i) : ℝ)} := rfl
        rw [hpre_i, ← PMF.toOuterMeasure_map_apply]
        exact (lem_counting_list n δc hδc0 hδc1).2 (maskedRow Bmat S i)
      have hRle : (R.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ R) (by simp)
      calc (μCount.toOuterMeasure Ecount').toReal
          ≤ ∑ _i ∈ R, δc := le_trans htoReal (Finset.sum_le_sum hterm)
        _ = (R.card : ℝ) * δc := by simp
        _ ≤ (n : ℝ) * δc := mul_le_mul_of_nonneg_right hRle hδc0.le
        _ = δ / 3 := by simp only [δc, recoverDeltaCount, hmax]; field_simp
    -- Bound 2: Sampling error ≤ δ / 3.
    have hErrSamp : ((recoverSeedDist n δ).toOuterMeasure Esamp).toReal ≤ δ / 3 := by
      let EsampB (b : Fin (numBuckets n + 1)) :
          Set (Fin (recoverSampleSize n δ b.1) → Fin n) :=
        {dr | ∃ i ∈ R,
          bucketScale b.1 / 8 ≤ (hammingWeight (maskedRow Bmat S i) : ℝ) ∧
          (hammingWeight (maskedRow Bmat S i) : ℝ) ≤ 2 * bucketScale b.1 ∧
          (restrictedWeight (maskedRow Bmat S i) (sampleSet dr) = 0 ∨
            d < restrictedWeight (maskedRow Bmat S i) (sampleSet dr))}
      have hpre : Esamp = (fun ω : RecoverSeed n δ => ω.draws) ⁻¹'
          (⋃ b : Fin (numBuckets n + 1), (fun drs => drs b) ⁻¹' EsampB b) := by
        ext ω
        simp only [Esamp, EsampB, Set.mem_preimage, Set.mem_iUnion]
        rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap_draws]
      have hle_u : μDraws.toOuterMeasure
            (⋃ b : Fin (numBuckets n + 1), (fun drs => drs b) ⁻¹' EsampB b) ≤
          ∑ b : Fin (numBuckets n + 1),
            (PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure
              (EsampB b) := by
        calc _ ≤ ∑ b : Fin (numBuckets n + 1),
                μDraws.toOuterMeasure ((fun drs => drs b) ⁻¹' EsampB b) := by
              simpa using MeasureTheory.measure_biUnion_finset_le
                (μ := μDraws.toOuterMeasure) Finset.univ
                (fun b : Fin (numBuckets n + 1) => (fun drs => drs b) ⁻¹' EsampB b)
          _ = _ := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
      have hne : ∀ b ∈ (Finset.univ : Finset (Fin (numBuckets n + 1))),
          (PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure
            (EsampB b) ≠ ⊤ :=
        fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have htoReal : (μDraws.toOuterMeasure
            (⋃ b : Fin (numBuckets n + 1), (fun drs => drs b) ⁻¹' EsampB b)).toReal ≤
          ∑ b : Fin (numBuckets n + 1),
            ((PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure
              (EsampB b)).toReal := by
        rw [← ENNReal.toReal_sum hne]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle_u
      have hterm : ∀ b : Fin (numBuckets n + 1),
          ((PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure
            (EsampB b)).toReal ≤ 2 * δs := by
        intro b
        let Rb : Finset (Fin n) := R.filter fun i =>
          bucketScale b.1 / 8 ≤ (hammingWeight (maskedRow Bmat S i) : ℝ) ∧
          (hammingWeight (maskedRow Bmat S i) : ℝ) ≤ 2 * bucketScale b.1
        by_cases hRb : Rb.Nonempty
        · obtain ⟨i₀, hi₀⟩ := hRb
          let xpad : Fin n → Fin n → Bool := fun i =>
            if i ∈ Rb then maskedRow Bmat S i else maskedRow Bmat S i₀
          have hxpad : ∀ i : Fin n,
              bucketScale b.1 / 8 ≤ (hammingWeight (xpad i) : ℝ) ∧
              (hammingWeight (xpad i) : ℝ) ≤ 2 * bucketScale b.1 := by
            intro i
            by_cases hi : i ∈ Rb
            · simp only [xpad, hi, ↓reduceIte]
              exact (Finset.mem_filter.mp hi).2
            · simp only [xpad, hi, ↓reduceIte]
              exact (Finset.mem_filter.mp hi₀).2
          have hδs_le_half : δs ≤ (n : ℝ) / 2 := by
            simp only [δs, recoverDeltaSamp]
            have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h2 : (1 : ℝ) ≤ ((numBuckets n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            have hdiv_le : δ / (6 * ((numBuckets n + 1 : ℕ) : ℝ)) ≤ 1 / 6 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            linarith
          have hlem := lem_sample_ceil xpad (bucketScale_pos b.1) hδs0 hδs_le_half hxpad
          have hmax_r : (max (n : ℝ) 1) = (n : ℝ) := max_eq_left (by exact_mod_cast hn)
          have hs_eq : recoverSampleSize n δ b.1 =
              Nat.ceil (8 * (n : ℝ) * Real.log ((n : ℝ) / δs) / bucketScale b.1) := by
            simp only [recoverSampleSize, hmax_r, δs]
          have hd_ge_floor : ∀ w : ℕ, w ≤ n → (w : ℝ) ≤ 64 * Real.log ((n : ℝ) / δs) → w ≤ d := by
            intro w hwn hwle
            have hwf : w ≤ Nat.floor (64 * Real.log ((n : ℝ) / δs)) :=
              Nat.le_floor hwle
            have hmax1 : w ≤ max 1 (Nat.floor (64 * Real.log ((max (n : ℝ) 1) / δs))) := by
              rw [hmax_r]
              exact le_trans hwf (le_max_right _ _)
            simp only [d, recoverCgtSparsity, hmax]
            exact le_min hwn hmax1
          -- Transport via `hs_eq` cleanly using `Equiv.arrowCongr`.
          set s0 := Nat.ceil (8 * (n : ℝ) * Real.log ((n : ℝ) / δs) / bucketScale b.1)
          have hsubB : ∀ (dr : Fin (recoverSampleSize n δ b.1) → Fin n), dr ∈ EsampB b →
              (∃ i : Fin n, restrictedWeight (xpad i) (sampleSet dr) = 0) ∨
              (∃ i : Fin n,
                64 * Real.log ((n : ℝ) / δs) < (restrictedWeight (xpad i) (sampleSet dr) : ℝ)) := by
            rintro dr ⟨i, hiR, hlo, hhi, h0 | hgt⟩
            · have hiRb : i ∈ Rb := Finset.mem_filter.mpr ⟨hiR, hlo, hhi⟩
              left
              exact ⟨i, by simp [xpad, hiRb, h0]⟩
            · have hiRb : i ∈ Rb := Finset.mem_filter.mpr ⟨hiR, hlo, hhi⟩
              right
              refine ⟨i, ?_⟩
              simp only [xpad, hiRb, ↓reduceIte]
              by_contra hle
              push Not at hle
              have hwle_n : restrictedWeight (maskedRow Bmat S i) (sampleSet dr) ≤ n := by
                rw [restrictedWeight_eq_card]
                exact le_trans (Finset.card_le_univ _) (by simp)
              have := hd_ge_floor _ hwle_n hle
              omega
          let eFin : (Fin (recoverSampleSize n δ b.1) → Fin n) ≃ (Fin s0 → Fin n) :=
            Equiv.arrowCongr (finCongr hs_eq) (Equiv.refl (Fin n))
          have hsample_eq : ∀ dr : Fin (recoverSampleSize n δ b.1) → Fin n,
              sampleSet (eFin dr) = sampleSet dr := by
            intro dr
            ext j
            simp only [mem_sampleSet_iff]
            constructor
            · rintro ⟨r, hr⟩
              exact ⟨(finCongr hs_eq).symm r, hr⟩
            · rintro ⟨r, hr⟩
              exact ⟨finCongr hs_eq r, by simpa [eFin] using hr⟩
          have hsub_map : EsampB b ⊆ eFin ⁻¹'
              ({dr : Fin s0 → Fin n | ∃ i : Fin n, restrictedWeight (xpad i) (sampleSet dr) = 0} ∪
              {dr : Fin s0 → Fin n | ∃ i : Fin n,
                64 * Real.log ((n : ℝ) / δs) <
                  (restrictedWeight (xpad i) (sampleSet dr) : ℝ)}) := by
            intro dr hdr
            change (∃ i, restrictedWeight (xpad i) (sampleSet (eFin dr)) = 0) ∨
              (∃ i, 64 * Real.log ((n : ℝ) / δs) <
                (restrictedWeight (xpad i) (sampleSet (eFin dr)) : ℝ))
            rw [hsample_eq dr]
            exact hsubB dr hdr
          have hmap_unif : (PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).map
              eFin = PMF.uniformOfFintype (Fin s0 → Fin n) := by
            ext f
            rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (eFin.symm f)]
            · simp [PMF.uniformOfFintype_apply, hs_eq]
            · intro g hg
              have hne : f ≠ eFin g := fun h => hg (by rw [h, Equiv.symm_apply_apply])
              simp [hne]
          set μU := PMF.uniformOfFintype (Fin s0 → Fin n)
          have h1 : (PMF.uniformOfFintype (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure
                (EsampB b) ≤
              μU.toOuterMeasure
                ({dr | ∃ i : Fin n, restrictedWeight (xpad i) (sampleSet dr) = 0} ∪
                {dr | ∃ i : Fin n,
                  64 * Real.log ((n : ℝ) / δs) <
                    (restrictedWeight (xpad i) (sampleSet dr) : ℝ)}) := by
            rw [← hmap_unif, PMF.toOuterMeasure_map_apply]
            exact (PMF.uniformOfFintype
              (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure.mono hsub_map
          have h2 := MeasureTheory.measure_union_le (μ := μU.toOuterMeasure)
            {dr | ∃ i : Fin n, restrictedWeight (xpad i) (sampleSet dr) = 0}
            {dr | ∃ i : Fin n,
              64 * Real.log ((n : ℝ) / δs) < (restrictedWeight (xpad i) (sampleSet dr) : ℝ)}
          have h3 : ((PMF.uniformOfFintype
              (Fin (recoverSampleSize n δ b.1) → Fin n)).toOuterMeasure (EsampB b)).toReal ≤
              (μU.toOuterMeasure
                {dr | ∃ i : Fin n, restrictedWeight (xpad i) (sampleSet dr) = 0}).toReal +
              (μU.toOuterMeasure {dr | ∃ i : Fin n,
                64 * Real.log ((n : ℝ) / δs) <
                  (restrictedWeight (xpad i) (sampleSet dr) : ℝ)}).toReal := by
            rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
            exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
                Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) (le_trans h1 h2)
          linarith [hlem.1, hlem.2]
        · have hempty : EsampB b = ∅ := by
            ext dr
            simp only [EsampB, Set.mem_empty_iff_false, iff_false]
            rintro ⟨i, hiR, hlo, hhi, _⟩
            exact hRb ⟨i, Finset.mem_filter.mpr ⟨hiR, hlo, hhi⟩⟩
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          linarith
      calc (μDraws.toOuterMeasure
            (⋃ b : Fin (numBuckets n + 1), (fun drs => drs b) ⁻¹' EsampB b)).toReal
          ≤ ∑ _b : Fin (numBuckets n + 1), 2 * δs :=
            le_trans htoReal (Finset.sum_le_sum fun b _ => hterm b)
        _ = ((numBuckets n + 1 : ℕ) : ℝ) * (2 * δs) := by simp
        _ = δ / 3 := by simp only [δs, recoverDeltaSamp]; field_simp; ring
    -- Bound 3: CGT error ≤ δ / 3 (conditioned on any fixed `draws`, by union bound over `(b, i)`).
    have hErrCgt : ((recoverSeedDist n δ).toOuterMeasure Ecgt).toReal ≤ δ / 3 := by
      have hcond : ∀ dr : (b : Fin (numBuckets n + 1)) → Fin (recoverSampleSize n δ b.1) → Fin n,
          (μCgt.toOuterMeasure {cm | ∃ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R ∧
            hammingWeight (maskedRow Bmat (sampleSet (dr b) ∩ S) i) ≤ d ∧
            compDecode (cm b)
              (cgtOutcome (cm b) (maskedRow Bmat (sampleSet (dr b) ∩ S) i)) ≠
              maskedRow Bmat (sampleSet (dr b) ∩ S) i}).toReal ≤ δ / 3 := by
        intro dr
        let Ebi (b : Fin (numBuckets n + 1)) (i : Fin n) :
            Set (Fin (numBuckets n + 1) → Matrix (Fin n) (Fin (recoverCgtTests n δ)) Bool) :=
          {cm | i ∈ R ∧ hammingWeight (maskedRow Bmat (sampleSet (dr b) ∩ S) i) ≤ d ∧
            compDecode (cm b)
              (cgtOutcome (cm b) (maskedRow Bmat (sampleSet (dr b) ∩ S) i)) ≠
              maskedRow Bmat (sampleSet (dr b) ∩ S) i}
        have hsubC : {cm | ∃ (b : Fin (numBuckets n + 1)) (i : Fin n), i ∈ R ∧
            hammingWeight (maskedRow Bmat (sampleSet (dr b) ∩ S) i) ≤ d ∧
            compDecode (cm b)
              (cgtOutcome (cm b) (maskedRow Bmat (sampleSet (dr b) ∩ S) i)) ≠
              maskedRow Bmat (sampleSet (dr b) ∩ S) i} =
            ⋃ b : Fin (numBuckets n + 1), ⋃ i : Fin n, Ebi b i := by
          ext cm; simp [Ebi]
        rw [hsubC]
        have hle_u : μCgt.toOuterMeasure
              (⋃ b : Fin (numBuckets n + 1), ⋃ i : Fin n, Ebi b i) ≤
            ∑ b : Fin (numBuckets n + 1), ∑ i : Fin n, μCgt.toOuterMeasure (Ebi b i) := by
          have h1 : μCgt.toOuterMeasure
                (⋃ b : Fin (numBuckets n + 1), ⋃ i : Fin n, Ebi b i) ≤
              ∑ b : Fin (numBuckets n + 1),
                μCgt.toOuterMeasure (⋃ i : Fin n, Ebi b i) := by
            simpa using MeasureTheory.measure_biUnion_finset_le
              (μ := μCgt.toOuterMeasure) Finset.univ
              (fun b : Fin (numBuckets n + 1) => ⋃ i : Fin n, Ebi b i)
          refine le_trans h1 (Finset.sum_le_sum fun b _ => ?_)
          simpa using MeasureTheory.measure_biUnion_finset_le
            (μ := μCgt.toOuterMeasure) Finset.univ (Ebi b)
        have hne_i : ∀ b : Fin (numBuckets n + 1), ∀ i ∈ (Finset.univ : Finset (Fin n)),
            μCgt.toOuterMeasure (Ebi b i) ≠ ⊤ :=
          fun _ _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
        have hne_b : ∀ b ∈ (Finset.univ : Finset (Fin (numBuckets n + 1))),
            (∑ i : Fin n, μCgt.toOuterMeasure (Ebi b i)) ≠ ⊤ :=
          fun b _ => ENNReal.sum_ne_top.mpr (hne_i b)
        have htoReal : (μCgt.toOuterMeasure
              (⋃ b : Fin (numBuckets n + 1), ⋃ i : Fin n, Ebi b i)).toReal ≤
            ∑ b : Fin (numBuckets n + 1), ∑ i : Fin n,
              (μCgt.toOuterMeasure (Ebi b i)).toReal := by
          have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_b) hle_u
          rw [ENNReal.toReal_sum hne_b] at h1
          refine le_trans h1 (Finset.sum_le_sum fun b _ => ?_)
          rw [ENNReal.toReal_sum (hne_i b)]
        have hterm : ∀ (b : Fin (numBuckets n + 1)) (i : Fin n),
            (μCgt.toOuterMeasure (Ebi b i)).toReal ≤ δg := by
          intro b i
          by_cases hcond_bi : i ∈ R ∧
              hammingWeight (maskedRow Bmat (sampleSet (dr b) ∩ S) i) ≤ d
          · have hpre_bi : Ebi b i = (fun cm => cm b) ⁻¹'
                {M | compDecode M (cgtOutcome M (maskedRow Bmat (sampleSet (dr b) ∩ S) i)) ≠
                  maskedRow Bmat (sampleSet (dr b) ∩ S) i} := by
              ext cm; simp [Ebi, hcond_bi.1, hcond_bi.2]
            rw [hpre_bi, ← PMF.toOuterMeasure_map_apply, PMF.piFin_map_eval]
            exact (thm_cgt hd_pos hd_le hδg0 hδg1).2 _ hcond_bi.2
          · have hempty : Ebi b i = ∅ := by
              ext cm
              simp only [Ebi, Set.mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2, _⟩
              exact hcond_bi ⟨h1, h2⟩
            rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
            exact hδg0.le
        calc (μCgt.toOuterMeasure
              (⋃ b : Fin (numBuckets n + 1), ⋃ i : Fin n, Ebi b i)).toReal
            ≤ ∑ _b : Fin (numBuckets n + 1), ∑ _i : Fin n, δg :=
              le_trans htoReal (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hterm b i)
          _ = ((numBuckets n + 1 : ℕ) : ℝ) * ((n : ℝ) * δg) := by simp
          _ = δ / 3 := by simp only [δg, recoverDeltaCgt, hmax]; field_simp
      -- Integrate the conditional bound over `μCount` and `μDraws`.
      have hEnn : (recoverSeedDist n δ).toOuterMeasure Ecgt ≤ ENNReal.ofReal (δ / 3) := by
        rw [hseed_eq, PMF.toOuterMeasure_bind_apply]
        calc ∑' c, μCount c * (μDraws.bind fun dr => μCgt.map fun cm =>
              (⟨c, dr, cm⟩ : RecoverSeed n δ)).toOuterMeasure Ecgt
            ≤ ∑' c, μCount c * ENNReal.ofReal (δ / 3) := by
              refine tsum_le_tsum fun c => mul_le_mul_right ?_ _
              rw [PMF.toOuterMeasure_bind_apply]
              calc ∑' dr, μDraws dr * (μCgt.map fun cm =>
                    (⟨c, dr, cm⟩ : RecoverSeed n δ)).toOuterMeasure Ecgt
                  ≤ ∑' dr, μDraws dr * ENNReal.ofReal (δ / 3) := by
                    refine tsum_le_tsum fun dr => mul_le_mul_right ?_ _
                    rw [PMF.toOuterMeasure_map_apply]
                    have hle := hcond dr
                    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
                    exact ENNReal.ofReal_le_ofReal hle
                _ = ENNReal.ofReal (δ / 3) := by
                    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ = ENNReal.ofReal (δ / 3) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEnn
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ δ / 3)] using hreal
    -- Combine the three union-bound contributions.
    have h1 := (recoverSeedDist n δ).toOuterMeasure.mono hsub
    have h2 : (recoverSeedDist n δ).toOuterMeasure (Ecount ∪ (Esamp ∪ Ecgt)) ≤
        (recoverSeedDist n δ).toOuterMeasure Ecount +
          ((recoverSeedDist n δ).toOuterMeasure Esamp +
            (recoverSeedDist n δ).toOuterMeasure Ecgt) :=
      le_trans (MeasureTheory.measure_union_le _ _)
        (add_le_add le_rfl (MeasureTheory.measure_union_le _ _))
    have htot_real : ((recoverSeedDist n δ).toOuterMeasure
          ((fun ω => (recoverTree n δ R S ω).eval (masterQuery A)) ⁻¹'
            {T | ¬ IsValidRecoverOutput A R S T})).toReal ≤ δ := by
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
            Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩⟩) (le_trans h1 h2)
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
              Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩),
          ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h3
      change ((recoverSeedDist n δ).toOuterMeasure
          ((fun ω => (recoverTree n δ R S ω).eval (masterQuery A)) ⁻¹'
            {T | ¬ IsValidRecoverOutput A R S T})).toReal ≤ _ at h3
      linarith
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal htot_real

/-! ### Explicit $O(\log^3 n)$ and $O(\log^4 n)$ query-complexity bounds -/

private theorem log_le_logb2 {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, le_div_iff₀ hlog2pos]
  nlinarith

private theorem logb2_le_self {n : ℕ} (hn : 2 ≤ n) : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 - (1 / 4 : ℝ)) ^ 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        calc (1 - (1 / 4 : ℝ)) ^ 2 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by norm_num)
                (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) 2
          _ = Real.exp (-(1 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith
      rw [Real.exp_neg] at h2
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      rw [le_inv_comm₀ (by norm_num) hpos] at h2
      norm_num at h2
      exact h2
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he
  have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by positivity)
    have h2 : Real.log (n : ℝ) = Real.log ((n : ℝ) / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf
    have h3 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        _ = 1 := Real.log_exp 1
    linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

private theorem recoverQueries_polylog_bound {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {K : ℝ} (hK1 : 1 ≤ K)
    (hlogδ : Real.log (1 / δ) ≤ K * Real.logb 2 (n : ℝ)) :
    (recoverQueries n δ : ℝ) ≤ 100000 * K ^ 2 * (Real.logb 2 (n : ℝ)) ^ 3 := by
  have hn1 : 1 ≤ n := le_trans (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hmax1 : max n 1 = n := max_eq_left hn1
  have hmax2 : max n 2 = n := max_eq_left hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2r
  have hlogn_le : Real.log (n : ℝ) ≤ L := log_le_logb2 (by linarith)
  have hL_le_n : L ≤ (n : ℝ) := logb2_le_self hn
  have hB_le : ((numBuckets n + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have hceil : (numBuckets n : ℝ) < L + 1 := by
      simpa [numBuckets, hmax1, L] using
        Nat.ceil_lt_add_one (by rw [hmax1]; linarith : 0 ≤ Real.logb 2 (max n 1 : ℕ))
    push_cast
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog18 : Real.log 18 ≤ 4 := by
    have h18 : (18 : ℝ) ≤ Real.exp 4 := by
      calc (18 : ℝ) ≤ (3 / 2 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp (1 / 2 : ℝ)) ^ 8 :=
            pow_le_pow_left₀ (by norm_num)
              (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 8
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 18 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h18
      _ = 4 := Real.log_exp 4
  -- 1. Bound `countingQueries n (recoverDeltaCount n δ)`
  have hδc0 : 0 < recoverDeltaCount n δ := by simp only [recoverDeltaCount]; positivity
  have hδc1 : recoverDeltaCount n δ < 1 := by
    simp only [recoverDeltaCount, hmax1]; rw [div_lt_one (by positivity)]; linarith
  have hlog_δc : Real.log (1 / recoverDeltaCount n δ) ≤ (K + 3) * L := by
    have hinv : 1 / recoverDeltaCount n δ = (1 / δ) * (3 * (n : ℝ)) := by
      simp only [recoverDeltaCount, hmax1]; field_simp
    rw [hinv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hnpos)]
    nlinarith
  have hQc_le : (countingQueries n (recoverDeltaCount n δ) : ℝ) ≤ 40000 * K * L ^ 2 := by
    have hc := (lem_counting_list n (recoverDeltaCount n δ) hδc0 hδc1).1
    simp only [hmax2] at hc
    have h1 : 4 * L + 13 ≤ 17 * L := by linarith
    have h2 : 200 * Real.log (1 / recoverDeltaCount n δ) + 1001 ≤ 1801 * K * L := by
      have : 1001 ≤ 1001 * K * L := by nlinarith
      nlinarith
    have hprod : (4 * L + 13) * (200 * Real.log (1 / recoverDeltaCount n δ) + 1001) ≤
        (17 * L) * (1801 * K * L) :=
      mul_le_mul h1 h2 (by have := Real.log_nonneg (show 1 ≤ 1 / recoverDeltaCount n δ by
        rw [one_le_div hδc0]; exact hδc1.le); linarith) (by positivity)
    have h1le : (1 : ℝ) ≤ K * L ^ 2 := by nlinarith
    have hring : (17 * L) * (1801 * K * L) = 30617 * K * L ^ 2 := by ring
    linarith [hc, hprod, hring, h1le]
  -- 2. Bound `recoverCgtSparsity n δ`
  have hδs0 : 0 < recoverDeltaSamp n δ := by simp only [recoverDeltaSamp]; positivity
  have hlog_ns : Real.log ((n : ℝ) / recoverDeltaSamp n δ) ≤ 7 * K * L := by
    have hle : (n : ℝ) / recoverDeltaSamp n δ ≤ (n : ℝ) * ((1 / δ) * (18 * (n : ℝ))) := by
      have heq : (n : ℝ) / recoverDeltaSamp n δ =
          (n : ℝ) * ((1 / δ) * (6 * ((numBuckets n + 1 : ℕ) : ℝ))) := by
        simp only [recoverDeltaSamp]; field_simp
      rw [heq]
      have h6 : 6 * ((numBuckets n + 1 : ℕ) : ℝ) ≤ 18 * (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h6 (by positivity)) hnpos.le
    calc Real.log ((n : ℝ) / recoverDeltaSamp n δ)
        ≤ Real.log ((n : ℝ) * ((1 / δ) * (18 * (n : ℝ)))) :=
            Real.log_le_log (by positivity) hle
      _ = Real.log (n : ℝ) + (Real.log (1 / δ) + (Real.log 18 + Real.log (n : ℝ))) := by
            rw [Real.log_mul (ne_of_gt hnpos) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (ne_of_gt hnpos)]
      _ ≤ 7 * K * L := by nlinarith
  have hd_le_bound : (recoverCgtSparsity n δ : ℝ) ≤ 449 * K * L := by
    have hmin : recoverCgtSparsity n δ ≤
        max 1 (Nat.floor (64 * Real.log ((max n 1 : ℝ) / recoverDeltaSamp n δ))) :=
      min_le_right _ _
    have hmin_r : (recoverCgtSparsity n δ : ℝ) ≤
        max (1 : ℝ) ((Nat.floor (64 * Real.log ((n : ℝ) / recoverDeltaSamp n δ)) : ℕ) : ℝ) := by
      have : (max n 1 : ℝ) = (n : ℝ) := by exact_mod_cast hmax1
      rw [← this]
      exact_mod_cast hmin
    have hfl : ((Nat.floor (64 * Real.log ((n : ℝ) / recoverDeltaSamp n δ)) : ℕ) : ℝ) ≤
        64 * Real.log ((n : ℝ) / recoverDeltaSamp n δ) := by
      have hnonneg : 0 ≤ 64 * Real.log ((n : ℝ) / recoverDeltaSamp n δ) := by
        have hgt1 : 1 ≤ (n : ℝ) / recoverDeltaSamp n δ := by
          rw [one_le_div hδs0]
          simp only [recoverDeltaSamp]
          have : δ / (6 * ((numBuckets n + 1 : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ ((numBuckets n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            linarith
          linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg hgt1)
      exact Nat.floor_le hnonneg
    have h1KL : (1 : ℝ) ≤ 449 * K * L := by nlinarith
    have hflKL : ((Nat.floor (64 * Real.log ((n : ℝ) / recoverDeltaSamp n δ)) : ℕ) : ℝ) ≤
        449 * K * L := by linarith [hfl, hlog_ns]
    exact le_trans hmin_r (max_le h1KL hflKL)
  -- 3. Bound `recoverCgtTests n δ`
  have hδg0 : 0 < recoverDeltaCgt n δ := by simp only [recoverDeltaCgt]; positivity
  have hδg1 : recoverDeltaCgt n δ < 1 := by
    simp only [recoverDeltaCgt, hmax1]; rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ ((numBuckets n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith
  have hlog_δg : Real.log (1 / recoverDeltaCgt n δ) ≤ 7 * K * L := by
    have hle : 1 / recoverDeltaCgt n δ ≤ (1 / δ) * (9 * ((n : ℝ) * (n : ℝ))) := by
      have heq : 1 / recoverDeltaCgt n δ =
          (1 / δ) * (3 * ((numBuckets n + 1 : ℕ) : ℝ) * (n : ℝ)) := by
        simp only [recoverDeltaCgt, hmax1]; field_simp
      rw [heq]
      have h3 : 3 * ((numBuckets n + 1 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by linarith
      have h3n : 3 * ((numBuckets n + 1 : ℕ) : ℝ) * (n : ℝ) ≤ 9 * ((n : ℝ) * (n : ℝ)) := by
        nlinarith
      exact mul_le_mul_of_nonneg_left h3n (by positivity)
    have hlog9 : Real.log 9 ≤ 4 := le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog18
    calc Real.log (1 / recoverDeltaCgt n δ)
        ≤ Real.log ((1 / δ) * (9 * ((n : ℝ) * (n : ℝ)))) :=
            Real.log_le_log (by positivity) hle
      _ = Real.log (1 / δ) + (Real.log 9 + (Real.log (n : ℝ) + Real.log (n : ℝ))) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity),
              Real.log_mul (ne_of_gt hnpos) (ne_of_gt hnpos)]
      _ ≤ 7 * K * L := by nlinarith
  have hkc_le : (recoverCgtTests n δ : ℝ) ≤ 15000 * K ^ 2 * L ^ 2 := by
    have hd_pos := recoverCgtSparsity_pos n δ
    have hd_le := recoverCgtSparsity_le (by omega : 0 < n) δ
    have hc := (thm_cgt hd_pos hd_le hδg0 hδg1).1
    have hsum : Real.log (n : ℝ) + Real.log (1 / recoverDeltaCgt n δ) ≤ 8 * K * L := by nlinarith
    have hmul : 4 * (recoverCgtSparsity n δ : ℝ) *
          (Real.log (n : ℝ) + Real.log (1 / recoverDeltaCgt n δ)) ≤
        4 * (449 * K * L) * (8 * K * L) := by
      have hnn : 0 ≤ Real.log (n : ℝ) + Real.log (1 / recoverDeltaCgt n δ) := by
        have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        have h2 : 0 ≤ Real.log (1 / recoverDeltaCgt n δ) :=
          Real.log_nonneg (by rw [one_le_div hδg0]; exact hδg1.le)
        linarith
      exact mul_le_mul (by linarith) hsum hnn (by positivity)
    have h1le : (1 : ℝ) ≤ K ^ 2 * L ^ 2 := by
      have hKL : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (K * L) * (K * L) := mul_le_mul hKL hKL zero_le_one (by positivity)
        _ = K ^ 2 * L ^ 2 := by ring
    have hring : 4 * (449 * K * L) * (8 * K * L) = 14368 * K ^ 2 * L ^ 2 := by ring
    change (cgtTests n (recoverCgtSparsity n δ) (recoverDeltaCgt n δ) : ℝ) ≤ _
    linarith [hc, hmul, hring, h1le]
  -- 4. Combine counting + CGT across all `numBuckets n + 1` buckets.
  have hQeq : (recoverQueries n δ : ℝ) =
      (countingQueries n (recoverDeltaCount n δ) : ℝ) +
        ((numBuckets n + 1 : ℕ) : ℝ) * (recoverCgtTests n δ : ℝ) := by
    simp only [recoverQueries, hn0, ↓reduceIte]
    push_cast
    rfl
  rw [hQeq]
  have hBmul : ((numBuckets n + 1 : ℕ) : ℝ) * (recoverCgtTests n δ : ℝ) ≤
      (3 * L) * (15000 * K ^ 2 * L ^ 2) :=
    mul_le_mul hB_le hkc_le (Nat.cast_nonneg _) (by positivity)
  have hKL2_le : K * L ^ 2 ≤ K ^ 2 * L ^ 3 := by
    have hKL : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
    calc K * L ^ 2 = (K * L ^ 2) * 1 := by ring
      _ ≤ (K * L ^ 2) * (K * L) := mul_le_mul_of_nonneg_left hKL (by positivity)
      _ = K ^ 2 * L ^ 3 := by ring
  have hring2 : (3 * L) * (15000 * K ^ 2 * L ^ 2) = 45000 * K ^ 2 * L ^ 3 := by ring
  linarith [hQc_le, hKL2_le, hBmul, hring2]

/-- **Lemma 3 (`lem:recover`, `main.tex:455-459`)**: For any $n \ge 2$ and any non-negative matrix
$A \in \mathbb{R}^{n \times n}$, $\mathsf{RecoverOneFromAll}[A](R, S, 1/n^2)$ on disjoint
$R, S \subseteq [n]$ can be implemented by `recoverAlg n R S (1 / n^2)` using at most
$O(\log^3 n)$ master-model $[A v]_{>0} \circ (1 - v)$ queries. -/
theorem lem_recover {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    (∀ R S : Finset (Fin n), (recoverAlg n R S (1 / (n : ℝ) ^ 2)).UsesAtMost
      (recoverQueries n (1 / (n : ℝ) ^ 2))) ∧
    ((recoverQueries n (1 / (n : ℝ) ^ 2) : ℝ) ≤ 400000 * (Real.logb 2 (n : ℝ)) ^ 3) ∧
    ImplementsRecover A (1 / (n : ℝ) ^ 2)
      (fun p => (recoverAlg n p.1 p.2 (1 / (n : ℝ) ^ 2)).run (masterQuery A)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ0 : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
  have hδ1 : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hlogδ : Real.log (1 / (1 / (n : ℝ) ^ 2)) ≤ 2 * Real.logb 2 (n : ℝ) := by
    rw [one_div_one_div, Real.log_pow]
    have := log_le_logb2 (show (1 : ℝ) ≤ (n : ℝ) by linarith)
    push_cast; linarith
  have hQ := recoverQueries_polylog_bound hn hδ0 hδ1 (K := 2) (by norm_num) hlogδ
  refine ⟨fun R S => recoverAlg_usesAtMost n R S _, ?_, recoverAlg_implements A hA hδ0 hδ1⟩
  linarith

/-! ### Composing a `QueryTree` with an i.i.d. seeded randomized subroutine -/

/-- Distribution over lists of `k` i.i.d. samples from `μ`. -/
private noncomputable def iidListPMF {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | k + 1 => μ.bind fun x => (iidListPMF μ k).map (x :: ·)

private theorem length_mem_iidListPMF {α : Type*} {μ : PMF α} {k : ℕ} {l : List α}
    (hl : l ∈ (iidListPMF μ k).support) :
    l.length = k := by
  induction k generalizing l with
  | zero =>
    simp only [iidListPMF, PMF.support_pure, Set.mem_singleton_iff] at hl
    simp [hl]
  | succ k ih =>
    simp only [iidListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hl
    obtain ⟨x, _, rest, hrest, rfl⟩ := hl
    simp [ih hrest]

private theorem mem_of_mem_iidListPMF {α : Type*} {μ : PMF α} {k : ℕ} {l : List α}
    (hl : l ∈ (iidListPMF μ k).support) :
    ∀ x ∈ l, x ∈ μ.support := by
  induction k generalizing l with
  | zero =>
    simp only [iidListPMF, PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl; simp
  | succ k ih =>
    simp only [iidListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hl
    obtain ⟨y, hy, rest, hrest, rfl⟩ := hl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hy
    · exact ih hrest x hmem

/-- Compile an outer `QueryTree` with a seeded inner subroutine, consuming one fresh seed per
outer query along every root-to-leaf path. -/
private def compileTreeWithSeeds {Q A Q' A' O Ω : Type*} (defaultOut : O)
    (sub : Q → Ω → QueryTree Q' A' A) :
    QueryTree Q A O → List Ω → QueryTree Q' A' O
  | .leaf out, _ => .leaf out
  | .branch _ _, [] => .leaf defaultOut
  | .branch q next, ω :: rest =>
      (sub q ω).bind fun a => compileTreeWithSeeds defaultOut sub (next a) rest

private theorem costLe_compileTreeWithSeeds {Q A Q' A' O Ω : Type*} {B₁ B₂ : ℕ}
    (defaultOut : O) (sub : Q → Ω → QueryTree Q' A' A) {seedDist : PMF Ω}
    (hsub : ∀ q, ∀ ω ∈ seedDist.support, (sub q ω).CostLe B₂)
    {t : QueryTree Q A O} (ht : t.CostLe B₁)
    {seeds : List Ω} (hlen : seeds.length = B₁) (hmem : ∀ ω ∈ seeds, ω ∈ seedDist.support) :
    (compileTreeWithSeeds defaultOut sub t seeds).CostLe (B₁ * B₂) := by
  induction t generalizing B₁ seeds with
  | leaf out => simp [compileTreeWithSeeds]
  | branch q next ih =>
    cases B₁ with
    | zero => exact False.elim (QueryTree.not_costLe_zero_branch q next ht)
    | succ m =>
      cases seeds with
      | nil => simp at hlen
      | cons ω rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hω : ω ∈ seedDist.support := hmem ω (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, x ∈ seedDist.support :=
          fun x hx => hmem x (List.mem_cons_of_mem ω hx)
        have hmul : (m + 1) * B₂ = B₂ + m * B₂ := by ring
        rw [hmul, compileTreeWithSeeds]
        have ht' := (QueryTree.costLe_branch_succ_iff m q next).mp ht
        exact QueryTree.costLe_bind (hsub q ω hω) fun a => ih a (ht' a) hlen hrest

private theorem eval_compileTreeWithSeeds_iidList {Q A Q' A' O Ω : Type*} {B : ℕ}
    (defaultOut : O) (sub : Q → Ω → QueryTree Q' A' A) (seedDist : PMF Ω)
    (oracle : Q' → A') (t : QueryTree Q A O) (hB : t.CostLe B) :
    ((iidListPMF seedDist B).map fun seeds =>
        (compileTreeWithSeeds defaultOut sub t seeds).eval oracle) =
      t.evalPMF (fun q => seedDist.map fun ω => (sub q ω).eval oracle) := by
  induction t generalizing B with
  | leaf out =>
    simp [compileTreeWithSeeds, QueryTree.eval_leaf, QueryTree.evalPMF_leaf, pmf_map_const]
  | branch q next ih =>
    cases B with
    | zero => exact False.elim (QueryTree.not_costLe_zero_branch q next hB)
    | succ m =>
      simp only [iidListPMF, QueryTree.evalPMF_branch]
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext ω
      rw [PMF.map_comp]
      have heq : (fun rest : List Ω =>
          (compileTreeWithSeeds defaultOut sub (.branch q next) (ω :: rest)).eval oracle) =
          fun rest : List Ω =>
            (compileTreeWithSeeds defaultOut sub (next ((sub q ω).eval oracle)) rest).eval
              oracle := by
        funext rest
        simp only [compileTreeWithSeeds, QueryTree.eval_bind]
      change ((iidListPMF seedDist m).map (fun rest =>
        (compileTreeWithSeeds defaultOut sub (.branch q next) (ω :: rest)).eval oracle)) = _
      rw [heq]
      have hB' := (QueryTree.costLe_branch_succ_iff m q next).mp hB
      exact ih ((sub q ω).eval oracle) (hB' ((sub q ω).eval oracle))

/-! ### Theorem 8 (`thm:con_master`) and Corollary 9 (`cor:mv`) -/

/-- Worst-case master-model query bound for Theorem 8 and Corollary 9. -/
noncomputable def masterConQueries (n : ℕ) : ℕ :=
  boruvkaRounds n * recoverQueries n (boruvkaDelta n)

/-- Randomized adaptive spanning-forest algorithm in the master model (Theorem 8):
compiles `findSpanningForestAlg n` (Algorithm 2) with `recoverAlg` (Algorithm 3). -/
noncomputable def masterSpanningForestAlg (n : ℕ) :
    RandQueryAlg (Fin n → Bool) (Fin n → Bool) (SimpleGraph (Fin n)) :=
  (findSpanningForestAlg n).bind fun t =>
    (iidListPMF (recoverSeedDist n (boruvkaDelta n)) (boruvkaRounds n)).map fun seeds =>
      compileTreeWithSeeds (⊥ : SimpleGraph (Fin n))
        (fun p ω => recoverTree n (boruvkaDelta n) p.1 p.2 ω) t seeds

theorem masterSpanningForestAlg_usesAtMost (n : ℕ) :
    (masterSpanningForestAlg n).UsesAtMost (masterConQueries n) := by
  rw [RandQueryAlg.usesAtMost_iff]
  intro qt hqt
  simp only [masterSpanningForestAlg, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hqt
  obtain ⟨t, ht, seeds, hseeds, rfl⟩ := hqt
  exact costLe_compileTreeWithSeeds ⊥ _
    (fun p ω hω => recoverTree_costLe p.1 p.2 hω)
    ((RandQueryAlg.usesAtMost_iff _ _).mp (thm_main n).1 t ht)
    (length_mem_iidListPMF hseeds)
    (mem_of_mem_iidListPMF hseeds)

theorem masterSpanningForestAlg_run_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (masterSpanningForestAlg n).run (masterQuery A) =
      (findSpanningForestAlg n).runPMF
        (fun p => (recoverAlg n p.1 p.2 (boruvkaDelta n)).run (masterQuery A)) := by
  rw [RandQueryAlg.run_eq_map, RandQueryAlg.runPMF_eq_bind, masterSpanningForestAlg, PMF.map_bind]
  ext F
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun t => ?_
  by_cases ht : t ∈ (findSpanningForestAlg n).support
  · congr 1
    rw [PMF.map_comp]
    have heq := eval_compileTreeWithSeeds_iidList (⊥ : SimpleGraph (Fin n))
      (fun p ω => recoverTree n (boruvkaDelta n) p.1 p.2 ω)
      (recoverSeedDist n (boruvkaDelta n)) (masterQuery A) t
      ((RandQueryAlg.usesAtMost_iff _ _).mp (thm_main n).1 t ht)
    have hrec_eq : (fun p : Finset (Fin n) × Finset (Fin n) =>
        (recoverSeedDist n (boruvkaDelta n)).map fun ω =>
          (recoverTree n (boruvkaDelta n) p.1 p.2 ω).eval (masterQuery A)) =
        fun p => (recoverAlg n p.1 p.2 (boruvkaDelta n)).run (masterQuery A) := by
      funext p
      rw [RandQueryAlg.run_eq_map, recoverAlg, PMF.map_comp]
      rfl
    rw [hrec_eq] at heq
    exact congrArg (fun μ => μ F) heq
  · have hz : findSpanningForestAlg n t = 0 := by simpa [PMF.mem_support_iff] using ht
    simp [hz]

theorem masterConQueries_bound {n : ℕ} (hn : 2 ≤ n) :
    (masterConQueries n : ℝ) ≤ 600000000 * (Real.logb 2 (n : ℝ)) ^ 4 := by
  have hn1 : 1 ≤ n := le_trans (by omega) hn
  have hmax1 : max n 1 = n := max_eq_left hn1
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2r
  have hL_le_n : L ≤ (n : ℝ) := logb2_le_self hn
  have hlogn_le : Real.log (n : ℝ) ≤ L := log_le_logb2 (by linarith)
  have hδ0 : 0 < boruvkaDelta n := boruvkaDelta_pos n
  have hδ1 : boruvkaDelta n < 1 := boruvkaDelta_lt_one n
  have hlog3300 : Real.log 3300 ≤ 12 := by
    have hle : (3300 : ℝ) ≤ Real.exp 12 := by
      calc (3300 : ℝ) ≤ 2 ^ 12 := by norm_num
        _ ≤ (Real.exp 1) ^ 12 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 3300 ≤ Real.log (Real.exp 12) := Real.log_le_log (by norm_num) hle
      _ = 12 := Real.log_exp 12
  have hlogδ : Real.log (1 / boruvkaDelta n) ≤ 13 * L := by
    have hinv : 1 / boruvkaDelta n = 300 * (L + 10) := by
      rw [boruvkaDelta_eq, one_div, inv_inv, hmax1]
    have hle : 300 * (L + 10) ≤ 3300 * (n : ℝ) := by linarith
    rw [hinv]
    calc Real.log (300 * (L + 10))
        ≤ Real.log (3300 * (n : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 3300 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 13 * L := by linarith
  have hrecQ := recoverQueries_polylog_bound hn hδ0 hδ1 (K := 13) (by norm_num) hlogδ
  have hrounds : (boruvkaRounds n : ℝ) ≤ 33 * L := by
    have hr := (thm_main n).2.1
    rw [hmax1] at hr
    linarith
  have hcast : (masterConQueries n : ℝ) =
      (boruvkaRounds n : ℝ) * (recoverQueries n (boruvkaDelta n) : ℝ) := by
    simp [masterConQueries]
  rw [hcast]
  calc (boruvkaRounds n : ℝ) * (recoverQueries n (boruvkaDelta n) : ℝ)
      ≤ (33 * L) * (100000 * 13 ^ 2 * L ^ 3) :=
        mul_le_mul hrounds hrecQ (Nat.cast_nonneg _) (by positivity)
    _ ≤ 600000000 * L ^ 4 := by
        have hL4 : 0 ≤ L ^ 4 := by positivity
        nlinarith

/-- **Theorem 8 (`thm:con_master`, `main.tex:520-528`)**: For any $n$-vertex weighted graph $G$
with adjacency matrix $A$, `masterSpanningForestAlg n` makes at most
`masterConQueries n` $= O(\log^4 n)$ master-model $[A v]_{>0} \circ (1 - v)$ queries and outputs
a spanning forest of $G$ with probability at least $49 / 50$ (in particular, at least $4 / 5$). -/
theorem thm_con_master (n : ℕ) :
    (masterSpanningForestAlg n).UsesAtMost (masterConQueries n) ∧
    (2 ≤ n → (masterConQueries n : ℝ) ≤ 600000000 * (Real.logb 2 (n : ℝ)) ^ 4) ∧
    ∀ G : WeightedGraph (Fin n),
      ((masterSpanningForestAlg n).run (masterQuery G.adjMatrix)).toOuterMeasure
          {F | ¬ G.IsSpanningForest F} ≤ ENNReal.ofReal (1 / 50 : ℝ) ∧
      (49 / 50 : ℝ) ≤
        (((masterSpanningForestAlg n).run (masterQuery G.adjMatrix)).toOuterMeasure
          {F | G.IsSpanningForest F}).toReal ∧
      (4 / 5 : ℝ) ≤
        (((masterSpanningForestAlg n).run (masterQuery G.adjMatrix)).toOuterMeasure
          {F | G.IsSpanningForest F}).toReal := by
  refine ⟨masterSpanningForestAlg_usesAtMost n, fun hn => masterConQueries_bound hn, fun G => ?_⟩
  have himp := recoverAlg_implements G.adjMatrix G.adjMatrix_nonneg
    (boruvkaDelta_pos n) (boruvkaDelta_lt_one n)
  rw [masterSpanningForestAlg_run_eq n G.adjMatrix]
  have herr := (thm_main n).2.2.2 G _ himp
  have hsucc := thm_main_success_prob n G _ himp
  exact ⟨herr, hsucc, by linarith⟩

/-- Matrix-vector multiplication spanning-forest algorithm (Corollary 9): simulates each
master-model query $[A v]_{>0} \circ (1 - v)$ using a single matrix-vector multiplication query
$v \mapsto A v$ (queried on the Boolean indicator vector `boolToReal v`). -/
noncomputable def mvSpanningForestAlg (n : ℕ) :
    RandQueryAlg (Fin n → ℝ) (Fin n → ℝ) (SimpleGraph (Fin n)) :=
  (masterSpanningForestAlg n).translate boolToReal
    (fun v ans => boolHadamard (posIndicator ans) (boolComplement v))

/-- **Corollary 9 (`cor:mv`, `main.tex:552-556`)**: For any $n$-vertex weighted graph $G$ with
adjacency matrix $A$, `mvSpanningForestAlg n` makes at most $O(\log^4 n)$ matrix-vector
multiplication queries $x \mapsto A x$ to $A$ and outputs a spanning forest of $G$ with
probability at least $49 / 50$. -/
theorem cor_mv (n : ℕ) :
    (mvSpanningForestAlg n).UsesAtMost (masterConQueries n) ∧
    (2 ≤ n → (masterConQueries n : ℝ) ≤ 600000000 * (Real.logb 2 (n : ℝ)) ^ 4) ∧
    ∀ G : WeightedGraph (Fin n),
      (49 / 50 : ℝ) ≤
        (((mvSpanningForestAlg n).run (fun x => G.adjMatrix.mulVec x)).toOuterMeasure
          {F | G.IsSpanningForest F}).toReal := by
  have hmaster := thm_con_master n
  refine ⟨RandQueryAlg.usesAtMost_translate _ _ hmaster.1, hmaster.2.1, fun G => ?_⟩
  have hrun : (mvSpanningForestAlg n).run (fun x => G.adjMatrix.mulVec x) =
      (masterSpanningForestAlg n).run (masterQuery G.adjMatrix) := by
    rw [mvSpanningForestAlg, RandQueryAlg.run_translate]
    congr 1
    funext q
    exact (masterQuery_apply G.adjMatrix q).symm
  rw [hrun]
  exact (hmaster.2.2 G).2.1

end Papers.arxiv_2109_02115

