module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Chiaradonna, Nicolas Lanchier,
   "Bidirectional bond percolation model for the spread of information in financial markets",
   arXiv:2109.04958 (v1), https://arxiv.org/abs/2109.04958. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.Moments.Variance

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Bidirectional Bond Percolation Model on Galton–Watson Trees

Formalizes the bidirectional bond percolation model on rooted Galton–Watson genealogical trees
from Chiaradonna and Lanchier (`arXiv:2109.04958v1`, Section 2 and Section 3), built directly on
the Ulam–Harris tree, Bernoulli product, and Mathlib variance carriers:

1. **Offspring variance bridge and joint configuration measure**:
   `offspringVar_eq_integral_sq_sub` and `offspringVar_eq_tsum` for Mathlib's canonical
   `ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ` ($\sigma^2$), the joint Ulam–Harris tree
   and bidirectional bond configuration space `BidirGWConfig`, and the product probability measure
   `bidirGWMeasure μ p q`.
2. **Directed open steps, bounded-radius truncation, and ancestral-downward decomposition**:
   directed open step predicates `BidirStep` and `TruncBidirStep`, reachability relations
   `BidirReachable` and `TruncBidirReachable`, upward open path predicate `UpwardOpen`, downward
   open path predicate `DownwardOpenFrom`, and the exact tree path characterizations
   `bidirReachable_iff_ancestor_down` and `truncBidirReachable_iff_ancestor_down`.
3. **Wet clusters and disjoint subtree partition**:
   the wet cluster `wetCluster`, bounded-radius finset `truncWetFinset` and size
   `truncClusterSize`, infinite cluster size `infClusterSize`, diameter threshold event
   `clusterDiamGe`, highest wet distance `highestWetDist`, disjoint subtree sizes `subtreeWetSize`
   and `subtreeDiffWetSize`, and the disjoint subtree partition identity `truncClusterSize_eq_sum`
   (see `Papers.arxiv_2109_04958.ClusterMeasurability` for monotone convergence, diameter-to-
   generation bounds, product measurability, and the Figure 1 sanity check).

## Main declarations

- `offspringVar_eq_integral_sq_sub`, `offspringVar_eq_tsum`: variance identities for
  `ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ` on $\mathbb{N}$.
- `BidirGWConfig`, `bidirGWMeasure`, `instIsProbabilityMeasureBidirGWMeasure`: joint Ulam–Harris
  offspring and bidirectional bond configuration space and product probability measure.
- `BidirStep`, `BidirReachable`, `TruncBidirStep`, `TruncBidirReachable`, `UpwardOpen`,
  `DownwardOpenFrom`, `bidirReachable_iff_ancestor_down`, `truncBidirReachable_iff_ancestor_down`:
  directed open paths and exact ancestral-downward normal form on trees.
- `wetCluster`, `truncWetFinset`, `truncClusterSize`, `infClusterSize`, `clusterDiamGe`,
  `highestWetDist`, `subtreeWetFinset`, `subtreeWetSize`, `subtreeDiffWetSize`,
  `truncClusterSize_eq_sum`: wet cluster observables and disjoint subtree decomposition.

## Source correspondence

- `percolation.tex` (`arXiv:2109.04958v1`):
  - Section 2 (lines 110–179): `offspringVar_eq_tsum`, `BidirGWConfig`, `bidirGWMeasure`,
    `BidirStep`, `BidirReachable`, `TruncBidirStep`, `TruncBidirReachable`, `wetCluster`,
    `truncClusterSize`, `infClusterSize`, `clusterDiamGe`.
  - Section 3 (`\eqref{eq:subtrees}`, lines 183–244) and Section 4 (`\eqref{eq:size}`, line 309):
    `highestWetDist`, `subtreeWetFinset`, `subtreeWetSize`, `subtreeDiffWetSize`,
    `truncClusterSize_eq_sum`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04958

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Offspring variance bridge -/

section OffspringVariance

/-- Computational identity $\sigma^2(\mu) = \int k^2\,\mathrm{d}\mu(k) - m(\mu)^2$ for Mathlib's
`ProbabilityTheory.variance` of `(k : ℝ)` under a probability measure on $\mathbb{N}$ with finite
second moment. -/
theorem offspringVar_eq_integral_sq_sub (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ =
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - (offspringMean μ) ^ 2 := by
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hint2
  rw [ProbabilityTheory.variance_eq_sub hmem, offspringMean_def]
  rfl

/-- Series expansion $\sigma^2(\mu) = \sum_{k=0}^\infty (k - m(\mu))^2\,\mu_{\mathbb{R}}(\{k\})$
for an integrable centered squared offspring variable on $\mathbb{N}$. -/
theorem offspringVar_eq_tsum (μ : Measure ℕ)
    (hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - offspringMean μ) ^ 2) μ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ =
      ∑' k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 * μ.real {k} := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop), ← offspringMean_def,
    integral_countable hint]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]

end OffspringVariance

/-! ### 2. Bidirectional Galton–Watson configuration space and product measure -/

section BidirConfigMeasure

/-- Joint configuration space `(List ℕ → ℕ) × (List ℕ → Bool) × (List ℕ → Bool)` consisting of:
- `c.1 : List ℕ → ℕ`, the Ulam–Harris offspring count configuration;
- `c.2.1 : List ℕ → Bool`, where `c.2.1 w` indicates openness of the downward edge
  `w.dropLast → w` (probability `p`);
- `c.2.2 : List ℕ → Bool`, where `c.2.2 w` indicates openness of the upward edge
  `w → w.dropLast` (probability `q`). -/
abbrev BidirGWConfig := (List ℕ → ℕ) × (List ℕ → Bool) × (List ℕ → Bool)

/-- Clamping a real parameter $p \in \mathbb{R}$ into the unit interval $[0, 1]$. -/
def clampUnit (p : ℝ) : unitInterval :=
  ⟨max 0 (min 1 p), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩⟩

/-- Product probability measure $\mathrm{GW}(\mu) \otimes \mathbb{P}_p \otimes \mathbb{P}_q$ on
`BidirGWConfig` with offspring distribution $\mu$ and clamped edge probabilities
$p, q \in [0, 1]$. -/
def bidirGWMeasure (μ : Measure ℕ) (p q : ℝ) : Measure BidirGWConfig :=
  (gwTreeMeasure μ).prod
    ((bernoulliHomMeasure (List ℕ) (clampUnit p)).prod
      (bernoulliHomMeasure (List ℕ) (clampUnit q)))

/-- Definitional unfolding of `bidirGWMeasure`. -/
theorem bidirGWMeasure_def (μ : Measure ℕ) (p q : ℝ) :
    bidirGWMeasure μ p q =
      (gwTreeMeasure μ).prod
        ((bernoulliHomMeasure (List ℕ) (clampUnit p)).prod
          (bernoulliHomMeasure (List ℕ) (clampUnit q))) := rfl

/-- When $\mu$ is a probability measure on $\mathbb{N}$, `bidirGWMeasure μ p q` is a
probability measure on `BidirGWConfig`. -/
instance instIsProbabilityMeasureBidirGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) : IsProbabilityMeasure (bidirGWMeasure μ p q) := by
  rw [bidirGWMeasure_def]; infer_instance

end BidirConfigMeasure

/-! ### 3. Directed open steps, bounded-radius truncation, and path normal form -/

section DirectedReachability

/-- Single directed open step $u \to v$ in `BidirGWConfig`: either a downward open parent-to-child
step $v = u \mathbin{++} [i]$ with $v \in \mathcal{T}(c.1)$ and `c.2.1 v = true`, or an upward open
child-to-parent step $u = v \mathbin{++} [i]$ with $u \in \mathcal{T}(c.1)$ and
`c.2.2 u = true`. -/
def BidirStep (c : BidirGWConfig) (u v : List ℕ) : Prop :=
  (∃ i : ℕ, v = u ++ [i] ∧ v ∈ ulamHarrisAliveSet c.1 ∧ c.2.1 v = true) ∨
    (∃ i : ℕ, u = v ++ [i] ∧ u ∈ ulamHarrisAliveSet c.1 ∧ c.2.2 u = true)

/-- Definitional unfolding of `BidirStep`. -/
theorem bidirStep_def (c : BidirGWConfig) (u v : List ℕ) :
    BidirStep c u v ↔
      (∃ i : ℕ, v = u ++ [i] ∧ v ∈ ulamHarrisAliveSet c.1 ∧ c.2.1 v = true) ∨
        (∃ i : ℕ, u = v ++ [i] ∧ u ∈ ulamHarrisAliveSet c.1 ∧ c.2.2 u = true) := Iff.rfl

/-- Directed open reachability $x \to y$ as the reflexive transitive closure of `BidirStep`. -/
def BidirReachable (c : BidirGWConfig) : List ℕ → List ℕ → Prop :=
  Relation.ReflTransGen (BidirStep c)

/-- Bounded-radius directed open step restricting `BidirStep` to words of length at most $R$. -/
def TruncBidirStep (c : BidirGWConfig) (R : ℕ) (u v : List ℕ) : Prop :=
  u.length ≤ R ∧ v.length ≤ R ∧ BidirStep c u v

/-- Bounded-radius directed open reachability within the closed ball of radius $R$. -/
def TruncBidirReachable (c : BidirGWConfig) (R : ℕ) : List ℕ → List ℕ → Prop :=
  Relation.ReflTransGen (TruncBidirStep c R)

/-- Upward open path predicate of length $k$ starting at $x$: for all $m < k$, the upward edge
leaving `x.take (x.length - m)` is open. -/
def UpwardOpen (c : BidirGWConfig) (x : List ℕ) (k : ℕ) : Prop :=
  ∀ m < k, c.2.2 (x.take (x.length - m)) = true

/-- Definitional unfolding of `UpwardOpen`. -/
theorem upwardOpen_iff (c : BidirGWConfig) (x : List ℕ) (k : ℕ) :
    UpwardOpen c x k ↔ ∀ m < k, c.2.2 (x.take (x.length - m)) = true := Iff.rfl

/-- Downward open path predicate from $u$ along relative child indices $w$: each step $i$ satisfies
$i < c.1(u)$ and `c.2.1 (u ++ [i]) = true`. -/
def DownwardOpenFrom (c : BidirGWConfig) (u : List ℕ) : List ℕ → Prop
  | [] => True
  | i :: w' => i < c.1 u ∧ c.2.1 (u ++ [i]) = true ∧ DownwardOpenFrom c (u ++ [i]) w'

@[simp, grind =]
theorem downwardOpenFrom_nil (c : BidirGWConfig) (u : List ℕ) :
    DownwardOpenFrom c u [] ↔ True := Iff.rfl

@[simp, grind =]
theorem downwardOpenFrom_cons (c : BidirGWConfig) (u : List ℕ) (i : ℕ) (w' : List ℕ) :
    DownwardOpenFrom c u (i :: w') ↔
      i < c.1 u ∧ c.2.1 (u ++ [i]) = true ∧ DownwardOpenFrom c (u ++ [i]) w' := Iff.rfl

/-- Concatenation decomposition for `DownwardOpenFrom`. -/
theorem downwardOpenFrom_append_iff (c : BidirGWConfig) (u w₁ w₂ : List ℕ) :
    DownwardOpenFrom c u (w₁ ++ w₂) ↔
      DownwardOpenFrom c u w₁ ∧ DownwardOpenFrom c (u ++ w₁) w₂ := by
  induction w₁ generalizing u with
  | nil => simp
  | cons i w₁' ih =>
    simp only [List.cons_append, downwardOpenFrom_cons, ih (u ++ [i]), List.append_assoc,
      List.nil_append, and_assoc]

private lemma downwardOpenFrom_of_prefix {c : BidirGWConfig} {u w₁ w₂ : List ℕ}
    (hp : w₁ <+: w₂) (hd : DownwardOpenFrom c u w₂) : DownwardOpenFrom c u w₁ := by
  rcases hp with ⟨r, rfl⟩
  exact ((downwardOpenFrom_append_iff c u w₁ r).mp hd).1

private lemma downwardOpenFrom_alive {c : BidirGWConfig} {u w : List ℕ}
    (hu : u ∈ ulamHarrisAliveSet c.1) (hd : DownwardOpenFrom c u w) :
    u ++ w ∈ ulamHarrisAliveSet c.1 := by
  induction w generalizing u with
  | nil => simpa using hu
  | cons i w' ih =>
    rcases hd with ⟨hi, _, hd'⟩
    have hui : u ++ [i] ∈ ulamHarrisAliveSet c.1 :=
      mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu, hi⟩
    simpa [List.append_assoc] using ih hui hd'

private lemma take_sub_eq_append_getD (x : List ℕ) {k : ℕ} (hk : k + 1 ≤ x.length) :
    x.take (x.length - k) =
      x.take (x.length - (k + 1)) ++ [x.getD (x.length - (k + 1)) 0] := by
  have hj : x.length - (k + 1) < x.length := by omega
  have hsucc : x.length - k = (x.length - (k + 1)) + 1 := by omega
  rw [hsucc, List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  rfl

/-- Monotonicity of bounded-radius bidirectional reachability in the truncation radius $R$. -/
theorem truncBidirReachable_mono_radius {c : BidirGWConfig} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂)
    {x y : List ℕ} (h : TruncBidirReachable c R₁ x y) : TruncBidirReachable c R₂ x y :=
  Relation.ReflTransGen.mono
    (fun (_ _ : List ℕ) (hs : TruncBidirStep c R₁ _ _) ↦ ⟨hs.1.trans hR, hs.2.1.trans hR, hs.2.2⟩)
    x y h

/-- Unbounded bidirectional reachability holds iff bounded-radius reachability holds for some
sufficiently large truncation radius $R$. -/
theorem bidirReachable_iff_exists_truncBidirReachable (c : BidirGWConfig) (x y : List ℕ) :
    BidirReachable c x y ↔ ∃ R : ℕ, TruncBidirReachable c R x y := by
  refine ⟨fun h ↦ ?_, fun ⟨R, h⟩ ↦
    Relation.ReflTransGen.mono (fun (_ _ : List ℕ) (hs : TruncBidirStep c R _ _) ↦ hs.2.2)
      x y h⟩
  induction h with
  | refl => exact ⟨x.length, Relation.ReflTransGen.refl⟩
  | @tail b z _ hstep ih =>
    rcases ih with ⟨R, hR⟩
    let R' := max (max R b.length) z.length
    have hR_le : R ≤ R' := (le_max_left R b.length).trans (le_max_left _ z.length)
    have hb_le : b.length ≤ R' := (le_max_right R b.length).trans (le_max_left _ z.length)
    have hz_le : z.length ≤ R' := le_max_right _ z.length
    exact ⟨R', (truncBidirReachable_mono_radius hR_le hR).tail ⟨hb_le, hz_le, hstep⟩⟩

private lemma truncBidirReachable_upward {c : BidirGWConfig} {R : ℕ} {x : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) (hxR : x.length ≤ R) {k : ℕ} (hk : k ≤ x.length)
    (hup : UpwardOpen c x k) : TruncBidirReachable c R x (x.take (x.length - k)) := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, List.take_length]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hup_k : UpwardOpen c x k := fun m hm ↦ hup m (Nat.lt_succ_of_lt hm)
    have hsplit := take_sub_eq_append_getD x hk
    have hu_alive : x.take (x.length - k) ∈ ulamHarrisAliveSet c.1 :=
      mem_ulamHarrisAliveSet_of_prefix (List.take_prefix _ x) hx
    have huR : (x.take (x.length - k)).length ≤ R :=
      ((List.length_take_le _ _).trans (Nat.sub_le _ _)).trans hxR
    have hvR : (x.take (x.length - (k + 1))).length ≤ R :=
      ((List.length_take_le _ _).trans (Nat.sub_le _ _)).trans hxR
    have hstep : TruncBidirStep c R (x.take (x.length - k)) (x.take (x.length - (k + 1))) :=
      ⟨huR, hvR, Or.inr ⟨x.getD (x.length - (k + 1)) 0,
        hsplit, hu_alive, hup k (Nat.lt_succ_self k)⟩⟩
    exact (ih (Nat.le_of_succ_le hk) hup_k).tail hstep

private lemma truncBidirReachable_downward {c : BidirGWConfig} {R : ℕ} {u w : List ℕ}
    (hu : u ∈ ulamHarrisAliveSet c.1) (hwR : (u ++ w).length ≤ R)
    (hd : DownwardOpenFrom c u w) : TruncBidirReachable c R u (u ++ w) := by
  induction w generalizing u with
  | nil =>
    rw [List.append_nil]
    exact Relation.ReflTransGen.refl
  | cons i w' ih =>
    rcases hd with ⟨hi, hopen, hd'⟩
    have hui : u ++ [i] ∈ ulamHarrisAliveSet c.1 :=
      mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu, hi⟩
    have huR : u.length ≤ R := le_trans (by simp) hwR
    have huiR : (u ++ [i]).length ≤ R := le_trans (by simp) hwR
    have hstep : TruncBidirStep c R u (u ++ [i]) := ⟨huR, huiR, Or.inl ⟨i, rfl, hui, hopen⟩⟩
    have hrest : TruncBidirReachable c R (u ++ [i]) ((u ++ [i]) ++ w') :=
      ih hui (by simpa [List.append_assoc] using hwR) hd'
    rw [← List.singleton_append, ← List.append_assoc]
    exact (Relation.ReflTransGen.single hstep).trans hrest

/-- Exact tree path characterization for bounded-radius reachability: from an alive vertex $x$
with $|x| \le R$, `TruncBidirReachable c R x y` holds iff $y$ is obtained by ascending $k \le |x|$
open upward edges to an ancestor $u = x.\mathrm{take}(|x| - k)$ and then descending via a
downward open path $w$ with $|u \mathbin{++} w| \le R$. -/
theorem truncBidirReachable_iff_ancestor_down {c : BidirGWConfig} {R : ℕ} {x y : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) (hxR : x.length ≤ R) :
    TruncBidirReachable c R x y ↔
      ∃ k ≤ x.length, UpwardOpen c x k ∧
        ∃ w, y = x.take (x.length - k) ++ w ∧ y.length ≤ R ∧
          DownwardOpenFrom c (x.take (x.length - k)) w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl =>
      exact ⟨0, Nat.zero_le _, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, [], by simp, hxR, trivial⟩
    | @tail b z _ hstep ih =>
      rcases ih with ⟨k, hk, hup, w, rfl, hbR, hd⟩
      rcases hstep with ⟨_, hzR, hstep'⟩
      rcases hstep' with ⟨i, rfl, hbi_alive, hopen⟩ | ⟨i, hb_eq, hb_alive, hopen⟩
      · have hbi_snoc := mem_ulamHarrisAliveSet_snoc_iff.mp hbi_alive
        refine ⟨k, hk, hup, w ++ [i], by simp [List.append_assoc], hzR, ?_⟩
        exact (downwardOpenFrom_append_iff c _ w [i]).mpr ⟨hd, hbi_snoc.2, hopen, trivial⟩
      · cases w using List.reverseRecOn with
        | nil =>
          rw [List.append_nil] at hb_eq hopen
          have hlen_pos : 1 ≤ (x.take (x.length - k)).length := by rw [hb_eq]; simp
          have hk1 : k + 1 ≤ x.length := by
            have := List.length_take_le (x.length - k) x; omega
          have hsplit := take_sub_eq_append_getD x hk1
          rw [hb_eq] at hsplit
          have hz_eq : z = x.take (x.length - (k + 1)) :=
            List.append_inj_left' hsplit (by simp)
          refine ⟨k + 1, hk1, fun m hm ↦ ?_, [], by simp [hz_eq], hzR, trivial⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hup m hlt
          · exact hopen
        | append_singleton w' j =>
          rw [← List.append_assoc] at hb_eq
          have hz_eq : z = x.take (x.length - k) ++ w' :=
            List.append_inj_left' hb_eq.symm (by simp)
          exact ⟨k, hk, hup, w', hz_eq, hzR,
            ((downwardOpenFrom_append_iff c _ w' [j]).mp hd).1⟩
  · rintro ⟨k, hk, hup, w, rfl, hwR, hd⟩
    have hu : x.take (x.length - k) ∈ ulamHarrisAliveSet c.1 :=
      mem_ulamHarrisAliveSet_of_prefix (List.take_prefix _ x) hx
    exact (truncBidirReachable_upward hx hxR hk hup).trans
      (truncBidirReachable_downward hu hwR hd)

/-- Exact tree path characterization for unbounded bidirectional reachability: from an alive
vertex $x$, `BidirReachable c x y` holds iff $y$ is obtained by ascending $k \le |x|$ open upward
edges and descending along a downward open word $w$. -/
theorem bidirReachable_iff_ancestor_down {c : BidirGWConfig} {x y : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) :
    BidirReachable c x y ↔
      ∃ k ≤ x.length, UpwardOpen c x k ∧
        ∃ w, y = x.take (x.length - k) ++ w ∧ DownwardOpenFrom c (x.take (x.length - k)) w := by
  rw [bidirReachable_iff_exists_truncBidirReachable]
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head (r := TruncBidirStep c R) hR with
      heq | ⟨_, hstep, _⟩
    · subst heq
      exact ⟨0, Nat.zero_le _, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, [], by simp, trivial⟩
    · rcases (truncBidirReachable_iff_ancestor_down hx hstep.1).mp hR with
        ⟨k, hk, hup, w, hy, _, hd⟩
      exact ⟨k, hk, hup, w, hy, hd⟩
  · rintro ⟨k, hk, hup, w, rfl, hd⟩
    let R := max x.length (x.take (x.length - k) ++ w).length
    exact ⟨R, (truncBidirReachable_iff_ancestor_down hx (le_max_left _ _)).mpr
      ⟨k, hk, hup, w, rfl, le_max_right _ _, hd⟩⟩

end DirectedReachability

/-! ### 4. Wet clusters, disjoint subtree partition, generation counts, and measurability -/

section WetClusterAndSubtrees

/-- The bidirectional percolation wet cluster $\mathcal{C}(x) = \{y : x \to y\}$ starting from
vertex $x$. -/
def wetCluster (c : BidirGWConfig) (x : List ℕ) : Set (List ℕ) :=
  {y | BidirReachable c x y}

/-- Definitional unfolding of `wetCluster`. -/
theorem wetCluster_def (c : BidirGWConfig) (x : List ℕ) :
    wetCluster c x = {y | BidirReachable c x y} := rfl

/-- Membership characterization for `wetCluster`. -/
@[simp, grind =]
theorem mem_wetCluster_iff {c : BidirGWConfig} {x y : List ℕ} :
    y ∈ wetCluster c x ↔ BidirReachable c x y := Iff.rfl

/-- Every vertex in the wet cluster of an alive vertex $x$ is alive in `ulamHarrisAliveSet`. -/
theorem mem_wetCluster_subset_alive {c : BidirGWConfig} {x : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) : wetCluster c x ⊆ ulamHarrisAliveSet c.1 := by
  intro y hy
  rcases (bidirReachable_iff_ancestor_down hx).mp hy with ⟨k, _, _, w, rfl, hd⟩
  exact downwardOpenFrom_alive (mem_ulamHarrisAliveSet_of_prefix (List.take_prefix _ x) hx) hd

private lemma bidirStep_false_of_not_alive {c : BidirGWConfig} {x : List ℕ}
    (hx : x ∉ ulamHarrisAliveSet c.1) (v : List ℕ) : ¬ BidirStep c x v := by
  rintro (⟨i, rfl, hvi, _⟩ | ⟨i, hxi, hxi_alive, _⟩)
  · exact hx (mem_ulamHarrisAliveSet_snoc_iff.mp hvi).1
  · exact hx hxi_alive

/-- When $x \notin \mathcal{T}(c.1)$, the wet cluster of $x$ is the singleton $\{x\}$. -/
theorem wetCluster_eq_singleton_of_not_alive {c : BidirGWConfig} {x : List ℕ}
    (hx : x ∉ ulamHarrisAliveSet c.1) : wetCluster c x = {x} := by
  ext y
  simp only [mem_wetCluster_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨v, hstep, _⟩
  · rfl
  · exact (bidirStep_false_of_not_alive hx v hstep).elim

/-- The finite set of wet vertices reachable from $x$ within the closed ball of radius $R$
around the root. -/
def truncWetFinset (c : BidirGWConfig) (R : ℕ) (x : List ℕ) : Finset (List ℕ) := by
  classical exact (ulamHarrisBallFinset c.1 R).filter (fun y ↦ TruncBidirReachable c R x y)

/-- Definitional unfolding of `truncWetFinset`. -/
theorem truncWetFinset_def (c : BidirGWConfig) (R : ℕ) (x : List ℕ) :
    truncWetFinset c R x =
      by classical
         exact (ulamHarrisBallFinset c.1 R).filter (fun y ↦ TruncBidirReachable c R x y) :=
  rfl

/-- Membership characterization for `truncWetFinset` when $x \in \mathcal{T}(c.1)$ and
$|x| \le R$. -/
theorem mem_truncWetFinset_iff {c : BidirGWConfig} {R : ℕ} {x y : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) (hxR : x.length ≤ R) :
    y ∈ truncWetFinset c R x ↔ TruncBidirReachable c R x y := by
  classical
  simp only [truncWetFinset, Finset.mem_filter, mem_ulamHarrisBallFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases (truncBidirReachable_iff_ancestor_down hx hxR).mp h with ⟨k, _, _, w, rfl, hyR, hd⟩
  have hy_alive : x.take (x.length - k) ++ w ∈ ulamHarrisAliveSet c.1 :=
    downwardOpenFrom_alive (mem_ulamHarrisAliveSet_of_prefix (List.take_prefix _ x) hx) hd
  exact ⟨hyR, hy_alive⟩

/-- Cardinality of the bounded-radius wet cluster `truncWetFinset c R x`. -/
def truncClusterSize (c : BidirGWConfig) (R : ℕ) (x : List ℕ) : ℕ :=
  (truncWetFinset c R x).card

/-- Definitional unfolding of `truncClusterSize`. -/
theorem truncClusterSize_def (c : BidirGWConfig) (R : ℕ) (x : List ℕ) :
    truncClusterSize c R x = (truncWetFinset c R x).card := rfl

/-- Extended cardinal size `encard` of the wet cluster $\mathcal{C}(x)$ on the infinite tree. -/
def infClusterSize (c : BidirGWConfig) (x : List ℕ) : ℝ≥0∞ :=
  (wetCluster c x).encard

/-- Definitional unfolding of `infClusterSize`. -/
theorem infClusterSize_def (c : BidirGWConfig) (x : List ℕ) :
    infClusterSize c x = (wetCluster c x).encard := rfl

/-- Event that the graph diameter of $\mathcal{C}(x)$ in `aliveTreeGraph c.1` is at least $m$. -/
def clusterDiamGe (c : BidirGWConfig) (x : List ℕ) (m : ℕ) : Prop :=
  ∃ y ∈ wetCluster c x, ∃ z ∈ wetCluster c x,
    ∃ (hy : y ∈ ulamHarrisAliveSet c.1) (hz : z ∈ ulamHarrisAliveSet c.1),
      m ≤ (aliveTreeGraph c.1).dist ⟨y, hy⟩ ⟨z, hz⟩

/-- Definitional unfolding of `clusterDiamGe`. -/
theorem clusterDiamGe_iff (c : BidirGWConfig) (x : List ℕ) (m : ℕ) :
    clusterDiamGe c x m ↔
      ∃ y ∈ wetCluster c x, ∃ z ∈ wetCluster c x,
        ∃ (hy : y ∈ ulamHarrisAliveSet c.1) (hz : z ∈ ulamHarrisAliveSet c.1),
          m ≤ (aliveTreeGraph c.1).dist ⟨y, hy⟩ ⟨z, hz⟩ := Iff.rfl

/-- The upward wet distance $D$ from $x$ toward the root: the largest $k \le |x|$ such that
`UpwardOpen c x k` holds. -/
def highestWetDist (c : BidirGWConfig) (x : List ℕ) : ℕ :=
  ((Finset.range (x.length + 1)).filter
    (fun k ↦ ∀ m ∈ Finset.range k, c.2.2 (x.take (x.length - m)) = true)).sup id

/-- Definitional unfolding of `highestWetDist`. -/
theorem highestWetDist_def (c : BidirGWConfig) (x : List ℕ) :
    highestWetDist c x =
      ((Finset.range (x.length + 1)).filter
        (fun k ↦ ∀ m ∈ Finset.range k, c.2.2 (x.take (x.length - m)) = true)).sup id := rfl

/-- Upper bound `highestWetDist c x ≤ x.length`. -/
theorem highestWetDist_le_length (c : BidirGWConfig) (x : List ℕ) :
    highestWetDist c x ≤ x.length := by
  refine Finset.sup_le fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, id_eq] at hk ⊢
  omega

private lemma sup_id_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.sup_insert, id_eq]
      rcases le_total a (t.sup id) with hle | hle
      · rw [max_eq_right hle]; exact Finset.mem_insert_of_mem (ih ht)
      · rw [max_eq_left hle]; exact Finset.mem_insert_self a t
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp

/-- `UpwardOpen c x (highestWetDist c x)` holds for every configuration $c$ and word $x$. -/
theorem upwardOpen_highestWetDist (c : BidirGWConfig) (x : List ℕ) :
    UpwardOpen c x (highestWetDist c x) := by
  let F := (Finset.range (x.length + 1)).filter
    (fun k ↦ ∀ m ∈ Finset.range k, c.2.2 (x.take (x.length - m)) = true)
  have hmem : highestWetDist c x ∈ F := sup_id_mem_of_nonempty ⟨0, by simp [F]⟩
  simp only [F, Finset.mem_filter, Finset.mem_range] at hmem
  intro m hm
  exact hmem.2 m hm

/-- Characterization `UpwardOpen c x k ↔ k ≤ highestWetDist c x` for $k \le |x|$. -/
theorem upwardOpen_iff_le_highestWetDist {c : BidirGWConfig} {x : List ℕ} {k : ℕ}
    (hk : k ≤ x.length) : UpwardOpen c x k ↔ k ≤ highestWetDist c x := by
  refine ⟨fun hup ↦ ?_, fun hle m hm ↦ upwardOpen_highestWetDist c x m (lt_of_lt_of_le hm hle)⟩
  have hmem : k ∈ (Finset.range (x.length + 1)).filter
      (fun j ↦ ∀ m ∈ Finset.range j, c.2.2 (x.take (x.length - m)) = true) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hk, fun m hm ↦ hup m hm⟩
  exact Finset.le_sup (f := id) hmem

/-- Relative downward open words of length at most $m$ starting from vertex $u$. -/
def subtreeWetFinset (c : BidirGWConfig) : ℕ → List ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, u =>
      insert [] ((Finset.range (c.1 u)).biUnion fun i ↦
        if c.2.1 (u ++ [i]) = true then
          (subtreeWetFinset c m (u ++ [i])).image (fun w ↦ i :: w)
        else ∅)

/-- Base equation `subtreeWetFinset c 0 u = {[]}`. -/
@[simp, grind =]
theorem subtreeWetFinset_zero (c : BidirGWConfig) (u : List ℕ) :
    subtreeWetFinset c 0 u = {[]} := rfl

/-- Step equation for `subtreeWetFinset c (m + 1) u`. -/
theorem subtreeWetFinset_succ (c : BidirGWConfig) (m : ℕ) (u : List ℕ) :
    subtreeWetFinset c (m + 1) u =
      insert [] ((Finset.range (c.1 u)).biUnion fun i ↦
        if c.2.1 (u ++ [i]) = true then
          (subtreeWetFinset c m (u ++ [i])).image (fun w ↦ i :: w)
        else ∅) := rfl

/-- Membership characterization
`w ∈ subtreeWetFinset c m u ↔ w.length ≤ m ∧ DownwardOpenFrom c u w`. -/
theorem mem_subtreeWetFinset_iff (c : BidirGWConfig) (m : ℕ) (u w : List ℕ) :
    w ∈ subtreeWetFinset c m u ↔ w.length ≤ m ∧ DownwardOpenFrom c u w := by
  induction m generalizing u w with
  | zero =>
    simp only [subtreeWetFinset, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ trivial⟩, fun h ↦ h.1⟩
  | succ m ih =>
    cases w with
    | nil => simp [subtreeWetFinset]
    | cons i w' =>
      simp only [subtreeWetFinset, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_range, List.length_cons, Nat.add_le_add_iff_right, downwardOpenFrom_cons]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hj, hmem⟩
        by_cases hopen : c.2.1 (u ++ [j]) = true
        · simp only [hopen, ↓reduceIte, Finset.mem_image, List.cons.injEq] at hmem
          rcases hmem with ⟨v, hv, rfl, rfl⟩
          rcases (ih (u ++ [j]) v).mp hv with ⟨hlen, hd⟩
          exact ⟨hlen, hj, hopen, hd⟩
        · simp [hopen] at hmem
      · rintro ⟨hlen, hi, hopen, hd⟩
        refine ⟨i, hi, ?_⟩
        simp only [hopen, ↓reduceIte, Finset.mem_image]
        exact ⟨w', (ih (u ++ [i]) w').mpr ⟨hlen, hd⟩, rfl⟩

/-- Number of wet vertices $S(u)$ in the downward subtree of depth $m$ rooted at $u$. -/
def subtreeWetSize (c : BidirGWConfig) (m : ℕ) (u : List ℕ) : ℕ :=
  (subtreeWetFinset c m u).card

/-- Definitional unfolding of `subtreeWetSize`. -/
theorem subtreeWetSize_def (c : BidirGWConfig) (m : ℕ) (u : List ℕ) :
    subtreeWetSize c m u = (subtreeWetFinset c m u).card := rfl

/-- Number of wet vertices $S(u \setminus u \mathbin{++} [\mathrm{avoidIdx}])$ in the downward
subtree of depth $m$ rooted at $u$, excluding the branch at child index `avoidIdx`. -/
def subtreeDiffWetSize (c : BidirGWConfig) (m : ℕ) (u : List ℕ) (avoidIdx : ℕ) : ℕ :=
  if m = 0 then 1
  else 1 + ∑ i ∈ (Finset.range (c.1 u)).erase avoidIdx,
    if c.2.1 (u ++ [i]) = true then subtreeWetSize c (m - 1) (u ++ [i]) else 0

/-- Base equation `subtreeDiffWetSize c 0 u avoidIdx = 1`. -/
@[simp, grind =]
theorem subtreeDiffWetSize_zero (c : BidirGWConfig) (u : List ℕ) (avoidIdx : ℕ) :
    subtreeDiffWetSize c 0 u avoidIdx = 1 := rfl

/-- Step equation `subtreeDiffWetSize c (m + 1) u avoidIdx`. -/
theorem subtreeDiffWetSize_succ (c : BidirGWConfig) (m : ℕ) (u : List ℕ) (avoidIdx : ℕ) :
    subtreeDiffWetSize c (m + 1) u avoidIdx =
      1 + ∑ i ∈ (Finset.range (c.1 u)).erase avoidIdx,
        if c.2.1 (u ++ [i]) = true then subtreeWetSize c m (u ++ [i]) else 0 := rfl

private def subtreeDiffWetFinset (c : BidirGWConfig) (m : ℕ) (u : List ℕ)
    (avoidIdx : ℕ) : Finset (List ℕ) :=
  if m = 0 then {[]}
  else insert [] (((Finset.range (c.1 u)).erase avoidIdx).biUnion fun i ↦
    if c.2.1 (u ++ [i]) = true then
      (subtreeWetFinset c (m - 1) (u ++ [i])).image (fun w ↦ i :: w)
    else ∅)

private lemma card_subtreeDiffWetFinset (c : BidirGWConfig) (m : ℕ) (u : List ℕ)
    (avoidIdx : ℕ) :
    (subtreeDiffWetFinset c m u avoidIdx).card = subtreeDiffWetSize c m u avoidIdx := by
  unfold subtreeDiffWetFinset subtreeDiffWetSize
  split_ifs with hm
  · simp
  · have hnotMem : ([] : List ℕ) ∉ ((Finset.range (c.1 u)).erase avoidIdx).biUnion fun i ↦
        if c.2.1 (u ++ [i]) = true then
          (subtreeWetFinset c (m - 1) (u ++ [i])).image (fun w ↦ i :: w)
        else ∅ := by
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range, not_exists, not_and]
      intro i _ hmem
      by_cases hopen : c.2.1 (u ++ [i]) = true <;> simp [hopen] at hmem
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_biUnion]
    · rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [Finset.card_image_of_injective _ List.cons_injective]; rfl
      · simp
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
      by_cases h1 : c.2.1 (u ++ [i]) = true <;> by_cases h2 : c.2.1 (u ++ [j]) = true
      · simp only [h1, h2, ↓reduceIte, Finset.mem_image] at hwi hwj
        rcases hwi with ⟨a, _, rfl⟩
        rcases hwj with ⟨b, _, heq⟩
        exact (List.cons.inj heq).1.symm
      · simp [h2] at hwj
      · simp [h1] at hwi
      · simp [h1] at hwi

private lemma mem_subtreeDiffWetFinset_iff (c : BidirGWConfig) (m : ℕ) (u : List ℕ)
    (avoidIdx : ℕ) (w : List ℕ) :
    w ∈ subtreeDiffWetFinset c m u avoidIdx ↔
      w.length ≤ m ∧ DownwardOpenFrom c u w ∧ w.head? ≠ some avoidIdx := by
  unfold subtreeDiffWetFinset
  split_ifs with hm
  · subst hm
    simp only [Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ trivial, h ▸ by simp⟩, fun h ↦ h.1⟩
  · cases w with
    | nil => simp
    | cons i w' =>
      simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_range, List.length_cons, downwardOpenFrom_cons, List.head?_cons, ne_eq,
        Option.some.injEq]
      have hlen_iff : w'.length + 1 ≤ m ↔ w'.length ≤ m - 1 := by omega
      rw [hlen_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, ⟨hne, hj⟩, hmem⟩
        by_cases hopen : c.2.1 (u ++ [j]) = true
        · simp only [hopen, ↓reduceIte, Finset.mem_image, List.cons.injEq] at hmem
          rcases hmem with ⟨v, hv, rfl, rfl⟩
          rcases (mem_subtreeWetFinset_iff c (m - 1) (u ++ [j]) v).mp hv with ⟨hlen, hd⟩
          exact ⟨hlen, ⟨hj, hopen, hd⟩, hne⟩
        · simp [hopen] at hmem
      · rintro ⟨hlen, ⟨hi, hopen, hd⟩, hne⟩
        refine ⟨i, ⟨hne, hi⟩, ?_⟩
        simp only [hopen, ↓reduceIte, Finset.mem_image]
        exact ⟨w', (mem_subtreeWetFinset_iff c (m - 1) (u ++ [i]) w').mpr ⟨hlen, hd⟩, rfl⟩

private def branchRootFinset (c : BidirGWConfig) (R : ℕ) (x : List ℕ) : Finset (List ℕ) :=
  (subtreeWetFinset c (R - x.length) x).image (fun w ↦ x ++ w)

private def branchAncestorFinset (c : BidirGWConfig) (R : ℕ) (x : List ℕ) (i : ℕ) :
    Finset (List ℕ) :=
  (subtreeDiffWetFinset c (R - (x.length - i)) (x.take (x.length - i))
    (x.getD (x.length - i) 0)).image (fun w ↦ x.take (x.length - i) ++ w)

private lemma mem_branchRootFinset_iff {c : BidirGWConfig} {R : ℕ} {x y : List ℕ}
    (hxR : x.length ≤ R) :
    y ∈ branchRootFinset c R x ↔ ∃ w, y = x ++ w ∧ y.length ≤ R ∧ DownwardOpenFrom c x w := by
  simp only [branchRootFinset, Finset.mem_image, mem_subtreeWetFinset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hlen, hd⟩, rfl⟩
    exact ⟨w, rfl, by simp; omega, hd⟩
  · rintro ⟨w, rfl, hyR, hd⟩
    simp only [List.length_append] at hyR
    exact ⟨w, ⟨by omega, hd⟩, rfl⟩

private lemma mem_branchAncestorFinset_iff {c : BidirGWConfig} {R : ℕ} {x y : List ℕ} {i : ℕ}
    (hiR : x.length - i ≤ R) :
    y ∈ branchAncestorFinset c R x i ↔
      ∃ w, y = x.take (x.length - i) ++ w ∧ y.length ≤ R ∧
        DownwardOpenFrom c (x.take (x.length - i)) w ∧
        w.head? ≠ some (x.getD (x.length - i) 0) := by
  have htake_len : (x.take (x.length - i)).length = x.length - i :=
    List.length_take_of_le (Nat.sub_le x.length i)
  simp only [branchAncestorFinset, Finset.mem_image, mem_subtreeDiffWetFinset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hlen, hd, hhead⟩, rfl⟩
    exact ⟨w, rfl, by rw [List.length_append, htake_len]; omega, hd, hhead⟩
  · rintro ⟨w, rfl, hyR, hd, hhead⟩
    rw [List.length_append, htake_len] at hyR
    exact ⟨w, ⟨by omega, hd, hhead⟩, rfl⟩

private lemma disjoint_branchRoot_branchAncestor {c : BidirGWConfig} {R : ℕ} {x : List ℕ}
    (hxR : x.length ≤ R) {i : ℕ} (hi1 : 1 ≤ i) (hix : i ≤ x.length) :
    Disjoint (branchRootFinset c R x) (branchAncestorFinset c R x i) := by
  refine Finset.disjoint_left.mpr fun y hy₀ hyi ↦ ?_
  rcases (mem_branchRootFinset_iff hxR).mp hy₀ with ⟨w₀, rfl, _, _⟩
  rcases (mem_branchAncestorFinset_iff (by omega)).mp hyi with ⟨w, heq, _, _, hhead⟩
  have hsplit := take_sub_eq_append_getD x (k := i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hsplit
  have hpref : x.take (x.length - i) ++ [x.getD (x.length - i) 0] <+: x := by
    rw [← hsplit]; exact List.take_prefix _ x
  rcases hpref with ⟨r, hr⟩
  have heq' : x.take (x.length - i) ++ ([x.getD (x.length - i) 0] ++ (r ++ w₀)) =
      x.take (x.length - i) ++ w := by
    rw [← List.append_assoc, ← List.append_assoc, hr, heq]
  have hw_eq := List.append_cancel_left heq'
  rw [← hw_eq] at hhead
  simp at hhead

private lemma disjoint_branchAncestor_of_lt {c : BidirGWConfig} {R : ℕ} {x : List ℕ}
    (hxR : x.length ≤ R) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjx : j ≤ x.length) :
    Disjoint (branchAncestorFinset c R x i) (branchAncestorFinset c R x j) := by
  refine Finset.disjoint_left.mpr fun y hyi hyj ↦ ?_
  rcases (mem_branchAncestorFinset_iff (by omega)).mp hyi with ⟨wi, heqi, _, _, _⟩
  rcases (mem_branchAncestorFinset_iff (by omega)).mp hyj with ⟨wj, heqj, _, _, hheadj⟩
  have hsub_pref : x.take (x.length - (j - 1)) <+: x.take (x.length - i) := by
    have htake : (x.take (x.length - i)).take (x.length - (j - 1)) =
        x.take (x.length - (j - 1)) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← htake]
    exact List.take_prefix _ _
  have hsplit_j := take_sub_eq_append_getD x (k := j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hsplit_j
  rw [hsplit_j] at hsub_pref
  rcases hsub_pref with ⟨r, hr⟩
  have heq' : x.take (x.length - j) ++ ([x.getD (x.length - j) 0] ++ (r ++ wi)) =
      x.take (x.length - j) ++ wj := by
    rw [← List.append_assoc, ← List.append_assoc, hr, ← heqi, heqj]
  have hwj_eq := List.append_cancel_left heq'
  rw [← hwj_eq] at hheadj
  simp at hheadj

/-- **Disjoint subtree partition of the wet cluster**: for $x \in \mathcal{T}(c.1)$ with
$|x| \le R$, the truncated wet cluster cardinality decomposes into the downward subtree at $x$
plus the $D = \mathrm{highestWetDist}\;c\;x$ disjoint downward subtrees rooted along the
ancestral path from $x$ toward the root. -/
theorem truncClusterSize_eq_sum {c : BidirGWConfig} {R : ℕ} {x : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) (hxR : x.length ≤ R) :
    truncClusterSize c R x =
      subtreeWetSize c (R - x.length) x +
        ∑ i ∈ Finset.Icc 1 (highestWetDist c x),
          subtreeDiffWetSize c (R - (x.length - i)) (x.take (x.length - i))
            (x.getD (x.length - i) 0) := by
  let D := highestWetDist c x
  have hD : D ≤ x.length := highestWetDist_le_length c x
  have hunion : truncWetFinset c R x =
      branchRootFinset c R x ∪ (Finset.Icc 1 D).biUnion (branchAncestorFinset c R x) := by
    ext y
    rw [mem_truncWetFinset_iff hx hxR, truncBidirReachable_iff_ancestor_down hx hxR,
      Finset.mem_union, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hup, w, hy, hyR, hd⟩
      have hkD : k ≤ D := (upwardOpen_iff_le_highestWetDist hk).mp hup
      induction k generalizing w with
      | zero =>
        left
        rw [Nat.sub_zero, List.take_length] at hy hd
        exact (mem_branchRootFinset_iff hxR).mpr ⟨w, hy, hyR, hd⟩
      | succ k ih =>
        by_cases hhead : w.head? = some (x.getD (x.length - (k + 1)) 0)
        · cases w with
          | nil => simp at hhead
          | cons a w' =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            have hsplit := take_sub_eq_append_getD x hk
            have hy' : y = x.take (x.length - k) ++ w' := by
              rw [hsplit, List.append_assoc, List.singleton_append]
              exact hy
            have hd' : DownwardOpenFrom c (x.take (x.length - k)) w' := by
              rw [hsplit]
              exact ((downwardOpenFrom_cons c _ _ _).mp hd).2.2
            exact ih (Nat.le_of_succ_le hk) (fun m hm ↦ hup m (Nat.lt_succ_of_lt hm))
              w' hy' hd' (Nat.le_of_succ_le hkD)
        · right
          have hi : k + 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hkD⟩
          exact ⟨k + 1, hi, (mem_branchAncestorFinset_iff (by omega)).mpr ⟨w, hy, hyR, hd, hhead⟩⟩
    · rintro (hy₀ | ⟨i, hi, hyi⟩)
      · rcases (mem_branchRootFinset_iff hxR).mp hy₀ with ⟨w, hy, hyR, hd⟩
        refine ⟨0, Nat.zero_le _, (upwardOpen_iff_le_highestWetDist (Nat.zero_le _)).mpr
          (Nat.zero_le _), w, ?_, hyR, ?_⟩
        · simpa using hy
        · simpa using hd
      · simp only [Finset.mem_Icc] at hi
        have hix : i ≤ x.length := hi.2.trans hD
        rcases (mem_branchAncestorFinset_iff (by omega)).mp hyi with ⟨w, hy, hyR, hd, _⟩
        exact ⟨i, hix, (upwardOpen_iff_le_highestWetDist hix).mpr hi.2, w, hy, hyR, hd⟩
  have hdisj₀ : Disjoint (branchRootFinset c R x)
      ((Finset.Icc 1 D).biUnion (branchAncestorFinset c R x)) :=
    (Finset.disjoint_biUnion_right _ _ _).mpr fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      exact disjoint_branchRoot_branchAncestor hxR hi.1 (hi.2.trans hD)
  have hdisj_bi : ∀ i ∈ Finset.Icc 1 D, ∀ j ∈ Finset.Icc 1 D, i ≠ j →
      Disjoint (branchAncestorFinset c R x i) (branchAncestorFinset c R x j) := by
    intro i hi j hj hij
    simp only [Finset.mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_branchAncestor_of_lt hxR hi.1 hlt (hj.2.trans hD)
    · exact (disjoint_branchAncestor_of_lt hxR hj.1 hgt (hi.2.trans hD)).symm
  rw [truncClusterSize, hunion, Finset.card_union_of_disjoint hdisj₀,
    Finset.card_biUnion hdisj_bi, branchRootFinset,
    Finset.card_image_of_injective _ (List.append_right_injective x)]
  refine congrArg (subtreeWetSize c (R - x.length) x + ·)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (Finset.card_image_of_injective _ (List.append_right_injective _)).trans
    (card_subtreeDiffWetFinset _ _ _ _)

end WetClusterAndSubtrees

end Papers.arxiv_2109_04958
