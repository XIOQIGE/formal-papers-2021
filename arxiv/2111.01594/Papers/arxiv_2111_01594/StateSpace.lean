module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.Combination

/-!
# Binary State Representation and Product-Simplex Hull

Formalization of the binary indicator state representation $\mathbf{X}^{(n)} \in \mathcal{X}^{(n)}$
and its product-simplex hull $\mathrm{conv}(\mathcal{X}^{(n)}) \subset
[0, 1]^{n \times |\mathcal{S}|}$ from Section 3.2 and
Section 4.1 of Allmeier and Gast (`arXiv:2111.01594v1`).

## Main declarations

* `Papers.arxiv_2111_01594.basisVec`, `Papers.arxiv_2111_01594.binaryState`,
  `Papers.arxiv_2111_01594.updateTuple`, `Papers.arxiv_2111_01594.channelDisp`:
  standard basis vectors $\mathbf{e}_{(k,s)}^{(n)}$, binary indicator configuration vectors,
  $d$-tuple state updates, and transition displacement vectors.
* `Papers.arxiv_2111_01594.attainableStates`, `Papers.arxiv_2111_01594.simplexHull`:
  attainable binary states $\mathcal{X}^{(n)}$ and compact convex product-simplex domain.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_01594

open Set
open scoped BigOperators Topology

variable {n : ℕ} {S : Type*}

/-- Standard basis indicator vector $\mathbf{e}^{(n)}_{(k, s)} \in
\mathbb{R}^{n \times |\mathcal{S}|}$ whose $(k, s)$ entry is $1$ and all other entries are $0$
(Section 3.2). -/
def basisVec [DecidableEq S] (k : Fin n) (s : S) : Fin n × S → ℝ :=
  Pi.single (k, s) 1

/-- Definitional expansion of `basisVec`. -/
theorem basisVec_def [DecidableEq S] (k : Fin n) (s : S) :
    basisVec k s = Pi.single (k, s) (1 : ℝ) := rfl

@[simp, grind =] theorem basisVec_apply [DecidableEq S] (k : Fin n) (s : S) (p : Fin n × S) :
    basisVec k s p = if p = (k, s) then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

/-- For any difference of basis vectors on the same object $k_1$, the sum over states
$s \in \mathcal{S}$ vanishes. -/
theorem sum_basisVec_sub_state [Fintype S] [DecidableEq S] (k₁ k : Fin n) (s₁ s₁' : S) :
    ∑ s : S, (basisVec k₁ s₁' (k, s) - basisVec k₁ s₁ (k, s)) = 0 := by
  rw [Finset.sum_sub_distrib]
  by_cases hk : k = k₁
  · subst hk; simp [Prod.ext_iff]
  · simp [Prod.ext_iff, hk]

/-- Binary indicator state representation $X^{(n)}_{(k, s)} = \mathbf{1}_{\{S^{(n)}_k = s\}}$
associated with an object configuration $\mathrm{cfg} \in \mathcal{S}^n$ (Section 3.2). -/
def binaryState [DecidableEq S] (cfg : Fin n → S) : Fin n × S → ℝ :=
  fun p ↦ if cfg p.1 = p.2 then 1 else 0

/-- Definitional expansion of `binaryState`. -/
theorem binaryState_def [DecidableEq S] (cfg : Fin n → S) :
    binaryState cfg = fun p : Fin n × S ↦ if cfg p.1 = p.2 then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem binaryState_apply [DecidableEq S] (cfg : Fin n → S) (p : Fin n × S) :
    binaryState cfg p = if cfg p.1 = p.2 then 1 else 0 := rfl

/-- Coordinatewise nonnegativity $0 \le X^{(n)}_{(k, s)}$. -/
theorem binaryState_nonneg [DecidableEq S] (cfg : Fin n → S) (p : Fin n × S) :
    0 ≤ binaryState cfg p := by
  rw [binaryState_apply]; split_ifs <;> norm_num

/-- Coordinatewise upper bound $X^{(n)}_{(k, s)} \le 1$. -/
theorem binaryState_le_one [DecidableEq S] (cfg : Fin n → S) (p : Fin n × S) :
    binaryState cfg p ≤ 1 := by
  rw [binaryState_apply]; split_ifs <;> norm_num

/-- For any configuration `cfg`, the binary state indicators over `s : S` sum to `1`. -/
theorem sum_binaryState_state [Fintype S] [DecidableEq S] (cfg : Fin n → S) (k : Fin n) :
    ∑ s : S, binaryState cfg (k, s) = 1 := by
  simp

/-- The binary representation map $\mathrm{cfg} \mapsto \mathbf{X}^{(n)}$ is injective. -/
theorem binaryState_injective [DecidableEq S] :
    Function.Injective (binaryState (n := n) (S := S)) := by
  intro cfg₁ cfg₂ h
  ext k
  have hk := congrFun h (k, cfg₂ k)
  by_contra hne
  simp [hne] at hk

/-- Updating object $k$'s state to $s'$ shifts `binaryState cfg` by
$\mathbf{e}_{(k, s')} - \mathbf{e}_{(k, \mathrm{cfg}(k))}$ (Section 3.2). -/
theorem binaryState_update [DecidableEq S] (cfg : Fin n → S) (k : Fin n) (s' : S) :
    binaryState (Function.update cfg k s') =
      binaryState cfg + (basisVec k s' - basisVec k (cfg k)) := by
  ext ⟨k₀, s₀⟩
  simp only [Pi.add_apply, Pi.sub_apply, binaryState_apply, basisVec_apply, Prod.mk.injEq]
  by_cases hk : k₀ = k
  · subst hk
    simp only [Function.update_self, true_and]
    rcases eq_or_ne s₀ s' with rfl | hs' <;> rcases eq_or_ne s₀ (cfg k₀) with hs | hs
    · simp [hs.symm]
    · simp [hs, Ne.symm hs]
    · simp [hs', Ne.symm hs', hs.symm]
    · simp [hs', Ne.symm hs', hs, Ne.symm hs]
  · simp [hk]

/-- Simultaneous update of configuration `cfg` along an object tuple `κ : Fin d → Fin n` to target
states `s' : Fin d → S`. -/
def updateTuple {d : ℕ} (cfg : Fin n → S) (κ : Fin d → Fin n) (s' : Fin d → S) : Fin n → S :=
  Fin.foldl d (fun c a ↦ Function.update c (κ a) (s' a)) cfg

/-- Definitional expansion of `updateTuple`. -/
theorem updateTuple_def {d : ℕ} (cfg : Fin n → S) (κ : Fin d → Fin n) (s' : Fin d → S) :
    updateTuple cfg κ s' = Fin.foldl d (fun c a ↦ Function.update c (κ a) (s' a)) cfg := rfl

@[simp] theorem updateTuple_zero (cfg : Fin n → S) (κ : Fin 0 → Fin n) (s' : Fin 0 → S) :
    updateTuple cfg κ s' = cfg := rfl

theorem updateTuple_succ {d : ℕ} (cfg : Fin n → S) (κ : Fin (d + 1) → Fin n)
    (s' : Fin (d + 1) → S) :
    updateTuple cfg κ s' =
      Function.update (updateTuple cfg (κ ∘ Fin.castSucc) (s' ∘ Fin.castSucc))
        (κ (Fin.last d)) (s' (Fin.last d)) :=
  Fin.foldl_succ_last _ _

/-- Outside `Set.range κ`, `updateTuple cfg κ s'` agrees with `cfg`. -/
theorem updateTuple_of_notMem_range {d : ℕ} (cfg : Fin n → S) (κ : Fin d → Fin n)
    (s' : Fin d → S) {k : Fin n} (hk : k ∉ Set.range κ) :
    updateTuple cfg κ s' k = cfg k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [updateTuple_succ, Function.update_of_ne (fun h ↦ hk ⟨Fin.last d, h.symm⟩)]
    exact ih (κ ∘ Fin.castSucc) (s' ∘ Fin.castSucc) fun ⟨a, ha⟩ ↦ hk ⟨a.castSucc, ha⟩

/-- For injective `κ`, `updateTuple cfg κ s'` evaluates to `s' a` at `κ a`. -/
theorem updateTuple_apply_self {d : ℕ} (cfg : Fin n → S) {κ : Fin d → Fin n}
    (hκ : Function.Injective κ) (s' : Fin d → S) (a : Fin d) :
    updateTuple cfg κ s' (κ a) = s' a := by
  induction d with
  | zero => exact a.elim0
  | succ d ih =>
    rw [updateTuple_succ]
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp
    · have hne : κ b.castSucc ≠ κ (Fin.last d) := fun h ↦ Fin.castSucc_ne_last b (hκ h)
      rw [Function.update_of_ne hne]
      exact ih (hκ.comp (Fin.castSucc_injective d)) (s' ∘ Fin.castSucc) b

/-- Displacement vector
$\sum_{a=1}^d (\mathbf{e}_{(\kappa_a, s'_a)} - \mathbf{e}_{(\kappa_a, s_a)})$ of a $d$-object
transition. -/
def channelDisp [DecidableEq S] {d : ℕ} (κ : Fin d → Fin n) (s s' : Fin d → S) :
    Fin n × S → ℝ :=
  ∑ a : Fin d, (basisVec (κ a) (s' a) - basisVec (κ a) (s a))

/-- Definitional expansion of `channelDisp`. -/
theorem channelDisp_def [DecidableEq S] {d : ℕ} (κ : Fin d → Fin n) (s s' : Fin d → S) :
    channelDisp κ s s' = ∑ a : Fin d, (basisVec (κ a) (s' a) - basisVec (κ a) (s a)) := rfl

@[simp, grind =] theorem channelDisp_apply [DecidableEq S] {d : ℕ} (κ : Fin d → Fin n)
    (s s' : Fin d → S) (p : Fin n × S) :
    channelDisp κ s s' p = ∑ a : Fin d, (basisVec (κ a) (s' a) p - basisVec (κ a) (s a) p) := by
  simp [channelDisp]

/-- Updating an injective tuple `κ` matching `cfg (κ a) = s a` shifts `binaryState cfg` by
`channelDisp κ s s'`. -/
theorem binaryState_updateTuple [DecidableEq S] {d : ℕ} (cfg : Fin n → S) {κ : Fin d → Fin n}
    (hκ : Function.Injective κ) {s : Fin d → S} (hs : ∀ a, cfg (κ a) = s a) (s' : Fin d → S) :
    binaryState (updateTuple cfg κ s') = binaryState cfg + channelDisp κ s s' := by
  induction d with
  | zero => ext p; simp [channelDisp]
  | succ d ih =>
    have hnot : κ (Fin.last d) ∉ Set.range (κ ∘ Fin.castSucc) := by
      rintro ⟨a, ha⟩
      exact Fin.castSucc_ne_last a (hκ ha)
    have hlast : updateTuple cfg (κ ∘ Fin.castSucc) (s' ∘ Fin.castSucc) (κ (Fin.last d)) =
        s (Fin.last d) := by
      rw [updateTuple_of_notMem_range _ _ _ hnot, hs (Fin.last d)]
    rw [updateTuple_succ, binaryState_update, hlast,
      ih (hκ.comp (Fin.castSucc_injective d)) (fun a ↦ hs a.castSucc)]
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, channelDisp_apply, Fin.sum_univ_castSucc,
      Function.comp_apply]
    ring

/-- `channelDisp κ s s' p` vanishes whenever `p.1 ∉ Set.range κ`. -/
theorem channelDisp_eq_zero_of_notMem_range [DecidableEq S] {d : ℕ} {κ : Fin d → Fin n}
    (s s' : Fin d → S) {p : Fin n × S} (hp : p.1 ∉ Set.range κ) :
    channelDisp κ s s' p = 0 := by
  rw [channelDisp_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hne : ∀ st : S, p ≠ (κ a, st) := fun st h ↦ hp ⟨a, (congrArg Prod.fst h).symm⟩
  simp [hne]

/-- For injective `κ`, `|channelDisp κ s s' p| ≤ 1` at every coordinate `p`. -/
theorem abs_channelDisp_le_one [DecidableEq S] {d : ℕ} {κ : Fin d → Fin n}
    (hκ : Function.Injective κ) (s s' : Fin d → S) (p : Fin n × S) :
    |channelDisp κ s s' p| ≤ 1 := by
  by_cases hp : ∃ a, κ a = p.1
  · rcases hp with ⟨a₀, ha₀⟩
    have hsingle : channelDisp κ s s' p = basisVec (κ a₀) (s' a₀) p - basisVec (κ a₀) (s a₀) p := by
      rw [channelDisp_apply]
      refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (by simp)
      have hne : p.1 ≠ κ a := fun h ↦ ha (hκ (ha₀.trans h)).symm
      simp [Prod.ext_iff, hne]
    rw [hsingle, basisVec_apply, basisVec_apply]
    split_ifs <;> norm_num
  · push Not at hp
    rw [channelDisp_eq_zero_of_notMem_range s s' (fun ⟨a, ha⟩ ↦ hp a ha)]
    norm_num

/-- Sum of `channelDisp κ s s' (k, s₀)` over `s₀ : S` vanishes for every object `k`. -/
theorem sum_channelDisp_state [Fintype S] [DecidableEq S] {d : ℕ} (κ : Fin d → Fin n)
    (s s' : Fin d → S) (k : Fin n) :
    ∑ s₀ : S, channelDisp κ s s' (k, s₀) = 0 := by
  simp_rw [channelDisp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ ↦ sum_basisVec_sub_state (κ a) k (s a) (s' a)

/-- Permutation invariance of `channelDisp`. -/
theorem channelDisp_perm [DecidableEq S] {d : ℕ} (σ : Equiv.Perm (Fin d))
    (κ : Fin d → Fin n) (s s' : Fin d → S) :
    channelDisp (κ ∘ σ) (s ∘ σ) (s' ∘ σ) = channelDisp κ s s' := by
  ext p
  rw [channelDisp_apply, channelDisp_apply]
  exact Equiv.sum_comp σ fun a ↦ basisVec (κ a) (s' a) p - basisVec (κ a) (s a) p

/-- The set $\mathcal{X}^{(n)} \subset \{0, 1\}^{n \times |\mathcal{S}|}$ of attainable binary
population states (Section 3.2). -/
def attainableStates (n : ℕ) (S : Type*) [DecidableEq S] : Set (Fin n × S → ℝ) :=
  Set.range (binaryState (n := n) (S := S))

/-- Definitional expansion of `attainableStates`. -/
theorem attainableStates_def (n : ℕ) (S : Type*) [DecidableEq S] :
    attainableStates n S = Set.range (binaryState (n := n) (S := S)) := rfl

@[simp, grind =] theorem mem_attainableStates_iff [DecidableEq S] {x : Fin n × S → ℝ} :
    x ∈ attainableStates n S ↔ ∃ cfg : Fin n → S, binaryState cfg = x := Iff.rfl

/-- Every `binaryState cfg` lies in `attainableStates n S`. -/
theorem binaryState_mem_attainableStates [DecidableEq S] (cfg : Fin n → S) :
    binaryState cfg ∈ attainableStates n S := ⟨cfg, rfl⟩

/-- The product probability simplex
$\mathrm{conv}(\mathcal{X}^{(n)}) \subset [0, 1]^{n \times |\mathcal{S}|}$ consisting of state
distributions $x$ with $x_{(k, s)} \ge 0$ and $\sum_{s \in \mathcal{S}} x_{(k, s)} = 1$ for each
object $k$ (Section 4.1). -/
def simplexHull (n : ℕ) (S : Type*) [Fintype S] : Set (Fin n × S → ℝ) :=
  {x | (∀ k s, 0 ≤ x (k, s)) ∧ ∀ k, ∑ s : S, x (k, s) = 1}

/-- Definitional expansion of `simplexHull`. -/
theorem simplexHull_def (n : ℕ) (S : Type*) [Fintype S] :
    simplexHull n S = {x : Fin n × S → ℝ | (∀ k s, 0 ≤ x (k, s)) ∧ ∀ k, ∑ s : S, x (k, s) = 1} :=
  rfl

@[simp, grind =] theorem mem_simplexHull_iff [Fintype S] {x : Fin n × S → ℝ} :
    x ∈ simplexHull n S ↔ (∀ k s, 0 ≤ x (k, s)) ∧ ∀ k, ∑ s : S, x (k, s) = 1 := Iff.rfl

/-- Every binary configuration state belongs to `simplexHull n S`. -/
theorem binaryState_mem_simplexHull [Fintype S] [DecidableEq S] (cfg : Fin n → S) :
    binaryState cfg ∈ simplexHull n S :=
  ⟨fun k s ↦ binaryState_nonneg cfg (k, s), sum_binaryState_state cfg⟩

/-- `attainableStates n S` is contained in `simplexHull n S`. -/
theorem attainableStates_subset_simplexHull [Fintype S] [DecidableEq S] :
    attainableStates n S ⊆ simplexHull n S := by
  rintro _ ⟨cfg, rfl⟩
  exact binaryState_mem_simplexHull cfg

/-- `simplexHull n S` is a convex set in $\mathbb{R}^{n \times |\mathcal{S}|}$. -/
theorem convex_simplexHull [Fintype S] : Convex ℝ (simplexHull n S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k s ↦ add_nonneg (mul_nonneg ha (hx.1 k s)) (mul_nonneg hb (hy.1 k s)), fun k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2 k, hy.2 k, mul_one, hab]

/-- The convex hull of `attainableStates n S` is contained in `simplexHull n S`. -/
theorem convexHull_attainableStates_subset_simplexHull [Fintype S] [DecidableEq S] :
    convexHull ℝ (attainableStates n S) ⊆ simplexHull n S :=
  convexHull_min attainableStates_subset_simplexHull convex_simplexHull

/-- Exact characterization $\mathrm{conv}(\mathcal{X}^{(n)}) =
\mathrm{simplexHull}(n, \mathcal{S})$: every point of the product probability simplex is the
product-measure convex combination of `attainableStates n S` (Section 4.1). -/
theorem convexHull_attainableStates_eq_simplexHull [Fintype S] [DecidableEq S] :
    convexHull ℝ (attainableStates n S) = simplexHull n S := by
  refine Set.Subset.antisymm convexHull_attainableStates_subset_simplexHull fun x hx ↦ ?_
  let w : (Fin n → S) → ℝ := fun cfg ↦ ∏ k : Fin n, x (k, cfg k)
  have hw_nn : ∀ cfg ∈ (Finset.univ : Finset (Fin n → S)), 0 ≤ w cfg :=
    fun cfg _ ↦ Finset.prod_nonneg fun k _ ↦ hx.1 k (cfg k)
  have hw_sum : ∑ cfg ∈ (Finset.univ : Finset (Fin n → S)), w cfg = 1 := by
    calc (∑ cfg : Fin n → S, ∏ k : Fin n, x (k, cfg k))
        = ∏ k : Fin n, ∑ s : S, x (k, s) := (Fintype.prod_sum fun k s ↦ x (k, s)).symm
      _ = ∏ _k : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun k _ ↦ hx.2 k
      _ = 1 := Finset.prod_const_one
  have hw_pos : 0 < ∑ cfg ∈ (Finset.univ : Finset (Fin n → S)), w cfg := by rw [hw_sum]; norm_num
  have hcm : (Finset.univ : Finset (Fin n → S)).centerMass w binaryState = x := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul]
    ext ⟨k₀, s₀⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, binaryState_apply]
    let g : Fin n → S → ℝ := fun k s ↦
      if k = k₀ then (if s = s₀ then x (k₀, s₀) else 0) else x (k, s)
    have hterm : ∀ cfg : Fin n → S,
        w cfg * (if cfg k₀ = s₀ then (1 : ℝ) else 0) = ∏ k : Fin n, g k (cfg k) := fun cfg ↦ by
      by_cases hcfg : cfg k₀ = s₀
      · simp only [hcfg, ↓reduceIte, mul_one, w]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases hk : k = k₀
        · subst hk; simp [g, hcfg]
        · simp [g, hk]
      · simp only [hcfg, ↓reduceIte, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [g, hcfg])).symm
    simp_rw [hterm]
    rw [← Fintype.prod_sum g]
    have hfactor : ∀ k : Fin n, (∑ s : S, g k s) = if k = k₀ then x (k₀, s₀) else 1 := fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; simp [g]
      · simp [g, hk, hx.2 k]
    simp_rw [hfactor]
    simp
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ hw_nn hw_pos
    fun cfg _ ↦ binaryState_mem_attainableStates cfg

/-- Coordinates of any $x \in \mathrm{simplexHull}(n, \mathcal{S})$ are nonnegative. -/
theorem mem_simplexHull_nonneg [Fintype S] {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    (p : Fin n × S) : 0 ≤ x p :=
  hx.1 p.1 p.2

/-- Coordinates of any $x \in \mathrm{simplexHull}(n, \mathcal{S})$ are at most $1$. -/
theorem mem_simplexHull_le_one [Fintype S] {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    (p : Fin n × S) : x p ≤ 1 := by
  rw [← hx.2 p.1]
  exact Finset.single_le_sum (fun s _ ↦ hx.1 p.1 s) (Finset.mem_univ p.2)

/-- Absolute value bound $|x_{(k, s)}| \le 1$ on `simplexHull n S`. -/
theorem abs_apply_le_one_of_mem_simplexHull [Fintype S] {x : Fin n × S → ℝ}
    (hx : x ∈ simplexHull n S) (p : Fin n × S) : |x p| ≤ 1 := by
  rw [abs_of_nonneg (mem_simplexHull_nonneg hx p)]
  exact mem_simplexHull_le_one hx p

/-- Supremum norm bound $\|x\| \le 1$ on `simplexHull n S`. -/
theorem norm_le_one_of_mem_simplexHull [Fintype S] {x : Fin n × S → ℝ}
    (hx : x ∈ simplexHull n S) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p ↦ abs_apply_le_one_of_mem_simplexHull hx p

/-- `simplexHull n S` is closed in $\mathbb{R}^{n \times |\mathcal{S}|}$. -/
theorem isClosed_simplexHull [Fintype S] : IsClosed (simplexHull n S) := by
  have h1 : IsClosed {x : Fin n × S → ℝ | ∀ k s, 0 ≤ x (k, s)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun s ↦
      isClosed_le continuous_const (continuous_apply (k, s))
  have h2 : IsClosed {x : Fin n × S → ℝ | ∀ k, ∑ s : S, x (k, s) = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- `simplexHull n S` is compact in $\mathbb{R}^{n \times |\mathcal{S}|}$. -/
theorem isCompact_simplexHull [Fintype S] : IsCompact (simplexHull n S) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_simplexHull
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hx ↦ norm_le_one_of_mem_simplexHull hx⟩)

end Papers.arxiv_2111_01594
