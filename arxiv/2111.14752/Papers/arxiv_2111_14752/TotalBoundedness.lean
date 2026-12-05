module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-yao He, Li-Hong Xie, Peng-Fei Yan, "On
   $\star$-metric spaces", arXiv:2111.14752, https://arxiv.org/abs/2111.14752. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.StarMetric
public import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Total Boundedness of $\star$-Metric Spaces

This module formalizes Section 3 of Shi-yao He, Li-Hong Xie, and Peng-Fei Yan,
*On $\star$-metric spaces*:
- $\varepsilon$-dense finite subsets and total boundedness (`IsEpsDense`, `IsTotallyBounded`);
- total boundedness from $\omega$-accumulation points of infinite subsets and from countable
  compactness (`isTotallyBounded_of_omega_accumulation`,
  `isTotallyBounded_of_countablyCompactSpace`);
- subspace restrictions, hereditary total boundedness, invariance under closure, and dense
  totally bounded subspaces (`subspaceDist`, `IsTotallyBounded.subspace`,
  `isTotallyBounded_subspace_iff_closure`, `isTotallyBounded_of_dense_subspace`);
- finite product $\star$-metrics $d_T^\star$ and $d_{\max}^\star$, their induced topologies, and
  total boundedness of finite products (`prodStarDist`, `prodMaxDist`,
  `isTotallyBounded_prodStarDist_iff`, `isTotallyBounded_prodMaxDist_iff`);
- bounded truncation $\tilde{d}^\star = \min\{1, d^\star\}$ and finite disjoint union
  $\star$-metrics $d_q^\star$ (`truncDist`, `sigmaStarDist`,
  `isTotallyBounded_sigmaStarDist_iff`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2111_14752

section Definition

variable {X : Type*}

/-- A finite subset $F \subseteq X$ is *$\varepsilon$-dense* with respect to $d^\star$ if every
point of $X$ lies in $B_{d^\star}(y, \varepsilon)$ for some $y \in F$. -/
def IsEpsDense (d : X → X → ℝ≥0) (ε : ℝ) (F : Finset X) : Prop :=
  ∀ x : X, ∃ y ∈ F, x ∈ StarMetric.ball d y ε

/-- Unfolding lemma for `IsEpsDense`. -/
lemma isEpsDense_def (d : X → X → ℝ≥0) (ε : ℝ) (F : Finset X) :
    IsEpsDense d ε F = ∀ x : X, ∃ y ∈ F, x ∈ StarMetric.ball d y ε := by
  unfold IsEpsDense
  rfl

/-- Characterization of `IsEpsDense`. -/
@[simp, grind =]
lemma isEpsDense_iff {d : X → X → ℝ≥0} {ε : ℝ} {F : Finset X} :
    IsEpsDense d ε F ↔ ∀ x : X, ∃ y ∈ F, x ∈ StarMetric.ball d y ε := by
  unfold IsEpsDense
  rfl

/-- A $\star$-metric space $(X, d^\star)$ is *totally bounded* if for every $\varepsilon > 0$
there exists an $\varepsilon$-dense finite subset $F \subseteq X$. -/
def IsTotallyBounded (d : X → X → ℝ≥0) : Prop :=
  ∀ ε > 0, ∃ F : Finset X, IsEpsDense d ε F

/-- Unfolding lemma for `IsTotallyBounded`. -/
lemma isTotallyBounded_def (d : X → X → ℝ≥0) :
    IsTotallyBounded d = ∀ ε > 0, ∃ F : Finset X, IsEpsDense d ε F := by
  unfold IsTotallyBounded
  rfl

/-- Characterization of `IsTotallyBounded`. -/
@[simp, grind =]
lemma isTotallyBounded_iff {d : X → X → ℝ≥0} :
    IsTotallyBounded d ↔ ∀ ε > 0, ∃ F : Finset X, IsEpsDense d ε F := by
  unfold IsTotallyBounded
  rfl

end Definition

section CompactnessAndOmegaAccumulation

private lemma exists_not_mem_ball {X : Type*} {d : X → X → ℝ≥0} {ε₀ : ℝ}
    (hnot : ∀ F : Finset X, ¬ IsEpsDense d ε₀ F) (F : Finset X) :
    ∃ x : X, ∀ y ∈ F, x ∉ StarMetric.ball d y ε₀ := by
  simpa only [isEpsDense_iff, not_forall, not_exists, not_and] using hnot F

private noncomputable def separatedSeq {X : Type*} (d : X → X → ℝ≥0) (ε₀ : ℝ)
    (hnot : ∀ F : Finset X, ¬ IsEpsDense d ε₀ F) : ℕ → Finset X
  | 0 => ∅
  | n + 1 => by
    classical
    exact insert (Classical.choose (exists_not_mem_ball hnot (separatedSeq d ε₀ hnot n)))
      (separatedSeq d ε₀ hnot n)

private noncomputable def separatedPoint {X : Type*} (d : X → X → ℝ≥0) (ε₀ : ℝ)
    (hnot : ∀ F : Finset X, ¬ IsEpsDense d ε₀ F) (n : ℕ) : X :=
  Classical.choose (exists_not_mem_ball hnot (separatedSeq d ε₀ hnot n))

private lemma separatedPoint_mem_separatedSeq {X : Type*} (d : X → X → ℝ≥0) (ε₀ : ℝ)
    (hnot : ∀ F : Finset X, ¬ IsEpsDense d ε₀ F) {i n : ℕ} (hin : i < n) :
    separatedPoint d ε₀ hnot i ∈ separatedSeq d ε₀ hnot n := by
  classical
  induction n with
  | zero => exact (Nat.not_lt_zero i hin).elim
  | succ n ih =>
    unfold separatedSeq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hlt | rfl
    · exact Finset.mem_insert_of_mem (ih hlt)
    · exact Finset.mem_insert_self _ _

private lemma separatedPoint_dist_ge {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hd : StarMetric.IsStarMetric star d) (ε₀ : ℝ)
    (hnot : ∀ F : Finset X, ¬ IsEpsDense d ε₀ F) {i j : ℕ} (hij : i ≠ j) :
    ε₀ ≤ (d (separatedPoint d ε₀ hnot i) (separatedPoint d ε₀ hnot j) : ℝ) := by
  have hlt_case : ∀ {a b : ℕ}, a < b →
      ε₀ ≤ (d (separatedPoint d ε₀ hnot a) (separatedPoint d ε₀ hnot b) : ℝ) := by
    intro a b hab
    have hnot_ball := Classical.choose_spec (exists_not_mem_ball hnot (separatedSeq d ε₀ hnot b))
      (separatedPoint d ε₀ hnot a) (separatedPoint_mem_separatedSeq d ε₀ hnot hab)
    rwa [StarMetric.mem_ball_iff, not_lt] at hnot_ball
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case hlt
  · rw [hd.symm]; exact hlt_case hgt

/-- If every infinite subset of a $\star$-metric space $(X, d^\star)$ has an $\omega$-accumulation
point in $(X, \mathscr{T}_{d^\star})$, then $(X, d^\star)$ is totally bounded. -/
theorem isTotallyBounded_of_omega_accumulation {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d)
    (hω : ∀ A : Set X, A.Infinite →
      ∃ x : X, ∀ U ∈ @nhds X (StarMetric.inducedTopology d) x, (U ∩ A).Infinite) :
    IsTotallyBounded d := by
  by_contra hnot_tb
  rw [isTotallyBounded_iff] at hnot_tb
  push Not at hnot_tb
  rcases hnot_tb with ⟨ε₀, hε₀, hnot⟩
  let seq := separatedPoint d ε₀ hnot
  have hinj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    have hge : ε₀ ≤ (d (seq i) (seq j) : ℝ) := separatedPoint_dist_ge hd ε₀ hnot hne
    rw [hij, hd.self, NNReal.coe_zero] at hge
    linarith
  have hA_inf : (Set.range seq).Infinite := Set.infinite_range_of_injective hinj
  rcases hω (Set.range seq) hA_inf with ⟨x₀, hx₀⟩
  rcases hstar.exists_mul_lt hε₀ with ⟨ε₁, hε₁, hmul⟩
  have hU_mem : StarMetric.ball d x₀ ε₁ ∈ @nhds X (StarMetric.inducedTopology d) x₀ :=
    hd.ball_mem_nhds hstar x₀ hε₁
  rcases (hx₀ (StarMetric.ball d x₀ ε₁) hU_mem).nontrivial with
    ⟨a, ⟨haU, i, rfl⟩, b, ⟨hbU, j, rfl⟩, hab⟩
  have hij : i ≠ j := fun h ↦ hab (congrArg seq h)
  rw [StarMetric.mem_ball_iff] at haU hbU
  rw [hd.symm] at haU
  have hlt : ((d (seq i) (seq j) : ℝ≥0) : ℝ) < ε₀ :=
    calc
      ((d (seq i) (seq j) : ℝ≥0) : ℝ) ≤
          ((star (d (seq i) x₀) (d x₀ (seq j)) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (hd.triangle (seq i) (seq j) x₀)
      _ < ε₀ := hmul (d (seq i) x₀) (d x₀ (seq j)) haU hbU
  linarith [separatedPoint_dist_ge hd ε₀ hnot hij]

/-- Every countably compact $\star$-metric space $(X, \mathscr{T}_{d^\star})$ is totally
bounded. -/
theorem isTotallyBounded_of_countablyCompactSpace {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d)
    (hcc : @CountablyCompactSpace X (StarMetric.inducedTopology d)) :
    IsTotallyBounded d := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  have : CountablyCompactSpace X := hcc
  have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
  refine isTotallyBounded_of_omega_accumulation hstar hd fun A hA ↦ ?_
  let emb := Set.Infinite.natEmbedding A hA
  let f : ℕ → X := fun n ↦ (emb n).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp emb.injective
  have hf_mem : ∀ n, f n ∈ A := fun n ↦ (emb n).2
  rcases SeqCompactSpace.tendsto_subseq f with ⟨x, φ, hφ_mono, hφ_tendsto⟩
  refine ⟨x, fun U hU ↦ ?_⟩
  have hev : ∀ᶠ k in Filter.atTop, f (φ k) ∈ U := hφ_tendsto hU
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hsub : Set.range (fun k : ℕ ↦ f (φ (k + N))) ⊆ U ∩ A := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hN (k + N) (Nat.le_add_left N k), hf_mem _⟩
  have hinj_sub : Function.Injective (fun k : ℕ ↦ f (φ (k + N))) :=
    hf_inj.comp (hφ_mono.injective.comp (add_left_injective N))
  exact (Set.infinite_range_of_injective hinj_sub).mono hsub

end CompactnessAndOmegaAccumulation

section Subspaces

/-- The restriction $d^\star|_{M \times M}$ of a $\star$-metric $d^\star$ on $X$ to a subset
$M \subseteq X$. -/
def subspaceDist {X : Type*} (d : X → X → ℝ≥0) (M : Set X) (x y : M) : ℝ≥0 :=
  d x y

/-- Unfolding lemma for `subspaceDist`. -/
lemma subspaceDist_def {X : Type*} (d : X → X → ℝ≥0) (M : Set X) (x y : M) :
    subspaceDist d M x y = d x y := by
  unfold subspaceDist
  rfl

/-- Evaluation lemma for `subspaceDist`. -/
@[simp, grind =]
lemma subspaceDist_apply {X : Type*} {d : X → X → ℝ≥0} {M : Set X} (x y : M) :
    subspaceDist d M x y = d x y := by
  unfold subspaceDist
  rfl

/-- The restriction of a $\star$-metric to any subset $M \subseteq X$ is a $\star$-metric. -/
theorem isStarMetric_subspaceDist {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hd : StarMetric.IsStarMetric star d) (M : Set X) :
    StarMetric.IsStarMetric star (subspaceDist d M) := by
  rw [StarMetric.isStarMetric_iff]
  exact ⟨fun x y ↦ (hd.eq_zero_iff).trans Subtype.ext_iff.symm,
    fun x y ↦ hd.symm x y,
    fun x y z ↦ hd.triangle x y z⟩

private lemma isTotallyBounded_of_isometry {Y Z : Type*} {d₁ : Y → Y → ℝ≥0} {d₂ : Z → Z → ℝ≥0}
    (e : Y ≃ Z) (he : ∀ y₁ y₂ : Y, d₂ (e y₁) (e y₂) = d₁ y₁ y₂)
    (htb : IsTotallyBounded d₂) :
    IsTotallyBounded d₁ := by
  classical
  intro ε hε
  rcases htb ε hε with ⟨F, hF⟩
  refine ⟨F.image e.symm, fun y ↦ ?_⟩
  rcases hF (e y) with ⟨z, hzF, hball⟩
  refine ⟨e.symm z, Finset.mem_image_of_mem e.symm hzF, ?_⟩
  rw [StarMetric.mem_ball_iff] at hball ⊢
  rw [← he, e.apply_symm_apply]
  exact hball

/-- Every subset of a totally bounded $\star$-metric space is totally bounded. -/
theorem IsTotallyBounded.subspace {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d)
    (htb : IsTotallyBounded d) (M : Set X) :
    IsTotallyBounded (subspaceDist d M) := by
  classical
  intro ε hε
  rcases hstar.exists_mul_lt hε with ⟨ε₁, hε₁, hmul⟩
  rcases htb ε₁ hε₁ with ⟨F, hF⟩
  let F₀ : Finset X := F.filter fun z ↦ ∃ x : M, x.1 ∈ StarMetric.ball d z ε₁
  have hex : ∀ z ∈ F₀, ∃ x : M, x.1 ∈ StarMetric.ball d z ε₁ := by
    intro z hz; dsimp only [F₀] at hz; exact (Finset.mem_filter.mp hz).2
  refine ⟨F₀.attach.image fun z ↦ Classical.choose (hex z.1 z.2), fun x ↦ ?_⟩
  rcases hF x.1 with ⟨z, hzF, hxz⟩
  have hz₀ : z ∈ F₀ := Finset.mem_filter.mpr ⟨hzF, x, hxz⟩
  refine ⟨Classical.choose (hex z hz₀),
    Finset.mem_image.mpr ⟨⟨z, hz₀⟩, Finset.mem_attach F₀ ⟨z, hz₀⟩, rfl⟩, ?_⟩
  have hyz : (Classical.choose (hex z hz₀)).1 ∈ StarMetric.ball d z ε₁ :=
    Classical.choose_spec (hex z hz₀)
  rw [StarMetric.mem_ball_iff, subspaceDist_apply]
  rw [StarMetric.mem_ball_iff] at hxz hyz
  rw [hd.symm] at hyz
  exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hd.triangle _ x.1 z)) (hmul _ _ hyz hxz)

/-- A subset $M \subseteq X$ of a $\star$-metric space is totally bounded if and only if its
closure $\overline{M}$ is totally bounded. -/
theorem isTotallyBounded_subspace_iff_closure {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d)
    (M : Set X) :
    IsTotallyBounded (subspaceDist d M) ↔
      IsTotallyBounded (subspaceDist d (@closure X (StarMetric.inducedTopology d) M)) := by
  classical
  let : TopologicalSpace X := StarMetric.inducedTopology d
  constructor
  · intro htbM ε hε
    rcases hstar.exists_mul_lt hε with ⟨ε₁, hε₁, hmul⟩
    rcases htbM ε₁ hε₁ with ⟨F, hF⟩
    let incl : M → closure M := fun y ↦ ⟨y.1, subset_closure y.2⟩
    refine ⟨F.image incl, fun x ↦ ?_⟩
    rcases mem_closure_iff_nhds.mp x.2 (StarMetric.ball d x.1 ε₁)
      (hd.ball_mem_nhds hstar x.1 hε₁) with ⟨y₀, hy₀_ball, hy₀M⟩
    rcases hF ⟨y₀, hy₀M⟩ with ⟨z, hzF, hzy₀⟩
    refine ⟨incl z, Finset.mem_image_of_mem incl hzF, ?_⟩
    rw [StarMetric.mem_ball_iff, subspaceDist_apply]
    rw [StarMetric.mem_ball_iff, subspaceDist_apply] at hzy₀
    rw [StarMetric.mem_ball_iff, hd.symm] at hy₀_ball
    exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hd.triangle z.1 x.1 y₀)) (hmul _ _ hzy₀ hy₀_ball)
  · intro htbCl
    let M' : Set (closure M) := {x | x.1 ∈ M}
    exact isTotallyBounded_of_isometry
      { toFun := fun x ↦ ⟨⟨x.1, subset_closure x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      (fun _ _ ↦ rfl) (htbCl.subspace hstar (isStarMetric_subspaceDist hd (closure M)) M')

/-- If a $\star$-metric space $(X, d^\star)$ has a dense totally bounded subspace, then
$(X, d^\star)$ is totally bounded. -/
theorem isTotallyBounded_of_dense_subspace {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d)
    {M : Set X} (hdense : @Dense X (StarMetric.inducedTopology d) M)
    (htb : IsTotallyBounded (subspaceDist d M)) :
    IsTotallyBounded d := by
  have hcl := (isTotallyBounded_subspace_iff_closure hstar hd M).mp htb
  rw [@Dense.closure_eq X (StarMetric.inducedTopology d) M hdense] at hcl
  exact isTotallyBounded_of_isometry (Equiv.Set.univ X).symm (fun _ _ ↦ rfl) hcl

end Subspaces

section FiniteProducts

/-- The product $\star$-metric $d_T^\star(x, y) = d_1^\star(x_1, y_1) \star \cdots \star
d_n^\star(x_n, y_n)$ on a finite Cartesian product $\prod_{i=1}^n X_i$. -/
def prodStarDist {n : ℕ} {X : Fin n → Type*} (star : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (d : ∀ i, X i → X i → ℝ≥0) (x y : ∀ i, X i) : ℝ≥0 :=
  ((List.finRange n).map fun i ↦ d i (x i) (y i)).foldr star 0

/-- Unfolding lemma for `prodStarDist`. -/
lemma prodStarDist_def {n : ℕ} {X : Fin n → Type*} (star : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (d : ∀ i, X i → X i → ℝ≥0) (x y : ∀ i, X i) :
    prodStarDist star d x y = ((List.finRange n).map fun i ↦ d i (x i) (y i)).foldr star 0 := by
  unfold prodStarDist
  rfl

/-- Evaluation lemma for `prodStarDist`. -/
@[simp, grind =]
lemma prodStarDist_apply {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (x y : ∀ i, X i) :
    prodStarDist star d x y = ((List.finRange n).map fun i ↦ d i (x i) (y i)).foldr star 0 := by
  unfold prodStarDist
  rfl

/-- The supremum product $\star$-metric $d_{\max}^\star(x, y) = \max_{1 \le i \le n}
d_i^\star(x_i, y_i)$ on a finite Cartesian product $\prod_{i=1}^n X_i$. -/
def prodMaxDist {n : ℕ} {X : Fin n → Type*} (d : ∀ i, X i → X i → ℝ≥0)
    (x y : ∀ i, X i) : ℝ≥0 :=
  Finset.univ.sup fun i ↦ d i (x i) (y i)

/-- Unfolding lemma for `prodMaxDist`. -/
lemma prodMaxDist_def {n : ℕ} {X : Fin n → Type*} (d : ∀ i, X i → X i → ℝ≥0)
    (x y : ∀ i, X i) :
    prodMaxDist d x y = Finset.univ.sup fun i ↦ d i (x i) (y i) := by
  unfold prodMaxDist
  rfl

/-- Evaluation lemma for `prodMaxDist`. -/
@[simp, grind =]
lemma prodMaxDist_apply {n : ℕ} {X : Fin n → Type*} {d : ∀ i, X i → X i → ℝ≥0}
    (x y : ∀ i, X i) :
    prodMaxDist d x y = Finset.univ.sup fun i ↦ d i (x i) (y i) := by
  unfold prodMaxDist
  rfl

private lemma foldr_star_eq_zero_iff {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (l : List ℝ≥0) :
    l.foldr star 0 = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have ha : a = 0 := nonpos_iff_eq_zero.mp ((hstar.left_le a (tl.foldr star 0)).trans h.le)
      have htl : tl.foldr star 0 = 0 :=
        nonpos_iff_eq_zero.mp ((hstar.right_le a (tl.foldr star 0)).trans h.le)
      exact ⟨ha, ih.mp htl⟩
    · rintro ⟨rfl, htl⟩
      rw [ih.mpr htl, hstar.zero_right]

private lemma foldr_star_le_star_foldr {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) {ι : Type*} (l : List ι) (f g h : ι → ℝ≥0)
    (hf : ∀ i ∈ l, f i ≤ star (g i) (h i)) :
    (l.map f).foldr star 0 ≤ star ((l.map g).foldr star 0) ((l.map h).foldr star 0) := by
  induction l with
  | nil => simp [hstar.zero_right]
  | cons i tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    let G := (tl.map g).foldr star 0
    let H := (tl.map h).foldr star 0
    have h1 : star (f i) ((tl.map f).foldr star 0) ≤ star (star (g i) (h i)) (star G H) :=
      hstar.mono (hf i List.mem_cons_self) (ih fun j hj ↦ hf j (List.mem_cons_of_mem i hj))
    have h2 : star (star (g i) (h i)) (star G H) = star (star (g i) G) (star (h i) H) := by
      rw [← hstar.assoc, hstar.assoc (h i), hstar.comm (h i) G, ← hstar.assoc G, hstar.assoc]
    exact h2 ▸ h1

private lemma le_foldr_star_of_mem {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) {l : List ℝ≥0} {a : ℝ≥0} (ha : a ∈ l) :
    a ≤ l.foldr star 0 := by
  induction l with
  | nil => simp at ha
  | cons b tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact hstar.left_le a _
    · exact (ih htl).trans (hstar.right_le b _)

private lemma foldr_star_single {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) {ι : Type*} (l : List ι)
    (hl : l.Nodup) (i₀ : ι) (hi₀ : i₀ ∈ l) (f : ι → ℝ≥0) (hf : ∀ i, i ≠ i₀ → f i = 0) :
    (l.map f).foldr star 0 = f i₀ := by
  induction l with
  | nil => simp at hi₀
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi₀ with rfl | htl
    · have hzero : (tl.map f).foldr star 0 = 0 := by
        rw [foldr_star_eq_zero_iff hstar]
        intro b hb
        rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
        exact hf j fun hjeq ↦ hl.1 (hjeq ▸ hj)
      rw [hzero, hstar.zero_right]
    · have ha : f a = 0 := hf a fun haeq ↦ hl.1 (haeq ▸ htl)
      rw [ha, hstar.zero_left, ih hl.2 htl]

/-- `prodStarDist` defines a $\star$-metric on the finite Cartesian product. -/
theorem isStarMetric_prodStarDist {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    StarMetric.IsStarMetric star (prodStarDist star d) := by
  rw [StarMetric.isStarMetric_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [prodStarDist_apply, foldr_star_eq_zero_iff hstar]
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, (hd _).eq_zero_iff, funext_iff]
  · intro x y
    simp only [prodStarDist_apply, (hd _).symm]
  · intro x y z
    exact foldr_star_le_star_foldr hstar (List.finRange n)
      (fun i ↦ d i (x i) (y i)) (fun i ↦ d i (x i) (z i)) (fun i ↦ d i (z i) (y i))
      fun i _ ↦ (hd i).triangle (x i) (y i) (z i)

/-- `prodMaxDist` defines a $\star$-metric on the finite Cartesian product. -/
theorem isStarMetric_prodMaxDist {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    StarMetric.IsStarMetric star (prodMaxDist d) := by
  rw [StarMetric.isStarMetric_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [prodMaxDist_apply, ← NNReal.bot_eq_zero, Finset.sup_eq_bot_iff]
    simp only [Finset.mem_univ, forall_true_left, NNReal.bot_eq_zero, (hd _).eq_zero_iff,
      funext_iff]
  · intro x y
    simp only [prodMaxDist_apply, (hd _).symm]
  · intro x y z
    simp only [prodMaxDist_apply]
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      d i (x i) (y i) ≤ star (d i (x i) (z i)) (d i (z i) (y i)) :=
        (hd i).triangle (x i) (y i) (z i)
      _ ≤ star (Finset.univ.sup fun j ↦ d j (x j) (z j))
            (Finset.univ.sup fun j ↦ d j (z j) (y j)) :=
        hstar.mono
          (Finset.le_sup (f := fun j ↦ d j (x j) (z j)) (Finset.mem_univ i))
          (Finset.le_sup (f := fun j ↦ d j (z j) (y j)) (Finset.mem_univ i))

private lemma ball_prodMaxDist_eq_pi {n : ℕ} {X : Fin n → Type*} {d : ∀ i, X i → X i → ℝ≥0}
    (x : ∀ i, X i) {r : ℝ} (hr : 0 < r) :
    StarMetric.ball (prodMaxDist d) x r =
      Set.pi Set.univ fun i ↦ StarMetric.ball (d i) (x i) r := by
  ext y
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  have hcoe : ∀ a : ℝ≥0, (a : ℝ) < r ↔ a < r₀ := fun a ↦ Iff.rfl
  simp only [StarMetric.mem_ball_iff, prodMaxDist_apply, Set.mem_pi, Set.mem_univ,
    forall_true_left, hcoe, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < r₀ from hr), Finset.mem_univ,
    forall_true_left]

private lemma exists_pos_le_fin {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
  classical
  let S : Finset ℝ := insert 1 (Finset.univ.image r)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).mpr fun v hv ↦ ?_, fun i ↦ Finset.min'_le S _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact zero_lt_one
  · rcases Finset.mem_image.mp hv' with ⟨i, _, rfl⟩
    exact hr i

private lemma isTotallyBounded_of_dist_embed {Y Z : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d₁ : Y → Y → ℝ≥0} {d₂ : Z → Z → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd₁ : StarMetric.IsStarMetric star d₁) (hd₂ : StarMetric.IsStarMetric star d₂)
    (emb : Y → Z) (he : ∀ u v : Y, d₂ (emb u) (emb v) = d₁ u v)
    (htb : IsTotallyBounded d₂) :
    IsTotallyBounded d₁ := by
  have hinj : Function.Injective emb := fun u v huv ↦
    hd₁.eq_zero_iff.mp (by rw [← he, huv, hd₂.self])
  exact isTotallyBounded_of_isometry (Equiv.ofInjective emb hinj) he
    (htb.subspace hstar hd₂ (Set.range emb))

/-- `prodStarDist` induces the product topology on $\prod_{i=1}^n X_i$. -/
theorem inducedTopology_prodStarDist_eq {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    StarMetric.inducedTopology (prodStarDist star d) =
      @Pi.topologicalSpace (Fin n) X (fun i ↦ StarMetric.inducedTopology (d i)) := by
  let : ∀ i, TopologicalSpace (X i) := fun i ↦ StarMetric.inducedTopology (d i)
  ext U
  rw [StarMetric.isOpen_inducedTopology_iff, isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ ↦ ?_
  rw [nhds_pi, Filter.mem_pi']
  constructor
  · rintro ⟨r, hr, hsub⟩
    rcases hstar.exists_iter_lt n hr with ⟨r₁, hr₁, hiter⟩
    refine ⟨Finset.univ, fun i ↦ StarMetric.ball (d i) (x i) r₁,
      fun i ↦ (hd i).ball_mem_nhds hstar (x i) hr₁, fun y hy ↦ hsub ?_⟩
    rw [StarMetric.mem_ball_iff, prodStarDist_apply]
    refine hiter _ (by simp) fun a ha ↦ ?_
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact StarMetric.mem_ball_iff.mp (hy i (Finset.mem_coe.mpr (Finset.mem_univ i)))
  · rintro ⟨_, t, ht, hsub⟩
    choose r hr_pos hr_sub using fun i ↦ ((hd i).mem_nhds_iff hstar).mp (ht i)
    rcases exists_pos_le_fin r hr_pos with ⟨r₀, hr₀, hr₀_le⟩
    refine ⟨r₀, hr₀, fun y hy ↦ hsub fun i _ ↦ hr_sub i ?_⟩
    rw [StarMetric.mem_ball_iff] at hy ⊢
    have hle_prod : ((d i (x i) (y i) : ℝ≥0) : ℝ) ≤ ((prodStarDist star d x y : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr (le_foldr_star_of_mem hstar
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    exact lt_of_le_of_lt hle_prod (lt_of_lt_of_le hy (hr₀_le i))

/-- `prodMaxDist` induces the product topology on $\prod_{i=1}^n X_i$. -/
theorem inducedTopology_prodMaxDist_eq {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    StarMetric.inducedTopology (prodMaxDist d) =
      @Pi.topologicalSpace (Fin n) X (fun i ↦ StarMetric.inducedTopology (d i)) := by
  let : ∀ i, TopologicalSpace (X i) := fun i ↦ StarMetric.inducedTopology (d i)
  ext U
  rw [StarMetric.isOpen_inducedTopology_iff, isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ ↦ ?_
  rw [nhds_pi, Filter.mem_pi']
  constructor
  · rintro ⟨r, hr, hsub⟩
    refine ⟨Finset.univ, fun i ↦ StarMetric.ball (d i) (x i) r,
      fun i ↦ (hd i).ball_mem_nhds hstar (x i) hr, fun y hy ↦ hsub ?_⟩
    rw [ball_prodMaxDist_eq_pi x hr]
    exact fun i _ ↦ hy i (Finset.mem_coe.mpr (Finset.mem_univ i))
  · rintro ⟨_, t, ht, hsub⟩
    choose r hr_pos hr_sub using fun i ↦ ((hd i).mem_nhds_iff hstar).mp (ht i)
    rcases exists_pos_le_fin r hr_pos with ⟨r₀, hr₀, hr₀_le⟩
    refine ⟨r₀, hr₀, fun y hy ↦ hsub fun i _ ↦ hr_sub i ?_⟩
    rw [ball_prodMaxDist_eq_pi x hr₀] at hy
    exact StarMetric.ball_subset_ball (hr₀_le i) (hy i trivial)

/-- A finite Cartesian product $\prod_{i=1}^n X_i$ equipped with $d_T^\star$ is totally bounded
if and only if every factor $(X_i, d_i^\star)$ is totally bounded. -/
theorem isTotallyBounded_prodStarDist_iff {n : ℕ} {X : Fin n → Type*} [∀ i, Nonempty (X i)]
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : ∀ i, X i → X i → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    IsTotallyBounded (prodStarDist star d) ↔ ∀ i, IsTotallyBounded (d i) := by
  classical
  constructor
  · intro htb i₀
    let emb : X i₀ → (∀ i, X i) := Function.update (fun i ↦ Classical.arbitrary (X i)) i₀
    refine isTotallyBounded_of_dist_embed hstar (hd i₀) (isStarMetric_prodStarDist hstar hd)
      emb (fun u v ↦ ?_) htb
    rw [prodStarDist_apply]
    have hsingle := foldr_star_single hstar (List.finRange n) (List.nodup_finRange n) i₀
      (List.mem_finRange i₀) (fun i ↦ d i (emb u i) (emb v i)) fun i hi ↦ by
      simp [emb, Function.update_of_ne hi, (hd i).self]
    simpa [emb] using hsingle
  · intro htb ε hε
    rcases hstar.exists_iter_lt n hε with ⟨ε₁, hε₁, hiter⟩
    choose F hF using fun i ↦ htb i ε₁ hε₁
    refine ⟨Fintype.piFinset F, fun x ↦ ?_⟩
    choose y hyF hyball using fun i ↦ hF i (x i)
    refine ⟨y, Fintype.mem_piFinset.mpr hyF, ?_⟩
    rw [StarMetric.mem_ball_iff, prodStarDist_apply]
    refine hiter _ (by simp) fun a ha ↦ ?_
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact StarMetric.mem_ball_iff.mp (hyball i)

/-- A finite Cartesian product $\prod_{i=1}^n X_i$ equipped with $d_{\max}^\star$ is totally
bounded if and only if every factor $(X_i, d_i^\star)$ is totally bounded. -/
theorem isTotallyBounded_prodMaxDist_iff {n : ℕ} {X : Fin n → Type*} [∀ i, Nonempty (X i)]
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : ∀ i, X i → X i → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    IsTotallyBounded (prodMaxDist d) ↔ ∀ i, IsTotallyBounded (d i) := by
  classical
  constructor
  · intro htb i₀
    let emb : X i₀ → (∀ i, X i) := Function.update (fun i ↦ Classical.arbitrary (X i)) i₀
    refine isTotallyBounded_of_dist_embed hstar (hd i₀) (isStarMetric_prodMaxDist hstar hd)
      emb (fun u v ↦ ?_) htb
    rw [prodMaxDist_apply]
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [emb]
      · simp [emb, Function.update_of_ne hi, (hd i).self]
    · simpa [emb] using
        Finset.le_sup (f := fun i ↦ d i (emb u i) (emb v i)) (Finset.mem_univ i₀)
  · intro htb ε hε
    choose F hF using fun i ↦ htb i ε hε
    refine ⟨Fintype.piFinset F, fun x ↦ ?_⟩
    choose y hyF hyball using fun i ↦ hF i (x i)
    refine ⟨y, Fintype.mem_piFinset.mpr hyF, ?_⟩
    rw [ball_prodMaxDist_eq_pi y hε]
    exact fun i _ ↦ hyball i

end FiniteProducts

section TruncationAndDisjointUnion

/-- The $1$-bounded truncation $\tilde{d}^\star(x, y) = \min\{1, d^\star(x, y)\}$. -/
def truncDist {X : Type*} (d : X → X → ℝ≥0) (x y : X) : ℝ≥0 :=
  min 1 (d x y)

/-- Unfolding lemma for `truncDist`. -/
lemma truncDist_def {X : Type*} (d : X → X → ℝ≥0) (x y : X) :
    truncDist d x y = min 1 (d x y) := by
  unfold truncDist
  rfl

/-- Evaluation lemma for `truncDist`. -/
@[simp, grind =]
lemma truncDist_apply {X : Type*} {d : X → X → ℝ≥0} (x y : X) :
    truncDist d x y = min 1 (d x y) := by
  unfold truncDist
  rfl

/-- $\tilde{d}^\star(x, y) = \min\{1, d^\star(x, y)\}$ is a $\star$-metric whenever $d^\star$
is. -/
theorem isStarMetric_truncDist {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    StarMetric.IsStarMetric star (truncDist d) := by
  rw [StarMetric.isStarMetric_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [truncDist_apply, min_eq_iff, one_ne_zero, false_and, (hd.eq_zero_iff), false_or]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h, hd.self]⟩⟩
  · intro x y
    simp only [truncDist_apply, hd.symm]
  · intro x y z
    simp only [truncDist_apply]
    by_cases hxz : 1 ≤ d x z
    · rw [min_eq_left hxz]
      exact (min_le_left 1 _).trans (hstar.left_le 1 _)
    · by_cases hzy : 1 ≤ d z y
      · rw [min_eq_left hzy]
        exact (min_le_left 1 _).trans (hstar.right_le _ 1)
      · push Not at hxz hzy
        rw [min_eq_right hxz.le, min_eq_right hzy.le]
        exact (min_le_right 1 _).trans (hd.triangle x y z)

/-- The truncation $\tilde{d}^\star = \min\{1, d^\star\}$ induces the same topology on $X$ as
$d^\star$. -/
theorem inducedTopology_truncDist_eq {X : Type*} (d : X → X → ℝ≥0) :
    StarMetric.inducedTopology (truncDist d) = StarMetric.inducedTopology d := by
  have hball_eq : ∀ (a : X) {r : ℝ}, 0 < r → r < 1 →
      StarMetric.ball (truncDist d) a r = StarMetric.ball d a r := by
    intro a r _ hr1
    ext y
    simp only [StarMetric.mem_ball_iff, truncDist_apply, NNReal.coe_min, NNReal.coe_one,
      min_lt_iff, not_lt.mpr hr1.le, false_or]
  ext U
  simp only [StarMetric.isOpen_inducedTopology_iff]
  refine forall₂_congr fun a _ ↦ ?_
  constructor
  · rintro ⟨r, hr, hsub⟩
    let r' := min (r / 2) (1 / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (by norm_num)
    refine ⟨r', hr', ?_⟩
    rw [← hball_eq a hr' (lt_of_le_of_lt (min_le_right _ _) (by norm_num))]
    exact (StarMetric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr).le)).trans hsub
  · rintro ⟨r, hr, hsub⟩
    let r' := min (r / 2) (1 / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (by norm_num)
    refine ⟨r', hr', ?_⟩
    rw [hball_eq a hr' (lt_of_le_of_lt (min_le_right _ _) (by norm_num))]
    exact (StarMetric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr).le)).trans hsub

/-- The disjoint union $\star$-metric $d_q^\star$ on $\bigoplus_{\alpha \in A} X_\alpha$
taking $d_\alpha^\star(x, y)$ within each summand $X_\alpha$ and $1$ across distinct
summands. -/
noncomputable def sigmaStarDist {A : Type*} {X : A → Type*} (d : ∀ α, X α → X α → ℝ≥0)
    (p q : (α : A) × X α) : ℝ≥0 := by
  classical
  exact if h : p.1 = q.1 then d p.1 p.2 (h ▸ q.2) else 1

/-- Unfolding lemma for `sigmaStarDist`. -/
lemma sigmaStarDist_def {A : Type*} {X : A → Type*} (d : ∀ α, X α → X α → ℝ≥0)
    (p q : (α : A) × X α) :
    sigmaStarDist d p q =
      by classical exact if h : p.1 = q.1 then d p.1 p.2 (h ▸ q.2) else 1 := by
  unfold sigmaStarDist
  rfl

/-- Evaluation lemma for `sigmaStarDist` on points in the same summand. -/
@[simp, grind =]
lemma sigmaStarDist_mk_same {A : Type*} {X : A → Type*} {d : ∀ α, X α → X α → ℝ≥0}
    (α : A) (x y : X α) :
    sigmaStarDist d ⟨α, x⟩ ⟨α, y⟩ = d α x y := by
  unfold sigmaStarDist
  simp

/-- Evaluation lemma for `sigmaStarDist` on points in distinct summands. -/
@[simp]
lemma sigmaStarDist_mk_of_ne {A : Type*} {X : A → Type*} {d : ∀ α, X α → X α → ℝ≥0}
    {α β : A} (h : α ≠ β) (x : X α) (y : X β) :
    sigmaStarDist d ⟨α, x⟩ ⟨β, y⟩ = 1 := by
  unfold sigmaStarDist
  simp [h]

/-- When each summand $\star$-metric is bounded by $1$, $d_q^\star$ is a $\star$-metric on the
disjoint union $\bigoplus_{\alpha \in A} X_\alpha$. -/
theorem isStarMetric_sigmaStarDist {A : Type*} {X : A → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ α, X α → X α → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ α, StarMetric.IsStarMetric star (d α)) (hbnd : ∀ α x y, d α x y ≤ 1) :
    StarMetric.IsStarMetric star (sigmaStarDist d) := by
  classical
  have hle_one : ∀ p q : (α : A) × X α, sigmaStarDist d p q ≤ 1 := by
    rintro ⟨α, x⟩ ⟨β, y⟩
    by_cases h : α = β
    · subst h; simpa using hbnd α x y
    · simp [h]
  rw [StarMetric.isStarMetric_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, x⟩ ⟨β, y⟩
    by_cases h : α = β
    · subst h; simp [(hd α).eq_zero_iff]
    · simp [h]
  · rintro ⟨α, x⟩ ⟨β, y⟩
    by_cases h : α = β
    · subst h; simp [(hd α).symm x y]
    · simp [h, Ne.symm h]
  · rintro ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩
    by_cases hαγ : α = γ
    · subst hαγ
      by_cases hαβ : α = β
      · subst hαβ; simpa using (hd α).triangle x y z
      · have h2 : sigmaStarDist d ⟨α, z⟩ ⟨β, y⟩ = 1 := sigmaStarDist_mk_of_ne hαβ z y
        rw [h2]; exact (hle_one _ _).trans (hstar.right_le _ 1)
    · have h1 : sigmaStarDist d ⟨α, x⟩ ⟨γ, z⟩ = 1 := sigmaStarDist_mk_of_ne hαγ x z
      rw [h1]; exact (hle_one _ _).trans (hstar.left_le 1 _)

/-- $d_q^\star$ induces the disjoint union topology on $\bigoplus_{\alpha \in A} X_\alpha$. -/
theorem inducedTopology_sigmaStarDist_eq {A : Type*} {X : A → Type*}
    (d : ∀ α, X α → X α → ℝ≥0) :
    StarMetric.inducedTopology (sigmaStarDist d) =
      @instTopologicalSpaceSigma A X (fun α ↦ StarMetric.inducedTopology (d α)) := by
  classical
  let : ∀ α, TopologicalSpace (X α) := fun α ↦ StarMetric.inducedTopology (d α)
  ext U
  rw [StarMetric.isOpen_inducedTopology_iff, isOpen_sigma_iff]
  simp only [StarMetric.isOpen_inducedTopology_iff]
  constructor
  · intro hU α x hx
    rcases hU ⟨α, x⟩ hx with ⟨r, hr, hsub⟩
    let r' := min (r / 2) (1 / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (by norm_num)
    refine ⟨r', hr', fun y hy ↦ hsub ?_⟩
    rw [StarMetric.mem_ball_iff] at hy ⊢
    simpa using lt_of_lt_of_le hy ((min_le_left _ _).trans (half_lt_self hr).le)
  · rintro hU ⟨α, x⟩ hx
    rcases hU α x hx with ⟨r, hr, hsub⟩
    let r' := min (r / 2) (1 / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (by norm_num)
    have hr'_lt_one : r' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨r', hr', fun ⟨β, y⟩ hy ↦ ?_⟩
    rw [StarMetric.mem_ball_iff] at hy
    by_cases hαβ : α = β
    · subst hαβ
      rw [sigmaStarDist_mk_same] at hy
      exact hsub (StarMetric.mem_ball_iff.mpr
        (lt_of_lt_of_le hy ((min_le_left _ _).trans (half_lt_self hr).le)))
    · rw [sigmaStarDist_mk_of_ne hαβ, NNReal.coe_one] at hy
      linarith

/-- A finite disjoint union $\bigoplus_{i=1}^n X_i$ of $1$-bounded $\star$-metric spaces
equipped with $d_q^\star$ is totally bounded if and only if each summand $(X_i, d_i^\star)$ is
totally bounded. -/
theorem isTotallyBounded_sigmaStarDist_iff {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ i, StarMetric.IsStarMetric star (d i)) (hbnd : ∀ i x y, d i x y ≤ 1) :
    IsTotallyBounded (sigmaStarDist d) ↔ ∀ i, IsTotallyBounded (d i) := by
  classical
  constructor
  · intro htb i
    exact isTotallyBounded_of_dist_embed hstar (hd i) (isStarMetric_sigmaStarDist hstar hd hbnd)
      (Sigma.mk i) (fun x y ↦ sigmaStarDist_mk_same i x y) htb
  · intro htb ε hε
    choose F hF using fun i ↦ htb i ε hε
    refine ⟨Finset.univ.biUnion fun i ↦ (F i).map ⟨Sigma.mk i, sigma_mk_injective⟩, ?_⟩
    rintro ⟨i, x⟩
    rcases hF i x with ⟨y, hyF, hyball⟩
    refine ⟨⟨i, y⟩, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_map.mpr ⟨y, hyF, rfl⟩⟩, ?_⟩
    rw [StarMetric.mem_ball_iff] at hyball ⊢
    simpa using hyball

end TruncationAndDisjointUnion

end Papers.arxiv_2111_14752
