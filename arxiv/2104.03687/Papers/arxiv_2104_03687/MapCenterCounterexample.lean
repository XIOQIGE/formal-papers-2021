module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Nonexpansive fixed point
   theorems for primitive uniform spaces", arXiv:2104.03687 (v1),
   https://arxiv.org/abs/2104.03687. Dedicated to the public domain (2021) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Papers.arxiv_2104_03687.Defs

/-!
# Counterexample to Convexity of Mapping Centers in Primitive Uniform Spaces

This module formalizes a concrete counterexample on $\mathbb{R} \times \mathbb{R}$ showing that
the third claim of Lemma 13 (``, lines 237–239 of
`main.tex`, `arXiv:2104.03687v1`) does not hold without additional
compatibility assumptions on the primitive uniformity $\mathcal{B}$, even when $\mathcal{B}$ is
downward-directed and consists of reflexive, symmetric entourages with convex point balls. All
results are proved under standard Lean axioms inside `namespace Papers.arxiv_2104_03687`.
-/

public section

namespace Papers.arxiv_2104_03687

open UniformSpace

private lemma mem_mapCenter_iff_sInter_subset {X : Type*} {ℬ : Set (Set (X × X))}
    {Y : Set X} {F : Y → Set Y} {x : X} :
    x ∈ mapCenter ℬ F ↔
      ⋂₀ pointMapCoveringEntourages ℬ F x ⊆ ⋂₀ mapCoveringEntourages ℬ F := by
  refine ⟨fun h ↦ (isMapCentralPoint_iff.mp (mem_mapCenter.mp h)).symm.subset, fun h ↦ ?_⟩
  exact mem_mapCenter.mpr (isMapCentralPoint_iff.mpr (Set.Subset.antisymm
    (Set.sInter_subset_sInter fun _ ⟨hB, n, hn⟩ ↦ ⟨hB, n, x, hn⟩) h))

private lemma univ_mem_pointMapCoveringEntourages {X : Type*} {ℬ : Set (Set (X × X))}
    (hℬ : IsPrimitiveUniformity ℬ) {Y : Set X} (F : Y → Set Y) (x : X) :
    Set.univ ∈ pointMapCoveringEntourages ℬ F x :=
  ⟨isPrimitiveUniformity_iff.mp hℬ, 0, by rw [entouragePointBall_univ]; exact Set.subset_univ _⟩

private lemma pointMapCoveringEntourages_subset_mapCoveringEntourages {X : Type*}
    (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) (x : X) :
    pointMapCoveringEntourages ℬ F x ⊆ mapCoveringEntourages ℬ F :=
  fun _ ⟨hB, n, hn⟩ ↦ ⟨hB, n, x, hn⟩

/-! ### Upward Shift on a Vertical Ray -/

/-- Closed upward vertical ray $\{(0, y) \in \mathbb{R} \times \mathbb{R} \mid 1 \le y\}$. -/
@[expose] def verticalRay : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ 1 ≤ p.2}

lemma verticalRay_def : verticalRay = {p : ℝ × ℝ | p.1 = 0 ∧ 1 ≤ p.2} := rfl

@[simp, grind =]
lemma mem_verticalRay {p : ℝ × ℝ} : p ∈ verticalRay ↔ p.1 = 0 ∧ 1 ≤ p.2 := Iff.rfl

/-- The vertical ray `verticalRay` is nonempty. -/
theorem verticalRay_nonempty : verticalRay.Nonempty := ⟨(0, 1), ⟨rfl, le_rfl⟩⟩

/-- Upward unit-shift correspondence on `verticalRay` sending $(0, y)$ to $\{(0, y + 1)\}$. -/
@[expose] def verticalShiftMap : verticalRay → Set verticalRay :=
  fun y ↦ {⟨(0, y.1.2 + 1), ⟨rfl, by linarith [y.2.2]⟩⟩}

lemma verticalShiftMap_def :
    verticalShiftMap = fun y : verticalRay ↦ {⟨(0, y.1.2 + 1), ⟨rfl, by linarith [y.2.2]⟩⟩} :=
  rfl

@[simp, grind =]
lemma verticalShiftMap_apply (y : verticalRay) :
    verticalShiftMap y = {⟨(0, y.1.2 + 1), ⟨rfl, by linarith [y.2.2]⟩⟩} := rfl

/-- The upward shift `verticalShiftMap` is a multivalued mapping on `verticalRay`. -/
theorem isMultivaluedMap_verticalShiftMap : IsMultivaluedMap verticalShiftMap :=
  fun y ↦ ⟨⟨(0, y.1.2 + 1), ⟨rfl, by linarith [y.2.2]⟩⟩, Set.mem_singleton _⟩

/-- For every $n \in \mathbb{N}$, the $n$-th ambient subspace iterate of `verticalShiftMap` equals
$\{(0, y) \in \mathbb{R} \times \mathbb{R} \mid n + 1 \le y\}$. -/
theorem iterSubspaceSet_verticalShiftMap (n : ℕ) :
    iterSubspaceSet verticalShiftMap n = {p : ℝ × ℝ | p.1 = 0 ∧ (n : ℝ) + 1 ≤ p.2} := by
  induction n with
  | zero => rw [iterSubspaceSet_zero, verticalRay_def]; simp
  | succ k ih =>
    ext p; rw [iterSubspaceSet_succ]
    simp only [Set.mem_image, mem_multivaluedImage, verticalShiftMap_apply,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      have hu_mem : u.1 ∈ iterSubspaceSet verticalShiftMap k := ⟨u, hu, rfl⟩
      rw [ih] at hu_mem; refine ⟨rfl, ?_⟩; push_cast; linarith [hu_mem.2]
    · rintro ⟨hp1, hpk⟩
      have hq_mem : (0, p.2 - 1) ∈ iterSubspaceSet verticalShiftMap k := by
        rw [ih]; refine ⟨rfl, ?_⟩; push_cast at hpk; linarith
      rcases hq_mem with ⟨u, hu, hu_eq⟩
      refine ⟨⟨(0, u.1.2 + 1), ⟨rfl, by linarith [u.2.2]⟩⟩, ⟨u, hu, rfl⟩, ?_⟩
      ext <;> simp [hp1, congrArg Prod.snd hu_eq]

/-- Every point $(0, y)$ in the $n$-th ambient subspace iterate of `verticalShiftMap` satisfies
$n + 1 \le y$. -/
theorem le_of_mem_iterSubspaceSet_verticalShiftMap {n : ℕ} {y : ℝ}
    (hy : (0, y) ∈ iterSubspaceSet verticalShiftMap n) : (n : ℝ) + 1 ≤ y := by
  rw [iterSubspaceSet_verticalShiftMap] at hy; exact hy.2

/-! ### Symmetric Convex-Wedge Primitive Uniformity -/

/-- Right convex wedge in $\mathbb{R} \times \mathbb{R}$ with apex $(1, 0)$ and lower boundary slope
$-(k + 1)$ over $[0, 1]$, containing the ray $\{(0, y) \mid k + 1 \le y\}$. -/
@[expose] def rightRayWedge (k : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (1 - p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (p.1 = 1 → p.2 = 0)}

lemma rightRayWedge_def (k : ℕ) :
    rightRayWedge k =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (1 - p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (p.1 = 1 → p.2 = 0)} :=
  rfl

@[simp, grind =]
lemma mem_rightRayWedge {k : ℕ} {p : ℝ × ℝ} :
    p ∈ rightRayWedge k ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (1 - p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (p.1 = 1 → p.2 = 0) := Iff.rfl

/-- Left convex wedge in $\mathbb{R} \times \mathbb{R}$ with apex $(-1, 0)$ and lower boundary slope
$k + 1$ over $[-1, 0]$, containing the ray $\{(0, y) \mid k + 1 \le y\}$. -/
@[expose] def leftRayWedge (k : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ (1 + p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (p.1 = -1 → p.2 = 0)}

lemma leftRayWedge_def (k : ℕ) :
    leftRayWedge k =
      {p : ℝ × ℝ |
        -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ (1 + p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (p.1 = -1 → p.2 = 0)} := rfl

@[simp, grind =]
lemma mem_leftRayWedge {k : ℕ} {p : ℝ × ℝ} :
    p ∈ leftRayWedge k ↔
      -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ (1 + p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (p.1 = -1 → p.2 = 0) := Iff.rfl

/-- Symmetric equivalence-relation entourage identifying all points of `rightRayWedge k`. -/
@[expose] def rightWedgeEntourage (k : ℕ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  Set.diagonal (ℝ × ℝ) ∪ rightRayWedge k ×ˢ rightRayWedge k

lemma rightWedgeEntourage_def (k : ℕ) :
    rightWedgeEntourage k = Set.diagonal (ℝ × ℝ) ∪ rightRayWedge k ×ˢ rightRayWedge k := rfl

@[simp, grind =]
lemma mem_rightWedgeEntourage {k : ℕ} {p : (ℝ × ℝ) × (ℝ × ℝ)} :
    p ∈ rightWedgeEntourage k ↔ p.1 = p.2 ∨ p.1 ∈ rightRayWedge k ∧ p.2 ∈ rightRayWedge k := by
  simp [rightWedgeEntourage]

/-- Symmetric equivalence-relation entourage identifying all points of `leftRayWedge k`. -/
@[expose] def leftWedgeEntourage (k : ℕ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  Set.diagonal (ℝ × ℝ) ∪ leftRayWedge k ×ˢ leftRayWedge k

lemma leftWedgeEntourage_def (k : ℕ) :
    leftWedgeEntourage k = Set.diagonal (ℝ × ℝ) ∪ leftRayWedge k ×ˢ leftRayWedge k := rfl

@[simp, grind =]
lemma mem_leftWedgeEntourage {k : ℕ} {p : (ℝ × ℝ) × (ℝ × ℝ)} :
    p ∈ leftWedgeEntourage k ↔ p.1 = p.2 ∨ p.1 ∈ leftRayWedge k ∧ p.2 ∈ leftRayWedge k := by
  simp [leftWedgeEntourage]

/-- Primitive uniformity on $\mathbb{R} \times \mathbb{R}$ consisting of all right and left wedge
equivalence entourages together with `Set.univ`. -/
@[expose] def wedgePrimitiveBase : Set (Set ((ℝ × ℝ) × (ℝ × ℝ))) :=
  (⋃ k : ℕ, {rightWedgeEntourage k}) ∪ (⋃ k : ℕ, {leftWedgeEntourage k}) ∪ {Set.univ}

lemma wedgePrimitiveBase_def :
    wedgePrimitiveBase =
      (⋃ k : ℕ, {rightWedgeEntourage k}) ∪ (⋃ k : ℕ, {leftWedgeEntourage k}) ∪ {Set.univ} := rfl

@[simp, grind =]
lemma mem_wedgePrimitiveBase_iff {B : Set ((ℝ × ℝ) × (ℝ × ℝ))} :
    B ∈ wedgePrimitiveBase ↔
      (∃ k : ℕ, B = rightWedgeEntourage k) ∨
        (∃ k : ℕ, B = leftWedgeEntourage k) ∨ B = Set.univ := by
  simp only [wedgePrimitiveBase, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]; tauto

/-- Every `rightWedgeEntourage k` belongs to `wedgePrimitiveBase`. -/
lemma rightWedgeEntourage_mem_wedgePrimitiveBase (k : ℕ) :
    rightWedgeEntourage k ∈ wedgePrimitiveBase := mem_wedgePrimitiveBase_iff.mpr (Or.inl ⟨k, rfl⟩)

/-- Every `leftWedgeEntourage k` belongs to `wedgePrimitiveBase`. -/
lemma leftWedgeEntourage_mem_wedgePrimitiveBase (k : ℕ) :
    leftWedgeEntourage k ∈ wedgePrimitiveBase :=
  mem_wedgePrimitiveBase_iff.mpr (Or.inr (Or.inl ⟨k, rfl⟩))

/-- The universal relation belongs to `wedgePrimitiveBase`. -/
lemma univ_mem_wedgePrimitiveBase : (Set.univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) ∈ wedgePrimitiveBase :=
  mem_wedgePrimitiveBase_iff.mpr (Or.inr (Or.inr rfl))

private lemma diagonal_union_prod_mono {X : Type*} {S T : Set X} (h : S ⊆ T) :
    Set.diagonal X ∪ S ×ˢ S ⊆ Set.diagonal X ∪ T ×ˢ T :=
  Set.union_subset_union_right _ (Set.prod_mono h h)

private lemma isEntourage_diagonal_union_prod {X : Type*} (S : Set X) :
    IsEntourage (Set.diagonal X ∪ S ×ˢ S) := isEntourage_diagonal.mono Set.subset_union_left

private lemma entourageSymm_diagonal_union_prod {X : Type*} (S : Set X) :
    entourageSymm (Set.diagonal X ∪ S ×ˢ S) = Set.diagonal X ∪ S ×ˢ S := by
  ext ⟨x, y⟩; simp only [mem_entourageSymm, Set.mem_union, Set.mem_diagonal_iff, Set.mem_prod]
  rw [eq_comm (a := y) (b := x), and_comm]

private lemma entouragePointBall_diagonal_union_prod_of_mem {X : Type*} {S : Set X} {s : X}
    (hs : s ∈ S) : entouragePointBall (Set.diagonal X ∪ S ×ˢ S) s = S := by
  ext y; simp only [mem_entouragePointBall, Set.mem_union, Set.mem_diagonal_iff, Set.mem_prod, hs,
    true_and]; exact ⟨fun h ↦ h.elim (fun hsy ↦ hsy ▸ hs) id, Or.inr⟩

private lemma entouragePointBall_diagonal_union_prod_of_notMem {X : Type*} {S : Set X} {s : X}
    (hs : s ∉ S) : entouragePointBall (Set.diagonal X ∪ S ×ˢ S) s = {s} := by
  ext y; simp only [mem_entouragePointBall, Set.mem_union, Set.mem_diagonal_iff, Set.mem_prod, hs,
    false_and, or_false, Set.mem_singleton_iff, eq_comm]

private lemma convex_entouragePointBall_diagonal_union_prod {S : Set (ℝ × ℝ)}
    (hS : Convex ℝ S) (s : ℝ × ℝ) :
    Convex ℝ (entouragePointBall (Set.diagonal (ℝ × ℝ) ∪ S ×ˢ S) s) := by
  by_cases hs : s ∈ S
  · rwa [entouragePointBall_diagonal_union_prod_of_mem hs]
  · rw [entouragePointBall_diagonal_union_prod_of_notMem hs]; exact convex_singleton s

private lemma convex_rayWedge_aux (s : ℝ) (k : ℕ) :
    Convex ℝ {p : ℝ × ℝ |
      0 ≤ s * p.1 ∧ s * p.1 ≤ 1 ∧ (1 - s * p.1) * ((k : ℝ) + 1) ≤ p.2 ∧ (s * p.1 = 1 →
        p.2 = 0)} := by
  rintro p ⟨hp0, hp1, hpk, hp_apex⟩ q ⟨hq0, hq1, hqk, hq_apex⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hsab : s * (a * p.1 + b * q.1) = a * (s * p.1) + b * (s * q.1) := by ring
  refine ⟨by rw [hsab]; nlinarith, by rw [hsab]; nlinarith, ?_, ?_⟩
  · have hlin : 1 - s * (a * p.1 + b * q.1) = a * (1 - s * p.1) + b * (1 - s * q.1) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; ring
    rw [hlin, right_distrib]; nlinarith
  · intro hsum1
    have h0 : a * (1 - s * p.1) = 0 ∧ b * (1 - s * q.1) = 0 := by
      have := mul_nonneg ha (by linarith : 0 ≤ 1 - s * p.1)
      have := mul_nonneg hb (by linarith : 0 ≤ 1 - s * q.1); constructor <;> linarith
    have hap2 : a * p.2 = 0 :=
      (mul_eq_zero.mp h0.1).elim (fun h ↦ by simp [h]) (fun h ↦ by rw [hp_apex (by linarith),
        mul_zero])
    have hbq2 : b * q.2 = 0 :=
      (mul_eq_zero.mp h0.2).elim (fun h ↦ by simp [h]) (fun h ↦ by rw [hq_apex (by linarith),
        mul_zero])
    linarith

/-- Every right wedge `rightRayWedge k` is convex over $\mathbb{R}$. -/
theorem convex_rightRayWedge (k : ℕ) : Convex ℝ (rightRayWedge k) := by
  convert convex_rayWedge_aux 1 k using 2; ext p; simp

/-- Every left wedge `leftRayWedge k` is convex over $\mathbb{R}$. -/
theorem convex_leftRayWedge (k : ℕ) : Convex ℝ (leftRayWedge k) := by
  convert convex_rayWedge_aux (-1) k using 2
  ext p; simp only [neg_one_mul]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by convert h3 using 2; ring,
    fun h ↦ h4 (by linarith)⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith,
    by convert h3 using 2; ring, fun h ↦ h4 (by linarith)⟩⟩

/-- The family `wedgePrimitiveBase` is a primitive uniformity on $\mathbb{R} \times \mathbb{R}$. -/
theorem isPrimitiveUniformity_wedgePrimitiveBase : IsPrimitiveUniformity wedgePrimitiveBase :=
  isPrimitiveUniformity_iff.mpr univ_mem_wedgePrimitiveBase

/-- Every relation in `wedgePrimitiveBase` is a reflexive entourage on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isEntourage_of_mem_wedgePrimitiveBase : ∀ B ∈ wedgePrimitiveBase, IsEntourage B := by
  intro B hB
  rcases mem_wedgePrimitiveBase_iff.mp hB with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  exacts [isEntourage_diagonal_union_prod _, isEntourage_diagonal_union_prod _, isEntourage_univ]

/-- Every relation in `wedgePrimitiveBase` is symmetric under `entourageSymm`. -/
theorem entourageSymm_eq_of_mem_wedgePrimitiveBase :
    ∀ B ∈ wedgePrimitiveBase, entourageSymm B = B := by
  intro B hB
  rcases mem_wedgePrimitiveBase_iff.mp hB with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  exacts [entourageSymm_diagonal_union_prod _, entourageSymm_diagonal_union_prod _,
    entourageSymm_univ]

/-- Every relation in `wedgePrimitiveBase` has convex point balls over $\mathbb{R}$ at every point
of $\mathbb{R} \times \mathbb{R}$. -/
theorem convex_entouragePointBall_wedgePrimitiveBase :
    ∀ B ∈ wedgePrimitiveBase, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s) := by
  intro B hB s
  rcases mem_wedgePrimitiveBase_iff.mp hB with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  exacts [convex_entouragePointBall_diagonal_union_prod (convex_rightRayWedge k) s,
    convex_entouragePointBall_diagonal_union_prod (convex_leftRayWedge k) s,
    by rw [entouragePointBall_univ]; exact convex_univ]

/-! ### Non-Convexity of the Mapping Center -/

private lemma eq_one_zero_of_forall_mem_rightRayWedge {p : ℝ × ℝ}
    (hp : ∀ k : ℕ, p ∈ rightRayWedge k) : p = (1, 0) := by
  rcases mem_rightRayWedge.mp (hp 0) with ⟨_, hp1_le, _, hp_apex⟩
  have hp1 : p.1 = 1 := by
    by_contra hne; obtain ⟨k, hk⟩ := exists_nat_gt (p.2 / (1 - p.1))
    have hmul := (div_lt_iff₀ (sub_pos.mpr (lt_of_le_of_ne hp1_le hne))).mp hk
    have := (mem_rightRayWedge.mp (hp k)).2.2.1; nlinarith
  exact Prod.ext hp1 (hp_apex hp1)

private lemma eq_neg_one_zero_of_forall_mem_leftRayWedge {p : ℝ × ℝ}
    (hp : ∀ k : ℕ, p ∈ leftRayWedge k) : p = (-1, 0) := by
  rcases mem_leftRayWedge.mp (hp 0) with ⟨hp1_ge, _, _, hp_apex⟩
  have hp1 : p.1 = -1 := by
    by_contra hne; have hpos : 0 < 1 + p.1 := by linarith [lt_of_le_of_ne hp1_ge (Ne.symm hne)]
    obtain ⟨k, hk⟩ := exists_nat_gt (p.2 / (1 + p.1))
    have hmul := (div_lt_iff₀ hpos).mp hk; have := (mem_leftRayWedge.mp (hp k)).2.2.1; nlinarith
  exact Prod.ext hp1 (hp_apex hp1)

/-- The countable intersection of all right wedge entourages equals the diagonal of
$\mathbb{R} \times \mathbb{R}$. -/
theorem iInter_rightWedgeEntourage :
    (⋂ k : ℕ, rightWedgeEntourage k) = Set.diagonal (ℝ × ℝ) := by
  ext ⟨p, q⟩; simp only [Set.mem_iInter, mem_rightWedgeEntourage, Set.mem_diagonal_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ Or.inl h⟩; by_contra hne
  exact hne ((eq_one_zero_of_forall_mem_rightRayWedge fun k ↦ ((h k).resolve_left hne).1).trans
    (eq_one_zero_of_forall_mem_rightRayWedge fun k ↦ ((h k).resolve_left hne).2).symm)

/-- The countable intersection of all left wedge entourages equals the diagonal of
$\mathbb{R} \times \mathbb{R}$. -/
theorem iInter_leftWedgeEntourage :
    (⋂ k : ℕ, leftWedgeEntourage k) = Set.diagonal (ℝ × ℝ) := by
  ext ⟨p, q⟩; simp only [Set.mem_iInter, mem_leftWedgeEntourage, Set.mem_diagonal_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ Or.inl h⟩; by_contra hne
  exact hne ((eq_neg_one_zero_of_forall_mem_leftRayWedge fun k ↦ ((h k).resolve_left hne).1).trans
    (eq_neg_one_zero_of_forall_mem_leftRayWedge fun k ↦ ((h k).resolve_left hne).2).symm)

private lemma iterSubspaceSet_subset_rightRayWedge {m k : ℕ} (hk : k ≤ m) :
    iterSubspaceSet verticalShiftMap m ⊆ rightRayWedge k := by
  rw [iterSubspaceSet_verticalShiftMap]; rintro ⟨x, y⟩ ⟨rfl, hy⟩
  have hk' : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
  exact ⟨le_rfl, zero_le_one, by linarith, fun h01 ↦ by norm_num at h01⟩

private lemma iterSubspaceSet_subset_leftRayWedge {m k : ℕ} (hk : k ≤ m) :
    iterSubspaceSet verticalShiftMap m ⊆ leftRayWedge k := by
  rw [iterSubspaceSet_verticalShiftMap]; rintro ⟨x, y⟩ ⟨rfl, hy⟩
  have hk' : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
  exact ⟨by norm_num, le_rfl, by linarith, fun h01 ↦ by norm_num at h01⟩

private lemma rightWedgeEntourage_mem_pointMapCoveringEntourages_one_zero_of_subset
    {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))} (hsub : wedgePrimitiveBase ⊆ ℬ) (k : ℕ) :
    rightWedgeEntourage k ∈ pointMapCoveringEntourages ℬ verticalShiftMap (1, 0) := by
  refine ⟨hsub (rightWedgeEntourage_mem_wedgePrimitiveBase k), k, ?_⟩
  rw [rightWedgeEntourage_def, entouragePointBall_diagonal_union_prod_of_mem
    (by rw [mem_rightRayWedge]; norm_num : ((1 : ℝ), (0 : ℝ)) ∈ rightRayWedge k)]
  exact iterSubspaceSet_subset_rightRayWedge le_rfl

private lemma leftWedgeEntourage_mem_pointMapCoveringEntourages_neg_one_zero_of_subset
    {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))} (hsub : wedgePrimitiveBase ⊆ ℬ) (k : ℕ) :
    leftWedgeEntourage k ∈ pointMapCoveringEntourages ℬ verticalShiftMap (-1, 0) := by
  refine ⟨hsub (leftWedgeEntourage_mem_wedgePrimitiveBase k), k, ?_⟩
  rw [leftWedgeEntourage_def, entouragePointBall_diagonal_union_prod_of_mem
    (by rw [mem_leftRayWedge]; norm_num : ((-1 : ℝ), (0 : ℝ)) ∈ leftRayWedge k)]
  exact iterSubspaceSet_subset_leftRayWedge le_rfl

private lemma notMem_iterSubspaceSet_of_notMem_ball_zero {S : Set (ℝ × ℝ)}
    (h00 : ((0 : ℝ), (0 : ℝ)) ∉ S) {n : ℕ} :
    ¬ iterSubspaceSet verticalShiftMap n ⊆
      entouragePointBall (Set.diagonal (ℝ × ℝ) ∪ S ×ˢ S) (0, 0) := by
  rw [entouragePointBall_diagonal_union_prod_of_notMem h00]; intro hsub
  have hpt : ((0 : ℝ), (n : ℝ) + 1) ∈ iterSubspaceSet verticalShiftMap n := by
    rw [iterSubspaceSet_verticalShiftMap]; exact ⟨rfl, le_rfl⟩
  have h2 : (n : ℝ) + 1 = 0 := congrArg Prod.snd (Set.mem_singleton_iff.mp (hsub hpt))
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

private lemma mem_mapCenter_of_iInter_eq_diagonal {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))}
    (hEnt : ∀ B ∈ ℬ, IsEntourage B) {x : ℝ × ℝ} {U : ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hU_inter : (⋂ k : ℕ, U k) = Set.diagonal (ℝ × ℝ))
    (hU_mem : ∀ k : ℕ, U k ∈ pointMapCoveringEntourages ℬ verticalShiftMap x) :
    x ∈ mapCenter ℬ verticalShiftMap := by
  rw [mem_mapCenter_iff_sInter_subset]
  refine Set.Subset.trans ?_ (Set.subset_sInter fun B hB ↦
    isEntourage_iff.mp (hEnt B (mem_mapCoveringEntourages.mp hB).1))
  rw [← hU_inter]
  exact Set.subset_iInter fun k ↦ Set.sInter_subset_of_mem (hU_mem k)

private lemma mem_mapCenter_one_zero_of_subset {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))}
    (hsub : wedgePrimitiveBase ⊆ ℬ) (hEnt : ∀ B ∈ ℬ, IsEntourage B) :
    (1, 0) ∈ mapCenter ℬ verticalShiftMap :=
  mem_mapCenter_of_iInter_eq_diagonal hEnt iInter_rightWedgeEntourage
    (rightWedgeEntourage_mem_pointMapCoveringEntourages_one_zero_of_subset hsub)

private lemma mem_mapCenter_neg_one_zero_of_subset {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))}
    (hsub : wedgePrimitiveBase ⊆ ℬ) (hEnt : ∀ B ∈ ℬ, IsEntourage B) :
    (-1, 0) ∈ mapCenter ℬ verticalShiftMap :=
  mem_mapCenter_of_iInter_eq_diagonal hEnt iInter_leftWedgeEntourage
    (leftWedgeEntourage_mem_pointMapCoveringEntourages_neg_one_zero_of_subset hsub)

private lemma notMem_mapCenter_zero_of_subset {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))}
    (hsub : wedgePrimitiveBase ⊆ ℬ)
    (hcov0 : pointMapCoveringEntourages ℬ verticalShiftMap (0, 0) = {Set.univ}) :
    (0, 0) ∉ mapCenter ℬ verticalShiftMap := by
  intro hmem
  have h_sInter : ⋂₀ mapCoveringEntourages ℬ verticalShiftMap = Set.univ := by
    rw [isMapCentralPoint_iff.mp (mem_mapCenter.mp hmem), hcov0, Set.sInter_singleton]
  have hdiag : ⋂₀ mapCoveringEntourages ℬ verticalShiftMap ⊆ Set.diagonal (ℝ × ℝ) := by
    rw [← iInter_rightWedgeEntourage]
    exact Set.subset_iInter fun k ↦ Set.sInter_subset_of_mem
      (pointMapCoveringEntourages_subset_mapCoveringEntourages ℬ verticalShiftMap (1, 0)
        (rightWedgeEntourage_mem_pointMapCoveringEntourages_one_zero_of_subset hsub k))
  rw [h_sInter] at hdiag
  have h01 : (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) ∈ Set.diagonal (ℝ × ℝ) :=
    hdiag (Set.mem_univ _)
  norm_num at h01

private lemma not_convex_mapCenter_of_subset {ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))}
    (hsub : wedgePrimitiveBase ⊆ ℬ) (hEnt : ∀ B ∈ ℬ, IsEntourage B)
    (hcov0 : pointMapCoveringEntourages ℬ verticalShiftMap (0, 0) = {Set.univ}) :
    ¬ Convex ℝ (mapCenter ℬ verticalShiftMap) := by
  intro hconv
  have hmid := hconv (mem_mapCenter_one_zero_of_subset hsub hEnt)
    (mem_mapCenter_neg_one_zero_of_subset hsub hEnt)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)) =
      ((0 : ℝ), (0 : ℝ)) := by ext <;> norm_num
  rw [heq] at hmid
  exact notMem_mapCenter_zero_of_subset hsub hcov0 hmid

/-- The right apex $(1, 0)$ belongs to the mapping center
`mapCenter wedgePrimitiveBase verticalShiftMap`. -/
theorem mem_mapCenter_wedgePrimitiveBase_one_zero :
    (1, 0) ∈ mapCenter wedgePrimitiveBase verticalShiftMap :=
  mem_mapCenter_one_zero_of_subset Set.Subset.rfl isEntourage_of_mem_wedgePrimitiveBase

/-- The left apex $(-1, 0)$ belongs to the mapping center
`mapCenter wedgePrimitiveBase verticalShiftMap`. -/
theorem mem_mapCenter_wedgePrimitiveBase_neg_one_zero :
    (-1, 0) ∈ mapCenter wedgePrimitiveBase verticalShiftMap :=
  mem_mapCenter_neg_one_zero_of_subset Set.Subset.rfl isEntourage_of_mem_wedgePrimitiveBase

/-- At the origin $(0, 0)$, the only relation in `wedgePrimitiveBase` whose point ball covers an
iterate of `verticalShiftMap` is `Set.univ`. -/
theorem pointMapCoveringEntourages_wedgePrimitiveBase_zero :
    pointMapCoveringEntourages wedgePrimitiveBase verticalShiftMap (0, 0) = {Set.univ} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (univ_mem_pointMapCoveringEntourages isPrimitiveUniformity_wedgePrimitiveBase
      verticalShiftMap (0, 0)))
  rintro B ⟨hB_base, n, hn⟩
  rcases mem_wedgePrimitiveBase_iff.mp hB_base with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  exacts [False.elim (notMem_iterSubspaceSet_of_notMem_ball_zero
      (by rintro ⟨_, _, hk, _⟩; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) hn),
    False.elim (notMem_iterSubspaceSet_of_notMem_ball_zero
      (by rintro ⟨_, _, hk, _⟩; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) hn),
    Set.mem_singleton _]

/-- The midpoint $(0, 0)$ of $(1, 0)$ and $(-1, 0)$ does not belong to
`mapCenter wedgePrimitiveBase verticalShiftMap`. -/
theorem notMem_mapCenter_wedgePrimitiveBase_zero :
    (0, 0) ∉ mapCenter wedgePrimitiveBase verticalShiftMap :=
  notMem_mapCenter_zero_of_subset Set.Subset.rfl pointMapCoveringEntourages_wedgePrimitiveBase_zero

/-- The mapping center `mapCenter wedgePrimitiveBase verticalShiftMap` is not convex over
$\mathbb{R}$. -/
theorem not_convex_mapCenter_wedgePrimitiveBase :
    ¬ Convex ℝ (mapCenter wedgePrimitiveBase verticalShiftMap) :=
  not_convex_mapCenter_of_subset Set.Subset.rfl isEntourage_of_mem_wedgePrimitiveBase
    pointMapCoveringEntourages_wedgePrimitiveBase_zero

/-- Intersecting `mapCenter wedgePrimitiveBase verticalShiftMap` with the convex ambient space
`Set.univ` is not convex over $\mathbb{R}$. -/
theorem not_convex_mapCenter_inter_univ_wedgePrimitiveBase :
    ¬ Convex ℝ (mapCenter wedgePrimitiveBase verticalShiftMap ∩ Set.univ) := by
  rw [Set.inter_univ]; exact not_convex_mapCenter_wedgePrimitiveBase

/-- Counterexample in the real vector space $\mathbb{R} \times \mathbb{R}$ showing that a primitive
uniformity $\mathcal{B}$ of reflexive, symmetric entourages with convex point balls and a
multivalued mapping $F : Y \to \mathcal{P}(Y)$ on a nonempty subset $Y$ need not have a convex
mapping center $c_{\mathcal{B}}(F)$. -/
theorem exists_primitive_symmetric_convex_counterexample_convex_mapCenter :
    ∃ (ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))) (Y : Set (ℝ × ℝ)) (F : Y → Set Y),
      IsPrimitiveUniformity ℬ ∧
      Convex ℝ (Set.univ : Set (ℝ × ℝ)) ∧
      Y.Nonempty ∧
      IsMultivaluedMap F ∧
      (∀ B ∈ ℬ, IsEntourage B) ∧
      (∀ B ∈ ℬ, entourageSymm B = B) ∧
      (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s)) ∧
      (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s ∩ Set.univ)) ∧
      ¬ Convex ℝ (mapCenter ℬ F) ∧
      ¬ Convex ℝ (mapCenter ℬ F ∩ Set.univ) :=
  ⟨wedgePrimitiveBase, verticalRay, verticalShiftMap,
    isPrimitiveUniformity_wedgePrimitiveBase, convex_univ, verticalRay_nonempty,
    isMultivaluedMap_verticalShiftMap, isEntourage_of_mem_wedgePrimitiveBase,
    entourageSymm_eq_of_mem_wedgePrimitiveBase, convex_entouragePointBall_wedgePrimitiveBase,
    fun B hB s ↦ by rw [Set.inter_univ]; exact convex_entouragePointBall_wedgePrimitiveBase B hB s,
    not_convex_mapCenter_wedgePrimitiveBase, not_convex_mapCenter_inter_univ_wedgePrimitiveBase⟩

/-! ### Strengthening: Downward-Directed Filter Base Counterexample -/

/-- Symmetric equivalence-relation entourage identifying all points of the $m$-th vertical ray
iterate `iterSubspaceSet verticalShiftMap m`. -/
@[expose] def verticalRayEntourage (m : ℕ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  Set.diagonal (ℝ × ℝ) ∪ iterSubspaceSet verticalShiftMap m ×ˢ iterSubspaceSet verticalShiftMap m

lemma verticalRayEntourage_def (m : ℕ) :
    verticalRayEntourage m =
      Set.diagonal (ℝ × ℝ) ∪
        iterSubspaceSet verticalShiftMap m ×ˢ iterSubspaceSet verticalShiftMap m := rfl

@[simp, grind =]
lemma mem_verticalRayEntourage {m : ℕ} {p : (ℝ × ℝ) × (ℝ × ℝ)} :
    p ∈ verticalRayEntourage m ↔
      p.1 = p.2 ∨
        p.1 ∈ iterSubspaceSet verticalShiftMap m ∧ p.2 ∈ iterSubspaceSet verticalShiftMap m := by
  simp [verticalRayEntourage]

/-- Downward-directed closure of `wedgePrimitiveBase` adjoining `verticalRayEntourage m`
(realizing `rightWedgeEntourage k ∩ leftWedgeEntourage l` for `m = max k l`). -/
@[expose] def directedWedgePrimitiveBase : Set (Set ((ℝ × ℝ) × (ℝ × ℝ))) :=
  wedgePrimitiveBase ∪ ⋃ m : ℕ, {verticalRayEntourage m}

lemma directedWedgePrimitiveBase_def :
    directedWedgePrimitiveBase = wedgePrimitiveBase ∪ ⋃ m : ℕ, {verticalRayEntourage m} := rfl

@[simp, grind =]
lemma mem_directedWedgePrimitiveBase_iff {B : Set ((ℝ × ℝ) × (ℝ × ℝ))} :
    B ∈ directedWedgePrimitiveBase ↔
      B ∈ wedgePrimitiveBase ∨ ∃ m : ℕ, B = verticalRayEntourage m := by
  simp [directedWedgePrimitiveBase, eq_comm]

private lemma verticalRayEntourage_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    verticalRayEntourage m₂ ⊆ verticalRayEntourage m₁ :=
  diagonal_union_prod_mono fun p hp ↦ by
    rw [iterSubspaceSet_verticalShiftMap] at hp ⊢
    exact ⟨hp.1, by have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr h; linarith [hp.2]⟩

private lemma exists_verticalRayEntourage_subset {B : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hB : B ∈ directedWedgePrimitiveBase) :
    B = Set.univ ∨ ∃ k : ℕ, verticalRayEntourage k ⊆ B := by
  rcases mem_directedWedgePrimitiveBase_iff.mp hB with hB | ⟨m, rfl⟩
  · rcases mem_wedgePrimitiveBase_iff.mp hB with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    exacts [Or.inr ⟨k, diagonal_union_prod_mono (iterSubspaceSet_subset_rightRayWedge le_rfl)⟩,
      Or.inr ⟨k, diagonal_union_prod_mono (iterSubspaceSet_subset_leftRayWedge le_rfl)⟩, Or.inl rfl]
  · exact Or.inr ⟨m, Set.Subset.rfl⟩

private lemma directedWedgePrimitiveBase_directed :
    ∀ B₁ ∈ directedWedgePrimitiveBase, ∀ B₂ ∈ directedWedgePrimitiveBase,
      ∃ B₃ ∈ directedWedgePrimitiveBase, B₃ ⊆ B₁ ∩ B₂ := by
  intro B₁ hB₁ B₂ hB₂
  rcases exists_verticalRayEntourage_subset hB₁ with rfl | ⟨k₁, hk₁⟩
  · exact ⟨B₂, hB₂, Set.subset_inter (Set.subset_univ _) Set.Subset.rfl⟩
  rcases exists_verticalRayEntourage_subset hB₂ with rfl | ⟨k₂, hk₂⟩
  · exact ⟨B₁, hB₁, Set.subset_inter Set.Subset.rfl (Set.subset_univ _)⟩
  exact ⟨verticalRayEntourage (max k₁ k₂),
    mem_directedWedgePrimitiveBase_iff.mpr (Or.inr ⟨max k₁ k₂, rfl⟩),
    Set.subset_inter ((verticalRayEntourage_mono (le_max_left _ _)).trans hk₁)
      ((verticalRayEntourage_mono (le_max_right _ _)).trans hk₂)⟩

private lemma isEntourage_of_mem_directedWedgePrimitiveBase :
    ∀ B ∈ directedWedgePrimitiveBase, IsEntourage B := fun B hB ↦
  (mem_directedWedgePrimitiveBase_iff.mp hB).elim (isEntourage_of_mem_wedgePrimitiveBase B)
    fun ⟨_, h⟩ ↦ h ▸ isEntourage_diagonal_union_prod _

private lemma entourageSymm_eq_of_mem_directedWedgePrimitiveBase :
    ∀ B ∈ directedWedgePrimitiveBase, entourageSymm B = B := fun B hB ↦
  (mem_directedWedgePrimitiveBase_iff.mp hB).elim (entourageSymm_eq_of_mem_wedgePrimitiveBase B)
    fun ⟨_, h⟩ ↦ h ▸ entourageSymm_diagonal_union_prod _

private lemma convex_entouragePointBall_directedWedgePrimitiveBase :
    ∀ B ∈ directedWedgePrimitiveBase, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s) := by
  intro B hB s
  rcases mem_directedWedgePrimitiveBase_iff.mp hB with hB | ⟨m, rfl⟩
  · exact convex_entouragePointBall_wedgePrimitiveBase B hB s
  · refine convex_entouragePointBall_diagonal_union_prod (fun p hp q hq a b ha hb hab ↦ ?_) s
    rw [iterSubspaceSet_verticalShiftMap] at hp hq ⊢
    refine ⟨by simp [hp.1, hq.1], ?_⟩
    have h1 : (a + b) * ((m : ℝ) + 1) ≤ a * p.2 + b * q.2 := by nlinarith [hp.2, hq.2]
    simpa [hab] using h1

private lemma pointMapCoveringEntourages_directedWedgePrimitiveBase_zero :
    pointMapCoveringEntourages directedWedgePrimitiveBase verticalShiftMap (0, 0) =
      {Set.univ} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (univ_mem_pointMapCoveringEntourages (isPrimitiveUniformity_iff.mpr
      (Set.subset_union_left univ_mem_wedgePrimitiveBase)) verticalShiftMap (0, 0)))
  rintro B ⟨hB_dir, n, hn⟩
  rcases mem_directedWedgePrimitiveBase_iff.mp hB_dir with hB_base | ⟨m, rfl⟩
  · exact pointMapCoveringEntourages_wedgePrimitiveBase_zero.subset ⟨hB_base, n, hn⟩
  · exact False.elim (notMem_iterSubspaceSet_of_notMem_ball_zero
      (by rw [iterSubspaceSet_verticalShiftMap]; rintro ⟨_, hm⟩
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) hn)

/-- Directed counterexample in the real vector space $\mathbb{R} \times \mathbb{R}$ showing that
even when $\mathcal{B}$ is a downward-directed primitive uniformity of reflexive, symmetric
entourages with convex point balls, the mapping center $c_{\mathcal{B}}(F)$ of a multivalued
mapping $F : Y \to \mathcal{P}(Y)$ on a nonempty subset $Y$ need not be convex. -/
theorem exists_directed_primitive_symmetric_convex_counterexample_convex_mapCenter :
    ∃ (ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))) (Y : Set (ℝ × ℝ)) (F : Y → Set Y),
      IsPrimitiveUniformity ℬ ∧
      (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂) ∧
      Convex ℝ (Set.univ : Set (ℝ × ℝ)) ∧
      Y.Nonempty ∧
      IsMultivaluedMap F ∧
      (∀ B ∈ ℬ, IsEntourage B) ∧
      (∀ B ∈ ℬ, entourageSymm B = B) ∧
      (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s)) ∧
      (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s ∩ Set.univ)) ∧
      ¬ Convex ℝ (mapCenter ℬ F) ∧
      ¬ Convex ℝ (mapCenter ℬ F ∩ Set.univ) := by
  have hsub : wedgePrimitiveBase ⊆ directedWedgePrimitiveBase := Set.subset_union_left
  have hnot_conv := not_convex_mapCenter_of_subset hsub
    isEntourage_of_mem_directedWedgePrimitiveBase
    pointMapCoveringEntourages_directedWedgePrimitiveBase_zero
  refine ⟨directedWedgePrimitiveBase, verticalRay, verticalShiftMap,
    isPrimitiveUniformity_iff.mpr (hsub univ_mem_wedgePrimitiveBase),
    directedWedgePrimitiveBase_directed, convex_univ, verticalRay_nonempty,
    isMultivaluedMap_verticalShiftMap, isEntourage_of_mem_directedWedgePrimitiveBase,
    entourageSymm_eq_of_mem_directedWedgePrimitiveBase,
    convex_entouragePointBall_directedWedgePrimitiveBase,
    fun B hB s ↦ by
      rw [Set.inter_univ]; exact convex_entouragePointBall_directedWedgePrimitiveBase B hB s,
    hnot_conv, fun h ↦ hnot_conv (by rwa [Set.inter_univ] at h)⟩

/-! ### Strengthening: Proper Convex Subspace and Subset Counterexamples -/

private def upperHalfPlane : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2}

@[simp]
private lemma mem_upperHalfPlane {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ 0 ≤ p.2 := Iff.rfl

private lemma upperHalfPlane_ne_univ : upperHalfPlane ≠ Set.univ := by
  intro h
  have hmem : ((0 : ℝ), (-1 : ℝ)) ∈ upperHalfPlane := h ▸ Set.mem_univ _
  rw [mem_upperHalfPlane] at hmem
  norm_num at hmem

private lemma convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  rintro p hp q hq a b ha hb hab
  simp only [mem_upperHalfPlane, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private def restrictEntourage (X : Set (ℝ × ℝ)) (E : Set ((ℝ × ℝ) × (ℝ × ℝ))) : Set (X × X) :=
  {p : X × X | (p.1.1, p.2.1) ∈ E}

private lemma restrictEntourage_univ (X : Set (ℝ × ℝ)) :
    restrictEntourage X Set.univ = Set.univ := by
  ext p; simp [restrictEntourage]

private lemma restrictEntourage_mono {X : Set (ℝ × ℝ)} {E₁ E₂ : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (h : E₁ ⊆ E₂) : restrictEntourage X E₁ ⊆ restrictEntourage X E₂ :=
  fun _ hp ↦ h hp

private lemma restrictEntourage_diagonal (X : Set (ℝ × ℝ)) :
    restrictEntourage X (Set.diagonal (ℝ × ℝ)) = Set.diagonal X := by
  ext ⟨x, y⟩
  simp only [restrictEntourage, Set.mem_ofPred_eq, Set.mem_diagonal_iff, Subtype.ext_iff]

private lemma isEntourage_restrictEntourage {X : Set (ℝ × ℝ)} {E : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hE : IsEntourage E) : IsEntourage (restrictEntourage X E) := by
  have hsub := restrictEntourage_mono (X := X) (isEntourage_iff.mp hE)
  rw [restrictEntourage_diagonal] at hsub
  exact isEntourage_diagonal.mono hsub

private lemma entourageSymm_restrictEntourage {X : Set (ℝ × ℝ)} {E : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hE : entourageSymm E = E) :
    entourageSymm (restrictEntourage X E) = restrictEntourage X E := by
  ext ⟨x, y⟩
  simp only [mem_entourageSymm, restrictEntourage, Set.mem_ofPred_eq]
  nth_rw 1 [← hE]
  exact mem_entourageSymm

private lemma image_entouragePointBall_restrictEntourage (X : Set (ℝ × ℝ))
    (E : Set ((ℝ × ℝ) × (ℝ × ℝ))) (s : X) :
    Subtype.val '' entouragePointBall (restrictEntourage X E) s = entouragePointBall E s.1 ∩ X := by
  ext p
  simp only [Set.mem_image, mem_entouragePointBall, restrictEntourage, Set.mem_ofPred_eq,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hpE, hpX⟩
    exact ⟨⟨p, hpX⟩, hpE, rfl⟩

private lemma restrictEntourage_iInter (X : Set (ℝ × ℝ))
    (U : ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    (⋂ k : ℕ, restrictEntourage X (U k)) = restrictEntourage X (⋂ k : ℕ, U k) := by
  ext ⟨x, y⟩
  simp [restrictEntourage]

private def upperHalfDirectedBase : Set (Set (upperHalfPlane × upperHalfPlane)) :=
  restrictEntourage upperHalfPlane '' directedWedgePrimitiveBase

private def upperHalfVerticalRay : Set upperHalfPlane :=
  {x : upperHalfPlane | x.1 ∈ verticalRay}

@[simp]
private lemma mem_upperHalfVerticalRay {x : upperHalfPlane} :
    x ∈ upperHalfVerticalRay ↔ x.1 ∈ verticalRay := Iff.rfl

private def upperHalfVerticalShiftMap : upperHalfVerticalRay → Set upperHalfVerticalRay :=
  fun y ↦
    {⟨⟨(0, y.1.1.2 +
      1), mem_upperHalfPlane.mpr (by linarith [(mem_upperHalfVerticalRay.mp y.2).2])⟩,
      mem_upperHalfVerticalRay.mpr ⟨rfl, by linarith [(mem_upperHalfVerticalRay.mp y.2).2]⟩⟩}

private lemma upperHalfVerticalRay_nonempty : upperHalfVerticalRay.Nonempty :=
  ⟨⟨(0, 1), mem_upperHalfPlane.mpr zero_le_one⟩, mem_upperHalfVerticalRay.mpr ⟨rfl, le_rfl⟩⟩

private lemma upperHalfVerticalRay_ne_univ : upperHalfVerticalRay ≠ Set.univ := by
  intro h
  have hmem : (⟨(0, 0), mem_upperHalfPlane.mpr le_rfl⟩ : upperHalfPlane) ∈ upperHalfVerticalRay :=
    h ▸ Set.mem_univ _
  rw [mem_upperHalfVerticalRay, mem_verticalRay] at hmem
  norm_num at hmem

private lemma isMultivaluedMap_upperHalfVerticalShiftMap :
    IsMultivaluedMap upperHalfVerticalShiftMap :=
  fun y ↦
    ⟨⟨⟨(0, y.1.1.2 +
      1), mem_upperHalfPlane.mpr (by linarith [(mem_upperHalfVerticalRay.mp y.2).2])⟩,
      mem_upperHalfVerticalRay.mpr ⟨rfl, by linarith [(mem_upperHalfVerticalRay.mp y.2).2]⟩⟩,
      Set.mem_singleton _⟩

private lemma image_iterSubspaceSet_upperHalfVerticalShiftMap (n : ℕ) :
    Subtype.val '' iterSubspaceSet upperHalfVerticalShiftMap n =
      iterSubspaceSet verticalShiftMap n := by
  induction n with
  | zero =>
    ext p
    rw [iterSubspaceSet_zero, iterSubspaceSet_zero]
    simp only [Set.mem_image, mem_upperHalfVerticalRay, mem_verticalRay, Subtype.exists,
      mem_upperHalfPlane]
    exact ⟨fun ⟨_, _, ⟨hp1, hp2⟩, rfl⟩ ↦ ⟨hp1, hp2⟩,
      fun ⟨hp1, hp2⟩ ↦ ⟨p, by linarith, ⟨hp1, hp2⟩, rfl⟩⟩
  | succ k ih =>
    ext p
    rw [iterSubspaceSet_succ, iterSubspaceSet_verticalShiftMap]
    simp only [Set.mem_image, mem_multivaluedImage, upperHalfVerticalShiftMap,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      have hu_mem : u.1.1 ∈ iterSubspaceSet verticalShiftMap k := by
        rw [← ih]
        exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
      rw [iterSubspaceSet_verticalShiftMap] at hu_mem
      refine ⟨rfl, ?_⟩
      push_cast
      linarith [hu_mem.2]
    · rintro ⟨hp1, hpk⟩
      have hq_mem : (0, p.2 - 1) ∈ iterSubspaceSet verticalShiftMap k := by
        rw [iterSubspaceSet_verticalShiftMap]
        refine ⟨rfl, ?_⟩
        push_cast at hpk
        linarith
      rw [← ih] at hq_mem
      rcases hq_mem with ⟨x, ⟨u, hu, rfl⟩, hu_eq⟩
      have hy2 : 1 ≤ u.1.1.2 := (mem_upperHalfVerticalRay.mp u.2).2
      refine ⟨⟨(0, u.1.1.2 + 1), mem_upperHalfPlane.mpr (by linarith)⟩,
        ⟨⟨⟨(0, u.1.1.2 + 1), mem_upperHalfPlane.mpr (by linarith)⟩,
          mem_upperHalfVerticalRay.mpr ⟨rfl, by linarith⟩⟩, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
      ext <;> simp [hp1, congrArg Prod.snd hu_eq]

private lemma iterSubspaceSet_upperHalf_subset_iff
    (E : Set ((ℝ × ℝ) × (ℝ × ℝ))) (x : upperHalfPlane) (n : ℕ) :
    iterSubspaceSet upperHalfVerticalShiftMap n ⊆
        entouragePointBall (restrictEntourage upperHalfPlane E) x ↔
      iterSubspaceSet verticalShiftMap n ⊆ entouragePointBall E x.1 := by
  rw [← image_iterSubspaceSet_upperHalfVerticalShiftMap n, Set.image_subset_iff]
  rfl

private lemma mem_mapCenter_of_iInter_eq_diagonal_gen {X : Type*} {ℬ : Set (Set (X × X))}
    (hEnt : ∀ B ∈ ℬ, IsEntourage B) {Y : Set X} {F : Y → Set Y} {x : X}
    {U : ℕ → Set (X × X)} (hU_inter : (⋂ k : ℕ, U k) = Set.diagonal X)
    (hU_mem : ∀ k : ℕ, U k ∈ pointMapCoveringEntourages ℬ F x) :
    x ∈ mapCenter ℬ F := by
  rw [mem_mapCenter_iff_sInter_subset]
  refine Set.Subset.trans ?_ (Set.subset_sInter fun B hB ↦
    isEntourage_iff.mp (hEnt B (mem_mapCoveringEntourages.mp hB).1))
  rw [← hU_inter]
  exact Set.subset_iInter fun k ↦ Set.sInter_subset_of_mem (hU_mem k)

/-- Counterexample in the proper convex subspace $X = \{(x_1, x_2) \in \mathbb{R} \times \mathbb{R}
\mid 0 \le x_2\} \subsetneq \mathbb{R}^2$ showing that even for a downward-directed primitive
uniformity $\mathcal{B}$ of reflexive, symmetric entourages with convex point balls and a
multivalued mapping $F : Y \to \mathcal{P}(Y)$ on a proper nonempty subset $Y \subsetneq X$,
the mapping center $c_{\mathcal{B}}(F)$ need not be convex. -/
theorem exists_directed_proper_convex_subspace_counterexample_convex_mapCenter :
    ∃ (X : Set (ℝ × ℝ)) (ℬ : Set (Set (X × X))) (Y : Set X) (F : Y → Set Y),
      X ≠ Set.univ ∧
      Convex ℝ X ∧
      IsPrimitiveUniformity ℬ ∧
      (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂) ∧
      Y.Nonempty ∧
      Y ≠ Set.univ ∧
      IsMultivaluedMap F ∧
      (∀ B ∈ ℬ, IsEntourage B) ∧
      (∀ B ∈ ℬ, entourageSymm B = B) ∧
      (∀ B ∈ ℬ, ∀ s : X, Convex ℝ (Subtype.val '' entouragePointBall B s)) ∧
      ¬ Convex ℝ (Subtype.val '' mapCenter ℬ F) := by
  have hsub : wedgePrimitiveBase ⊆ directedWedgePrimitiveBase := Set.subset_union_left
  have hEnt : ∀ B ∈ upperHalfDirectedBase, IsEntourage B := by
    rintro B ⟨E, hE, rfl⟩
    exact isEntourage_restrictEntourage (isEntourage_of_mem_directedWedgePrimitiveBase E hE)
  have hSymm : ∀ B ∈ upperHalfDirectedBase, entourageSymm B = B := by
    rintro B ⟨E, hE, rfl⟩
    exact entourageSymm_restrictEntourage (entourageSymm_eq_of_mem_directedWedgePrimitiveBase E hE)
  have hConv : ∀ B ∈ upperHalfDirectedBase, ∀ s : upperHalfPlane,
      Convex ℝ (Subtype.val '' entouragePointBall B s) := by
    rintro B ⟨E, hE, rfl⟩ s
    rw [image_entouragePointBall_restrictEntourage]
    exact (convex_entouragePointBall_directedWedgePrimitiveBase E hE s.1).inter
      convex_upperHalfPlane
  let x₁ : upperHalfPlane := ⟨(1, 0), mem_upperHalfPlane.mpr le_rfl⟩
  let x₂ : upperHalfPlane := ⟨(-1, 0), mem_upperHalfPlane.mpr le_rfl⟩
  let x₀ : upperHalfPlane := ⟨(0, 0), mem_upperHalfPlane.mpr le_rfl⟩
  have hR_mem : ∀ k : ℕ,
      restrictEntourage upperHalfPlane (rightWedgeEntourage k) ∈
        pointMapCoveringEntourages upperHalfDirectedBase upperHalfVerticalShiftMap x₁ := by
    intro k
    refine mem_pointMapCoveringEntourages.mpr
      ⟨⟨rightWedgeEntourage k, hsub (rightWedgeEntourage_mem_wedgePrimitiveBase k), rfl⟩, k, ?_⟩
    rw [iterSubspaceSet_upperHalf_subset_iff, rightWedgeEntourage_def,
      entouragePointBall_diagonal_union_prod_of_mem
        (by rw [mem_rightRayWedge]; norm_num : ((1 : ℝ), (0 : ℝ)) ∈ rightRayWedge k)]
    exact iterSubspaceSet_subset_rightRayWedge le_rfl
  have hL_mem : ∀ k : ℕ,
      restrictEntourage upperHalfPlane (leftWedgeEntourage k) ∈
        pointMapCoveringEntourages upperHalfDirectedBase upperHalfVerticalShiftMap x₂ := by
    intro k
    refine mem_pointMapCoveringEntourages.mpr
      ⟨⟨leftWedgeEntourage k, hsub (leftWedgeEntourage_mem_wedgePrimitiveBase k), rfl⟩, k, ?_⟩
    rw [iterSubspaceSet_upperHalf_subset_iff, leftWedgeEntourage_def,
      entouragePointBall_diagonal_union_prod_of_mem
        (by rw [mem_leftRayWedge]; norm_num : ((-1 : ℝ), (0 : ℝ)) ∈ leftRayWedge k)]
    exact iterSubspaceSet_subset_leftRayWedge le_rfl
  have hx₁ : x₁ ∈ mapCenter upperHalfDirectedBase upperHalfVerticalShiftMap := by
    refine mem_mapCenter_of_iInter_eq_diagonal_gen hEnt ?_ hR_mem
    rw [restrictEntourage_iInter, iInter_rightWedgeEntourage, restrictEntourage_diagonal]
  have hx₂ : x₂ ∈ mapCenter upperHalfDirectedBase upperHalfVerticalShiftMap := by
    refine mem_mapCenter_of_iInter_eq_diagonal_gen hEnt ?_ hL_mem
    rw [restrictEntourage_iInter, iInter_leftWedgeEntourage, restrictEntourage_diagonal]
  have hx₀ : x₀ ∉ mapCenter upperHalfDirectedBase upperHalfVerticalShiftMap := by
    intro hmem
    have hcov0 : pointMapCoveringEntourages upperHalfDirectedBase upperHalfVerticalShiftMap x₀ =
        {Set.univ} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
        (univ_mem_pointMapCoveringEntourages (ℬ := upperHalfDirectedBase)
          ⟨Set.univ, hsub univ_mem_wedgePrimitiveBase, restrictEntourage_univ upperHalfPlane⟩
          upperHalfVerticalShiftMap x₀))
      intro B hB
      obtain ⟨⟨E, hE_dir, rfl⟩, n, hn⟩ := mem_pointMapCoveringEntourages.mp hB
      rw [iterSubspaceSet_upperHalf_subset_iff] at hn
      have hE_univ : E = Set.univ := by
        rcases mem_directedWedgePrimitiveBase_iff.mp hE_dir with hE_base | ⟨m, rfl⟩
        · exact Set.mem_singleton_iff.mp
            (pointMapCoveringEntourages_wedgePrimitiveBase_zero.subset ⟨hE_base, n, hn⟩)
        · exact False.elim (notMem_iterSubspaceSet_of_notMem_ball_zero
            (by rw [iterSubspaceSet_verticalShiftMap]; rintro ⟨_, hm⟩
                have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) hn)
      subst hE_univ
      exact Set.mem_singleton_iff.mpr (restrictEntourage_univ upperHalfPlane)
    have h_sInter :
        ⋂₀ mapCoveringEntourages upperHalfDirectedBase upperHalfVerticalShiftMap = Set.univ := by
      rw [isMapCentralPoint_iff.mp (mem_mapCenter.mp hmem), hcov0, Set.sInter_singleton]
    have hdiag :
        ⋂₀ mapCoveringEntourages upperHalfDirectedBase upperHalfVerticalShiftMap ⊆
          Set.diagonal upperHalfPlane := by
      rw [← restrictEntourage_diagonal upperHalfPlane, ← iInter_rightWedgeEntourage,
        ← restrictEntourage_iInter]
      exact Set.subset_iInter fun k ↦ Set.sInter_subset_of_mem
        (pointMapCoveringEntourages_subset_mapCoveringEntourages
          upperHalfDirectedBase upperHalfVerticalShiftMap x₁ (hR_mem k))
    rw [h_sInter] at hdiag
    have h01 : (x₀, x₁) ∈ Set.diagonal upperHalfPlane := hdiag (Set.mem_univ _)
    have hfst : (0 : ℝ) = 1 := congrArg (fun x : upperHalfPlane ↦ x.1.1) h01
    norm_num at hfst
  have hnot_conv :
      ¬ Convex ℝ (Subtype.val '' mapCenter upperHalfDirectedBase upperHalfVerticalShiftMap) := by
    intro hconv
    have hmid := hconv ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)) =
        ((0 : ℝ), (0 : ℝ)) := by ext <;> norm_num
    rw [heq] at hmid
    rcases hmid with ⟨x, hx_mem, hx_eq⟩
    exact hx₀ ((Subtype.ext hx_eq : x = x₀) ▸ hx_mem)
  refine ⟨upperHalfPlane, upperHalfDirectedBase, upperHalfVerticalRay,
    upperHalfVerticalShiftMap, upperHalfPlane_ne_univ, convex_upperHalfPlane,
    isPrimitiveUniformity_iff.mpr ⟨Set.univ, hsub univ_mem_wedgePrimitiveBase,
      restrictEntourage_univ upperHalfPlane⟩,
    ?_, upperHalfVerticalRay_nonempty, upperHalfVerticalRay_ne_univ,
    isMultivaluedMap_upperHalfVerticalShiftMap, hEnt, hSymm, hConv, hnot_conv⟩
  rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
  obtain ⟨E₃, hE₃, hsub₃⟩ := directedWedgePrimitiveBase_directed E₁ hE₁ E₂ hE₂
  exact ⟨restrictEntourage upperHalfPlane E₃, ⟨E₃, hE₃, rfl⟩, restrictEntourage_mono hsub₃⟩

/-- Counterexample on the proper nonempty convex subset
$X = \{(x_1, x_2) \in \mathbb{R} \times \mathbb{R} \mid 0 \le x_2\} \subsetneq \mathbb{R}^2$
with $Y = \mathrm{verticalRay} \subseteq X$, $F = \mathrm{verticalShiftMap}$, and
$\mathcal{B} = \mathrm{directedWedgePrimitiveBase}$, showing that all hypotheses of the third
claim of Lemma 13 (``) hold while $c_{\mathcal{B}}(F) \cap X$ is not convex. -/
theorem exists_directed_proper_convex_subset_counterexample_convex_mapCenter :
    ∃ (X : Set (ℝ × ℝ)) (ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))) (Y : Set (ℝ × ℝ))
      (F : Y → Set Y),
      X.Nonempty ∧
      X ≠ Set.univ ∧
      Convex ℝ X ∧
      IsPrimitiveUniformity ℬ ∧
      (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂) ∧
      Y ⊆ X ∧
      Y.Nonempty ∧
      Y ≠ Set.univ ∧
      IsMultivaluedMap F ∧
      (∀ B ∈ ℬ, IsEntourage B) ∧
      (∀ B ∈ ℬ, entourageSymm B = B) ∧
      (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s)) ∧
      (∀ B ∈ ℬ, ∀ s ∈ X, Convex ℝ (entouragePointBall B s ∩ X)) ∧
      ¬ Convex ℝ (mapCenter ℬ F ∩ X) := by
  have hsub : wedgePrimitiveBase ⊆ directedWedgePrimitiveBase := Set.subset_union_left
  have hx₁ :
      ((1 : ℝ), (0 : ℝ)) ∈
        mapCenter directedWedgePrimitiveBase verticalShiftMap ∩ upperHalfPlane :=
    ⟨mem_mapCenter_one_zero_of_subset hsub isEntourage_of_mem_directedWedgePrimitiveBase,
      mem_upperHalfPlane.mpr le_rfl⟩
  have hx₂ :
      ((-1 : ℝ), (0 : ℝ)) ∈
        mapCenter directedWedgePrimitiveBase verticalShiftMap ∩ upperHalfPlane :=
    ⟨mem_mapCenter_neg_one_zero_of_subset hsub isEntourage_of_mem_directedWedgePrimitiveBase,
      mem_upperHalfPlane.mpr le_rfl⟩
  have hx₀ : ((0 : ℝ), (0 : ℝ)) ∉ mapCenter directedWedgePrimitiveBase verticalShiftMap :=
    notMem_mapCenter_zero_of_subset hsub pointMapCoveringEntourages_directedWedgePrimitiveBase_zero
  have hnot_conv :
      ¬ Convex ℝ (mapCenter directedWedgePrimitiveBase verticalShiftMap ∩ upperHalfPlane) := by
    intro hconv
    have hmid := hconv hx₁ hx₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)) =
        ((0 : ℝ), (0 : ℝ)) := by ext <;> norm_num
    rw [heq] at hmid
    exact hx₀ hmid.1
  have hY_ne_univ : verticalRay ≠ Set.univ := by
    intro h
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ verticalRay := h ▸ Set.mem_univ _
    rw [mem_verticalRay] at hmem
    norm_num at hmem
  refine ⟨upperHalfPlane, directedWedgePrimitiveBase, verticalRay, verticalShiftMap,
    ⟨(0, 0), mem_upperHalfPlane.mpr le_rfl⟩, upperHalfPlane_ne_univ, convex_upperHalfPlane,
    isPrimitiveUniformity_iff.mpr (hsub univ_mem_wedgePrimitiveBase),
    directedWedgePrimitiveBase_directed,
    fun p hp ↦ mem_upperHalfPlane.mpr (by linarith [(mem_verticalRay.mp hp).2]),
    verticalRay_nonempty, hY_ne_univ, isMultivaluedMap_verticalShiftMap,
    isEntourage_of_mem_directedWedgePrimitiveBase,
    entourageSymm_eq_of_mem_directedWedgePrimitiveBase,
    convex_entouragePointBall_directedWedgePrimitiveBase,
    fun B hB s _ ↦ (convex_entouragePointBall_directedWedgePrimitiveBase B hB s).inter
      convex_upperHalfPlane,
    hnot_conv⟩

end Papers.arxiv_2104_03687
