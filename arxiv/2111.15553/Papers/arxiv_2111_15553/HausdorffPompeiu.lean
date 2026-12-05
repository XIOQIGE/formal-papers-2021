module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Mátyás Kocsis,
   "Hutchinson's Theorem in Semimetric Spaces", arXiv:2111.15553v1,
   https://arxiv.org/abs/2111.15553. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15553.SemimetricSpace

import Mathlib.Tactic

/-!
# Hausdorff–Pompeiu Distance and Blaschke Completeness Theorems

Formalization of Section 3 of Zsolt Páles and Mátyás Kocsis, *"Hutchinson's Theorem in Semimetric
Spaces"* (`arXiv:2111.15553v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2111_15553.hausdorffPompeiuEDist`,
  `Papers.arxiv_2111_15553.hausdorffPompeiuDist`: extended-real and real-valued
  Hausdorff–Pompeiu distance $D(A, B)$ between subsets of a semimetric space $(X, d)$.
- `Papers.arxiv_2111_15553.hausdorffPompeiuEDist_iUnion_le`,
  `Papers.arxiv_2111_15553.hausdorffPompeiuDist_iUnion_le`,
  `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuEDist_iUnion`,
  `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuDist_iUnion`:
  finite-union upper bound and convergence of finite unions under Hausdorff–Pompeiu distance.
- `Papers.arxiv_2111_15553.SemimetricClosedBoundedSets`: the family $\mathscr{F}(X)$ of nonempty,
  closed, and bounded subsets of $(X, d)$, together with canonical embeddings from
  `Papers.arxiv_2111_15553.SemimetricTotallyBoundedSets` and
  `Papers.arxiv_2111_15553.SemimetricCompacts`.
- `Papers.arxiv_2111_15553.isSemimetric_hausdorffPompeiuDist_closedBounded`,
  `Papers.arxiv_2111_15553.isRealTriangleFunction_hausdorffPompeiuDist_closedBounded`,
  `Papers.arxiv_2111_15553.isSemimetric_hausdorffPompeiuDist_compacts`,
  `Papers.arxiv_2111_15553.isRealTriangleFunction_hausdorffPompeiuDist_compacts`: semimetric
  space and triangle function structure on $(\mathscr{F}(X), D)$ and $(\mathscr{K}(X), D)$ when
  $d$ admits an upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$.
- `Papers.arxiv_2111_15553.isSemimetricComplete_hausdorffPompeiuDist_closedBounded`,
  `Papers.arxiv_2111_15553.isSemimetricComplete_hausdorffPompeiuDist_compacts`: Blaschke
  completeness theorems for $(\mathscr{F}(X), D)$ and $(\mathscr{K}(X), D)$.

## Source correspondence

- `main.tex` (Section 3):
  - Eq. (7) and Lemma 5:
    `Papers.arxiv_2111_15553.hausdorffPompeiuEDist_iUnion_le`,
    `Papers.arxiv_2111_15553.hausdorffPompeiuDist_iUnion_le`,
    `Papers.arxiv_2111_15553.hausdorffPompeiuDist_iUnion_univ_le`.
  - Lemma 6:
    `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuEDist_iUnion`,
    `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuDist_iUnion`,
    `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuDist_iUnion_closedBounded`,
    `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuDist_iUnion_compacts`.
  - Theorem 7:
    `Papers.arxiv_2111_15553.hausdorffPompeiuEDist_lt_top_of_mem_closedBounded`,
    `Papers.arxiv_2111_15553.isSemimetric_hausdorffPompeiuDist_closedBounded`,
    `Papers.arxiv_2111_15553.isRealTriangleFunction_hausdorffPompeiuDist_closedBounded`,
    `Papers.arxiv_2111_15553.isRegularSemimetric_hausdorffPompeiuDist_closedBounded`,
    `Papers.arxiv_2111_15553.isSemimetric_hausdorffPompeiuDist_compacts`,
    `Papers.arxiv_2111_15553.isRealTriangleFunction_hausdorffPompeiuDist_compacts`,
    `Papers.arxiv_2111_15553.isRegularSemimetric_hausdorffPompeiuDist_compacts`.
  - Theorem 8:
    `Papers.arxiv_2111_15553.isSemimetricComplete_hausdorffPompeiuDist_closedBounded`.
  - Theorem 9:
    `Papers.arxiv_2111_15553.isSemimetricComplete_hausdorffPompeiuDist_compacts`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_15553

/-! ### Hausdorff–Pompeiu distance and finite union estimates -/

section HausdorffPompeiuDistance

variable {X : Type*}

/-- Extended-real Hausdorff–Pompeiu distance
$D(A, B) = \inf\{\varepsilon \in (0, \infty] \mid
  A \subseteq \bigcup_{b \in B} \mathscr{B}(b, \varepsilon),\,
  B \subseteq \bigcup_{a \in A} \mathscr{B}(a, \varepsilon)\}$. -/
noncomputable def hausdorffPompeiuEDist (d : X → X → ℝ) (A B : Set X) : ℝ≥0∞ :=
  sInf {ε : ℝ≥0∞ | 0 < ε ∧
    (A ⊆ ⋃ b ∈ B, semimetricBall d b ε) ∧ (B ⊆ ⋃ a ∈ A, semimetricBall d a ε)}

/-- Equational unfolding of `Papers.arxiv_2111_15553.hausdorffPompeiuEDist`. -/
theorem hausdorffPompeiuEDist_def (d : X → X → ℝ) (A B : Set X) :
    hausdorffPompeiuEDist d A B = sInf {ε : ℝ≥0∞ | 0 < ε ∧
      (A ⊆ ⋃ b ∈ B, semimetricBall d b ε) ∧ (B ⊆ ⋃ a ∈ A, semimetricBall d a ε)} := rfl

/-- Real-valued Hausdorff–Pompeiu distance `ENNReal.toReal (hausdorffPompeiuEDist d A B)`
(meaningful when `hausdorffPompeiuEDist d A B < ⊤`). -/
noncomputable def hausdorffPompeiuDist (d : X → X → ℝ) (A B : Set X) : ℝ :=
  (hausdorffPompeiuEDist d A B).toReal

/-- Equational unfolding of `Papers.arxiv_2111_15553.hausdorffPompeiuDist`. -/
theorem hausdorffPompeiuDist_def (d : X → X → ℝ) (A B : Set X) :
    hausdorffPompeiuDist d A B = (hausdorffPompeiuEDist d A B).toReal := rfl

/-- Symmetry of `Papers.arxiv_2111_15553.hausdorffPompeiuEDist`. -/
theorem hausdorffPompeiuEDist_comm (d : X → X → ℝ) (A B : Set X) :
    hausdorffPompeiuEDist d A B = hausdorffPompeiuEDist d B A := by
  simp only [hausdorffPompeiuEDist_def, and_comm]

/-- Symmetry of `Papers.arxiv_2111_15553.hausdorffPompeiuDist`. -/
theorem hausdorffPompeiuDist_comm (d : X → X → ℝ) (A B : Set X) :
    hausdorffPompeiuDist d A B = hausdorffPompeiuDist d B A := by
  simp only [hausdorffPompeiuDist_def, hausdorffPompeiuEDist_comm]

/-- Nonnegativity of `Papers.arxiv_2111_15553.hausdorffPompeiuDist`. -/
lemma hausdorffPompeiuDist_nonneg (d : X → X → ℝ) (A B : Set X) :
    0 ≤ hausdorffPompeiuDist d A B :=
  ENNReal.toReal_nonneg

/-- In a semimetric space, $D(A, A) = 0$ for every subset $A \subseteq X$. -/
theorem hausdorffPompeiuEDist_self {d : X → X → ℝ} (hd : IsSemimetric d) (A : Set X) :
    hausdorffPompeiuEDist d A A = 0 := by
  rw [hausdorffPompeiuEDist_def]
  refine le_antisymm ?_ bot_le
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  refine sInf_le ⟨hε, ?_, ?_⟩ <;>
  · intro a ha
    exact Set.mem_iUnion₂.mpr ⟨a, ha, IsSemimetric.mem_semimetricBall_self hd a hε⟩

/-- In a semimetric space, the real Hausdorff–Pompeiu distance satisfies $D(A, A) = 0$. -/
theorem hausdorffPompeiuDist_self {d : X → X → ℝ} (hd : IsSemimetric d) (A : Set X) :
    hausdorffPompeiuDist d A A = 0 := by
  simp [hausdorffPompeiuDist_def, hausdorffPompeiuEDist_self hd A]

/-- Characterization of upper bounds on `Papers.arxiv_2111_15553.hausdorffPompeiuEDist`. -/
theorem hausdorffPompeiuEDist_le_iff {d : X → X → ℝ} {A B : Set X} {r : ℝ≥0∞} :
    hausdorffPompeiuEDist d A B ≤ r ↔
      ∀ ε : ℝ≥0∞, r < ε →
        (A ⊆ ⋃ b ∈ B, semimetricBall d b ε) ∧ (B ⊆ ⋃ a ∈ A, semimetricBall d a ε) := by
  rw [hausdorffPompeiuEDist_def]
  constructor
  · intro h ε hε
    obtain ⟨δ, ⟨_, hAB, hBA⟩, hδ_lt⟩ := (sInf_lt_iff).mp (h.trans_lt hε)
    exact ⟨hAB.trans (Set.iUnion₂_mono fun b _ ↦ semimetricBall_mono b hδ_lt.le),
      hBA.trans (Set.iUnion₂_mono fun a _ ↦ semimetricBall_mono a hδ_lt.le)⟩
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
    obtain ⟨hAB, hBA⟩ := h ε hε
    exact sInf_le ⟨lt_of_le_of_lt bot_le hε, hAB, hBA⟩

lemma hausdorffPompeiuEDist_le_of_subset {d : X → X → ℝ} {A B : Set X} {r : ℝ≥0∞} (hr : 0 < r)
    (hAB : A ⊆ ⋃ b ∈ B, semimetricBall d b r) (hBA : B ⊆ ⋃ a ∈ A, semimetricBall d a r) :
    hausdorffPompeiuEDist d A B ≤ r :=
  sInf_le ⟨hr, hAB, hBA⟩

lemma exists_mem_ball_of_hausdorffPompeiuEDist_lt {d : X → X → ℝ} {A B : Set X} {ε : ℝ≥0∞}
    (h : hausdorffPompeiuEDist d A B < ε) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, ENNReal.ofReal (d a b) < ε := by
  obtain ⟨δ, ⟨_, hAB, _⟩, hδ_lt⟩ := (sInf_lt_iff).mp (by simpa [hausdorffPompeiuEDist_def] using h)
  obtain ⟨b, hbB, hab⟩ := Set.mem_iUnion₂.mp (hAB ha)
  exact ⟨b, hbB, hab.trans hδ_lt⟩

lemma exists_dist_lt_of_hausdorffPompeiuDist_lt {d : X → X → ℝ} {A B : Set X} {ε : ℝ}
    (hfin : hausdorffPompeiuEDist d A B < ⊤) (h : hausdorffPompeiuDist d A B < ε)
    {a : X} (ha : a ∈ A) : ∃ b ∈ B, d a b < ε := by
  have hε : 0 < ε := (hausdorffPompeiuDist_nonneg d A B).trans_lt h
  have hed : hausdorffPompeiuEDist d A B < ENNReal.ofReal ε := by
    rwa [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_lt_ofReal_iff hε]
  obtain ⟨b, hbB, hab⟩ := exists_mem_ball_of_hausdorffPompeiuEDist_lt hed ha
  exact ⟨b, hbB, (ENNReal.ofReal_lt_ofReal_iff hε).mp hab⟩

lemma ofReal_hausdorffPompeiuDist {d : X → X → ℝ} {A B : Set X}
    (hfin : hausdorffPompeiuEDist d A B < ⊤) :
    ENNReal.ofReal (hausdorffPompeiuDist d A B) = hausdorffPompeiuEDist d A B :=
  ENNReal.ofReal_toReal hfin.ne

/-- Nonempty bounded subsets in a semimetric space with a real-valued triangle function have
finite Hausdorff–Pompeiu distance. -/
theorem hausdorffPompeiuEDist_lt_top_of_isSemimetricBounded {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ) {A B : Set X}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : IsSemimetricBounded d A) (hBbdd : IsSemimetricBounded d B) :
    hausdorffPompeiuEDist d A B < ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  let α : ℝ := semimetricDiam d A
  let β : ℝ := semimetricDiam d B
  let M : ℝ := Φ α (Φ (d a₀ b₀) β) + 1
  have hα : 0 ≤ α := IsSemimetricBounded.semimetricDiam_nonneg
  have hβ : 0 ≤ β := IsSemimetricBounded.semimetricDiam_nonneg
  have hd₀ : 0 ≤ d a₀ b₀ := hd.nonneg a₀ b₀
  have hM0 : 0 < M := by
    have := hΦ.nonneg hα (hΦ.nonneg hd₀ hβ)
    linarith
  have hbound : ∀ a ∈ A, ∀ b ∈ B, d a b < M := fun a ha b hb ↦ by
    have h1 : d a a₀ ≤ α := hAbdd.dist_le_semimetricDiam ha ha₀
    have h2 : d b₀ b ≤ β := hBbdd.dist_le_semimetricDiam hb₀ hb
    calc d a b ≤ Φ (d a a₀) (d a₀ b) := hΦ.triangle a b a₀
      _ ≤ Φ (d a a₀) (Φ (d a₀ b₀) (d b₀ b)) :=
        hΦ.mono (hd.nonneg a a₀) (hd.nonneg a₀ b) le_rfl (hΦ.triangle a₀ b b₀)
      _ ≤ Φ α (Φ (d a₀ b₀) β) :=
        hΦ.mono (hd.nonneg a a₀) (hΦ.nonneg hd₀ (hd.nonneg b₀ b)) h1
          (hΦ.mono hd₀ (hd.nonneg b₀ b) le_rfl h2)
      _ < M := lt_add_one _
  have hAB : A ⊆ ⋃ b ∈ B, semimetricBall d b (ENNReal.ofReal M) := fun a ha ↦
    Set.mem_iUnion₂.mpr ⟨b₀, hb₀, (mem_semimetricBall_ofReal hM0).mpr (hbound a ha b₀ hb₀)⟩
  have hBA : B ⊆ ⋃ a ∈ A, semimetricBall d a (ENNReal.ofReal M) := fun b hb ↦
    Set.mem_iUnion₂.mpr ⟨a₀, ha₀, (mem_semimetricBall_ofReal hM0).mpr (by
      rw [hd.comm b a₀]; exact hbound a₀ ha₀ b hb)⟩
  exact (hausdorffPompeiuEDist_le_of_subset (ENNReal.ofReal_pos.mpr hM0) hAB hBA).trans_lt
    ENNReal.ofReal_lt_top

/-- Finite-union inequality for extended-real Hausdorff–Pompeiu distance (Lemma 5, Eq. (7)):
$D(\bigcup_{i \in s} A_i, \bigcup_{i \in s} B_i) \le \sup_{i \in s} D(A_i, B_i)$. -/
theorem hausdorffPompeiuEDist_iUnion_le {ι : Type*} (d : X → X → ℝ) (s : Finset ι)
    (A B : ι → Set X) :
    hausdorffPompeiuEDist d (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤
      s.sup fun i ↦ hausdorffPompeiuEDist d (A i) (B i) := by
  rw [hausdorffPompeiuEDist_le_iff]
  intro ε hε
  have hlt : ∀ i ∈ s, hausdorffPompeiuEDist d (A i) (B i) < ε := fun i hi ↦
    (Finset.le_sup hi).trans_lt hε
  constructor
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨b, hbB, hxb⟩ := exists_mem_ball_of_hausdorffPompeiuEDist_lt (hlt i hi) hxi
    exact Set.mem_iUnion₂.mpr ⟨b, Set.mem_iUnion₂.mpr ⟨i, hi, hbB⟩, hxb⟩
  · intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    have hlt_symm : hausdorffPompeiuEDist d (B i) (A i) < ε := by
      rw [hausdorffPompeiuEDist_comm]; exact hlt i hi
    obtain ⟨a, haA, hya⟩ := exists_mem_ball_of_hausdorffPompeiuEDist_lt hlt_symm hyi
    exact Set.mem_iUnion₂.mpr ⟨a, Set.mem_iUnion₂.mpr ⟨i, hi, haA⟩, hya⟩

/-- Finite-union inequality for real-valued Hausdorff–Pompeiu distance (Lemma 5, Eq. (7)):
when each $D(A_i, B_i) < \infty$ on a nonempty finite index set $s$,
$D(\bigcup_{i \in s} A_i, \bigcup_{i \in s} B_i) \le \max_{i \in s} D(A_i, B_i)$. -/
theorem hausdorffPompeiuDist_iUnion_le {ι : Type*} (d : X → X → ℝ) (s : Finset ι)
    (hs : s.Nonempty) (A B : ι → Set X)
    (hfin : ∀ i ∈ s, hausdorffPompeiuEDist d (A i) (B i) < ⊤) :
    hausdorffPompeiuDist d (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤
      s.sup' hs fun i ↦ hausdorffPompeiuDist d (A i) (B i) := by
  have hsup_lt : (s.sup fun i ↦ hausdorffPompeiuEDist d (A i) (B i)) < ⊤ :=
    (Finset.sup_lt_iff bot_lt_top).mpr hfin
  have hle := hausdorffPompeiuEDist_iUnion_le d s A B
  rw [hausdorffPompeiuDist_def]
  calc (hausdorffPompeiuEDist d (⋃ i ∈ s, A i) (⋃ i ∈ s, B i)).toReal
      ≤ (s.sup fun i ↦ hausdorffPompeiuEDist d (A i) (B i)).toReal :=
        ENNReal.toReal_mono hsup_lt.ne hle
    _ = s.sup' hs fun i ↦ hausdorffPompeiuDist d (A i) (B i) := by
      refine le_antisymm ?_ ?_
      · have hM : 0 ≤ s.sup' hs fun i ↦ hausdorffPompeiuDist d (A i) (B i) :=
          let ⟨i₀, hi₀⟩ := hs
          (hausdorffPompeiuDist_nonneg d (A i₀) (B i₀)).trans
            (Finset.le_sup' (fun i ↦ hausdorffPompeiuDist d (A i) (B i)) hi₀)
        refine ENNReal.toReal_le_of_le_ofReal hM (Finset.sup_le fun i hi ↦ ?_)
        rw [← ofReal_hausdorffPompeiuDist (hfin i hi)]
        exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun j ↦ hausdorffPompeiuDist d (A j) (B j))
          hi)
      · refine Finset.sup'_le hs _ fun i hi ↦ ?_
        exact ENNReal.toReal_mono hsup_lt.ne (Finset.le_sup (f := fun j ↦
          hausdorffPompeiuEDist d (A j) (B j)) hi)

/-- Specialization of the finite-union Hausdorff–Pompeiu bound (Lemma 5) to a nonempty
`Fintype` index family. -/
theorem hausdorffPompeiuDist_iUnion_univ_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : X → X → ℝ) (A B : ι → Set X)
    (hfin : ∀ i : ι, hausdorffPompeiuEDist d (A i) (B i) < ⊤) :
    hausdorffPompeiuDist d (⋃ i, A i) (⋃ i, B i) ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ hausdorffPompeiuDist d (A i) (B i) := by
  simpa using hausdorffPompeiuDist_iUnion_le d Finset.univ Finset.univ_nonempty A B fun i _ ↦ hfin i

/-- Finite-union convergence for extended-real Hausdorff–Pompeiu distance (Lemma 6): if
$H_{k, i} \to H_{0, i}$ with respect to $D$ for each $i \in s$, then
$\bigcup_{i \in s} H_{k, i} \to \bigcup_{i \in s} H_{0, i}$ with respect to $D$. -/
theorem tendsto_hausdorffPompeiuEDist_iUnion {ι : Type*} (d : X → X → ℝ) (s : Finset ι)
    (H : ℕ → ι → Set X) (H₀ : ι → Set X)
    (htend : ∀ i ∈ s, Tendsto (fun k ↦ hausdorffPompeiuEDist d (H k i) (H₀ i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ hausdorffPompeiuEDist d (⋃ i ∈ s, H k i) (⋃ i ∈ s, H₀ i))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hev : ∀ i ∈ s, ∀ᶠ k in atTop, hausdorffPompeiuEDist d (H k i) (H₀ i) ≤ ε := fun i hi ↦
    (ENNReal.tendsto_nhds_zero.mp (htend i hi)) ε hε
  rw [← Finset.eventually_all] at hev
  filter_upwards [hev] with k hk
  exact (hausdorffPompeiuEDist_iUnion_le d s (H k) H₀).trans (Finset.sup_le hk)

/-- Finite-union convergence for real-valued Hausdorff–Pompeiu distance (Lemma 6): if
$D(H_{k, i}, H_{0, i}) \to 0$ and $D(H_{k, i}, H_{0, i})$ is eventually finite for each $i \in s$,
then $D(\bigcup_{i \in s} H_{k, i}, \bigcup_{i \in s} H_{0, i}) \to 0$. -/
theorem tendsto_hausdorffPompeiuDist_iUnion {ι : Type*} (d : X → X → ℝ) (s : Finset ι)
    (H : ℕ → ι → Set X) (H₀ : ι → Set X)
    (hfin : ∀ i ∈ s, ∀ᶠ k in atTop, hausdorffPompeiuEDist d (H k i) (H₀ i) < ⊤)
    (htend : ∀ i ∈ s, Tendsto (fun k ↦ hausdorffPompeiuDist d (H k i) (H₀ i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d (⋃ i ∈ s, H k i) (⋃ i ∈ s, H₀ i))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_fin : ∀ i ∈ s, ∀ᶠ k in atTop, hausdorffPompeiuEDist d (H k i) (H₀ i) < ⊤ := hfin
  have hev_lt : ∀ i ∈ s, ∀ᶠ k in atTop, hausdorffPompeiuDist d (H k i) (H₀ i) < ε := fun i hi ↦ by
    filter_upwards [(Metric.tendsto_nhds.mp (htend i hi)) ε hε] with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffPompeiuDist_nonneg _ _ _)] at hk
  rw [← Finset.eventually_all] at hev_fin hev_lt
  filter_upwards [hev_fin, hev_lt] with k hk_fin hk_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffPompeiuDist_nonneg _ _ _)]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    have h0 : hausdorffPompeiuEDist d (∅ : Set X) ∅ = 0 := by
      rw [hausdorffPompeiuEDist_def]
      refine le_antisymm ?_ bot_le
      refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
      exact sInf_le ⟨hδ, by simp, by simp⟩
    rw [hausdorffPompeiuDist_def, h0]
    simpa using hε
  · refine (hausdorffPompeiuDist_iUnion_le d s hs (H k) H₀ hk_fin).trans_lt ?_
    exact (Finset.sup'_lt_iff hs).mpr hk_lt

end HausdorffPompeiuDistance

/-! ### The family $\mathscr{F}(X)$, embeddings, and Theorem 7 -/

section ClosedBoundedSets

variable {X : Type*}

/-- Every singleton $\{x\}$ is closed in `Metric.semimetricTopology d` for any semimetric $d$. -/
lemma IsSemimetric.isClosed_singleton_semimetricTopology {d : X → X → ℝ} (hd : IsSemimetric d)
    (x : X) : @IsClosed X (semimetricTopology d) ({x} : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology d
  rw [← isOpen_compl_iff, isOpen_semimetricTopology_iff]
  intro p hp
  have hpx : p ≠ x := Set.mem_compl_singleton_iff.mp hp
  refine ⟨d p x, hd.pos_of_ne hpx, fun y hy hmem ↦ ?_⟩
  have hyx : y = x := Set.mem_singleton_iff.mp hmem
  subst hyx
  exact lt_irrefl (d p y) hy

/-- The family $\mathscr{F}(X)$ of nonempty, closed, and bounded subsets of a semimetric space
$(X, d)$. -/
@[ext]
structure SemimetricClosedBoundedSets {X : Type*} (d : X → X → ℝ) where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Nonemptiness of `carrier`. -/
  nonempty' : carrier.Nonempty
  /-- Closedness in `Metric.semimetricTopology d`. -/
  isClosed' : @IsClosed X (semimetricTopology d) carrier
  /-- Boundedness with respect to $d$. -/
  isBounded' : IsSemimetricBounded d carrier

namespace SemimetricClosedBoundedSets

instance instSetLike (d : X → X → ℝ) : SetLike (SemimetricClosedBoundedSets d) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

@[simp, norm_cast]
lemma coe_mk (d : X → X → ℝ) (A : Set X) (hne : A.Nonempty)
    (hcl : @IsClosed X (semimetricTopology d) A) (hbdd : IsSemimetricBounded d A) :
    ((mk A hne hcl hbdd : SemimetricClosedBoundedSets d) : Set X) = A := rfl

@[simp, grind =]
lemma carrier_eq_coe (d : X → X → ℝ) (A : SemimetricClosedBoundedSets d) :
    A.carrier = (A : Set X) := rfl

lemma nonempty {d : X → X → ℝ} (A : SemimetricClosedBoundedSets d) : (A : Set X).Nonempty :=
  A.nonempty'

lemma isClosed {d : X → X → ℝ} (A : SemimetricClosedBoundedSets d) :
    @IsClosed X (semimetricTopology d) (A : Set X) := A.isClosed'

lemma isBounded {d : X → X → ℝ} (A : SemimetricClosedBoundedSets d) :
    IsSemimetricBounded d (A : Set X) := A.isBounded'

/-- Singleton member $\{x\} \in \mathscr{F}(X)$ in any semimetric space. -/
def singleton {d : X → X → ℝ} (hd : IsSemimetric d) (x : X) :
    SemimetricClosedBoundedSets d where
  carrier := {x}
  nonempty' := Set.singleton_nonempty x
  isClosed' := IsSemimetric.isClosed_singleton_semimetricTopology hd x
  isBounded' := isSemimetricBounded_singleton hd x

@[simp]
lemma coe_singleton {d : X → X → ℝ} (hd : IsSemimetric d) (x : X) :
    ((singleton hd x : SemimetricClosedBoundedSets d) : Set X) = {x} := rfl

end SemimetricClosedBoundedSets

/-- In any regular semimetric space, every compact subset in `Metric.semimetricTopology d` is
closed. -/
theorem IsRegularSemimetric.isClosed_of_isCompact {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {K : Set X} (hK : @IsCompact X (semimetricTopology d) K) :
    @IsClosed X (semimetricTopology d) K := by
  let _ : TopologicalSpace X := semimetricTopology d
  have _ : T2Space X := t2Space_semimetricTopology hd
  exact hK.isClosed

/-- In any regular semimetric space, every compact subset in `Metric.semimetricTopology d` is
totally bounded with respect to $d$. -/
theorem IsRegularSemimetric.isSemimetricTotallyBounded_of_isCompact {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) {K : Set X} (hK : @IsCompact X (semimetricTopology d) K) :
    IsSemimetricTotallyBounded d K := by
  intro ε hε
  obtain ⟨r, hr, hr_sub⟩ := IsRegularSemimetric.semimetricBall_subset_interior hd hε
  let _ : TopologicalSpace X := semimetricTopology d
  have hcov : K ⊆ ⋃ p ∈ K, interior (semimetricBall d p (ENNReal.ofReal ε)) := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx,
      hr_sub x
        (IsSemimetric.mem_semimetricBall_self hd.isSemimetric x (ENNReal.ofReal_pos.mpr hr))⟩
  obtain ⟨P, -, hPfin, hPcov⟩ :=
    hK.elim_finite_subcover_image (fun p _ ↦ isOpen_interior) hcov
  refine ⟨hPfin.toFinset, hPcov.trans (Set.iUnion₂_subset fun p hp x hx ↦ ?_)⟩
  exact Set.mem_iUnion₂.mpr ⟨p, hPfin.mem_toFinset.mpr hp, interior_subset hx⟩

/-- Canonical inclusion $\mathscr{T}(X) \to \mathscr{F}(X)$ when $(X, d)$ admits a real-valued
triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$. -/
def SemimetricTotallyBoundedSets.toSemimetricClosedBoundedSets {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (T : SemimetricTotallyBoundedSets d) : SemimetricClosedBoundedSets d where
  carrier := T
  nonempty' := T.nonempty
  isClosed' := T.isClosed
  isBounded' := T.isTotallyBounded.isSemimetricBounded hd hΦ

/-- Canonical inclusion $\mathscr{K}(X) \to \mathscr{F}(X)$ when $(X, d)$ admits an upper
semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$. -/
def SemimetricCompacts.toSemimetricClosedBoundedSets {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (K : SemimetricCompacts d) : SemimetricClosedBoundedSets d :=
  let hreg := hΦ.isRegularSemimetric_of_upperSemicontinuousOn hd husc
  ⟨K, K.nonempty, IsRegularSemimetric.isClosed_of_isCompact hreg K.isCompact,
    (IsRegularSemimetric.isSemimetricTotallyBounded_of_isCompact hreg K.isCompact)
      |>.isSemimetricBounded hd hΦ⟩

@[simp]
lemma SemimetricCompacts.coe_toSemimetricClosedBoundedSets {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (K : SemimetricCompacts d) :
    ((K.toSemimetricClosedBoundedSets hd hΦ husc : SemimetricClosedBoundedSets d) : Set X) = K :=
  rfl

/-- Finite-union convergence in `Papers.arxiv_2111_15553.SemimetricClosedBoundedSets` (Lemma 6). -/
theorem tendsto_hausdorffPompeiuDist_iUnion_closedBounded {ι : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ) (s : Finset ι)
    (H : ℕ → ι → SemimetricClosedBoundedSets d) (H₀ : ι → SemimetricClosedBoundedSets d)
    (htend : ∀ i ∈ s,
      Tendsto (fun k ↦ hausdorffPompeiuDist d (H k i) (H₀ i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d (⋃ i ∈ s, (H k i : Set X))
      (⋃ i ∈ s, (H₀ i : Set X))) atTop (𝓝 0) :=
  tendsto_hausdorffPompeiuDist_iUnion d s (fun k i ↦ (H k i : Set X)) (fun i ↦ (H₀ i : Set X))
    (fun i _ ↦ Eventually.of_forall fun k ↦
      hausdorffPompeiuEDist_lt_top_of_isSemimetricBounded hd hΦ (H k i).nonempty (H₀ i).nonempty
        (H k i).isBounded (H₀ i).isBounded)
    htend

/-- Finite-union convergence in `Papers.arxiv_2111_15553.SemimetricCompacts` (Lemma 6). -/
theorem tendsto_hausdorffPompeiuDist_iUnion_compacts {ι : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (s : Finset ι) (H : ℕ → ι → SemimetricCompacts d) (H₀ : ι → SemimetricCompacts d)
    (htend : ∀ i ∈ s,
      Tendsto (fun k ↦ hausdorffPompeiuDist d (H k i) (H₀ i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d (⋃ i ∈ s, (H k i : Set X))
      (⋃ i ∈ s, (H₀ i : Set X))) atTop (𝓝 0) :=
  tendsto_hausdorffPompeiuDist_iUnion_closedBounded hd hΦ s
    (fun k i ↦ (H k i).toSemimetricClosedBoundedSets hd hΦ husc)
    (fun i ↦ (H₀ i).toSemimetricClosedBoundedSets hd hΦ husc)
    htend

/-- Any two members $A, B \in \mathscr{F}(X)$ have finite Hausdorff–Pompeiu distance when $d$
admits a real-valued triangle function. -/
theorem hausdorffPompeiuEDist_lt_top_of_mem_closedBounded {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ) (A B : SemimetricClosedBoundedSets d) :
    hausdorffPompeiuEDist d (A : Set X) (B : Set X) < ⊤ :=
  hausdorffPompeiuEDist_lt_top_of_isSemimetricBounded hd hΦ A.nonempty B.nonempty
    A.isBounded B.isBounded

/-- Induced semimetric structure on $\mathscr{F}(X)$ (Theorem 7): if $(X, d)$ admits a
real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, then $(\mathscr{F}(X), D)$
is a semimetric space. -/
theorem isSemimetric_hausdorffPompeiuDist_closedBounded {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ) :
    IsSemimetric (fun A B : SemimetricClosedBoundedSets d ↦ hausdorffPompeiuDist d A B) := by
  rw [isSemimetric_iff]
  refine ⟨fun A B ↦ hausdorffPompeiuDist_nonneg d A B, fun A B ↦ ?_,
    fun A B ↦ hausdorffPompeiuDist_comm d A B⟩
  constructor
  · intro h0
    have hfin : hausdorffPompeiuEDist d A B < ⊤ :=
      hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ A B
    have hed0 : hausdorffPompeiuEDist d A B = 0 := by
      rw [← ofReal_hausdorffPompeiuDist hfin, h0, ENNReal.ofReal_zero]
    have hsub : ∀ U V : SemimetricClosedBoundedSets d,
        hausdorffPompeiuEDist d U V = 0 → (U : Set X) ⊆ (V : Set X) := by
      intro U V hUV u hu
      have hseq : ∀ n : ℕ, ∃ v ∈ (V : Set X), d u v < 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hlt : hausdorffPompeiuEDist d U V < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [hUV]; exact ENNReal.ofReal_pos.mpr hn
        obtain ⟨v, hvV, huv⟩ := exists_mem_ball_of_hausdorffPompeiuEDist_lt hlt hu
        exact ⟨v, hvV, (ENNReal.ofReal_lt_ofReal_iff hn).mp huv⟩
      choose v hv_mem hv_lt using hseq
      have htend : Tendsto (fun n ↦ d (v n) u) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ hd.nonneg (v n) u) ?_
        intro n
        dsimp only
        rw [hd.comm (v n) u]
        exact (hv_lt n).le
      exact IsSemimetric.mem_of_isClosed_semimetricTopology_of_tendsto hd V.isClosed hv_mem htend
    ext x
    exact ⟨fun hx ↦ hsub A B hed0 hx,
      fun hx ↦ hsub B A (by rw [hausdorffPompeiuEDist_comm]; exact hed0) hx⟩
  · intro hAB
    subst hAB
    exact hausdorffPompeiuDist_self hd A

/-- Induced triangle function on $\mathscr{F}(X)$ (Theorem 7): if $(X, d)$ admits an
upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, then $\Phi$ is
also a triangle function for $D$ on $\mathscr{F}(X)$. -/
theorem isRealTriangleFunction_hausdorffPompeiuDist_closedBounded {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsRealTriangleFunction
      (fun A B : SemimetricClosedBoundedSets d ↦ hausdorffPompeiuDist d A B) Φ := by
  refine ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2.1, fun A B C ↦ ?_⟩
  dsimp only
  rcases eq_or_lt_of_le (hausdorffPompeiuDist_nonneg d A B) with h0 | hpos
  · rw [← h0]
    exact hΦ.nonneg (hausdorffPompeiuDist_nonneg d A C) (hausdorffPompeiuDist_nonneg d C B)
  · refine le_of_forall_lt_imp_le_of_dense fun ε hε ↦ ?_
    by_cases hε0 : ε ≤ 0
    · exact hε0.trans (hΦ.nonneg (hausdorffPompeiuDist_nonneg d A C)
        (hausdorffPompeiuDist_nonneg d C B))
    · have hε_pos : 0 < ε := lt_of_not_ge hε0
      have hfinAB := hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ A B
      have hfinAC := hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ A C
      have hfinCB := hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ C B
      have hlt_ed : ENNReal.ofReal ε < hausdorffPompeiuEDist d A B := by
        rw [← ofReal_hausdorffPompeiuDist hfinAB]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hε
      have hnot : ¬ ((A : Set X) ⊆ ⋃ b ∈ (B : Set X), semimetricBall d b (ENNReal.ofReal ε) ∧
          (B : Set X) ⊆ ⋃ a ∈ (A : Set X), semimetricBall d a (ENNReal.ofReal ε)) := by
        intro ⟨h1, h2⟩
        exact hlt_ed.not_ge
          (hausdorffPompeiuEDist_le_of_subset (ENNReal.ofReal_pos.mpr hε_pos) h1 h2)
      have hstep : ∀ U V W : SemimetricClosedBoundedSets d,
          (∃ u ∈ (U : Set X), ∀ v ∈ (V : Set X), ε ≤ d u v) →
          hausdorffPompeiuEDist d U W < ⊤ → hausdorffPompeiuEDist d W V < ⊤ →
          ε ≤ Φ (hausdorffPompeiuDist d U W) (hausdorffPompeiuDist d W V) := by
        intro U V W ⟨u, hu, huV⟩ hUW hWV
        have hc : ∀ n : ℕ, ∃ w ∈ (W : Set X), d u w < hausdorffPompeiuDist d U W +
            1 / ((n : ℝ) + 1) := fun n ↦
          exists_dist_lt_of_hausdorffPompeiuDist_lt hUW
            (lt_add_of_pos_right _ (by positivity)) hu
        choose w hw_mem hw_lt using hc
        have hb : ∀ n : ℕ, ∃ v ∈ (V : Set X), d (w n) v < hausdorffPompeiuDist d W V +
            1 / ((n : ℝ) + 1) := fun n ↦
          exists_dist_lt_of_hausdorffPompeiuDist_lt hWV
            (lt_add_of_pos_right _ (by positivity)) (hw_mem n)
        choose v hv_mem hv_lt using hb
        have hseq_le : ∀ n : ℕ, ε ≤ Φ (hausdorffPompeiuDist d U W + 1 / ((n : ℝ) + 1))
            (hausdorffPompeiuDist d W V + 1 / ((n : ℝ) + 1)) := fun n ↦ by
          calc ε ≤ d u (v n) := huV (v n) (hv_mem n)
            _ ≤ Φ (d u (w n)) (d (w n) (v n)) := hΦ.triangle u (v n) (w n)
            _ ≤ Φ (hausdorffPompeiuDist d U W + 1 / ((n : ℝ) + 1))
                (hausdorffPompeiuDist d W V + 1 / ((n : ℝ) + 1)) :=
              hΦ.mono (hd.nonneg u (w n)) (hd.nonneg (w n) (v n)) (hw_lt n).le (hv_lt n).le
        have htend : Tendsto (fun n : ℕ ↦ (hausdorffPompeiuDist d U W + 1 / ((n : ℝ) + 1),
            hausdorffPompeiuDist d W V + 1 / ((n : ℝ) + 1))) atTop
            (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)]
              (hausdorffPompeiuDist d U W, hausdorffPompeiuDist d W V)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · rw [nhds_prod_eq]
            refine Tendsto.prodMk ?_ ?_
            · simpa using
                (tendsto_const_nhds (x := hausdorffPompeiuDist d U W)).add
                  tendsto_one_div_add_atTop_nhds_zero_nat
            · simpa using
                (tendsto_const_nhds (x := hausdorffPompeiuDist d W V)).add
                  tendsto_one_div_add_atTop_nhds_zero_nat
          · exact Eventually.of_forall fun n ↦
              ⟨add_nonneg (hausdorffPompeiuDist_nonneg d U W) (by positivity),
                add_nonneg (hausdorffPompeiuDist_nonneg d W V) (by positivity)⟩
        have hmem : (hausdorffPompeiuDist d U W, hausdorffPompeiuDist d W V) ∈
            Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
          ⟨hausdorffPompeiuDist_nonneg d U W, hausdorffPompeiuDist_nonneg d W V⟩
        refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
        have hlt_b := husc (hausdorffPompeiuDist d U W, hausdorffPompeiuDist d W V) hmem b hb
        obtain ⟨n, hn⟩ := (htend.eventually hlt_b).exists
        exact ((hseq_le n).trans_lt hn).le
      rw [not_and_or] at hnot
      rcases hnot with hnotA | hnotB
      · obtain ⟨a, haA, ha_not⟩ := Set.not_subset.mp hnotA
        have haB : ∀ b ∈ (B : Set X), ε ≤ d a b := fun b hbB ↦ by
          by_contra hlt
          exact ha_not (Set.mem_iUnion₂.mpr ⟨b, hbB, (mem_semimetricBall_ofReal hε_pos).mpr
            (not_le.mp hlt)⟩)
        exact hstep A B C ⟨a, haA, haB⟩ hfinAC hfinCB
      · obtain ⟨b, hbB, hb_not⟩ := Set.not_subset.mp hnotB
        have hbA : ∀ a ∈ (A : Set X), ε ≤ d b a := fun a haA ↦ by
          by_contra hlt
          exact hb_not (Set.mem_iUnion₂.mpr ⟨a, haA, (mem_semimetricBall_ofReal hε_pos).mpr
            (not_le.mp hlt)⟩)
        have hfinBC : hausdorffPompeiuEDist d B C < ⊤ := by
          rw [hausdorffPompeiuEDist_comm]; exact hfinCB
        have hfinCA : hausdorffPompeiuEDist d C A < ⊤ := by
          rw [hausdorffPompeiuEDist_comm]; exact hfinAC
        have hres := hstep B A C ⟨b, hbB, hbA⟩ hfinBC hfinCA
        rwa [hausdorffPompeiuDist_comm d B C, hausdorffPompeiuDist_comm d C A,
          hΦ.symm (hausdorffPompeiuDist_nonneg d C B) (hausdorffPompeiuDist_nonneg d A C)] at hres

/-- Consequently, $(\mathscr{F}(X), D)$ is a regular semimetric space whenever $(X, d)$ admits an
upper semicontinuous real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$. -/
theorem isRegularSemimetric_hausdorffPompeiuDist_closedBounded {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsRegularSemimetric
      (fun A B : SemimetricClosedBoundedSets d ↦ hausdorffPompeiuDist d A B) :=
  (isRealTriangleFunction_hausdorffPompeiuDist_closedBounded hd hΦ husc)
    |>.isRegularSemimetric_of_upperSemicontinuousOn
      (isSemimetric_hausdorffPompeiuDist_closedBounded hd hΦ) husc

/-- Induced semimetric structure on $\mathscr{K}(X)$ (Theorem 7): if $(X, d)$ admits an
upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, then
$(\mathscr{K}(X), D)$ is a semimetric space. -/
theorem isSemimetric_hausdorffPompeiuDist_compacts {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsSemimetric (fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B) := by
  have hF := isSemimetric_hausdorffPompeiuDist_closedBounded hd hΦ
  let emb : SemimetricCompacts d → SemimetricClosedBoundedSets d :=
    fun K ↦ K.toSemimetricClosedBoundedSets hd hΦ husc
  rw [isSemimetric_iff]
  refine ⟨fun A B ↦ hausdorffPompeiuDist_nonneg d A B, fun A B ↦ ?_,
    fun A B ↦ hausdorffPompeiuDist_comm d A B⟩
  constructor
  · intro h0
    have heq := (hF.eq_zero_iff (x := emb A) (y := emb B)).mp h0
    ext x
    exact Set.ext_iff.mp (congrArg (fun S : SemimetricClosedBoundedSets d ↦ (S : Set X)) heq) x
  · intro hAB; subst hAB; exact hausdorffPompeiuDist_self hd A

/-- Induced triangle function on $\mathscr{K}(X)$ (Theorem 7): if $(X, d)$ admits an
upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, then $\Phi$ is
also a triangle function for $D$ on $\mathscr{K}(X)$. -/
theorem isRealTriangleFunction_hausdorffPompeiuDist_compacts {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsRealTriangleFunction (fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B) Φ := by
  have hF := isRealTriangleFunction_hausdorffPompeiuDist_closedBounded hd hΦ husc
  let emb : SemimetricCompacts d → SemimetricClosedBoundedSets d :=
    fun K ↦ K.toSemimetricClosedBoundedSets hd hΦ husc
  exact ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2.1,
    fun A B C ↦ hF.triangle (emb A) (emb B) (emb C)⟩

/-- Consequently, $(\mathscr{K}(X), D)$ is a regular semimetric space whenever $(X, d)$ admits an
upper semicontinuous real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$. -/
theorem isRegularSemimetric_hausdorffPompeiuDist_compacts {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsRegularSemimetric (fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B) :=
  (isRealTriangleFunction_hausdorffPompeiuDist_compacts hd hΦ husc)
    |>.isRegularSemimetric_of_upperSemicontinuousOn
      (isSemimetric_hausdorffPompeiuDist_compacts hd hΦ husc) husc

end ClosedBoundedSets

/-! ### Blaschke's completeness theorems for $\mathscr{F}(X)$ and $\mathscr{K}(X)$ -/

section Blaschke

variable {X : Type*}

private lemma exists_antitone_nullseq_tri {Φ : ℝ → ℝ → ℝ} (hΦ0 : Φ 0 0 = 0)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ eps : ℕ → ℝ, eps 0 = ε ∧ (∀ k, 0 < eps k) ∧ (∀ k, eps (k + 1) ≤ eps k / 2) ∧
      (∀ k, Φ (eps (k + 1)) (eps (k + 1)) < eps k) := by
  have hstep : ∀ r : {r : ℝ // 0 < r},
      ∃ s : {s : ℝ // 0 < s}, s.1 ≤ r.1 / 2 ∧ Φ s.1 s.1 < r.1 := fun r ↦ by
    have hlt := husc (0, 0) ⟨le_rfl, le_rfl⟩ r.1 (by simpa [hΦ0] using r.2)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp hlt
    let s : ℝ := min (r.1 / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos r.2) (half_pos hδ)
    have hball : (s, s) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs_pos, max_self]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    exact ⟨⟨s, hs_pos⟩, min_le_left _ _, hδ_lt ⟨hball, hs_pos.le, hs_pos.le⟩⟩
  let next : {r : ℝ // 0 < r} → {r : ℝ // 0 < r} := fun r ↦ (hstep r).choose
  let seqAux : ℕ → {r : ℝ // 0 < r} := Nat.rec ⟨ε, hε⟩ fun _ cur ↦ next cur
  refine ⟨fun k ↦ (seqAux k).1, rfl, fun k ↦ (seqAux k).2,
    fun k ↦ (hstep (seqAux k)).choose_spec.1, fun k ↦ (hstep (seqAux k)).choose_spec.2⟩

private lemma antitone_and_tendsto_of_succ_le_half {eps : ℕ → ℝ} (hpos : ∀ k, 0 < eps k)
    (hle : ∀ k, eps (k + 1) ≤ eps k / 2) :
    Antitone eps ∧ Tendsto eps atTop (𝓝 0) := by
  have hanti : Antitone eps := antitone_nat_of_succ_le fun k ↦
    (hle k).trans (half_lt_self (hpos k)).le
  have hpow : ∀ k : ℕ, eps k ≤ (1 / 2 : ℝ) ^ k * eps 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      calc eps (m + 1) ≤ eps m / 2 := hle m
        _ ≤ ((1 / 2 : ℝ) ^ m * eps 0) / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (m + 1) * eps 0 := by rw [pow_succ]; ring
  have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto eps atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hhalf.mul_const (eps 0)) (fun k ↦ (hpos k).le) hpow
  exact ⟨hanti, htend⟩

private def blaschkeLimSet (d : X → X → ℝ) (A : ℕ → SemimetricClosedBoundedSets d) : Set X :=
  {x : X | ∃ u : ℕ → X, (∀ k, u k ∈ (A k : Set X)) ∧ Tendsto (fun k ↦ d (u k) x) atTop (𝓝 0)}

private lemma blaschkeLimSet_mem_ball_of_approx {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    {A : ℕ → SemimetricClosedBoundedSets d} {ε : ℝ} (hε : 0 < ε)
    {eps : ℕ → ℝ} (heps0 : eps 0 = ε) (heps_pos : ∀ k, 0 < eps k) (heps_anti : Antitone eps)
    (heps_tri : ∀ k, Φ (eps (k + 1)) (eps (k + 1)) < eps k)
    {N0 n : ℕ} (hN0 : ∀ p q : ℕ, N0 ≤ p → N0 ≤ q → hausdorffPompeiuDist d (A p) (A q) < eps 2)
    (hn : N0 ≤ n) {x : X} (hx : x ∈ blaschkeLimSet d A) :
    x ∈ ⋃ y ∈ (A n : Set X), semimetricBall d y (ENNReal.ofReal ε) := by
  obtain ⟨u, hu_mem, hu_tend⟩ := hx
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_tend (eps 1) (heps_pos 1)
  let k := max K N0
  have hdk : d (u k) x < eps 1 := by
    have hk' := hK k (le_max_left K N0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u k) x)] at hk'
  have hdist_kn : hausdorffPompeiuDist d (A k) (A n) < eps 1 :=
    (hN0 k n (le_max_right K N0) hn).trans_le (heps_anti (by omega : 1 ≤ 2))
  have hfin_kn := hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ (A k) (A n)
  obtain ⟨y, hy_mem, huky⟩ :=
    exists_dist_lt_of_hausdorffPompeiuDist_lt hfin_kn hdist_kn (hu_mem k)
  have hxy : d x y < ε := calc
    d x y ≤ Φ (d x (u k)) (d (u k) y) := hΦ.triangle x y (u k)
    _ ≤ Φ (eps 1) (eps 1) := by
      refine hΦ.mono (hd.nonneg x (u k)) (hd.nonneg (u k) y) ?_ huky.le
      rw [hd.comm x (u k)]; exact hdk.le
    _ < eps 0 := heps_tri 0
    _ = ε := heps0
  exact Set.mem_iUnion₂.mpr ⟨y, hy_mem, (mem_semimetricBall_ofReal hε).mpr hxy⟩

private lemma blaschkeLimSet_approx {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {A : ℕ → SemimetricClosedBoundedSets d}
    (hCauchy : IsSemimetricCauchy
      (fun U V : SemimetricClosedBoundedSets d ↦ hausdorffPompeiuDist d U V) A) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (blaschkeLimSet d A ⊆ ⋃ y ∈ (A n : Set X), semimetricBall d y (ENNReal.ofReal ε)) ∧
      ((A n : Set X) ⊆ ⋃ x ∈ blaschkeLimSet d A, semimetricBall d x (ENNReal.ofReal ε)) := by
  classical
  rw [isSemimetricComplete_iff] at hcomp
  rw [isSemimetricCauchy_iff] at hCauchy
  intro ε hε
  obtain ⟨eps, heps0, heps_pos, heps_half, heps_tri⟩ :=
    exists_antitone_nullseq_tri hΦ.zero_zero husc hε
  obtain ⟨heps_anti, heps_tend⟩ := antitone_and_tendsto_of_succ_le_half heps_pos heps_half
  have hthresh : ∀ j : ℕ, ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q →
      hausdorffPompeiuDist d (A p) (A q) < eps (j + 2) :=
    fun j ↦ hCauchy (eps (j + 2)) (heps_pos (j + 2))
  choose N hN_spec using hthresh
  refine ⟨N 0, fun n hn ↦ ⟨fun _ hx ↦ blaschkeLimSet_mem_ball_of_approx hd hΦ hε heps0
    heps_pos heps_anti heps_tri (hN_spec 0) hn hx, fun y hy ↦ ?_⟩⟩
  let ℓAux : ℕ → ℕ := Nat.rec n fun j prev ↦ max (prev + 1) (N (j + 1))
  have hℓ0 : ℓAux 0 = n := rfl
  have hℓ_strict : StrictMono ℓAux := strictMono_nat_of_lt_succ fun j ↦
    (Nat.lt_succ_self (ℓAux j)).trans_le (le_max_left _ _)
  have hℓ_ge : ∀ j : ℕ, N j ≤ ℓAux j := fun j ↦ by
    cases j with
    | zero => simpa [hℓ0] using hn
    | succ j => exact le_max_right _ _
  have hD_ℓ : ∀ j k, ℓAux j ≤ k →
      hausdorffPompeiuDist d (A (ℓAux j)) (A k) < eps (j + 2) := fun j k hk ↦
    hN_spec j (ℓAux j) k (hℓ_ge j) ((hℓ_ge j).trans hk)
  have hxℓ_step : ∀ j (z : X), z ∈ (A (ℓAux j) : Set X) →
      ∃ z' ∈ (A (ℓAux (j + 1)) : Set X), d z z' < eps (j + 2) := fun j z hz ↦
    exists_dist_lt_of_hausdorffPompeiuDist_lt
      (hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ _ _)
      (hD_ℓ j (ℓAux (j + 1)) (hℓ_strict.monotone (Nat.le_succ j))) hz
  let xℓSig : (j : ℕ) → {z : X // z ∈ (A (ℓAux j) : Set X)} :=
    Nat.rec ⟨y, hy⟩ fun j cur ↦ ⟨(hxℓ_step j cur.1 cur.2).choose,
      (hxℓ_step j cur.1 cur.2).choose_spec.1⟩
  let xℓ : ℕ → X := fun j ↦ (xℓSig j).1
  have hxℓ_mem : ∀ j, xℓ j ∈ (A (ℓAux j) : Set X) := fun j ↦ (xℓSig j).2
  have hxℓ_adj : ∀ j, d (xℓ j) (xℓ (j + 1)) < eps (j + 2) := fun j ↦
    (hxℓ_step j (xℓSig j).1 (xℓSig j).2).choose_spec.2
  have hbucket : ∀ k, n ≤ k → ∃ j : ℕ, ℓAux j ≤ k ∧ k < ℓAux (j + 1) := by
    intro k hk
    have hex : ∃ j : ℕ, k < ℓAux (j + 1) :=
      ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hℓ_strict.id_le (k + 1))⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hj0 | hjpos
    · simpa [hj0, hℓ0] using hk
    · have hnot := Nat.find_min hex (Nat.sub_lt hjpos zero_lt_one)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hnot
      exact not_lt.mp hnot
  have hu_ex : ∀ k : ℕ, ∃ z ∈ (A k : Set X),
      (∀ j : ℕ, ℓAux j ≤ k → k < ℓAux (j + 1) → d (xℓ j) z < eps (j + 2)) ∧
      (∀ j : ℕ, k = ℓAux j → z = xℓ j) := by
    intro k
    by_cases hk : n ≤ k
    · obtain ⟨j, hj1, hj2⟩ := hbucket k hk
      have hj_uniq : ∀ j', ℓAux j' ≤ k → k < ℓAux (j' + 1) → j' = j := fun j' hj'1 hj'2 ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_le_of_gt (hj'2.trans_le (hℓ_strict.monotone (Nat.succ_le_of_lt hlt))) hj1
        · exact not_le_of_gt (hj2.trans_le (hℓ_strict.monotone (Nat.succ_le_of_lt hgt))) hj'1
      have hj_eq_ℓ : ∀ j', k = ℓAux j' → j' = j := fun j' hkj' ↦
        hj_uniq j' hkj'.symm.le (hkj' ▸ hℓ_strict (Nat.lt_succ_self j'))
      rcases eq_or_ne k (ℓAux j) with hkeq | hkeq
      · refine ⟨xℓ j, hkeq ▸ hxℓ_mem j, fun j' hj'1 hj'2 ↦ ?_, fun j' hkj' ↦ ?_⟩
        · rw [hj_uniq j' hj'1 hj'2]
          simpa only [← hkeq, hd.self] using heps_pos (j + 2)
        · rw [hj_eq_ℓ j' hkj']
      · obtain ⟨z, hzA, hxz⟩ := exists_dist_lt_of_hausdorffPompeiuDist_lt
          (hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ (A (ℓAux j)) (A k))
          (hD_ℓ j k hj1) (hxℓ_mem j)
        refine ⟨z, hzA, fun j' hj'1 hj'2 ↦ by rwa [hj_uniq j' hj'1 hj'2],
          fun j' hkj' ↦ False.elim (hkeq (hj_eq_ℓ j' hkj' ▸ hkj'))⟩
    · obtain ⟨z, hzA⟩ := (A k).nonempty
      refine ⟨z, hzA,
        fun j hj1 _ ↦ False.elim (hk ((hℓ0 ▸ hℓ_strict.monotone (Nat.zero_le j)).trans hj1)),
        fun j hkj ↦ False.elim (hk (hkj ▸ hℓ0 ▸ hℓ_strict.monotone (Nat.zero_le j)))⟩
  choose u hu_mem hu_near hu_ℓ using hu_ex
  have hxℓ_add : ∀ t i : ℕ, d (xℓ i) (xℓ (i + t)) < eps (i + 1) := fun t ↦ by
    induction t with
    | zero => intro i; simp [hd.self, heps_pos]
    | succ t ih =>
      intro i
      calc d (xℓ i) (xℓ (i + (t + 1)))
          ≤ Φ (d (xℓ i) (xℓ (i + 1))) (d (xℓ (i + 1)) (xℓ (i + 1 + t))) := by
            rw [show i + (t + 1) = i + 1 + t by omega]
            exact hΦ.triangle _ _ _
        _ ≤ Φ (eps (i + 2)) (eps (i + 2)) :=
          hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) (hxℓ_adj i).le (ih (i + 1)).le
        _ < eps (i + 1) := heps_tri (i + 1)
  have hxℓ_le : ∀ {i j : ℕ}, i ≤ j → d (xℓ i) (xℓ j) < eps (i + 1) := by
    intro i j hij
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hxℓ_add t i
  have hu_cauchy : IsSemimetricCauchy d u := by
    rw [isSemimetricCauchy_iff_le hd.comm]
    intro η hη
    obtain ⟨r, hr⟩ := (heps_tend.eventually (Iio_mem_nhds hη)).exists
    refine ⟨ℓAux (r + 1), fun l m hl hlm ↦ ?_⟩
    have hnl : n ≤ l := (hℓ0 ▸ hℓ_strict.monotone (Nat.zero_le (r + 1))).trans hl
    obtain ⟨a, ha1, ha2⟩ := hbucket l hnl
    obtain ⟨b, hb1, hb2⟩ := hbucket m (hnl.trans hlm)
    have hra : r + 1 ≤ a := Nat.lt_succ_iff.mp (hℓ_strict.lt_iff_lt.mp (hl.trans_lt ha2))
    have hab : a ≤ b :=
      Nat.lt_succ_iff.mp (hℓ_strict.lt_iff_lt.mp ((ha1.trans hlm).trans_lt hb2))
    have h_am : d (xℓ a) (u m) < eps a := calc
      d (xℓ a) (u m) ≤ Φ (d (xℓ a) (xℓ b)) (d (xℓ b) (u m)) := hΦ.triangle _ _ _
      _ ≤ Φ (eps (a + 1)) (eps (a + 1)) :=
        hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) (hxℓ_le hab).le
          ((hu_near m b hb1 hb2).le.trans (heps_anti (by omega : a + 1 ≤ b + 2)))
      _ < eps a := heps_tri a
    have h_lm : d (u l) (u m) < eps r := calc
      d (u l) (u m) ≤ Φ (d (u l) (xℓ a)) (d (xℓ a) (u m)) := hΦ.triangle _ _ _
      _ ≤ Φ (eps (r + 1)) (eps (r + 1)) := by
        refine hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) ?_
          (h_am.le.trans (heps_anti (by omega : r + 1 ≤ a)))
        rw [hd.comm (u l) (xℓ a)]
        exact (hu_near l a ha1 ha2).le.trans (heps_anti (by omega : r + 1 ≤ a + 2))
      _ < eps r := heps_tri r
    exact h_lm.trans hr
  obtain ⟨x, hx_tend⟩ := hcomp u hu_cauchy
  have hx_tend' : Tendsto (fun k ↦ d (u k) x) atTop (𝓝 0) := by
    simpa only [hd.comm x] using hx_tend
  have hx_sub : Tendsto (fun j ↦ d (xℓ j) x) atTop (𝓝 0) := by
    have hcomp_ℓ := hx_tend'.comp hℓ_strict.tendsto_atTop
    simpa only [Function.comp_def, hu_ℓ _ _ rfl] using hcomp_ℓ
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hx_sub (eps 1) (heps_pos 1)
  have hj0 := hj j le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (xℓ j) x)] at hj0
  have hyx : d y x < ε := calc
    d y x ≤ Φ (d (xℓ 0) (xℓ j)) (d (xℓ j) x) := hΦ.triangle _ _ _
    _ ≤ Φ (eps 1) (eps 1) :=
      hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) (hxℓ_le (Nat.zero_le j)).le hj0.le
    _ < eps 0 := heps_tri 0
    _ = ε := heps0
  exact Set.mem_iUnion₂.mpr ⟨x, ⟨u, hu_mem, hx_tend'⟩, (mem_semimetricBall_ofReal hε).mpr hyx⟩

private lemma blaschkeLimSet_isSemimetricBounded {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    {A : ℕ → SemimetricClosedBoundedSets d} {n₀ : ℕ}
    (hn₀ : blaschkeLimSet d A ⊆ ⋃ y ∈ (A n₀ : Set X), semimetricBall d y (ENNReal.ofReal 1)) :
    IsSemimetricBounded d (blaschkeLimSet d A) := by
  let α := semimetricDiam d (A n₀)
  have hα : 0 ≤ α := IsSemimetricBounded.semimetricDiam_nonneg
  refine isSemimetricBounded_iff_exists.mpr
    ⟨Φ 1 (Φ α 1), hΦ.nonneg zero_le_one (hΦ.nonneg hα zero_le_one), fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  obtain ⟨y₁, hy₁, hxy₁⟩ := Set.mem_iUnion₂.mp (hn₀ hx₁)
  obtain ⟨y₂, hy₂, hxy₂⟩ := Set.mem_iUnion₂.mp (hn₀ hx₂)
  rw [mem_semimetricBall_ofReal zero_lt_one] at hxy₁ hxy₂
  have hyy : d y₁ y₂ ≤ α := (A n₀).isBounded.dist_le_semimetricDiam hy₁ hy₂
  calc d x₁ x₂ ≤ Φ (d x₁ y₁) (d y₁ x₂) := hΦ.triangle x₁ x₂ y₁
    _ ≤ Φ (d x₁ y₁) (Φ (d y₁ y₂) (d y₂ x₂)) :=
      hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) le_rfl (hΦ.triangle y₁ x₂ y₂)
    _ ≤ Φ 1 (Φ α 1) := by
      refine hΦ.mono (hd.nonneg _ _) (hΦ.nonneg (hd.nonneg _ _) (hd.nonneg _ _)) hxy₁.le ?_
      refine hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) hyy ?_
      rw [hd.comm y₂ x₂]; exact hxy₂.le

private lemma blaschkeLimSet_isClosed {d : X → X → ℝ} (hd : IsSemimetric d)
    (hreg : IsRegularSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {A : ℕ → SemimetricClosedBoundedSets d}
    (hlim_fin : ∀ n, hausdorffPompeiuEDist d (A n) (blaschkeLimSet d A) < ⊤)
    (hlim_tend : Tendsto (fun n ↦ hausdorffPompeiuDist d (A n) (blaschkeLimSet d A))
      atTop (𝓝 0)) :
    @IsClosed X (semimetricTopology d) (blaschkeLimSet d A) := by
  let _ : TopologicalSpace X := semimetricTopology d
  rw [← closure_subset_iff_isClosed]
  intro z hz
  let δ : ℕ → ℝ := fun n ↦ hausdorffPompeiuDist d (A n) (blaschkeLimSet d A) + 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦
    add_pos_of_nonneg_of_pos (hausdorffPompeiuDist_nonneg _ _ _) (by positivity)
  have hzn : ∀ n : ℕ, ∃ zn ∈ blaschkeLimSet d A, d zn z < δ n := fun n ↦ by
    have hnhds : {w : X | d z w < δ n} ∈ 𝓝 z :=
      (mem_nhds_semimetricTopology_iff hreg).mpr ⟨δ n, hδ_pos n, Subset.rfl⟩
    obtain ⟨zn, hzn_ball, hzn_lim⟩ := (mem_closure_iff_nhds.mp hz) _ hnhds
    exact ⟨zn, hzn_lim, by rw [hd.comm]; exact hzn_ball⟩
  choose zn hzn_mem hzn_lt using hzn
  have hxn : ∀ n : ℕ, ∃ xn ∈ (A n : Set X), d xn (zn n) < δ n := fun n ↦ by
    have hlt : hausdorffPompeiuDist d (blaschkeLimSet d A) (A n) < δ n := by
      rw [hausdorffPompeiuDist_comm]
      exact lt_add_of_pos_right _ (by positivity)
    have hfin' : hausdorffPompeiuEDist d (blaschkeLimSet d A) (A n) < ⊤ := by
      rw [hausdorffPompeiuEDist_comm]; exact hlim_fin n
    obtain ⟨xn, hxnA, hzx⟩ := exists_dist_lt_of_hausdorffPompeiuDist_lt hfin' hlt (hzn_mem n)
    exact ⟨xn, hxnA, by rw [hd.comm]; exact hzx⟩
  choose xn hxn_mem hxn_lt using hxn
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    dsimp only [δ]
    simpa using hlim_tend.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hΦ_tend : Tendsto (fun n ↦ Φ (δ n) (δ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt := husc (0, 0) ⟨le_rfl, le_rfl⟩ ε (by simpa [hΦ.zero_zero] using hε)
    obtain ⟨r, hr, hr_lt⟩ := Metric.mem_nhdsWithin_iff.mp hlt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_tend r hr
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hδn_lt : δ n < r := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_pos n).le] at this
    have hball : (δ n, δ n) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n), max_self]
      exact hδn_lt
    have hΦlt : Φ (δ n) (δ n) < ε := hr_lt ⟨hball, (hδ_pos n).le, (hδ_pos n).le⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ.nonneg (hδ_pos n).le (hδ_pos n).le)]
  have hxz_tend : Tendsto (fun n ↦ d (xn n) z) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦ_tend
      (fun n ↦ hd.nonneg (xn n) z) fun n ↦ ?_
    calc d (xn n) z ≤ Φ (d (xn n) (zn n)) (d (zn n) z) := hΦ.triangle _ _ _
      _ ≤ Φ (δ n) (δ n) := hΦ.mono (hd.nonneg _ _) (hd.nonneg _ _) (hxn_lt n).le (hzn_lt n).le
  exact ⟨xn, hxn_mem, hxz_tend⟩

/-- **Blaschke's First Completeness Theorem (Theorem 8)**: if $(X, d)$ is a complete
semimetric space with an upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to
\mathbb{R}_+$, then $(\mathscr{F}(X), D)$ is complete. -/
theorem isSemimetricComplete_hausdorffPompeiuDist_closedBounded {d : X → X → ℝ}
    (hd : IsSemimetric d) (hcomp : IsSemimetricComplete d) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsSemimetricComplete
      (fun A B : SemimetricClosedBoundedSets d ↦ hausdorffPompeiuDist d A B) := by
  have hreg : IsRegularSemimetric d := hΦ.isRegularSemimetric_of_upperSemicontinuousOn hd husc
  rw [isSemimetricComplete_iff]
  intro A hCauchy
  have happrox := blaschkeLimSet_approx hd hcomp hΦ husc hCauchy
  have hlim_ne : (blaschkeLimSet d A).Nonempty := by
    obtain ⟨n₀, hn₀⟩ := happrox 1 zero_lt_one
    obtain ⟨y, hy⟩ := (A n₀).nonempty
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp ((hn₀ n₀ le_rfl).2 hy)
    exact ⟨x, hx⟩
  have hlim_bdd : IsSemimetricBounded d (blaschkeLimSet d A) := by
    obtain ⟨n₀, hn₀⟩ := happrox 1 zero_lt_one
    exact blaschkeLimSet_isSemimetricBounded hd hΦ (hn₀ n₀ le_rfl).1
  have hlim_fin : ∀ n, hausdorffPompeiuEDist d (A n) (blaschkeLimSet d A) < ⊤ := fun n ↦
    hausdorffPompeiuEDist_lt_top_of_isSemimetricBounded hd hΦ (A n).nonempty hlim_ne
      (A n).isBounded hlim_bdd
  have hlim_tend :
      Tendsto (fun n ↦ hausdorffPompeiuDist d (A n) (blaschkeLimSet d A)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := happrox (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffPompeiuDist_nonneg _ _ _)]
    have hed := hausdorffPompeiuEDist_le_of_subset (ENNReal.ofReal_pos.mpr (half_pos hε))
      (hn₀ n hn).2 (hn₀ n hn).1
    have hle : hausdorffPompeiuDist d (A n) (blaschkeLimSet d A) ≤ ε / 2 := by
      rw [hausdorffPompeiuDist_def]
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hed
    exact hle.trans_lt (half_lt_self hε)
  have hlim_closed := blaschkeLimSet_isClosed hd hreg hΦ husc hlim_fin hlim_tend
  refine ⟨SemimetricClosedBoundedSets.mk (blaschkeLimSet d A) hlim_ne hlim_closed hlim_bdd, ?_⟩
  simpa only [hausdorffPompeiuDist_comm d (blaschkeLimSet d A), SemimetricClosedBoundedSets.coe_mk]
    using hlim_tend

/-- **Blaschke's Second Completeness Theorem (Theorem 9)**: if $(X, d)$ is a complete
semimetric space with an upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to
\mathbb{R}_+$, then $(\mathscr{K}(X), D)$ is complete. -/
theorem isSemimetricComplete_hausdorffPompeiuDist_compacts {d : X → X → ℝ}
    (hd : IsSemimetric d) (hcomp : IsSemimetricComplete d) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsSemimetricComplete (fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B) := by
  have hreg : IsRegularSemimetric d := hΦ.isRegularSemimetric_of_upperSemicontinuousOn hd husc
  have hBlaschke1 := isSemimetricComplete_hausdorffPompeiuDist_closedBounded hd hcomp hΦ husc
  rw [isSemimetricComplete_iff] at hBlaschke1 ⊢
  intro u hu
  rw [isSemimetricCauchy_iff] at hu
  let emb : SemimetricCompacts d → SemimetricClosedBoundedSets d :=
    fun K ↦ K.toSemimetricClosedBoundedSets hd hΦ husc
  obtain ⟨A, hA_tend⟩ := hBlaschke1 (fun k ↦ emb (u k)) (by
    rw [isSemimetricCauchy_iff]; exact hu)
  have hA_tb : IsSemimetricTotallyBounded d (A : Set X) := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := hreg.exists_lt hε
    have hA_tend' : Tendsto (fun k ↦ hausdorffPompeiuDist d A (u k)) atTop (𝓝 0) := hA_tend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA_tend' δ hδ
    have hDN : hausdorffPompeiuDist d A (u N) < δ := by
      have h0 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffPompeiuDist_nonneg _ _ _)] at h0
    have hfinN : hausdorffPompeiuEDist d A (u N) < ⊤ :=
      hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ A (emb (u N))
    have huN_tb : IsSemimetricTotallyBounded d (u N : Set X) :=
      IsRegularSemimetric.isSemimetricTotallyBounded_of_isCompact hreg (u N).isCompact
    obtain ⟨P, hP⟩ := huN_tb δ hδ
    refine ⟨P, fun a ha ↦ ?_⟩
    obtain ⟨y, hy, hay⟩ := exists_dist_lt_of_hausdorffPompeiuDist_lt hfinN hDN ha
    obtain ⟨p, hpP, hyp⟩ := Set.mem_iUnion₂.mp (hP hy)
    rw [mem_semimetricBall_ofReal hδ] at hyp
    exact Set.mem_iUnion₂.mpr ⟨p, hpP, (mem_semimetricBall_ofReal hε).mpr (hδ_lt a y p hay hyp)⟩
  have hA_comp : @IsCompact X (semimetricTopology d) (A : Set X) :=
    (IsRegularSemimetric.isCompact_semimetricTopology_iff hreg hcomp).mpr ⟨A.isClosed, hA_tb⟩
  exact ⟨⟨A, A.nonempty, hA_comp⟩, hA_tend⟩

end Blaschke

end Papers.arxiv_2111_15553
