module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.InformationTheory.Hamming

/-!
# VC-Dimension on the Boolean Hypercube and Dudley's Lower Bound

This file formalizes the definition of VC-dimension for subsets $A \subseteq \{0, 1\}^n$ of the
Boolean hypercube, its equivalence with Mathlib's set-family VC-dimension `Finset.vcDim`, the
relationship between $\ell_2$ distance and Hamming distance on $\{0, 1\}^n$, and Dudley's
VC-dimension lower bound (Lemma 6 in Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu,
`arXiv:2111.01060`, citing Theorem 14.12 in Ledoux–Talagrand).

## Main declarations

* `Papers.arxiv_2111_01060.restrictCoords`: Coordinate restriction $x|_I : I \to \mathrm{Bool}$
  of a Boolean vector $x : \mathrm{Fin}\,n \to \mathrm{Bool}$ to $I \subseteq \mathrm{Fin}\,n$.
* `Papers.arxiv_2111_01060.ShattersCoords`: Coordinate shattering predicate
  $A|_I = \{0, 1\}^{|I|}$ for $A \subseteq \{0, 1\}^n$ and $I \subseteq \mathrm{Fin}\,n$.
* `Papers.arxiv_2111_01060.vcDimBool`: VC-dimension $\mathsf{vc}(A)$ of a subset
  $A \subseteq \{0, 1\}^n$.
* `Papers.arxiv_2111_01060.boolVecEquivFinset`: Canonical equivalence between
  $\mathrm{Fin}\,n \to \mathrm{Bool}$ and $\mathrm{Finset}\,(\mathrm{Fin}\,n)$.
* `Papers.arxiv_2111_01060.shattersCoords_iff_finset_shatters`: Equivalence between
  `ShattersCoords` and `Finset.Shatters`.
* `Papers.arxiv_2111_01060.vcDimBool_eq_finset_vcDim`: Equality between `vcDimBool` and
  `Finset.vcDim`.
* `Papers.arxiv_2111_01060.exists_shattersCoords_card_eq_vcDimBool`: Existence of a shattered
  coordinate set of cardinality $\mathsf{vc}(A)$ when $A$ is nonempty.
* `Papers.arxiv_2111_01060.card_le_sum_choose_vcDimBool`: Sauer–Shelah lemma on $\{0, 1\}^n$.
* `Papers.arxiv_2111_01060.l2DistSqBool`, `Papers.arxiv_2111_01060.l2DistBool`: Squared
  $\ell_2$ distance and $\ell_2$ distance on $\{0, 1\}^n$.
* `Papers.arxiv_2111_01060.l2DistSqBool_eq_hammingDist`: Identity
  $\|x - y\|_{\ell_2}^2 = d_{\mathrm{Ham}}(x, y)$ on $\{0, 1\}^n$.
* `Papers.arxiv_2111_01060.vcDimBool_ge_of_hammingDist_ge`,
  `Papers.arxiv_2111_01060.vcDimBool_ge_of_l2DistBool_ge`: Dudley's VC-dimension lower bound
  $\mathsf{vc}(A) \ge \frac{1}{6} \frac{\ln |A|}{\ln(2/\varepsilon)}$ for
  $\varepsilon \sqrt{n}$-separated subsets $A \subseteq \{0, 1\}^n$.

## Source correspondence

* Definition of VC-dimension (`LCCreduction.tex`, lines 38–40, `arXiv:2111.01060`) ↔
  `Papers.arxiv_2111_01060.ShattersCoords`, `Papers.arxiv_2111_01060.vcDimBool`,
  `Papers.arxiv_2111_01060.exists_shattersCoords_card_eq_vcDimBool`.
* Lemma 6 (`\label{lem:vc_dimmension}`, `LCCreduction.tex`, lines 44–48, `arXiv:2111.01060`) ↔
  `Papers.arxiv_2111_01060.vcDimBool_ge_of_l2DistBool_ge`,
  `Papers.arxiv_2111_01060.vcDimBool_ge_of_hammingDist_ge`.
* $\ell_2$ vs. Hamming distance relation (`LCCreduction.tex`, lines 53–54, `arXiv:2111.01060`) ↔
  `Papers.arxiv_2111_01060.l2DistSqBool_eq_hammingDist`,
  `Papers.arxiv_2111_01060.l2DistBool_ge_iff_hammingDist_ge`.

-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Coordinate Restriction, Shattering, and VC-Dimension on $\{0, 1\}^n$ -/

/-- Restriction of a Boolean vector `x : Fin n → Bool` to a subset of coordinates
`I : Finset (Fin n)`. -/
def restrictCoords {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) : I → Bool :=
  fun i ↦ x i.1

theorem restrictCoords_def {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) :
    restrictCoords I x = fun i ↦ x i.1 := by
  rfl

@[simp, grind =]
theorem restrictCoords_apply {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) (i : I) :
    restrictCoords I x i = x i.1 := by
  rfl

/-- A subset `A ⊆ {0, 1}^n` shatters a coordinate set `I ⊆ Fin n` if every Boolean pattern
`f : I → Bool` is realized as the restriction `x|_I` of some `x ∈ A`. -/
def ShattersCoords {n : ℕ} (A : Finset (Fin n → Bool)) (I : Finset (Fin n)) : Prop :=
  ∀ f : I → Bool, ∃ x ∈ A, restrictCoords I x = f

theorem shattersCoords_def {n : ℕ} (A : Finset (Fin n → Bool)) (I : Finset (Fin n)) :
    ShattersCoords A I ↔ ∀ f : I → Bool, ∃ x ∈ A, restrictCoords I x = f := by
  rfl

/-- Coordinate shattering on the finite Boolean hypercube is decidable. -/
instance instDecidablePredShattersCoords {n : ℕ} (A : Finset (Fin n → Bool)) :
    DecidablePred (ShattersCoords A) :=
  fun I ↦ decidable_of_iff (∀ f : I → Bool, ∃ x ∈ A, restrictCoords I x = f) (by rfl)

/-- Coordinate shattering holds if and only if the image of `A` under `restrictCoords I` is the
entire Boolean cube `Finset.univ` on `I`. -/
theorem shattersCoords_iff_image_eq_univ {n : ℕ} (A : Finset (Fin n → Bool))
    (I : Finset (Fin n)) :
    ShattersCoords A I ↔ A.image (restrictCoords I) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  simp [ShattersCoords]

/-- Canonical equivalence between Boolean vectors `Fin n → Bool` and subsets `Finset (Fin n)`
via support `{i : Fin n | x i = true}`. -/
def boolVecEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i ↦ x i = true)
  invFun s i := decide (i ∈ s)
  left_inv x := by
    ext i
    simp
  right_inv s := by
    ext i
    simp

theorem boolVecEquivFinset_def (n : ℕ) (x : Fin n → Bool) :
    boolVecEquivFinset n x = Finset.univ.filter (fun i ↦ x i = true) := by
  rfl

@[simp, grind =]
theorem mem_boolVecEquivFinset {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ boolVecEquivFinset n x ↔ x i = true := by
  simp [boolVecEquivFinset]

@[simp, grind =]
theorem boolVecEquivFinset_symm_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (boolVecEquivFinset n).symm s i = decide (i ∈ s) := by
  rfl

/-- Coordinate shattering on `{0, 1}^n` coincides with `Finset.Shatters` under
`boolVecEquivFinset`. -/
theorem shattersCoords_iff_finset_shatters {n : ℕ} (A : Finset (Fin n → Bool))
    (I : Finset (Fin n)) :
    ShattersCoords A I ↔ (A.image (boolVecEquivFinset n)).Shatters I := by
  constructor
  · intro h t ht
    obtain ⟨x, hxA, hxf⟩ := h (fun i : I ↦ decide (i.1 ∈ t))
    refine ⟨boolVecEquivFinset n x, Finset.mem_image_of_mem _ hxA, ?_⟩
    ext j
    simp only [Finset.mem_inter, mem_boolVecEquivFinset]
    constructor
    · rintro ⟨hjI, hjx⟩
      have h1 := congr_fun hxf ⟨j, hjI⟩
      simpa [hjx] using h1
    · intro hjt
      have hjI : j ∈ I := ht hjt
      refine ⟨hjI, ?_⟩
      have h1 := congr_fun hxf ⟨j, hjI⟩
      simpa [hjt] using h1
  · intro h f
    let t : Finset (Fin n) := {j ∈ I | ∃ hj : j ∈ I, f ⟨j, hj⟩ = true}
    have ht : t ⊆ I := Finset.filter_subset _ _
    obtain ⟨u, hu, hIu⟩ := h ht
    rcases Finset.mem_image.mp hu with ⟨x, hxA, rfl⟩
    refine ⟨x, hxA, ?_⟩
    ext ⟨j, hjI⟩
    have hmem : j ∈ I ∩ boolVecEquivFinset n x ↔ j ∈ t := by
      rw [hIu]
    simp only [Finset.mem_inter, mem_boolVecEquivFinset, hjI, true_and, t,
      Finset.mem_filter] at hmem
    cases hfj : f ⟨j, hjI⟩ <;> simp_all

/-- The VC-dimension $\mathsf{vc}(A)$ of a subset $A \subseteq \{0, 1\}^n$, defined as the maximum
cardinality of a coordinate subset $I \subseteq \mathrm{Fin}\,n$ shattered by $A$. -/
def vcDimBool {n : ℕ} (A : Finset (Fin n → Bool)) : ℕ :=
  ({I : Finset (Fin n) | ShattersCoords A I} : Finset (Finset (Fin n))).sup Finset.card

theorem vcDimBool_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    vcDimBool A =
      ({I : Finset (Fin n) | ShattersCoords A I} : Finset (Finset (Fin n))).sup Finset.card := by
  rfl

/-- `vcDimBool` coincides with Mathlib's `Finset.vcDim` under `boolVecEquivFinset`. -/
theorem vcDimBool_eq_finset_vcDim {n : ℕ} (A : Finset (Fin n → Bool)) :
    vcDimBool A = (A.image (boolVecEquivFinset n)).vcDim := by
  rw [vcDimBool, Finset.vcDim]
  congr 1
  ext I
  simp [shattersCoords_iff_finset_shatters]

/-- Any coordinate subset shattered by `A` has cardinality at most `vcDimBool A`. -/
theorem ShattersCoords.card_le_vcDimBool {n : ℕ} {A : Finset (Fin n → Bool)}
    {I : Finset (Fin n)} (hI : ShattersCoords A I) :
    I.card ≤ vcDimBool A := by
  rw [vcDimBool_eq_finset_vcDim]
  exact ((shattersCoords_iff_finset_shatters A I).mp hI).card_le_vcDim

/-- If `A ⊆ {0, 1}^n` is nonempty, there exists a coordinate subset `I ⊆ Fin n` of size
`vcDimBool A` that is shattered by `A`. -/
theorem exists_shattersCoords_card_eq_vcDimBool {n : ℕ} {A : Finset (Fin n → Bool)}
    (hA : A.Nonempty) :
    ∃ I : Finset (Fin n), I.card = vcDimBool A ∧ ShattersCoords A I := by
  let S : Finset (Finset (Fin n)) := {I : Finset (Fin n) | ShattersCoords A I}
  have hS : S.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      shattersCoords_iff_finset_shatters, Finset.shatters_empty, Finset.image_nonempty]
    exact hA
  obtain ⟨I, hIS, hImax⟩ := Finset.exists_mem_eq_sup S hS Finset.card
  refine ⟨I, hImax.symm, ?_⟩
  simpa [S] using hIS

/-- The **Sauer–Shelah lemma** for Boolean sets $A \subseteq \{0, 1\}^n$. -/
theorem card_le_sum_choose_vcDimBool {n : ℕ} (A : Finset (Fin n → Bool)) :
    A.card ≤ ∑ k ∈ Finset.Iic (vcDimBool A), n.choose k := by
  let 𝒜 := A.image (boolVecEquivFinset n)
  have hcard : A.card = 𝒜.card :=
    (Finset.card_image_of_injective A (boolVecEquivFinset n).injective).symm
  rw [hcard, vcDimBool_eq_finset_vcDim]
  calc
    𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card (Fin n)).choose k :=
      Finset.card_shatterer_le_sum_vcDim
    _ = ∑ k ∈ Finset.Iic 𝒜.vcDim, n.choose k := by simp

/-! ### $\ell_2$ Distance and Hamming Distance on $\{0, 1\}^n$ -/

/-- Squared $\ell_2$ distance between two Boolean vectors $x, y \in \{0, 1\}^n$ embedded in
$\mathbb{R}^n$. -/
def l2DistSqBool {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ((if x i then (1 : ℝ) else 0) - (if y i then (1 : ℝ) else 0)) ^ 2

theorem l2DistSqBool_def {n : ℕ} (x y : Fin n → Bool) :
    l2DistSqBool x y =
      ∑ i : Fin n, ((if x i then (1 : ℝ) else 0) - (if y i then (1 : ℝ) else 0)) ^ 2 := by
  rfl

/-- $\ell_2$ distance between two Boolean vectors $x, y \in \{0, 1\}^n$ embedded in
$\mathbb{R}^n$. -/
noncomputable def l2DistBool {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  Real.sqrt (l2DistSqBool x y)

theorem l2DistBool_def {n : ℕ} (x y : Fin n → Bool) :
    l2DistBool x y = Real.sqrt (l2DistSqBool x y) := by
  rfl

/-- On $\{0, 1\}^n$, the squared $\ell_2$ distance equals the Hamming distance. -/
@[simp, grind =]
theorem l2DistSqBool_eq_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    l2DistSqBool x y = (hammingDist x y : ℝ) := by
  rw [l2DistSqBool, hammingDist, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> norm_num

/-- On $\{0, 1\}^n$, the $\ell_2$ distance equals the square root of the Hamming distance. -/
@[simp, grind =]
theorem l2DistBool_eq_sqrt_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    l2DistBool x y = Real.sqrt (hammingDist x y : ℝ) := by
  rw [l2DistBool, l2DistSqBool_eq_hammingDist]

/-- On $\{0, 1\}^n$, $\|x - y\|_{\ell_2} \ge \varepsilon \sqrt{n}$ is equivalent to
$d_{\mathrm{Ham}}(x, y) \ge \varepsilon^2 n$ for $\varepsilon \ge 0$. -/
theorem l2DistBool_ge_iff_hammingDist_ge {n : ℕ} (x y : Fin n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    l2DistBool x y ≥ ε * Real.sqrt (n : ℝ) ↔ (hammingDist x y : ℝ) ≥ ε ^ 2 * (n : ℝ) := by
  rw [l2DistBool_eq_sqrt_hammingDist, ge_iff_le, ge_iff_le]
  have h1 : ε * Real.sqrt (n : ℝ) = Real.sqrt (ε ^ 2 * (n : ℝ)) := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
  rw [h1, Real.sqrt_le_sqrt_iff (by positivity)]

/-! ### Dudley's VC-Dimension Lower Bound -/

/-- Set of coordinates on which two Boolean vectors `x` and `y` agree. -/
private def agreeCoords {n : ℕ} (x y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i = y i)

private theorem card_agreeCoords_add_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    (agreeCoords x y).card + hammingDist x y = n := by
  simpa [agreeCoords, hammingDist] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ x i = y i)

private theorem cast_card_agreeCoords {n : ℕ} (x y : Fin n → Bool) :
    ((agreeCoords x y).card : ℝ) = (n : ℝ) - (hammingDist x y : ℝ) := by
  have h := card_agreeCoords_add_hammingDist x y
  have hR : ((agreeCoords x y).card : ℝ) + (hammingDist x y : ℝ) = (n : ℝ) := by
    exact_mod_cast h
  linarith

/-- Set of `m`-tuples of coordinates on which `x` and `y` agree everywhere. -/
private def badTuples {n : ℕ} (m : ℕ) (x y : Fin n → Bool) : Finset (Fin m → Fin n) :=
  Fintype.piFinset (fun _ : Fin m ↦ agreeCoords x y)

private theorem mem_badTuples {n : ℕ} {m : ℕ} {x y : Fin n → Bool} {w : Fin m → Fin n} :
    w ∈ badTuples m x y ↔ ∀ r : Fin m, x (w r) = y (w r) := by
  simp [badTuples, agreeCoords]

private theorem card_badTuples {n : ℕ} (m : ℕ) (x y : Fin n → Bool) :
    (badTuples m x y).card = (agreeCoords x y).card ^ m := by
  simp [badTuples]

/-- Coordinate subsampling step: if $|A| \ge 2$, every distinct pair in $A$ has Hamming distance
at least $\varepsilon^2 n$, and $2 \ln |A| \le m \varepsilon^2$, then there exists a coordinate
subset $S \subseteq \mathrm{Fin}\,n$ of size $|S| \le m$ on which `restrictCoords S` is injective
on $A$. -/
theorem exists_separating_finset_of_hammingDist_ge {n : ℕ} (A : Finset (Fin n → Bool))
    (hA : 2 ≤ A.card) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (hammingDist x y : ℝ) ≥ ε ^ 2 * (n : ℝ))
    {m : ℕ} (hm : 2 * Real.log (A.card : ℝ) ≤ (m : ℝ) * ε ^ 2) :
    ∃ S : Finset (Fin n), S.card ≤ m ∧
      Set.InjOn (restrictCoords S) (A : Set (Fin n → Bool)) := by
  have hA1 : 1 < A.card := by omega
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp hA1
  have hn_pos : 0 < n := by
    have hd0 : 0 < hammingDist x0 y0 := hammingDist_pos.mpr hxy0
    have hdle : hammingDist x0 y0 ≤ n := by
      simpa using (hammingDist_le_card_fintype (x := x0) (y := y0))
    omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hAR : (0 : ℝ) < (A.card : ℝ) := by positivity
  let allBad : Finset (Fin m → Fin n) := A.offDiag.biUnion (fun p ↦ badTuples m p.1 p.2)
  have h_sum_le : (allBad.card : ℝ) ≤
      (A.offDiag.card : ℝ) * (Real.exp (-((m : ℝ) * ε ^ 2)) * (n : ℝ) ^ m) := by
    have h1 : (allBad.card : ℝ) ≤ ∑ p ∈ A.offDiag, ((badTuples m p.1 p.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    have h2 : ∑ p ∈ A.offDiag, ((badTuples m p.1 p.2).card : ℝ) ≤
        ∑ _p ∈ A.offDiag, (Real.exp (-((m : ℝ) * ε ^ 2)) * (n : ℝ) ^ m) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
      have hdp : ε ^ 2 * (n : ℝ) ≤ (hammingDist p.1 p.2 : ℝ) := hdist p.1 hp1 p.2 hp2 hpne
      have hag : ((agreeCoords p.1 p.2).card : ℝ) ≤ (1 - ε ^ 2) * (n : ℝ) := by
        rw [cast_card_agreeCoords]
        linarith
      have h1e : 1 - ε ^ 2 ≤ Real.exp (-ε ^ 2) := by
        have := Real.add_one_le_exp (-ε ^ 2)
        linarith
      have h1e_nonneg : 0 ≤ 1 - ε ^ 2 := by nlinarith
      rw [card_badTuples, Nat.cast_pow]
      calc
        ((agreeCoords p.1 p.2).card : ℝ) ^ m
          ≤ ((1 - ε ^ 2) * (n : ℝ)) ^ m := by
            gcongr
        _ = (1 - ε ^ 2) ^ m * (n : ℝ) ^ m := mul_pow _ _ _
        _ ≤ (Real.exp (-ε ^ 2)) ^ m * (n : ℝ) ^ m := by
            gcongr
        _ = Real.exp (-((m : ℝ) * ε ^ 2)) * (n : ℝ) ^ m := by
            rw [← Real.exp_nat_mul]
            ring_nf
    refine h2.trans ?_
    simp
  have hoff_lt : (A.offDiag.card : ℝ) < (A.card : ℝ) ^ 2 := by
    have h_nat : A.offDiag.card < A.card ^ 2 := by
      rw [Finset.offDiag_card, sq]
      have : 0 < A.card := by omega
      have : 0 < A.card * A.card := Nat.mul_pos this this
      omega
    exact_mod_cast h_nat
  have hexp_le : Real.exp (-((m : ℝ) * ε ^ 2)) ≤ ((A.card : ℝ) ^ 2)⁻¹ := by
    have hlog : Real.exp (-(2 * Real.log (A.card : ℝ))) = ((A.card : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log (A.card : ℝ) =
        ((2 : ℕ) : ℝ) * Real.log (A.card : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [← hlog]
    exact Real.exp_le_exp.mpr (by linarith)
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin m → Fin n)).card := by
    have hR : (allBad.card : ℝ) < ((Finset.univ : Finset (Fin m → Fin n)).card : ℝ) := by
      have huniv : ((Finset.univ : Finset (Fin m → Fin n)).card : ℝ) = (n : ℝ) ^ m := by
        simp
      rw [huniv]
      calc
        (allBad.card : ℝ)
          ≤ (A.offDiag.card : ℝ) * (Real.exp (-((m : ℝ) * ε ^ 2)) * (n : ℝ) ^ m) := h_sum_le
        _ < (A.card : ℝ) ^ 2 * (Real.exp (-((m : ℝ) * ε ^ 2)) * (n : ℝ) ^ m) := by
            gcongr
        _ ≤ (A.card : ℝ) ^ 2 * (((A.card : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ m) := by
            gcongr
        _ = (n : ℝ) ^ m := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact_mod_cast hR
  have hnot_sub : ¬ (Finset.univ : Finset (Fin m → Fin n)) ⊆ allBad := by
    intro hsub
    exact hallBad_lt.not_ge (Finset.card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨w, _, hw⟩
  let S : Finset (Fin n) := Finset.univ.image w
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  · intro x hx y hy hxy_eq
    by_contra hne
    have hmem : w ∈ allBad := by
      refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, ?_⟩
      rw [mem_badTuples]
      intro r
      have hrS : w r ∈ S := Finset.mem_image_of_mem w (Finset.mem_univ r)
      exact congr_fun hxy_eq ⟨w r, hrS⟩
    exact hw hmem

/-- Applying Sauer–Shelah to the restriction of $A$ to a separating coordinate subset
$S \subseteq \mathrm{Fin}\,n$ yields a dimension $d \le \min(\mathsf{vc}(A), |S|)$ such that
$|A| \le \sum_{k=0}^d \binom{|S|}{k}$. -/
theorem exists_le_vcDimBool_card_le_sum_choose_of_injOn_restrictCoords {n : ℕ}
    (A : Finset (Fin n → Bool)) (S : Finset (Fin n))
    (hinj : Set.InjOn (restrictCoords S) (A : Set (Fin n → Bool))) :
    ∃ d : ℕ, d ≤ vcDimBool A ∧ d ≤ S.card ∧
      A.card ≤ ∑ k ∈ Finset.Iic d, S.card.choose k := by
  let 𝒜 : Finset (Finset (Fin n)) := A.image (boolVecEquivFinset n)
  let fS : (Fin n → Bool) → Finset (Fin n) := fun x ↦ S ∩ boolVecEquivFinset n x
  let 𝒜S : Finset (Finset (Fin n)) := A.image fS
  have hfS_inj : Set.InjOn fS (A : Set (Fin n → Bool)) := by
    intro x hx y hy hxy
    apply hinj hx hy
    ext ⟨i, hiS⟩
    have hmem : i ∈ fS x ↔ i ∈ fS y := by
      rw [hxy]
    simp only [fS, Finset.mem_inter, hiS, true_and, mem_boolVecEquivFinset] at hmem
    simpa [restrictCoords] using Bool.eq_iff_iff.mpr hmem
  have hcard : A.card = 𝒜S.card := (Finset.card_image_of_injOn hfS_inj).symm
  have hshat_sub : ∀ t ∈ 𝒜S.shatterer, t ⊆ S := by
    intro t ht
    obtain ⟨v, hv, htv⟩ := (Finset.mem_shatterer.mp ht).exists_superset
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact htv.trans Finset.inter_subset_left
  have hshat_mono : 𝒜S.shatterer ⊆ 𝒜.shatterer := by
    intro t ht
    have htS : t ⊆ S := hshat_sub t ht
    rw [Finset.mem_shatterer] at ht ⊢
    intro r hr
    obtain ⟨v, hv, htv⟩ := ht hr
    rcases Finset.mem_image.mp hv with ⟨x, hxA, rfl⟩
    refine ⟨boolVecEquivFinset n x, Finset.mem_image_of_mem _ hxA, ?_⟩
    have ht_inter : t ∩ (S ∩ boolVecEquivFinset n x) = t ∩ boolVecEquivFinset n x := by
      rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr htS]
    rw [← ht_inter, htv]
  refine ⟨𝒜S.vcDim, ?_, ?_, ?_⟩
  · rw [vcDimBool_eq_finset_vcDim]
    exact Finset.sup_mono hshat_mono
  · refine Finset.sup_le fun t ht ↦ ?_
    exact Finset.card_le_card (hshat_sub t ht)
  · rw [hcard]
    calc
      𝒜S.card ≤ 𝒜S.shatterer.card := Finset.card_le_card_shatterer 𝒜S
      _ ≤ ((Finset.Iic 𝒜S.vcDim).biUnion S.powersetCard).card := by
        refine Finset.card_le_card fun t ht ↦ ?_
        rw [Finset.mem_biUnion]
        refine ⟨t.card, Finset.mem_Iic.mpr (Finset.mem_shatterer.mp ht).card_le_vcDim, ?_⟩
        exact Finset.mem_powersetCard.mpr ⟨hshat_sub t ht, rfl⟩
      _ ≤ ∑ k ∈ Finset.Iic 𝒜S.vcDim, (S.powersetCard k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Iic 𝒜S.vcDim, S.card.choose k := by
        simp [Finset.card_powersetCard]

/-- Partial binomial sum bound: for $1 \le d \le m$,
$\sum_{k=0}^d \binom{m}{k} \le \left(\frac{e m}{d}\right)^d$. -/
theorem sum_Iic_choose_le_exp_mul_div_pow {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := hd.trans hdm
    positivity
  have hdm_div_pos : (0 : ℝ) < ((d : ℝ) / (m : ℝ)) ^ d := by positivity
  rw [← mul_le_mul_iff_left₀ hdm_div_pos]
  have hrhs : (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d * ((d : ℝ) / (m : ℝ)) ^ d =
      Real.exp (d : ℝ) := by
    rw [← mul_pow]
    have hcancel : (Real.exp 1 * (m : ℝ) / (d : ℝ)) * ((d : ℝ) / (m : ℝ)) = Real.exp 1 := by
      field_simp
    rw [hcancel, ← Real.exp_nat_mul, mul_one]
  rw [hrhs, ← Nat.range_succ_eq_Iic, Nat.cast_sum, Finset.sum_mul]
  calc
    ∑ k ∈ Finset.range (d + 1), (m.choose k : ℝ) * ((d : ℝ) / (m : ℝ)) ^ d
      ≤ ∑ k ∈ Finset.range (d + 1), (d : ℝ) ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkd : k ≤ d := Finset.mem_range_succ_iff.mp hk
        have hchoose : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) :=
          Nat.choose_le_pow_div k m
        have hpow : ((d : ℝ) / (m : ℝ)) ^ d ≤ ((d : ℝ) / (m : ℝ)) ^ k :=
          pow_le_pow_of_le_one (by positivity)
            (div_le_one_of_le₀ (by exact_mod_cast hdm) (by positivity)) hkd
        calc
          (m.choose k : ℝ) * ((d : ℝ) / (m : ℝ)) ^ d
            ≤ ((m : ℝ) ^ k / (k.factorial : ℝ)) * ((d : ℝ) / (m : ℝ)) ^ k := by
              gcongr
          _ = ((m : ℝ) * ((d : ℝ) / (m : ℝ))) ^ k / (k.factorial : ℝ) := by
              rw [mul_pow, div_mul_eq_mul_div]
          _ = (d : ℝ) ^ k / (k.factorial : ℝ) := by
              rw [mul_div_cancel₀ _ hm_pos.ne']
    _ ≤ Real.exp (d : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

/-- **Dudley's VC-dimension lower bound (Hamming distance form)**.
If $A \subseteq \{0, 1\}^n$, $0 < \varepsilon \le 1$, and every distinct $x, y \in A$ satisfy
$d_{\mathrm{Ham}}(x, y) \ge \varepsilon^2 n$, then
$$\mathsf{vc}(A) \ge \frac{1}{6} \frac{\ln(|A|)}{\ln(2 / \varepsilon)}.$$ -/
theorem vcDimBool_ge_of_hammingDist_ge {n : ℕ} (A : Finset (Fin n → Bool))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (hammingDist x y : ℝ) ≥ ε ^ 2 * (n : ℝ)) :
    (vcDimBool A : ℝ) ≥ (1 / 6 : ℝ) * (Real.log (A.card : ℝ) / Real.log (2 / ε)) := by
  rw [ge_iff_le]
  by_cases hA : 2 ≤ A.card
  · let L : ℝ := Real.log (A.card : ℝ)
    have hA_cast : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    have hL_ge : (1 / 2 : ℝ) ≤ L :=
      one_half_le_log_two.trans (Real.log_le_log (by norm_num) hA_cast)
    have hL_pos : 0 < L := by linarith
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hε2_le_one : ε ^ 2 ≤ 1 := by nlinarith
    let m : ℕ := Nat.floor (2 * L / ε ^ 2) + 1
    have hm_gt : 2 * L / ε ^ 2 < (m : ℝ) := by
      dsimp [m]
      push_cast
      exact Nat.lt_floor_add_one (2 * L / ε ^ 2)
    have hm_low : 2 * L ≤ (m : ℝ) * ε ^ 2 := by
      exact (div_lt_iff₀ hε2_pos).mp hm_gt |>.le
    have hm_up1 : (m : ℝ) ≤ 2 * L / ε ^ 2 + 1 := by
      dsimp [m]
      push_cast
      gcongr
      exact Nat.floor_le (by positivity)
    have h_one_le : 1 ≤ 2 * L / ε ^ 2 := by
      rw [le_div_iff₀ hε2_pos]
      nlinarith
    have hm_up : (m : ℝ) ≤ 4 * L / ε ^ 2 := by
      have : 2 * L / ε ^ 2 + 2 * L / ε ^ 2 = 4 * L / ε ^ 2 := by ring
      linarith
    obtain ⟨S, hSm, hinj⟩ :=
      exists_separating_finset_of_hammingDist_ge A hA hε0 hε1 hdist hm_low
    obtain ⟨d, hd_vc, hd_S, hA_sum⟩ :=
      exists_le_vcDimBool_card_le_sum_choose_of_injOn_restrictCoords A S hinj
    have hd_m : d ≤ m := hd_S.trans hSm
    have hA_sum_m : A.card ≤ ∑ k ∈ Finset.Iic d, m.choose k := by
      refine hA_sum.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      exact Nat.choose_le_choose k hSm
    have hd_pos_nat : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      rw [hd_eq, ← Nat.range_succ_eq_Iic] at hA_sum_m
      simp at hA_sum_m
      omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := hd_pos_nat.trans hd_m
      positivity
    have hA_pow : (A.card : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
      calc
        (A.card : ℝ) ≤ ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ) := by
          exact_mod_cast hA_sum_m
        _ ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d :=
          sum_Iic_choose_le_exp_mul_div_pow hd_pos_nat hd_m
    have hL_le1 : L ≤ (d : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (d : ℝ)) := by
      have := Real.log_le_log (by positivity) hA_pow
      simpa [L, Real.log_pow] using this
    have h_decomp : Real.exp 1 * (m : ℝ) / (d : ℝ) =
        (2 * (m : ℝ) / L) * (Real.exp 1 * (L / (2 * (d : ℝ)))) := by
      field_simp
    have h_log_decomp : Real.log (Real.exp 1 * (m : ℝ) / (d : ℝ)) ≤
        Real.log (2 * (m : ℝ) / L) + L / (2 * (d : ℝ)) := by
      rw [h_decomp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < L / (2 * (d : ℝ)))
      linarith
    have hL_half : L / 2 ≤ (d : ℝ) * Real.log (2 * (m : ℝ) / L) := by
      have hmul : (d : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (d : ℝ)) ≤
          (d : ℝ) * (Real.log (2 * (m : ℝ) / L) + L / (2 * (d : ℝ))) := by
        gcongr
      have hcancel : (d : ℝ) * (L / (2 * (d : ℝ))) = L / 2 := by
        field_simp
      linarith
    have h2_le_div : 2 ≤ 2 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have h2m_div_L : 2 * (m : ℝ) / L ≤ (2 / ε) ^ 3 := by
      have h1 : 2 * (m : ℝ) / L ≤ 8 / ε ^ 2 := by
        calc
          2 * (m : ℝ) / L ≤ 2 * (4 * L / ε ^ 2) / L := by gcongr
          _ = (8 / ε ^ 2) * (L / L) := by ring
          _ = 8 / ε ^ 2 := by rw [div_self hL_pos.ne', mul_one]
      refine h1.trans ?_
      have h2 : 8 / ε ^ 2 = 2 * (2 / ε) ^ 2 := by ring
      have h3 : (2 / ε) ^ 3 = (2 / ε) * (2 / ε) ^ 2 := by ring
      rw [h2, h3]
      gcongr
    have hlog_bound : Real.log (2 * (m : ℝ) / L) ≤ 3 * Real.log (2 / ε) := by
      have h := Real.log_le_log (by positivity) h2m_div_L
      simpa [Real.log_pow] using h
    have hlog2e_pos : 0 < Real.log (2 / ε) := by
      refine Real.log_pos ?_
      linarith
    have hL_half_bound : L / 2 ≤ (vcDimBool A : ℝ) * (3 * Real.log (2 / ε)) := by
      have hdc : (d : ℝ) ≤ (vcDimBool A : ℝ) := by exact_mod_cast hd_vc
      calc
        L / 2 ≤ (d : ℝ) * Real.log (2 * (m : ℝ) / L) := hL_half
        _ ≤ (d : ℝ) * (3 * Real.log (2 / ε)) := by gcongr
        _ ≤ (vcDimBool A : ℝ) * (3 * Real.log (2 / ε)) := by gcongr
    rw [show (1 / 6 : ℝ) * (L / Real.log (2 / ε)) = (L / 2) / (3 * Real.log (2 / ε)) by ring]
    rw [div_le_iff₀ (by positivity)]
    exact hL_half_bound
  · have hcard : A.card = 0 ∨ A.card = 1 := by omega
    rcases hcard with h0 | h1
    · simp [h0]
    · simp [h1]

/-- **Dudley's VC-dimension lower bound ($\ell_2$ distance form)**.
If $A \subseteq \{0, 1\}^n$, $0 < \varepsilon \le 1$, and every distinct $x, y \in A$ satisfy
$\|x - y\|_{\ell_2} \ge \varepsilon \sqrt{n}$, then
$$\mathsf{vc}(A) \ge \frac{1}{6} \frac{\ln(|A|)}{\ln(2 / \varepsilon)}.$$ -/
theorem vcDimBool_ge_of_l2DistBool_ge {n : ℕ} (A : Finset (Fin n → Bool))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → l2DistBool x y ≥ ε * Real.sqrt (n : ℝ)) :
    (vcDimBool A : ℝ) ≥ (1 / 6 : ℝ) * (Real.log (A.card : ℝ) / Real.log (2 / ε)) := by
  refine vcDimBool_ge_of_hammingDist_ge A hε0 hε1 fun x hx y hy hxy ↦ ?_
  exact (l2DistBool_ge_iff_hammingDist_ge x y hε0.le).mp (hdist x hx y hy hxy)

end Papers.arxiv_2111_01060
