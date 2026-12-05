module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingna Li, Zhen Li, Alain Zemkoho, "Bilevel
   hyperparameter optimization for support vector classification: theoretical analysis and a
   solution method", arXiv:2110.01697 (v1), https://arxiv.org/abs/2110.01697. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01697.IndexPartition

/-!
# Positive-Linear Independence Lemmas, Unconditional MPEC-MFCQ, and GRM Convergence

Formalizes the three submatrix positive-linear independence lemmas, the unconditional MPEC-MFCQ
theorem for the compact SVC MPEC, and the combined Scholtes global relaxation regularity and
convergence corollaries from `arXiv:2110.01697v1` (Sections 4.3, 4.4, and 3.3) under standard
Lean axioms:

1. **Blue `ζ`-submatrix positive-linear independence**: the 3-block submatrix
   `[Γ_c^2; Γ_d^2; Γ_e^2]` (`BlueSubmat3RowIdx`, `blueSubmat3Row`, `lemma1_blueSubmat_pli`), the
   extended 4-block submatrix including `Γ_{e₂}^2` on `idxGH2` (`BlueSubmat4RowIdx`,
   `blueSubmat4Row`, `lemma1_blueSubmat_ext_pli`), and the direct multiplier-vanishing lemma
   (`lemma1_blue_multipliers_zero`).
2. **Green `z`-submatrix positive-linear independence**: the 3-block submatrix
   `[Γ_a^3; Γ_b^3; Γ_f^3]` (`GreenSubmat3RowIdx`, `greenSubmat3Row`, `lemma2_greenSubmat_pli`),
   the extended 4-block submatrix including `Γ_{f₂}^3` on `idxGH2` (`GreenSubmat4RowIdx`,
   `greenSubmat4Row`, `lemma2_greenSubmat_ext_pli`), and the direct multiplier-vanishing lemma
   (`lemma2_green_multipliers_zero`).
3. **Yellow `(α, ξ)`-submatrix positive-linear independence**: the 6-block submatrix `Γ_sub`
   (`YellowSubmatRowIdx`, `yellowSubmatRow`, `lemma3_yellowSubmat_pli`) and the direct
   multiplier-vanishing lemma (`lemma3_yellow_multipliers_zero`).
4. **Unconditional MPEC-MFCQ**: every feasible point `v` of `svcMPEC F` satisfies
   `HasSVCMPECMFCQ F v` (`svc_hasMPECMFCQ_of_isFeasible`), proven via the four-stage block
   elimination over `L₁`, `L₂`, `L₃`, and `(L₄, L₅)`, together with the matrix-row
   positive-linear independence corollaries `gammaMat16_positiveLinearIndependent`,
   `gammaMat14_positiveLinearIndependent`, and
   `gammaMat14_positiveLinearIndependent_of_idxGH2_empty`.
5. **Combined GRM / GR-CV regularity and convergence**: local persistence of standard MFCQ and
   KKT necessity for `svcScholtesNLP F t` around every MPEC-feasible point without external
   regularity assumptions (`svc_exists_nhds_hasMFCQ_scholtesNLP_of_isFeasible`,
   `svc_exists_nhds_isKKTPoint_of_isLocalMinOn_scholtesNLP`), and convergence of relaxed KKT
   sequences to feasible, MPEC-MFCQ, C-stationary points with eventual relaxed MFCQ
   (`svc_grm_convergence_cStationary`, `svc_grm_eventually_hasMFCQ_scholtesNLP`).

## Source correspondence

Anchored to `Paper03October2021.tex` (`arXiv:2110.01697v1`, Sections 4.3, 4.4, and 3.3):
Lemma 1 (``, ``, ``), Lemma 2 (``, ``,
``), Lemma 3 (``, ``), Theorem 3 (``,
``), combined with Theorems 1 (``) and 2 (``).
-/

@[expose] public section

open Filter Matrix
open scoped BigOperators Topology

namespace Papers.arxiv_2110_01697

/-! ### Private Helpers for Subtype Indicator Sums -/

section SubtypeHelpers

private noncomputable def extendSubtype {ι : Type*} (s : Set ι) (c : {p // p ∈ s} → ℝ) :
    ι → ℝ := by
  classical
  exact fun q ↦ if h : q ∈ s then c ⟨q, h⟩ else 0

private lemma extendSubtype_of_mem {ι : Type*} {s : Set ι} (c : {p // p ∈ s} → ℝ)
    {q : ι} (hq : q ∈ s) : extendSubtype s c q = c ⟨q, hq⟩ := by
  classical
  dsimp only [extendSubtype]; split_ifs; rfl

private lemma extendSubtype_of_not_mem {ι : Type*} {s : Set ι} (c : {p // p ∈ s} → ℝ)
    {q : ι} (hq : q ∉ s) : extendSubtype s c q = 0 := by
  classical
  dsimp only [extendSubtype]; split_ifs; rfl

private lemma extendSubtype_nonneg {ι : Type*} {s : Set ι} {c : {p // p ∈ s} → ℝ}
    (hc : ∀ p, 0 ≤ c p) (q : ι) : 0 ≤ extendSubtype s c q := by
  classical
  dsimp only [extendSubtype]; split_ifs with h
  · exact hc ⟨q, h⟩
  · exact le_rfl

private lemma sum_subtype_mul_eq_sum_extend {ι : Type*} [Fintype ι]
    (s : Set ι) [Fintype {p // p ∈ s}] (c : {p // p ∈ s} → ℝ) (f : ι → ℝ) :
    (∑ p : {p // p ∈ s}, c p * f p.1) = ∑ p : ι, extendSubtype s c p * f p := by
  classical
  have h1 : (∑ p : {p // p ∈ s}, c p * f p.1) =
      ∑ p : {p // p ∈ s}, extendSubtype s c p.1 * f p.1 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [extendSubtype_of_mem c p.2]
  rw [h1, ← Finset.sum_image (f := fun p ↦ extendSubtype s c p * f p) (g := Subtype.val)
    (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
    have hnot : p ∉ s := fun hs ↦ hp (Finset.mem_image.2 ⟨⟨p, hs⟩, Finset.mem_univ _, rfl⟩)
    rw [extendSubtype_of_not_mem c hnot, zero_mul]

private lemma sum_mul_ite_one {ι : Type*} [DecidableEq ι]
    (s : Set ι) [Fintype {p // p ∈ s}] (c : {p // p ∈ s} → ℝ) (q : ι) :
    (∑ p : {p // p ∈ s}, c p * (if p.1 = q then (1 : ℝ) else 0)) = extendSubtype s c q := by
  by_cases hq : q ∈ s
  · rw [extendSubtype_of_mem c hq, Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro p _ hp; split_ifs with h <;> [exact absurd (Subtype.ext h) hp; exact mul_zero _]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [extendSubtype_of_not_mem c hq]
    exact Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h <;> [exact absurd (h ▸ p.2) hq; exact mul_zero _]

private lemma sum_mul_ite_neg_one {ι : Type*} [DecidableEq ι]
    (s : Set ι) [Fintype {p // p ∈ s}] (c : {p // p ∈ s} → ℝ) (q : ι) :
    (∑ p : {p // p ∈ s}, c p * (if p.1 = q then (-1 : ℝ) else 0)) = -extendSubtype s c q := by
  have h : ∀ p : {p // p ∈ s},
      c p * (if p.1 = q then (-1 : ℝ) else 0) = -(c p * (if p.1 = q then (1 : ℝ) else 0)) :=
    fun p ↦ by split_ifs <;> ring
  simp only [h, Finset.sum_neg_distrib, sum_mul_ite_one]

private lemma sum_toLp_eq_zero_coord {ι κ : Type*} [Fintype ι]
    {c : ι → ℝ} {row : ι → (κ → ℝ)} (hsum : ∑ r : ι, c r • WithLp.toLp 2 (row r) = 0)
    (q : κ) : ∑ r : ι, c r * row r q = 0 := by
  have hq := (PiLp.ext_iff.mp hsum) q
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] using hq

end SubtypeHelpers

/-! ### 1. Positive-Linear Independence of the Blue `ζ`-Submatrix -/

section BlueSubmatrix
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂)

/-- Row index type for the three-block blue `ζ`-submatrix `[Γ_c^2; Γ_d^2; Γ_e^2]`. -/
def BlueSubmat3RowIdx : Type :=
  {p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH1 F v} ⊕ {p // p ∈ idxG2 F v}
/-- Finiteness of `BlueSubmat3RowIdx F v`. -/
instance instFiniteBlueSubmat3RowIdx : Finite (BlueSubmat3RowIdx F v) :=
  inferInstanceAs (Finite ({p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH1 F v} ⊕ {p // p ∈ idxG2 F v}))
/-- `Fintype` instance on `BlueSubmat3RowIdx F v`. -/
noncomputable instance instFintypeBlueSubmat3RowIdx : Fintype (BlueSubmat3RowIdx F v) :=
  Fintype.ofFinite _

/-- Rows of the three-block blue `ζ`-submatrix `[Γ_c^2; Γ_d^2; Γ_e^2]`. -/
def blueSubmat3Row : BlueSubmat3RowIdx F v → (Fin T × Fin m₁ → ℝ)
  | Sum.inl p => gammaC2 F v p
  | Sum.inr (Sum.inl p) => gammaD2 F v p
  | Sum.inr (Sum.inr p) => gammaE2 F v p

@[simp, grind =] lemma blueSubmat3Row_inl (p : {p // p ∈ idxGH1 F v}) :
    blueSubmat3Row F v (Sum.inl p) = gammaC2 F v p := rfl
@[simp, grind =] lemma blueSubmat3Row_inr_inl (p : {p // p ∈ idxH1 F v}) :
    blueSubmat3Row F v (Sum.inr (Sum.inl p)) = gammaD2 F v p := rfl
@[simp, grind =] lemma blueSubmat3Row_inr_inr (p : {p // p ∈ idxG2 F v}) :
    blueSubmat3Row F v (Sum.inr (Sum.inr p)) = gammaE2 F v p := rfl

/-- Row index type for the extended four-block blue `ζ`-submatrix
`[Γ_c^2; Γ_d^2; Γ_e^2; Γ_{e₂}^2]`, appending the `idxGH2` block `Γ_{e₂}^2`. -/
def BlueSubmat4RowIdx : Type :=
  {p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH1 F v} ⊕ {p // p ∈ idxG2 F v} ⊕ {p // p ∈ idxGH2 F v}
/-- Finiteness of `BlueSubmat4RowIdx F v`. -/
instance instFiniteBlueSubmat4RowIdx : Finite (BlueSubmat4RowIdx F v) :=
  inferInstanceAs (Finite ({p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH1 F v} ⊕
    {p // p ∈ idxG2 F v} ⊕ {p // p ∈ idxGH2 F v}))
/-- `Fintype` instance on `BlueSubmat4RowIdx F v`. -/
noncomputable instance instFintypeBlueSubmat4RowIdx : Fintype (BlueSubmat4RowIdx F v) :=
  Fintype.ofFinite _

/-- Rows of the extended four-block blue `ζ`-submatrix `[Γ_c^2; Γ_d^2; Γ_e^2; Γ_{e₂}^2]`. -/
def blueSubmat4Row : BlueSubmat4RowIdx F v → (Fin T × Fin m₁ → ℝ)
  | Sum.inl p => gammaC2 F v p
  | Sum.inr (Sum.inl p) => gammaD2 F v p
  | Sum.inr (Sum.inr (Sum.inl p)) => gammaE2 F v p
  | Sum.inr (Sum.inr (Sum.inr p)) => gammaE2GH2 F v p

@[simp, grind =] lemma blueSubmat4Row_inl (p : {p // p ∈ idxGH1 F v}) :
    blueSubmat4Row F v (Sum.inl p) = gammaC2 F v p := rfl
@[simp, grind =] lemma blueSubmat4Row_inr_inl (p : {p // p ∈ idxH1 F v}) :
    blueSubmat4Row F v (Sum.inr (Sum.inl p)) = gammaD2 F v p := rfl
@[simp, grind =] lemma blueSubmat4Row_inr_inr_inl (p : {p // p ∈ idxG2 F v}) :
    blueSubmat4Row F v (Sum.inr (Sum.inr (Sum.inl p))) = gammaE2 F v p := rfl
@[simp, grind =] lemma blueSubmat4Row_inr_inr_inr (p : {p // p ∈ idxGH2 F v}) :
    blueSubmat4Row F v (Sum.inr (Sum.inr (Sum.inr p))) = gammaE2GH2 F v p := rfl

/-- Direct multiplier-vanishing form for the extended blue `ζ`-column block: nonnegative
multipliers supported on `idxGH1`, `idxH1`, `idxG2`, `idxGH2` satisfying
`ρc + ρd - ρe - ρe2 = 0` must all vanish identically. -/
theorem lemma1_blue_multipliers_zero {ρc ρd ρe ρe2 : Fin T × Fin m₁ → ℝ}
    (hc : ∀ p, 0 ≤ ρc p) (hd : ∀ p, 0 ≤ ρd p) (he : ∀ p, 0 ≤ ρe p) (he2 : ∀ p, 0 ≤ ρe2 p)
    (sc : ∀ p, p ∉ idxGH1 F v → ρc p = 0) (sd : ∀ p, p ∉ idxH1 F v → ρd p = 0)
    (se : ∀ p, p ∉ idxG2 F v → ρe p = 0) (se2 : ∀ p, p ∉ idxGH2 F v → ρe2 p = 0)
    (hsum : ∀ q : Fin T × Fin m₁, ρc q + ρd q - ρe q - ρe2 q = 0) :
    (∀ p, ρc p = 0) ∧ (∀ p, ρd p = 0) ∧ (∀ p, ρe p = 0) ∧ (∀ p, ρe2 p = 0) := by
  have hall : ∀ q : Fin T × Fin m₁, ρc q = 0 ∧ ρd q = 0 ∧ ρe q = 0 ∧ ρe2 q = 0 := fun q ↦ by
    by_cases hζ : varZeta v q = 0
    · have h1 := se q fun h ↦ by simp only [mem_idxG2_iff] at h; linarith
      have h2 := se2 q fun h ↦ by simp only [mem_idxGH2_iff] at h; linarith
      exact ⟨by linarith [hc q, hd q, hsum q], by linarith [hc q, hd q, hsum q], h1, h2⟩
    · have h1 := sc q fun h ↦ hζ (mem_idxGH1_iff.mp h).1
      have h2 := sd q fun h ↦ hζ (mem_idxH1_iff.mp h).1
      exact ⟨h1, h2, by linarith [he q, he2 q, hsum q], by linarith [he q, he2 q, hsum q]⟩
  exact ⟨fun p ↦ (hall p).1, fun p ↦ (hall p).2.1, fun p ↦ (hall p).2.2.1, fun p ↦ (hall p).2.2.2⟩

/-- Unconditional positive-linear independence of the rows of the extended four-block blue
`ζ`-submatrix `[Γ_c^2; Γ_d^2; Γ_e^2; Γ_{e₂}^2]`. -/
theorem lemma1_blueSubmat_ext_pli :
    Complementarity.PositiveLinearIndependent
      (fun r : BlueSubmat4RowIdx F v ↦ WithLp.toLp 2 (blueSubmat4Row F v r)) := by
  classical
  intro c hc hsum
  let ρc := extendSubtype (idxGH1 F v) fun p ↦ c (Sum.inl p)
  let ρd := extendSubtype (idxH1 F v) fun p ↦ c (Sum.inr (Sum.inl p))
  let ρe := extendSubtype (idxG2 F v) fun p ↦ c (Sum.inr (Sum.inr (Sum.inl p)))
  let ρe2 := extendSubtype (idxGH2 F v) fun p ↦ c (Sum.inr (Sum.inr (Sum.inr p)))
  have hcoord : ∀ q : Fin T × Fin m₁, ρc q + ρd q - ρe q - ρe2 q = 0 := fun q ↦ by
    have hq := sum_toLp_eq_zero_coord hsum q
    let e : BlueSubmat4RowIdx F v ≃
        ({p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH1 F v} ⊕
          {p // p ∈ idxG2 F v} ⊕ {p // p ∈ idxGH2 F v}) := Equiv.refl _
    rw [Fintype.sum_equiv e (fun r ↦ c r * blueSubmat4Row F v r q)
      (fun r ↦ c r * blueSubmat4Row F v r q) (fun _ ↦ rfl)] at hq
    simp only [Fintype.sum_sum_type, blueSubmat4Row_inl, blueSubmat4Row_inr_inl,
      blueSubmat4Row_inr_inr_inl, blueSubmat4Row_inr_inr_inr, gammaC2_apply, gammaD2_apply,
      gammaE2_apply, gammaE2GH2_apply, sum_mul_ite_one, sum_mul_ite_neg_one] at hq
    change ρc q + (ρd q + (-ρe q + -ρe2 q)) = 0 at hq; linarith
  obtain ⟨zc, zd, ze, ze2⟩ := lemma1_blue_multipliers_zero F v
    (extendSubtype_nonneg fun p ↦ hc (Sum.inl p))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inl p)))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inl p))))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inr p))))
    (fun _ hp ↦ extendSubtype_of_not_mem _ hp) (fun _ hp ↦ extendSubtype_of_not_mem _ hp)
    (fun _ hp ↦ extendSubtype_of_not_mem _ hp) (fun _ hp ↦ extendSubtype_of_not_mem _ hp) hcoord
  rintro (p | p | p | p)
  · simpa [ρc, extendSubtype_of_mem _ p.2] using zc p.1
  · simpa [ρd, extendSubtype_of_mem _ p.2] using zd p.1
  · simpa [ρe, extendSubtype_of_mem _ p.2] using ze p.1
  · simpa [ρe2, extendSubtype_of_mem _ p.2] using ze2 p.1

/-- Unconditional positive-linear independence of the rows of the three-block blue `ζ`-submatrix
`[Γ_c^2; Γ_d^2; Γ_e^2]`. -/
theorem lemma1_blueSubmat_pli :
    Complementarity.PositiveLinearIndependent
      (fun r : BlueSubmat3RowIdx F v ↦ WithLp.toLp 2 (blueSubmat3Row F v r)) := by
  let emb : BlueSubmat3RowIdx F v → BlueSubmat4RowIdx F v
    | Sum.inl p => Sum.inl p
    | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr (Sum.inl p))
  have hcomp : (fun r ↦ WithLp.toLp 2 (blueSubmat3Row F v r)) =
      (fun r ↦ WithLp.toLp 2 (blueSubmat4Row F v r)) ∘ emb := funext fun r ↦ by
    rcases r with p | p | p <;> rfl
  exact hcomp ▸ (lemma1_blueSubmat_ext_pli F v).comp emb fun r₁ r₂ h ↦ by
    rcases r₁ with p | p | p <;> rcases r₂ with q | q | q <;> cases h <;> rfl

end BlueSubmatrix

/-! ### 2. Positive-Linear Independence of the Green `z`-Submatrix -/

section GreenSubmatrix
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂)

/-- Row index type for the three-block green `z`-submatrix `[Γ_a^3; Γ_b^3; Γ_f^3]`. -/
def GreenSubmat3RowIdx : Type :=
  {p // p ∈ idxG1 F v} ⊕ {p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH2 F v}
/-- Finiteness of `GreenSubmat3RowIdx F v`. -/
instance instFiniteGreenSubmat3RowIdx : Finite (GreenSubmat3RowIdx F v) :=
  inferInstanceAs (Finite ({p // p ∈ idxG1 F v} ⊕ {p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH2 F v}))
/-- `Fintype` instance on `GreenSubmat3RowIdx F v`. -/
noncomputable instance instFintypeGreenSubmat3RowIdx : Fintype (GreenSubmat3RowIdx F v) :=
  Fintype.ofFinite _

/-- Rows of the three-block green `z`-submatrix `[Γ_a^3; Γ_b^3; Γ_f^3]`. -/
def greenSubmat3Row : GreenSubmat3RowIdx F v → (Fin T × Fin m₁ → ℝ)
  | Sum.inl p => gammaA3 F v p
  | Sum.inr (Sum.inl p) => gammaB3 F v p
  | Sum.inr (Sum.inr p) => gammaF3 F v p

@[simp, grind =] lemma greenSubmat3Row_inl (p : {p // p ∈ idxG1 F v}) :
    greenSubmat3Row F v (Sum.inl p) = gammaA3 F v p := rfl
@[simp, grind =] lemma greenSubmat3Row_inr_inl (p : {p // p ∈ idxGH1 F v}) :
    greenSubmat3Row F v (Sum.inr (Sum.inl p)) = gammaB3 F v p := rfl
@[simp, grind =] lemma greenSubmat3Row_inr_inr (p : {p // p ∈ idxH2 F v}) :
    greenSubmat3Row F v (Sum.inr (Sum.inr p)) = gammaF3 F v p := rfl

/-- Row index type for the extended four-block green `z`-submatrix
`[Γ_a^3; Γ_b^3; Γ_f^3; Γ_{f₂}^3]`, appending the `idxGH2` block `Γ_{f₂}^3`. -/
def GreenSubmat4RowIdx : Type :=
  {p // p ∈ idxG1 F v} ⊕ {p // p ∈ idxGH1 F v} ⊕ {p // p ∈ idxH2 F v} ⊕ {p // p ∈ idxGH2 F v}
/-- Finiteness of `GreenSubmat4RowIdx F v`. -/
instance instFiniteGreenSubmat4RowIdx : Finite (GreenSubmat4RowIdx F v) :=
  inferInstanceAs (Finite ({p // p ∈ idxG1 F v} ⊕ {p // p ∈ idxGH1 F v} ⊕
    {p // p ∈ idxH2 F v} ⊕ {p // p ∈ idxGH2 F v}))
/-- `Fintype` instance on `GreenSubmat4RowIdx F v`. -/
noncomputable instance instFintypeGreenSubmat4RowIdx : Fintype (GreenSubmat4RowIdx F v) :=
  Fintype.ofFinite _

/-- Rows of the extended four-block green `z`-submatrix `[Γ_a^3; Γ_b^3; Γ_f^3; Γ_{f₂}^3]`. -/
def greenSubmat4Row : GreenSubmat4RowIdx F v → (Fin T × Fin m₁ → ℝ)
  | Sum.inl p => gammaA3 F v p
  | Sum.inr (Sum.inl p) => gammaB3 F v p
  | Sum.inr (Sum.inr (Sum.inl p)) => gammaF3 F v p
  | Sum.inr (Sum.inr (Sum.inr p)) => gammaF2GH2 F v p

@[simp, grind =] lemma greenSubmat4Row_inl (p : {p // p ∈ idxG1 F v}) :
    greenSubmat4Row F v (Sum.inl p) = gammaA3 F v p := rfl
@[simp, grind =] lemma greenSubmat4Row_inr_inl (p : {p // p ∈ idxGH1 F v}) :
    greenSubmat4Row F v (Sum.inr (Sum.inl p)) = gammaB3 F v p := rfl
@[simp, grind =] lemma greenSubmat4Row_inr_inr_inl (p : {p // p ∈ idxH2 F v}) :
    greenSubmat4Row F v (Sum.inr (Sum.inr (Sum.inl p))) = gammaF3 F v p := rfl
@[simp, grind =] lemma greenSubmat4Row_inr_inr_inr (p : {p // p ∈ idxGH2 F v}) :
    greenSubmat4Row F v (Sum.inr (Sum.inr (Sum.inr p))) = gammaF2GH2 F v p := rfl

/-- Direct multiplier-vanishing form for the extended green `z`-column block: nonnegative
multipliers satisfying `ρa + ρb + ρf + ρf2 = 0` must all vanish identically. -/
theorem lemma2_green_multipliers_zero {ρa ρb ρf ρf2 : Fin T × Fin m₁ → ℝ}
    (ha : ∀ p, 0 ≤ ρa p) (hb : ∀ p, 0 ≤ ρb p) (hf : ∀ p, 0 ≤ ρf p) (hf2 : ∀ p, 0 ≤ ρf2 p)
    (hsum : ∀ q : Fin T × Fin m₁, ρa q + ρb q + ρf q + ρf2 q = 0) :
    (∀ p, ρa p = 0) ∧ (∀ p, ρb p = 0) ∧ (∀ p, ρf p = 0) ∧ (∀ p, ρf2 p = 0) :=
  ⟨fun q ↦ by linarith [ha q, hb q, hf q, hf2 q, hsum q],
   fun q ↦ by linarith [ha q, hb q, hf q, hf2 q, hsum q],
   fun q ↦ by linarith [ha q, hb q, hf q, hf2 q, hsum q],
   fun q ↦ by linarith [ha q, hb q, hf q, hf2 q, hsum q]⟩

/-- Unconditional positive-linear independence of the rows of the extended four-block green
`z`-submatrix `[Γ_a^3; Γ_b^3; Γ_f^3; Γ_{f₂}^3]`. -/
theorem lemma2_greenSubmat_ext_pli :
    Complementarity.PositiveLinearIndependent
      (fun r : GreenSubmat4RowIdx F v ↦ WithLp.toLp 2 (greenSubmat4Row F v r)) := by
  classical
  intro c hc hsum
  let ρa := extendSubtype (idxG1 F v) fun p ↦ c (Sum.inl p)
  let ρb := extendSubtype (idxGH1 F v) fun p ↦ c (Sum.inr (Sum.inl p))
  let ρf := extendSubtype (idxH2 F v) fun p ↦ c (Sum.inr (Sum.inr (Sum.inl p)))
  let ρf2 := extendSubtype (idxGH2 F v) fun p ↦ c (Sum.inr (Sum.inr (Sum.inr p)))
  have hcoord : ∀ q : Fin T × Fin m₁, ρa q + ρb q + ρf q + ρf2 q = 0 := fun q ↦ by
    have hq := sum_toLp_eq_zero_coord hsum q
    let e : GreenSubmat4RowIdx F v ≃
        ({p // p ∈ idxG1 F v} ⊕ {p // p ∈ idxGH1 F v} ⊕
          {p // p ∈ idxH2 F v} ⊕ {p // p ∈ idxGH2 F v}) := Equiv.refl _
    rw [Fintype.sum_equiv e (fun r ↦ c r * greenSubmat4Row F v r q)
      (fun r ↦ c r * greenSubmat4Row F v r q) (fun _ ↦ rfl)] at hq
    simp only [Fintype.sum_sum_type, greenSubmat4Row_inl, greenSubmat4Row_inr_inl,
      greenSubmat4Row_inr_inr_inl, greenSubmat4Row_inr_inr_inr, gammaA3_apply, gammaB3_apply,
      gammaF3_apply, gammaF2GH2_apply, sum_mul_ite_one] at hq
    change ρa q + (ρb q + (ρf q + ρf2 q)) = 0 at hq; linarith
  obtain ⟨za, zb, zf, zf2⟩ := lemma2_green_multipliers_zero
    (extendSubtype_nonneg fun p ↦ hc (Sum.inl p))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inl p)))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inl p))))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inr p)))) hcoord
  rintro (p | p | p | p)
  · simpa [ρa, extendSubtype_of_mem _ p.2] using za p.1
  · simpa [ρb, extendSubtype_of_mem _ p.2] using zb p.1
  · simpa [ρf, extendSubtype_of_mem _ p.2] using zf p.1
  · simpa [ρf2, extendSubtype_of_mem _ p.2] using zf2 p.1

/-- Unconditional positive-linear independence of the rows of the three-block green `z`-submatrix
`[Γ_a^3; Γ_b^3; Γ_f^3]`. -/
theorem lemma2_greenSubmat_pli :
    Complementarity.PositiveLinearIndependent
      (fun r : GreenSubmat3RowIdx F v ↦ WithLp.toLp 2 (greenSubmat3Row F v r)) := by
  let emb : GreenSubmat3RowIdx F v → GreenSubmat4RowIdx F v
    | Sum.inl p => Sum.inl p
    | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr (Sum.inl p))
  have hcomp : (fun r ↦ WithLp.toLp 2 (greenSubmat3Row F v r)) =
      (fun r ↦ WithLp.toLp 2 (greenSubmat4Row F v r)) ∘ emb := funext fun r ↦ by
    rcases r with p | p | p <;> rfl
  exact hcomp ▸ (lemma2_greenSubmat_ext_pli F v).comp emb fun r₁ r₂ h ↦ by
    rcases r₁ with p | p | p <;> rcases r₂ with q | q | q <;> cases h <;> rfl

end GreenSubmatrix

/-! ### 3. Positive-Linear Independence of the Yellow `(α, ξ)`-Submatrix -/

section YellowSubmatrix
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂)

/-- Row index type for the six-block yellow `(α, ξ)`-submatrix `Γ_sub` indexed by `idxG3`,
`idxGH3` (for both `∇G₃` and `∇H₃`), `idxH3`, `idxGH4`, and `idxH4`. -/
def YellowSubmatRowIdx : Type :=
  {p // p ∈ idxG3 F v} ⊕ {p // p ∈ idxGH3 F v} ⊕ {p // p ∈ idxGH3 F v} ⊕
    {p // p ∈ idxH3 F v} ⊕ {p // p ∈ idxGH4 F v} ⊕ {p // p ∈ idxH4 F v}
/-- Finiteness of `YellowSubmatRowIdx F v`. -/
instance instFiniteYellowSubmatRowIdx : Finite (YellowSubmatRowIdx F v) :=
  inferInstanceAs (Finite ({p // p ∈ idxG3 F v} ⊕ {p // p ∈ idxGH3 F v} ⊕
    {p // p ∈ idxGH3 F v} ⊕ {p // p ∈ idxH3 F v} ⊕ {p // p ∈ idxGH4 F v} ⊕
    {p // p ∈ idxH4 F v}))
/-- `Fintype` instance on `YellowSubmatRowIdx F v`. -/
noncomputable instance instFintypeYellowSubmatRowIdx : Fintype (YellowSubmatRowIdx F v) :=
  Fintype.ofFinite _

/-- Rows of the six-block yellow `(α, ξ)`-submatrix `Γ_sub` over columns `L₄ (α)` and `L₅ (ξ)`. -/
def yellowSubmatRow : YellowSubmatRowIdx F v → ((Fin T × Fin m₂) ⊕ (Fin T × Fin m₂) → ℝ)
  | Sum.inl p => Sum.elim ((F.trainMatrix * F.trainMatrixᵀ) p.1) (gammaG5 F v p)
  | Sum.inr (Sum.inl p) => Sum.elim ((F.trainMatrix * F.trainMatrixᵀ) p.1) (gammaH5 F v p)
  | Sum.inr (Sum.inr (Sum.inl p)) => Sum.elim (gammaI4 F v p) (0 : Fin T × Fin m₂ → ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.elim (gammaJ4 F v p) (0 : Fin T × Fin m₂ → ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =>
      Sum.elim (0 : Fin T × Fin m₂ → ℝ) (gammaM5 F v p)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) =>
      Sum.elim (0 : Fin T × Fin m₂ → ℝ) (gammaN5 F v p)

@[simp, grind =] lemma yellowSubmatRow_g (p : {p // p ∈ idxG3 F v}) :
    yellowSubmatRow F v (Sum.inl p) =
      Sum.elim ((F.trainMatrix * F.trainMatrixᵀ) p.1) (gammaG5 F v p) := rfl
@[simp, grind =] lemma yellowSubmatRow_h (p : {p // p ∈ idxGH3 F v}) :
    yellowSubmatRow F v (Sum.inr (Sum.inl p)) =
      Sum.elim ((F.trainMatrix * F.trainMatrixᵀ) p.1) (gammaH5 F v p) := rfl
@[simp, grind =] lemma yellowSubmatRow_i (p : {p // p ∈ idxGH3 F v}) :
    yellowSubmatRow F v (Sum.inr (Sum.inr (Sum.inl p))) =
      Sum.elim (gammaI4 F v p) (0 : Fin T × Fin m₂ → ℝ) := rfl
@[simp, grind =] lemma yellowSubmatRow_j (p : {p // p ∈ idxH3 F v}) :
    yellowSubmatRow F v (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =
      Sum.elim (gammaJ4 F v p) (0 : Fin T × Fin m₂ → ℝ) := rfl
@[simp, grind =] lemma yellowSubmatRow_m (p : {p // p ∈ idxGH4 F v}) :
    yellowSubmatRow F v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) =
      Sum.elim (0 : Fin T × Fin m₂ → ℝ) (gammaM5 F v p) := rfl
@[simp, grind =] lemma yellowSubmatRow_n (p : {p // p ∈ idxH4 F v}) :
    yellowSubmatRow F v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) =
      Sum.elim (0 : Fin T × Fin m₂ → ℝ) (gammaN5 F v p) := rfl

/-- Direct multiplier-vanishing form for the yellow `(α, ξ)`-column block: nonnegative multipliers
satisfying the `ξ`-block equation `ρg + ρh + ρm + ρn = 0` and the `α`-block equation
`∑ p, (ρg p + ρh p) * (B Bᵀ)_{p, q} + ρi q + ρj q = 0` must all vanish identically. -/
theorem lemma3_yellow_multipliers_zero {ρg ρh ρi ρj ρm ρn : Fin T × Fin m₂ → ℝ}
    (hg : ∀ p, 0 ≤ ρg p) (hh : ∀ p, 0 ≤ ρh p) (hi : ∀ p, 0 ≤ ρi p)
    (hj : ∀ p, 0 ≤ ρj p) (hm : ∀ p, 0 ≤ ρm p) (hn : ∀ p, 0 ≤ ρn p)
    (hAlpha : ∀ q : Fin T × Fin m₂,
      (∑ p : Fin T × Fin m₂, (ρg p + ρh p) * (F.trainMatrix * F.trainMatrixᵀ) p q) +
        ρi q + ρj q = 0)
    (hXi : ∀ q : Fin T × Fin m₂, ρg q + ρh q + ρm q + ρn q = 0) :
    (∀ p, ρg p = 0) ∧ (∀ p, ρh p = 0) ∧ (∀ p, ρi p = 0) ∧
    (∀ p, ρj p = 0) ∧ (∀ p, ρm p = 0) ∧ (∀ p, ρn p = 0) := by
  have zg : ∀ p, ρg p = 0 := fun p ↦ by linarith [hg p, hh p, hm p, hn p, hXi p]
  have zh : ∀ p, ρh p = 0 := fun p ↦ by linarith [hg p, hh p, hm p, hn p, hXi p]
  have zm : ∀ p, ρm p = 0 := fun p ↦ by linarith [hg p, hh p, hm p, hn p, hXi p]
  have zn : ∀ p, ρn p = 0 := fun p ↦ by linarith [hg p, hh p, hm p, hn p, hXi p]
  have hij : ∀ q : Fin T × Fin m₂, ρi q + ρj q = 0 := fun q ↦ by
    have h := hAlpha q
    simp only [zg, zh, add_zero, zero_mul, Finset.sum_const_zero, zero_add] at h; exact h
  exact ⟨zg, zh, fun p ↦ by linarith [hi p, hj p, hij p],
    fun p ↦ by linarith [hi p, hj p, hij p], zm, zn⟩

/-- Unconditional positive-linear independence of the rows of the six-block yellow
`(α, ξ)`-submatrix `Γ_sub` at every point `v` (including the boundary `varC v = 0`). -/
theorem lemma3_yellowSubmat_pli :
    Complementarity.PositiveLinearIndependent
      (fun r : YellowSubmatRowIdx F v ↦ WithLp.toLp 2 (yellowSubmatRow F v r)) := by
  classical
  intro c hc hsum
  let ρg := extendSubtype (idxG3 F v) fun p ↦ c (Sum.inl p)
  let ρh := extendSubtype (idxGH3 F v) fun p ↦ c (Sum.inr (Sum.inl p))
  let ρi := extendSubtype (idxGH3 F v) fun p ↦ c (Sum.inr (Sum.inr (Sum.inl p)))
  let ρj := extendSubtype (idxH3 F v) fun p ↦ c (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
  let ρm := extendSubtype (idxGH4 F v) fun p ↦
    c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
  let ρn := extendSubtype (idxH4 F v) fun p ↦
    c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))
  let e : YellowSubmatRowIdx F v ≃
      ({p // p ∈ idxG3 F v} ⊕ {p // p ∈ idxGH3 F v} ⊕ {p // p ∈ idxGH3 F v} ⊕
        {p // p ∈ idxH3 F v} ⊕ {p // p ∈ idxGH4 F v} ⊕ {p // p ∈ idxH4 F v}) := Equiv.refl _
  have hAlpha : ∀ q : Fin T × Fin m₂,
      (∑ p : Fin T × Fin m₂, (ρg p + ρh p) * (F.trainMatrix * F.trainMatrixᵀ) p q) +
        ρi q + ρj q = 0 := fun q ↦ by
    have hq := sum_toLp_eq_zero_coord hsum (Sum.inl q)
    rw [Fintype.sum_equiv e (fun r ↦ c r * yellowSubmatRow F v r (Sum.inl q))
      (fun r ↦ c r * yellowSubmatRow F v r (Sum.inl q)) (fun _ ↦ rfl)] at hq
    simp only [Fintype.sum_sum_type, yellowSubmatRow_g, yellowSubmatRow_h, yellowSubmatRow_i,
      yellowSubmatRow_j, yellowSubmatRow_m, yellowSubmatRow_n, Sum.elim_inl, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, gammaI4_apply, gammaJ4_apply,
      sum_mul_ite_one] at hq
    rw [sum_subtype_mul_eq_sum_extend (idxG3 F v) (fun p ↦ c (Sum.inl p))
        (fun p ↦ (F.trainMatrix * F.trainMatrixᵀ) p q),
      sum_subtype_mul_eq_sum_extend (idxGH3 F v) (fun p ↦ c (Sum.inr (Sum.inl p)))
        (fun p ↦ (F.trainMatrix * F.trainMatrixᵀ) p q)] at hq
    simp only [add_mul, Finset.sum_add_distrib]
    change (∑ p : Fin T × Fin m₂, ρg p * (F.trainMatrix * F.trainMatrixᵀ) p q) +
      ((∑ p : Fin T × Fin m₂, ρh p * (F.trainMatrix * F.trainMatrixᵀ) p q) +
        (ρi q + ρj q)) = 0 at hq; linarith
  have hXi : ∀ q : Fin T × Fin m₂, ρg q + ρh q + ρm q + ρn q = 0 := fun q ↦ by
    have hq := sum_toLp_eq_zero_coord hsum (Sum.inr q)
    rw [Fintype.sum_equiv e (fun r ↦ c r * yellowSubmatRow F v r (Sum.inr q))
      (fun r ↦ c r * yellowSubmatRow F v r (Sum.inr q)) (fun _ ↦ rfl)] at hq
    simp only [Fintype.sum_sum_type, yellowSubmatRow_g, yellowSubmatRow_h, yellowSubmatRow_i,
      yellowSubmatRow_j, yellowSubmatRow_m, yellowSubmatRow_n, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, gammaG5_apply, gammaH5_apply, gammaM5_apply,
      gammaN5_apply, sum_mul_ite_one] at hq
    change ρg q + (ρh q + (ρm q + ρn q)) = 0 at hq; linarith
  obtain ⟨zg, zh, zi, zj, zm, zn⟩ := lemma3_yellow_multipliers_zero F
    (extendSubtype_nonneg fun p ↦ hc (Sum.inl p))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inl p)))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inl p))))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))
    (extendSubtype_nonneg fun p ↦ hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))
    hAlpha hXi
  rintro (p | p | p | p | p | p)
  · simpa [ρg, extendSubtype_of_mem _ p.2] using zg p.1
  · simpa [ρh, extendSubtype_of_mem _ p.2] using zh p.1
  · simpa [ρi, extendSubtype_of_mem _ p.2] using zi p.1
  · simpa [ρj, extendSubtype_of_mem _ p.2] using zj p.1
  · simpa [ρm, extendSubtype_of_mem _ p.2] using zm p.1
  · simpa [ρn, extendSubtype_of_mem _ p.2] using zn p.1

end YellowSubmatrix

/-! ### 4. Unconditional MPEC-MFCQ at Every Feasible Point -/

section MainMPECMFCQ
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Every feasible point `v` of the compact SVC MPEC `svcMPEC F` automatically satisfies
MPEC-MFCQ (`HasSVCMPECMFCQ F v`), unconditionally across all folds and boundary regimes
(including `varC v = 0` and nonempty `idxGH2 F v`). -/
theorem svc_hasMPECMFCQ_of_isFeasible {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    HasSVCMPECMFCQ F v := by
  rw [hasSVCMPECMFCQ_iff_gamma16_multipliers F hv]
  intro ρa ρb ρc ρd ρe ρe2 ρf ρf2 ρg ρh ρi ρj ρk ρl ρm ρn
    ha hb hc hd he he2 hf hf2 hg hh hi hj hk hl hm hn
    _ _ sc sd se se2 _ _ _ _ _ _ _ _ _ _ hL1 hL2 hL3 hL4 hL5
  have hsum_k : (∑ p : Fin T × Fin m₂, ρk p) = 0 := by
    have hk_sum : 0 ≤ ∑ p : Fin T × Fin m₂, ρk p := Finset.sum_nonneg fun p _ ↦ hk p
    have hl_sum : 0 ≤ ∑ p : Fin T × Fin m₂, ρl p := Finset.sum_nonneg fun p _ ↦ hl p
    linarith
  have zk : ∀ p, ρk p = 0 := fun p ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ hk q)).mp hsum_k p (Finset.mem_univ p)
  have zl : ∀ p, ρl p = 0 := fun p ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ hl q)).mp (by linarith) p (Finset.mem_univ p)
  obtain ⟨zc, zd, ze, ze2⟩ := lemma1_blue_multipliers_zero F v hc hd he he2 sc sd se se2 hL2
  obtain ⟨za, zb, zf, zf2⟩ := lemma2_green_multipliers_zero ha hb hf hf2 hL3
  have hAlpha : ∀ q : Fin T × Fin m₂,
      (∑ p : Fin T × Fin m₂, (ρg p + ρh p) * (F.trainMatrix * F.trainMatrixᵀ) p q) +
        ρi q + ρj q = 0 := fun q ↦ by
    have h := hL4 q
    simp only [za, zb, zk, zl, add_zero, zero_mul, Finset.sum_const_zero, zero_add, sub_zero] at h
    exact h
  obtain ⟨zg, zh, zi, zj, zm, zn⟩ :=
    lemma3_yellow_multipliers_zero F hg hh hi hj hm hn hAlpha hL5
  exact ⟨za, zb, zc, zd, ze, ze2, zf, zf2, zg, zh, zi, zj, zk, zl, zm, zn⟩

/-- Matrix-row positive-linear independence of the complete 16-block active gradient matrix
`gammaMat16` at every feasible point `v` of `svcMPEC F`. -/
theorem gammaMat16_positiveLinearIndependent {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    Complementarity.PositiveLinearIndependent
      (fun r : Gamma16RowIdx F v ↦ WithLp.toLp 2 (gammaMat16 F v r)) :=
  (hasSVCMPECMFCQ_iff_gammaMat16 F hv).mp (svc_hasMPECMFCQ_of_isFeasible F hv)

/-- Matrix-row positive-linear independence of the 14-block reduced gradient matrix `gammaMat14` at
every feasible point `v` of `svcMPEC F`. -/
theorem gammaMat14_positiveLinearIndependent {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    Complementarity.PositiveLinearIndependent
      (fun r : Gamma14RowIdx F v ↦ WithLp.toLp 2 (gammaMat14 F v r)) :=
  (gammaMat16_positiveLinearIndependent F hv).comp Gamma16RowIdx.of14 fun _ _ h ↦ by cases h; rfl

/-- Matrix-row positive-linear independence of the 14-block active gradient matrix `gammaMat14` at
every feasible point `v` satisfying `idxGH2 F v = ∅`. -/
theorem gammaMat14_positiveLinearIndependent_of_idxGH2_empty {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) (hGH2 : idxGH2 F v = ∅) :
    Complementarity.PositiveLinearIndependent
      (fun r : Gamma14RowIdx F v ↦ WithLp.toLp 2 (gammaMat14 F v r)) :=
  (hasSVCMPECMFCQ_iff_gammaMat14_of_idxGH2_empty F hv hGH2).mp
    (svc_hasMPECMFCQ_of_isFeasible F hv)

end MainMPECMFCQ

/-! ### 5. Combined GRM / GR-CV Regularity and Convergence Corollaries -/

section GRMConvergence
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Around every feasible point `v` of `svcMPEC F`, standard MFCQ holds for the Scholtes
relaxation `svcScholtesNLP F t` at every relaxed-feasible point in a neighborhood `N ∈ 𝓝 v` for
all sufficiently small `t > 0`, without any external constraint qualification assumption. -/
theorem svc_exists_nhds_hasMFCQ_scholtesNLP_of_isFeasible {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
        (svcScholtesNLP F t).IsFeasible y → (svcScholtesNLP F t).HasMFCQ y :=
  svc_exists_nhds_hasMFCQ_scholtesNLP F (svc_hasMPECMFCQ_of_isFeasible F hv)

/-- Around every feasible point `v` of `svcMPEC F`, every local minimizer of the Scholtes
relaxation `svcScholtesNLP F t` inside a neighborhood `N ∈ 𝓝 v` with sufficiently small `t > 0`
admits Karush–Kuhn–Tucker multipliers. -/
theorem svc_exists_nhds_isKKTPoint_of_isLocalMinOn_scholtesNLP {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
        (svcScholtesNLP F t).IsFeasible y →
        IsLocalMinOn (svcScholtesNLP F t).obj (svcScholtesNLP F t).feasibleSet y →
        ∃ (μ : Empty → ℝ)
          (lam : (MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂) → ℝ),
          (svcScholtesNLP F t).IsKKTPoint y μ lam := by
  obtain ⟨N, hN, tBar, htBar, hMFCQ⟩ := svc_exists_nhds_hasMFCQ_scholtesNLP_of_isFeasible F hv
  refine ⟨N, hN, tBar, htBar, fun t ht y hy hfeas hmin ↦ ?_⟩
  have hAff := svcMPEC_isAffine F
  refine (svcScholtesNLP F t).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hfeas hmin
    (hAff.differentiableAt_obj y) (fun i ↦ Empty.elim i) ?_ (hMFCQ t ht y hy hfeas)
  rintro (j | j | j)
  · exact hAff.differentiableAt_compG j y
  · exact hAff.differentiableAt_compH j y
  · exact ((svcMPEC F).hasFDerivAt_scholtesNLP_prod t j
      (hAff.differentiableAt_compG j y).hasFDerivAt
      (hAff.differentiableAt_compH j y).hasFDerivAt).differentiableAt

/-- Convergence of the global relaxation method for `svcMPEC F`: any limit point `v` of a
sequence of KKT points of the Scholtes relaxations `svcScholtesNLP F (t k)` as `t k → 0⁺` is
feasible for `svcMPEC F`, satisfies MPEC-MFCQ (`HasSVCMPECMFCQ F v`), and is C-stationary
(`IsSVCCStationary F v`). -/
theorem svc_grm_convergence_cStationary {v : MPECVar T m₁ m₂} {t : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {vSeq : ℕ → MPECVar T m₁ m₂} (hv_tendsto : Tendsto vSeq atTop (𝓝 v))
    (hkkt : ∀ k, ∃ (μ : Empty → ℝ)
      (lam : (MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂) → ℝ),
      (svcScholtesNLP F (t k)).IsKKTPoint (vSeq k) μ lam) :
    (svcMPEC F).IsFeasible v ∧ HasSVCMPECMFCQ F v ∧ IsSVCCStationary F v := by
  have hc : IsSVCCStationary F v :=
    svc_isCStationary_of_tendsto_isKKTPoint F ht_pos ht_zero hv_tendsto hkkt
  have hv : (svcMPEC F).IsFeasible v := ((isSVCCStationary_iff_gradient F v).mp hc).1
  exact ⟨hv, svc_hasMPECMFCQ_of_isFeasible F hv, hc⟩

/-- Along any convergent sequence of KKT points `vSeq k` of the Scholtes relaxations
`svcScholtesNLP F (t k)` as `t k → 0⁺`, standard MFCQ holds for `svcScholtesNLP F (t k)` at
`vSeq k` for all sufficiently large `k`. -/
theorem svc_grm_eventually_hasMFCQ_scholtesNLP {v : MPECVar T m₁ m₂} {t : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {vSeq : ℕ → MPECVar T m₁ m₂} (hv_tendsto : Tendsto vSeq atTop (𝓝 v))
    (hkkt : ∀ k, ∃ (μ : Empty → ℝ)
      (lam : (MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂) → ℝ),
      (svcScholtesNLP F (t k)).IsKKTPoint (vSeq k) μ lam) :
    ∀ᶠ k in atTop, (svcScholtesNLP F (t k)).HasMFCQ (vSeq k) := by
  obtain ⟨hv, _, _⟩ := svc_grm_convergence_cStationary F ht_pos ht_zero hv_tendsto hkkt
  obtain ⟨N, hN, tBar, htBar, hMFCQ⟩ := svc_exists_nhds_hasMFCQ_scholtesNLP_of_isFeasible F hv
  have hvN : ∀ᶠ k in atTop, vSeq k ∈ N := hv_tendsto.eventually hN
  have ht_lt : ∀ᶠ k in atTop, t k < tBar := ht_zero.eventually (Iio_mem_nhds htBar)
  filter_upwards [hvN, ht_lt] with k hkN hkt
  obtain ⟨μ, lam, hk⟩ := hkkt k
  exact hMFCQ (t k) ⟨ht_pos k, hkt⟩ (vSeq k) hkN hk.1

end GRMConvergence

end Papers.arxiv_2110_01697
