module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2104_07136.Defs

/-!
# Rectangular Contraction Reductions and Degenerate-to-Ball Comparisons

Formalization of rectangular contraction invariance for closed degenerate balls containing a
nonempty bounded set and the finite-sample comparison between degenerate and closed $\ell_\infty^d$
balls for Alirio Gómez Gómez and Pedro L. Kaufmann,
*On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
(`arxiv.tex`, arXiv:2104.07136).

## Main declarations

- `Papers.arxiv_2104_07136.rectContract`, `Papers.arxiv_2104_07136.rectContract_def`,
  `Papers.arxiv_2104_07136.rectContract_apply`: coordinatewise contraction collapsing a closed
  box $\prod_{i=1}^d [a_i, b_i]$ to the origin.
- `Papers.arxiv_2104_07136.rectContract_surjective`,
  `Papers.arxiv_2104_07136.rectContract_image_mem_degenerateBallZeroClass`,
  `Papers.arxiv_2104_07136.rectContract_preimage_mem_degenerateBallClassContaining`,
  `Papers.arxiv_2104_07136.rectContract_mem_image_iff`,
  `Papers.arxiv_2104_07136.rectContract_injOn_of_shattersSet`: surjectivity, forward and preimage
  preservation between $\mathcal{D}_d^R$ and $\mathcal{D}_d^0$, saturation, and injectivity on
  shattered sets.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallClassContaining_eq_zero`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallClassContaining_eq_zero_of_isBounded`: invariance
  $\mathrm{VC}(\mathcal{D}_d^F) = \mathrm{VC}(\mathcal{D}_d^0)$ for nonempty bounded (closed)
  subsets $F \subseteq \ell_\infty^d$.
- `Papers.arxiv_2104_07136.exists_linftyBall_inter_eq_of_mem_degenerateBallClass`,
  `Papers.arxiv_2104_07136.shattersSet_linftyBallClass_of_shattersSet_degenerateBallClass`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_le_linftyBallClass`: finite-sample trace
  realization of degenerate balls by closed $\ell_\infty^d$ balls and the bound
  $\mathrm{VC}(\mathcal{D}_d) \le \mathrm{VC}(\mathcal{C}_d)$.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 2 (``): `rectContract`, `rectContract_surjective`,
  `rectContract_image_mem_degenerateBallZeroClass`,
  `rectContract_preimage_mem_degenerateBallClassContaining`, `rectContract_mem_image_iff`,
  `rectContract_injOn_of_shattersSet`, `vcDim_degenerateBallClassContaining_eq_zero`,
  `vcDim_degenerateBallClassContaining_eq_zero_of_isBounded`.
- Section 3 (Final remarks): `exists_linftyBall_inter_eq_of_mem_degenerateBallClass`,
  `shattersSet_linftyBallClass_of_shattersSet_degenerateBallClass`,
  `vcDim_degenerateBallClass_le_linftyBallClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Rectangular Contraction and Invariance of $\mathrm{VC}(\mathcal{D}_d^F)$ -/

section RectContract

private noncomputable def coordContract (a b x : ℝ) : ℝ :=
  if x < a then x - a else if b < x then x - b else 0

private lemma coordContract_eq_of_neg {a b y : ℝ} (hy : y < 0) :
    coordContract a b (y + a) = y := by
  simp [coordContract, show y + a < a by linarith]

private lemma coordContract_eq_of_nonneg {a b y : ℝ} (hab : a ≤ b) (hy : 0 ≤ y) :
    coordContract a b (y + b) = y := by
  have h1 : ¬ y + b < a := by linarith
  by_cases hpos : 0 < y
  · simp [coordContract, h1, show b < y + b by linarith]
  · have hyz : y = 0 := le_antisymm (not_lt.mp hpos) hy
    subst hyz
    simp [coordContract, hab]

private lemma coordContract_surjective {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    ∃ x : ℝ, coordContract a b x = y := by
  rcases lt_or_ge y 0 with hy | hy
  · exact ⟨y + a, coordContract_eq_of_neg hy⟩
  · exact ⟨y + b, coordContract_eq_of_nonneg hab hy⟩

private lemma coordContract_image_Iic {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    coordContract a b '' Set.Iic c = Set.Iic (c - b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_Iic] at hx ⊢
    dsimp [coordContract]
    split_ifs <;> linarith
  · intro hy
    rw [Set.mem_Iic] at hy
    rcases lt_or_ge y 0 with hyn | hy0
    · exact ⟨y + a, Set.mem_Iic.mpr (by linarith), coordContract_eq_of_neg hyn⟩
    · exact ⟨y + b, Set.mem_Iic.mpr (by linarith), coordContract_eq_of_nonneg hab hy0⟩

private lemma coordContract_image_Ici {a b c : ℝ} (hab : a ≤ b) (hca : c ≤ a) :
    coordContract a b '' Set.Ici c = Set.Ici (c - a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_Ici] at hx ⊢
    dsimp [coordContract]
    split_ifs <;> linarith
  · intro hy
    rw [Set.mem_Ici] at hy
    rcases lt_or_ge y 0 with hyn | hy0
    · exact ⟨y + a, Set.mem_Ici.mpr (by linarith), coordContract_eq_of_neg hyn⟩
    · exact ⟨y + b, Set.mem_Ici.mpr (by linarith), coordContract_eq_of_nonneg hab hy0⟩

private lemma coordContract_preimage_Iic {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    coordContract a b ⁻¹' Set.Iic c = Set.Iic (b + c) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic, coordContract]
  split_ifs <;> constructor <;> intro h <;> linarith

private lemma coordContract_preimage_Ici {a b c : ℝ} (hab : a ≤ b) (hc : c ≤ 0) :
    coordContract a b ⁻¹' Set.Ici c = Set.Ici (a + c) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici, coordContract]
  split_ifs <;> constructor <;> intro h <;> linarith

private lemma mem_of_coordContract_eq {a b x y : ℝ} {I : Set ℝ} (hI : Set.Icc a b ⊆ I)
    (hy : y ∈ I) (heq : coordContract a b x = coordContract a b y) : x ∈ I := by
  by_cases hxa : x < a
  · have hxy : x = y := by
      dsimp [coordContract] at heq
      split_ifs at heq <;> linarith
    exact hxy ▸ hy
  · by_cases hbx : b < x
    · have hxy : x = y := by
        dsimp [coordContract] at heq
        split_ifs at heq <;> linarith
      exact hxy ▸ hy
    · exact hI ⟨not_lt.mp hxa, not_lt.mp hbx⟩

private lemma Icc_subset_of_pi_Icc_subset {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {I : Fin d → Set ℝ}
    (hsub : { x : LinftySpace d | ∀ i, x i ∈ Set.Icc (a i) (b i) } ⊆ { x | ∀ i, x i ∈ I i })
    (i : Fin d) : Set.Icc (a i) (b i) ⊆ I i := by
  classical
  intro t ht
  let x : LinftySpace d := WithLp.toLp ⊤ fun j ↦ if j = i then t else a j
  have hx : ∀ j, x j ∈ Set.Icc (a j) (b j) := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simpa [x] using ht
    · simp [x, hji, hab j]
  simpa [x] using hsub hx i

/-- Coordinatewise contraction collapsing the closed box $\prod_{i=1}^d [a_i, b_i]$ to the
origin `0 : LinftySpace d`. -/
noncomputable def rectContract {d : ℕ} (a b : Fin d → ℝ) (x : LinftySpace d) : LinftySpace d :=
  WithLp.toLp ⊤ fun i ↦
    if x i < a i then x i - a i
    else if b i < x i then x i - b i
    else 0

/-- Definitional expansion of `rectContract`. -/
lemma rectContract_def {d : ℕ} (a b : Fin d → ℝ) (x : LinftySpace d) :
    rectContract a b x = WithLp.toLp ⊤ fun i ↦
      if x i < a i then x i - a i
      else if b i < x i then x i - b i
      else 0 :=
  rfl

/-- Coordinatewise evaluation of `rectContract`. -/
@[simp, grind =]
theorem rectContract_apply {d : ℕ} (a b : Fin d → ℝ) (x : LinftySpace d) (i : Fin d) :
    rectContract a b x i =
      if x i < a i then x i - a i
      else if b i < x i then x i - b i
      else 0 := by
  rw [rectContract_def, PiLp.toLp_apply]

/-- `rectContract a b` is surjective whenever `a i ≤ b i` for all coordinates `i`. -/
theorem rectContract_surjective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    Function.Surjective (rectContract a b) := by
  intro y
  choose x hx using fun i ↦ coordContract_surjective (hab i) (y i)
  refine ⟨WithLp.toLp ⊤ x, ?_⟩
  ext i
  rw [rectContract_apply, PiLp.toLp_apply]
  exact hx i

/-- Every closed degenerate ball containing $\prod_{i=1}^d [a_i, b_i]$ maps under
`rectContract a b` to a closed degenerate ball containing `0`. -/
theorem rectContract_image_mem_degenerateBallZeroClass {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i ≤ b i) {D : Set (LinftySpace d)}
    (hD : D ∈ degenerateBallClassContaining d { x | ∀ i, x i ∈ Set.Icc (a i) (b i) }) :
    rectContract a b '' D ∈ degenerateBallZeroClass d := by
  obtain ⟨hDdeg, hRD⟩ := mem_degenerateBallClassContaining_iff.mp hD
  obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp (mem_degenerateBallClass_iff.mp hDdeg)
  have hIcc : ∀ i, Set.Icc (a i) (b i) ⊆ I i := Icc_subset_of_pi_Icc_subset hab hRD
  let J : Fin d → Set ℝ := fun i ↦ coordContract (a i) (b i) '' I i
  have him : rectContract a b '' { x : LinftySpace d | ∀ i, x i ∈ I i } =
      { y : LinftySpace d | ∀ i, y i ∈ J i } := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact ⟨x i, hx i, rectContract_apply a b x i⟩
    · intro hy
      choose x hxI hxeq using hy
      refine ⟨WithLp.toLp ⊤ x, fun i ↦ ?_, ?_⟩
      · rw [PiLp.toLp_apply]
        exact hxI i
      · ext i
        rw [rectContract_apply, PiLp.toLp_apply]
        exact hxeq i
  rw [him, mem_degenerateBallZeroClass_iff]
  refine ⟨isDegenerateBall_pi fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases isClosedUnboundedInterval_iff.mp (hI i) with ⟨c, hci⟩ | ⟨c, hci⟩ | hci
    · have hbc : b i ≤ c := Set.mem_Iic.mp (hci ▸ hIcc i (Set.right_mem_Icc.mpr (hab i)))
      dsimp [J]
      rw [hci, coordContract_image_Iic (hab i) hbc]
      exact isClosedUnboundedInterval_Iic _
    · have hca : c ≤ a i := Set.mem_Ici.mp (hci ▸ hIcc i (Set.left_mem_Icc.mpr (hab i)))
      dsimp [J]
      rw [hci, coordContract_image_Ici (hab i) hca]
      exact isClosedUnboundedInterval_Ici _
    · have huniv : J i = Set.univ := by
        dsimp [J]
        rw [hci, Set.image_univ_of_surjective (coordContract_surjective (hab i))]
      rw [huniv]
      exact isClosedUnboundedInterval_univ
  · refine ⟨a i, hIcc i (Set.left_mem_Icc.mpr (hab i)), ?_⟩
    simp [coordContract, hab i]

/-- Every closed degenerate ball containing `0` pulls back under `rectContract a b` to a closed
degenerate ball containing $\prod_{i=1}^d [a_i, b_i]$. -/
theorem rectContract_preimage_mem_degenerateBallClassContaining {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i ≤ b i) {D : Set (LinftySpace d)} (hD : D ∈ degenerateBallZeroClass d) :
    rectContract a b ⁻¹' D ∈
      degenerateBallClassContaining d { x | ∀ i, x i ∈ Set.Icc (a i) (b i) } := by
  obtain ⟨hDdeg, h0D⟩ := mem_degenerateBallZeroClass_iff.mp hD
  obtain ⟨J, hJ, rfl⟩ := isDegenerateBall_iff.mp hDdeg
  let I : Fin d → Set ℝ := fun i ↦ coordContract (a i) (b i) ⁻¹' J i
  have hpre : rectContract a b ⁻¹' { y : LinftySpace d | ∀ i, y i ∈ J i } =
      { x : LinftySpace d | ∀ i, x i ∈ I i } := by
    ext x
    exact forall_congr' fun i ↦ by rw [Set.mem_preimage, Set.mem_ofPred_eq, rectContract_apply]; rfl
  rw [hpre, mem_degenerateBallClassContaining_iff]
  refine ⟨isDegenerateBall_pi fun i ↦ ?_, fun x hx i ↦ ?_⟩
  · have h0Ji : (0 : ℝ) ∈ J i := by simpa using h0D i
    rcases isClosedUnboundedInterval_iff.mp (hJ i) with ⟨c, hci⟩ | ⟨c, hci⟩ | hci
    · have hc0 : 0 ≤ c := by simpa [hci] using h0Ji
      dsimp [I]
      rw [hci, coordContract_preimage_Iic (hab i) hc0]
      exact isClosedUnboundedInterval_Iic _
    · have hc0 : c ≤ 0 := by simpa [hci] using h0Ji
      dsimp [I]
      rw [hci, coordContract_preimage_Ici (hab i) hc0]
      exact isClosedUnboundedInterval_Ici _
    · dsimp [I]
      rw [hci, Set.preimage_univ]
      exact isClosedUnboundedInterval_univ
  · have h0Ji : (0 : ℝ) ∈ J i := by simpa using h0D i
    have hmem : coordContract (a i) (b i) (x i) = 0 := by
      have h1 : ¬ x i < a i := not_lt.mpr (hx i).1
      have h2 : ¬ b i < x i := not_lt.mpr (hx i).2
      simp [coordContract, h1, h2]
    change coordContract (a i) (b i) (x i) ∈ J i
    rwa [hmem]

/-- Every closed degenerate ball containing $\prod_{i=1}^d [a_i, b_i]$ is saturated with respect to
`rectContract a b`. -/
theorem rectContract_mem_image_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {D : Set (LinftySpace d)}
    (hD : D ∈ degenerateBallClassContaining d { x | ∀ i, x i ∈ Set.Icc (a i) (b i) })
    {x : LinftySpace d} :
    rectContract a b x ∈ rectContract a b '' D ↔ x ∈ D := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨hDdeg, hRD⟩ := mem_degenerateBallClassContaining_iff.mp hD
  obtain ⟨I, _, rfl⟩ := isDegenerateBall_iff.mp (mem_degenerateBallClass_iff.mp hDdeg)
  have hIcc : ∀ i, Set.Icc (a i) (b i) ⊆ I i := Icc_subset_of_pi_Icc_subset hab hRD
  obtain ⟨y, hy, hxy⟩ := hx
  intro i
  have hcoord : coordContract (a i) (b i) (x i) = coordContract (a i) (b i) (y i) := by
    have hi := congrArg (fun v : LinftySpace d ↦ v i) hxy
    simpa [coordContract] using hi.symm
  exact mem_of_coordContract_eq (hIcc i) (hy i) hcoord

/-- `rectContract a b` is injective on any set shattered by
`degenerateBallClassContaining d { x | ∀ i, x i ∈ Set.Icc (a i) (b i) }`. -/
theorem rectContract_injOn_of_shattersSet {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {S : Set (LinftySpace d)}
    (hS : ShattersSet (degenerateBallClassContaining d { x | ∀ i, x i ∈ Set.Icc (a i) (b i) }) S) :
    Set.InjOn (rectContract a b) S := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨D, hD, hSD⟩ := hS (Set.singleton_subset_iff.mpr hy)
  have hyD : y ∈ D := (hSD.symm ▸ Set.mem_singleton y).2
  have hxIm : rectContract a b x ∈ rectContract a b '' D := ⟨y, hyD, hxy.symm⟩
  have hxD : x ∈ D := (rectContract_mem_image_iff hab hD).mp hxIm
  have hx_eq : x ∈ ({y} : Set (LinftySpace d)) := hSD ▸ ⟨hx, hxD⟩
  exact hne (Set.mem_singleton_iff.mp hx_eq)

private lemma vcDim_degenerateBallClassContaining_pi_Icc {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i ≤ b i) :
    vcDim (degenerateBallClassContaining d { x | ∀ i, x i ∈ Set.Icc (a i) (b i) }) =
      vcDim (degenerateBallZeroClass d) := by
  refine le_antisymm ?_ ?_
  · exact vcDim_le_of_image_injOn
      (fun _ hD ↦ rectContract_image_mem_degenerateBallZeroClass hab hD)
      (fun _ hS ↦ rectContract_injOn_of_shattersSet hab hS)
      (fun _ _ _ hD _ _ hx ↦ (rectContract_mem_image_iff hab hD).mp hx)
  · exact vcDim_le_of_preimage (rectContract_surjective hab)
      (fun _ hD ↦ rectContract_preimage_mem_degenerateBallClassContaining hab hD)

/-- For any nonempty bounded closed subset $F \subseteq \ell_\infty^d$, the VC dimension of
$\mathcal{D}_d^F$ equals that of $\mathcal{D}_d^0$. -/
theorem vcDim_degenerateBallClassContaining_eq_zero {d : ℕ} {F : Set (LinftySpace d)}
    (hFne : F.Nonempty) (hFbdd : Bornology.IsBounded F) (hFcl : IsClosed F) :
    vcDim (degenerateBallClassContaining d F) = vcDim (degenerateBallZeroClass d) := by
  have hFcmp : IsCompact F := Metric.isCompact_of_isClosed_isBounded hFcl hFbdd
  rw [← degenerateBallClassContaining_rectHull, rectHull_eq_pi_Icc_of_isCompact hFne hFcmp]
  refine vcDim_degenerateBallClassContaining_pi_Icc fun i ↦ ?_
  obtain ⟨x, hx⟩ := hFne
  have hcoord : Bornology.IsBounded ((fun s : LinftySpace d ↦ s i) '' F) :=
    (hFcmp.image (PiLp.continuous_apply ⊤ _ i)).isBounded
  exact (csInf_le hcoord.bddBelow ⟨x, hx, rfl⟩).trans (le_csSup hcoord.bddAbove ⟨x, hx, rfl⟩)

/-- For any nonempty bounded subset $F \subseteq \ell_\infty^d$ (not necessarily closed), the VC
dimension of $\mathcal{D}_d^F$ equals that of $\mathcal{D}_d^0$. -/
theorem vcDim_degenerateBallClassContaining_eq_zero_of_isBounded {d : ℕ} {F : Set (LinftySpace d)}
    (hFne : F.Nonempty) (hFbdd : Bornology.IsBounded F) :
    vcDim (degenerateBallClassContaining d F) = vcDim (degenerateBallZeroClass d) := by
  rw [← degenerateBallClassContaining_closure]
  exact vcDim_degenerateBallClassContaining_eq_zero hFne.closure hFbdd.closure isClosed_closure

end RectContract

/-! ### 2. Degenerate-to-Ball VC Comparison -/

section Comparison

private lemma exists_radius_bound_isClosedUnboundedInterval {I : Set ℝ}
    (hI : IsClosedUnboundedInterval I) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, B ≤ r →
      ∃ c : ℝ, ∀ x : ℝ, |x| ≤ M → (x ∈ Set.Icc (c - r) (c + r) ↔ x ∈ I) := by
  rcases isClosedUnboundedInterval_iff.mp hI with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · refine ⟨|a| + M, add_nonneg (abs_nonneg a) hM, fun r hr ↦ ⟨a - r, fun x hx ↦ ?_⟩⟩
    obtain ⟨hxl, _⟩ := abs_le.mp hx
    have hle : (a - r) - r ≤ x := by
      have ha : a ≤ |a| := le_abs_self a
      linarith [abs_nonneg a]
    simp only [Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hle, by linarith⟩⟩
  · refine ⟨|a| + M, add_nonneg (abs_nonneg a) hM, fun r hr ↦ ⟨a + r, fun x hx ↦ ?_⟩⟩
    obtain ⟨_, hxu⟩ := abs_le.mp hx
    have hle : x ≤ (a + r) + r := by
      have ha : -|a| ≤ a := neg_abs_le a
      linarith [abs_nonneg a]
    simp only [Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hle⟩⟩
  · refine ⟨M, hM, fun r hr ↦ ⟨0, fun x hx ↦ ?_⟩⟩
    obtain ⟨hxl, hxu⟩ := abs_le.mp hx
    simp only [Set.mem_Icc, zero_sub, zero_add, Set.mem_univ, iff_true]
    exact ⟨by linarith, by linarith⟩

/-- Every closed degenerate ball $D \in \mathcal{D}_d$ has the same intersection with any finite
subset $S \subseteq \ell_\infty^d$ as some closed $\ell_\infty^d$ ball $C \in \mathcal{C}_d$. -/
theorem exists_linftyBall_inter_eq_of_mem_degenerateBallClass {d : ℕ}
    (S : Finset (LinftySpace d)) {D : Set (LinftySpace d)} (hD : D ∈ degenerateBallClass d) :
    ∃ C ∈ linftyBallClass d,
      (S : Set (LinftySpace d)) ∩ C = (S : Set (LinftySpace d)) ∩ D := by
  obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp (mem_degenerateBallClass_iff.mp hD)
  let M : ℝ := ∑ x ∈ S, ‖x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ ↦ norm_nonneg x
  choose B hBnn hB using fun i ↦ exists_radius_bound_isClosedUnboundedInterval (hI i) hM
  let r : ℝ := ∑ i : Fin d, B i
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ hBnn i
  have hBr : ∀ i, B i ≤ r := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hBnn j) (Finset.mem_univ i)
  choose c hc using fun i ↦ hB i r (hBr i)
  refine ⟨{ x : LinftySpace d | ∀ i, x i ∈ Set.Icc (c i - r) (c i + r) },
    mem_linftyBallClass_iff_cube.mpr ⟨c, r, hr, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq]
  refine and_congr_right fun hxS ↦ forall_congr' fun i ↦ ?_
  have hxi_norm : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hx_sum : ‖x‖ ≤ M := Finset.single_le_sum (fun y _ ↦ norm_nonneg y) hxS
  exact hc i (x i) (hxi_norm.trans hx_sum)

/-- Every finite subset shattered by $\mathcal{D}_d$ is also shattered by $\mathcal{C}_d$. -/
theorem shattersSet_linftyBallClass_of_shattersSet_degenerateBallClass {d : ℕ}
    {S : Finset (LinftySpace d)}
    (hS : ShattersSet (degenerateBallClass d) (S : Set (LinftySpace d))) :
    ShattersSet (linftyBallClass d) (S : Set (LinftySpace d)) := by
  intro T hT
  obtain ⟨D, hD, hSD⟩ := hS hT
  obtain ⟨C, hC, hSC⟩ := exists_linftyBall_inter_eq_of_mem_degenerateBallClass S hD
  exact ⟨C, hC, hSC.trans hSD⟩

/-- For every dimension $d \in \mathbb{N}$, the VC dimension of closed degenerate balls in
$\ell_\infty^d$ is bounded above by that of closed $\ell_\infty^d$ balls:
$\mathrm{VC}(\mathcal{D}_d) \le \mathrm{VC}(\mathcal{C}_d)$. -/
theorem vcDim_degenerateBallClass_le_linftyBallClass (d : ℕ) :
    vcDim (degenerateBallClass d) ≤ vcDim (linftyBallClass d) := by
  rw [vcDim_def]
  refine sSup_le ?_
  rintro _ ⟨n, ⟨S, rfl, hS⟩, rfl⟩
  exact card_le_vcDim_of_shattersSet
    (shattersSet_linftyBallClass_of_shattersSet_degenerateBallClass hS)

end Comparison

end Papers.arxiv_2104_07136
