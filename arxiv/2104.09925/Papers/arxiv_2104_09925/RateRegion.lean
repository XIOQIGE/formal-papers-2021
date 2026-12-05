module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Analysis.Convex.Basic

/-!
# Slepian–Wolf Admissible Rate Regions for Multi-Node Sensor Networks

Formalization of Sections II–III (`` and ``) of Rosen,
Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`): the total encoding rate `totalRate`, the
$N$-source Slepian–Wolf rate region (`IsSlepianWolfAdmissible`, `slepianWolfRegion`, $2^N - 1$
nonempty-subset equations), the two-source rate region (``–``) and
strict inclusion in the cooperative shared-information rate region (`sharedRateRegion`, Fig. 1),
the three-source seven-inequality characterization (``), and Cover's
multi-node joint-entropy total rate lower bound (Fig. 2).

## Main declarations

- `Papers.arxiv_2104_09925.totalRate`,
  `Papers.arxiv_2104_09925.IsSlepianWolfAdmissible`,
  `Papers.arxiv_2104_09925.slepianWolfRegion`,
  `Papers.arxiv_2104_09925.convex_slepianWolfRegion`,
  `Papers.arxiv_2104_09925.card_nonempty_finset_fin_eq`,
  `Papers.arxiv_2104_09925.nonneg_of_isSlepianWolfAdmissible`,
  `Papers.arxiv_2104_09925.shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible`.
- `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_two_iff`,
  `Papers.arxiv_2104_09925.sharedRateRegion`,
  `Papers.arxiv_2104_09925.slepianWolfRegion_subset_sharedRateRegion`,
  `Papers.arxiv_2104_09925.mem_slepianWolfRegion_of_mem_sharedRateRegion`,
  `Papers.arxiv_2104_09925.exists_sharedRate_not_isSlepianWolfAdmissible`.
- `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_three_iff`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`):
- Section II (``), equations ``–`` and Fig. 1
  (``): `isSlepianWolfAdmissible_two_iff`,
  `sharedRateRegion`, `slepianWolfRegion_subset_sharedRateRegion`,
  `mem_slepianWolfRegion_of_mem_sharedRateRegion`, `exists_sharedRate_not_isSlepianWolfAdmissible`.
- Section II, $2^N - 1$ equations and `` ($N = 3$ rate region):
  `card_nonempty_finset_fin_eq`, `isSlepianWolfAdmissible_three_iff`.
- Section III (``) and Fig. 2 (``), total encoding
  rate and joint-entropy lower bound: `totalRate`, `IsSlepianWolfAdmissible`, `slepianWolfRegion`,
  `convex_slepianWolfRegion`, `nonneg_of_isSlepianWolfAdmissible`,
  `shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2104_09925

/-! ### Total encoding rate and coordinate-block entropy helpers -/

/-- Total encoding rate $R_T = \sum_{i=1}^N R_i$ across $N$ sensor nodes. -/
def totalRate {N : ℕ} (R : Fin N → ℝ) : ℝ := ∑ i : Fin N, R i

/-- Definitional unfolding of `totalRate`. -/
lemma totalRate_def {N : ℕ} (R : Fin N → ℝ) : totalRate R = ∑ i : Fin N, R i := by rfl

/-- Evaluation of `totalRate` as a finite sum over `Fin N`. -/
@[simp, grind =] theorem totalRate_apply {N : ℕ} (R : Fin N → ℝ) :
    totalRate R = ∑ i : Fin N, R i := by rfl

/-- Total encoding rate is additive in the rate allocation vector `R`. -/
theorem totalRate_add {N : ℕ} (R₁ R₂ : Fin N → ℝ) :
    totalRate (R₁ + R₂) = totalRate R₁ + totalRate R₂ := by
  simp only [totalRate_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- Total encoding rate scales homogeneously under scalar multiplication. -/
theorem totalRate_smul {N : ℕ} (c : ℝ) (R : Fin N → ℝ) :
    totalRate (c • R) = c * totalRate R := by
  simp only [totalRate_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Joint Shannon entropy of `coordBlock X S` equals `subsetEntropyRVReal X P S`. -/
theorem shannonEntropyRVReal_coordBlock_eq_subsetEntropyRVReal {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : I, Ω → α i) (P : Measure Ω) (S : Finset I) :
    shannonEntropyRVReal (coordBlock X S) P = subsetEntropyRVReal X P S := by
  rw [coordBlock_def]
  exact (subsetEntropyRVReal_eq_shannonEntropyRVReal X P S).symm

private def singletonCoordEquiv {I : Type*} (α : I → Type*)
    [∀ i, MeasurableSpace (α i)] (i₀ : I) :
    (∀ i : ({i₀} : Finset I), α i.1) ≃ᵐ α i₀ where
  toEquiv :=
    { toFun := fun f ↦ f ⟨i₀, Finset.mem_singleton_self i₀⟩
      invFun := fun x i ↦ cast (congrArg α (Finset.mem_singleton.mp i.2).symm) x
      left_inv := fun f ↦ by
        ext i; rcases i with ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    exact measurable_id

private def pairCoordEquiv {I : Type*} [DecidableEq I] (α : I → Type*)
    [∀ i, MeasurableSpace (α i)] {i₀ i₁ : I} (hne : i₀ ≠ i₁) :
    (∀ i : ({i₀, i₁} : Finset I), α i.1) ≃ᵐ α i₀ × α i₁ where
  toEquiv :=
    { toFun := fun f ↦ (f ⟨i₀, Finset.mem_insert_self i₀ {i₁}⟩,
        f ⟨i₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)⟩)
      invFun := fun p i ↦
        if h : i.1 = i₀ then cast (congrArg α h.symm) p.1
        else cast (congrArg α
          (Finset.mem_singleton.mp ((Finset.mem_insert.mp i.2).resolve_left h)).symm) p.2
      left_inv := fun f ↦ by
        ext i; rcases i with ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · simp
        · obtain rfl := Finset.mem_singleton.mp hi1
          simp [hne.symm]
      right_inv := fun _ ↦ by ext <;> simp [hne.symm] }
  measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    by_cases h : i = i₀
    · subst h; simp only [↓reduceDIte]; exact measurable_fst
    · simp only [h, ↓reduceDIte]
      obtain rfl := Finset.mem_singleton.mp ((Finset.mem_insert.mp hi).resolve_left h)
      exact measurable_snd

private def pairUnivCoordEquiv (α : Fin 2 → Type*) [∀ i, MeasurableSpace (α i)] :
    (∀ i : (Finset.univ : Finset (Fin 2)), α i.1) ≃ᵐ α 0 × α 1 where
  toEquiv :=
    { toFun := fun f ↦ (f ⟨0, Finset.mem_univ 0⟩, f ⟨1, Finset.mem_univ 1⟩)
      invFun := fun p i ↦ match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
      left_inv := fun f ↦ by ext ⟨i, _⟩; fin_cases i <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    rcases i with ⟨i, _⟩
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd

private def tripleUnivCoordEquiv (α : Fin 3 → Type*) [∀ i, MeasurableSpace (α i)] :
    (∀ i : (Finset.univ : Finset (Fin 3)), α i.1) ≃ᵐ α 0 × α 1 × α 2 where
  toEquiv :=
    { toFun := fun f ↦
        (f ⟨0, Finset.mem_univ 0⟩, f ⟨1, Finset.mem_univ 1⟩, f ⟨2, Finset.mem_univ 2⟩)
      invFun := fun p i ↦ match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun f ↦ by ext ⟨i, _⟩; fin_cases i <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  measurable_toFun := (measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    rcases i with ⟨i, _⟩
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

private def coordBlockCongrEquiv {I : Type*} (α : I → Type*)
    [∀ i, MeasurableSpace (α i)] {S T : Finset I} (hST : S = T) :
    (∀ i : ↥S, α i.1) ≃ᵐ (∀ i : ↥T, α i.1) where
  toEquiv :=
    { toFun := fun f i ↦ f ⟨i.1, hST ▸ i.2⟩
      invFun := fun g i ↦ g ⟨i.1, hST.symm ▸ i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma singletonCoordEquiv_comp_coordBlock {Ω I : Type*}
    (α : I → Type*) [∀ i, MeasurableSpace (α i)] (X : ∀ i : I, Ω → α i) (i₀ : I) :
    (singletonCoordEquiv α i₀) ∘ coordBlock X {i₀} = X i₀ := by
  funext ω
  simp [singletonCoordEquiv, coordBlock_apply]

private lemma pairCoordEquiv_comp_coordBlock {Ω I : Type*} [DecidableEq I]
    (α : I → Type*) [∀ i, MeasurableSpace (α i)] (X : ∀ i : I, Ω → α i)
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) :
    (pairCoordEquiv α hne) ∘ coordBlock X {i₀, i₁} = fun ω ↦ (X i₀ ω, X i₁ ω) := by
  funext ω
  simp [pairCoordEquiv, coordBlock_apply]

/-- Conditional entropy invariance under replacing a conditioning set `S` by an equal set `T`. -/
theorem condEntropyRVReal_coordBlock_congr {Ω I β : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {U : Ω → β} (X : ∀ i : I, Ω → α i)
    (P : Measure Ω) (hU : AEMeasurable U P) (hX : ∀ i, AEMeasurable (X i) P)
    {S T : Finset I} (hST : S = T) :
    condEntropyRVReal U (coordBlock X S) P = condEntropyRVReal U (coordBlock X T) P := by
  have hcomp : (coordBlockCongrEquiv α hST) ∘ coordBlock X S = coordBlock X T := by
    subst hST; rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right (coordBlockCongrEquiv α hST) hU
    (aemeasurable_coordBlock hX S)).symm

/-- Conditioning `coordBlock X Finset.univ` on its empty complement yields the joint Shannon
entropy of `X`. -/
theorem condEntropyRVReal_coordBlock_univ_compl {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {α : I → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : I, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    condEntropyRVReal (coordBlock X Finset.univ)
        (coordBlock X (Finset.univ : Finset I)ᶜ) P =
      shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
  rw [Finset.compl_univ,
    condEntropyRVReal_coordBlock_empty X (aemeasurable_coordBlock hX Finset.univ),
    shannonEntropyRVReal_coordBlock_eq_subsetEntropyRVReal X P Finset.univ,
    subsetEntropyRVReal_univ hX]

/-- Enlarging the conditioning coordinate subset `S₁ ⊆ S₂` cannot increase conditional entropy, for
any a.e.-measurable target random variable `U`. -/
theorem condEntropyRVReal_coordBlock_mono_right {Ω I β : Type*} [MeasurableSpace Ω] [DecidableEq I]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {U : Ω → β} {X : ∀ i : I, Ω → α i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hX : ∀ i, AEMeasurable (X i) P) {S₁ S₂ : Finset I} (hS : S₁ ⊆ S₂) :
    condEntropyRVReal U (coordBlock X S₂) P ≤ condEntropyRVReal U (coordBlock X S₁) P := by
  have hcomp : coordBlock X S₁ = Finset.restrict₂ (π := α) hS ∘ coordBlock X S₂ := by
    funext ω i; simp [coordBlock_apply]
  rw [hcomp]
  exact condEntropyRVReal_le_comp_right hU (aemeasurable_coordBlock hX S₂)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, hS i.2⟩ : ↥S₂))

/-! ### Slepian–Wolf rate region and total rate lower bound -/

/-- A rate vector `R : Fin N → ℝ` is Slepian–Wolf admissible for correlated sources `X` under
measure `P` if for every nonempty subset `A ⊆ Fin N`, the conditional Shannon entropy
$H_{P,\mathbb{R}}(X_A \mid X_{A^c})$ is bounded above by $\sum_{i \in A} R_i$. -/
def IsSlepianWolfAdmissible {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (R : Fin N → ℝ) : Prop :=
  ∀ A : Finset (Fin N), A.Nonempty →
    condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P ≤ ∑ i ∈ A, R i

/-- Definitional unfolding of `IsSlepianWolfAdmissible`. -/
lemma isSlepianWolfAdmissible_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (R : Fin N → ℝ) :
    IsSlepianWolfAdmissible X P R =
      (∀ A : Finset (Fin N), A.Nonempty →
        condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P ≤ ∑ i ∈ A, R i) := by rfl

/-- Equivalence characterization of `IsSlepianWolfAdmissible`. -/
@[simp, grind =] theorem isSlepianWolfAdmissible_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (R : Fin N → ℝ) :
    IsSlepianWolfAdmissible X P R ↔
      ∀ A : Finset (Fin N), A.Nonempty →
        condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P ≤ ∑ i ∈ A, R i := Iff.rfl

/-- The Slepian–Wolf admissible rate region of `N` correlated sources `X` under law `P`. -/
def slepianWolfRegion {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) : Set (Fin N → ℝ) :=
  {R | IsSlepianWolfAdmissible X P R}

/-- Definitional unfolding of `slepianWolfRegion`. -/
lemma slepianWolfRegion_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    slepianWolfRegion X P = {R | IsSlepianWolfAdmissible X P R} := by rfl

/-- Membership characterization of `slepianWolfRegion`. -/
@[simp, grind =] theorem mem_slepianWolfRegion_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (R : Fin N → ℝ) :
    R ∈ slepianWolfRegion X P ↔ IsSlepianWolfAdmissible X P R := Iff.rfl

/-- The Slepian–Wolf admissible rate region `slepianWolfRegion X P` is convex. -/
theorem convex_slepianWolfRegion {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) :
    Convex ℝ (slepianWolfRegion X P) := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab A hA
  rw [mem_slepianWolfRegion_iff, isSlepianWolfAdmissible_iff] at hR₁ hR₂
  have h1 := mul_le_mul_of_nonneg_left (hR₁ A hA) ha
  have h2 := mul_le_mul_of_nonneg_left (hR₂ A hA) hb
  have hsum : ∑ i ∈ A, (a • R₁ + b • R₂) i =
      a * (∑ i ∈ A, R₁ i) + b * (∑ i ∈ A, R₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  calc
    condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P
      = (a + b) * condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P := by rw [hab, one_mul]
    _ = a * condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P +
          b * condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P := add_mul _ _ _
    _ ≤ a * (∑ i ∈ A, R₁ i) + b * (∑ i ∈ A, R₂ i) := add_le_add h1 h2

/-- For `N` sources, the Slepian–Wolf rate region consists of $2^N - 1$ inequalities, one for
each nonempty subset of `Fin N`. -/
theorem card_nonempty_finset_fin_eq (N : ℕ) :
    (Finset.univ.filter fun A : Finset (Fin N) ↦ A.Nonempty).card = 2 ^ N - 1 := by
  have heq : (Finset.univ.filter fun A : Finset (Fin N) ↦ A.Nonempty) =
      (Finset.univ : Finset (Finset (Fin N))).erase ∅ := by
    ext A
    simp [Finset.nonempty_iff_ne_empty]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Every coordinate of a Slepian–Wolf admissible rate allocation under a probability measure `P`
is nonnegative. -/
theorem nonneg_of_isSlepianWolfAdmissible {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (R : Fin N → ℝ) (hR : IsSlepianWolfAdmissible X P R) (i : Fin N) :
    0 ≤ R i := by
  have hsing := hR {i} (Finset.singleton_nonempty i)
  rw [Finset.sum_singleton] at hsing
  exact (condEntropyRVReal_nonneg (coordBlock X {i}) (coordBlock X ({i} : Finset (Fin N))ᶜ)
    P).trans hsing

/-- **Multi-node Slepian–Wolf total rate inequality**: for any nonempty finite family of
a.e.-measurable discrete sources `X`, any Slepian–Wolf admissible rate vector `R` satisfies
$H_{P,\mathbb{R}}(X_0, \dots, X_{N-1}) \le \sum_{i=0}^{N-1} R_i$. -/
theorem shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (R : Fin N → ℝ) (hR : IsSlepianWolfAdmissible X P R) :
    shannonEntropyRVReal (fun ω i ↦ X i ω) P ≤ totalRate R := by
  have huniv := hR Finset.univ Finset.univ_nonempty
  rwa [condEntropyRVReal_coordBlock_univ_compl X P hX, ← totalRate_apply] at huniv

/-! ### Two-source Slepian–Wolf rate region and shared-information comparison -/

private lemma condEntropyRVReal_coordBlock_singleton_eq {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {α : I → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : I, Ω → α i) (P : Measure Ω) (hX : ∀ i, AEMeasurable (X i) P) {i₀ i₁ : I}
    (hcompl : ({i₀} : Finset I)ᶜ = {i₁}) :
    condEntropyRVReal (coordBlock X {i₀}) (coordBlock X ({i₀} : Finset I)ᶜ) P =
      condEntropyRVReal (X i₀) (X i₁) P := by
  rw [hcompl]
  calc
    condEntropyRVReal (coordBlock X {i₀}) (coordBlock X {i₁}) P
      = condEntropyRVReal ((singletonCoordEquiv α i₀) ∘ coordBlock X {i₀})
          (coordBlock X {i₁}) P :=
          (condEntropyRVReal_comp_equiv_left (singletonCoordEquiv α i₀)
            (aemeasurable_coordBlock hX {i₀}) (aemeasurable_coordBlock hX {i₁})).symm
    _ = condEntropyRVReal (X i₀) ((singletonCoordEquiv α i₁) ∘ coordBlock X {i₁}) P := by
          rw [singletonCoordEquiv_comp_coordBlock]
          exact (condEntropyRVReal_comp_equiv_right (singletonCoordEquiv α i₁)
            (hX i₀) (aemeasurable_coordBlock hX {i₁})).symm
    _ = condEntropyRVReal (X i₀) (X i₁) P := by
          rw [singletonCoordEquiv_comp_coordBlock]

/-- **Two-source Slepian–Wolf rate region characterization**: for two a.e.-measurable sources
`X 0` and `X 1`, `R : Fin 2 → ℝ` is Slepian–Wolf admissible if and only if
$H_{P,\mathbb{R}}(X_0 \mid X_1) \le R_0$, $H_{P,\mathbb{R}}(X_1 \mid X_0) \le R_1$, and
$H_{P,\mathbb{R}}(X_0, X_1) \le R_0 + R_1$. -/
theorem isSlepianWolfAdmissible_two_iff {Ω : Type*} [MeasurableSpace Ω] {α : Fin 2 → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin 2, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (R : Fin 2 → ℝ) :
    IsSlepianWolfAdmissible X P R ↔
      condEntropyRVReal (X 0) (X 1) P ≤ R 0 ∧
      condEntropyRVReal (X 1) (X 0) P ≤ R 1 ∧
      shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) P ≤ R 0 + R 1 := by
  have h01 : condEntropyRVReal (coordBlock X {0}) (coordBlock X ({0} : Finset (Fin 2))ᶜ) P =
      condEntropyRVReal (X 0) (X 1) P :=
    condEntropyRVReal_coordBlock_singleton_eq X P hX (by decide)
  have h10 : condEntropyRVReal (coordBlock X {1}) (coordBlock X ({1} : Finset (Fin 2))ᶜ) P =
      condEntropyRVReal (X 1) (X 0) P :=
    condEntropyRVReal_coordBlock_singleton_eq X P hX (by decide)
  have hpair : (pairUnivCoordEquiv α) ∘ coordBlock X Finset.univ = fun ω ↦ (X 0 ω, X 1 ω) := by
    funext ω; simp [pairUnivCoordEquiv, coordBlock_apply]
  have hall : condEntropyRVReal (coordBlock X Finset.univ)
      (coordBlock X (Finset.univ : Finset (Fin 2))ᶜ) P =
      shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) P := by
    rw [Finset.compl_univ,
      condEntropyRVReal_coordBlock_empty X (aemeasurable_coordBlock hX Finset.univ),
      ← hpair, shannonEntropyRVReal_comp_equiv (pairUnivCoordEquiv α)
        (aemeasurable_coordBlock hX Finset.univ)]
  constructor
  · intro hR
    refine ⟨?_, ?_, ?_⟩
    · simpa [h01] using hR {0} (Finset.singleton_nonempty 0)
    · simpa [h10] using hR {1} (Finset.singleton_nonempty 1)
    · have hu := hR Finset.univ Finset.univ_nonempty
      rwa [hall, Fin.sum_univ_two] at hu
  · rintro ⟨hR0, hR1, hR01⟩ A hA
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
    · have hAeq : A = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hAeq
      rwa [hall, Fin.sum_univ_two]
    · have hAeq : A = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hAeq
      simpa [h01] using hR0
    · have hAeq : A = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hAeq
      simpa [h10] using hR1
    · obtain ⟨i, hi⟩ := hA
      fin_cases i <;> contradiction

/-- Rate region for two encoders allowed to share information, bounded by nonnegativity
$0 \le R_0$, $0 \le R_1$ (Fig. 1(a)) and $H_{P,\mathbb{R}}(X_0, X_1) \le R_0 + R_1$. -/
def sharedRateRegion {Ω : Type*} [MeasurableSpace Ω] {α : Fin 2 → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin 2, Ω → α i) (P : Measure Ω) : Set (Fin 2 → ℝ) :=
  {R | 0 ≤ R 0 ∧ 0 ≤ R 1 ∧ shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) P ≤ R 0 + R 1}

/-- Definitional unfolding of `sharedRateRegion`. -/
lemma sharedRateRegion_def {Ω : Type*} [MeasurableSpace Ω] {α : Fin 2 → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin 2, Ω → α i) (P : Measure Ω) :
    sharedRateRegion X P =
      {R | 0 ≤ R 0 ∧ 0 ≤ R 1 ∧
        shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) P ≤ R 0 + R 1} := by rfl

/-- Membership characterization of `sharedRateRegion`. -/
@[simp, grind =] theorem mem_sharedRateRegion_iff {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin 2 → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin 2, Ω → α i) (P : Measure Ω) (R : Fin 2 → ℝ) :
    R ∈ sharedRateRegion X P ↔
      0 ≤ R 0 ∧ 0 ≤ R 1 ∧
        shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) P ≤ R 0 + R 1 := Iff.rfl

/-- Without encoder information sharing, the Slepian–Wolf rate region is contained in the
cooperative shared-information rate region. -/
theorem slepianWolfRegion_subset_sharedRateRegion {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin 2 → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin 2, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    slepianWolfRegion X P ⊆ sharedRateRegion X P := by
  intro R hR
  rw [mem_slepianWolfRegion_iff] at hR
  have h0 := nonneg_of_isSlepianWolfAdmissible X P R hR 0
  have h1 := nonneg_of_isSlepianWolfAdmissible X P R hR 1
  rw [isSlepianWolfAdmissible_two_iff X P hX R] at hR
  exact ⟨h0, h1, hR.2.2⟩

/-- A point in `sharedRateRegion` fails to belong to `slepianWolfRegion` only at the individual
rate bounds: whenever $R \in \mathrm{sharedRateRegion}$ satisfies $H(X_0 \mid X_1) \le R_0$ and
$H(X_1 \mid X_0) \le R_1$, it belongs to `slepianWolfRegion`. -/
theorem mem_slepianWolfRegion_of_mem_sharedRateRegion {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin 2 → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin 2, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {R : Fin 2 → ℝ}
    (hS : R ∈ sharedRateRegion X P) (hR0 : condEntropyRVReal (X 0) (X 1) P ≤ R 0)
    (hR1 : condEntropyRVReal (X 1) (X 0) P ≤ R 1) :
    R ∈ slepianWolfRegion X P := by
  rw [mem_slepianWolfRegion_iff, isSlepianWolfAdmissible_two_iff X P hX R]
  exact ⟨hR0, hR1, ((mem_sharedRateRegion_iff X P R).mp hS).2.2⟩

/-- **Strict inclusion witness between Slepian–Wolf and shared-information rate regions**:
for independent uniform binary sources on `Fin 2 × Fin 2`, the nonnegative corner rate
`(2 * Real.log 2, 0)` belongs to `sharedRateRegion` but not to `slepianWolfRegion`. -/
theorem exists_sharedRate_not_isSlepianWolfAdmissible :
    ∃ (P : Measure (Fin 2 × Fin 2)) (X : ∀ _ : Fin 2, Fin 2 × Fin 2 → Fin 2),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧
        ∃ R ∈ sharedRateRegion X P, 0 ≤ R 0 ∧ 0 ≤ R 1 ∧ R ∉ slepianWolfRegion X P := by
  let P : Measure (Fin 2 × Fin 2) := (PMF.uniformFintype (Fin 2 × Fin 2)).toMeasure
  let X : ∀ _ : Fin 2, Fin 2 × Fin 2 → Fin 2 := fun i ↦ match i with
    | ⟨0, _⟩ => Prod.fst
    | ⟨1, _⟩ => Prod.snd
  have hX : ∀ i, Measurable (X i) := fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  let e : (Fin 2 × Fin 2) ≃ᵐ (∀ _ : Fin 2, Fin 2) :=
    ⟨⟨fun z i ↦ X i z, fun f ↦ (f 0, f 1), fun ⟨_, _⟩ ↦ rfl,
      fun f ↦ by ext i; fin_cases i <;> rfl⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have he_comp : (fun z : Fin 2 × Fin 2 ↦ (X 0 z, X 1 z)) =
      (pairUnivCoordEquiv (fun _ : Fin 2 ↦ Fin 2)) ∘ coordBlock X Finset.univ := by
    funext z; simp [pairUnivCoordEquiv, coordBlock_apply]
  have hent : shannonEntropyRVReal (fun z : Fin 2 × Fin 2 ↦ (X 0 z, X 1 z)) P =
      2 * Real.log 2 := by
    have h1 : shannonEntropyRVReal (coordBlock X Finset.univ) P =
        shannonEntropyReal (P.map fun z i ↦ X i z) := by
      rw [shannonEntropyRVReal_coordBlock_eq_subsetEntropyRVReal X P Finset.univ,
        subsetEntropyRVReal_eq_subsetEntropyReal_map hX P Finset.univ, subsetEntropyReal_univ]
    have h2 : (P.map fun z i ↦ X i z) = P.map e := rfl
    have h3 : shannonEntropyReal P = Real.log (Fintype.card (Fin 2 × Fin 2)) := by
      rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
    rw [he_comp, shannonEntropyRVReal_comp_equiv (pairUnivCoordEquiv (fun _ : Fin 2 ↦ Fin 2))
      (aemeasurable_coordBlock (fun i ↦ (hX i).aemeasurable) Finset.univ),
      h1, h2, shannonEntropyReal_map_equiv e P, h3]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  let R : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 * Real.log 2 else 0
  refine ⟨P, X, inferInstance, hX, R, ?_, ?_, ?_, ?_⟩
  · rw [mem_sharedRateRegion_iff, hent]
    refine ⟨by simp only [R, ↓reduceIte]; positivity,
      by simp only [R, one_ne_zero, ↓reduceIte, le_refl],
      by simp only [R, ↓reduceIte, one_ne_zero, add_zero, le_refl]⟩
  · simp only [R, ↓reduceIte]; positivity
  · simp only [R, one_ne_zero, ↓reduceIte, le_refl]
  · intro hSW
    rw [mem_slepianWolfRegion_iff,
      isSlepianWolfAdmissible_two_iff X P (fun i ↦ (hX i).aemeasurable) R] at hSW
    have hR1 : R 1 = 0 := by simp [R]
    have hcond0 : condEntropyRVReal (X 1) (X 0) P = 0 :=
      le_antisymm (hSW.2.1.trans_eq hR1)
        (condEntropyRVReal_nonneg (X 1) (X 0) P)
    have hzero := (condEntropyRVReal_eq_zero_iff (hX 1).aemeasurable (hX 0).aemeasurable).1
      hcond0 0
    have hsing : ∀ z : Fin 2 × Fin 2, P {z} = (4 : ℝ≥0∞)⁻¹ := fun z ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
        PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin]
      norm_num
    have h42 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num
    have hmap0 : P.map (X 0) {0} = (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.map_apply (hX 0) (measurableSet_singleton 0),
        show X 0 ⁻¹' ({0} : Set (Fin 2)) =
          ({(0, 0)} ∪ {(0, 1)} : Set (Fin 2 × Fin 2)) by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [X],
        measure_union (by simp) (measurableSet_singleton _), hsing, hsing, h42]
    obtain ⟨x, hx⟩ := hzero (by rw [hmap0]; simp)
    have hmap_pair : P.map (fun ω ↦ (X 1 ω, X 0 ω)) {(x, 0)} = (4 : ℝ≥0∞)⁻¹ := by
      rw [Measure.map_apply ((hX 1).prodMk (hX 0)) (measurableSet_singleton (x, 0)),
        show (fun ω : Fin 2 × Fin 2 ↦ (X 1 ω, X 0 ω)) ⁻¹' ({(x, 0)} : Set (Fin 2 × Fin 2)) =
          {(0, x)} by ext ⟨a, b⟩; simp [X, eq_comm, and_comm],
        hsing]
    rw [hmap_pair, hmap0] at hx
    exact (by norm_num : (4 : ℝ≥0∞)⁻¹ ≠ 2⁻¹) hx

/-! ### Three-source Slepian–Wolf rate region -/

private lemma condEntropyRVReal_coordBlock_single_pair {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {α : I → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : I, Ω → α i) (P : Measure Ω) (hX : ∀ i, AEMeasurable (X i) P) {i₀ i₁ i₂ : I}
    (hne : i₁ ≠ i₂) (hcompl : ({i₀} : Finset I)ᶜ = {i₁, i₂}) :
    condEntropyRVReal (coordBlock X {i₀}) (coordBlock X ({i₀} : Finset I)ᶜ) P =
      condEntropyRVReal (X i₀) (fun ω ↦ (X i₁ ω, X i₂ ω)) P := by
  rw [hcompl]
  calc
    condEntropyRVReal (coordBlock X {i₀}) (coordBlock X {i₁, i₂}) P
      = condEntropyRVReal ((singletonCoordEquiv α i₀) ∘ coordBlock X {i₀})
          (coordBlock X {i₁, i₂}) P :=
          (condEntropyRVReal_comp_equiv_left (singletonCoordEquiv α i₀)
            (aemeasurable_coordBlock hX {i₀}) (aemeasurable_coordBlock hX {i₁, i₂})).symm
    _ = condEntropyRVReal (X i₀) ((pairCoordEquiv α hne) ∘ coordBlock X {i₁, i₂}) P := by
          rw [singletonCoordEquiv_comp_coordBlock]
          exact (condEntropyRVReal_comp_equiv_right (pairCoordEquiv α hne)
            (hX i₀) (aemeasurable_coordBlock hX {i₁, i₂})).symm
    _ = condEntropyRVReal (X i₀) (fun ω ↦ (X i₁ ω, X i₂ ω)) P := by
          rw [pairCoordEquiv_comp_coordBlock]

private lemma condEntropyRVReal_coordBlock_pair_single {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {α : I → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : I, Ω → α i) (P : Measure Ω) (hX : ∀ i, AEMeasurable (X i) P) {i₀ i₁ i₂ : I}
    (hne : i₀ ≠ i₁) (hcompl : ({i₀, i₁} : Finset I)ᶜ = {i₂}) :
    condEntropyRVReal (coordBlock X {i₀, i₁}) (coordBlock X ({i₀, i₁} : Finset I)ᶜ) P =
      condEntropyRVReal (fun ω ↦ (X i₀ ω, X i₁ ω)) (X i₂) P := by
  rw [hcompl]
  calc
    condEntropyRVReal (coordBlock X {i₀, i₁}) (coordBlock X {i₂}) P
      = condEntropyRVReal ((pairCoordEquiv α hne) ∘ coordBlock X {i₀, i₁})
          (coordBlock X {i₂}) P :=
          (condEntropyRVReal_comp_equiv_left (pairCoordEquiv α hne)
            (aemeasurable_coordBlock hX {i₀, i₁}) (aemeasurable_coordBlock hX {i₂})).symm
    _ = condEntropyRVReal (fun ω ↦ (X i₀ ω, X i₁ ω))
          ((singletonCoordEquiv α i₂) ∘ coordBlock X {i₂}) P := by
          rw [pairCoordEquiv_comp_coordBlock]
          exact (condEntropyRVReal_comp_equiv_right (singletonCoordEquiv α i₂)
            ((hX i₀).prodMk (hX i₁)) (aemeasurable_coordBlock hX {i₂})).symm
    _ = condEntropyRVReal (fun ω ↦ (X i₀ ω, X i₁ ω)) (X i₂) P := by
          rw [singletonCoordEquiv_comp_coordBlock]

/-- **Three-source Slepian–Wolf rate region characterization**: for three a.e.-measurable
sources `X 0`, `X 1`, `X 2`, `R : Fin 3 → ℝ` is Slepian–Wolf admissible if and only if all
$2^3 - 1 = 7$ subset conditional and joint entropy inequalities hold. -/
theorem isSlepianWolfAdmissible_three_iff {Ω : Type*} [MeasurableSpace Ω] {α : Fin 3 → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin 3, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (R : Fin 3 → ℝ) :
    IsSlepianWolfAdmissible X P R ↔
      condEntropyRVReal (X 0) (fun ω ↦ (X 1 ω, X 2 ω)) P ≤ R 0 ∧
      condEntropyRVReal (X 1) (fun ω ↦ (X 0 ω, X 2 ω)) P ≤ R 1 ∧
      condEntropyRVReal (X 2) (fun ω ↦ (X 0 ω, X 1 ω)) P ≤ R 2 ∧
      condEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) (X 2) P ≤ R 0 + R 1 ∧
      condEntropyRVReal (fun ω ↦ (X 1 ω, X 2 ω)) (X 0) P ≤ R 1 + R 2 ∧
      condEntropyRVReal (fun ω ↦ (X 0 ω, X 2 ω)) (X 1) P ≤ R 0 + R 2 ∧
      shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω, X 2 ω)) P ≤ R 0 + R 1 + R 2 := by
  have h0 : condEntropyRVReal (coordBlock X {0}) (coordBlock X ({0} : Finset (Fin 3))ᶜ) P =
      condEntropyRVReal (X 0) (fun ω ↦ (X 1 ω, X 2 ω)) P :=
    condEntropyRVReal_coordBlock_single_pair X P hX (by decide) (by decide)
  have h1 : condEntropyRVReal (coordBlock X {1}) (coordBlock X ({1} : Finset (Fin 3))ᶜ) P =
      condEntropyRVReal (X 1) (fun ω ↦ (X 0 ω, X 2 ω)) P :=
    condEntropyRVReal_coordBlock_single_pair X P hX (by decide) (by decide)
  have h2 : condEntropyRVReal (coordBlock X {2}) (coordBlock X ({2} : Finset (Fin 3))ᶜ) P =
      condEntropyRVReal (X 2) (fun ω ↦ (X 0 ω, X 1 ω)) P :=
    condEntropyRVReal_coordBlock_single_pair X P hX (by decide) (by decide)
  have h01 : condEntropyRVReal (coordBlock X {0, 1})
      (coordBlock X ({0, 1} : Finset (Fin 3))ᶜ) P =
      condEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω)) (X 2) P :=
    condEntropyRVReal_coordBlock_pair_single X P hX (by decide) (by decide)
  have h12 : condEntropyRVReal (coordBlock X {1, 2})
      (coordBlock X ({1, 2} : Finset (Fin 3))ᶜ) P =
      condEntropyRVReal (fun ω ↦ (X 1 ω, X 2 ω)) (X 0) P :=
    condEntropyRVReal_coordBlock_pair_single X P hX (by decide) (by decide)
  have h02 : condEntropyRVReal (coordBlock X {0, 2})
      (coordBlock X ({0, 2} : Finset (Fin 3))ᶜ) P =
      condEntropyRVReal (fun ω ↦ (X 0 ω, X 2 ω)) (X 1) P :=
    condEntropyRVReal_coordBlock_pair_single X P hX (by decide) (by decide)
  have htriple : (tripleUnivCoordEquiv α) ∘ coordBlock X Finset.univ =
      fun ω ↦ (X 0 ω, X 1 ω, X 2 ω) := by
    funext ω; simp [tripleUnivCoordEquiv, coordBlock_apply]
  have hall : condEntropyRVReal (coordBlock X Finset.univ)
      (coordBlock X (Finset.univ : Finset (Fin 3))ᶜ) P =
      shannonEntropyRVReal (fun ω ↦ (X 0 ω, X 1 ω, X 2 ω)) P := by
    rw [Finset.compl_univ,
      condEntropyRVReal_coordBlock_empty X (aemeasurable_coordBlock hX Finset.univ),
      ← htriple, shannonEntropyRVReal_comp_equiv (tripleUnivCoordEquiv α)
        (aemeasurable_coordBlock hX Finset.univ)]
  have hsum_univ : ∑ i : Fin 3, R i = R 0 + R 1 + R 2 := by
    rw [Fin.sum_univ_three, add_assoc]
  have hsum_pair : ∀ {a b : Fin 3}, a ≠ b → ∑ i ∈ ({a, b} : Finset (Fin 3)), R i = R a + R b :=
    fun hab ↦ Finset.sum_pair hab
  constructor
  · intro hR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [h0] using hR {0} (Finset.singleton_nonempty 0)
    · simpa [h1] using hR {1} (Finset.singleton_nonempty 1)
    · simpa [h2] using hR {2} (Finset.singleton_nonempty 2)
    · simpa [h01, hsum_pair (by decide : (0 : Fin 3) ≠ 1)] using
        hR {0, 1} (Finset.insert_nonempty 0 {1})
    · simpa [h12, hsum_pair (by decide : (1 : Fin 3) ≠ 2)] using
        hR {1, 2} (Finset.insert_nonempty 1 {2})
    · simpa [h02, hsum_pair (by decide : (0 : Fin 3) ≠ 2)] using
        hR {0, 2} (Finset.insert_nonempty 0 {2})
    · have hu := hR Finset.univ Finset.univ_nonempty
      rwa [hall, hsum_univ] at hu
  · rintro ⟨hR0, hR1, hR2, hR01, hR12, hR02, hR012⟩ A hA
    by_cases c0 : (0 : Fin 3) ∈ A <;> by_cases c1 : (1 : Fin 3) ∈ A <;>
      by_cases c2 : (2 : Fin 3) ∈ A
    · have hAeq : A = Finset.univ := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; rwa [hall, hsum_univ]
    · have hAeq : A = {0, 1} := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; simpa [h01, hsum_pair (by decide : (0 : Fin 3) ≠ 1)] using hR01
    · have hAeq : A = {0, 2} := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; simpa [h02, hsum_pair (by decide : (0 : Fin 3) ≠ 2)] using hR02
    · have hAeq : A = {0} := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; simpa [h0] using hR0
    · have hAeq : A = {1, 2} := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; simpa [h12, hsum_pair (by decide : (1 : Fin 3) ≠ 2)] using hR12
    · have hAeq : A = {1} := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; simpa [h1] using hR1
    · have hAeq : A = {2} := by ext i; fin_cases i <;> simp [c0, c1, c2]
      subst hAeq; simpa [h2] using hR2
    · obtain ⟨i, hi⟩ := hA
      fin_cases i <;> contradiction

end Papers.arxiv_2104_09925

end
