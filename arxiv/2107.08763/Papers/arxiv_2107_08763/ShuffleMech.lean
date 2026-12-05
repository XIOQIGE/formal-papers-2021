module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.Defs
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Histograms, Shuffling, and Subsampled Shuffle Mechanisms

This module formalizes the finite output histogram space $\mathcal{A}_B^k$, the $k$-client shuffle
mechanism $\mathcal{M}_{\mathrm{sh}}$, the $(n, k)$ subsampled shuffle mechanism $\mathcal{M}$,
and their multinomial and discrete Markov kernel properties for Girgis, Data, and Diggavi,
*Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed Learning*
(`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.histogramSet`, `Papers.arxiv_2107_08763.msgHistogram`:
  the finite set $\mathcal{A}_B^k$ of $B$-bin histograms summing to $k$ and the message-tuple
  histogram map.
- `Papers.arxiv_2107_08763.prodShuffleDist`,
  `Papers.arxiv_2107_08763.isProbDist_prodShuffleDist`: histogram law $F(\mathcal{P})$ of $k$
  independent discrete distributions and its probability distribution property on
  `histogramSet B k`.
- `Papers.arxiv_2107_08763.shuffleMech`,
  `Papers.arxiv_2107_08763.shuffleMech_eq_prodShuffleDist`,
  `Papers.arxiv_2107_08763.isDiscreteMarkovKernel_shuffleMech`,
  `Papers.arxiv_2107_08763.shuffleMech_const_eq_multinomialWeightReal`: the $k$-client shuffle
  mechanism, permutation invariance, Markov kernel property, and multinomial specialization on
  constant datasets.
- `Papers.arxiv_2107_08763.subsampledShuffleMech`,
  `Papers.arxiv_2107_08763.isDiscreteMarkovKernel_subsampledShuffleMech`: the $(n, k)$ subsampled
  shuffle mechanism and its discrete Markov kernel property.
- `Papers.arxiv_2107_08763.exists_nontrivial_ldp_and_shuffleMech`: non-vacuity witness on
  nontrivial carriers using binary randomized response.

## Source correspondence

From `arXiv:2107.08763v1`:
- `main_results.tex:6-18` (``, ``):
  `histogramSet`, `msgHistogram`, `subsampledShuffleMech`.
- `general_case.tex:4-8`, `ternary_DP_shuffle.tex:88-100` (``):
  `prodShuffleDist`, `shuffleMech`, `shuffleMech_eq_prodShuffleDist`.
- `app_ternary_special_case_DD.tex:24-35`: `shuffleMech_const_eq_multinomialWeightReal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2107_08763

section ShuffleMechanisms

variable {X : Type*}

/-- The finite set $\mathcal{A}_B^k = \{h : \mathrm{Fin}\,B \to \mathbb{N} \mid \sum_j h_j = k\}$
of $B$-bin histograms with total count $k$. -/
def histogramSet (B k : ℕ) : Finset (Fin B → ℕ) :=
  Finset.piAntidiag Finset.univ k

/-- Unfolding formula for `histogramSet`. -/
lemma histogramSet_def (B k : ℕ) :
    histogramSet B k = Finset.piAntidiag Finset.univ k :=
  rfl

/-- Membership characterization for `histogramSet B k`: `h ∈ histogramSet B k ↔ ∑ j, h j = k`. -/
@[simp, grind =]
lemma mem_histogramSet_iff {B k : ℕ} {h : Fin B → ℕ} :
    h ∈ histogramSet B k ↔ ∑ j : Fin B, h j = k := by
  simp [histogramSet_def, Finset.mem_piAntidiag]

/-- The bin-count histogram of a $k$-tuple of discrete messages `y : Fin k → Fin B`. -/
def msgHistogram {B k : ℕ} (y : Fin k → Fin B) (j : Fin B) : ℕ :=
  #(Finset.univ.filter fun i : Fin k ↦ y i = j)

/-- Unfolding formula for `msgHistogram`. -/
lemma msgHistogram_def {B k : ℕ} (y : Fin k → Fin B) :
    msgHistogram y = fun j : Fin B ↦ #(Finset.univ.filter fun i : Fin k ↦ y i = j) :=
  rfl

/-- Pointwise evaluation of `msgHistogram`. -/
@[grind =]
lemma msgHistogram_apply {B k : ℕ} (y : Fin k → Fin B) (j : Fin B) :
    msgHistogram y j = #(Finset.univ.filter fun i : Fin k ↦ y i = j) :=
  rfl

/-- The bin counts of any $k$-tuple `y : Fin k → Fin B` sum to $k$. -/
@[simp, grind =]
lemma sum_msgHistogram {B k : ℕ} (y : Fin k → Fin B) :
    ∑ j : Fin B, msgHistogram y j = k := by
  simp only [msgHistogram_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Every message tuple `y : Fin k → Fin B` has histogram in `histogramSet B k`. -/
lemma msgHistogram_mem_histogramSet {B k : ℕ} (y : Fin k → Fin B) :
    msgHistogram y ∈ histogramSet B k :=
  mem_histogramSet_iff.mpr (sum_msgHistogram y)

/-- Precomposing a message tuple `y : Fin k → Fin B` with a permutation `σ : Equiv.Perm (Fin k)`
leaves its histogram unchanged. -/
@[simp, grind =]
lemma msgHistogram_comp_perm {B k : ℕ} (y : Fin k → Fin B) (σ : Equiv.Perm (Fin k)) :
    msgHistogram (y ∘ σ) = msgHistogram y := by
  ext j
  simp only [msgHistogram_apply, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i₁ _ i₂ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
      exact hi, Equiv.apply_symm_apply σ i⟩)

/-- The histogram distribution $F(\mathcal{P})$ on `histogramSet B k` induced by $k$ independent
client distributions `P : Fin k → Fin B → ℝ`. -/
def prodShuffleDist {B k : ℕ} (P : Fin k → Fin B → ℝ) (h : histogramSet B k) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram y = h.1),
    ∏ i : Fin k, P i (y i)

/-- Unfolding formula for `prodShuffleDist`. -/
lemma prodShuffleDist_def {B k : ℕ} (P : Fin k → Fin B → ℝ) (h : histogramSet B k) :
    prodShuffleDist P h =
      ∑ y ∈ Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram y = h.1),
        ∏ i : Fin k, P i (y i) :=
  rfl

/-- Nonnegativity of `prodShuffleDist P h` when all client distributions are nonnegative. -/
lemma prodShuffleDist_nonneg {B k : ℕ} {P : Fin k → Fin B → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (h : histogramSet B k) : 0 ≤ prodShuffleDist P h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hP i _

/-- The sum of `prodShuffleDist P h` over `h : histogramSet B k` equals `∏ i, ∑ j, P i j`. -/
lemma sum_prodShuffleDist {B k : ℕ} (P : Fin k → Fin B → ℝ) :
    ∑ h : histogramSet B k, prodShuffleDist P h = ∏ i : Fin k, ∑ j : Fin B, P i j := by
  simp only [prodShuffleDist_def]
  rw [← Finset.sum_biUnion]
  · have huniv : (Finset.univ : Finset (histogramSet B k)).biUnion
        (fun h ↦ Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram y = h.1)) =
        Finset.univ := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩, rfl⟩
    rw [huniv, Fintype.prod_sum]
  · intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    ext1
    rw [← (Finset.mem_filter.mp hy₁).2, ← (Finset.mem_filter.mp hy₂).2]

/-- If every client distribution `P i` is a probability distribution, then `prodShuffleDist P` is a
probability distribution on `histogramSet B k`. -/
lemma isProbDist_prodShuffleDist {B k : ℕ} {P : Fin k → Fin B → ℝ}
    (hP : ∀ i : Fin k, IsProbDist (P i)) :
    IsProbDist (prodShuffleDist P) := by
  refine isProbDist_iff.mpr ⟨prodShuffleDist_nonneg fun i ↦ (hP i).nonneg, ?_⟩
  rw [sum_prodShuffleDist]
  exact Finset.prod_eq_one fun i _ ↦ (hP i).sum_eq_one

/-- The $k$-client shuffle mechanism $\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_k)$ outputting the
histogram in `histogramSet B k` of a uniformly random permutation of
$(\mathcal{R}(d_1), \dots, \mathcal{R}(d_k))$. -/
noncomputable def shuffleMech {B k : ℕ} (R : X → Fin B → ℝ) (D : Fin k → X)
    (h : histogramSet B k) : ℝ :=
  ((Nat.factorial k : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin k),
      ∑ y ∈ Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram (y ∘ σ) = h.1),
        ∏ i : Fin k, R (D i) (y i)

/-- Unfolding formula for `shuffleMech`. -/
lemma shuffleMech_def {B k : ℕ} (R : X → Fin B → ℝ) (D : Fin k → X) (h : histogramSet B k) :
    shuffleMech R D h =
      ((Nat.factorial k : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin k),
          ∑ y ∈ Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram (y ∘ σ) = h.1),
            ∏ i : Fin k, R (D i) (y i) :=
  rfl

/-- Since `msgHistogram (y ∘ σ) = msgHistogram y` for every permutation `σ`, `shuffleMech R D`
coincides identically with `prodShuffleDist (fun i ↦ R (D i))`. -/
@[simp, grind =]
lemma shuffleMech_eq_prodShuffleDist {B k : ℕ} (R : X → Fin B → ℝ) (D : Fin k → X) :
    shuffleMech R D = prodShuffleDist (fun i ↦ R (D i)) := by
  ext h
  rw [shuffleMech_def, prodShuffleDist_def]
  simp_rw [msgHistogram_comp_perm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- `shuffleMech R` is a discrete Markov kernel into `histogramSet B k` whenever `R` is a
discrete Markov kernel. -/
lemma isDiscreteMarkovKernel_shuffleMech {B k : ℕ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) :
    IsDiscreteMarkovKernel (shuffleMech (k := k) R) := by
  rw [isDiscreteMarkovKernel_iff]
  intro D
  rw [shuffleMech_eq_prodShuffleDist]
  exact isProbDist_prodShuffleDist fun i ↦ hR (D i)

/-- The number of message tuples `y : Fin k → Fin B` with histogram `h` (`∑ j, h j = k`) equals
`Nat.multinomial Finset.univ h`. -/
private lemma card_msgHistogram_eq_multinomial :
    ∀ (B k : ℕ) (h : Fin B → ℕ), ∑ j : Fin B, h j = k →
      #(Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram y = h)) =
        Nat.multinomial Finset.univ h
  | 0, k, h, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    subst hsum
    have huniv : Finset.univ.filter (fun y : Fin 0 → Fin 0 ↦ msgHistogram y = h) = Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      ext j
      exact Fin.elim0 j
    rw [huniv]
    simp [Nat.multinomial]
  | B + 1, k, h, hsum => by
    classical
    rw [Fin.sum_univ_castSucc] at hsum
    set m : ℕ := h (Fin.last B)
    set k' : ℕ := ∑ j : Fin B, h j.castSucc
    have hk_eq : k' + m = k := hsum
    have hm_le : m ≤ k := by omega
    have hk'_eq : k - m = k' := by omega
    have hmult :
        Nat.multinomial Finset.univ h =
          k.choose m * Nat.multinomial Finset.univ (fun j : Fin B ↦ h j.castSucc) := by
      have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (B + 1))) h
      have hprod_pos : 0 < ∏ j : Fin B, Nat.factorial (h j.castSucc) :=
        Finset.prod_pos (fun j _ ↦ Nat.factorial_pos _)
      have hm_pos : 0 < Nat.factorial m := Nat.factorial_pos m
      have hsum_cast : ∑ i : Fin (B + 1), h i = k := by
        rw [Fin.sum_univ_castSucc]
        exact hsum
      have hsum_sub : ∑ j : Fin B, h j.castSucc = k - m := by omega
      rw [hsum_cast] at hspec1
      have hchoose_spec := Nat.choose_mul_factorial_mul_factorial hm_le
      have htot :
          Nat.multinomial Finset.univ h *
              ((∏ j : Fin B, Nat.factorial (h j.castSucc)) * Nat.factorial m) =
            (k.choose m * Nat.multinomial Finset.univ (fun j : Fin B ↦ h j.castSucc)) *
              ((∏ j : Fin B, Nat.factorial (h j.castSucc)) * Nat.factorial m) := by
        calc
          Nat.multinomial Finset.univ h *
                ((∏ j : Fin B, Nat.factorial (h j.castSucc)) * Nat.factorial m)
              = Nat.multinomial Finset.univ h * ∏ i : Fin (B + 1), Nat.factorial (h i) := by
                  rw [Fin.prod_univ_castSucc]
          _ = Nat.factorial k := by rw [mul_comm]; exact hspec1
          _ = k.choose m * Nat.factorial m * Nat.factorial (k - m) := by rw [← hchoose_spec]
          _ = k.choose m * Nat.factorial m *
                (Nat.multinomial Finset.univ (fun j : Fin B ↦ h j.castSucc) *
                  ∏ j : Fin B, Nat.factorial (h j.castSucc)) := by
                  rw [mul_comm (Nat.multinomial _ _),
                    Nat.multinomial_spec (Finset.univ : Finset (Fin B))
                      (fun j : Fin B ↦ h j.castSucc), hsum_sub]
          _ = (k.choose m * Nat.multinomial Finset.univ (fun j : Fin B ↦ h j.castSucc)) *
                ((∏ j : Fin B, Nat.factorial (h j.castSucc)) * Nat.factorial m) := by ring
      exact Nat.mul_right_cancel (Nat.mul_pos hprod_pos hm_pos) htot
    have hchoose_eq : k.choose m = #(Finset.powersetCard m (Finset.univ : Finset (Fin k))) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hmult, hchoose_eq,
      ← card_msgHistogram_eq_multinomial B k' (fun j : Fin B ↦ h j.castSucc) rfl,
      ← Finset.card_product]
    refine Finset.card_bij
      (fun y hy ↦
        (Finset.univ.filter (fun i : Fin k ↦ y i = Fin.last B),
          fun r : Fin k' ↦
            let Sc := (Finset.univ.filter (fun i : Fin k ↦ y i = Fin.last B))ᶜ
            have hSc : #Sc = k' := by
              have hyh : msgHistogram y = h := (Finset.mem_filter.mp hy).2
              have hcard_S : #(Finset.univ.filter (fun i : Fin k ↦ y i = Fin.last B)) = m := by
                rw [← msgHistogram_apply, hyh]
              rw [Finset.card_compl, Fintype.card_fin, hcard_S, hk'_eq]
            (y (Sc.orderEmbOfFin hSc r)).castPred (by
              have hmem := Sc.orderEmbOfFin_mem hSc r
              simp only [Sc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact hmem)))
      (fun y hy ↦ by
        have hyh : msgHistogram y = h := (Finset.mem_filter.mp hy).2
        have hcard_S : #(Finset.univ.filter (fun i : Fin k ↦ y i = Fin.last B)) = m := by
          rw [← msgHistogram_apply, hyh]
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_S⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        ext j
        conv_lhs => rw [msgHistogram_apply]
        conv_rhs => rw [← congrFun hyh j.castSucc, msgHistogram_apply]
        set Sc := (Finset.univ.filter (fun i : Fin k ↦ y i = Fin.last B))ᶜ
        have hSc : #Sc = k' := by
          rw [Finset.card_compl, Fintype.card_fin, hcard_S, hk'_eq]
        refine Finset.card_bij
          (fun r _ ↦ Sc.orderEmbOfFin hSc r)
          (fun r hr ↦ by
            have hne : y (Sc.orderEmbOfFin hSc r) ≠ Fin.last B := by
              have hmem := Sc.orderEmbOfFin_mem hSc r
              simp only [Sc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact hmem
            have hr' : (y (Sc.orderEmbOfFin hSc r)).castPred hne = j := by
              simpa [Sc] using (Finset.mem_filter.mp hr).2
            have hcast := congrArg Fin.castSucc hr'
            simp only [Fin.castSucc_castPred] at hcast
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩)
          (fun r₁ _ r₂ _ h ↦ (Sc.orderEmbOfFin hSc).injective h)
          (fun i hi ↦ by
            have hyi : y i = j.castSucc := (Finset.mem_filter.mp hi).2
            have hiSc : i ∈ Sc := by
              simp [Sc, hyi, Fin.castSucc_ne_last]
            let r : Fin k' := ⟨((Sc.orderIsoOfFin hSc).symm ⟨i, hiSc⟩).1, by simp⟩
            refine ⟨r, ?_, ?_⟩
            · have hord : Sc.orderEmbOfFin hSc r = i :=
                congrArg Subtype.val ((Sc.orderIsoOfFin hSc).apply_symm_apply ⟨i, hiSc⟩)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sc, hord, hyi,
                Fin.castPred_castSucc]
            · exact congrArg Subtype.val ((Sc.orderIsoOfFin hSc).apply_symm_apply ⟨i, hiSc⟩)))
      (fun y₁ hy₁ y₂ hy₂ heq ↦ by
        have hS_eq := (Prod.mk.inj heq).1
        have hy'_eq := (Prod.mk.inj heq).2
        funext i
        by_cases hi : y₁ i = Fin.last B
        · have himem : i ∈ Finset.univ.filter (fun i : Fin k ↦ y₁ i = Fin.last B) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [hS_eq] at himem
          exact hi.trans (Finset.mem_filter.mp himem).2.symm
        · have hiSc₁ : i ∈ (Finset.univ.filter (fun i : Fin k ↦ y₁ i = Fin.last B))ᶜ := by
            simp [hi]
          have hy1h : msgHistogram y₁ = h := (Finset.mem_filter.mp hy₁).2
          have hy2h : msgHistogram y₂ = h := (Finset.mem_filter.mp hy₂).2
          set Sc₁ := (Finset.univ.filter (fun i : Fin k ↦ y₁ i = Fin.last B))ᶜ
          set Sc₂ := (Finset.univ.filter (fun i : Fin k ↦ y₂ i = Fin.last B))ᶜ
          have hSc₁ : #Sc₁ = k' := by
            rw [Finset.card_compl, Fintype.card_fin, ← msgHistogram_apply, hy1h, hk'_eq]
          have hSc₂ : #Sc₂ = k' := by
            rw [Finset.card_compl, Fintype.card_fin, ← msgHistogram_apply, hy2h, hk'_eq]
          let r : Fin k' := ⟨((Sc₁.orderIsoOfFin hSc₁).symm ⟨i, hiSc₁⟩).1,
            by simp⟩
          have hr1 : Sc₁.orderEmbOfFin hSc₁ r = i :=
            congrArg Subtype.val ((Sc₁.orderIsoOfFin hSc₁).apply_symm_apply ⟨i, hiSc₁⟩)
          have hr2 : Sc₂.orderEmbOfFin hSc₂ r = i := by
            simp only [Sc₂, ← hS_eq]
            exact hr1
          have hval := congrArg Fin.castSucc (congrFun hy'_eq r)
          simp only [Fin.castSucc_castPred] at hval
          rw [hr1, hr2] at hval
          exact hval)
      (fun ⟨S, y'⟩ hp ↦ by
        obtain ⟨hS, hy'⟩ := Finset.mem_product.mp hp
        have hScard : #S = m := (Finset.mem_powersetCard.mp hS).2
        have hy'h : msgHistogram y' = fun j : Fin B ↦ h j.castSucc :=
          (Finset.mem_filter.mp hy').2
        have hSc : #Sᶜ = k' := by
          rw [Finset.card_compl, Fintype.card_fin, hScard, hk'_eq]
        let y : Fin k → Fin (B + 1) := fun i ↦
          if hi : i ∈ Sᶜ then
            (y' ⟨((Sᶜ.orderIsoOfFin hSc).symm ⟨i, hi⟩).1,
              by simp⟩).castSucc
          else Fin.last B
        have hyS : Finset.univ.filter (fun i : Fin k ↦ y i = Fin.last B) = S := by
          ext i
          simp only [y, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ Sᶜ
          · simp only [hi, ↓reduceDIte, Fin.castSucc_ne_last, false_iff]
            exact Finset.mem_compl.mp hi
          · simp only [Finset.mem_compl, not_not] at hi
            simp [hi]
        have hyh : msgHistogram y = h := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · rw [msgHistogram_apply, hyS, hScard]
          · intro j
            rw [msgHistogram_apply, ← congrFun hy'h j, msgHistogram_apply]
            refine Finset.card_bij
              (fun i hi ↦
                have hiSc : i ∈ Sᶜ := by
                  by_contra hnot
                  have hyi : y i = j.castSucc := (Finset.mem_filter.mp hi).2
                  simp only [y, hnot, ↓reduceDIte] at hyi
                  exact Fin.castSucc_ne_last j hyi.symm
                ⟨((Sᶜ.orderIsoOfFin hSc).symm ⟨i, hiSc⟩).1,
                  by simp⟩)
              (fun i hi ↦ by
                have hiSc : i ∈ Sᶜ := by
                  by_contra hnot
                  have hyi : y i = j.castSucc := (Finset.mem_filter.mp hi).2
                  simp only [y, hnot, ↓reduceDIte] at hyi
                  exact Fin.castSucc_ne_last j hyi.symm
                have hyi : y i = j.castSucc := (Finset.mem_filter.mp hi).2
                simp only [y, hiSc, ↓reduceDIte, Fin.castSucc_inj] at hyi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
              (fun i₁ hi₁ i₂ hi₂ heq ↦ by
                have hiSc₁ : i₁ ∈ Sᶜ := by
                  by_contra hnot
                  have hyi : y i₁ = j.castSucc := (Finset.mem_filter.mp hi₁).2
                  simp only [y, hnot, ↓reduceDIte] at hyi
                  exact Fin.castSucc_ne_last j hyi.symm
                have hiSc₂ : i₂ ∈ Sᶜ := by
                  by_contra hnot
                  have hyi : y i₂ = j.castSucc := (Finset.mem_filter.mp hi₂).2
                  simp only [y, hnot, ↓reduceDIte] at hyi
                  exact Fin.castSucc_ne_last j hyi.symm
                have hfin : (Sᶜ.orderIsoOfFin hSc).symm ⟨i₁, hiSc₁⟩ =
                    (Sᶜ.orderIsoOfFin hSc).symm ⟨i₂, hiSc₂⟩ :=
                  Fin.ext (congrArg Fin.val heq)
                have hsub := (Sᶜ.orderIsoOfFin hSc).symm.injective hfin
                exact congrArg Subtype.val hsub)
              (fun r hr ↦ by
                have hr' : y' r = j := (Finset.mem_filter.mp hr).2
                refine ⟨Sᶜ.orderEmbOfFin hSc r, ?_, ?_⟩
                · have hmem := Sᶜ.orderEmbOfFin_mem hSc r
                  have hsymm :
                      ((Sᶜ.orderIsoOfFin hSc).symm ⟨Sᶜ.orderEmbOfFin hSc r, hmem⟩).1 = r.1 :=
                    congrArg Fin.val ((Sᶜ.orderIsoOfFin hSc).symm_apply_eq.mpr rfl)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, hmem, ↓reduceDIte]
                  have hreq : (⟨((Sᶜ.orderIsoOfFin hSc).symm ⟨Sᶜ.orderEmbOfFin hSc r, hmem⟩).1,
                      by simp⟩ : Fin k') = r := Fin.ext hsymm
                  rw [hreq, hr']
                · have hmem := Sᶜ.orderEmbOfFin_mem hSc r
                  have h1 : (Sᶜ.orderIsoOfFin hSc).symm ⟨Sᶜ.orderEmbOfFin hSc r, hmem⟩ =
                      ⟨r.1, by omega⟩ :=
                    (Sᶜ.orderIsoOfFin hSc).symm_apply_eq.mpr rfl
                  ext
                  exact congrArg Fin.val h1)
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyh⟩, Prod.ext hyS ?_⟩
        ext r
        have hmem := Sᶜ.orderEmbOfFin_mem hSc r
        simp only [hyS, y, hmem, ↓reduceDIte, Fin.castPred_castSucc]
        have hsymm :
            ((Sᶜ.orderIsoOfFin hSc).symm ⟨Sᶜ.orderEmbOfFin hSc r, hmem⟩).1 = r.1 :=
          congrArg Fin.val ((Sᶜ.orderIsoOfFin hSc).symm_apply_eq.mpr rfl)
        have hreq : (⟨((Sᶜ.orderIsoOfFin hSc).symm ⟨Sᶜ.orderEmbOfFin hSc r, hmem⟩).1,
            by simp⟩ : Fin k') = r := Fin.ext hsymm
        rw [hreq])

/-- When all $k$ inputs equal `d`, `shuffleMech R (fun _ ↦ d)` reduces to the multinomial
distribution with weights `R d`. -/
lemma shuffleMech_const_eq_multinomialWeightReal {B k : ℕ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (d : X) (h : histogramSet B k) :
    shuffleMech R (fun _ : Fin k ↦ d) h =
      TauCeti.Probability.multinomialWeightReal
        (fun j : Fin B ↦ (⟨R d j, hR.nonneg d j⟩ : NNReal)) h.1 := by
  have hmw := TauCeti.Probability.multinomialWeightReal_def
    (fun j : Fin B ↦ (⟨R d j, hR.nonneg d j⟩ : NNReal)) h.1
  classical
  rw [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, hmw]
  have hprod_eq :
      ∀ y ∈ Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram y = h.1),
        ∏ i : Fin k, R d (y i) = ∏ j : Fin B, R d j ^ h.1 j := by
    intro y hy
    have hyh : msgHistogram y = h.1 := (Finset.mem_filter.mp hy).2
    have hfib :
        ∏ i : Fin k, R d (y i) =
          ∏ j : Fin B, ∏ _i ∈ Finset.univ.filter (fun i : Fin k ↦ y i = j), R d j := by
      have hcongr :
          ∏ j : Fin B, ∏ _i ∈ Finset.univ.filter (fun i : Fin k ↦ y i = j), R d j =
            ∏ j : Fin B, ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ y i = j), R d (y i) :=
        Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, ← Finset.prod_biUnion]
      · refine Finset.prod_congr ?_ fun i _ ↦ rfl
        ext i
        simp
      · intro j₁ _ j₂ _ hj
        refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hj ?_
        rw [← (Finset.mem_filter.mp hi₁).2, ← (Finset.mem_filter.mp hi₂).2]
    rw [hfib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_const, ← msgHistogram_apply, hyh]
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_msgHistogram_eq_multinomial B k h.1 (mem_histogramSet_iff.mp h.2)

/-- The $(n, k)$ subsampled shuffle mechanism $\mathcal{M}(\mathcal{D})$: uniformly samples a
$k$-element subset $S \subseteq \mathrm{Fin}\,n$ without replacement and applies `shuffleMech R` to
the restricted dataset $i \mapsto \mathcal{D}(S_i)$. -/
noncomputable def subsampledShuffleMech (n k : ℕ) {B : ℕ} (R : X → Fin B → ℝ)
    (D : Fin n → X) (h : histogramSet B k) : ℝ :=
  ((n.choose k : ℝ)⁻¹) *
    ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
      shuffleMech R
        (fun i : Fin k ↦ D (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h

/-- Unfolding formula for `subsampledShuffleMech`. -/
lemma subsampledShuffleMech_def (n k : ℕ) {B : ℕ} (R : X → Fin B → ℝ) (D : Fin n → X)
    (h : histogramSet B k) :
    subsampledShuffleMech n k R D h =
      ((n.choose k : ℝ)⁻¹) *
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          shuffleMech R
            (fun i : Fin k ↦ D (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h :=
  rfl

/-- `subsampledShuffleMech n k R` is a discrete Markov kernel into `histogramSet B k` whenever
`k ≤ n` and `R` is a discrete Markov kernel. -/
lemma isDiscreteMarkovKernel_subsampledShuffleMech {n k B : ℕ} (hk : k ≤ n) {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) :
    IsDiscreteMarkovKernel (subsampledShuffleMech n k R) := by
  have hchoose : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun D h ↦ ?_, fun D ↦ ?_⟩
  · rw [subsampledShuffleMech_def]
    exact mul_nonneg (inv_nonneg.mpr hchoose.le)
      (Finset.sum_nonneg fun S _ ↦ (isDiscreteMarkovKernel_shuffleMech hR).nonneg _ h)
  · simp_rw [subsampledShuffleMech_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 :
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          ∑ h : histogramSet B k,
            shuffleMech R
              (fun i : Fin k ↦ D (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h =
          (n.choose k : ℝ) := by
      simp_rw [(isDiscreteMarkovKernel_shuffleMech hR).sum_eq_one]
      simp [Finset.card_powersetCard]
    rw [hsum1, inv_mul_cancel₀ hchoose.ne']

/-- Non-vacuity witness on nontrivial carriers: for `ε₀ > 0` and `k ≥ 1`, binary randomized
response `bernoulliRandomizedResponse` induces an `ε₀`-LDP discrete Markov kernel on `Fin 2`,
and its $k$-client shuffle mechanism is a nontrivial discrete Markov kernel on
`histogramSet 2 k`. -/
lemma exists_nontrivial_ldp_and_shuffleMech {ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ) :
    ∃ (R : Fin 2 → Fin 2 → ℝ),
      IsDiscreteMarkovKernel R ∧
      isLocalDP R ε₀ ∧
      R 0 ≠ R 1 ∧
      IsDiscreteMarkovKernel (shuffleMech (k := k) R) := by
  let R : Fin 2 → Fin 2 → ℝ := fun x y ↦
    bernoulliRandomizedResponse (n := 1) (0 : Fin 2) ε₀ (fun _ ↦ x) (y == 0)
  have hK_ber := isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := 1) (0 : Fin 2) ε₀
  have hPure_ber := isPureDP_bernoulliRandomizedResponse (n := 1) (0 : Fin 2) hε₀.le
  have hR_kernel : IsDiscreteMarkovKernel R := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ hK_ber.nonneg (fun _ ↦ x) (y == 0), fun x ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simpa [R, Fintype.sum_bool] using hK_ber.sum_eq_one (fun _ ↦ x)
  have hR_ldp : isLocalDP R ε₀ := by
    rw [isLocalDP_iff_pointwise]
    intro d d' y
    by_cases hdd' : d = d'
    · subst hdd'
      exact le_mul_of_one_le_left (hR_kernel.nonneg d y) (Real.one_le_exp hε₀.le)
    · have hadj : AdjacentDatasets (fun _ : Fin 1 ↦ d) (fun _ : Fin 1 ↦ d') := by
        rw [adjacentDatasets_iff]
        exact ⟨0, fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
      have hset := isApproxDP_iff.mp (isPureDP_iff.mp hPure_ber) hadj {y == 0}
      simpa [R] using hset
  have hR_ne : R 0 ≠ R 1 := by
    intro heq
    have h0 := congrFun heq 0
    simp only [R, beq_self_eq_true, bernoulliRandomizedResponse_const_true] at h0
    rw [bernoulliRandomizedResponse_of_not_iff ε₀ (by decide)] at h0
    have hden : 0 < 1 + Real.exp ε₀ := by linarith [Real.exp_pos ε₀]
    have hexp : Real.exp ε₀ = 1 := by
      have := (div_left_inj₀ hden.ne').mp h0
      linarith
    exact (Real.one_lt_exp_iff.mpr hε₀).ne' hexp
  exact ⟨R, hR_kernel, hR_ldp, hR_ne, isDiscreteMarkovKernel_shuffleMech hR_kernel⟩

end ShuffleMechanisms

end Papers.arxiv_2107_08763
