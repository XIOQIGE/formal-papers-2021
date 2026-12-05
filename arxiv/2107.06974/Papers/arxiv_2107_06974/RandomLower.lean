module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej
   Rucinski, "Multiple twins in permutations", arXiv:2107.06974,
   https://arxiv.org/abs/2107.06974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Concentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_06974.RandomLowerGraph

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Random Lower Bound for Multiple Twins in Permutations

Formalizes the probabilistic estimates and Azuma concentration argument of Section 3.2 of Dudek,
Grytczuk, and Ruciński, *Multiple twins in permutations* (`arXiv:2107.06974`), establishing the
asymptotically almost sure lower bound in Theorem 1.2 (``): for every $r \ge 2$, a
uniformly random permutation $\Pi_n$ of $[n]$ a.a.s. satisfies $t^{(r)}(\Pi_n) =
\Omega(n^{r/(2r-1)})$.

1. **Finite-population probability estimates**: lower bound on $\mathbb{P}(X_{ij} = r)$
   (`prob_blockCount_eq_ge_real`), upper bound on `leftDeg` (`leftDeg_le_div`), union-bound tail
   estimate on $k \cdot \mathbb{P}(\deg_L(i) = k)$ (`mul_prob_leftDeg_eq_le`), and inversion
   symmetry for `rightBadSum` (`integral_rightBadSum_eq_leftBadSum`).
2. **Expectation and concentration**: setting $a = \lfloor r!^{1/(2r-1)} n^{(r-1)/(2r-1)}
   \rfloor$ and $q = \lfloor n / a \rfloor$ (with no divisibility assumption), proves
   $\mathbb{E}[\nu(B)] \ge q / 32$ (`eventually_integral_bipMatchingNum_ge`) and applies
   `thm_azuma_of_isTranspositionLipschitz` at $\eta = n^{2r/(4r-1)}$ to conclude
   `aas_twinLength_lower`.

## Main declarations

- `Papers.arxiv_2107_06974.card_blockCount_eq_ge`,
  `Papers.arxiv_2107_06974.prob_blockCount_eq_ge_real`,
  `Papers.arxiv_2107_06974.leftDeg_le_div`,
  `Papers.arxiv_2107_06974.card_leftDeg_ge_le`,
  `Papers.arxiv_2107_06974.mul_prob_leftDeg_eq_le`,
  `Papers.arxiv_2107_06974.integral_rightBadSum_eq_leftBadSum`.
- `Papers.arxiv_2107_06974.blockSize`, `Papers.arxiv_2107_06974.numBlocks`,
  `Papers.arxiv_2107_06974.eventually_integral_bipMatchingNum_ge`,
  `Papers.arxiv_2107_06974.aas_twinLength_lower`.

## Source correspondence

Source file: `main.tex` (Section 3.2, lines 462–549, and lower
bound of Theorem ``), building on `Papers.arxiv_2107_06974.RandomLowerGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Nat Topology

namespace Papers.arxiv_2107_06974

private lemma blockFin_notMem_of_ne {n a i j : ℕ} (hij : i ≠ j) {x : Fin n}
    (hxi : x ∈ blockFin n a i) (hxj : x ∈ blockFin n a j) : False :=
  Finset.disjoint_left.mp (blockFin_disjoint hij) hxi hxj

section ProbabilityEstimates

/-- Lower bound on the number of permutations `σ` of `Fin n` having exactly `r` elements of block
`i` mapped into block `j` (assuming `q * a ≤ n`). -/
theorem card_blockCount_eq_ge {n a q r : ℕ} (hqa : q * a ≤ n) (i j : Fin q) :
    a.choose r * a.descFactorial r * (n - a).descFactorial (a - r) * (n - a).factorial ≤
      #{σ : Equiv.Perm (Fin n) | blockCount a σ i.val j.val = r} := by
  classical
  let A := blockFin n a i.val; let B := blockFin n a j.val
  have hA_card : A.card = a := card_blockFin (le_trans (Nat.mul_le_mul_right a i.isLt) hqa)
  have hB_card : B.card = a := card_blockFin (le_trans (Nat.mul_le_mul_right a j.isLt) hqa)
  let G := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ blockCount a σ i.val j.val = r
  let G_S : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun S ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ A.filter (fun x ↦ σ x ∈ B) = S
  have hG_sub : ∀ S ∈ A.powersetCard r, G_S S ⊆ G := fun S hS σ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [blockCount_def]; change (A.filter (fun x ↦ σ x ∈ B)).card = r
      rw [(Finset.mem_filter.mp hσ).2, (Finset.mem_powersetCard.mp hS).2]⟩
  have hG_disj : Set.Pairwise (A.powersetCard r : Set (Finset (Fin n)))
      (fun S₁ S₂ ↦ Disjoint (G_S S₁) (G_S S₂)) := fun S₁ _ S₂ _ hne ↦
    Finset.disjoint_left.mpr fun σ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hGS_ge : ∀ S ∈ A.powersetCard r,
      a.descFactorial r * (n - a).descFactorial (a - r) * (n - a).factorial ≤ #(G_S S) := by
    intro S hS; rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
    let f : ((↥S ↪ ↥B) × (↥(A \ S) ↪ ↥Bᶜ)) → Fin n → Fin n := fun p x ↦
      if hx : x ∈ S then (p.1 ⟨x, hx⟩).1 else if hx' : x ∈ A \ S then (p.2 ⟨x, hx'⟩).1 else x
    let F : ((↥S ↪ ↥B) × (↥(A \ S) ↪ ↥Bᶜ)) → Finset (Equiv.Perm (Fin n)) := fun p ↦
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ x ∈ A, σ x = f p x
    have hf_inj : ∀ p, Set.InjOn (f p) (A : Set (Fin n)) := fun p x hx y hy hxy ↦ by
      dsimp only [f] at hxy; by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · simp only [hxS, hyS, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (p.1.injective (Subtype.ext hxy))
      · have hyAS : y ∈ A \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
        simp only [hxS, hyS, hyAS, ↓reduceDIte] at hxy
        exact absurd (hxy ▸ (p.1 ⟨x, hxS⟩).2) (Finset.mem_compl.mp (p.2 ⟨y, hyAS⟩).2)
      · have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        simp only [hxS, hyS, hxAS, ↓reduceDIte] at hxy
        exact absurd (hxy.symm ▸ (p.1 ⟨y, hyS⟩).2) (Finset.mem_compl.mp (p.2 ⟨x, hxAS⟩).2)
      · have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        have hyAS : y ∈ A \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
        simp only [hxS, hyS, hxAS, hyAS, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (p.2.injective (Subtype.ext hxy))
    have hF_sub : ∀ p, F p ⊆ G_S S := fun p σ hσ ↦ by
      have hagree := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; ext x; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hxA, hxB⟩ ↦ by_contra fun hxS ↦ ?_, fun hxS ↦ ?_⟩
      · have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hxA, hxS⟩
        have heq := hagree x hxA; dsimp only [f] at heq; simp only [hxS, hxAS, ↓reduceDIte] at heq
        exact (Finset.mem_compl.mp (p.2 ⟨x, hxAS⟩).2) (heq ▸ hxB)
      · have heq := hagree x (hSA hxS); dsimp only [f] at heq
        simp only [hxS, ↓reduceDIte] at heq; exact ⟨hSA hxS, heq ▸ (p.1 ⟨x, hxS⟩).2⟩
    have hF_disj : Set.Pairwise (Finset.univ : Finset ((↥S ↪ ↥B) × (↥(A \ S) ↪ ↥Bᶜ)))
        (fun p₁ p₂ ↦ Disjoint (F p₁) (F p₂)) := fun p₁ _ p₂ _ hne ↦ by
      dsimp only; rw [Finset.disjoint_left]; intro σ h₁ h₂
      have hg₁ := (Finset.mem_filter.mp h₁).2; have hg₂ := (Finset.mem_filter.mp h₂).2
      apply hne; refine Prod.ext (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_)
        (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_)
      · have hxy := (hg₁ x.1 (hSA x.2)).symm.trans (hg₂ x.1 (hSA x.2))
        dsimp only [f] at hxy; simp only [x.2, ↓reduceDIte] at hxy; exact hxy
      · have hxA := (Finset.mem_sdiff.mp x.2).1; have hxS := (Finset.mem_sdiff.mp x.2).2
        have hxy := (hg₁ x.1 hxA).symm.trans (hg₂ x.1 hxA)
        dsimp only [f] at hxy; simp only [hxS, x.2, ↓reduceDIte] at hxy; exact hxy
    have hF_card : ∀ p, (F p).card = (n - a).factorial := fun p ↦ by
      have hc := Equiv.Perm.card_filter_eqOn_finset A (f p) (hf_inj p)
      rw [Fintype.card_fin, hA_card] at hc
      change #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ x ∈ A, σ x = f p x)) = _
      convert hc
    have hbi : #(Finset.univ.biUnion F) ≤ #(G_S S) :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ ↦ hF_sub p)
    rw [Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne ↦ hF_disj hp₁ hp₂ hne)] at hbi
    have hsum_eq : ∑ p : (↥S ↪ ↥B) × (↥(A \ S) ↪ ↥Bᶜ), (F p).card =
        a.descFactorial r * (n - a).descFactorial (a - r) * (n - a).factorial := by
      simp_rw [hF_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
        Fintype.card_embedding_eq, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        Finset.card_sdiff_of_subset hSA, hA_card, hB_card, hScard]
    exact hsum_eq ▸ hbi
  have hbiG := Finset.card_le_card (Finset.biUnion_subset.mpr hG_sub)
  rw [Finset.card_biUnion (fun S₁ h₁ S₂ h₂ hne ↦ hG_disj h₁ h₂ hne)] at hbiG
  calc a.choose r * a.descFactorial r * (n - a).descFactorial (a - r) * (n - a).factorial
      = ∑ _S ∈ A.powersetCard r,
          (a.descFactorial r * (n - a).descFactorial (a - r) * (n - a).factorial) := by
        rw [Finset.sum_const, Finset.card_powersetCard, hA_card, smul_eq_mul]; ring
    _ ≤ ∑ S ∈ A.powersetCard r, #(G_S S) := Finset.sum_le_sum hGS_ge
    _ ≤ #G := hbiG

/-- Explicit lower bound on the probability $\mathbb{P}(X_{ij} = r)$ under the uniform measure on
`Equiv.Perm (Fin n)` for `1 ≤ r ≤ a`, `q * a ≤ n`, and `2 * a ≤ n`. -/
theorem prob_blockCount_eq_ge_real {n a q r : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hr : 1 ≤ r) (hqa : q * a ≤ n) (hra : r ≤ a) (h2a : 2 * a ≤ n) (i j : Fin q) :
    (((a : ℝ) - r) ^ (2 * r) / ((r.factorial : ℝ) * (n : ℝ) ^ r)) *
        (1 - 2 * (a : ℝ) / (n : ℝ)) ^ (a - r) ≤
      (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | blockCount a σ i.val j.val = r} := by
  have hn_pos : 0 < n := by omega
  have han_le : a ≤ n := by omega
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin]
  have hfac_n_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcard_real : ((a.choose r * a.descFactorial r * (n - a).descFactorial (a - r) *
        (n - a).factorial : ℕ) : ℝ) / (n.factorial : ℝ) ≤
      (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ blockCount a σ i.val j.val = r) : ℝ) /
        (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_blockCount_eq_ge hqa i j) hfac_n_pos.le
  refine le_trans ?_ hcard_real
  have hndesc_pos : (0 : ℝ) < (n.descFactorial a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    fun h ↦ by have := Nat.descFactorial_eq_zero_iff_lt.mp h; omega)
  have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have heq_prob : ((a.descFactorial r : ℝ) ^ 2 * ((n - a).descFactorial (a - r) : ℝ)) /
        ((r.factorial : ℝ) * (n.descFactorial a : ℝ)) =
      ((a.choose r * a.descFactorial r * (n - a).descFactorial (a - r) *
        (n - a).factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
    rw [div_eq_div_iff (by positivity) hfac_n_pos.ne']
    have hnat_id : r.factorial * (a.choose r * a.descFactorial r * (n - a).descFactorial (a - r) *
          (n - a).factorial) * n.descFactorial a =
        (a.descFactorial r) ^ 2 * (n - a).descFactorial (a - r) * n.factorial := by
      have hch := (Nat.descFactorial_eq_factorial_mul_choose a r).symm
      have hfn := Nat.factorial_mul_descFactorial han_le
      calc _ = (r.factorial * a.choose r) * a.descFactorial r * (n - a).descFactorial (a - r) *
                ((n - a).factorial * n.descFactorial a) := by ring
        _ = _ := by rw [hch, hfn]; ring
    have hcast : ((r.factorial * (a.choose r * a.descFactorial r * (n - a).descFactorial (a - r) *
          (n - a).factorial) * n.descFactorial a : ℕ) : ℝ) =
        (((a.descFactorial r) ^ 2 * (n - a).descFactorial (a - r) * n.factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat_id
    push_cast at hcast ⊢; linarith
  rw [← heq_prob]
  have ha_sub_r : ((a : ℝ) - r) ^ r ≤ (a.descFactorial r : ℝ) := by
    have hreal : (((a - r) ^ r : ℕ) : ℝ) ≤ (a.descFactorial r : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega : a - r ≤ a + 1 - r) r).trans
        (Nat.pow_sub_le_descFactorial a r)
    simpa [Nat.cast_sub hra] using hreal
  have hn_sub_2a : ((n : ℝ) - 2 * (a : ℝ)) ^ (a - r) ≤ ((n - a).descFactorial (a - r) : ℝ) := by
    have hreal : (((n - 2 * a) ^ (a - r) : ℕ) : ℝ) ≤ ((n - a).descFactorial (a - r) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega : n - 2 * a ≤ n - a + 1 - (a - r))
        (a - r)).trans (Nat.pow_sub_le_descFactorial (n - a) (a - r))
    simpa [show ((n - 2 * a : ℕ) : ℝ) = (n : ℝ) - 2 * (a : ℝ) by
      rw [Nat.cast_sub h2a]; push_cast; ring] using hreal
  have hndesc_le : (n.descFactorial a : ℝ) ≤ (n : ℝ) ^ a := by
    exact_mod_cast Nat.descFactorial_le_pow n a
  have ha_r_nonneg : (0 : ℝ) ≤ (a : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hra)
  have hn_2a_nonneg : (0 : ℝ) ≤ (n : ℝ) - 2 * (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast h2a)
  have hsq : ((a : ℝ) - r) ^ (2 * r) ≤ (a.descFactorial r : ℝ) ^ 2 := by
    rw [mul_comm 2 r, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg ha_r_nonneg r) ha_sub_r 2
  have hnum_le : ((a : ℝ) - r) ^ (2 * r) * ((n : ℝ) - 2 * (a : ℝ)) ^ (a - r) ≤
      (a.descFactorial r : ℝ) ^ 2 * ((n - a).descFactorial (a - r) : ℝ) :=
    mul_le_mul hsq hn_sub_2a (by positivity) (by positivity)
  have hpow_n : (n : ℝ) ^ r * (n : ℝ) ^ (a - r) = (n : ℝ) ^ a := by
    rw [← pow_add, Nat.add_sub_of_le hra]
  have hrewrite : (((a : ℝ) - r) ^ (2 * r) / ((r.factorial : ℝ) * (n : ℝ) ^ r)) *
        (1 - 2 * (a : ℝ) / (n : ℝ)) ^ (a - r) =
      (((a : ℝ) - r) ^ (2 * r) * ((n : ℝ) - 2 * (a : ℝ)) ^ (a - r)) /
        ((r.factorial : ℝ) * (n : ℝ) ^ a) := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
    rw [show 1 - 2 * (a : ℝ) / (n : ℝ) = ((n : ℝ) - 2 * (a : ℝ)) / (n : ℝ) by field_simp [hn_ne],
      div_pow, ← hpow_n]; ring
  rw [hrewrite]; gcongr

private lemma leftDeg_eq_card_filter_snd {n a q r : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin q) :
    (Finset.univ.filter fun j : Fin q ↦ (i, j) ∈ bipEdges a q r σ).card =
      leftDeg (bipEdges a q r σ) i := by
  rw [leftDeg_def]
  refine Finset.card_bij (fun j _ ↦ (i, j))
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg Prod.snd h) ?_
  intro e he; rcases Finset.mem_filter.mp he with ⟨heE, rfl⟩
  exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heE⟩, Prod.ext rfl rfl⟩

/-- Every left vertex `i` in `bipEdges a q r σ` has degree at most `a / r` (when `0 < r` and
`q * a ≤ n`). -/
theorem leftDeg_le_div {n a q r : ℕ} (hr : 0 < r) (hqa : q * a ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin q) :
    leftDeg (bipEdges a q r σ) i ≤ a / r := by
  classical
  let J := Finset.univ.filter fun j : Fin q ↦ (i, j) ∈ bipEdges a q r σ
  let S : Fin q → Finset (Fin n) := fun j ↦
    (blockFin n a i.val).filter fun x ↦ σ x ∈ blockFin n a j.val
  have hS_disj : Set.Pairwise (J : Set (Fin q)) (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) := by
    intro j₁ _ j₂ _ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact blockFin_notMem_of_ne (Fin.val_ne_of_ne hne)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hsum_le : J.card * r ≤ a := by
    calc J.card * r = ∑ _j ∈ J, r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, (S j).card := Finset.sum_le_sum fun j hj ↦ by
          have he := (Finset.mem_filter.mp hj).2; rwa [mem_bipEdges, blockCount_def] at he
      _ = (J.biUnion S).card := (Finset.card_biUnion hS_disj).symm
      _ ≤ (blockFin n a i.val).card := Finset.card_le_card
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
      _ = a := card_blockFin (le_trans (Nat.mul_le_mul_right a i.isLt) hqa)
  rw [← leftDeg_eq_card_filter_snd σ i]
  exact (Nat.le_div_iff_mul_le hr).mpr hsum_le

/-- Combinatorial upper bound on the number of permutations `σ` of `Fin n` for which left vertex
`i` has degree at least `k` in `bipEdges a q r σ` (assuming `q * a ≤ n`). -/
theorem card_leftDeg_ge_le {n a q r k : ℕ} (hqa : q * a ≤ n) (i : Fin q) :
    #{σ : Equiv.Perm (Fin n) | k ≤ leftDeg (bipEdges a q r σ) i} ≤
      q.choose k * a.choose (r * k) * (a.choose r) ^ k * (r * k).factorial *
        (n - r * k).factorial := by
  classical
  let A := blockFin n a i.val
  have hA_card : A.card = a := card_blockFin (le_trans (Nat.mul_le_mul_right a i.isLt) hqa)
  let E_J : Finset (Fin q) → Finset (Equiv.Perm (Fin n)) := fun J ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ j ∈ J, r ≤ blockCount a σ i.val j.val
  have hcov_J :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ k ≤ leftDeg (bipEdges a q r σ) i) ⊆
        ((Finset.univ : Finset (Fin q)).powersetCard k).biUnion E_J := by
    intro σ hσ
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq
      ((leftDeg_eq_card_filter_snd σ i).symm ▸ (Finset.mem_filter.mp hσ).2)
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩⟩
    have hjN := (Finset.mem_filter.mp (hJ_sub hj)).2; rwa [mem_bipEdges] at hjN
  have hEJ_bound : ∀ J ∈ (Finset.univ : Finset (Fin q)).powersetCard k,
      #(E_J J) ≤ a.choose (r * k) * (a.choose r) ^ k * (r * k).factorial *
        (n - r * k).factorial := by
    intro J hJ; have hJ_card : J.card = k := (Finset.mem_powersetCard.mp hJ).2
    let jEmb : Fin k ↪o Fin q := J.orderEmbOfFin hJ_card
    let E_JS : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun S ↦
      (E_J J).filter fun σ ↦ ∀ u : Fin k, r ≤ #(S.filter fun x ↦ σ x ∈ blockFin n a (jEmb u).val)
    have hcov_S : E_J J ⊆ (A.powersetCard (r * k)).biUnion E_JS := by
      intro σ hσ
      have hpick : ∀ u : Fin k, ∃ S_u : Finset (Fin n),
          S_u ⊆ A.filter (fun x ↦ σ x ∈ blockFin n a (jEmb u).val) ∧ S_u.card = r := fun u ↦ by
        have hcnt := (Finset.mem_filter.mp hσ).2 (jEmb u) (J.orderEmbOfFin_mem hJ_card u)
        rw [blockCount_def] at hcnt; exact Finset.exists_subset_card_eq hcnt
      let S_u : Fin k → Finset (Fin n) := fun u ↦ Classical.choose (hpick u)
      have hSu_sub : ∀ u, S_u u ⊆ A.filter (fun x ↦ σ x ∈ blockFin n a (jEmb u).val) :=
        fun u ↦ (Classical.choose_spec (hpick u)).1
      have hSu_card : ∀ u, (S_u u).card = r := fun u ↦ (Classical.choose_spec (hpick u)).2
      let S := (Finset.univ : Finset (Fin k)).biUnion S_u
      have hSu_disj : Set.Pairwise (Finset.univ : Finset (Fin k))
          (fun u₁ u₂ ↦ Disjoint (S_u u₁) (S_u u₂)) := fun u₁ _ u₂ _ hne ↦ by
        dsimp only; rw [Finset.disjoint_left]; intro x hx₁ hx₂
        exact blockFin_notMem_of_ne (Fin.val_ne_of_ne (jEmb.injective.ne hne))
          (Finset.mem_filter.mp (hSu_sub u₁ hx₁)).2 (Finset.mem_filter.mp (hSu_sub u₂ hx₂)).2
      have hS_card : S.card = r * k := by
        rw [Finset.card_biUnion (fun u₁ h₁ u₂ h₂ hne ↦ hSu_disj h₁ h₂ hne)]
        simp [hSu_card, Finset.sum_const, smul_eq_mul, mul_comm]
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.biUnion_subset.mpr
        fun u _ ↦ (hSu_sub u).trans (Finset.filter_subset _ _), hS_card⟩,
        Finset.mem_filter.mpr ⟨hσ, fun u ↦ ?_⟩⟩
      rw [← hSu_card u]; exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hx⟩, (Finset.mem_filter.mp (hSu_sub u hx)).2⟩
    have hEJS_bound : ∀ S ∈ A.powersetCard (r * k),
        #(E_JS S) ≤ (a.choose r) ^ k * (r * k).factorial * (n - r * k).factorial := by
      intro S hS; have hS_card : S.card = r * k := (Finset.mem_powersetCard.mp hS).2
      let sIso : Fin (r * k) ≃o ↥S := S.orderIsoOfFin hS_card
      let TType := (u : Fin k) → ((blockFin n a (jEmb u).val).powersetCard r)
      let U : TType → Finset (Fin n) := fun T ↦
        (Finset.univ : Finset (Fin k)).biUnion (fun u ↦ (T u).1)
      have hU_disj : ∀ T : TType, Set.Pairwise (Finset.univ : Finset (Fin k))
          (fun u₁ u₂ ↦ Disjoint (T u₁).1 (T u₂).1) := fun T u₁ _ u₂ _ hne ↦ by
        dsimp only; rw [Finset.disjoint_left]; intro x hx₁ hx₂
        exact blockFin_notMem_of_ne (Fin.val_ne_of_ne (jEmb.injective.ne hne))
          ((Finset.mem_powersetCard.mp (T u₁).2).1 hx₁)
          ((Finset.mem_powersetCard.mp (T u₂).2).1 hx₂)
      have hU_card : ∀ T : TType, (U T).card = r * k := fun T ↦ by
        dsimp only [U]; rw [Finset.card_biUnion (fun u₁ h₁ u₂ h₂ hne ↦ hU_disj T h₁ h₂ hne)]
        have hTu : ∀ u : Fin k, ((T u).1).card = r :=
          fun u ↦ (Finset.mem_powersetCard.mp (T u).2).2
        simp [hTu, Finset.sum_const, smul_eq_mul, mul_comm]
      let f : TType → Equiv.Perm (Fin (r * k)) → Fin n → Fin n := fun T τ x ↦
        if hx : x ∈ S then (((U T).orderIsoOfFin (hU_card T)) (τ (sIso.symm ⟨x, hx⟩))).1 else x
      let F : TType → Equiv.Perm (Fin (r * k)) → Finset (Equiv.Perm (Fin n)) := fun T τ ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ x ∈ S, σ x = f T τ x
      have hf_inj : ∀ T τ, Set.InjOn (f T τ) (S : Set (Fin n)) := fun T τ x hx y hy hxy ↦ by
        have hx' : x ∈ S := Finset.mem_coe.mp hx; have hy' : y ∈ S := Finset.mem_coe.mp hy
        dsimp only [f] at hxy; simp only [hx', hy', ↓reduceDIte] at hxy
        exact congrArg Subtype.val (sIso.symm.injective (τ.injective
          (((U T).orderIsoOfFin (hU_card T)).injective (Subtype.ext hxy))))
      have hF_card : ∀ T τ, (F T τ).card = (n - r * k).factorial := fun T τ ↦ by
        have hc := Equiv.Perm.card_filter_eqOn_finset S (f T τ) (hf_inj T τ)
        rw [Fintype.card_fin, hS_card] at hc
        change #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ x ∈ S, σ x = f T τ x)) = _
        convert hc
      have hcov_T : E_JS S ⊆ (Finset.univ : Finset TType).biUnion
          (fun T ↦ (Finset.univ : Finset (Equiv.Perm (Fin (r * k)))).biUnion (F T)) := by
        intro σ hσ; have hW_ge := (Finset.mem_filter.mp hσ).2
        let W : Fin k → Finset (Fin n) := fun u ↦ S.filter fun x ↦ σ x ∈ blockFin n a (jEmb u).val
        have hW_disj : Set.Pairwise (Finset.univ : Finset (Fin k))
            (fun u₁ u₂ ↦ Disjoint (W u₁) (W u₂)) := fun u₁ _ u₂ _ hne ↦
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
            blockFin_notMem_of_ne (Fin.val_ne_of_ne (jEmb.injective.ne hne))
              (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
        have hW_sub : Finset.univ.biUnion W ⊆ S :=
          Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
        have hsum_eq : ∑ u : Fin k, (W u).card = ∑ _u : Fin k, r := le_antisymm (by
          calc _ = (Finset.univ.biUnion W).card := (Finset.card_biUnion hW_disj).symm
            _ ≤ S.card := Finset.card_le_card hW_sub
            _ = ∑ _u : Fin k, r := by rw [hS_card, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_comm]) (Finset.sum_le_sum fun u _ ↦ hW_ge u)
        have hW_card : ∀ u : Fin k, (W u).card = r := fun u ↦
          ((Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hW_ge v)).mp hsum_eq.symm u
            (Finset.mem_univ u)).symm
        have hW_eq_S : Finset.univ.biUnion W = S := Finset.eq_of_subset_of_card_le hW_sub (by
          rw [Finset.card_biUnion hW_disj, hS_card]
          simp [hW_card, Finset.sum_const, smul_eq_mul, mul_comm])
        let T : TType := fun u ↦ ⟨(W u).image σ, Finset.mem_powersetCard.mpr ⟨fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_filter.mp hx).2,
          by rw [Finset.card_image_of_injOn σ.injective.injOn, hW_card u]⟩⟩
        have hUT_eq : U T = S.image σ := by
          ext y; simp only [U, T, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
          exact ⟨fun ⟨u, x, hx, h⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).1, h⟩,
            fun ⟨x, hxS, h⟩ ↦ let ⟨u, _, hxW⟩ := Finset.mem_biUnion.mp (hW_eq_S.symm ▸ hxS)
              ⟨u, x, hxW, h⟩⟩
        let uIso := (U T).orderIsoOfFin (hU_card T)
        let τ : Equiv.Perm (Fin (r * k)) :=
          { toFun := fun t ↦ uIso.symm ⟨σ (sIso t).1, hUT_eq ▸ Finset.mem_image_of_mem σ (sIso t).2⟩
            invFun := fun t ↦ sIso.symm ⟨σ.symm (uIso t).1, by
              have hmem : (uIso t).1 ∈ S.image σ := by rw [← hUT_eq]; exact (uIso t).2
              obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hmem; simpa [← hx] using hxS⟩
            left_inv := fun t ↦ by simp only [OrderIso.apply_symm_apply, Equiv.symm_apply_apply,
              Subtype.coe_eta, OrderIso.symm_apply_apply]
            right_inv := fun t ↦ by simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply,
              Subtype.coe_eta, OrderIso.symm_apply_apply] }
        refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_univ T, Finset.mem_biUnion.mpr
          ⟨τ, Finset.mem_univ τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxS ↦ ?_⟩⟩⟩
        dsimp only [f]; simp only [hxS, ↓reduceDIte]
        have hτ : τ (sIso.symm ⟨x, hxS⟩) =
            uIso.symm ⟨σ x, hUT_eq ▸ Finset.mem_image_of_mem σ hxS⟩ := by
          ext1; dsimp only [τ, Equiv.coe_fn_mk]; congr 1; ext1; simp
        change σ x = (uIso (τ (sIso.symm ⟨x, hxS⟩))).1; rw [hτ, uIso.apply_symm_apply]
      have hcard_T : (Finset.univ : Finset TType).card = (a.choose r) ^ k := by
        rw [Finset.card_univ, Fintype.card_pi]
        calc ∏ u : Fin k, Fintype.card {x // x ∈ (blockFin n a (jEmb u).val).powersetCard r}
            = ∏ _u : Fin k, a.choose r := Finset.prod_congr rfl fun u _ ↦ by
                rw [Fintype.card_coe, Finset.card_powersetCard,
                  card_blockFin (le_trans (Nat.mul_le_mul_right a (jEmb u).isLt) hqa)]
          _ = (a.choose r) ^ k := by simp
      calc #(E_JS S) ≤ ∑ T ∈ (Finset.univ : Finset TType),
            ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (r * k)))), #(F T τ) :=
          (Finset.card_le_card hcov_T).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        _ = (a.choose r) ^ k * (r * k).factorial * (n - r * k).factorial := by
          simp_rw [hF_card, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, smul_eq_mul, ← Finset.card_univ (α := TType), hcard_T]; ring
    calc #(E_J J) ≤ ∑ S ∈ A.powersetCard (r * k), #(E_JS S) :=
          (Finset.card_le_card hcov_S).trans Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ A.powersetCard (r * k),
            ((a.choose r) ^ k * (r * k).factorial * (n - r * k).factorial) :=
          Finset.sum_le_sum hEJS_bound
      _ = a.choose (r * k) * (a.choose r) ^ k * (r * k).factorial * (n - r * k).factorial := by
          rw [Finset.sum_const, Finset.card_powersetCard, hA_card, smul_eq_mul]; ring
  calc #{σ : Equiv.Perm (Fin n) | k ≤ leftDeg (bipEdges a q r σ) i}
      ≤ ∑ J ∈ (Finset.univ : Finset (Fin q)).powersetCard k, #(E_J J) :=
        (Finset.card_le_card hcov_J).trans Finset.card_biUnion_le
    _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin q)).powersetCard k,
          (a.choose (r * k) * (a.choose r) ^ k * (r * k).factorial * (n - r * k).factorial) :=
        Finset.sum_le_sum hEJ_bound
    _ = q.choose k * a.choose (r * k) * (a.choose r) ^ k * (r * k).factorial *
          (n - r * k).factorial := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; ring

private lemma factorial_pred_ge_720_mul_two_pow {k : ℕ} (hk : 7 ≤ k) :
    720 * 2 ^ (k - 7) ≤ (k - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  rw [show 7 + m - 7 = m by omega, show 7 + m - 1 = m + 6 by omega]
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 6 = (m + 6) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc 720 * (2 ^ m * 2) = 2 * (720 * 2 ^ m) := by ring
      _ ≤ (m + 6 + 1) * (m + 6).factorial := Nat.mul_le_mul (by omega) ih

/-- Tail estimate for $k \cdot \mathbb{P}(\deg_L(i) = k)$ when `7 ≤ k` and `r * k ≤ a`. -/
theorem mul_prob_leftDeg_eq_le {n a q r k : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hr : 1 ≤ r) (hk : 7 ≤ k) (hqa : q * a ≤ n) (hrk : r * k ≤ a) (h2a : 2 * a ≤ n)
    (ha_pow : (a : ℝ) ^ (2 * r - 1) ≤ (r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) (i : Fin q) :
    (k : ℝ) * (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | leftDeg (bipEdges a q r σ) i = k} ≤
      Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
  have h1rk : 1 ≤ r * k := Nat.mul_pos hr (by omega)
  have ha_pos : 0 < a := lt_of_lt_of_le h1rk hrk; have hn_pos : 0 < n := by omega
  have hqn_le : r * k ≤ n := hrk.trans (le_trans (Nat.le_mul_of_pos_left a i.pos) hqa)
  have hsub_le : {σ : Equiv.Perm (Fin n) | leftDeg (bipEdges a q r σ) i = k} ⊆
      {σ : Equiv.Perm (Fin n) | k ≤ leftDeg (bipEdges a q r σ) i} := fun _ hσ ↦
    Nat.le_of_eq (Set.mem_ofPred_eq.mp hσ).symm
  have hmeas_le : (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | leftDeg (bipEdges a q r σ) i = k} ≤
      ((q.choose k * a.choose (r * k) * (a.choose r) ^ k * (r * k).factorial *
        (n - r * k).factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
    refine (measureReal_mono hsub_le).trans ?_
    rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast card_leftDeg_ge_le hqa i) (by positivity)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hprob_mul : (k : ℝ) * (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | leftDeg (bipEdges a q r σ) i = k} ≤
      (k : ℝ) * ((q.choose k : ℝ) * (a.choose (r * k) : ℝ) * (a.choose r : ℝ) ^ k *
        ((r * k).factorial : ℝ) * (((n - r * k).factorial : ℝ) / (n.factorial : ℝ))) :=
    mul_le_mul_of_nonneg_left
      (by simpa [Nat.cast_mul, Nat.cast_pow, mul_div_assoc] using hmeas_le) hk_pos.le
  have hch_q : (q.choose k : ℝ) ≤ ((n : ℝ) / (a : ℝ)) ^ k / (k.factorial : ℝ) :=
    (Nat.choose_le_pow_div k q).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (Nat.cast_nonneg q) ((le_div_iff₀ (Nat.cast_pos.mpr ha_pos)).mpr
        (by exact_mod_cast hqa)) k) (by positivity))
  have hch_rk : (a.choose (r * k) : ℝ) ≤ (a : ℝ) ^ (r * k) / ((r * k).factorial : ℝ) :=
    Nat.choose_le_pow_div (r * k) a
  have hch_r : (a.choose r : ℝ) ^ k ≤ ((a : ℝ) ^ r / (r.factorial : ℝ)) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.choose_le_pow_div r a) k
  have hfac_n_ratio : ((n - r * k).factorial : ℝ) / (n.factorial : ℝ) ≤
      Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / (n : ℝ) ^ (r * k) := by
    have hfac_id : ((n - r * k).factorial : ℝ) * (n.descFactorial (r * k) : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial hqn_le
    have hndesc_ge : ((n : ℝ) - (r * k : ℕ)) ^ (r * k) ≤ (n.descFactorial (r * k) : ℝ) := by
      have hc : (((n - r * k) ^ (r * k) : ℕ) : ℝ) ≤ (n.descFactorial (r * k) : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_left (by omega : n - r * k ≤ n + 1 - r * k) (r * k)).trans
          (Nat.pow_sub_le_descFactorial n (r * k))
      simpa [Nat.cast_sub hqn_le] using hc
    have hnrk_pos : (0 : ℝ) < (n : ℝ) - (r * k : ℕ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : r * k < n))
    have hnrk_half : (n : ℝ) / 2 ≤ (n : ℝ) - (r * k : ℕ) := by
      linarith [show 2 * ((r * k : ℕ) : ℝ) ≤ n by
        exact_mod_cast (Nat.mul_le_mul_left 2 hrk).trans h2a]
    have hdiv_exp : ((n : ℝ) / ((n : ℝ) - (r * k : ℕ))) ^ (r * k) ≤
        Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) := by
      have h1 : ((r * k : ℕ) : ℝ) / ((n : ℝ) - (r * k : ℕ)) + 1 =
          (n : ℝ) / ((n : ℝ) - (r * k : ℕ)) := by field_simp [hnrk_pos.ne']; ring
      have hpow := pow_le_pow_left₀ (by positivity)
        (h1 ▸ Real.add_one_le_exp (((r * k : ℕ) : ℝ) / ((n : ℝ) - (r * k : ℕ)))) (r * k)
      rw [← Real.exp_nat_mul] at hpow; refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hrk_a : ((r * k : ℕ) : ℝ) ≤ a := by exact_mod_cast hrk
      have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      calc ((r * k : ℕ) : ℝ) * (((r * k : ℕ) : ℝ) / ((n : ℝ) - (r * k : ℕ)))
          ≤ (a : ℝ) * ((a : ℝ) / ((n : ℝ) / 2)) := mul_le_mul hrk_a
            (div_le_div₀ (by positivity) hrk_a (by positivity) hnrk_half)
            (by positivity) (by positivity)
        _ = 2 * (a : ℝ) ^ 2 / (n : ℝ) := by field_simp [hn_pos_r.ne']
    have hinv_le : ((n - r * k).factorial : ℝ) / (n.factorial : ℝ) ≤
        (((n : ℝ) - (r * k : ℕ)) ^ (r * k))⁻¹ := by
      rw [← hfac_id, div_mul_eq_div_div,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_div]
      exact inv_anti₀ (by positivity) hndesc_ge
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
    calc ((n - r * k).factorial : ℝ) / (n.factorial : ℝ) ≤
          (((n : ℝ) - (r * k : ℕ)) ^ (r * k))⁻¹ := hinv_le
      _ = ((n : ℝ) / ((n : ℝ) - (r * k : ℕ))) ^ (r * k) / (n : ℝ) ^ (r * k) := by
          rw [div_pow]; field_simp [hn_ne, hnrk_pos.ne']
      _ ≤ Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / (n : ℝ) ^ (r * k) :=
          div_le_div_of_nonneg_right hdiv_exp (by positivity)
  have hmul_k : (k : ℝ) * ((q.choose k : ℝ) * (a.choose (r * k) : ℝ) * (a.choose r : ℝ) ^ k *
        ((r * k).factorial : ℝ) * (((n - r * k).factorial : ℝ) / (n.factorial : ℝ))) ≤
      (k : ℝ) * ((((n : ℝ) / (a : ℝ)) ^ k / (k.factorial : ℝ)) *
        ((a : ℝ) ^ (r * k) / ((r * k).factorial : ℝ)) *
        ((a : ℝ) ^ r / (r.factorial : ℝ)) ^ k * ((r * k).factorial : ℝ) *
        (Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / (n : ℝ) ^ (r * k))) := by gcongr
  have halg : (k : ℝ) * ((((n : ℝ) / (a : ℝ)) ^ k / (k.factorial : ℝ)) *
        ((a : ℝ) ^ (r * k) / ((r * k).factorial : ℝ)) *
        ((a : ℝ) ^ r / (r.factorial : ℝ)) ^ k * ((r * k).factorial : ℝ) *
        (Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / (n : ℝ) ^ (r * k))) =
      Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / ((k - 1).factorial : ℝ) *
        ((a : ℝ) ^ (2 * r - 1) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1))) ^ k := by
    have hfac_k : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast (by cases k with | zero => omega | succ k' => simp [Nat.factorial_succ] :
        k.factorial = k * (k - 1).factorial)
    have hexp_a : (a : ℝ) ^ (r * k) * ((a : ℝ) ^ r) ^ k =
        (a : ℝ) ^ k * ((a : ℝ) ^ (2 * r - 1)) ^ k := by
      rw [← pow_mul, ← pow_add, ← mul_pow, ← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega,
        ← pow_mul, show r * k + r * k = 2 * r * k by ring]
    have hexp_n : (n : ℝ) ^ (r * k) = (n : ℝ) ^ k * ((n : ℝ) ^ (r - 1)) ^ k := by
      rw [← mul_pow, ← pow_succ', show r - 1 + 1 = r by omega, ← pow_mul]
    rw [hfac_k, div_pow, div_pow, div_pow, mul_pow]
    calc _ = (k : ℝ) * ((n : ℝ) ^ k / (a : ℝ) ^ k / ((k : ℝ) * ((k - 1).factorial : ℝ)) *
            (((a : ℝ) ^ (r * k) * ((a : ℝ) ^ r) ^ k) /
              (((r * k).factorial : ℝ) * (r.factorial : ℝ) ^ k)) * ((r * k).factorial : ℝ) *
            (Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / (n : ℝ) ^ (r * k))) := by ring
      _ = _ := by rw [hexp_a, hexp_n]; field_simp [hk_pos.ne',
          (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))).ne', (Nat.cast_pos.mpr ha_pos).ne',
          (Nat.cast_pos.mpr hn_pos).ne', (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne',
          (Nat.cast_pos.mpr (Nat.factorial_pos (r * k))).ne']
  have hpow1 : ((a : ℝ) ^ (2 * r - 1) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1))) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr ha_pow)
  have hfac_inv : (((k - 1).factorial : ℝ))⁻¹ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have h512 : 4 * 2 ^ k ≤ (k - 1).factorial := by
      have hk_split : 2 ^ k = 2 ^ 7 * 2 ^ (k - 7) := by rw [← pow_add, Nat.add_sub_of_le hk]
      calc 4 * 2 ^ k = 512 * 2 ^ (k - 7) := by rw [hk_split]; ring
        _ ≤ 720 * 2 ^ (k - 7) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (k - 1).factorial := factorial_pred_ge_720_mul_two_pow hk
    have hreal : (4 : ℝ) * (2 : ℝ) ^ k ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast h512
    rw [one_div, one_div, inv_pow, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]; linarith
  calc (k : ℝ) * (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | leftDeg (bipEdges a q r σ) i = k}
      ≤ Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) / ((k - 1).factorial : ℝ) *
          ((a : ℝ) ^ (2 * r - 1) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1))) ^ k :=
        hprob_mul.trans (hmul_k.trans_eq halg)
    _ ≤ Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * (((k - 1).factorial : ℝ))⁻¹ := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hpow1 (by positivity)
    _ ≤ Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hfac_inv (Real.exp_pos _).le

/-- By inversion symmetry `σ ↦ σ⁻¹` of the uniform measure on `Equiv.Perm (Fin n)`, the
expected sum of right degrees `≥ 7` equals the expected sum of left degrees `≥ 7`. -/
theorem integral_rightBadSum_eq_leftBadSum {n a q r : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ, (rightBadSum (bipEdges a q r σ) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ σ, (leftBadSum (bipEdges a q r σ) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) := by
  simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, rightBadSum_bipEdges_eq_leftBadSum_inv]
  congr 1; exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ ↦ (leftBadSum (bipEdges a q r σ) : ℝ))

end ProbabilityEstimates

section Asymptotics

/-- Block size $a = \lfloor r!^{1/(2r-1)} n^{(r-1)/(2r-1)} \rfloor$. -/
noncomputable def blockSize (r n : ℕ) : ℕ := Nat.floor
  (((r.factorial : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ) - 1))) *
    ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ) - 1))))

theorem blockSize_def (r n : ℕ) : blockSize r n = Nat.floor
    (((r.factorial : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ) - 1))) *
      ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ) - 1)))) := rfl

/-- Number of complete blocks $q = \lfloor n / a \rfloor$ inside `[n]`. -/
noncomputable def numBlocks (r n : ℕ) : ℕ := n / blockSize r n

theorem numBlocks_def (r n : ℕ) : numBlocks r n = n / blockSize r n := rfl

private noncomputable def blockConst (r : ℕ) : ℝ :=
  (r.factorial : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ) - 1))

private noncomputable def blockReal (r n : ℕ) : ℝ :=
  blockConst r * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ) - 1))

private lemma blockConst_pos (r : ℕ) : 0 < blockConst r :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) _

private lemma blockReal_pow_eq {r n : ℕ} (hr : 2 ≤ r) :
    (blockReal r n) ^ (2 * r - 1) = (r.factorial : ℝ) * (n : ℝ) ^ (r - 1) := by
  have h2r_sub : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  have h2r_ne : 2 * (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [blockReal, mul_pow, blockConst, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    h2r_sub, one_div_mul_cancel h2r_ne, Real.rpow_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), h2r_sub, div_mul_cancel₀ _ h2r_ne,
    ← show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring,
    Real.rpow_natCast]

private lemma blockSize_pow_le {r n : ℕ} (hr : 2 ≤ r) :
    (blockSize r n : ℝ) ^ (2 * r - 1) ≤ (r.factorial : ℝ) * (n : ℝ) ^ (r - 1) :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (mul_nonneg (blockConst_pos r).le
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))) (2 * r - 1)).trans_eq (blockReal_pow_eq hr)

private lemma tendsto_blockReal_atTop {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ blockReal r n) atTop atTop := by
  have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact (Filter.Tendsto.const_mul_atTop (blockConst_pos r) ((tendsto_rpow_atTop
    (div_pos (by linarith) (by linarith))).comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl

private lemma tendsto_blockSize_atTop {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (blockSize r n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ (Nat.sub_one_lt_floor (blockReal r n)).le)
    ((tendsto_blockReal_atTop hr).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))

private lemma tendsto_blockSize_div_blockReal {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (blockSize r n : ℝ) / blockReal r n) atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 - 1 / blockReal r n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_blockReal_atTop hr))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [(tendsto_blockReal_atTop hr).eventually (eventually_gt_atTop 0)] with n hn
    have hdiv := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (blockReal r n)).le hn.le
    rwa [sub_div, div_self hn.ne'] at hdiv
  · filter_upwards [(tendsto_blockReal_atTop hr).eventually (eventually_gt_atTop 0)] with n hn
    rw [div_le_one hn, blockSize_def]; exact Nat.floor_le hn.le

private lemma tendsto_blockSize_sq_div_n {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (blockSize r n : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
  have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ (blockConst r) ^ 2 * (n : ℝ) ^ (-(1 / (2 * (r : ℝ) - 1))))
      atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (div_pos one_pos h2r_pos)).comp
      tendsto_natCast_atTop_atTop).const_mul ((blockConst r) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (blockSize r n : ℝ) ≤ blockReal r n :=
    Nat.floor_le (mul_nonneg (blockConst_pos r).le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hexp : 2 * (((r : ℝ) - 1) / (2 * (r : ℝ) - 1)) - 1 = -(1 / (2 * (r : ℝ) - 1)) := by
    field_simp [h2r_pos.ne']; ring
  calc (blockSize r n : ℝ) ^ 2 / (n : ℝ) ≤ (blockReal r n) ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) hn_pos.le
    _ = (blockConst r) ^ 2 * (((n : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ) - 1))) ^ 2 / (n : ℝ)) := by
        rw [blockReal, mul_pow, mul_div_assoc]
    _ = (blockConst r) ^ 2 * (n : ℝ) ^ (-(1 / (2 * (r : ℝ) - 1))) := by
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat, mul_comm _ 2,
          ← hexp, Real.rpow_sub hn_pos, Real.rpow_one]

private lemma tendsto_blockSize_div_n {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (blockSize r n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_blockSize_sq_div_n hr)
    (Eventually.of_forall fun _ ↦ by positivity) (by
      filter_upwards [(tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop 1)] with n ha
      exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n))

private lemma tendsto_numBlocks_div {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (numBlocks r n : ℝ) / ((n : ℝ) / (blockSize r n : ℝ))) atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 - (blockSize r n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_blockSize_div_n hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [(tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop 1),
        eventually_ge_atTop 1] with n ha hn
    have ha_pos : (0 : ℝ) < blockSize r n := by linarith
    have ha_nat : 0 < blockSize r n := by
      by_contra h0; have h0' : blockSize r n = 0 := by omega
      rw [h0', Nat.cast_zero] at ha_pos; exact lt_irrefl 0 ha_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv := Nat.div_add_mod n (blockSize r n); have hmod := Nat.mod_lt n ha_nat
    have hnat : n < (numBlocks r n + 1) * blockSize r n := by
      rw [numBlocks_def, add_mul, one_mul, mul_comm (n / blockSize r n)]; omega
    have hlt' : (n : ℝ) / (blockSize r n : ℝ) - 1 < (numBlocks r n : ℝ) := by
      linarith [(div_lt_iff₀ ha_pos).mpr (by exact_mod_cast hnat :
        (n : ℝ) < ((numBlocks r n : ℝ) + 1) * (blockSize r n : ℝ))]
    rw [div_div_eq_mul_div, le_div_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_right hlt'.le ha_pos.le
    rw [sub_mul, div_mul_cancel₀ _ ha_pos.ne', one_mul] at hmul
    linarith [show (1 - (blockSize r n : ℝ) / (n : ℝ)) * (n : ℝ) =
      (n : ℝ) - (blockSize r n : ℝ) by field_simp [hn_pos.ne']]
  · filter_upwards [(tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop 1),
        eventually_ge_atTop 1] with n ha hn
    have ha_pos : (0 : ℝ) < blockSize r n := by linarith
    rw [div_le_one (div_pos (Nat.cast_pos.mpr hn) ha_pos), le_div_iff₀ ha_pos]
    exact_mod_cast Nat.div_mul_le_self n (blockSize r n)

private lemma tendsto_numBlocks_div_target {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (numBlocks r n : ℝ) /
      ((n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) / blockConst r)) atTop (nhds 1) := by
  have hratio : Tendsto (fun n : ℕ ↦
      ((numBlocks r n : ℝ) / ((n : ℝ) / (blockSize r n : ℝ))) /
        ((blockSize r n : ℝ) / blockReal r n)) atTop (nhds 1) := by
    have h := (tendsto_numBlocks_div hr).div (tendsto_blockSize_div_blockReal hr) one_ne_zero
    rwa [div_one] at h
  refine hratio.congr' ?_
  filter_upwards [(tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop 1),
      eventually_ge_atTop 1] with n ha hn
  have ha_pos : (0 : ℝ) < blockSize r n := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2r_ne : 2 * (r : ℝ) - 1 ≠ 0 := by linarith
  have hexp : 1 - ((r : ℝ) - 1) / (2 * (r : ℝ) - 1) = (r : ℝ) / (2 * (r : ℝ) - 1) := by
    rw [one_sub_div h2r_ne]; ring
  have hreal_eq : (n : ℝ) / blockReal r n =
      (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) / blockConst r := by
    rw [blockReal, div_mul_eq_div_div, div_right_comm]
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos, hexp]
  have hbr_pos : 0 < blockReal r n := mul_pos (blockConst_pos r) (Real.rpow_pos_of_pos hn_pos _)
  rw [← hreal_eq]; field_simp [ha_pos.ne', hn_pos.ne', hbr_pos.ne']

private lemma tendsto_prob_blockCount_mul_numBlocks {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (numBlocks r n : ℝ) *
      ((((blockSize r n : ℝ) - r) ^ (2 * r) / ((r.factorial : ℝ) * (n : ℝ) ^ r)) *
        (1 - 2 * (blockSize r n : ℝ) / (n : ℝ)) ^ (blockSize r n - r))) atTop (nhds 1) := by
  have h_a_sub : Tendsto (fun n : ℕ ↦ ((blockSize r n : ℝ) - r) / (blockSize r n : ℝ))
      atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (r : ℝ) / (blockSize r n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (r : ℝ))).div_atTop (tendsto_blockSize_atTop hr))
    refine h.congr' ?_
    filter_upwards [(tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop 1)] with n ha
    field_simp [(by linarith : (blockSize r n : ℝ) ≠ 0)]
  have h_a_pow : Tendsto (fun n : ℕ ↦
      (blockSize r n : ℝ) ^ (2 * r - 1) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)))
      atTop (nhds 1) := by
    have h := (tendsto_blockSize_div_blockReal hr).pow (2 * r - 1)
    rw [one_pow] at h; exact h.congr fun n ↦ by rw [div_pow, blockReal_pow_eq hr]
  have h_bern : Tendsto (fun n : ℕ ↦
      (1 - 2 * (blockSize r n : ℝ) / (n : ℝ)) ^ (blockSize r n - r)) atTop (nhds 1) := by
    have hlow : Tendsto (fun n : ℕ ↦ 1 - 2 * ((blockSize r n : ℝ) ^ 2 / (n : ℝ)))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_blockSize_sq_div_n hr).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, (tendsto_blockSize_div_n hr).eventually
          (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n _ hhalf
      have h2div : 2 * (blockSize r n : ℝ) / (n : ℝ) ≤ 1 := by rw [mul_div_assoc]; linarith
      have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -(2 * (blockSize r n : ℝ) / (n : ℝ)))
        (blockSize r n - r)
      have hsub : ((blockSize r n - r : ℕ) : ℝ) ≤ (blockSize r n : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((blockSize r n - r : ℕ) : ℝ) * (2 * (blockSize r n : ℝ) / (n : ℝ)) ≤
          2 * ((blockSize r n : ℝ) ^ 2 / (n : ℝ)) :=
        (mul_le_mul_of_nonneg_right hsub (by positivity)).trans_eq (by ring)
      simpa [sub_eq_add_neg] using (by linarith : 1 - 2 * ((blockSize r n : ℝ) ^ 2 / (n : ℝ)) ≤
        1 + ((blockSize r n - r : ℕ) : ℝ) * (-(2 * (blockSize r n : ℝ) / (n : ℝ)))).trans hbern
    · filter_upwards [(tendsto_blockSize_div_n hr).eventually
          (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hhalf
      have h2div : 2 * (blockSize r n : ℝ) / (n : ℝ) ≤ 1 := by rw [mul_div_assoc]; linarith
      exact pow_le_one₀ (by linarith)
        (by linarith [show 0 ≤ 2 * (blockSize r n : ℝ) / (n : ℝ) by positivity])
  have hprod := (((tendsto_numBlocks_div hr).mul (h_a_sub.pow (2 * r))).mul h_a_pow).mul h_bern
  simp only [one_pow, one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [(tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop 1),
      eventually_ge_atTop 1] with n ha hn
  have hpow_a : (blockSize r n : ℝ) ^ (2 * r) =
      (blockSize r n : ℝ) * (blockSize r n : ℝ) ^ (2 * r - 1) := by
    rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega]
  have hpow_n : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  rw [div_pow, hpow_a, hpow_n]
  field_simp [(by linarith : (0 : ℝ) < blockSize r n).ne', (Nat.cast_pos.mpr hn).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos r) : (0 : ℝ) < r.factorial).ne']

private lemma sum_Icc_half_pow_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 7 M, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 16 := by
  have hgeom : ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t ≤ 2 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ']
      have : ∑ x ∈ Finset.range N, (1 / 2 : ℝ) ^ (x + 1) =
          (1 / 2 : ℝ) * ∑ x ∈ Finset.range N, (1 / 2 : ℝ) ^ x := by
        simp_rw [pow_succ', ← Finset.mul_sum]
      rw [this, pow_zero]; linarith
  have hsub : Finset.Icc 7 M ⊆ (Finset.range (M + 1)).image (7 + ·) := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk7, hkM⟩
    exact Finset.mem_image.mpr ⟨k - 7, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ k ∈ Finset.Icc 7 M, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
      ≤ ∑ k ∈ (Finset.range (M + 1)).image (7 + ·), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ((1 / 2 : ℝ) ^ 8) * ∑ t ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ t := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_add]; ring
    _ ≤ ((1 / 2 : ℝ) ^ 8) * 2 := mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
    _ ≤ 1 / 16 := by norm_num

private lemma integral_sum_uniformMeasure {n : ℕ} {ι : Type*}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (s : Finset ι) (g : ι → Equiv.Perm (Fin n) → ℝ) :
    ∫ σ, (∑ i ∈ s, g i σ) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ i ∈ s, ∫ σ, g i σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_comm

private lemma integral_leftBadSum_le {n a q r : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hr : 1 ≤ r) (hqa : q * a ≤ n) (h2a : 2 * a ≤ n)
    (ha_pow : (a : ℝ) ^ (2 * r - 1) ≤ (r.factorial : ℝ) * (n : ℝ) ^ (r - 1))
    (hexp2 : Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) ≤ 2) :
    ∫ σ, (leftBadSum (bipEdges a q r σ) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤ (q : ℝ) / 16 := by
  have hsum_cast : ∀ σ : Equiv.Perm (Fin n),
      (leftBadSum (bipEdges a q r σ) : ℝ) = ∑ i : Fin q, ∑ k ∈ Finset.Icc 7 (a / r),
        if leftDeg (bipEdges a q r σ) i = k then (k : ℝ) else 0 := fun σ ↦ by
    rw [leftBadSum_def]; push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdeg_le := leftDeg_le_div hr hqa σ i
    by_cases hi7 : 7 ≤ leftDeg (bipEdges a q r σ) i
    · rw [ite_eq_left hi7, Finset.sum_eq_single (leftDeg (bipEdges a q r σ) i)
          (fun k _ hne ↦ by simp [Ne.symm hne])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hi7, hdeg_le⟩) hnot), ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ absurd h hi7), Finset.sum_eq_zero]
      intro k hk; rw [ite_eq_right]; intro heq; exact hi7 (heq ▸ (Finset.mem_Icc.mp hk).1)
  simp_rw [hsum_cast, integral_sum_uniformMeasure]
  have hinner : ∀ i : Fin q, (∑ k ∈ Finset.Icc 7 (a / r), ∫ σ,
        (if leftDeg (bipEdges a q r σ) i = k then (k : ℝ) else 0)
        ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ 1 / 16 := fun i ↦ by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_half_pow_le (a / r))
    rcases Finset.mem_Icc.mp hk with ⟨hk7, hka⟩
    have hrk : r * k ≤ a := by rw [mul_comm]; exact Nat.mul_le_of_le_div r k a hka
    rw [show ∫ σ, (if leftDeg (bipEdges a q r σ) i = k then (k : ℝ) else 0)
          ∂Equiv.Perm.uniformMeasure (Fin n) =
        (k : ℝ) * (Equiv.Perm.uniformMeasure (Fin n)).real
          {σ : Equiv.Perm (Fin n) | leftDeg (bipEdges a q r σ) i = k} by
      rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.uniformMeasure_real_setOf,
        Fintype.card_fin, smul_eq_mul, inv_mul_eq_div, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul]; ring]
    have h2 : Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ≤
        2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hexp2 (by positivity)
    linarith [mul_prob_leftDeg_eq_le hr hk7 hqa hrk h2a ha_pow i]
  calc ∑ i : Fin q, _ ≤ ∑ _i : Fin q, (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ ↦ hinner i
    _ = (q : ℝ) / 16 := by simp [div_eq_mul_inv]

/-- For `r ≥ 2`, the expected matching number $\mathbb{E}[\nu(B)]$ of the block bipartite graph
is eventually at least $q / 32 = \lfloor n / a \rfloor / 32$. -/
theorem eventually_integral_bipMatchingNum_ge
    (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
    (hsing : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n))
    {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, let _ := mPerm n; (numBlocks r n : ℝ) / 32 ≤
      ∫ σ, (bipMatchingNum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hr1 : 1 ≤ r := by omega
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (2 * (blockSize r n : ℝ) ^ 2 / (n : ℝ)))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * (blockSize r n : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      simpa [mul_div_assoc] using (tendsto_blockSize_sq_div_n hr).const_mul 2
    have h1 : Tendsto (Real.exp ∘ fun n : ℕ ↦ 2 * (blockSize r n : ℝ) ^ 2 / (n : ℝ))
        atTop (nhds 1) := by simpa [Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    exact h1.congr fun _ ↦ rfl
  filter_upwards [(tendsto_prob_blockCount_mul_numBlocks hr).eventually
      (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hexp_lim.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
    (tendsto_blockSize_atTop hr).eventually (eventually_ge_atTop (r : ℝ)),
    (tendsto_blockSize_div_n hr).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with n hq_prob hexp2 hra_real h2a_div hn1
  let _ := mPerm n; have hsing_n := hsing n
  have hra : r ≤ blockSize r n := by exact_mod_cast hra_real
  have h2a : 2 * blockSize r n ≤ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hdiv := mul_le_mul_of_nonneg_right h2a_div hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hdiv; exact_mod_cast (by linarith :
      2 * (blockSize r n : ℝ) ≤ n)
  have hqa : numBlocks r n * blockSize r n ≤ n := Nat.div_mul_le_self n (blockSize r n)
  have ha_pow := blockSize_pow_le hr (n := n)
  have hint_edges : (numBlocks r n : ℝ) / 2 ≤
      ∫ σ, ((bipEdges (blockSize r n) (numBlocks r n) r σ).card : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hcard_sum : ∀ σ : Equiv.Perm (Fin n),
        ((bipEdges (blockSize r n) (numBlocks r n) r σ).card : ℝ) =
          ∑ i : Fin (numBlocks r n), ∑ j : Fin (numBlocks r n),
            if r ≤ blockCount (blockSize r n) σ i.val j.val then (1 : ℝ) else 0 := fun σ ↦ by
      rw [bipEdges_def, Finset.card_filter, Fintype.sum_prod_type]; push_cast; rfl
    simp_rw [hcard_sum, integral_sum_uniformMeasure]
    have hinner : ∀ i : Fin (numBlocks r n), (∑ j : Fin (numBlocks r n), ∫ σ,
          (if r ≤ blockCount (blockSize r n) σ i.val j.val then (1 : ℝ) else 0)
          ∂Equiv.Perm.uniformMeasure (Fin n)) =
        ∑ j : Fin (numBlocks r n), (Equiv.Perm.uniformMeasure (Fin n)).real
            {σ : Equiv.Perm (Fin n) | r ≤ blockCount (blockSize r n) σ i.val j.val} := fun i ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.uniformMeasure_real_setOf,
          Fintype.card_fin, smul_eq_mul, inv_mul_eq_div, Finset.sum_boole]
    simp_rw [hinner]; by_cases hq0 : numBlocks r n = 0
    · simp [hq0]
    · have hq_pos : (0 : ℝ) < numBlocks r n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      have hterm : ∀ i j : Fin (numBlocks r n), 1 / (2 * (numBlocks r n : ℝ)) ≤
            (Equiv.Perm.uniformMeasure (Fin n)).real
              {σ : Equiv.Perm (Fin n) | r ≤ blockCount (blockSize r n) σ i.val j.val} := by
        intro i j
        have hsub : {σ : Equiv.Perm (Fin n) | blockCount (blockSize r n) σ i.val j.val = r} ⊆
            {σ : Equiv.Perm (Fin n) | r ≤ blockCount (blockSize r n) σ i.val j.val} := fun _ hσ ↦
          le_of_eq (Set.mem_ofPred_eq.mp hσ).symm
        have hdiv : 1 / (2 * (numBlocks r n : ℝ)) ≤
            ((((blockSize r n : ℝ) - r) ^ (2 * r) / ((r.factorial : ℝ) * (n : ℝ) ^ r)) *
              (1 - 2 * (blockSize r n : ℝ) / (n : ℝ)) ^ (blockSize r n - r)) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        exact hdiv.trans ((prob_blockCount_eq_ge_real hr1 hqa hra h2a i j).trans
          (measureReal_mono hsub))
      calc (numBlocks r n : ℝ) / 2
          = ∑ _i : Fin (numBlocks r n), ∑ _j : Fin (numBlocks r n),
              (1 / (2 * (numBlocks r n : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hq_pos.ne']
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hint_left := integral_leftBadSum_le hr1 hqa h2a ha_pow hexp2
  have hint_right : ∫ σ, (rightBadSum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤ (numBlocks r n : ℝ) / 16 := by
    rw [integral_rightBadSum_eq_leftBadSum]; exact hint_left
  have hint_comb : ∫ σ, ((bipEdges (blockSize r n) (numBlocks r n) r σ).card : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) -
      ∫ σ, (leftBadSum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) -
      ∫ σ, (rightBadSum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      12 * ∫ σ, (bipMatchingNum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite,
      ← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun σ ↦ bipMatchingNum_ge_sub_badDeg _)
  linarith

/-- Asymptotically almost sure lower bound on `twinLength`: for every `r ≥ 2`, there exists `c > 0`
such that asymptotically almost surely a uniformly random permutation `σ` of `Fin n` satisfies
`twinLength σ r ≥ c * n ^ (r / (2 * r - 1))`. -/
theorem aas_twinLength_lower (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
    (hsing : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n))
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ c > 0, Tendsto (fun n : ℕ ↦ @Measure.real (Equiv.Perm (Fin n)) (mPerm n)
        (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n)) {σ : Equiv.Perm (Fin n) |
          (twinLength σ r : ℝ) < c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))})
      atTop (nhds 0) := by
  have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h4r_pos : (0 : ℝ) < 4 * (r : ℝ) - 1 := by linarith
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  let c : ℝ := 1 / (33 * blockConst r)
  refine ⟨c, div_pos one_pos (mul_pos (by norm_num) (blockConst_pos r)), ?_⟩
  let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((2 * (r : ℝ)) / (4 * (r : ℝ) - 1))
  have hη_exp : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-η n ^ 2 / (8 * (n : ℝ)))) atTop (nhds 0) := by
    have hneg_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ) ^ (1 / (4 * (r : ℝ) - 1)) / 8) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (((tendsto_rpow_atTop (div_pos one_pos h4r_pos)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 8))).congr
        fun n ↦ by simp [neg_div]
    have hexp0 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) ^ (1 / (4 * (r : ℝ) - 1)) / 8))
        atTop (nhds 0) := by simpa using (Real.tendsto_exp_atBot.comp hneg_bot).const_mul 2
    refine hexp0.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hexp : 2 * ((2 * (r : ℝ)) / (4 * (r : ℝ) - 1)) - 1 = 1 / (4 * (r : ℝ) - 1) := by
      rw [mul_div_assoc', div_sub_one h4r_pos.ne']; ring
    have hη_sq : η n ^ 2 / (n : ℝ) = (n : ℝ) ^ (1 / (4 * (r : ℝ) - 1)) := by
      dsimp only [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
        mul_comm _ 2, ← hexp, Real.rpow_sub hn_pos, Real.rpow_one]
    rw [show -η n ^ 2 / (8 * (n : ℝ)) = -(η n ^ 2 / (n : ℝ)) / 8 by ring, hη_sq]
  have hη_sub : Tendsto (fun n : ℕ ↦ η n / (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))
      atTop (nhds 0) := by
    refine ((tendsto_rpow_neg_atTop (div_pos (by linarith : (0 : ℝ) < r)
        (mul_pos h4r_pos h2r_pos))).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hexp : (2 * (r : ℝ)) / (4 * (r : ℝ) - 1) - (r : ℝ) / (2 * (r : ℝ) - 1) =
        -((r : ℝ) / ((4 * (r : ℝ) - 1) * (2 * (r : ℝ) - 1))) := by
      rw [div_sub_div _ _ h4r_pos.ne' h2r_pos.ne']; ring
    dsimp only [η]; rw [Function.comp_apply, ← hexp, Real.rpow_sub hn_pos]
  have hmargin : Tendsto (fun n : ℕ ↦
      ((numBlocks r n : ℝ) / 32 - c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) - η n) /
        (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) atTop (nhds (1 / (32 * 33 * blockConst r))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (numBlocks r n : ℝ) / 32 /
        (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) atTop (nhds (1 / (32 * blockConst r))) := by
      have hq := (tendsto_numBlocks_div_target hr).const_mul (1 / (32 * blockConst r))
      rw [mul_one] at hq; refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hc_ne : blockConst r ≠ 0 := (blockConst_pos r).ne'; field_simp [hc_ne]
    have h2 := (h1.sub (tendsto_const_nhds (x := c))).sub hη_sub
    have hlim_val : 1 / (32 * blockConst r) - c - 0 = 1 / (32 * 33 * blockConst r) := by
      dsimp only [c]; have hc_ne : blockConst r ≠ 0 := (blockConst_pos r).ne'
      field_simp [hc_ne]; ring
    rw [hlim_val] at h2; refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hrpow_ne : (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
    field_simp [hrpow_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη_exp
    (Eventually.of_forall fun n ↦ @measureReal_nonneg _ (mPerm n) _ _) ?_
  filter_upwards [eventually_integral_bipMatchingNum_ge mPerm hsing hr,
    hmargin.eventually (eventually_ge_nhds (div_pos one_pos
      (mul_pos (by norm_num) (blockConst_pos r)) : 0 < 1 / (32 * 33 * blockConst r))),
    eventually_ge_atTop 1] with n hmean hdiff hn
  let _ := mPerm n; have hsing_n := hsing n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) :=
    Real.rpow_pos_of_pos hn_pos _
  have hη_pos : 0 < η n := Real.rpow_pos_of_pos hn_pos _
  have hdiff_nn : η n ≤ (numBlocks r n : ℝ) / 32 - c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) := by
    have hnum : 0 ≤ (numBlocks r n : ℝ) / 32 - c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) - η n :=
      (div_nonneg_iff.mp hdiff).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hrpow_pos))
    linarith
  have hsub : {σ : Equiv.Perm (Fin n) |
        (twinLength σ r : ℝ) < c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))} ⊆
      {σ : Equiv.Perm (Fin n) |
        η n ≤ |(bipMatchingNum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ) -
          ∫ τ, (bipMatchingNum (bipEdges (blockSize r n) (numBlocks r n) r τ) : ℝ)
            ∂Equiv.Perm.uniformMeasure (Fin n)|} := fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    have hnu_le : (bipMatchingNum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ) ≤
        (twinLength σ r : ℝ) := by exact_mod_cast bipMatchingNum_le_twinLength (by omega : 0 < r) σ
    have hpos : η n ≤ ∫ τ, (bipMatchingNum (bipEdges (blockSize r n)
        (numBlocks r n) r τ) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) -
        (bipMatchingNum (bipEdges (blockSize r n) (numBlocks r n) r σ) : ℝ) := by linarith
    rw [abs_sub_comm]; exact hpos.trans (le_abs_self _)
  have haz := thm_azuma_of_isTranspositionLipschitz (n := n) (c := 2) (η := η n)
    (by norm_num) hη_pos (isTranspositionLipschitz_bipMatchingNum (n := n)
      (a := blockSize r n) (q := numBlocks r n) (r := r))
  rw [show 2 * (2 : ℝ) ^ 2 * (n : ℝ) = 8 * (n : ℝ) by ring] at haz
  exact (measureReal_mono hsub).trans haz

end Asymptotics

end Papers.arxiv_2107_06974
