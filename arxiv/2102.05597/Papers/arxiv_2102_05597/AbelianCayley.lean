module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved Markov chains", arXiv:2102.05597, https://arxiv.org/abs/2102.05597. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05597.Curvature
public import Papers.arxiv_2102_05597.EntropicCutoff

import Papers.arxiv_2102_05597.MainResults

/-!
# Cutoff on Deterministic and Random Abelian Cayley Graphs

Formalization of the abelian Cayley graph cutoff corollaries of Justin Salez, *Cutoff for
non-negatively curved Markov chains* (`arXiv:2102.05597v2`):

1. **Deterministic abelian Cayley graphs**: symmetric generating-set
   cardinality and irreducibility lemmas, exact sparsity identity $\Delta = |S|$, and deterministic
   ratio and continuous-time cutoff for simple random walks on finite abelian Cayley graphs
   satisfying $t_{\mathrm{rel}} \ll (\log |G|)^{1/2} / (\log |S|)^{3/2}$.
2. **Cutoff on almost all abelian Cayley graphs**: high-probability good-generator convergence in
   the regime $d \ge a\log_2 |G|$ and $\log d \ll (\log |G|)^{1/3}$ ($a > 1$), eventual
   good-sequence ratio and continuous-time cutoff without a global $|G_n| \ge 3$ assumption,
   finitary uniform-measure with-high-probability cutoff for every $\varepsilon \in (0, 1)$, and an
   explicit abelian Cayley expander family on $(\mathbb{Z}/2\mathbb{Z})^{M_0 + k + 3}$ inhabiting
   all hypotheses simultaneously.

## Main declarations

* **Deterministic abelian Cayley graphs**:
  `two_le_card_of_symm_closure_eq_top`,
  `isIrreducible_cayleyWalkMatrix_of_closure_eq_top`,
  `sparsity_cayleyWalkMatrix_eq_card`,
  `hasRatioCutoff_cayleyWalkMatrix`,
  `hasContCutoff_cayleyWalkMatrix`.
* **Random abelian Cayley graphs & intended-domain witness**:
  `tendsto_prob_isGoodRandomCayleyTuple_one`,
  `hasRatioCutoff_of_eventually_isGoodRandomCayleyTuple`,
  `hasContCutoff_of_eventually_isGoodRandomCayleyTuple`,
  `tendsto_prob_good_and_cutoff_ratio_one`,
  `exists_abelian_cayley_expander_family_satisfying_all_hypotheses`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`), Section 1.3:
* `\label{co:cayley}`:
  `two_le_card_of_symm_closure_eq_top`,
  `isIrreducible_cayleyWalkMatrix_of_closure_eq_top`,
  `sparsity_cayleyWalkMatrix_eq_card`,
  `hasRatioCutoff_cayleyWalkMatrix`,
  `hasContCutoff_cayleyWalkMatrix`.
* Section 1.3 (cutoff on almost all abelian Cayley graphs):
  `tendsto_prob_isGoodRandomCayleyTuple_one`,
  `hasRatioCutoff_of_eventually_isGoodRandomCayleyTuple`,
  `hasContCutoff_of_eventually_isGoodRandomCayleyTuple`,
  `tendsto_prob_good_and_cutoff_ratio_one`,
  `exists_abelian_cayley_expander_family_satisfying_all_hypotheses`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory



/-! ### 1. Deterministic abelian Cayley graphs -/

section DeterministicAbelianCayley

/-- Any symmetric generating finset $S$ of a finite abelian group $G$ with $|G| \ge 3$ has
cardinality at least $2$. -/
theorem two_le_card_of_symm_closure_eq_top {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hcard : 3 ≤ Fintype.card G) (hSsymm : ∀ s ∈ S, -s ∈ S)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) : 2 ≤ S.card := by
  classical
  by_contra hlt
  have hle1 : S.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨a, ha⟩
  have hsub : AddSubgroup.closure (S : Set G) ≤ AddSubgroup.zmultiples a :=
    (AddSubgroup.closure_le _).mpr fun s hs ↦ by
      have hsa : s = a := Finset.mem_singleton.mp (ha hs)
      exact hsa ▸ AddSubgroup.mem_zmultiples a
  have h2a : a + a = 0 := by
    by_cases hSne : S.Nonempty
    · obtain ⟨s, hs⟩ := hSne
      have hsa : s = a := Finset.mem_singleton.mp (ha hs)
      subst hsa
      have hneg : -s = s := Finset.mem_singleton.mp (ha (hSsymm s hs))
      have : s + -s = 0 := add_neg_cancel s
      rwa [hneg] at this
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have htop : (⊥ : AddSubgroup G) = ⊤ := by simpa using hgen
      have hle : Fintype.card G ≤ 1 := by
        refine Fintype.card_le_one_iff.mpr fun x y ↦ ?_
        have hx : x ∈ (⊥ : AddSubgroup G) := htop.symm ▸ trivial
        have hy : y ∈ (⊥ : AddSubgroup G) := htop.symm ▸ trivial
        rw [AddSubgroup.mem_bot] at hx hy; rw [hx, hy]
      omega
  have huniv : (Finset.univ : Finset G) ⊆ {0, a} := fun g _ ↦ by
    have hg : g ∈ AddSubgroup.zmultiples a := hsub (hgen.symm ▸ trivial)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have : (2 * m) • a = 0 := by
        rw [mul_comm, mul_zsmul, two_zsmul, h2a, smul_zero]
      simp [this]
    · have : (2 * m + 1) • a = a := by
        rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, two_zsmul, h2a, smul_zero, zero_add]
      simp [this]
  have hG_le : Fintype.card G ≤ 2 := by
    calc Fintype.card G = (Finset.univ : Finset G).card := (Finset.card_univ).symm
      _ ≤ ({0, a} : Finset G).card := Finset.card_le_card huniv
      _ ≤ 2 := Finset.card_le_two
  omega

/-- Irreducibility of `cayleyWalkMatrix S` for any symmetric generating finset $S$ of a finite
abelian group $G$ with $|G| \ge 2$. -/
theorem isIrreducible_cayleyWalkMatrix_of_closure_eq_top {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hcard : 2 ≤ Fintype.card G) (hSsymm : ∀ s ∈ S, -s ∈ S)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    (cayleyWalkMatrix S).IsIrreducible := by
  have hSne : S.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE; subst hE
    have htop : (⊥ : AddSubgroup G) = ⊤ := by simpa using hgen
    have hle : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦ by
      have hx : x ∈ (⊥ : AddSubgroup G) := htop.symm ▸ trivial
      have hy : y ∈ (⊥ : AddSubgroup G) := htop.symm ▸ trivial
      rw [AddSubgroup.mem_bot] at hx hy; rw [hx, hy]
    omega
  refine isIrreducible_cayleyWalkMatrix_of_forall_char_sum_lt hSsymm hSne fun χ hχ ↦ ?_
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hle_one : ∀ s ∈ S, (χ s : ℂ).re ≤ 1 := fun s _ ↦ by
    simpa using Complex.re_le_norm (χ s : ℂ)
  have hex : ∃ s ∈ S, (χ s : ℂ).re < 1 := by
    by_contra hall; push Not at hall
    have hχS : ∀ s ∈ S, χ s = 1 := fun s hs ↦ by
      have hre1 : (χ s : ℂ).re = 1 := le_antisymm (hle_one s hs) (hall s hs)
      have hnorm : (χ s : ℂ).re ^ 2 + (χ s : ℂ).im ^ 2 = 1 := by
        have hn := Complex.normSq_eq_norm_sq (χ s : ℂ)
        rw [Circle.norm_coe, one_pow] at hn
        simpa [Complex.normSq_apply, sq] using hn
      have him0 : (χ s : ℂ).im = 0 := by nlinarith
      exact Subtype.ext (Complex.ext hre1 him0)
    have hker : AddSubgroup.closure (S : Set G) ≤ χ.toMonoidHom.ker.toAddSubgroup :=
      (AddSubgroup.closure_le _).mpr fun s hs ↦ hχS s hs
    exact hχ <| AddChar.ext _ _ fun g ↦ by
      have hg : g ∈ χ.toMonoidHom.ker.toAddSubgroup := hker (hgen.symm ▸ trivial)
      exact hg
  obtain ⟨s₀, hs₀, hlt₀⟩ := hex
  have hsum_lt : ∑ s ∈ S, (χ s : ℂ).re < (S.card : ℝ) := by
    calc ∑ s ∈ S, (χ s : ℂ).re
        < ∑ _s ∈ S, (1 : ℝ) := Finset.sum_lt_sum hle_one ⟨s₀, hs₀, hlt₀⟩
      _ = (S.card : ℝ) := by simp
  calc (S.card : ℝ)⁻¹ * ∑ s ∈ S, (χ s : ℂ).re
      < (S.card : ℝ)⁻¹ * (S.card : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSpos)
    _ = 1 := inv_mul_cancel₀ hSpos.ne'

/-- Exact sparsity formula for an abelian Cayley random walk: for any irreducible symmetric Cayley
random walk on $|G| \ge 2$ states, $\Delta = |S|$. -/
theorem sparsity_cayleyWalkMatrix_eq_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hcard : 2 ≤ Fintype.card G) (hSsymm : ∀ s ∈ S, -s ∈ S)
    (hIrr : (cayleyWalkMatrix S).IsIrreducible) :
    (sparsity (cayleyWalkMatrix S)) (hasSymmSupport_cayleyWalkMatrix hSsymm) = (S.card : ℝ) := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hSymm := hasSymmSupport_cayleyWalkMatrix hSsymm
  refine le_antisymm ((sparsity_le_iff _ hSymm (Nat.cast_nonneg _)).mpr fun x y hadj ↦ ?_) ?_
  · have hmem : y - x ∈ S := by
      by_contra hnot
      have h0 : cayleyWalkMatrix S x y = 0 := by simp [cayleyWalkMatrix_apply, hnot]
      linarith [hadj.2]
    rw [cayleyWalkMatrix_apply, ite_eq_left hmem, inv_inv]
  · obtain ⟨u, v, huv⟩ := exists_pair_ne G
    obtain ⟨w, _⟩ :=
      (supportGraph_connected_of_isIrreducible hSymm hIrr).exists_walk_length_eq_dist u v
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ y _ hxy _ =>
      have hmem : y - u ∈ S := by
        by_contra hnot
        have h0 : cayleyWalkMatrix S u y = 0 := by simp [cayleyWalkMatrix_apply, hnot]
        linarith [hxy.2]
      have hinv := inv_le_sparsity_of_adj hxy
      rwa [cayleyWalkMatrix_apply, ite_eq_left hmem, inv_inv] at hinv

/-- **Cutoff on deterministic abelian Cayley graphs (ratio cutoff)**: simple random walks on a
sequence of connected symmetric finite abelian Cayley graphs $\mathrm{Cay}(G_n, S_n)$ with
$|G_n| \ge 3$ exhibit ratio cutoff whenever
$t_{\mathrm{rel}} \ll (\log |G_n|)^{1/2} / (\log |S_n|)^{3/2}$. -/
theorem hasRatioCutoff_cayleyWalkMatrix {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)] {S : ∀ n, Finset (G n)}
    (hcard : ∀ n, 3 ≤ Fintype.card (G n)) (hSsymm : ∀ n, ∀ s ∈ S n, -s ∈ S n)
    (hgen : ∀ n, AddSubgroup.closure ((S n : Set (G n))) = ⊤)
    (hexp : Tendsto (fun n ↦ (Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
        (Real.log ((S n).card : ℝ)) ^ ((3 : ℝ) / 2)) /
        (relaxTime (cayleyWalkMatrix (S n))) (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹))
      atTop atTop) :
    HasRatioCutoff (fun n ↦ cayleyWalkMatrix (S n))
      (fun n _ ↦ (Fintype.card (G n) : ℝ)⁻¹) := by
  have hSne : ∀ n, (S n).Nonempty := fun n ↦
    Finset.card_pos.mp
      (by have := two_le_card_of_symm_closure_eq_top (hcard n) (hSsymm n) (hgen n); omega)
  have hIrr : ∀ n, (cayleyWalkMatrix (S n)).IsIrreducible := fun n ↦
    isIrreducible_cayleyWalkMatrix_of_closure_eq_top (by have := hcard n; omega) (hSsymm n) (hgen n)
  have hπ : ∀ n, IsProbDist (fun _ : G n ↦ (Fintype.card (G n) : ℝ)⁻¹) := fun n ↦
    ⟨fun _ ↦ by positivity, by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by have := hcard n; omega))]⟩
  refine hasRatioCutoff_of_relaxTime_ll_sqrt_log_card_div_log_sparsity hcard
    (fun n ↦ hasSymmSupport_cayleyWalkMatrix (hSsymm n))
    (fun n ↦ isStochasticMatrix_cayleyWalkMatrix (hSne n))
    hIrr
    (fun n ↦ hasNonnegCurvature_cayleyWalkMatrix (hSsymm n) (hSne n) (hIrr n))
    hπ
    (fun n ↦ isStationaryMeasure_uniform_cayleyWalkMatrix (hSsymm n) (hSne n)) ?_
  exact hexp.congr fun n ↦ by
    rw [sparsity_cayleyWalkMatrix_eq_card (by have := hcard n; omega) (hSsymm n) (hIrr n)]

/-- **Cutoff on deterministic abelian Cayley graphs (continuous-time cutoff)**: simple random walks
on a sequence of connected symmetric finite abelian Cayley graphs $\mathrm{Cay}(G_n, S_n)$ with
$|G_n| \ge 3$ and $t_{\mathrm{rel}} \ll (\log |G_n|)^{1/2} / (\log |S_n|)^{3/2}$ exhibit
continuous-time cutoff at scale $t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_cayleyWalkMatrix {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)] {S : ∀ n, Finset (G n)}
    (hcard : ∀ n, 3 ≤ Fintype.card (G n)) (hSsymm : ∀ n, ∀ s ∈ S n, -s ∈ S n)
    (hgen : ∀ n, AddSubgroup.closure ((S n : Set (G n))) = ⊤)
    (hexp : Tendsto (fun n ↦ (Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
        (Real.log ((S n).card : ℝ)) ^ ((3 : ℝ) / 2)) /
        (relaxTime (cayleyWalkMatrix (S n))) (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹))
      atTop atTop) :
    HasContCutoff (fun n t ↦ (cayleyWalkMatrix (S n) - 1).ctmcMaxTvDist
        (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) t)
      (fun n ↦ (cayleyWalkMatrix (S n) - 1).ctmcMixingTime
        (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 / 4)) := by
  have hSne : ∀ n, (S n).Nonempty := fun n ↦
    Finset.card_pos.mp
      (by have := two_le_card_of_symm_closure_eq_top (hcard n) (hSsymm n) (hgen n); omega)
  have hIrr : ∀ n, (cayleyWalkMatrix (S n)).IsIrreducible := fun n ↦
    isIrreducible_cayleyWalkMatrix_of_closure_eq_top (by have := hcard n; omega) (hSsymm n) (hgen n)
  have hπ : ∀ n, IsProbDist (fun _ : G n ↦ (Fintype.card (G n) : ℝ)⁻¹) := fun n ↦
    ⟨fun _ ↦ by positivity, by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by have := hcard n; omega))]⟩
  exact hasContCutoff_of_hasRatioCutoff
    (fun n ↦ isStochasticMatrix_cayleyWalkMatrix (hSne n)) hIrr hπ
    (fun n ↦ isStationaryMeasure_uniform_cayleyWalkMatrix (hSsymm n) (hSne n))
    (hasRatioCutoff_cayleyWalkMatrix hcard hSsymm hgen hexp)

end DeterministicAbelianCayley

/-! ### 2. Cutoff on almost all abelian Cayley graphs and intended-domain witness -/

section RandomAbelianCayley

private lemma relaxTime_cayleyWalkMatrix_le_of_isGood {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : 3 ≤ Fintype.card G) {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 < a)
    {z : Fin d → G} (hz : IsGoodRandomCayleyTuple a z) :
    (relaxTime (cayleyWalkMatrix (symmGenFinset z))) (fun _ ↦ (Fintype.card G : ℝ)⁻¹) ≤
      2 / randomCayleyEta a := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : MeasurableSpace G := ⊤
  have hSne := hz.nonempty_symmGenFinset hd
  have hSsymm := hz.symm_symmGenFinset
  have hη_pos := randomCayleyEta_pos ha
  have hπ : IsProbDist (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) :=
    ⟨fun _ ↦ by positivity, by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]⟩
  have hP := isStochasticMatrix_cayleyWalkMatrix hSne
  have hstat := isStationaryMeasure_uniform_cayleyWalkMatrix hSsymm hSne
  have hinv := invariant_toMarkovKernel_probDistMeasure hP hπ hstat
  have hpoinc : ∀ f : G → ℝ, (randomCayleyEta a / 2) *
      expectedVar (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) f ≤
      (dirichletForm (cayleyWalkMatrix (symmGenFinset z)))
        (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) f := fun f ↦ by
    have hraw := cayleyWalkMatrix_poincare_of_forall_cayleyCharGap_ge hSsymm hSne
      (fun χ hχ ↦ hz.half_randomCayleyEta_le_cayleyCharGap hd ha hχ) f
    have hvar_eq : expectedVar (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) f =
        (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, (f x - (Fintype.card G : ℝ)⁻¹ * ∑ y : G, f y) ^ 2 := by
      rw [expectedVar_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum]
    have hdir_eq : (dirichletForm (cayleyWalkMatrix (symmGenFinset z)))
        (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) f =
        (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, ∑ y : G, cayleyWalkMatrix (symmGenFinset z) x y * (f y - f x) ^ 2 := by
      rw [dirichletForm_def]
      simp only [carreDuChamp_apply]
      calc ∑ x : G, (Fintype.card G : ℝ)⁻¹ *
              ((1 / 2 : ℝ) * ∑ y : G, cayleyWalkMatrix (symmGenFinset z) x y *
                (f y - f x) * (f y - f x))
          = ∑ x : G, ((1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹) *
              ∑ y : G, cayleyWalkMatrix (symmGenFinset z) x y * (f y - f x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [show (Fintype.card G : ℝ)⁻¹ * ((1 / 2 : ℝ) *
                ∑ y : G, cayleyWalkMatrix (symmGenFinset z) x y * (f y - f x) * (f y - f x)) =
                ((1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹) *
                ∑ y : G, cayleyWalkMatrix (symmGenFinset z) x y * (f y - f x) * (f y - f x) by ring]
            congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
              ∑ x : G, ∑ y : G, cayleyWalkMatrix (symmGenFinset z) x y * (f y - f x) ^ 2 :=
            (Finset.mul_sum ..).symm
    rw [hvar_eq, hdir_eq]; exact hraw
  have hex : ∃ f : G → ℝ, 0 < expectedVar (fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) f := by
    obtain ⟨x₀, x₁, hxne⟩ := exists_pair_ne G
    refine ⟨fun x ↦ if x = x₀ then 1 else 0, ?_⟩
    rw [expectedVar_eq_sub_sq hπ]
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card G by omega)
    have hG2 : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast (show 2 ≤ Fintype.card G by omega)
    have hmean : ∑ x : G, (Fintype.card G : ℝ)⁻¹ * (if x = x₀ then (1 : ℝ) else 0) =
        (Fintype.card G : ℝ)⁻¹ := by simp
    have hsq : ∑ x : G, (Fintype.card G : ℝ)⁻¹ * (if x = x₀ then (1 : ℝ) else 0) ^ 2 =
        (Fintype.card G : ℝ)⁻¹ := by simp
    rw [hmean, hsq]
    have hinv_lt : (Fintype.card G : ℝ)⁻¹ < 1 := (inv_lt_one₀ hGpos).mpr (by linarith)
    nlinarith [inv_pos.mpr hGpos]
  have hgap_ge : randomCayleyEta a / 2 ≤
      (spectralGap (cayleyWalkMatrix (symmGenFinset z))) (fun _ ↦ (Fintype.card G : ℝ)⁻¹) := by
    rw [spectralGap_eq_kernel_spectralGap hP hπ hstat,
      hinv.le_spectralGap_iff_isPoincareConstant (by
        simpa only [expectedVar_eq_kernel_stationaryVar hπ] using hex),
      Kernel.isPoincareConstant_iff]
    intro f
    rw [← expectedVar_eq_kernel_stationaryVar hπ,
      ← dirichletForm_eq_kernel_dirichletEnergy hP hπ hstat]
    exact hpoinc f
  rw [relaxTime_def, show 2 / randomCayleyEta a = (randomCayleyEta a / 2)⁻¹ by
    field_simp [hη_pos.ne']]
  exact inv_anti₀ (half_pos hη_pos) hgap_ge

private lemma pos_of_mul_logb_le {N : ℕ} (hN : 3 ≤ N) {d : ℕ} {a : ℝ} (ha : 1 < a)
    (hd : a * Real.logb 2 (N : ℝ) ≤ (d : ℝ)) : 0 < d := by
  have hlogb : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < N by omega))
  exact_mod_cast (lt_of_lt_of_le (mul_pos (by linarith) hlogb) hd)

private lemma closure_symmGenFinset_eq_top_of_isGood {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 < a) {z : Fin d → G}
    (hz : IsGoodRandomCayleyTuple a z) :
    AddSubgroup.closure ((symmGenFinset z : Set G)) = ⊤ :=
  addSubgroup_closure_eq_top_of_forall_char_sum_lt (hz.nonempty_symmGenFinset hd) fun χ hχ ↦ by
    have hg := hz.half_randomCayleyEta_le_cayleyCharGap hd ha hχ
    have hη := randomCayleyEta_pos ha
    rw [cayleyCharGap_def] at hg; linarith

private lemma tendsto_expansion_ratio_of_isGood {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard_top : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop)
    {d : ℕ → ℕ} {a : ℝ} (ha : 1 < a)
    (hd_lo : ∀ n, a * Real.logb 2 (Fintype.card (G n) : ℝ) ≤ (d n : ℝ))
    (hd_hi : Tendsto (fun n ↦ Real.log (d n : ℝ) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {z : ∀ n, Fin (d n) → G n} (hgood : ∀ n, IsGoodRandomCayleyTuple a (z n))
    (hcard3 : ∀ n, 3 ≤ Fintype.card (G n)) :
    Tendsto (fun n ↦ (Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
        (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2)) /
        (relaxTime (cayleyWalkMatrix (symmGenFinset (z n))))
          (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹)) atTop atTop := by
  have hd_pos : ∀ n, 0 < d n := fun n ↦ pos_of_mul_logb_le (hcard3 n) ha (hd_lo n)
  have hIrr : ∀ n, (cayleyWalkMatrix (symmGenFinset (z n))).IsIrreducible := fun n ↦
    (hgood n).isIrreducible_cayleyWalkMatrix (hd_pos n) ha
  have hgen : ∀ n, AddSubgroup.closure ((symmGenFinset (z n) : Set (G n))) = ⊤ := fun n ↦
    closure_symmGenFinset_eq_top_of_isGood (hd_pos n) ha (hgood n)
  have hη_pos := randomCayleyEta_pos ha
  have hlogN_top : Tendsto (fun n ↦ Real.log (Fintype.card (G n) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard_top)
  have hlog2d_zero : Tendsto (fun n ↦ Real.log (2 * (d n : ℝ)) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.log 2 /
        (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlogN_top)
    have hsum := h1.add hd_hi; rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    have hd_rpos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hd_pos n)
    rw [Real.log_mul two_ne_zero hd_rpos.ne', add_div]
  have hratio_zero : Tendsto (fun n ↦ (Real.log (2 * (d n : ℝ)) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) 0 :=
      Real.continuousAt_rpow_const 0 ((3 : ℝ) / 2) (Or.inr (by norm_num))
    have hcomp := hcont.tendsto.comp hlog2d_zero
    rw [Real.zero_rpow (by norm_num)] at hcomp
    exact hcomp
  have hwithin : Tendsto (fun n ↦
      (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2) /
        Real.sqrt (Real.log (Fintype.card (G n) : ℝ))) atTop (𝓝[>] 0) := by
    have hpos_ev : ∀ n, 0 < (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2) /
        Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) := fun n ↦ by
      have hS2 :=
        two_le_card_of_symm_closure_eq_top (hcard3 n) (hgood n).symm_symmGenFinset (hgen n)
      have hlogS : 0 < Real.log ((symmGenFinset (z n)).card : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < (symmGenFinset (z n)).card by omega))
      have hlogN : 0 < Real.log (Fintype.card (G n) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < Fintype.card (G n) by have := hcard3 n; omega))
      exact div_pos (Real.rpow_pos_of_pos hlogS _) (Real.sqrt_pos.mpr hlogN)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hpos_ev)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_zero
      (Eventually.of_forall fun n ↦ (hpos_ev n).le) (Eventually.of_forall fun n ↦ ?_)
    have hlogN_pos : 0 < Real.log (Fintype.card (G n) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < Fintype.card (G n) by have := hcard3 n; omega))
    have hS2 := two_le_card_of_symm_closure_eq_top (hcard3 n) (hgood n).symm_symmGenFinset (hgen n)
    have hS_le : ((symmGenFinset (z n)).card : ℝ) ≤ 2 * (d n : ℝ) := by
      exact_mod_cast (hgood n).card_symmGenFinset_bounds.2
    have hlogS_le : Real.log ((symmGenFinset (z n)).card : ℝ) ≤ Real.log (2 * (d n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < (symmGenFinset (z n)).card by omega)) hS_le
    have hlogS_nn : 0 ≤ Real.log ((symmGenFinset (z n)).card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ (symmGenFinset (z n)).card by omega))
    have hden_eq : ((Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
        Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) := by
      rw [← Real.rpow_mul hlogN_pos.le, Real.sqrt_eq_rpow]; norm_num
    rw [Real.div_rpow (hlogS_nn.trans hlogS_le) (Real.rpow_nonneg hlogN_pos.le _), hden_eq]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hlogS_nn hlogS_le (by norm_num)) (Real.sqrt_nonneg _)
  have hmain_top : Tendsto (fun n ↦ Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
      (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hwithin).congr fun n ↦ inv_div _ _
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (Tendsto.const_mul_atTop (half_pos hη_pos) hmain_top)
  have htrel_le := relaxTime_cayleyWalkMatrix_le_of_isGood (hcard3 n) (hd_pos n) ha (hgood n)
  have htrel_pos := relaxTime_pos_of_isIrreducible
    (isStochasticMatrix_cayleyWalkMatrix ((hgood n).nonempty_symmGenFinset (hd_pos n))) (hIrr n)
    ⟨fun _ ↦ by positivity, by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by have := hcard3 n; omega))]⟩
    (isStationaryMeasure_uniform_cayleyWalkMatrix (hgood n).symm_symmGenFinset
      ((hgood n).nonempty_symmGenFinset (hd_pos n)))
  have hnum_nn : 0 ≤ Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
      (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hS2 := two_le_card_of_symm_closure_eq_top (hcard3 n) (hgood n).symm_symmGenFinset (hgen n)
    have hlogS : 0 ≤ Real.log ((symmGenFinset (z n)).card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ (symmGenFinset (z n)).card by omega))
    exact div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hlogS _)
  calc randomCayleyEta a / 2 * (Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
          (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2))
      = (Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
          (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2)) /
          (2 / randomCayleyEta a) := by field_simp [hη_pos.ne']
    _ ≤ (Real.sqrt (Real.log (Fintype.card (G n) : ℝ)) /
          (Real.log ((symmGenFinset (z n)).card : ℝ)) ^ ((3 : ℝ) / 2)) /
          (relaxTime (cayleyWalkMatrix (symmGenFinset (z n))))
            (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) :=
        div_le_div_of_nonneg_left hnum_nn htrel_pos htrel_le

/-- **High-probability good-generator convergence**: for a sequence of finite abelian groups $G_n$
with $|G_n| \to \infty$, oversampling factor $a > 1$, and degrees $d_n \ge a \log_2 |G_n|$ with
$\log d_n \ll (\log |G_n|)^{1/3}$, the uniform probability that $z \in G_n^{d_n}$ satisfies
`IsGoodRandomCayleyTuple a z` converges to $1$. -/
theorem tendsto_prob_isGoodRandomCayleyTuple_one {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] (hcard_top : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop)
    {d : ℕ → ℕ} {a : ℝ} (ha : 1 < a)
    (hd_lo : ∀ n, a * Real.logb 2 (Fintype.card (G n) : ℝ) ≤ (d n : ℝ))
    (hd_hi : Tendsto (fun n ↦ Real.log (d n : ℝ) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    [∀ n, DecidablePred fun z : Fin (d n) → G n ↦ IsGoodRandomCayleyTuple a z] :
    Tendsto (fun n ↦ ((Finset.univ.filter fun z : Fin (d n) → G n ↦
        IsGoodRandomCayleyTuple a z).card : ℝ) / ((Fintype.card (G n) : ℝ) ^ (d n)))
      atTop (𝓝 1) := by
  have hcard_real : Tendsto (fun n ↦ (Fintype.card (G n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hcard_top
  have hlogN : Tendsto (fun n ↦ Real.log (Fintype.card (G n) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcard_real
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogbN : Tendsto (fun n ↦ Real.logb 2 (Fintype.card (G n) : ℝ)) atTop atTop := by
    simp only [Real.logb]
    exact Tendsto.atTop_div_const hlog2 hlogN
  obtain ⟨hr_pos, hr_lt1⟩ := two_mul_randomCayleyRho_rpow_lt_one ha
  have hterm1 : Tendsto (fun n ↦
      (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card (G n) : ℝ))) atTop (𝓝 0) := by
    have hlog_neg : Real.log (2 * (randomCayleyRho a) ^ a) < 0 := Real.log_neg hr_pos hr_lt1
    have hrew : ∀ n, (2 * (randomCayleyRho a) ^ a) ^ (Real.logb 2 (Fintype.card (G n) : ℝ)) =
        Real.exp (Real.log (2 * (randomCayleyRho a) ^ a) *
          Real.logb 2 (Fintype.card (G n) : ℝ)) := fun n ↦ by
      rw [Real.rpow_def_of_pos hr_pos]
    simp_rw [hrew]
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlog_neg hlogbN)
  have hterm2 : Tendsto (fun n ↦ ((d n : ℝ) ^ 2) / (Fintype.card (G n) : ℝ)) atTop (𝓝 0) := by
    have hexp_atBot : Tendsto (fun n ↦ 2 * Real.log (d n : ℝ) -
        Real.log (Fintype.card (G n) : ℝ)) atTop atBot := by
      have hdiff : Tendsto (fun n ↦ -(Real.log (Fintype.card (G n) : ℝ) / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const zero_lt_two hlogN)
      refine tendsto_atBot_mono' atTop ?_ hdiff
      filter_upwards [hlogN.eventually (eventually_ge_atTop (8 : ℝ)),
        hd_hi.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hlog8 hhi
      have hlog_pos : 0 < Real.log (Fintype.card (G n) : ℝ) := by linarith
      have hrpow_pos : 0 < (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos hlog_pos _
      have hlogd_le : Real.log (d n : ℝ) ≤
          (1 / 4) * (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3) :=
        ((div_lt_iff₀ hrpow_pos).mp hhi).le
      have hrpow_le : (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3) ≤
          Real.log (Fintype.card (G n) : ℝ) := by
        calc (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)
            ≤ (Real.log (Fintype.card (G n) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log (Fintype.card (G n) : ℝ) := Real.rpow_one _
      linarith
    have hzero := Real.tendsto_exp_atBot.comp hexp_atBot
    refine hzero.congr' ?_
    filter_upwards [hcard_top.eventually (eventually_ge_atTop 2)] with n hG2
    have hG_pos : (0 : ℝ) < (Fintype.card (G n) : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card (G n) by omega)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := by
      have hlogb_pos : 0 < Real.logb 2 (Fintype.card (G n) : ℝ) :=
        Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < Fintype.card (G n) by omega))
      linarith [hd_lo n, mul_pos (by linarith : (0 : ℝ) < a) hlogb_pos]
    dsimp only [Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log hG_pos, show 2 * Real.log (d n : ℝ) =
        ((2 : ℕ) : ℝ) * Real.log (d n : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hd_pos]
  have hbad_zero : Tendsto (fun n ↦
      ((Finset.univ.filter fun z : Fin (d n) → G n ↦ ¬ IsGoodRandomCayleyTuple a z).card : ℝ) /
        ((Fintype.card (G n) : ℝ) ^ (d n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hterm1.add hterm2)
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [hcard_top.eventually (eventually_ge_atTop 2)] with n hG2
    exact card_filter_not_isGoodRandomCayleyTuple_div_le ha hG2 (hd_lo n)
  have hgood_eq : ∀ n, ((Finset.univ.filter fun z : Fin (d n) → G n ↦
        IsGoodRandomCayleyTuple a z).card : ℝ) / ((Fintype.card (G n) : ℝ) ^ (d n)) =
      1 - ((Finset.univ.filter fun z : Fin (d n) → G n ↦
        ¬ IsGoodRandomCayleyTuple a z).card : ℝ) / ((Fintype.card (G n) : ℝ) ^ (d n)) := fun n ↦ by
    have hcard_sum : ((Finset.univ.filter fun z : Fin (d n) → G n ↦
          IsGoodRandomCayleyTuple a z).card : ℝ) +
        ((Finset.univ.filter fun z : Fin (d n) → G n ↦
          ¬ IsGoodRandomCayleyTuple a z).card : ℝ) = (Fintype.card (G n) : ℝ) ^ (d n) := by
      have hnat := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (d n) → G n))) (p := IsGoodRandomCayleyTuple a)
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hnat
      exact_mod_cast hnat
    have hden_pos : 0 < (Fintype.card (G n) : ℝ) ^ (d n) :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
    field_simp [hden_pos.ne']
    linarith
  simp_rw [hgood_eq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero

/-- **Eventual good-sequence ratio cutoff on abelian Cayley graphs**: along any sequence of
generator tuples `z n` that eventually satisfy `IsGoodRandomCayleyTuple a (z n)` in the regime
$|G_n| \to \infty$, $d_n \ge a \log_2 |G_n|$, and $\log d_n \ll (\log |G_n|)^{1/3}$ ($a > 1$),
the symmetrized abelian Cayley random walks exhibit ratio cutoff. -/
theorem hasRatioCutoff_of_eventually_isGoodRandomCayleyTuple {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard_top : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop)
    {d : ℕ → ℕ} {a : ℝ} (ha : 1 < a)
    (hd_lo : ∀ n, a * Real.logb 2 (Fintype.card (G n) : ℝ) ≤ (d n : ℝ))
    (hd_hi : Tendsto (fun n ↦ Real.log (d n : ℝ) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {z : ∀ n, Fin (d n) → G n}
    (hgood : ∀ᶠ n in atTop, IsGoodRandomCayleyTuple a (z n)) :
    HasRatioCutoff (fun n ↦ cayleyWalkMatrix (symmGenFinset (z n)))
      (fun n _ ↦ (Fintype.card (G n) : ℝ)⁻¹) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hcard_top.eventually (eventually_ge_atTop 3)).and hgood)
  have hshift : Tendsto (fun k : ℕ ↦ k + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  have hcard3' : ∀ k, 3 ≤ Fintype.card (G (k + N₀)) :=
    fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hgood' : ∀ k, IsGoodRandomCayleyTuple a (z (k + N₀)) :=
    fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
  have hcard_top' : Tendsto (fun k ↦ Fintype.card (G (k + N₀))) atTop atTop :=
    hcard_top.comp hshift
  have hd_hi' : Tendsto (fun k ↦ Real.log (d (k + N₀) : ℝ) /
      (Real.log (Fintype.card (G (k + N₀)) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    hd_hi.comp hshift
  have hcut' : HasRatioCutoff (fun k ↦ cayleyWalkMatrix (symmGenFinset (z (k + N₀))))
      (fun k _ ↦ (Fintype.card (G (k + N₀)) : ℝ)⁻¹) :=
    hasRatioCutoff_cayleyWalkMatrix hcard3' (fun k ↦ (hgood' k).symm_symmGenFinset)
      (fun k ↦ closure_symmGenFinset_eq_top_of_isGood
        (pos_of_mul_logb_le (hcard3' k) ha (hd_lo (k + N₀))) ha (hgood' k))
      (tendsto_expansion_ratio_of_isGood (G := fun k ↦ G (k + N₀)) (d := fun k ↦ d (k + N₀))
        hcard_top' ha (fun k ↦ hd_lo (k + N₀)) hd_hi' hgood' hcard3')
  intro ε hε0 hε1
  exact (tendsto_add_atTop_iff_nat N₀).mp (hcut' ε hε0 hε1)

/-- **Eventual good-sequence continuous-time cutoff on abelian Cayley graphs**: along any sequence
of generator tuples `z n` that eventually satisfy `IsGoodRandomCayleyTuple a (z n)` in the regime
$|G_n| \to \infty$, $d_n \ge a \log_2 |G_n|$, and $\log d_n \ll (\log |G_n|)^{1/3}$ ($a > 1$),
the symmetrized abelian Cayley random walks exhibit continuous-time cutoff at scale
$t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_of_eventually_isGoodRandomCayleyTuple {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard_top : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop)
    {d : ℕ → ℕ} {a : ℝ} (ha : 1 < a)
    (hd_lo : ∀ n, a * Real.logb 2 (Fintype.card (G n) : ℝ) ≤ (d n : ℝ))
    (hd_hi : Tendsto (fun n ↦ Real.log (d n : ℝ) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {z : ∀ n, Fin (d n) → G n}
    (hgood : ∀ᶠ n in atTop, IsGoodRandomCayleyTuple a (z n)) :
    HasContCutoff (fun n t ↦ (cayleyWalkMatrix (symmGenFinset (z n)) - 1).ctmcMaxTvDist
        (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) t)
      (fun n ↦ (cayleyWalkMatrix (symmGenFinset (z n)) - 1).ctmcMixingTime
        (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 / 4)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hcard_top.eventually (eventually_ge_atTop 3)).and hgood)
  have hshift : Tendsto (fun k : ℕ ↦ k + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  have hcard3' : ∀ k, 3 ≤ Fintype.card (G (k + N₀)) :=
    fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hgood' : ∀ k, IsGoodRandomCayleyTuple a (z (k + N₀)) :=
    fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
  have hcard_top' : Tendsto (fun k ↦ Fintype.card (G (k + N₀))) atTop atTop :=
    hcard_top.comp hshift
  have hd_hi' : Tendsto (fun k ↦ Real.log (d (k + N₀) : ℝ) /
      (Real.log (Fintype.card (G (k + N₀)) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    hd_hi.comp hshift
  have hcont' : HasContCutoff
      (fun k t ↦ (cayleyWalkMatrix (symmGenFinset (z (k + N₀))) - 1).ctmcMaxTvDist
        (fun _ ↦ (Fintype.card (G (k + N₀)) : ℝ)⁻¹) t)
      (fun k ↦ (cayleyWalkMatrix (symmGenFinset (z (k + N₀))) - 1).ctmcMixingTime
        (fun _ ↦ (Fintype.card (G (k + N₀)) : ℝ)⁻¹) (1 / 4)) :=
    hasContCutoff_cayleyWalkMatrix hcard3' (fun k ↦ (hgood' k).symm_symmGenFinset)
      (fun k ↦ closure_symmGenFinset_eq_top_of_isGood
        (pos_of_mul_logb_le (hcard3' k) ha (hd_lo (k + N₀))) ha (hgood' k))
      (tendsto_expansion_ratio_of_isGood (G := fun k ↦ G (k + N₀)) (d := fun k ↦ d (k + N₀))
        hcard_top' ha (fun k ↦ hd_lo (k + N₀)) hd_hi' hgood' hcard3')
  refine ⟨(tendsto_add_atTop_iff_nat N₀).mp hcont'.1,
    fun ε hε ↦ (tendsto_add_atTop_iff_nat N₀).mp (hcont'.2.1 ε hε),
    fun ε hε0 hε1 ↦ (tendsto_add_atTop_iff_nat N₀).mp (hcont'.2.2 ε hε0 hε1)⟩

/-- **Finitary uniform-measure with-high-probability cutoff on abelian Cayley graphs**: for every
$\varepsilon \in (0, 1)$ and $\delta > 0$, in the regime $|G_n| \to \infty$,
$d_n \ge a \log_2 |G_n|$, and $\log d_n \ll (\log |G_n|)^{1/3}$ ($a > 1$), the uniform probability
over $z \in G_n^{d_n}$ that `cayleyWalkMatrix (symmGenFinset z)` is irreducible and satisfies
$|t_{\mathrm{mix}}(1 - \varepsilon) / t_{\mathrm{mix}}(\varepsilon) - 1| \le \delta$ tends to $1$
as $n \to \infty$. -/
theorem tendsto_prob_good_and_cutoff_ratio_one {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard_top : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop)
    {d : ℕ → ℕ} {a : ℝ} (ha : 1 < a)
    (hd_lo : ∀ n, a * Real.logb 2 (Fintype.card (G n) : ℝ) ≤ (d n : ℝ))
    (hd_hi : Tendsto (fun n ↦ Real.log (d n : ℝ) /
      (Real.log (Fintype.card (G n) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    [∀ n, DecidablePred fun z : Fin (d n) → G n ↦
      (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
        |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
            (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
          (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
            (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ] :
    Tendsto (fun n ↦ ((Finset.univ.filter fun z : Fin (d n) → G n ↦
        (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
          |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
              (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
            (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
              (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ).card : ℝ) /
        ((Fintype.card (G n) : ℝ) ^ (d n))) atTop (𝓝 1) := by
  classical
  have hgood_prob := tendsto_prob_isGoodRandomCayleyTuple_one hcard_top ha hd_lo hd_hi
  let Pgood (n : ℕ) (z : Fin (d n) → G n) : Prop :=
    (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
      |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
          (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
        (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
          (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ
  have hev_all : ∀ᶠ n in atTop, ∀ z : Fin (d n) → G n, IsGoodRandomCayleyTuple a z → Pgood n z := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ n in atTop, 3 ≤ Fintype.card (G n) ∧ ∃ z : Fin (d n) → G n,
        IsGoodRandomCayleyTuple a z ∧ ¬ Pgood n z := by
      have h1 := hnot.and_eventually (hcard_top.eventually (eventually_ge_atTop 3))
      refine h1.mono fun n ⟨hn, h3⟩ ↦ ⟨h3, ?_⟩
      obtain ⟨z, hzb⟩ := not_forall.mp hn
      obtain ⟨hzg, hzbad⟩ := Classical.not_imp.mp hzb
      exact ⟨z, hzg, hzbad⟩
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
    let zφ : ∀ k, Fin (d (φ k)) → G (φ k) := fun k ↦ (hφ_prop k).2.choose
    have hzφ_good : ∀ k, IsGoodRandomCayleyTuple a (zφ k) := fun k ↦ (hφ_prop k).2.choose_spec.1
    have hzφ_bad : ∀ k, ¬ Pgood (φ k) (zφ k) := fun k ↦ (hφ_prop k).2.choose_spec.2
    have hcut_sub := hasRatioCutoff_of_eventually_isGoodRandomCayleyTuple
      (G := fun k ↦ G (φ k)) (d := fun k ↦ d (φ k))
      (hcard_top.comp hφ_mono.tendsto_atTop) ha (fun k ↦ hd_lo (φ k))
      (hd_hi.comp hφ_mono.tendsto_atTop) (Eventually.of_forall hzφ_good)
    have hlim := hcut_sub ε hε0 hε1
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    have hball : |(cayleyWalkMatrix (symmGenFinset (zφ K)) - 1).ctmcMixingTime
        (fun _ ↦ (Fintype.card (G (φ K)) : ℝ)⁻¹) (1 - ε) /
        (cayleyWalkMatrix (symmGenFinset (zφ K)) - 1).ctmcMixingTime
          (fun _ ↦ (Fintype.card (G (φ K)) : ℝ)⁻¹) ε - 1| ≤ δ := by
      simpa only [Real.dist_eq] using (hK K le_rfl).le
    have h3K : 3 ≤ Fintype.card (G (φ K)) := (hφ_prop K).1
    have hdK : 0 < d (φ K) := pos_of_mul_logb_le h3K ha (hd_lo (φ K))
    have hIrr_K := (hzφ_good K).isIrreducible_cayleyWalkMatrix hdK ha
    exact hzφ_bad K ⟨hIrr_K, hball⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood_prob tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_all] with n hn
    have hsub : (Finset.univ.filter fun z : Fin (d n) → G n ↦ IsGoodRandomCayleyTuple a z) ⊆
        Finset.univ.filter fun z : Fin (d n) → G n ↦
          (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
            |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
                (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
              (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
                (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ := fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hn z (Finset.mem_filter.mp hz).2⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  · refine Eventually.of_forall fun n ↦ ?_
    have hcard_le : ((Finset.univ.filter fun z : Fin (d n) → G n ↦
        (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
          |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
              (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
            (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
              (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ).card : ℝ) ≤
        (Fintype.card (G n) : ℝ) ^ (d n) := by
      have hnat : (Finset.univ.filter fun z : Fin (d n) → G n ↦
          (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
            |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
                (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
              (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
                (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ).card ≤
          (Fintype.card (G n)) ^ (d n) := by
        simpa [Fintype.card_pi] using Finset.card_le_univ
          (Finset.univ.filter fun z : Fin (d n) → G n ↦
            (cayleyWalkMatrix (symmGenFinset z)).IsIrreducible ∧
              |(cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
                  (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) (1 - ε) /
                (cayleyWalkMatrix (symmGenFinset z) - 1).ctmcMixingTime
                  (fun _ ↦ (Fintype.card (G n) : ℝ)⁻¹) ε - 1| ≤ δ)
      exact_mod_cast hnat
    exact (div_le_one (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)).mpr hcard_le

/-- **Intended-domain abelian Cayley expander witness**: there exists an explicit shift
$M_0 \in \mathbb{N}$ and a sequence of symmetric generating sets
$S_k \subseteq (\mathbb{Z}/2\mathbb{Z})^{M_0 + k + 3}$ whose abelian Cayley random walks
simultaneously satisfy $|G_k| \ge 3$, irreducibility, non-negative curvature, and the expansion
condition $t_{\mathrm{rel}} \ll (\log |G_k|)^{1/2} / (\log |S_k|)^{3/2}$, and exhibit both ratio
cutoff and continuous-time cutoff. -/
theorem exists_abelian_cayley_expander_family_satisfying_all_hypotheses :
    ∃ (M₀ : ℕ) (S : ∀ k, Finset (Fin (M₀ + k + 3) → ZMod 2))
      (hSsymm : ∀ k, ∀ s ∈ S k, -s ∈ S k),
      let G : ℕ → Type := fun k ↦ Fin (M₀ + k + 3) → ZMod 2
      let P : ∀ k, Matrix (G k) (G k) ℝ := fun k ↦ cayleyWalkMatrix (S k)
      let π : ∀ k, G k → ℝ := fun k _ ↦ (Fintype.card (G k) : ℝ)⁻¹
      (∀ k, 3 ≤ Fintype.card (G k)) ∧
      (∀ k, AddSubgroup.closure ((S k : Set (G k))) = ⊤) ∧
      (∀ k, IsStochasticMatrix (P k)) ∧
      (∀ k, (P k).IsIrreducible) ∧
      (∀ k, (HasNonnegCurvature (P k)) (hasSymmSupport_cayleyWalkMatrix (hSsymm k))) ∧
      Tendsto (fun k ↦ (Real.sqrt (Real.log (Fintype.card (G k) : ℝ)) /
          (Real.log ((S k).card : ℝ)) ^ ((3 : ℝ) / 2)) / (relaxTime (P k)) (π k))
        atTop atTop ∧
      HasRatioCutoff P π ∧
      HasContCutoff (fun k t ↦ (P k - 1).ctmcMaxTvDist (π k) t)
        (fun k ↦ (P k - 1).ctmcMixingTime (π k) (1 / 4)) := by
  classical
  let G0 : ℕ → Type := fun m ↦ Fin (m + 3) → ZMod 2
  let d0 : ℕ → ℕ := fun m ↦ 2 * (m + 3)
  have hcard_eq : ∀ m, Fintype.card (G0 m) = 2 ^ (m + 3) := fun m ↦ by
    simp [G0, ZMod.card]
  have hcard_top : Tendsto (fun m ↦ Fintype.card (G0 m)) atTop atTop := by
    simp_rw [hcard_eq]
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ ?_⟩
    have hpow : b ≤ 2 ^ b := (Nat.lt_pow_self one_lt_two).le
    exact hpow.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd_lo : ∀ m, (2 : ℝ) * Real.logb 2 (Fintype.card (G0 m) : ℝ) ≤ (d0 m : ℝ) := fun m ↦ by
    rw [hcard_eq m, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
    simp [d0]
  have hd_hi : Tendsto (fun m ↦ Real.log (d0 m : ℝ) /
      (Real.log (Fintype.card (G0 m) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnat_top : Tendsto (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have hlittle :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun m : ℕ ↦ Real.log ((m + 3 : ℕ) : ℝ) /
        (((m + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := hlittle.comp hnat_top
    have h2 : Tendsto (fun m : ℕ ↦
        Real.log 2 / (((m + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnat_top)
    have hcomb := ((h2.add h1).div_const ((Real.log 2) ^ ((1 : ℝ) / 3)))
    rw [zero_add, zero_div] at hcomb
    refine hcomb.congr fun m ↦ ?_
    have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hcard_eq m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Real.mul_rpow hm3.le hlog2.le]
    simp only [d0, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hm3.ne']
    ring
  have hprob := tendsto_prob_isGoodRandomCayleyTuple_one (G := G0) (d := d0) (a := 2)
    hcard_top one_lt_two hd_lo hd_hi
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hprob.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hex_z : ∀ k, ∃ z : Fin (d0 (M₀ + k)) → G0 (M₀ + k), IsGoodRandomCayleyTuple 2 z :=
    fun k ↦ by
      have hpos := hM₀ (M₀ + k) (Nat.le_add_right M₀ k)
      have hcard_pos : 0 < (Finset.univ.filter fun z : Fin (d0 (M₀ + k)) → G0 (M₀ + k) ↦
          IsGoodRandomCayleyTuple 2 z).card := by
        by_contra h0
        have hzero : (Finset.univ.filter fun z : Fin (d0 (M₀ + k)) → G0 (M₀ + k) ↦
            IsGoodRandomCayleyTuple 2 z).card = 0 := by omega
        rw [hzero, Nat.cast_zero, zero_div] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  let z : ∀ k, Fin (d0 (M₀ + k)) → G0 (M₀ + k) := fun k ↦ (hex_z k).choose
  have hz_good : ∀ k, IsGoodRandomCayleyTuple 2 (z k) := fun k ↦ (hex_z k).choose_spec
  let S : ∀ k, Finset (Fin (M₀ + k + 3) → ZMod 2) := fun k ↦ symmGenFinset (z k)
  have hcard3 : ∀ k, 3 ≤ Fintype.card (G0 (M₀ + k)) := fun k ↦ by
    rw [hcard_eq]
    have h8 : 8 ≤ 2 ^ (M₀ + k + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (M₀ + k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hSsymm : ∀ k, ∀ s ∈ S k, -s ∈ S k := fun k ↦ (hz_good k).symm_symmGenFinset
  have hd_pos : ∀ k, 0 < d0 (M₀ + k) := fun k ↦ by dsimp only [d0]; omega
  have hSne : ∀ k, (S k).Nonempty := fun k ↦ (hz_good k).nonempty_symmGenFinset (hd_pos k)
  have hIrr : ∀ k, (cayleyWalkMatrix (S k)).IsIrreducible := fun k ↦
    (hz_good k).isIrreducible_cayleyWalkMatrix (hd_pos k) one_lt_two
  have hgen : ∀ k, AddSubgroup.closure ((S k : Set (G0 (M₀ + k)))) = ⊤ := fun k ↦
    addSubgroup_closure_eq_top_of_forall_char_sum_lt (hSne k) fun χ hχ ↦ by
      have hg := (hz_good k).half_randomCayleyEta_le_cayleyCharGap (hd_pos k) one_lt_two hχ
      have hη := randomCayleyEta_pos one_lt_two
      rw [cayleyCharGap_def] at hg; linarith
  have hshift : Tendsto (fun k : ℕ ↦ M₀ + k) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat M₀
  have hcard_top' : Tendsto (fun k ↦ Fintype.card (G0 (M₀ + k))) atTop atTop :=
    hcard_top.comp hshift
  have hd_hi' : Tendsto (fun k ↦ Real.log (d0 (M₀ + k) : ℝ) /
      (Real.log (Fintype.card (G0 (M₀ + k)) : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    hd_hi.comp hshift
  exact ⟨M₀, S, hSsymm, hcard3, hgen, fun k ↦ isStochasticMatrix_cayleyWalkMatrix (hSne k), hIrr,
    fun k ↦ hasNonnegCurvature_cayleyWalkMatrix (hSsymm k) (hSne k) (hIrr k),
    tendsto_expansion_ratio_of_isGood (G := fun k ↦ G0 (M₀ + k)) (d := fun k ↦ d0 (M₀ + k))
      hcard_top' one_lt_two (fun k ↦ hd_lo (M₀ + k)) hd_hi' hz_good hcard3,
    hasRatioCutoff_of_eventually_isGoodRandomCayleyTuple (G := fun k ↦ G0 (M₀ + k))
      (d := fun k ↦ d0 (M₀ + k)) hcard_top' one_lt_two (fun k ↦ hd_lo (M₀ + k)) hd_hi'
      (Eventually.of_forall hz_good),
    hasContCutoff_of_eventually_isGoodRandomCayleyTuple (G := fun k ↦ G0 (M₀ + k))
      (d := fun k ↦ d0 (M₀ + k)) hcard_top' one_lt_two (fun k ↦ hd_lo (M₀ + k)) hd_hi'
      (Eventually.of_forall hz_good)⟩

end RandomAbelianCayley


end Papers.arxiv_2102_05597
