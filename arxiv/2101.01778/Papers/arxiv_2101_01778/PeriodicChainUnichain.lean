module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs
public import «Papers».arxiv_2101_01778.FiniteChainEquilibrium
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Periodic Finite-Volume Markov Chains and Unichain Ergodicity

Row-stochasticity, unichain ergodicity (`Matrix.IsUnichain`), and cyclic shift invariance of the
unique stationary probability distribution $\pi^N$ for the periodic pattern $(A')^r B^s$ on
$\Sigma_N$ with transition matrix $\mathbf{P}_{A'}^r \mathbf{P}_B^s$, for all $N \ge 3$,
$r, s \ge 1$, and $p_0, p_1, p_2, p_3 \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2101_01778.isStochasticMatrix_transMatAPrime_pow`,
  `Papers.arxiv_2101_01778.isStochasticMatrix_transMatB_pow`,
  `Papers.arxiv_2101_01778.isStochasticMatrix_transMatAPrime_pow_mul_transMatB_pow`
- `Papers.arxiv_2101_01778.periodicTargetConfig`
- `Papers.arxiv_2101_01778.transMatAPrime_self_pos_of_adj_true_false`,
  `Papers.arxiv_2101_01778.transMatB_self_pos_iff_exists_rate_lt_one`
- `Papers.arxiv_2101_01778.isUnichain_transMatAPrime_pow_mul_transMatB_pow`
- `Papers.arxiv_2101_01778.stationary_periodic_comp_circSucc`,
  `Papers.arxiv_2101_01778.stationary_periodic_isProbDist`,
  `Papers.arxiv_2101_01778.stationary_periodic_isStationary`,
  `Papers.arxiv_2101_01778.stationary_periodic_unique`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 3
(lines 388–525, ``, ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Product stochasticity and matrix positivity helpers -/

section ProductStochasticity

/-- $\mathbf{P}_{A'}^r$ is row-stochastic on $\Sigma_N$ whenever $1 \le N$. -/
theorem isStochasticMatrix_transMatAPrime_pow {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    IsStochasticMatrix (transMatAPrime N ^ r) :=
  (isStochasticMatrix_transMatAPrime hN).pow r

/-- $\mathbf{P}_B^s$ is row-stochastic on $\Sigma_N$ whenever $1 \le N$ and $p_m \in [0, 1]$. -/
theorem isStochasticMatrix_transMatB_pow {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    IsStochasticMatrix (transMatB p N ^ s) :=
  (isStochasticMatrix_transMatB hp hN).pow s

/-- $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ is row-stochastic on $\Sigma_N$ whenever $1 \le N$ and
$p_m \in [0, 1]$. -/
theorem isStochasticMatrix_transMatAPrime_pow_mul_transMatB_pow {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (r s : ℕ) :
    IsStochasticMatrix (transMatAPrime N ^ r * transMatB p N ^ s) :=
  (isStochasticMatrix_transMatAPrime_pow hN r).mul (isStochasticMatrix_transMatB_pow hp hN s)

private theorem matrix_mul_pos_of_pos {S : Type*} [Fintype S] {M₁ M₂ : Matrix S S ℝ}
    (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂) {η ζ ξ : S}
    (h1 : 0 < M₁ η ζ) (h2 : 0 < M₂ ζ ξ) : 0 < (M₁ * M₂) η ξ := by
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hM₁.nonneg η ω) (hM₂.nonneg ω ξ))
    ⟨ζ, Finset.mem_univ ζ, mul_pos h1 h2⟩

private theorem matrix_pow_self_pos {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {η : S} (hself : 0 < M η η) (k : ℕ) :
    0 < (M ^ k) η η := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_apply_eq]; norm_num
  | succ k ih => rw [pow_succ]; exact matrix_mul_pos_of_pos (hM.pow k) hM ih hself

private theorem matrix_pow_step_self_pos {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {η ξ : S}
    (hstep : 0 < M η ξ) (hself : 0 < M ξ ξ) {k : ℕ} (hk : 1 ≤ k) : 0 < (M ^ k) η ξ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 1 + m := ⟨k - 1, by omega⟩
  rw [pow_add, pow_one]
  exact matrix_mul_pos_of_pos hM (hM.pow m) hstep (matrix_pow_self_pos hM hself m)

end ProductStochasticity

/-! ### Target configuration, circular distance, and configuration statistics -/

section TargetAndCircularDistance

/-- Target configuration for proving unichain reachability of $\mathbf{P}_{A'}^r \mathbf{P}_B^s$:
all-zeros when $p_0 < 1$, and single-$1$ at site $0$ when $p_0 = 1$. -/
def periodicTargetConfig (p : Fin 4 → ℝ) (N : ℕ) : PlayerSite N → Bool :=
  if p 0 < 1 then (fun _ ↦ false) else fun z ↦ decide (z.1 = 0)

/-- Definitional equality for `periodicTargetConfig`. -/
theorem periodicTargetConfig_def (p : Fin 4 → ℝ) (N : ℕ) :
    periodicTargetConfig p N =
      if p 0 < 1 then (fun _ ↦ false) else fun z ↦ decide (z.1 = 0) := by
  simp [periodicTargetConfig]

/-- Pointwise evaluation of `periodicTargetConfig`. -/
@[simp, grind =]
theorem periodicTargetConfig_apply (p : Fin 4 → ℝ) (N : ℕ) (z : PlayerSite N) :
    periodicTargetConfig p N z = if p 0 < 1 then false else decide (z.1 = 0) := by
  rw [periodicTargetConfig_def]; split_ifs <;> rfl

private def siteZero {N : ℕ} (hN : 1 ≤ N) : PlayerSite N :=
  ⟨0, (mem_playerFinset_iff N 0).mpr ⟨leftIndex_nonpos hN, rightIndex_nonneg hN⟩⟩

private def allFalse (N : ℕ) : PlayerSite N → Bool := fun _ ↦ false

private def singleOneConfig (N : ℕ) : PlayerSite N → Bool := fun z ↦ decide (z.1 = 0)

private def singleAt {N : ℕ} (x : PlayerSite N) : PlayerSite N → Bool := fun z ↦ decide (z = x)

private theorem singleAt_siteZero {N : ℕ} (hN : 1 ≤ N) :
    singleAt (siteZero hN) = singleOneConfig N := by
  ext z; simp [singleAt, singleOneConfig, siteZero, Subtype.ext_iff]

private def trueCount {N : ℕ} (η : PlayerSite N → Bool) : ℕ :=
  (Finset.univ.filter fun x : PlayerSite N ↦ η x = true).card

private theorem trueCount_eq_zero_iff {N : ℕ} (η : PlayerSite N → Bool) :
    trueCount η = 0 ↔ η = allFalse N := by
  unfold trueCount allFalse; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun z ↦ Bool.eq_false_iff.mpr fun hz ↦ h (Finset.mem_univ z) hz,
    fun h x _ ↦ by simp [h]⟩

private theorem trueCount_eq_one_iff {N : ℕ} (η : PlayerSite N → Bool) :
    trueCount η = 1 ↔ ∃ x : PlayerSite N, η = singleAt x := by
  unfold trueCount singleAt; rw [Finset.card_eq_one]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨x, by ext z; simp [hx]⟩⟩
  rintro ⟨x, hx⟩; refine ⟨x, funext fun z ↦ ?_⟩
  have hm : z ∈ Finset.univ.filter (fun y : PlayerSite N ↦ η y = true) ↔ z = x := by
    rw [hx, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  cases hz : η z <;> simp_all

private theorem trueCount_singleAt {N : ℕ} (x : PlayerSite N) : trueCount (singleAt x) = 1 :=
  (trueCount_eq_one_iff _).mpr ⟨x, rfl⟩

private theorem exists_true_of_one_le {N : ℕ} {η : PlayerSite N → Bool} (h1 : 1 ≤ trueCount η) :
    ∃ x : PlayerSite N, η x = true := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h1; exact ⟨x, (Finset.mem_filter.mp hx).2⟩

private theorem exists_false_of_lt {N : ℕ} (hN : 1 ≤ N) {η : PlayerSite N → Bool}
    (hlt : trueCount η < N) : ∃ z : PlayerSite N, η z = false := by
  by_contra hnone; push Not at hnone
  have hsub : Finset.univ.filter (fun x : PlayerSite N ↦ η x = true) = Finset.univ := by
    ext x; simp [Bool.eq_true_of_not_eq_false (hnone x)]
  unfold trueCount at hlt; rw [hsub, Finset.card_univ, card_playerSite hN] at hlt; omega

private theorem trueCount_flipAt_of_true {N : ℕ} {η : PlayerSite N → Bool} {x : PlayerSite N}
    (hx : η x = true) : trueCount (flipAt x η) = trueCount η - 1 := by
  unfold trueCount
  have hsub : (Finset.univ.filter fun y : PlayerSite N ↦ flipAt x η y = true) =
      (Finset.univ.filter fun y : PlayerSite N ↦ η y = true).erase x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipAt_apply]
    by_cases hyx : y = x <;> simp [hyx, hx]
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)]

private theorem trueCount_transfer_eq {N : ℕ} (hN : 3 ≤ N) {η : PlayerSite N → Bool}
    {x : PlayerSite N} (hx : η x = true) (hs : η (circSucc N x) = false) :
    trueCount (transferFin N x true η) = trueCount η := by
  unfold trueCount; have hne := circSucc_ne_self hN x
  have hsub : (Finset.univ.filter fun y : PlayerSite N ↦ transferFin N x true η y = true) =
      insert (circSucc N x) ((Finset.univ.filter fun y : PlayerSite N ↦ η y = true).erase x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, transferFin_true_apply hN]
    by_cases hyx : y = x
    · subst hyx; simp [hne.symm]
    · by_cases hys : y = circSucc N x <;> simp [hyx, hys, hne]
  rw [hsub, Finset.card_insert_of_notMem, Finset.card_erase_add_one]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  · simp [hs]

private theorem trueCount_transfer_lt {N : ℕ} (hN : 3 ≤ N) {η : PlayerSite N → Bool}
    {x : PlayerSite N} (hx : η x = true) (hs : η (circSucc N x) = true) :
    trueCount (transferFin N x true η) = trueCount η - 1 ∧
      1 ≤ trueCount (transferFin N x true η) := by
  unfold trueCount; have hne := circSucc_ne_self hN x
  have hsub : (Finset.univ.filter fun y : PlayerSite N ↦ transferFin N x true η y = true) =
      (Finset.univ.filter fun y : PlayerSite N ↦ η y = true).erase x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      transferFin_true_apply hN]
    by_cases hyx : y = x
    · subst hyx; simp
    · by_cases hys : y = circSucc N x <;> simp [hyx, hys, hs]
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)]
  have hmem : circSucc N x ∈ (Finset.univ.filter fun y : PlayerSite N ↦ η y = true).erase x :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hpos := Finset.card_pos.mpr ⟨circSucc N x, hmem⟩
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)] at hpos
  exact ⟨rfl, hpos⟩

private def siteIdx {N : ℕ} (x : PlayerSite N) : ℕ := (x.1 - leftIndex N).toNat

private theorem siteIdx_lt {N : ℕ} (hN : 1 ≤ N) (x : PlayerSite N) : siteIdx x < N := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  have hlen := rightIndex_sub_leftIndex_add_one hN; dsimp [siteIdx]; omega

private theorem siteIdx_inj {N : ℕ} {x y : PlayerSite N} (h : siteIdx x = siteIdx y) : x = y := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  have hy := (mem_playerFinset_iff N y.1).mp y.2; dsimp [siteIdx] at h; exact Subtype.ext (by omega)

private theorem siteIdx_iter_circSucc {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (x : PlayerSite N) :
    siteIdx ((circSucc N)^[k] x) = (siteIdx x + k) % N := by
  induction k with
  | zero => simpa using (Nat.mod_eq_of_lt (siteIdx_lt hN x)).symm
  | succ k ih =>
    have hstep : ∀ y : PlayerSite N, siteIdx (circSucc N y) = (siteIdx y + 1) % N := fun y ↦ by
      have hy := (mem_playerFinset_iff N y.1).mp y.2
      have hlen := rightIndex_sub_leftIndex_add_one hN; dsimp [siteIdx]
      by_cases hr : y.1 = rightIndex N
      · rw [circSucc_val_of_eq y hr, hr, sub_self, Int.toNat_zero,
          show (rightIndex N - leftIndex N).toNat + 1 = N by omega, Nat.mod_self]
      · rw [circSucc_val_of_ne y hr, show (y.1 + 1 - leftIndex N).toNat =
          (y.1 - leftIndex N).toNat + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [Function.iterate_succ_apply', hstep, ih, Nat.mod_add_mod, add_assoc]

private def circDist (N : ℕ) (x y : PlayerSite N) : ℕ := (siteIdx y + N - siteIdx x) % N

private theorem circDist_lt {N : ℕ} (hN : 1 ≤ N) (x y : PlayerSite N) : circDist N x y < N :=
  Nat.mod_lt _ (by omega)

private theorem iter_circSucc_circDist {N : ℕ} (hN : 1 ≤ N) (x y : PlayerSite N) :
    (circSucc N)^[circDist N x y] x = y := by
  apply siteIdx_inj; rw [siteIdx_iter_circSucc hN, circDist]
  have hx := siteIdx_lt hN x; have hy := siteIdx_lt hN y
  rw [Nat.add_mod_mod, show siteIdx x + (siteIdx y + N - siteIdx x) = siteIdx y + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private theorem circDist_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (x y : PlayerSite N) :
    circDist N x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hi := iter_circSucc_circDist hN x y; rwa [h, Function.iterate_zero_apply] at hi
  · rintro rfl; have hx := siteIdx_lt hN x
    simp [circDist, show siteIdx x + N - siteIdx x = N by omega]

private theorem exists_adj_true_false_of_trueCount {N : ℕ} (hN : 1 ≤ N)
    {η : PlayerSite N → Bool} (h1 : 1 ≤ trueCount η) (h2 : trueCount η < N) :
    ∃ x : PlayerSite N, η x = true ∧ η (circSucc N x) = false := by
  classical
  obtain ⟨y, hy⟩ := exists_true_of_one_le h1; obtain ⟨z, hz⟩ := exists_false_of_lt hN h2
  have hex : ∃ k : ℕ, η ((circSucc N)^[k] y) = false :=
    ⟨circDist N y z, by rw [iter_circSucc_circDist hN]; exact hz⟩
  let m := Nat.find hex
  have hms : η ((circSucc N)^[m] y) = false := Nat.find_spec hex
  have hmne : m ≠ 0 := fun h0 ↦
    Bool.false_ne_true ((by simpa [h0] using hms : η y = false).symm.trans hy)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmne
  refine ⟨(circSucc N)^[k] y, Bool.eq_true_of_not_eq_false (Nat.find_min hex (by omega)), ?_⟩
  rw [← Function.iterate_succ_apply' (circSucc N) k y, ← hk]; exact hms

private def hasTrueGap (N : ℕ) (η : PlayerSite N → Bool) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ x : PlayerSite N,
    η x = true ∧ η ((circSucc N)^[d] x) = true ∧ (circSucc N)^[d] x ≠ x

private def minTrueGap (N : ℕ) (η : PlayerSite N → Bool) : ℕ :=
  by classical exact if h : ∃ d : ℕ, hasTrueGap N η d then Nat.find h else 0

private theorem exists_hasTrueGap_of_two_le {N : ℕ} (hN : 1 ≤ N)
    {η : PlayerSite N → Bool} (h2 : 2 ≤ trueCount η) :
    ∃ d : ℕ, d < N ∧ hasTrueGap N η d := by
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter] at hx hz
  refine ⟨circDist N x z, circDist_lt hN x z,
    Nat.pos_of_ne_zero (fun h ↦ hxz ((circDist_eq_zero_iff hN x z).mp h)), x, hx.2, ?_⟩
  rw [iter_circSucc_circDist hN]; exact ⟨hz.2, hxz.symm⟩

private theorem minTrueGap_lt {N : ℕ} (hN : 1 ≤ N) (η : PlayerSite N → Bool) :
    minTrueGap N η < N := by
  classical
  unfold minTrueGap; split_ifs with h
  · by_cases h2 : 2 ≤ trueCount η
    · obtain ⟨d, hdN, hd⟩ := exists_hasTrueGap_of_two_le hN h2
      exact lt_of_le_of_lt (Nat.find_min' h hd) hdN
    · obtain ⟨d, _, x, hx, hz, hne⟩ := h
      exact absurd (Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
        (circSucc N)^[d] x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, hne.symm⟩) h2
  · omega

private def potential (N : ℕ) (η : PlayerSite N → Bool) : ℕ := N * trueCount η + minTrueGap N η

private theorem potential_lt_of_trueCount_lt {N : ℕ} (hN : 1 ≤ N)
    {η₁ η₂ : PlayerSite N → Bool} (hlt : trueCount η₁ < trueCount η₂) :
    potential N η₁ < potential N η₂ := by
  unfold potential; have hg := minTrueGap_lt hN η₁
  have hmul : N * trueCount η₁ + N ≤ N * trueCount η₂ := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left N hlt
  omega

end TargetAndCircularDistance

/-! ### Diagonal positivity and reachability for games $A'$ and $B$ -/

section GamePositivityHelpers

/-- If $\eta$ has an adjacent $(1, 0)$ pair $\eta(x) = 1$ and $\eta(x+1) = 0$, then the diagonal
transition probability $P_{A'}(\eta, \eta)$ is strictly positive. -/
theorem transMatAPrime_self_pos_of_adj_true_false {N : ℕ} (hN : 1 ≤ N)
    {η : PlayerSite N → Bool} {x : PlayerSite N} (hx : η x = true)
    (hsucc : η (circSucc N x) = false) : 0 < transMatAPrime N η η := by
  have hfix : transferFin N (circSucc N x) false η = η := by
    ext z; rw [transferFin_false_apply, circPred_circSucc]
    by_cases hzx : z = x
    · subst hzx; simp [hx]
    · by_cases hzs : z = circSucc N x
      · subst hzs; simp [hzx, hsucc]
      · simp [hzx, hzs]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [transMatAPrime_apply]; refine mul_pos (by positivity) ?_
  refine Finset.sum_pos' (fun y _ ↦ by split_ifs <;> positivity)
    ⟨circSucc N x, Finset.mem_univ _, ?_⟩
  exact add_pos_of_pos_of_nonneg (by simp [hfix]) (by split_ifs <;> norm_num)

private theorem transMatAPrime_pos_of_transferFin {N : ℕ} (hN : 1 ≤ N)
    (x : PlayerSite N) (a : Bool) (η : PlayerSite N → Bool) :
    0 < transMatAPrime N η (transferFin N x a η) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [transMatAPrime_apply]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun y _ ↦ by split_ifs <;> positivity)
    ⟨x, Finset.mem_univ x, ?_⟩)
  cases a
  · exact add_pos_of_pos_of_nonneg (by simp) (by split_ifs <;> norm_num)
  · exact add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num) (by simp)

private theorem pow_transMatAPrime_self_pos {N : ℕ} (hN : 1 ≤ N) {η : PlayerSite N → Bool}
    (h1 : 1 ≤ trueCount η) (h2 : trueCount η < N) (r : ℕ) : 0 < (transMatAPrime N ^ r) η η := by
  obtain ⟨x, hx, hsucc⟩ := exists_adj_true_false_of_trueCount hN h1 h2
  exact matrix_pow_self_pos (isStochasticMatrix_transMatAPrime hN)
    (transMatAPrime_self_pos_of_adj_true_false hN hx hsucc) r

private theorem pow_transMatAPrime_of_step {N : ℕ} (hN : 1 ≤ N) {η η' : PlayerSite N → Bool}
    (hstep : 0 < transMatAPrime N η η') (h1 : 1 ≤ trueCount η') (h2 : trueCount η' < N)
    {r : ℕ} (hr : 1 ≤ r) : 0 < (transMatAPrime N ^ r) η η' := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 1 + m := ⟨r - 1, by omega⟩
  rw [pow_add, pow_one]
  exact matrix_mul_pos_of_pos (isStochasticMatrix_transMatAPrime hN)
    (isStochasticMatrix_transMatAPrime_pow hN m) hstep (pow_transMatAPrime_self_pos hN h1 h2 m)

private theorem pow_transMatAPrime_allFalse_singleOne_pos {r N : ℕ} (hr : 1 ≤ r) (hN : 3 ≤ N) :
    0 < (transMatAPrime N ^ r) (allFalse N) (singleOneConfig N) := by
  have h1N : 1 ≤ N := by omega
  have hne : circPred N (siteZero h1N) ≠ siteZero h1N := circPred_ne_self hN _
  have htr : transferFin N (circPred N (siteZero h1N)) true (allFalse N) = singleOneConfig N := by
    rw [← singleAt_siteZero h1N]; ext z; rw [transferFin_true_apply hN]
    by_cases hzp : z = circPred N (siteZero h1N)
    · simp [hzp, singleAt, hne]
    · by_cases hz0 : z = siteZero h1N
      · simp [hz0, singleAt, hne.symm]
      · simp [allFalse, singleAt, hzp, hz0]
  rw [← singleAt_siteZero h1N]
  exact pow_transMatAPrime_of_step h1N
    (by rw [singleAt_siteZero h1N, ← htr]; exact transMatAPrime_pos_of_transferFin h1N _ true _)
    (by rw [trueCount_singleAt]) (by rw [trueCount_singleAt]; omega) hr

private theorem pow_transMatAPrime_allTrue_pos {r N : ℕ} (hr : 1 ≤ r) (hN : 3 ≤ N)
    {η : PlayerSite N → Bool} (hfull : trueCount η = N) :
    ∃ η' : PlayerSite N → Bool, trueCount η' = N - 1 ∧ 0 < (transMatAPrime N ^ r) η η' := by
  have h1N : 1 ≤ N := by omega
  have hall : ∀ z : PlayerSite N, η z = true := fun z ↦ by
    have huniv : Finset.univ.filter (fun y : PlayerSite N ↦ η y = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by unfold trueCount at hfull; rw [hfull, card_playerSite h1N])
    have hz_mem : z ∈ Finset.univ.filter (fun y : PlayerSite N ↦ η y = true) := by
      rw [huniv]; exact Finset.mem_univ z
    exact (Finset.mem_filter.mp hz_mem).2
  let x₀ := siteZero h1N; let η' := transferFin N x₀ true η
  have hcard : trueCount η' = N - 1 := by
    unfold trueCount
    have hsub : (Finset.univ.filter fun y : PlayerSite N ↦ η' y = true) =
        Finset.univ.erase x₀ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, η',
        transferFin_true_apply hN]
      by_cases hy0 : y = x₀
      · subst hy0; simp
      · by_cases hys : y = circSucc N x₀ <;> simp [hy0, hys, hall y]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, card_playerSite h1N]
  exact ⟨η', hcard, pow_transMatAPrime_of_step h1N
    (transMatAPrime_pos_of_transferFin h1N x₀ true η) (by rw [hcard]; omega)
    (by rw [hcard]; omega) hr⟩

private theorem pow_transMatAPrime_singleAt_circSucc_pos {r N : ℕ} (hr : 1 ≤ r) (hN : 3 ≤ N)
    (x : PlayerSite N) : 0 < (transMatAPrime N ^ r) (singleAt x) (singleAt (circSucc N x)) := by
  have h1N : 1 ≤ N := by omega
  have htr : transferFin N x true (singleAt x) = singleAt (circSucc N x) := by
    ext z; rw [transferFin_true_apply hN]
    by_cases hzx : z = x
    · subst hzx; simp [singleAt, (circSucc_ne_self hN z).symm]
    · by_cases hzs : z = circSucc N x
      · subst hzs; simp [singleAt, hzx]
      · simp [singleAt, hzx, hzs]
  exact pow_transMatAPrime_of_step h1N
    (by rw [← htr]; exact transMatAPrime_pos_of_transferFin h1N x true _)
    (by rw [trueCount_singleAt]) (by rw [trueCount_singleAt]; omega) hr

private theorem pow_transMatAPrime_reduce_pos {r N : ℕ} (hr : 1 ≤ r) (hN : 3 ≤ N)
    {η : PlayerSite N → Bool} (h2 : 2 ≤ trueCount η) (hlt : trueCount η < N) :
    ∃ η' : PlayerSite N → Bool, 1 ≤ trueCount η' ∧ (trueCount η' < trueCount η ∨
      (trueCount η' = trueCount η ∧ minTrueGap N η' < minTrueGap N η)) ∧
      0 < (transMatAPrime N ^ r) η η' := by
  classical
  have h1N : 1 ≤ N := by omega
  obtain ⟨d₀, _, hd₀⟩ := exists_hasTrueGap_of_two_le h1N h2
  have hex : ∃ d : ℕ, hasTrueGap N η d := ⟨d₀, hd₀⟩
  let d := Nat.find hex
  obtain ⟨hd1, x, hx, hz, hne⟩ := Nat.find_spec hex
  change η ((circSucc N)^[d] x) = true at hz
  change (circSucc N)^[d] x ≠ x at hne
  have hgap : minTrueGap N η = d := by unfold minTrueGap; split_ifs; rfl
  let η' := transferFin N x true η
  have hstep := transMatAPrime_pos_of_transferFin h1N x true η
  by_cases hsucc : η (circSucc N x) = true
  · obtain ⟨hcard, h1'⟩ := trueCount_transfer_lt hN hx hsucc
    exact ⟨η', h1', Or.inl (by rw [hcard]; omega),
      pow_transMatAPrime_of_step h1N hstep h1' (by rw [hcard]; omega) hr⟩
  · have hsf : η (circSucc N x) = false := Bool.eq_false_iff.mpr hsucc
    have hcard : trueCount η' = trueCount η := trueCount_transfer_eq hN hx hsf
    have hd_ne_1 : d ≠ 1 := fun h1 ↦ by
      rw [h1, Function.iterate_one] at hz
      exact Bool.false_ne_true (hsf.symm.trans hz)
    have hsz : (circSucc N)^[d] x ≠ circSucc N x := fun h ↦ by
      rw [h] at hz; exact Bool.false_ne_true (hsf.symm.trans hz)
    have hη's : η' (circSucc N x) = true := by
      dsimp [η']; rw [transferFin_true_apply hN]; simp [circSucc_ne_self hN x]
    have hη'z : η' ((circSucc N)^[d - 1] (circSucc N x)) = true := by
      rw [← Function.iterate_succ_apply, show (d - 1).succ = d by omega]
      dsimp [η']; rw [transferFin_true_apply hN]
      simp only [hne, hsz, ↓reduceIte, hz]
    have hne' : (circSucc N)^[d - 1] (circSucc N x) ≠ circSucc N x := by
      rwa [← Function.iterate_succ_apply, show (d - 1).succ = d by omega]
    have hgap_new : hasTrueGap N η' (d - 1) := ⟨by omega, circSucc N x, hη's, hη'z, hne'⟩
    have hgap' : minTrueGap N η' < minTrueGap N η := by
      have hex' : ∃ d' : ℕ, hasTrueGap N η' d' := ⟨d - 1, hgap_new⟩
      have hdm : d - 1 < d := by omega
      rw [hgap]; unfold minTrueGap; split_ifs
      exact lt_of_le_of_lt (Nat.find_min' hex' hgap_new) hdm
    exact ⟨η', by rw [hcard]; omega, Or.inr ⟨hcard, hgap'⟩,
      pow_transMatAPrime_of_step h1N hstep (by rw [hcard]; omega) (by rw [hcard]; omega) hr⟩

private theorem rateBFin_mem_Icc {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    rateBFin p N x η ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rateBFin_apply]; have hm := hp (neighborCodeFin N x η)
  split_ifs <;> constructor <;> linarith [hm.1, hm.2]

/-- The diagonal transition probability $P_B(\eta, \eta)$ is strictly positive if and only if
some site $x$ has spin-flip rate $c(x, \eta) < 1$. -/
theorem transMatB_self_pos_iff_exists_rate_lt_one {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (η : PlayerSite N → Bool) :
    0 < transMatB p N η η ↔ ∃ x : PlayerSite N, rateBFin p N x η < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : ∀ x : PlayerSite N, flipAt x η ≠ η := fun x h ↦ by
    have hx := congrFun h x; rw [flipAt_self] at hx; cases hx' : η x <;> simp [hx'] at hx
  have hdiag : transMatB p N η η =
      (1 / (N : ℝ)) * ∑ x : PlayerSite N, (1 - rateBFin p N x η) := by
    rw [transMatB_apply]; congr 1; exact Finset.sum_congr rfl fun x _ ↦ by simp [hne x]
  rw [hdiag, mul_pos_iff_of_pos_left (by positivity),
    Finset.sum_pos_iff_of_nonneg (fun x _ ↦ by linarith [(rateBFin_mem_Icc hp N x η).2])]
  simp [sub_pos]

private theorem transMatB_flipAt_pos_of_rate_pos {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {η : PlayerSite N → Bool} {x : PlayerSite N} (hr : 0 < rateBFin p N x η) :
    0 < transMatB p N η (flipAt x η) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [transMatB_apply]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun y _ ↦ ?_) ⟨x, Finset.mem_univ x, ?_⟩)
  · have hy := rateBFin_mem_Icc hp N y η
    refine add_nonneg (mul_nonneg (by linarith [hy.2]) ?_) (mul_nonneg hy.1 ?_) <;>
      split_ifs <;> norm_num
  · have hx := rateBFin_mem_Icc hp N x η
    have hnon : 0 ≤ (1 - rateBFin p N x η) * (if η = flipAt x η then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith [hx.2]) (by split_ifs <;> norm_num)
    exact add_pos_of_nonneg_of_pos hnon (by simpa using hr)

private theorem rateBFin_eq_of_trueCount_eq_one {p : Fin 4 → ℝ} {N : ℕ} (hN : 3 ≤ N)
    {η : PlayerSite N → Bool} (h1 : trueCount η = 1) {x : PlayerSite N} (hx : η x = true) :
    rateBFin p N x η = 1 - p 0 := by
  obtain ⟨y, hy⟩ := (trueCount_eq_one_iff η).mp h1
  have hxy : x = y := by
    by_contra hne
    exact Bool.false_ne_true ((by simp [hy, singleAt, hne] : η x = false).symm.trans hx)
  subst hxy
  have hpred : η (circPred N x) = false := by simp [hy, singleAt, circPred_ne_self hN x]
  have hsucc : η (circSucc N x) = false := by simp [hy, singleAt, circSucc_ne_self hN x]
  simp [rateBFin_apply, hx, neighborCodeFin_apply, hpred, hsucc]

private theorem pow_transMatB_singleAt_allFalse_pos {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 3 ≤ N) (hp0 : p 0 < 1)
    {s : ℕ} (hs : 1 ≤ s) (x : PlayerSite N) :
    0 < (transMatB p N ^ s) (singleAt x) (allFalse N) := by
  have h1N : 1 ≤ N := by omega
  have hflip : flipAt x (singleAt x) = allFalse N := by
    ext z; rw [flipAt_apply]; by_cases hz : z = x <;> simp [allFalse, singleAt, hz]
  have hr : 0 < rateBFin p N x (singleAt x) := by
    rw [rateBFin_eq_of_trueCount_eq_one hN (trueCount_singleAt x) (by simp [singleAt])]; linarith
  have hstep : 0 < transMatB p N (singleAt x) (allFalse N) := by
    rw [← hflip]; exact transMatB_flipAt_pos_of_rate_pos hp h1N hr
  have hself : 0 < transMatB p N (allFalse N) (allFalse N) := by
    rw [transMatB_self_pos_iff_exists_rate_lt_one hp h1N]
    exact ⟨siteZero h1N, by simpa [rateBFin_apply, neighborCodeFin_apply, allFalse] using hp0⟩
  exact matrix_pow_step_self_pos (isStochasticMatrix_transMatB hp h1N) hstep hself hs

private theorem pow_transMatB_singleAt_self_pos {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 3 ≤ N) (hp0 : p 0 = 1)
    (s : ℕ) (x : PlayerSite N) : 0 < (transMatB p N ^ s) (singleAt x) (singleAt x) := by
  have h1N : 1 ≤ N := by omega
  have hself : 0 < transMatB p N (singleAt x) (singleAt x) := by
    rw [transMatB_self_pos_iff_exists_rate_lt_one hp h1N]
    refine ⟨x, ?_⟩
    rw [rateBFin_eq_of_trueCount_eq_one hN (trueCount_singleAt x) (by simp [singleAt]), hp0]
    norm_num
  exact matrix_pow_self_pos (isStochasticMatrix_transMatB hp h1N) hself s

private theorem exists_pow_transMatB_step {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 3 ≤ N) :
    ∀ (s : ℕ), 1 ≤ s → ∀ η : PlayerSite N → Bool, 1 ≤ trueCount η →
      ∃ η' : PlayerSite N → Bool, (η' = η ∨ trueCount η' < trueCount η) ∧
        0 < (transMatB p N ^ s) η η' := by
  intro s hs; have h1N : 1 ≤ N := by omega
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  induction k with
  | zero =>
    intro η h1
    by_cases hlt : ∃ x : PlayerSite N, rateBFin p N x η < 1
    · exact ⟨η, Or.inl rfl, by
        rw [pow_one]; exact (transMatB_self_pos_iff_exists_rate_lt_one hp h1N η).mpr hlt⟩
    · push Not at hlt
      obtain ⟨x, hx⟩ := exists_true_of_one_le h1
      have hrx : rateBFin p N x η = 1 := le_antisymm (rateBFin_mem_Icc hp N x η).2 (hlt x)
      refine ⟨flipAt x η, Or.inr (by rw [trueCount_flipAt_of_true hx]; omega), ?_⟩
      rw [pow_one]; exact transMatB_flipAt_pos_of_rate_pos hp h1N (by rw [hrx]; norm_num)
  | succ k ih =>
    intro η h1
    by_cases hlt : ∃ x : PlayerSite N, rateBFin p N x η < 1
    · exact ⟨η, Or.inl rfl, matrix_pow_self_pos (isStochasticMatrix_transMatB hp h1N)
        ((transMatB_self_pos_iff_exists_rate_lt_one hp h1N η).mpr hlt) (k + 1 + 1)⟩
    · push Not at hlt
      obtain ⟨x, hx⟩ := exists_true_of_one_le h1
      let η₁ := flipAt x η
      have hcard₁ : trueCount η₁ = trueCount η - 1 := trueCount_flipAt_of_true hx
      have hrx : rateBFin p N x η = 1 := le_antisymm (rateBFin_mem_Icc hp N x η).2 (hlt x)
      have hstep := transMatB_flipAt_pos_of_rate_pos hp h1N (by rw [hrx]; norm_num)
      have htail : ∃ η' : PlayerSite N → Bool, trueCount η' < trueCount η ∧
          0 < (transMatB p N ^ (k + 1)) η₁ η' := by
        by_cases hz₁ : trueCount η₁ = 0
        · have hp0_lt : p 0 < 1 := by
            have hreq := rateBFin_eq_of_trueCount_eq_one (p := p) hN (by omega) hx
            rw [hrx] at hreq; linarith
          have hself : 0 < transMatB p N η₁ η₁ := by
            rw [(trueCount_eq_zero_iff η₁).mp hz₁, transMatB_self_pos_iff_exists_rate_lt_one hp h1N]
            exact ⟨siteZero h1N,
              by simpa [rateBFin_apply, neighborCodeFin_apply, allFalse] using hp0_lt⟩
          exact ⟨η₁, by omega, matrix_pow_self_pos (isStochasticMatrix_transMatB hp h1N) hself _⟩
        · obtain ⟨η', hrel, hp'⟩ := ih (by omega) η₁ (by omega)
          exact ⟨η', by rcases hrel with rfl | hlt' <;> omega, hp'⟩
      obtain ⟨η', hc', hp'⟩ := htail
      refine ⟨η', Or.inr hc', ?_⟩
      rw [show k + 1 + 1 = 1 + (k + 1) by omega, pow_add, pow_one]
      exact matrix_mul_pos_of_pos (isStochasticMatrix_transMatB hp h1N)
        (isStochasticMatrix_transMatB_pow hp h1N (k + 1)) hstep hp'

end GamePositivityHelpers

/-! ### Unichain theorem and shift-invariant stationary distribution -/

section PeriodicUnichainAndStationary

private theorem reaches_periodicTarget_of_trueCount_le_one {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N)
    {η : PlayerSite N → Bool} (hle : trueCount η ≤ 1) :
    ∃ n : ℕ, 0 < ((transMatAPrime N ^ r * transMatB p N ^ s) ^ n) η
      (periodicTargetConfig p N) := by
  have h1N : 1 ≤ N := by omega
  have hStochP := isStochasticMatrix_transMatAPrime_pow_mul_transMatB_pow hp h1N r s
  by_cases hp0 : p 0 < 1
  · have htarget : periodicTargetConfig p N = allFalse N := by ext z; simp [allFalse, hp0]
    rw [htarget]
    rcases Nat.lt_trichotomy (trueCount η) 1 with h0 | h1 | h2
    · have hη : η = allFalse N := (trueCount_eq_zero_iff η).mp (by omega)
      exact ⟨0, by rw [hη, pow_zero, Matrix.one_apply_eq]; norm_num⟩
    · obtain ⟨x, rfl⟩ := (trueCount_eq_one_iff η).mp h1
      refine ⟨1, ?_⟩; rw [pow_one]
      exact matrix_mul_pos_of_pos (isStochasticMatrix_transMatAPrime_pow h1N r)
        (isStochasticMatrix_transMatB_pow hp h1N s)
        (pow_transMatAPrime_self_pos h1N (by rw [trueCount_singleAt])
          (by rw [trueCount_singleAt]; omega) r)
        (pow_transMatB_singleAt_allFalse_pos hp hN hp0 hs x)
    · omega
  · have hp0_eq : p 0 = 1 := le_antisymm (hp 0).2 (not_lt.mp hp0)
    have htarget : periodicTargetConfig p N = singleOneConfig N := by
      ext z; simp [singleOneConfig, hp0]
    rw [htarget]
    rcases Nat.lt_trichotomy (trueCount η) 1 with h0 | h1 | h2
    · have hη : η = allFalse N := (trueCount_eq_zero_iff η).mp (by omega)
      rw [hη]
      have hB : 0 < (transMatB p N ^ s) (singleOneConfig N) (singleOneConfig N) := by
        rw [← singleAt_siteZero h1N]; exact pow_transMatB_singleAt_self_pos hp hN hp0_eq s _
      refine ⟨1, ?_⟩; rw [pow_one]
      exact matrix_mul_pos_of_pos (isStochasticMatrix_transMatAPrime_pow h1N r)
        (isStochasticMatrix_transMatB_pow hp h1N s)
        (pow_transMatAPrime_allFalse_singleOne_pos hr hN) hB
    · obtain ⟨x, rfl⟩ := (trueCount_eq_one_iff η).mp h1
      have hstep : ∀ (k : ℕ) (y : PlayerSite N),
          0 < ((transMatAPrime N ^ r * transMatB p N ^ s) ^ k)
            (singleAt y) (singleAt ((circSucc N)^[k] y)) := by
        intro k; induction k with
        | zero => intro y; rw [Function.iterate_zero_apply, pow_zero, Matrix.one_apply_eq]; norm_num
        | succ k ih =>
          intro y; rw [Function.iterate_succ_apply, show k + 1 = 1 + k by omega, pow_add, pow_one]
          refine matrix_mul_pos_of_pos hStochP (hStochP.pow k) ?_ (ih (circSucc N y))
          exact matrix_mul_pos_of_pos (isStochasticMatrix_transMatAPrime_pow h1N r)
            (isStochasticMatrix_transMatB_pow hp h1N s)
            (pow_transMatAPrime_singleAt_circSucc_pos hr hN y)
            (pow_transMatB_singleAt_self_pos hp hN hp0_eq s (circSucc N y))
      refine ⟨circDist N x (siteZero h1N), ?_⟩
      have htarget := hstep (circDist N x (siteZero h1N)) x
      rw [iter_circSucc_circDist h1N x (siteZero h1N), singleAt_siteZero h1N] at htarget
      exact htarget
    · omega

private theorem exists_periodic_step_lt_potential {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N)
    {η : PlayerSite N → Bool} (h2 : 2 ≤ trueCount η) :
    ∃ η'' : PlayerSite N → Bool, potential N η'' < potential N η ∧
      0 < (transMatAPrime N ^ r * transMatB p N ^ s) η η'' := by
  have h1N : 1 ≤ N := by omega
  have hleN : trueCount η ≤ N := by
    unfold trueCount
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, card_playerSite h1N])
  rcases eq_or_lt_of_le hleN with hfull | hltN
  · obtain ⟨η', hc', hA⟩ := pow_transMatAPrime_allTrue_pos hr hN hfull
    obtain ⟨η'', hrel, hB⟩ := exists_pow_transMatB_step hp hN s hs η' (by omega)
    refine ⟨η'', potential_lt_of_trueCount_lt h1N (by rcases hrel with rfl | hlt <;> omega),
      matrix_mul_pos_of_pos (isStochasticMatrix_transMatAPrime_pow h1N r)
        (isStochasticMatrix_transMatB_pow hp h1N s) hA hB⟩
  · obtain ⟨η', h1', hrelA, hA⟩ := pow_transMatAPrime_reduce_pos hr hN h2 hltN
    obtain ⟨η'', hrelB, hB⟩ := exists_pow_transMatB_step hp hN s hs η' h1'
    refine ⟨η'', ?_, matrix_mul_pos_of_pos (isStochasticMatrix_transMatAPrime_pow h1N r)
      (isStochasticMatrix_transMatB_pow hp h1N s) hA hB⟩
    rcases hrelB with rfl | hltB
    · rcases hrelA with hltA | ⟨heqA, hgapA⟩
      · exact potential_lt_of_trueCount_lt h1N hltA
      · unfold potential; rw [heqA]; omega
    · exact potential_lt_of_trueCount_lt h1N (by rcases hrelA with hltA | ⟨heqA, _⟩ <;> omega)

/-- For every $N \ge 3$, $r \ge 1$, $s \ge 1$, and $p_m \in [0, 1]$, the periodic-pattern
Markov chain $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ on $\Sigma_N$ is unichain (`Matrix.IsUnichain`),
hence admits a unique stationary probability distribution $\pi^N$. -/
theorem isUnichain_transMatAPrime_pow_mul_transMatB_pow {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N) :
    (transMatAPrime N ^ r * transMatB p N ^ s).IsUnichain := by
  have h1N : 1 ≤ N := by omega
  have hStoch := isStochasticMatrix_transMatAPrime_pow_mul_transMatB_pow hp h1N r s
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨periodicTargetConfig p N, fun η ↦ ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, potential N η = w := ⟨_, rfl⟩
  induction w using Nat.strong_induction_on generalizing η with
  | _ w ih =>
    by_cases hle : trueCount η ≤ 1
    · exact reaches_periodicTarget_of_trueCount_le_one hp hr hs hN hle
    · obtain ⟨η'', hlt, hstep⟩ :=
        exists_periodic_step_lt_potential hp hr hs hN (by omega : 2 ≤ trueCount η)
      obtain ⟨m, hm⟩ := ih (potential N η'') (hw ▸ hlt) η'' rfl
      refine ⟨1 + m, ?_⟩
      rw [pow_add, pow_one]; exact matrix_mul_pos_of_pos hStoch (hStoch.pow m) hstep hm

private def localShift (N : ℕ) (η : PlayerSite N → Bool) : PlayerSite N → Bool :=
  fun x ↦ η (circSucc N x)

private def localUnshift (N : ℕ) (η : PlayerSite N → Bool) : PlayerSite N → Bool :=
  fun x ↦ η (circPred N x)

private theorem localShift_localUnshift (N : ℕ) (η : PlayerSite N → Bool) :
    localShift N (localUnshift N η) = η := by ext x; simp [localShift, localUnshift]

private theorem localShift_bijective (N : ℕ) : Function.Bijective (localShift N) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨localUnshift N, fun η ↦ by ext x; simp [localShift, localUnshift],
      localShift_localUnshift N⟩

private theorem transMatAPrime_localShift {N : ℕ} (hN : 3 ≤ N) (η ξ : PlayerSite N → Bool) :
    transMatAPrime N (localShift N η) (localShift N ξ) = transMatAPrime N η ξ := by
  have hinj := (localShift_bijective N).injective
  have htr : ∀ (x : PlayerSite N) (a : Bool) (ζ : PlayerSite N → Bool),
      localShift N (transferFin N x a ζ) =
        transferFin N (circPred N x) a (localShift N ζ) := fun x a ζ ↦ by
    ext y
    have hp : ∀ u v : PlayerSite N, circSucc N u = v ↔ u = circPred N v := fun u v ↦
      ⟨fun h ↦ by simpa using congrArg (circPred N) h, fun h ↦ by simp [h]⟩
    cases a
    · simp only [localShift, transferFin_false_apply, hp]
    · simp only [localShift, transferFin_true_apply hN, hp, circPred_circSucc, circSucc_circPred]
  simp only [transMatAPrime_apply]; congr 1
  refine Finset.sum_bij (fun x _ ↦ circSucc N x) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg (circPred N) h)
    (fun y _ ↦ ⟨circPred N y, Finset.mem_univ _, circSucc_circPred N y⟩) (fun x _ ↦ ?_)
  have h1 : transferFin N x false (localShift N η) = localShift N ξ ↔
      transferFin N (circSucc N x) false η = ξ := by
    have hs := htr (circSucc N x) false η; rw [circPred_circSucc] at hs; rw [← hs, hinj.eq_iff]
  have h2 : transferFin N x true (localShift N η) = localShift N ξ ↔
      transferFin N (circSucc N x) true η = ξ := by
    have hs := htr (circSucc N x) true η; rw [circPred_circSucc] at hs; rw [← hs, hinj.eq_iff]
  simp only [h1, h2]

private theorem transMatB_localShift (p : Fin 4 → ℝ) (N : ℕ) (η ξ : PlayerSite N → Bool) :
    transMatB p N (localShift N η) (localShift N ξ) = transMatB p N η ξ := by
  have hinj := (localShift_bijective N).injective
  have hflip : ∀ (x : PlayerSite N) (ζ : PlayerSite N → Bool),
      localShift N (flipAt x ζ) = flipAt (circPred N x) (localShift N ζ) := fun x ζ ↦ by
    ext y; by_cases hy : y = circPred N x
    · subst hy; simp [localShift]
    · have hne : circSucc N y ≠ x := fun h ↦ hy (by simpa using congrArg (circPred N) h)
      simp [localShift, flipAt_of_ne _ hy, flipAt_of_ne _ hne]
  simp only [transMatB_apply]; congr 1
  refine Finset.sum_bij (fun x _ ↦ circSucc N x) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg (circPred N) h)
    (fun y _ ↦ ⟨circPred N y, Finset.mem_univ _, circSucc_circPred N y⟩) (fun x _ ↦ ?_)
  have hnc : neighborCodeFin N x (localShift N η) = neighborCodeFin N (circSucc N x) η := by
    rw [Fin.ext_iff, neighborCodeFin_apply, neighborCodeFin_apply]
    simp only [localShift, circSucc_circPred, circPred_circSucc]
    split_ifs <;> simp_all
  have hr : rateBFin p N x (localShift N η) = rateBFin p N (circSucc N x) η := by
    rw [rateBFin_apply, rateBFin_apply, hnc]; rfl
  have hf : flipAt x (localShift N η) = localShift N ξ ↔ flipAt (circSucc N x) η = ξ := by
    have hs := hflip (circSucc N x) η; rw [circPred_circSucc] at hs; rw [← hs, hinj.eq_iff]
  simp only [hr, hf, hinj.eq_iff]

private theorem matrix_mul_equivariant {S : Type*} [Fintype S] {σ : S → S}
    (hbij : Function.Bijective σ) {M₁ M₂ : Matrix S S ℝ}
    (h1 : ∀ a b, M₁ (σ a) (σ b) = M₁ a b) (h2 : ∀ a b, M₂ (σ a) (σ b) = M₂ a b) (a b : S) :
    (M₁ * M₂) (σ a) (σ b) = (M₁ * M₂) a b := by
  simp only [Matrix.mul_apply]
  refine (Finset.sum_bij (fun c _ ↦ σ c) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ hbij.injective h)
    (fun d _ ↦ ⟨(hbij.surjective d).choose, Finset.mem_univ _,
      (hbij.surjective d).choose_spec⟩) (fun c _ ↦ by rw [h1 a c, h2 c b])).symm

private theorem matrix_pow_equivariant {S : Type*} [Fintype S] [DecidableEq S] {σ : S → S}
    (hbij : Function.Bijective σ) {M : Matrix S S ℝ} (hM : ∀ a b, M (σ a) (σ b) = M a b) :
    ∀ (k : ℕ) (a b : S), (M ^ k) (σ a) (σ b) = (M ^ k) a b := by
  intro k; induction k with
  | zero => intro a b; simp [Matrix.one_apply, hbij.injective.eq_iff]
  | succ k ih => intro a b; rw [pow_succ]; exact matrix_mul_equivariant hbij ih hM a b

/-- The unique stationary distribution $\pi^N$ of $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ is
invariant under cyclic coordinate shifts $\eta \mapsto \eta \circ \mathrm{circSucc}_N$. -/
theorem stationary_periodic_comp_circSucc {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N)
    (η : PlayerSite N → Bool) :
    (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary
        (fun x ↦ η (circSucc N x)) =
      (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary η := by
  let hu := isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN
  have hP : ∀ a b, (transMatAPrime N ^ r * transMatB p N ^ s)
      (localShift N a) (localShift N b) = (transMatAPrime N ^ r * transMatB p N ^ s) a b :=
    matrix_mul_equivariant (localShift_bijective N)
      (matrix_pow_equivariant (localShift_bijective N) (transMatAPrime_localShift hN) r)
      (matrix_pow_equivariant (localShift_bijective N) (transMatB_localShift p N) s)
  let πShift : (PlayerSite N → Bool) → ℝ := fun ζ ↦ hu.stationary (localShift N ζ)
  have hprob : IsProbDist πShift := by
    have h0 := (isProbDist_iff).mp hu.isProbDist_stationary; rw [isProbDist_iff]
    refine ⟨fun ζ ↦ h0.1 (localShift N ζ), ?_⟩; rw [← h0.2]
    exact Finset.sum_bij (fun ζ _ ↦ localShift N ζ) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (localShift_bijective N).injective h)
      (fun ω _ ↦ ⟨localUnshift N ω, Finset.mem_univ _, localShift_localUnshift N ω⟩)
      (fun _ _ ↦ rfl)
  have hstat : IsStationaryMeasure (transMatAPrime N ^ r * transMatB p N ^ s) πShift := by
    have h0 := (isStationaryMeasure_iff _ _).mp hu.isStationaryMeasure_stationary
    rw [isStationaryMeasure_iff]; ext ξ; have hξ := congrFun h0 (localShift N ξ)
    simp only [Matrix.vecMul, dotProduct] at hξ ⊢; dsimp only [πShift]; rw [← hξ]
    exact Finset.sum_bij (fun ζ _ ↦ localShift N ζ) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (localShift_bijective N).injective h)
      (fun ω _ ↦ ⟨localUnshift N ω, Finset.mem_univ _, localShift_localUnshift N ω⟩)
      (fun ζ _ ↦ by rw [hP ζ ξ])
  exact congrFun (hu.eq_stationary hprob hstat) η

/-- The stationary distribution of $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ is a probability
distribution on $\Sigma_N$. -/
theorem stationary_periodic_isProbDist {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N) :
    IsProbDist (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary :=
  (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).isProbDist_stationary

/-- The stationary distribution of $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ satisfies stationarity
$\pi^N (\mathbf{P}_{A'}^r \mathbf{P}_B^s) = \pi^N$. -/
theorem stationary_periodic_isStationary {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N) :
    IsStationaryMeasure (transMatAPrime N ^ r * transMatB p N ^ s)
      (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary :=
  (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).isStationaryMeasure_stationary

/-- Any stationary probability distribution for $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ coincides with
the unique stationary distribution $\pi^N$. -/
theorem stationary_periodic_unique {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N)
    {π : (PlayerSite N → Bool) → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (transMatAPrime N ^ r * transMatB p N ^ s) π) :
    π = (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary :=
  (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).eq_stationary hπ_prob hπ_stat

end PeriodicUnichainAndStationary

end

end Papers.arxiv_2101_01778
