module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.ChannelGambling
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Special Classes of Quantum Channels and Operational Characterizations

Section VIII and Appendices B, C, and F of Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and
Gilad Gour, *"Quantum conditional entropy from information-theoretic principles"*,
`arXiv:2110.15330v1`, formalized under standard Lean axioms
(`main2.tex` lines 1111–1210, 1461–1468, 1618–1718, 1951–2006).

- Convex isometric post/preprocessing decomposition (`channelMajorizedBy_of_convex_isometric_comp`).
- Replacement channels and state eigenvalue majorization (`channelGameReward_replacementChannel`,
  `channelMajorizedBy_replacementChannel_iff`).
- Classical channels (`classicalChannel`, `classicalChannelGameProb`), forward implication
  (`classicalChannelGameProb_le_of_channelMajorizedBy`), `2 → 3` converse counterexample
  (`exists_classicalChannel_prob_eq_not_channelMajorizedBy`), and unentangled fixed-input
  equivalence (`classicalChannel_unentangledFixedInput_iff`).
- Unitary channel optimality and dimension hierarchy (`channelMajorizedBy_unitaryChannel`,
  `channelMajorizedBy_unitaryChannel_of_card_le`,
  `not_strictChannelMajorizedBy_unitaryChannel_of_card_eq`,
  `strictChannelMajorizedBy_unitaryChannel_of_card_lt`).
- Monotonicity of maximal output purity (`maxOutputPurity`,
  `maxOutputPurity_le_of_channelMajorizedBy`). -/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix
universe u

namespace Papers.arxiv_2110_15330
local notation "Mat " A:max B:max => Matrix A B ℂ
local notation "EndMat " A:max => Matrix A A ℂ
local notation "HomMat " A:max B:max => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "finLt " n:max w:max => Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < w
local notation "topFin " A:max w:max => finLt (Fintype.card A) w

/-! ### Abel Summation and Lexicographic Kronecker Top-Set Helpers -/

private lemma sum_fin_tail_diff {d : ℕ} (C : Fin d → ℝ) (j : Fin d) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin d ↦ j.val ≤ w.val),
      (C w - if h : w.val + 1 < d then C ⟨w.val + 1, h⟩ else 0) = C j := by
  obtain ⟨k, hk⟩ : ∃ k, d - 1 - j.val = k := ⟨_, rfl⟩
  induction k generalizing j with
  | zero =>
    rw [Finset.sum_eq_single j]
    · have := j.isLt; simp [show ¬ j.val + 1 < d by omega]
    · intro w hw hne; exfalso; have := (Finset.mem_filter.mp hw).2; have := w.isLt
      exact hne (Fin.ext (by omega))
    · simp
  | succ k ih =>
    have hlt : j.val + 1 < d := by have := j.isLt; omega
    let j' : Fin d := ⟨j.val + 1, hlt⟩
    have hsp : (Finset.univ.filter fun w : Fin d ↦ j.val ≤ w.val) =
        insert j (Finset.univ.filter fun w : Fin d ↦ j'.val ≤ w.val) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j',
        Fin.ext_iff]; omega
    rw [hsp, Finset.sum_insert (by simp [j']), ih j' (by dsimp [j']; omega)]; simp [hlt, j']
private lemma sum_fin_tail_diff_univ {d : ℕ} (hd : 0 < d) (C : Fin d → ℝ) :
    ∑ w : Fin d, (C w - if h : w.val + 1 < d then C ⟨w.val + 1, h⟩ else 0) = C ⟨0, hd⟩ := by
  simpa using sum_fin_tail_diff C ⟨0, hd⟩
private lemma sum_fin_mul_eq_sum_diff_prefix {d : ℕ} (C u : Fin d → ℝ) :
    ∑ j : Fin d, C j * u j = ∑ w : Fin d,
      (C w - if h : w.val + 1 < d then C ⟨w.val + 1, h⟩ else 0) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ w.val), u j := by
  conv_lhs => enter [2, j]; rw [← sum_fin_tail_diff C j, Finset.sum_mul, Finset.sum_filter]
  conv_rhs => enter [2, w]; rw [Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_comm
private lemma exists_kronecker_lex_topSet {d b : ℕ} {u : Fin d → ℝ} {v : Fin b → ℝ}
    (hu_anti : Antitone u) (hv_nn : ∀ k, 0 ≤ v k) (hu_nn : ∀ j, 0 ≤ u j) (w : ℕ) :
    ∃ S : Finset (Fin d × Fin b), S.card ≤ w ∧
      (∀ {j₁ j₂ : Fin d} {k : Fin b}, j₁ ≤ j₂ → (j₂, k) ∈ S → (j₁, k) ∈ S) ∧
      ∑ jk ∈ S, u jk.1 * v jk.2 =
        kyFanNorm w (Matrix.diagonal fun jk : Fin d × Fin b ↦ ((u jk.1 * v jk.2 : ℝ) : ℂ)) ∧
      ∀ {u' : Fin d → ℝ}, (∀ j, 0 ≤ u' j) → ∑ jk ∈ S, u' jk.1 * v jk.2 ≤
        kyFanNorm w (Matrix.diagonal fun jk : Fin d × Fin b ↦ ((u' jk.1 * v jk.2 : ℝ) : ℂ)) := by
  let e₀ : Fin (d * b) ≃ Fin d × Fin b := finProdFinEquiv.symm
  let key : Fin (d * b) → OrderDual ℝ ×ₗ Fin d ×ₗ Fin b :=
    fun m ↦ toLex (OrderDual.toDual (u (e₀ m).1 * v (e₀ m).2), toLex (e₀ m))
  have hkey_inj : Function.Injective key := fun m₁ m₂ h ↦
    e₀.injective (by simpa [key] using congrArg (fun x ↦ ofLex (ofLex x).2) h)
  let σ : Equiv.Perm (Fin (d * b)) := Tuple.sort key; let π := σ.trans e₀
  have hstrict : StrictMono (key ∘ σ) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp σ.injective)
  let S : Finset (Fin d × Fin b) := Finset.univ.filter fun jk ↦ (π.symm jk : ℕ) < w
  have hS_card : S.card ≤ w := (Finset.card_le_card_of_injOn (fun jk ↦ (π.symm jk : ℕ))
    (fun _ hjk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hjk).2)
    (fun _ _ _ _ h ↦ π.symm.injective (Fin.ext h))).trans (by simp)
  have hanti : Antitone ((fun jk : Fin d × Fin b ↦ u jk.1 * v jk.2) ∘ π) := fun m₁ m₂ hm ↦ by
    rcases Prod.Lex.le_iff.mp (Tuple.monotone_sort key hm) with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq (congrArg OrderDual.ofDual h).symm
  refine ⟨S, hS_card, fun {j₁ j₂ k} hj hmem₂ ↦ ?_, ?_, fun {u'} hu' ↦
    sum_le_kyFanNorm_diagonal (fun jk ↦ mul_nonneg (hu' jk.1) (hv_nn jk.2)) S hS_card⟩
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂ ⊢
    suffices hle : key (σ (π.symm (j₁, k))) ≤ key (σ (π.symm (j₂, k))) from
      (Fin.le_def.mp (hstrict.le_iff_le.mp hle)).trans_lt hmem₂
    have hπk (jk) : key (σ (π.symm jk)) =
        toLex (OrderDual.toDual (u jk.1 * v jk.2), toLex jk) := by simp [key, π]
    rw [hπk, hπk]
    rcases (mul_le_mul_of_nonneg_right (hu_anti hj) (hv_nn k)).lt_or_eq with hlt | heq
    · exact le_of_lt (Prod.Lex.left _ _ hlt)
    · rcases hj.lt_or_eq with hltj | rfl
      · rw [heq]; exact le_of_lt (Prod.Lex.right _ (Prod.Lex.left _ _ hltj))
      · exact le_rfl
  · rw [kyFanNorm_diagonal_of_antitone (fun jk ↦ mul_nonneg (hu_nn jk.1) (hv_nn jk.2)) π hanti w]
    exact Finset.sum_bij (fun jk _ ↦ π.symm jk)
      (fun _ hjk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjk).2⟩)
      (fun _ _ _ _ h ↦ π.symm.injective h)
      (fun m hm ↦ ⟨π m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hm).2⟩, by simp⟩) fun _ _ ↦ by simp


/-! ### Section VIII: Convex Isometric Decomposition and Replacement Channels -/

private lemma tensorChannel_sum_left {ι A B D : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (s : Finset ι) (c : ι → ℂ) (Φ : ι → HomMat A D) (X : EndMat (A × B)) :
    tensorChannel (∑ z ∈ s, c z • Φ z) LinearMap.id X =
      ∑ z ∈ s, c z • tensorChannel (Φ z) LinearMap.id X := by
  classical
  have hadd (Φ₁ Φ₂ : HomMat A D) : tensorChannel (Φ₁ + Φ₂) LinearMap.id X =
      tensorChannel Φ₁ LinearMap.id X + tensorChannel Φ₂ LinearMap.id X := by
    simp [tensorChannel_def, Matrix.add_kronecker, Finset.sum_add_distrib]
  have hsmul (a : ℂ) (Ψ : HomMat A D) :
      tensorChannel (a • Ψ) LinearMap.id X = a • tensorChannel Ψ LinearMap.id X := by
    simp [tensorChannel_def, Matrix.smul_kronecker, smul_comm _ a, Finset.smul_sum]
  induction s using Finset.induction_on with
  | empty => simp [tensorChannel_def]
  | @insert z₀ s hz ih => rw [Finset.sum_insert hz, Finset.sum_insert hz, hadd, hsmul, ih]

/-- Convex isometric post/preprocessing implies quantum channel majorization. -/
theorem channelMajorizedBy_of_convex_isometric_comp {ι C D C' D' : Type*} [Fintype ι] [Fintype C]
    [DecidableEq C] [Nonempty C] [Fintype D] [Fintype C'] [DecidableEq C']
    [Fintype D'] [DecidableEq D'] {ℳ : HomMat C D} {𝒩 : HomMat C' D'} {q : ι → ℝ}
    {𝒱 : ι → HomMat D' D} {ℰ_pre : ι → HomMat C C'} (h𝒩 : IsQuantumChannel 𝒩)
    (hq : ∀ z, 0 ≤ q z) (hq_sum : ∑ z, q z = 1) (h𝒱 : ∀ z, IsIsometricChannel (𝒱 z))
    (hℰ_pre : ∀ z, IsQuantumChannel (ℰ_pre z))
    (hℳ_eq : ℳ = ∑ z : ι, (q z : ℂ) • ((𝒱 z).comp (𝒩.comp (ℰ_pre z)))) :
    ChannelMajorizedBy ℳ 𝒩 := by
  have hℳ : IsQuantumChannel ℳ := hℳ_eq ▸ IsQuantumChannel.convex_sum hq hq_sum
    fun z ↦ (h𝒱 z).isQuantumChannel.comp (h𝒩.comp (hℰ_pre z))
  intro a b ℓ p ρ _ _ hE; rw [channelGameReward_le_iff hℳ hE.1 hE.2.2]; intro ℰ hℰ
  let F (z : ι) (x : Fin ℓ) :=
    kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp ((ℰ_pre z).comp ℰ)) LinearMap.id (ρ x))
  have hterm (x : Fin ℓ) : kyFanNorm (x.val + 1)
      (tensorChannel (ℳ.comp ℰ) LinearMap.id (ρ x)) ≤ ∑ z : ι, q z * F z x := by
    have hcomp : ℳ.comp ℰ = ∑ z : ι, (q z : ℂ) • ((𝒱 z).comp (𝒩.comp ((ℰ_pre z).comp ℰ))) := by
      ext X i j; simp [hℳ_eq, LinearMap.sum_apply, Matrix.sum_apply]
    rw [hcomp, tensorChannel_sum_left]
    refine (kyFanNorm_fin_sum_le Finset.univ (x.val + 1) _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    rw [kyFanNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hq z),
      show tensorChannel ((𝒱 z).comp (𝒩.comp ((ℰ_pre z).comp ℰ))) LinearMap.id (ρ x) =
        tensorChannel (𝒱 z) LinearMap.id
          (tensorChannel (𝒩.comp ((ℰ_pre z).comp ℰ)) LinearMap.id (ρ x)) by
        rw [tensorChannel_comp, LinearMap.id_comp],
      kyFanNorm_tensorChannel_isometric (h𝒱 z) IsIsometricChannel.id]
  calc ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (tensorChannel (ℳ.comp ℰ) LinearMap.id (ρ x))
      ≤ ∑ x : Fin ℓ, p x * ∑ z : ι, q z * F z x :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hterm x) (hE.1 x)
    _ = ∑ z : ι, q z * ∑ x : Fin ℓ, p x * F z x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ z : ι, q z * channelGameReward 𝒩 p ρ := Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left
          (le_channelGameReward h𝒩 ((hℰ_pre z).comp hℰ) hE.1 hE.2.2) (hq z)
    _ = channelGameReward 𝒩 p ρ := by rw [← Finset.sum_mul, hq_sum, one_mul]

/-- Post-composing a channel with an isometric channel leaves expected rewards unchanged. -/
theorem channelGameReward_isometric_comp {A B C D D' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [Fintype D] [DecidableEq D] [Fintype D'] {ℓ : ℕ}
    {𝒱 : HomMat D D'} (h𝒱 : IsIsometricChannel 𝒱) (𝒩 : HomMat C D) (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat (A × B)) :
    channelGameReward (𝒱.comp 𝒩) p ρ = channelGameReward 𝒩 p ρ := by
  rw [channelGameReward_def, channelGameReward_def]; congr 1; ext r
  refine exists_congr fun ℰ ↦ and_congr_right fun _ ↦ ?_
  have hEq : (∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
        (tensorChannel ((𝒱.comp 𝒩).comp ℰ) LinearMap.id (ρ x))) =
      ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) :=
    Finset.sum_congr rfl fun x _ ↦ congrArg (p x * ·) <| by
      have hc : tensorChannel ((𝒱.comp 𝒩).comp ℰ) LinearMap.id (ρ x) =
          tensorChannel 𝒱 LinearMap.id (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) := by
        rw [tensorChannel_comp, LinearMap.comp_assoc, LinearMap.id_comp]
      rw [hc, kyFanNorm_tensorChannel_isometric h𝒱 IsIsometricChannel.id]
  rw [hEq]

/-- Exact expected reward of a replacement channel. -/
theorem channelGameReward_replacementChannel {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [Nonempty C] [Fintype D] {ℓ : ℕ} {σ : EndMat D}
    (hσ : σ.IsDensityMatrix) {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)} (hp : ∀ x, 0 ≤ p x)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) : channelGameReward (replacementChannel C σ) p ρ =
      ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (σ ⊗ₖ (ρ x).partialTraceLeft) := by
  classical
  have hrep_id (ℰ : HomMat A C) (hℰ : IsQuantumChannel ℰ) (X : EndMat (A × B)) :
      tensorChannel ((replacementChannel C σ).comp ℰ) LinearMap.id X =
        σ ⊗ₖ X.partialTraceLeft := by
    have hcomp : (replacementChannel C σ).comp ℰ = replacementChannel A σ := LinearMap.ext fun Y ↦
      by rw [LinearMap.comp_apply, replacementChannel_apply, replacementChannel_apply,
        isTracePreserving_iff.mp hℰ.isTracePreserving Y]
    have htr (i j : A) : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> simp [hij, Matrix.trace]
    rw [hcomp]; ext ⟨d₁, b₁⟩ ⟨d₂, b₂⟩
    simp only [tensorChannel_def, replacementChannel_apply, LinearMap.id_coe, id_eq,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, htr, Matrix.single_apply,
      Matrix.partialTraceLeft_apply, smul_eq_mul, ite_and, ite_mul, mul_ite, mul_one, mul_zero,
      zero_mul]; simp [Finset.mul_sum, mul_comm]
  refine le_antisymm ((channelGameReward_le_iff (isQuantumChannel_replacementChannel hσ) hp hρ).mpr
    fun ℰ hℰ ↦ by simp_rw [hrep_id ℰ hℰ]; exact le_rfl) ?_
  let c₀ : C := Classical.arbitrary C
  have hℰ₀ : IsQuantumChannel (replacementChannel A (basisState c₀)) :=
    isQuantumChannel_replacementChannel (isDensityMatrix_basisState c₀)
  simpa [hrep_id _ hℰ₀] using
    le_channelGameReward (isQuantumChannel_replacementChannel hσ) hℰ₀ hp hρ

private lemma sum_prod_mem_eq {d b : ℕ} (S : Finset (Fin d × Fin b)) (g : Fin d → Fin b → ℝ) :
    ∑ jk ∈ S, g jk.1 jk.2 =
      ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ (j, k) ∈ S), g j k := by
  have hS : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [hS, Finset.sum_filter]
  simp only [Finset.sum_filter, ← Fintype.sum_prod_type']

/-- Eigenvalue majorization of PSD `M` by `N` implies Ky Fan dominance on `M ⊗ₖ Q` vs `N ⊗ₖ Q`. -/
theorem kyFanNorm_kronecker_le_of_majorizedBy {D B : Type*} [Fintype D] [DecidableEq D]
    [Fintype B] {M N : EndMat D} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hM.isHermitian.eigenvalues₀ hN.isHermitian.eigenvalues₀)
    {Q : EndMat B} (hQ : Q.PosSemidef) (w : ℕ) : kyFanNorm w (M ⊗ₖ Q) ≤ kyFanNorm w (N ⊗ₖ Q) := by
  classical
  let d := Fintype.card D; let b := Fintype.card B
  let uM := hM.isHermitian.eigenvalues₀; let uN := hN.isHermitian.eigenvalues₀
  let vQ := hQ.isHermitian.eigenvalues₀
  rw [kyFanNorm_kronecker_eq_diagonal_eigenvalues₀ hM hQ w,
    kyFanNorm_kronecker_eq_diagonal_eigenvalues₀ hN hQ w]
  obtain ⟨S, _, hS_mono, hS_eq, hS_le⟩ := exists_kronecker_lex_topSet
    hM.isHermitian.eigenvalues₀_antitone (eigenvalues₀_nonneg_of_posSemidef hQ)
    (eigenvalues₀_nonneg_of_posSemidef hM) w
  rw [← hS_eq]; refine le_trans ?_ (hS_le (eigenvalues₀_nonneg_of_posSemidef hN))
  let C_wt : Fin d → ℝ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ (j, k) ∈ S), vQ k
  have hprod (u : Fin d → ℝ) : ∑ jk ∈ S, u jk.1 * vQ jk.2 = ∑ j : Fin d, C_wt j * u j := by
    rw [sum_prod_mem_eq S fun j k ↦ u j * vQ k]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, mul_comm]
  rw [hprod uM, hprod uN, sum_fin_mul_eq_sum_diff_prefix C_wt uM,
    sum_fin_mul_eq_sum_diff_prefix C_wt uN]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
  · have hsub := (TauCeti.weaklySubmajorizedBy_iff.mp hmaj.weaklySubmajorizedBy) (k.val + 1)
    rw [TauCeti.decSort_eq_self_of_antitone hM.isHermitian.eigenvalues₀_antitone,
      TauCeti.decSort_eq_self_of_antitone hN.isHermitian.eigenvalues₀_antitone,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hsub
    have hflt : (Finset.univ.filter fun j : Fin d ↦ j.val ≤ k.val) = finLt d (k.val + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rwa [hflt]
  · split_ifs
    · refine sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun m _ _ ↦ eigenvalues₀_nonneg_of_posSemidef hQ m)
      exact fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, hS_mono (Fin.le_def.mpr (Nat.le_succ _)) (Finset.mem_filter.mp hm).2⟩
    · exact sub_nonneg.mpr (Finset.sum_nonneg fun m _ ↦ eigenvalues₀_nonneg_of_posSemidef hQ m)

private lemma kyFanNorm_kronecker_fin1 {E : Type*} [Fintype E] (M : EndMat E) (w : ℕ) :
    kyFanNorm w (M ⊗ₖ (1 : EndMat (Fin 1))) = kyFanNorm w M := by
  classical
  let e : E × Fin 1 ≃ E := Equiv.prodUnique E (Fin 1)
  have hiso : M ⊗ₖ (1 : EndMat (Fin 1)) = isometricChannel (permIsometry e.symm) M := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases j₁; fin_cases j₂
    rw [isometricChannel_permIsometry_apply]; simp [e]
  rw [hiso, kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry e.symm)]

/-- Replacement channels are channel-majorized iff their output eigenvalue vectors are majorized. -/
theorem channelMajorizedBy_replacementChannel_iff {C C' D : Type*} [Fintype C] [Nonempty C]
    [Fintype C'] [Nonempty C'] [Fintype D] [DecidableEq D] {ρ_M ρ_N : EndMat D}
    (hρ_M : ρ_M.IsDensityMatrix) (hρ_N : ρ_N.IsDensityMatrix) :
    ChannelMajorizedBy (replacementChannel C ρ_M) (replacementChannel C' ρ_N) ↔
      TauCeti.MajorizedBy hρ_M.isHermitian.eigenvalues₀ hρ_N.isHermitian.eigenvalues₀ := by
  refine ⟨fun hMN ↦ ?_, fun hmaj a b ℓ p ρ _ _ hE ↦ ?_⟩
  · rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_iff.mpr fun w ↦ ?_, ?_⟩
    · rw [TauCeti.decSort_eq_self_of_antitone hρ_M.isHermitian.eigenvalues₀_antitone,
        TauCeti.decSort_eq_self_of_antitone hρ_N.isHermitian.eigenvalues₀_antitone]
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      have hw' : 0 < w := Nat.pos_of_ne_zero hw
      let x₀ : Fin w := ⟨w - 1, Nat.sub_lt hw' Nat.one_pos⟩
      let p : Fin w → ℝ := fun x ↦ if x = x₀ then 1 else 0
      have h1_dm : (1 : EndMat (Fin 1 × Fin 1)).IsDensityMatrix := by
        simpa [maxMixedState_def] using isDensityMatrix_maxMixedState (Fin 1 × Fin 1)
      have hE : IsChannelGameEnsemble p (fun _ ↦ (1 : EndMat (Fin 1 × Fin 1))) :=
        ⟨fun x ↦ by dsimp [p]; split_ifs <;> norm_num, by simp [p], fun _ ↦ h1_dm⟩
      have hle := hMN 1 1 w p _ Nat.one_pos Nat.one_pos hE
      have hpt : (1 : EndMat (Fin 1 × Fin 1)).partialTraceLeft = 1 := by
        ext i j; simp [Matrix.partialTraceLeft_apply, Matrix.one_apply]
      rw [channelGameReward_replacementChannel hρ_M hE.1 hE.2.2,
        channelGameReward_replacementChannel hρ_N hE.1 hE.2.2,
        Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [p, hx]) (by simp),
        Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [p, hx]) (by simp)] at hle
      simp only [p, ↓reduceIte, one_mul, x₀, Nat.sub_add_cancel hw', hpt, kyFanNorm_kronecker_fin1,
        PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hρ_M.posSemidef,
        PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hρ_N.posSemidef] at hle
      rwa [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    · rw [sum_eigenvalues₀_eq_re_trace, sum_eigenvalues₀_eq_re_trace, hρ_M.re_trace, hρ_N.re_trace]
  · rw [channelGameReward_replacementChannel hρ_M hE.1 hE.2.2,
      channelGameReward_replacementChannel hρ_N hE.1 hE.2.2]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (kyFanNorm_kronecker_le_of_majorizedBy hρ_M.posSemidef hρ_N.posSemidef hmaj
        (hE.2.2 x).posSemidef.partialTraceLeft _) (hE.1 x)

/-! ### Classical Channels: Game Reduction, `2 → 3` Counterexample, and Repaired Converse -/

/-- Classical channel $X \mapsto \sum_y (\sum_c P_{y,c} X_{c,c}) \ket{y}\!\bra{y}$. -/
def classicalChannel {C D : Type*} [Fintype C] [DecidableEq D] (P : Matrix D C ℝ) : HomMat C D :=
  { toFun X := Matrix.diagonal fun y ↦ ∑ c : C, (P y c : ℂ) * X c c
    map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib, ← Matrix.diagonal_add]
    map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm, ← Matrix.diagonal_smul] }
theorem classicalChannel_def {C D : Type*} [Fintype C] [DecidableEq D] (P : Matrix D C ℝ)
    (X : EndMat C) :
    classicalChannel P X = Matrix.diagonal fun y ↦ ∑ c : C, (P y c : ℂ) * X c c := by rfl
@[simp, grind =] theorem classicalChannel_apply {C D : Type*} [Fintype C] [DecidableEq D]
    (P : Matrix D C ℝ) (X : EndMat C) (y₁ y₂ : D) :
    classicalChannel P X y₁ y₂ = if y₁ = y₂ then ∑ c : C, (P y₁ c : ℂ) * X c c else 0 := by
  simp [classicalChannel_def, Matrix.diagonal_apply]
@[simp] theorem classicalChannel_basisState {C D : Type*} [Fintype C] [DecidableEq C]
    [DecidableEq D] (P : Matrix D C ℝ) (c : C) :
    classicalChannel P (basisState c) = Matrix.diagonal fun y ↦ (P y c : ℂ) :=
  Matrix.ext fun y₁ y₂ ↦ by by_cases h : y₁ = y₂ <;> simp [classicalChannel_apply, h,
    basisState_apply]
theorem isQuantumChannel_classicalChannel {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] {P : Matrix D C ℝ} (hP : P ∈ Matrix.colStochasticSet D C) :
    IsQuantumChannel (classicalChannel P) := by
  obtain ⟨hP_nn, hP_sum⟩ := Matrix.mem_colStochasticSet_iff.mp hP
  have hchoi : choiMatrix (classicalChannel P) =
      Matrix.diagonal fun cd : C × D ↦ (P cd.2 cd.1 : ℂ) := by
    ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩; rw [choiMatrix_apply]
    by_cases hc : c₁ = c₂
    · subst hc; rw [← basisState_def, classicalChannel_basisState]
      by_cases hd : d₁ = d₂ <;> simp [hd, Prod.ext_iff]
    · have h0 (c : C) : Matrix.single c₁ c₂ (1 : ℂ) c c = 0 := by
        simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        rintro rfl rfl; exact hc rfl
      by_cases hd : d₁ = d₂ <;> simp [classicalChannel_apply, h0, hc, hd, Prod.ext_iff]
  refine isQuantumChannel_iff.mpr ⟨isCPMap_iff.mpr (hchoi ▸
      Matrix.posSemidef_diagonal_iff.mpr fun cd ↦ by simpa using hP_nn cd.2 cd.1),
    isTracePreserving_iff.mpr fun X ↦ ?_⟩
  simp only [classicalChannel_def, Matrix.trace_diagonal]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, hP_sum, Complex.ofReal_one, one_mul]; rfl

/-- Joint probability matrix predicate $t_{w, z} \ge 0$ and $\sum_{w, z} t_{w, z} = 1$. -/
def IsJointProbMatrix {Z : Type*} [Fintype Z] {ℓ : ℕ} (T : Matrix (Fin ℓ) Z ℝ) : Prop :=
  (∀ w z, 0 ≤ T w z) ∧ ∑ w : Fin ℓ, ∑ z : Z, T w z = 1
theorem isJointProbMatrix_iff {Z : Type*} [Fintype Z] {ℓ : ℕ} {T : Matrix (Fin ℓ) Z ℝ} :
    IsJointProbMatrix T ↔ (∀ w z, 0 ≤ T w z) ∧ ∑ w : Fin ℓ, ∑ z : Z, T w z = 1 := by rfl
/-- Classical correlated-source gambling game success probability $\mathrm{Prob}_T(\mathcal{N})$. -/
def classicalChannelGameProb {C D Z : Type*} [Fintype D] [DecidableEq D] [Fintype Z]
    {ℓ : ℕ} (T : Matrix (Fin ℓ) Z ℝ) (P : Matrix D C ℝ) : ℝ :=
  ∑ z : Z, sSup (Set.range fun c : C ↦
    ∑ w : Fin ℓ, T w z * kyFanNorm (w.val + 1) (Matrix.diagonal fun y : D ↦ (P y c : ℂ)))
theorem classicalChannelGameProb_def {C D Z : Type*} [Fintype D] [DecidableEq D]
    [Fintype Z] {ℓ : ℕ} (T : Matrix (Fin ℓ) Z ℝ) (P : Matrix D C ℝ) :
    classicalChannelGameProb T P = ∑ z : Z, sSup (Set.range fun c : C ↦
      ∑ w : Fin ℓ, T w z * kyFanNorm (w.val + 1) (Matrix.diagonal fun y : D ↦ (P y c : ℂ))) := by
  rfl

private lemma channelGameReward_classicalChannel_unentangled {A B C D : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [Nonempty C] [Fintype D]
    [DecidableEq D] {ℓ : ℕ} {P : Matrix D C ℝ} (hP : P ∈ Matrix.colStochasticSet D C)
    {ω₀ : EndMat A} (hω₀ : ω₀.IsDensityMatrix) {p : Fin ℓ → ℝ} {σ_B : Fin ℓ → EndMat B}
    (hp : ∀ x, 0 ≤ p x) (hσ_B : ∀ x, (σ_B x).IsDensityMatrix) :
    channelGameReward (classicalChannel P) p (fun x ↦ ω₀ ⊗ₖ σ_B x) =
      sSup (Set.range fun c : C ↦ ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
        (Matrix.diagonal (fun y : D ↦ (P y c : ℂ)) ⊗ₖ σ_B x)) := by
  classical
  let K (c : C) (x : Fin ℓ) :=
    kyFanNorm (x.val + 1) (Matrix.diagonal (fun y : D ↦ (P y c : ℂ)) ⊗ₖ σ_B x)
  have hρ (x) : (ω₀ ⊗ₖ σ_B x).IsDensityMatrix := isDensityMatrix_kronecker hω₀ (hσ_B x)
  have hbdd : BddAbove (Set.range fun c : C ↦ ∑ x : Fin ℓ, p x * K c x) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · rw [channelGameReward_le_iff (isQuantumChannel_classicalChannel hP) hp hρ]; intro ℰ hℰ
    let τ := ℰ ω₀; have hτ : τ.IsDensityMatrix := hℰ.isDensityMatrix hω₀
    let q : C → ℝ := fun c ↦ RCLike.re (τ c c)
    have hq_nn (c : C) : 0 ≤ q c := (Complex.nonneg_iff.mp hτ.posSemidef.diag_nonneg).1
    have hq_eq (c : C) : τ c c = (q c : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hτ.posSemidef.diag_nonneg).2.symm
    have hq_sum : ∑ c : C, q c = 1 := by simp [q, Matrix.trace, Matrix.diag_apply, ← hτ.re_trace]
    have hconv (x : Fin ℓ) : kyFanNorm (x.val + 1)
        (tensorChannel ((classicalChannel P).comp ℰ) LinearMap.id (ω₀ ⊗ₖ σ_B x)) ≤
        ∑ c : C, q c * K c x := by
      have hmat : tensorChannel ((classicalChannel P).comp ℰ) LinearMap.id (ω₀ ⊗ₖ σ_B x) =
          ∑ c : C, (q c : ℂ) • (Matrix.diagonal (fun y : D ↦ (P y c : ℂ)) ⊗ₖ σ_B x) := by
        rw [tensorChannel_kronecker, LinearMap.comp_apply, LinearMap.id_coe, id_eq]
        ext ⟨d₁, b₁⟩ ⟨d₂, b₂⟩; by_cases hd : d₁ = d₂ <;>
          simp [classicalChannel_apply, hd, τ, hq_eq, Matrix.sum_apply, Finset.sum_mul,
            mul_assoc, mul_left_comm]
      rw [hmat]; refine (kyFanNorm_fin_sum_le Finset.univ (x.val + 1) _).trans
        (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [kyFanNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hq_nn c)]
    calc ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
            (tensorChannel ((classicalChannel P).comp ℰ) LinearMap.id (ω₀ ⊗ₖ σ_B x))
        ≤ ∑ x : Fin ℓ, p x * ∑ c : C, q c * K c x :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hconv x) (hp x)
      _ = ∑ c : C, q c * ∑ x : Fin ℓ, p x * K c x := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ c : C, q c * sSup (Set.range fun c' : C ↦ ∑ x : Fin ℓ, p x * K c' x) :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (le_csSup hbdd (Set.mem_range_self c)) (hq_nn c)
      _ = _ := by rw [← Finset.sum_mul, hq_sum, one_mul]
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨c, rfl⟩
    have hmat (x) : tensorChannel ((classicalChannel P).comp (replacementChannel A (basisState c)))
        LinearMap.id (ω₀ ⊗ₖ σ_B x) = Matrix.diagonal (fun y : D ↦ (P y c : ℂ)) ⊗ₖ σ_B x := by
      rw [tensorChannel_kronecker, LinearMap.comp_apply, replacementChannel_apply, hω₀.trace,
        one_smul, classicalChannel_basisState, LinearMap.id_coe, id_eq]
    simpa [K, hmat] using le_channelGameReward (isQuantumChannel_classicalChannel hP)
      (isQuantumChannel_replacementChannel (isDensityMatrix_basisState c)) hp hρ

private lemma mul_sSup_range_of_nonneg {α : Type*} [Finite α] [Nonempty α] {c : ℝ} (hc : 0 ≤ c)
    (f : α → ℝ) : c * sSup (Set.range f) = sSup (Set.range fun a ↦ c * f a) := by
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ha ▸
    mul_le_mul_of_nonneg_left (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self a)) hc)
  rcases hc.eq_or_lt with rfl | hpos
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    exact (zero_mul _).trans_le ((le_csSup (Set.finite_range _).bddAbove
      (Set.mem_range_self a₀)).trans' (by simp))
  · rw [← le_div_iff₀' hpos]; refine csSup_le (Set.range_nonempty f) ?_; rintro _ ⟨a, rfl⟩
    rw [le_div_iff₀' hpos]; exact le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩

private lemma classicalChannelGameProb_le_of_fin1 {C D C' D' Z : Type*} [Fintype C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Fintype C'] [Nonempty C'] [Fintype D'] [DecidableEq D'] [Fintype Z]
    {ℓ : ℕ} {P_M : Matrix D C ℝ} {P_N : Matrix D' C' ℝ} (hPM : P_M ∈ Matrix.colStochasticSet D C)
    (hPN : P_N ∈ Matrix.colStochasticSet D' C')
    (h1 : ∀ p : Fin ℓ → ℝ, (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      channelGameReward (classicalChannel P_M) p
        (fun _ ↦ basisState (0 : Fin 1) ⊗ₖ (1 : EndMat (Fin 1))) ≤
      channelGameReward (classicalChannel P_N) p
        (fun _ ↦ basisState (0 : Fin 1) ⊗ₖ (1 : EndMat (Fin 1))))
    {T : Matrix (Fin ℓ) Z ℝ} (hT : ∀ w z, 0 ≤ T w z) :
    classicalChannelGameProb T P_M ≤ classicalChannelGameProb T P_N := by
  rw [classicalChannelGameProb_def, classicalChannelGameProb_def]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  let s_z : ℝ := ∑ w : Fin ℓ, T w z
  have h1_dm : (1 : EndMat (Fin 1)).IsDensityMatrix := by
    simpa [maxMixedState_def] using isDensityMatrix_maxMixedState (Fin 1)
  rcases (Finset.sum_nonneg fun w _ ↦ hT w z).eq_or_lt with hs0 | hs_pos
  · have hT0 (w) : T w z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hT w z).mp hs0.symm w (Finset.mem_univ w)
    simp [hT0]
  · let p_z : Fin ℓ → ℝ := fun w ↦ T w z / s_z
    have hs_pos' : 0 < s_z := hs_pos
    have hp_nn (w) : 0 ≤ p_z w := div_nonneg (hT w z) hs_pos'.le
    have hp_sum : ∑ w, p_z w = 1 := by rw [← Finset.sum_div, div_self hs_pos'.ne']
    have hle := mul_le_mul_of_nonneg_left (h1 p_z hp_nn hp_sum) hs_pos'.le
    rw [channelGameReward_classicalChannel_unentangled hPM (isDensityMatrix_basisState 0) hp_nn
        (fun _ ↦ h1_dm), channelGameReward_classicalChannel_unentangled hPN
        (isDensityMatrix_basisState 0) hp_nn (fun _ ↦ h1_dm),
      mul_sSup_range_of_nonneg hs_pos'.le, mul_sSup_range_of_nonneg hs_pos'.le] at hle
    have hSideM :
        sSup (Set.range fun c : C ↦ s_z * ∑ w : Fin ℓ, p_z w * kyFanNorm (w.val + 1)
          (Matrix.diagonal (fun y : D ↦ (P_M y c : ℂ)) ⊗ₖ (1 : EndMat (Fin 1)))) =
        sSup (Set.range fun c : C ↦ ∑ w : Fin ℓ, T w z *
          kyFanNorm (w.val + 1) (Matrix.diagonal fun y : D ↦ (P_M y c : ℂ))) :=
      congrArg (sSup ∘ Set.range) (funext fun c ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [kyFanNorm_kronecker_fin1, ← mul_assoc]; dsimp only [p_z]
        rw [mul_div_cancel₀ _ hs_pos'.ne'])
    have hSideN :
        sSup (Set.range fun c : C' ↦ s_z * ∑ w : Fin ℓ, p_z w * kyFanNorm (w.val + 1)
          (Matrix.diagonal (fun y : D' ↦ (P_N y c : ℂ)) ⊗ₖ (1 : EndMat (Fin 1)))) =
        sSup (Set.range fun c : C' ↦ ∑ w : Fin ℓ, T w z *
          kyFanNorm (w.val + 1) (Matrix.diagonal fun y : D' ↦ (P_N y c : ℂ))) :=
      congrArg (sSup ∘ Set.range) (funext fun c ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [kyFanNorm_kronecker_fin1, ← mul_assoc]; dsimp only [p_z]
        rw [mul_div_cancel₀ _ hs_pos'.ne'])
    rwa [hSideM, hSideN] at hle

/-- Quantum channel majorization of classical channels implies dominance in all classical games. -/
theorem classicalChannelGameProb_le_of_channelMajorizedBy {C D C' D' Z : Type*} [Fintype C]
    [Nonempty C] [Fintype D] [DecidableEq D] [Fintype C'] [Nonempty C'] [Fintype D']
    [DecidableEq D'] [Fintype Z] {ℓ : ℕ} {P_M : Matrix D C ℝ} {P_N : Matrix D' C' ℝ}
    (hPM : P_M ∈ Matrix.colStochasticSet D C) (hPN : P_N ∈ Matrix.colStochasticSet D' C')
    (hMN : ChannelMajorizedBy (classicalChannel P_M) (classicalChannel P_N))
    {T : Matrix (Fin ℓ) Z ℝ} (hT : ∀ w z, 0 ≤ T w z) :
    classicalChannelGameProb T P_M ≤ classicalChannelGameProb T P_N := by
  have h1_dm : (1 : EndMat (Fin 1)).IsDensityMatrix := by
    simpa [maxMixedState_def] using isDensityMatrix_maxMixedState (Fin 1)
  exact classicalChannelGameProb_le_of_fin1 hPM hPN (fun p hp hp_s ↦ hMN 1 1 ℓ p _ Nat.one_pos
    Nat.one_pos ⟨hp, hp_s, fun _ ↦ isDensityMatrix_kronecker (isDensityMatrix_basisState 0) h1_dm⟩)
    hT

private lemma kyFanNorm_fin3_pair_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kyFanNorm 1 (Matrix.diagonal fun y : Fin 3 ↦ ((![a, b, b] y : ℝ) : ℂ)) ≤ max a b ∧
      kyFanNorm 2 (Matrix.diagonal fun y : Fin 3 ↦ ((![a, b, b] y : ℝ) : ℂ)) ≤
        max (a + b) (2 * b) := by
  let v : Fin 3 → ℝ := ![a, b, b]; have hv (y) : 0 ≤ v y := by fin_cases y <;> simp [v, ha, hb]
  let e := (Fintype.equivFin (Fin 3)).symm
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (v ∘ e)
  have hanti : Antitone (v ∘ σ.trans e) := by
    change Antitone ((v ∘ e) ∘ σ); rw [← hσ]; exact TauCeti.decSort_antitone _
  let π := σ.trans e
  rw [kyFanNorm_diagonal_of_antitone hv π hanti 1, kyFanNorm_diagonal_of_antitone hv π hanti 2]
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hf1 : finLt (Fintype.card (Fin 3)) 1 = {⟨0, by omega⟩} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  have hf2 : finLt (Fintype.card (Fin 3)) 2 = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hf1, Finset.sum_singleton, hf2, Finset.sum_pair (by simp [Fin.ext_iff])]
  refine ⟨by generalize π ⟨0, _⟩ = y₀; dsimp only [v]; fin_cases y₀ <;> simp, ?_⟩
  have hne : π ⟨0, by omega⟩ ≠ π ⟨1, by omega⟩ := π.injective.ne (by simp [Fin.ext_iff])
  generalize π ⟨0, by omega⟩ = y₀, π ⟨1, by omega⟩ = y₁ at hne ⊢
  fin_cases y₀ <;> fin_cases y₁
  · exact absurd rfl hne
  · exact le_max_left (a + b) (2 * b)
  · exact le_max_left (a + b) (2 * b)
  · exact (add_comm b a).trans_le (le_max_left (a + b) (2 * b))
  · exact absurd rfl hne
  · exact (two_mul b).symm.trans_le (le_max_right (a + b) (2 * b))
  · exact (add_comm b a).trans_le (le_max_left (a + b) (2 * b))
  · exact (two_mul b).symm.trans_le (le_max_right (a + b) (2 * b))
  · exact absurd rfl hne

/-- Explicit `2 → 3` classical channel counterexample refuting the unrestricted converse. -/
theorem exists_classicalChannel_prob_eq_not_channelMajorizedBy :
    ∃ P_aligned P_misaligned : Matrix (Fin 3) (Fin 2) ℝ,
      P_aligned ∈ Matrix.colStochasticSet (Fin 3) (Fin 2) ∧
      P_misaligned ∈ Matrix.colStochasticSet (Fin 3) (Fin 2) ∧
      (∀ (ℓ : ℕ) (Z : Type u) [Fintype Z] (T : Matrix (Fin ℓ) Z ℝ),
        classicalChannelGameProb T P_aligned = classicalChannelGameProb T P_misaligned) ∧
      ¬ ChannelMajorizedBy (classicalChannel P_aligned) (classicalChannel P_misaligned) := by
  let P_a : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3 / 5, 1 / 2], ![1 / 5, 1 / 2], ![1 / 5, 0]]
  let P_m : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3 / 5, 0], ![1 / 5, 1 / 2], ![1 / 5, 1 / 2]]
  have hPa : P_a ∈ Matrix.colStochasticSet (Fin 3) (Fin 2) := Matrix.mem_colStochasticSet_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_a],
     fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three, P_a] <;> norm_num⟩
  have hPm : P_m ∈ Matrix.colStochasticSet (Fin 3) (Fin 2) := Matrix.mem_colStochasticSet_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_m],
     fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three, P_m] <;> norm_num⟩
  refine ⟨P_a, P_m, hPa, hPm, fun ℓ Z _ T ↦ ?_, fun hMN ↦ ?_⟩
  · rw [classicalChannelGameProb_def, classicalChannelGameProb_def]
    have hcol (c : Fin 2) (w : ℕ) : kyFanNorm w (Matrix.diagonal fun y : Fin 3 ↦ (P_a y c : ℂ)) =
        kyFanNorm w (Matrix.diagonal fun y : Fin 3 ↦ (P_m y c : ℂ)) := by
      fin_cases c <;> dsimp only
      · congr 1; ext y₁ y₂; fin_cases y₁ <;> fin_cases y₂ <;> simp [P_a, P_m]
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have hiso : (Matrix.diagonal fun y : Fin 3 ↦ (P_m y 1 : ℂ)) =
            isometricChannel (permIsometry π) (Matrix.diagonal fun y : Fin 3 ↦ (P_a y 1 : ℂ)) := by
          ext y₁ y₂; rw [isometricChannel_permIsometry_apply]
          fin_cases y₁ <;> fin_cases y₂ <;> simp [π, Equiv.swap_apply_def, P_a, P_m]
        exact ((congrArg (kyFanNorm w) hiso).trans
          (kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry π) _ _)).symm
    exact Finset.sum_congr rfl fun z _ ↦ congrArg (sSup ∘ Set.range) (funext fun c ↦
      Finset.sum_congr rfl fun w _ ↦ congrArg (T w z * ·) (hcol c (w.val + 1)))
  · have h1_dm : (1 : EndMat (Fin 1)).IsDensityMatrix := by
      simpa [maxMixedState_def] using isDensityMatrix_maxMixedState (Fin 1)
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ρ : Fin 2 → EndMat (Fin 2 × Fin 1) :=
      ![maxMixedState (Fin 2) ⊗ₖ 1, basisState 1 ⊗ₖ 1]
    have hE : IsChannelGameEnsemble p ρ := ⟨fun x ↦ by fin_cases x <;> norm_num [p],
      by simp [Fin.sum_univ_two, p]; norm_num, fun x ↦ by
        fin_cases x
        exacts [isDensityMatrix_kronecker (isDensityMatrix_maxMixedState _) h1_dm,
          isDensityMatrix_kronecker (isDensityMatrix_basisState _) h1_dm]⟩
    have hrew := hMN 2 1 2 p ρ (by decide) (by decide) hE
    obtain ⟨hPa_nn, _⟩ := Matrix.mem_colStochasticSet_iff.mp hPa
    have hL : 31 / 40 ≤ channelGameReward (classicalChannel P_a) p ρ := by
      refine (le_channelGameReward (isQuantumChannel_classicalChannel hPa) IsQuantumChannel.id
        hE.1 hE.2.2).trans' ?_
      rw [Fin.sum_univ_two]; dsimp [p, ρ]
      simp only [tensorChannel_kronecker, LinearMap.id_coe, id_eq,
        kyFanNorm_kronecker_fin1, classicalChannel_basisState]
      have hca : classicalChannel P_a (maxMixedState (Fin 2)) =
          Matrix.diagonal fun y : Fin 3 ↦ (((P_a y 0 + P_a y 1) / 2 : ℝ) : ℂ) := by
        ext y₁ y₂; by_cases hy : y₁ = y₂
        · subst hy; simp [classicalChannel_apply, Fin.sum_univ_two, maxMixedState_apply]; ring
        · simp [classicalChannel_apply, hy]
      rw [hca]
      have h0 := sum_le_kyFanNorm_diagonal (v := fun y : Fin 3 ↦ (P_a y 0 + P_a y 1) / 2)
        (fun y ↦ by linarith [hPa_nn y 0, hPa_nn y 1]) {0} (w := 1) (by decide)
      have h1 := sum_le_kyFanNorm_diagonal (v := fun y : Fin 3 ↦ P_a y 1)
        (fun y ↦ hPa_nn y 1) {0, 1} (w := 2) (by decide)
      rw [Finset.sum_singleton] at h0; rw [Finset.sum_pair (by decide)] at h1
      have h0' : (11 / 20 : ℝ) ≤ _ := (by norm_num [P_a] : (11 / 20 : ℝ) ≤ _).trans h0
      have h1' : (1 : ℝ) ≤ _ := (by norm_num [P_a] : (1 : ℝ) ≤ _).trans h1
      linarith
    have hR : channelGameReward (classicalChannel P_m) p ρ ≤ 30 / 40 := by
      rw [channelGameReward_le_iff (isQuantumChannel_classicalChannel hPm) hE.1 hE.2.2]
      intro ℰ hℰ
      have hout (ω : EndMat (Fin 2)) (hω : ω.IsDensityMatrix) :
          ∃ q ∈ Set.Icc (0 : ℝ) 1, q = RCLike.re (ℰ ω 0 0) ∧ classicalChannel P_m (ℰ ω) =
            Matrix.diagonal fun y : Fin 3 ↦
              ((![3 / 5 * q, 1 / 2 - 3 / 10 * q, 1 / 2 - 3 / 10 * q] y : ℝ) : ℂ) := by
        have hdm := hℰ.isDensityMatrix hω
        let q := RCLike.re (ℰ ω 0 0)
        have hq0 : 0 ≤ q := (Complex.nonneg_iff.mp hdm.posSemidef.diag_nonneg).1
        have hq1_nn : 0 ≤ RCLike.re (ℰ ω 1 1) :=
          (Complex.nonneg_iff.mp hdm.posSemidef.diag_nonneg).1
        have htr := hdm.re_trace
        rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, map_add] at htr
        have hre (c : Fin 2) : ℰ ω c c = (RCLike.re (ℰ ω c c) : ℂ) :=
          Complex.ext rfl (Complex.nonneg_iff.mp hdm.posSemidef.diag_nonneg).2.symm
        have h1_re : RCLike.re (ℰ ω 1 1) = 1 - q := by linarith
        refine ⟨q, ⟨hq0, by linarith⟩, rfl, ?_⟩
        ext y₁ y₂; by_cases hy : y₁ = y₂
        · subst hy; rw [classicalChannel_apply]; simp only [↓reduceIte]
          rw [Fin.sum_univ_two, hre 0, hre 1, h1_re]
          fin_cases y₁ <;> simp only [Matrix.diagonal_apply, ↓reduceIte, P_m] <;>
            · dsimp [q]; push_cast; ring
        · simp [classicalChannel_apply, hy]
      obtain ⟨q₀, ⟨hq₀_0, hq₀_1⟩, hq₀_eq, _⟩ := hout (basisState 0) (isDensityMatrix_basisState 0)
      obtain ⟨q₁, ⟨hq₁_0, hq₁_1⟩, hq₁_eq, hcol₁⟩ :=
        hout (basisState 1) (isDensityMatrix_basisState 1)
      obtain ⟨s, ⟨hs_0, hs_1⟩, hs_eq, hcols⟩ :=
        hout (maxMixedState (Fin 2)) (isDensityMatrix_maxMixedState _)
      have hs_avg : s = (q₀ + q₁) / 2 := by
        have hmm : maxMixedState (Fin 2) =
            (2⁻¹ : ℂ) • basisState 0 + (2⁻¹ : ℂ) • basisState 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [maxMixedState_apply, basisState_apply]
        rw [hs_eq, hmm, map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply,
          Matrix.smul_apply, map_add]
        have hsc (z : ℂ) : RCLike.re ((2⁻¹ : ℂ) • z) = 2⁻¹ * RCLike.re z := by
          rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, smul_eq_mul, RCLike.re_to_complex,
            Complex.re_ofReal_mul, ← RCLike.re_to_complex]
        rw [hsc, hsc, ← hq₀_eq, ← hq₁_eq]; ring
      rw [Fin.sum_univ_two]; dsimp [p, ρ]
      simp only [tensorChannel_kronecker, LinearMap.comp_apply, LinearMap.id_coe, id_eq,
        kyFanNorm_kronecker_fin1, hcols, hcol₁]
      have hb_s := (kyFanNorm_fin3_pair_le (a := 3 / 5 * s) (b := 1 / 2 - 3 / 10 * s)
        (by linarith) (by linarith)).1
      have hb_1 := (kyFanNorm_fin3_pair_le (a := 3 / 5 * q₁) (b := 1 / 2 - 3 / 10 * q₁)
        (by linarith) (by linarith)).2
      rcases max_cases (3 / 5 * s) (1 / 2 - 3 / 10 * s) with ⟨hms, _⟩ | ⟨hms, _⟩ <;>
        rcases max_cases (3 / 5 * q₁ + (1 / 2 - 3 / 10 * q₁))
          (2 * (1 / 2 - 3 / 10 * q₁)) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
        rw [hms] at hb_s <;> rw [hm1] at hb_1 <;>
        linarith [hq₀_0, hq₀_1, hq₁_0, hq₁_1, hs_avg, hb_s, hb_1]
    linarith

private lemma prefixSum_pad_fin_eq {d d' : ℕ} (v : Fin d' → ℝ) (x : Fin d) :
    TauCeti.prefixSum (x.val + 1) v = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ x.val),
      (if h : j.val < d' then v ⟨j.val, h⟩ else 0) := by
  have h0 : ∑ j ∈ (Finset.univ.filter fun j : Fin d ↦ j.val ≤ x.val).filter
      (fun j : Fin d ↦ ¬ j.val < d'), (if h : j.val < d' then v ⟨j.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [TauCeti.prefixSum_def, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun j : Fin d ↦ j.val ≤ x.val) (fun j : Fin d ↦ j.val < d'), h0, add_zero]
  exact Finset.sum_bij (fun (k : Fin d') hk ↦
      ⟨k.val, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hk).2) x.isLt⟩)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_succ_iff.mp (Finset.mem_filter.mp hk).2⟩, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_succ_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩, Fin.ext rfl⟩)
    fun k _ ↦ by simp [k.isLt]
private lemma sum_dite_lt_fin {d d' : ℕ} (f : Fin d' → ℝ) :
    ∑ j : Fin d, (if h : j.val < d' then f ⟨j.val, h⟩ else 0) =
      ∑ k ∈ finLt d' d, f k := by
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < d'),
      (if h : j.val < d' then f ⟨j.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.val < d'), h0,
    add_zero]
  exact Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
    fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]

/-- Repaired classical channel equivalence for unentangled fixed-input gambling games. -/
theorem classicalChannel_unentangledFixedInput_iff {C D C' D' : Type*} [Fintype C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype C'] [Nonempty C'] [Fintype D']
    [DecidableEq D'] {P_M : Matrix D C ℝ} {P_N : Matrix D' C' ℝ}
    (hPM : P_M ∈ Matrix.colStochasticSet D C) (hPN : P_N ∈ Matrix.colStochasticSet D' C') :
    (∀ (ℓ : ℕ) (Z : Type u) [Fintype Z] (T : Matrix (Fin ℓ) Z ℝ), IsJointProbMatrix T →
      classicalChannelGameProb T P_M ≤ classicalChannelGameProb T P_N) ↔
    ∀ (a b ℓ : ℕ) (a₀ : Fin a) (p : Fin ℓ → ℝ) (σ_B : Fin ℓ → EndMat (Fin b)),
      0 < b → (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → (∀ x, (σ_B x).IsDensityMatrix) →
      channelGameReward (classicalChannel P_M) p (fun x ↦ basisState a₀ ⊗ₖ σ_B x) ≤
        channelGameReward (classicalChannel P_N) p (fun x ↦ basisState a₀ ⊗ₖ σ_B x) := by
  obtain ⟨hPM_nn, _⟩ := Matrix.mem_colStochasticSet_iff.mp hPM
  obtain ⟨hPN_nn, _⟩ := Matrix.mem_colStochasticSet_iff.mp hPN
  refine ⟨fun hprob a b ℓ a₀ p σ_B _ hp _ hσ_B ↦ ?_, fun hunent ℓ Z _ T hT ↦ ?_⟩
  · rw [channelGameReward_classicalChannel_unentangled hPM (isDensityMatrix_basisState a₀) hp hσ_B,
      channelGameReward_classicalChannel_unentangled hPN (isDensityMatrix_basisState a₀) hp hσ_B]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨c₀, rfl⟩
    let d := Fintype.card D; let d' := Fintype.card D'; let b' := Fintype.card (Fin b)
    have hd : 0 < d := Fintype.card_pos
    let DM : EndMat D := Matrix.diagonal fun y : D ↦ (P_M y c₀ : ℂ)
    have hDM : DM.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun y ↦ by simpa using hPM_nn y c₀
    let uM : Fin d → ℝ := hDM.isHermitian.eigenvalues₀
    let vB : Fin ℓ → Fin b' → ℝ := fun x ↦ (hσ_B x).isHermitian.eigenvalues₀
    choose S hS_card hS_mono hS_eq _ using fun x : Fin ℓ ↦ exists_kronecker_lex_topSet
      hDM.isHermitian.eigenvalues₀_antitone
      (eigenvalues₀_nonneg_of_posSemidef (hσ_B x).posSemidef)
      (eigenvalues₀_nonneg_of_posSemidef hDM) (x.val + 1)
    let fS (x : Fin ℓ) (j : Fin d) := Finset.univ.filter fun k : Fin b' ↦ (j, k) ∈ S x
    let C_wt : Fin d → ℝ := fun j ↦ ∑ x : Fin ℓ, p x * ∑ k ∈ fS x j, vB x k
    have hC_nn (j) : 0 ≤ C_wt j := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x)
      (Finset.sum_nonneg fun k _ ↦ eigenvalues₀_nonneg_of_posSemidef (hσ_B x).posSemidef k)
    have hC_anti : Antitone C_wt := fun _ _ hj ↦ Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          hS_mono x hj (Finset.mem_filter.mp hk).2⟩)
        fun k _ _ ↦ eigenvalues₀_nonneg_of_posSemidef (hσ_B x).posSemidef k) (hp x)
    have hLHS_eq : (∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (DM ⊗ₖ σ_B x)) =
        ∑ j : Fin d, C_wt j * uM j := by
      have h1 (x) : kyFanNorm (x.val + 1) (DM ⊗ₖ σ_B x) =
          ∑ j : Fin d, uM j * ∑ k ∈ fS x j, vB x k := by
        rw [kyFanNorm_kronecker_eq_diagonal_eigenvalues₀ hDM (hσ_B x).posSemidef, ← hS_eq x,
          sum_prod_mem_eq (S x) fun j k ↦ uM j * vB x k]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
      simp_rw [h1, C_wt, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    change (∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (DM ⊗ₖ σ_B x)) ≤ _; rw [hLHS_eq]
    let Δ : Fin d → ℝ := fun w ↦ C_wt w - if h : w.val + 1 < d then C_wt ⟨w.val + 1, h⟩ else 0
    have hΔ_nn (w) : 0 ≤ Δ w := by
      dsimp [Δ]; split_ifs
      · exact sub_nonneg.mpr (hC_anti (Fin.le_def.mpr (Nat.le_succ _)))
      · exact sub_nonneg.mpr (hC_nn w)
    rcases (hC_nn ⟨0, hd⟩).eq_or_lt with hC0 | hC_pos
    · have h0 (j) : C_wt j = 0 :=
        le_antisymm ((hC_anti (Fin.zero_le j)).trans hC0.symm.le) (hC_nn j)
      simp only [h0, zero_mul, Finset.sum_const_zero]; obtain ⟨c'₀⟩ := ‹Nonempty C'›
      exact (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (kyFanNorm_nonneg _ _)).trans
        (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c'₀))
    · let T_mat : Matrix (Fin d) PUnit.{u + 1} ℝ := Matrix.of fun w _ ↦ Δ w / C_wt ⟨0, hd⟩
      have hT_prob : IsJointProbMatrix T_mat := ⟨fun w _ ↦ div_nonneg (hΔ_nn w) hC_pos.le, by
        simp only [T_mat, Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton,
          ← Finset.sum_div, show ∑ w, Δ w = C_wt ⟨0, hd⟩ from sum_fin_tail_diff_univ hd C_wt]
        exact div_self hC_pos.ne'⟩
      have hT_le := mul_le_mul_of_nonneg_left (hprob d PUnit.{u + 1} T_mat hT_prob) hC_pos.le
      rw [classicalChannelGameProb_def, classicalChannelGameProb_def, Fintype.univ_punit,
        Finset.sum_singleton, Finset.sum_singleton, mul_sSup_range_of_nonneg hC_pos.le,
        mul_sSup_range_of_nonneg hC_pos.le] at hT_le
      have hM_in : ∑ j : Fin d, C_wt j * uM j ≤ sSup (Set.range fun c : C ↦ C_wt ⟨0, hd⟩ *
          ∑ w : Fin d, T_mat w PUnit.unit * kyFanNorm (w.val + 1)
            (Matrix.diagonal fun y : D ↦ (P_M y c : ℂ))) := by
        refine (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c₀)).trans' (le_of_eq ?_)
        rw [Finset.mul_sum, sum_fin_mul_eq_sum_diff_prefix C_wt uM]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hkfM : kyFanNorm (w.val + 1) DM =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ w.val), uM j := by
          rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hDM]
          exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
        dsimp only [T_mat, Matrix.of_apply, DM] at hkfM ⊢
        rw [hkfM, ← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']
      refine (hM_in.trans hT_le).trans (csSup_le (Set.range_nonempty _) ?_)
      rintro _ ⟨c', rfl⟩
      refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c'))
      let DN : EndMat D' := Matrix.diagonal fun y : D' ↦ (P_N y c' : ℂ)
      have hDN : DN.PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun y ↦ by simpa using hPN_nn y c'
      let uN : Fin d' → ℝ := hDN.isHermitian.eigenvalues₀
      let uN_pad : Fin d → ℝ := fun j ↦ if h : j.val < d' then uN ⟨j.val, h⟩ else 0
      have hLHS_N : C_wt ⟨0, hd⟩ * (∑ w : Fin d, T_mat w PUnit.unit * kyFanNorm (w.val + 1) DN) =
          ∑ x : Fin ℓ, p x * ∑ j : Fin d, uN_pad j * ∑ k ∈ fS x j, vB x k := by
        rw [Finset.mul_sum]; trans (∑ j : Fin d, C_wt j * uN_pad j)
        · rw [sum_fin_mul_eq_sum_diff_prefix C_wt uN_pad]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hkfN : kyFanNorm (w.val + 1) DN =
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ w.val), uN_pad j := by
            rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hDN, ← TauCeti.prefixSum_def,
              prefixSum_pad_fin_eq uN w]
          dsimp only [T_mat, Matrix.of_apply]
          rw [hkfN, ← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']
        · simp_rw [C_wt, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      change C_wt ⟨0, hd⟩ * (∑ w : Fin d, T_mat w PUnit.unit * kyFanNorm (w.val + 1) DN) ≤
        ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (DN ⊗ₖ σ_B x)
      rw [hLHS_N]; refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hp x)
      rw [kyFanNorm_kronecker_eq_diagonal_eigenvalues₀ hDN (hσ_B x).posSemidef]
      let S'_x : Finset (Fin d' × Fin b') := Finset.univ.filter fun jk ↦
        ∃ h : jk.1.val < d, (⟨jk.1.val, h⟩, jk.2) ∈ S x
      have hcard' : S'_x.card ≤ x.val + 1 :=
        (Finset.card_le_card_of_injOn
          (fun jk : Fin d' × Fin b' ↦
            if h : jk.1.val < d then (⟨jk.1.val, h⟩, jk.2) else (⟨0, hd⟩, jk.2))
          (fun jk hjk ↦ by obtain ⟨h, hm⟩ := (Finset.mem_filter.mp hjk).2; simp [h, hm])
          (fun _ h₁ _ h₂ heq ↦ by
            obtain ⟨h₁', _⟩ := (Finset.mem_filter.mp h₁).2
            obtain ⟨h₂', _⟩ := (Finset.mem_filter.mp h₂).2
            simp only [h₁', h₂', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
            exact Prod.ext (Fin.ext heq.1) heq.2)).trans (hS_card x)
      refine (le_of_eq ?_).trans (sum_le_kyFanNorm_diagonal (fun jk ↦ mul_nonneg
        (eigenvalues₀_nonneg_of_posSemidef hDN jk.1)
        (eigenvalues₀_nonneg_of_posSemidef (hσ_B x).posSemidef jk.2)) S'_x hcard')
      rw [sum_prod_mem_eq S'_x fun k m ↦ uN k * vB x m]
      have hdite : (∑ j : Fin d, uN_pad j * ∑ k ∈ fS x j, vB x k) = ∑ k ∈ finLt d' d,
          uN k * if hk : k.val < d then ∑ m ∈ fS x ⟨k.val, hk⟩, vB x m else 0 := by
        simpa [uN_pad, dite_mul, zero_mul] using sum_dite_lt_fin
          (d := d) (d' := d') fun k ↦ uN k *
            if hk : k.val < d then ∑ m ∈ fS x ⟨k.val, hk⟩, vB x m else 0
      rw [hdite]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (finLt d' d)) fun k _ hnk ↦ by
        have hk : ¬ k.val < d := fun hk ↦ hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        obtain ⟨hk', _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).2).2
        exact (hk hk').elim]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k.val < d := (Finset.mem_filter.mp hk).2
      have hflt : (Finset.univ.filter fun m : Fin b' ↦ (k, m) ∈ S'_x) = fS x ⟨k.val, hkd⟩ := by
        ext m; simp [S'_x, fS, hkd]
      simp only [hflt, hkd, ↓reduceDIte, Finset.mul_sum]
  · have h1_dm : (1 : EndMat (Fin 1)).IsDensityMatrix := by
      simpa [maxMixedState_def] using isDensityMatrix_maxMixedState (Fin 1)
    exact classicalChannelGameProb_le_of_fin1 hPM hPN
      (fun p hp hp_s ↦ hunent 1 1 ℓ 0 p (fun _ ↦ 1) Nat.one_pos hp hp_s (fun _ ↦ h1_dm)) hT.1

/-! ### Unitary Channel Optimality and Dimension Hierarchy -/

section UnitaryHierarchy
variable {C C' : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype C'] [DecidableEq C']

/-- Unitary channels achieve maximal expected reward among channels on `C`. -/
theorem channelGameReward_le_unitaryChannel {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ℓ : ℕ} {𝒩 𝒰 : HomMat C C} (h𝒩 : IsQuantumChannel 𝒩)
    (h𝒰 : IsUnitaryChannel 𝒰) {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)}
    (h : IsChannelGameEnsemble p ρ) : channelGameReward 𝒩 p ρ ≤ channelGameReward 𝒰 p ρ := by
  rcases isUnitaryChannel_iff.mp h𝒰 with ⟨U, hU, rfl⟩
  rw [channelGameReward_le_iff h𝒩 h.1 h.2.2]; intro ℰ hℰ
  have hU_inv : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU_iso : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU_inv
  have hle := le_channelGameReward h𝒰.isQuantumChannel
    ((isQuantumChannel_isometricChannel hU_iso).comp (h𝒩.comp hℰ)) h.1 h.2.2
  rwa [← LinearMap.comp_assoc, isometricChannel_comp_conjTranspose hU_inv, LinearMap.id_comp]
    at hle

/-- Every quantum channel on `C` is majorized by every unitary channel on `C`. -/
theorem channelMajorizedBy_unitaryChannel {𝒩 𝒰 : HomMat C C} (h𝒩 : IsQuantumChannel 𝒩)
    (h𝒰 : IsUnitaryChannel 𝒰) : ChannelMajorizedBy 𝒩 𝒰 :=
  fun _ _ _ _ _ _ _ hE ↦ channelGameReward_le_unitaryChannel h𝒩 h𝒰 hE

/-- Non-strict unitary channel hierarchy for `|C| ≤ |C'|`. -/
theorem channelMajorizedBy_unitaryChannel_of_card_le (hcard : Fintype.card C ≤ Fintype.card C')
    {𝒰 : HomMat C C} {𝒰' : HomMat C' C'} (h𝒰 : IsUnitaryChannel 𝒰)
    (h𝒰' : IsUnitaryChannel 𝒰') : ChannelMajorizedBy 𝒰 𝒰' := by
  have : Nonempty C' := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hcard)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hf := conjTranspose_mul_embedIsometry f
  rcases isUnitaryChannel_iff.mp h𝒰' with ⟨U', hU', rfl⟩
  have hU'_inv : U' * U'ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU'
  have hU'_iso : (U'ᴴ)ᴴ * U'ᴴ = 1 := by simpa using hU'_inv
  intro a b ℓ p ρ _ _ hE
  rw [channelGameReward_le_iff h𝒰.isQuantumChannel hE.1 hE.2.2]; intro ℰ hℰ
  have hle := le_channelGameReward h𝒰'.isQuantumChannel
    ((isQuantumChannel_isometricChannel hU'_iso).comp
      ((isQuantumChannel_isometricChannel hf).comp (h𝒰.isQuantumChannel.comp hℰ))) hE.1 hE.2.2
  rw [← LinearMap.comp_assoc, isometricChannel_comp_conjTranspose hU'_inv, LinearMap.id_comp]
    at hle
  refine (le_of_eq (Finset.sum_congr rfl fun x _ ↦ congrArg (p x * ·) ?_)).trans hle
  have hc : tensorChannel ((isometricChannel (embedIsometry f)).comp (𝒰.comp ℰ)) LinearMap.id
      (ρ x) = tensorChannel (isometricChannel (embedIsometry f)) LinearMap.id
        (tensorChannel (𝒰.comp ℰ) LinearMap.id (ρ x)) := by
    rw [tensorChannel_comp, LinearMap.id_comp]
  rw [hc, kyFanNorm_tensorChannel_isometric (isIsometricChannel_iff.mpr ⟨_, hf, rfl⟩)
    IsIsometricChannel.id]

/-- Equality-dimension counterexample to strict unitary majorization (`|C| = |C'|`). -/
theorem not_strictChannelMajorizedBy_unitaryChannel_of_card_eq
    (hcard : Fintype.card C = Fintype.card C') {𝒰 : HomMat C C} {𝒰' : HomMat C' C'}
    (h𝒰 : IsUnitaryChannel 𝒰) (h𝒰' : IsUnitaryChannel 𝒰') :
    ChannelMajorizedBy 𝒰 𝒰' ∧ ChannelMajorizedBy 𝒰' 𝒰 ∧ ¬ StrictChannelMajorizedBy 𝒰 𝒰' := by
  have : Nonempty C' := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have h1 := channelMajorizedBy_unitaryChannel_of_card_le hcard.le h𝒰 h𝒰'
  have h2 := channelMajorizedBy_unitaryChannel_of_card_le hcard.ge h𝒰' h𝒰
  exact ⟨h1, h2, fun h ↦ h.2 h2⟩

/-- Sharp strict unitary channel hierarchy for `|C| < |C'|`. -/
theorem strictChannelMajorizedBy_unitaryChannel_of_card_lt
    (hlt : Fintype.card C < Fintype.card C') {𝒰 : HomMat C C} {𝒰' : HomMat C' C'}
    (h𝒰 : IsUnitaryChannel 𝒰) (h𝒰' : IsUnitaryChannel 𝒰') :
    StrictChannelMajorizedBy 𝒰 𝒰' := by
  have : Nonempty C' := Fintype.card_pos_iff.mp (Fintype.card_pos.trans hlt)
  refine ⟨channelMajorizedBy_unitaryChannel_of_card_le hlt.le h𝒰 h𝒰', fun hrev ↦ ?_⟩
  have hchoi := kyFanNorm_one_choiMatrix_le_of_channelMajorizedBy
    h𝒰'.isQuantumChannel h𝒰.isQuantumChannel hrev
  rw [kyFanNorm_choiMatrix_unitaryChannel h𝒰', kyFanNorm_choiMatrix_unitaryChannel h𝒰] at hchoi
  exact (Nat.cast_lt.mpr hlt).not_ge hchoi
end UnitaryHierarchy

/-! ### Monotonicity of Maximal Output Purity -/

/-- Maximal output purity $\sup_{\rho} \mathrm{Tr}[\mathcal{N}(\rho)^2]$ over density matrices. -/
def maxOutputPurity {C D : Type*} [Fintype C] [Fintype D] (𝒩 : HomMat C D) : ℝ :=
  sSup { r : ℝ | ∃ ρ : EndMat C, ρ.IsDensityMatrix ∧ r = RCLike.re (𝒩 ρ * 𝒩 ρ).trace }
theorem maxOutputPurity_def {C D : Type*} [Fintype C] [Fintype D] (𝒩 : HomMat C D) :
    maxOutputPurity 𝒩 =
      sSup { r : ℝ | ∃ ρ : EndMat C, ρ.IsDensityMatrix ∧ r = RCLike.re (𝒩 ρ * 𝒩 ρ).trace } := by
  rfl

private lemma re_trace_mul_self_eq_sum_eigenvalues₀_sq {D : Type*} [Fintype D] [DecidableEq D]
    {M : EndMat D} (hM : M.IsHermitian) :
    RCLike.re (M * M).trace = ∑ k : Fin (Fintype.card D), hM.eigenvalues₀ k ^ 2 := by
  have htr := congrArg RCLike.re (hM.trace_pow_eq_sum_eigenvalues_pow 2); rw [sq] at htr
  have hsum : ∑ i : D, hM.eigenvalues i ^ 2 = ∑ k : Fin (Fintype.card D), hM.eigenvalues₀ k ^ 2 :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card D))).symm
      (fun k ↦ hM.eigenvalues₀ k ^ 2)
  simpa [← hsum, ← Complex.ofReal_pow] using htr
private lemma sq_sum_mul_le {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * ∑ j : Fin n, v j ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (u i * v j) ^ 2) =
      (∑ i : Fin n, u i ^ 2) * ∑ j : Fin n, v j ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (u j * v i) ^ 2) =
      (∑ i : Fin n, u i ^ 2) * ∑ j : Fin n, v j ^ 2 := by rw [Finset.sum_comm]; exact h1
  have h3 : (∑ x : Fin n, ∑ y : Fin n, 2 * (u x * v y) * (u y * v x)) =
      2 * (∑ i : Fin n, u i * v i) ^ 2 := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3] at h0; linarith

/-- Monotonicity of maximal output purity under quantum channel majorization. -/
theorem maxOutputPurity_le_of_channelMajorizedBy {C D C' D' : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] [Fintype D] [Fintype C'] [DecidableEq C'] [Nonempty C'] [Fintype D']
    {ℳ : HomMat C D} {𝒩 : HomMat C' D'} (hℳ : IsQuantumChannel ℳ) (h𝒩 : IsQuantumChannel 𝒩)
    (hMN : ChannelMajorizedBy ℳ 𝒩) : maxOutputPurity ℳ ≤ maxOutputPurity 𝒩 := by
  classical
  let c₀ : C := Classical.arbitrary C; let c'₀ : C' := Classical.arbitrary C'
  have hD_ne : Nonempty D := by
    by_contra h; rw [not_nonempty_iff] at h
    have htr := (hℳ.isDensityMatrix (isDensityMatrix_basisState c₀)).trace
    simp [Matrix.trace] at htr
  have hbddN : BddAbove { r : ℝ | ∃ σ : EndMat C',
      σ.IsDensityMatrix ∧ r = RCLike.re (𝒩 σ * 𝒩 σ).trace } := by
    refine ⟨1, ?_⟩; rintro r ⟨σ, hσ, rfl⟩; let hNσ := h𝒩.isDensityMatrix hσ
    rw [re_trace_mul_self_eq_sum_eigenvalues₀_sq hNσ.isHermitian]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      ((sum_eigenvalues₀_eq_re_trace hNσ.isHermitian).trans hNσ.re_trace)
    have h0 := eigenvalues₀_nonneg_of_posSemidef hNσ.posSemidef k
    have h1 := (Finset.single_le_sum (fun i _ ↦ eigenvalues₀_nonneg_of_posSemidef hNσ.posSemidef i)
      (Finset.mem_univ k)).trans_eq
      ((sum_eigenvalues₀_eq_re_trace hNσ.isHermitian).trans hNσ.re_trace)
    nlinarith
  have hPN_nn : 0 ≤ maxOutputPurity 𝒩 := by
    rw [maxOutputPurity_def]; let hN₀ := h𝒩.isDensityMatrix (isDensityMatrix_basisState c'₀)
    refine le_trans ?_ (le_csSup hbddN ⟨basisState c'₀, isDensityMatrix_basisState c'₀, rfl⟩)
    rw [re_trace_mul_self_eq_sum_eigenvalues₀_sq hN₀.isHermitian]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [maxOutputPurity_def]
  refine csSup_le ⟨_, basisState c₀, isDensityMatrix_basisState c₀, rfl⟩ ?_
  rintro r ⟨ρ₀, hρ₀, rfl⟩
  let d := Fintype.card D; let d' := Fintype.card D'; have hd : 0 < d := Fintype.card_pos
  let hM₀ := hℳ.isDensityMatrix hρ₀; let u : Fin d → ℝ := hM₀.isHermitian.eigenvalues₀
  have hu_nn (j) : 0 ≤ u j := eigenvalues₀_nonneg_of_posSemidef hM₀.posSemidef j
  have hu_sum : ∑ j, u j = 1 := (sum_eigenvalues₀_eq_re_trace hM₀.isHermitian).trans hM₀.re_trace
  have hu0_pos : 0 < u ⟨0, hd⟩ := by
    by_contra hle; push Not at hle
    have h0 (j) : u j = 0 :=
      le_antisymm ((hM₀.isHermitian.eigenvalues₀_antitone (Fin.zero_le j)).trans hle) (hu_nn j)
    simp [h0] at hu_sum
  let S₂ := ∑ j, u j ^ 2
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (sq_pos_of_pos hu0_pos)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
  rw [re_trace_mul_self_eq_sum_eigenvalues₀_sq hM₀.isHermitian]
  let Δ : Fin d → ℝ := fun x ↦ u x - if h : x.val + 1 < d then u ⟨x.val + 1, h⟩ else 0
  have hΔ_nn (x) : 0 ≤ Δ x := by
    dsimp [Δ]; split_ifs
    · exact sub_nonneg.mpr (hM₀.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_succ _)))
    · exact sub_nonneg.mpr (hu_nn x)
  let Z_sum := u ⟨0, hd⟩; let p : Fin d → ℝ := fun x ↦ Δ x / Z_sum
  have h1_dm : (1 : EndMat (Fin 1)).IsDensityMatrix := by
    simpa [maxMixedState_def] using isDensityMatrix_maxMixedState (Fin 1)
  let ρ_g : Fin d → EndMat (Fin 1 × Fin 1) := fun _ ↦ basisState 0 ⊗ₖ 1
  have hE : IsChannelGameEnsemble p ρ_g := ⟨fun x ↦ div_nonneg (hΔ_nn x) hu0_pos.le, by
    rw [← Finset.sum_div, show ∑ x, Δ x = Z_sum from sum_fin_tail_diff_univ hd u,
      div_self hu0_pos.ne'],
    fun _ ↦ isDensityMatrix_kronecker (isDensityMatrix_basisState 0) h1_dm⟩
  have hL : S₂ / Z_sum ≤ channelGameReward ℳ p ρ_g := by
    refine (le_channelGameReward hℳ (isQuantumChannel_replacementChannel hρ₀) hE.1 hE.2.2).trans'
      (le_of_eq ?_)
    have hpay (x : Fin d) : kyFanNorm (x.val + 1)
        (tensorChannel (ℳ.comp (replacementChannel (Fin 1) ρ₀)) LinearMap.id (ρ_g x)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ x.val), u j := by
      rw [tensorChannel_kronecker, LinearMap.comp_apply, replacementChannel_apply,
        (isDensityMatrix_basisState (0 : Fin 1)).trace, one_smul, LinearMap.id_coe, id_eq,
        kyFanNorm_kronecker_fin1, PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hM₀.posSemidef]
      exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    dsimp only [p, Δ]
    simp_rw [hpay, div_mul_eq_mul_div, ← Finset.sum_div, ← sum_fin_mul_eq_sum_diff_prefix u u]
    simp [S₂, sq]
  have hR : channelGameReward 𝒩 p ρ_g ≤ Real.sqrt (S₂ * maxOutputPurity 𝒩) / Z_sum := by
    rw [channelGameReward_le_iff h𝒩 hE.1 hE.2.2]; intro ℰ' hℰ'
    let σ : EndMat C' := ℰ' (basisState 0)
    have hσ : σ.IsDensityMatrix := hℰ'.isDensityMatrix (isDensityMatrix_basisState 0)
    let hNσ := h𝒩.isDensityMatrix hσ; let v : Fin d' → ℝ := hNσ.isHermitian.eigenvalues₀
    let v_pad : Fin d → ℝ := fun j ↦ if h : j.val < d' then v ⟨j.val, h⟩ else 0
    have hpay (x : Fin d) : kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp ℰ') LinearMap.id (ρ_g x)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ x.val), v_pad j := by
      rw [tensorChannel_kronecker, LinearMap.comp_apply, LinearMap.id_coe, id_eq,
        kyFanNorm_kronecker_fin1, PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hNσ.posSemidef,
        ← TauCeti.prefixSum_def, prefixSum_pad_fin_eq v x]
    dsimp only [p, Δ]
    simp_rw [hpay, div_mul_eq_mul_div, ← Finset.sum_div,
      ← sum_fin_mul_eq_sum_diff_prefix u v_pad]
    refine (div_le_div_iff_of_pos_right hu0_pos).mpr (Real.le_sqrt_of_sq_le ?_)
    have hv_sq : ∑ j : Fin d, v_pad j ^ 2 ≤ maxOutputPurity 𝒩 := by
      have hdite : ∑ j : Fin d, v_pad j ^ 2 = ∑ k ∈ finLt d' d, v k ^ 2 := by
        simpa [v_pad] using sum_dite_lt_fin (d := d) (d' := d') fun k ↦ v k ^ 2
      rw [hdite]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        sq_nonneg _).trans ?_
      rw [← re_trace_mul_self_eq_sum_eigenvalues₀_sq hNσ.isHermitian, maxOutputPurity_def]
      exact le_csSup hbddN ⟨σ, hσ, rfl⟩
    exact (sq_sum_mul_le u v_pad).trans (mul_le_mul_of_nonneg_left hv_sq hS₂_pos.le)
  have hle : S₂ ≤ Real.sqrt (S₂ * maxOutputPurity 𝒩) :=
    (div_le_div_iff_of_pos_right hu0_pos).mp
      (hL.trans ((hMN 1 1 d p ρ_g Nat.one_pos Nat.one_pos hE).trans hR))
  have hsq : S₂ ^ 2 ≤ S₂ * maxOutputPurity 𝒩 :=
    (pow_le_pow_left₀ hS₂_pos.le hle 2).trans_eq (Real.sq_sqrt (mul_nonneg hS₂_pos.le hPN_nn))
  nlinarith

end Papers.arxiv_2110_15330
