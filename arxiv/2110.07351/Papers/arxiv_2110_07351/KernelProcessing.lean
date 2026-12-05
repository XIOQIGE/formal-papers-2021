module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, "Shortened Polarization
   Kernels", arXiv:2110.07351 (v1), https://arxiv.org/abs/2110.07351. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07351.Defs
public import Papers.arxiv_2110_07351.SingleShortening

/-!
# Kernel Processing, Recursive Channel Decomposition, and Shortened Decoding

Formalization of polar kernel processing (`background.tex` §II-B, Eqs. (1)–(4)) and kernel
processing under equivalent additions and shortening (`shortening.tex` §II-B, Eqs. (11)–(12)),
together with counterexamples to two index/inversion typos in `shortening.tex` §II-B and
intended-domain non-vacuity witnesses (`shortening.tex` §III-C, Table 1):

- **Channel transition probabilities and recursive decomposition
  (`background.tex` §II-B, Eqs. (1)–(4))**:
  `BinaryDMC`, `IsZeroOutputSymbol`, `polarTransformProb`, `singleLayerProb`,
  `singleLayerProb_eq_sum_last` (Eq. (4) / `\label{mKernelWExact}`), `blockTransform`,
  `polarTransformProb_recursive` (Eq. (2) / `\label{mKernProb}`), `scDecision`
  (Eq. (3) / `\label{mSCProb}`), and `mixedKernelMatrix`.
- **Kernel processing under equivalent additions and shortening
  (`shortening.tex` §II-B, Eqs. (11)–(12))**:
  `leadingSubmatrix`, `singleLayerProb_upperUnitriangular_mul` (Eq. (11) / `\label{WTrans}`),
  `reducedExtendInput`, `reducedExtendOutput`, `reducedShortenedSingleLayerProb_eq`,
  `extendShortenedInput`, `extendShortenedOutput`, and `shortenedSingleLayerProb_eq` (Eq. (12)).
- **Source discrepancy disproofs (`shortening.tex` §II-B, Eqs. (11)–(12))**: concrete $3 \times 3$
  polarization kernel counterexamples disproving the literal row-indexed channel-output placement
  in `shortening.tex:133` and the $(T^{-1})^{(\phi)}$ orientation in `shortening.tex:128,136`.
- **Intended-domain non-vacuity witnesses (`shortening.tex` §III-C, Table 1)**: concrete
  $4 \times 4$ Arıkan kernel $F_2 = \mathrm{arikanMatrix}\,2$ with PDP $(1, 2, 2, 4)$ and error
  exponent $1/2$, and concrete single-coordinate shortening witnesses satisfying
  `IsPolarizationKernel`, `IsShortenedKernelAt`, and `partialDist_shortenSingle_of_weight_eq_pdp`
  jointly.

See `README.md#formalization-notes` for full details on both `shortening.tex` §II-B errata.
-/

public section

open scoped Matrix BigOperators Kronecker
open Finset Function Matrix

namespace Papers.arxiv_2110_07351

private lemma zmod_two_eq_zero_or_one' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def predOfNe' {n : ℕ} (j y : Fin (n + 1)) (hy : y ≠ j) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq hy)

private lemma succAbove_predOfNe' {n : ℕ} (j y : Fin (n + 1)) (hy : y ≠ j) :
    j.succAbove (predOfNe' j y hy) = y :=
  Classical.choose_spec (Fin.exists_succAbove_eq hy)

private lemma predOfNe'_succAbove {n : ℕ} (j : Fin (n + 1)) (c : Fin n) :
    predOfNe' j (j.succAbove c) (Fin.succAbove_ne j c) = c :=
  Fin.succAbove_right_injective (succAbove_predOfNe' j (j.succAbove c) (Fin.succAbove_ne j c))

/-! ### Binary-input discrete memoryless channels and polar transform probabilities -/

section ChannelProbabilities

/-- A binary-input discrete memoryless channel (B-DMC) $W(y \mid c)$ with input alphabet
$\mathbb{F}_2 = \mathrm{ZMod}\,2$ and finite output alphabet $Y$. -/
@[ext]
structure BinaryDMC (Y : Type*) [Fintype Y] where
  /-- Transition probability $W(y \mid c)$ for input $c \in \mathbb{F}_2$ and output $y \in Y$. -/
  prob : ZMod 2 → Y → ℝ
  /-- Nonnegativity of transition probabilities. -/
  nonneg : ∀ c y, 0 ≤ prob c y
  /-- Total probability mass equals $1$ for each input symbol $c \in \mathbb{F}_2$. -/
  sum_one : ∀ c, ∑ y : Y, prob c y = 1

/-- Output symbol $w_0 \in Y$ is a deterministic zero-output symbol for $W$ if
$W(w_0 \mid 0) = 1$ and $W(w_0 \mid 1) = 0$ (`shortening.tex:133`). -/
@[expose] def IsZeroOutputSymbol {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (w₀ : Y) : Prop :=
  W.prob 0 w₀ = 1 ∧ W.prob 1 w₀ = 0

/-- Definitional unfolding of `IsZeroOutputSymbol`. -/
theorem isZeroOutputSymbol_def {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (w₀ : Y) :
    IsZeroOutputSymbol W w₀ = (W.prob 0 w₀ = 1 ∧ W.prob 1 w₀ = 0) :=
  rfl

/-- Characterization of `IsZeroOutputSymbol`. -/
@[simp, grind =]
theorem isZeroOutputSymbol_iff {Y : Type*} [Fintype Y] {W : BinaryDMC Y} {w₀ : Y} :
    IsZeroOutputSymbol W w₀ ↔ W.prob 0 w₀ = 1 ∧ W.prob 1 w₀ = 0 :=
  Iff.rfl

/-- On a zero-output symbol $w_0$, $W(w_0 \mid c) = \mathbf{1}_{c = 0}$. -/
theorem IsZeroOutputSymbol.prob_eq {Y : Type*} [Fintype Y] {W : BinaryDMC Y} {w₀ : Y}
    (hw₀ : IsZeroOutputSymbol W w₀) (c : ZMod 2) :
    W.prob c w₀ = if c = 0 then 1 else 0 := by
  fin_cases c
  · exact hw₀.1
  · exact hw₀.2

/-- Subchannel prefix probability $\mathbf{W}_m^{(j)}(u_0^j \mid y_0^{n-1})$ (`background.tex`
Eq. (1)) induced by polarizing transform $G_m = \mathrm{polarTransformMatrix}\,K\,m$. -/
@[expose] noncomputable def polarTransformProb {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m : ℕ) {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (j : Fin (l ^ m))
    (u : Fin (j.1 + 1) → ZMod 2) (y : Fin (l ^ m) → Y) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin (l ^ m) → ZMod 2 ↦
      ∀ r : Fin (j.1 + 1), v ⟨r.1, by omega⟩ = u r),
    ∏ i : Fin (l ^ m), W.prob ((v ᵥ* polarTransformMatrix K m) i) (y i)

/-- Definitional unfolding of `polarTransformProb`. -/
theorem polarTransformProb_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ)
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (j : Fin (l ^ m))
    (u : Fin (j.1 + 1) → ZMod 2) (y : Fin (l ^ m) → Y) :
    polarTransformProb K m W j u y =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (l ^ m) → ZMod 2 ↦
          ∀ r : Fin (j.1 + 1), v ⟨r.1, by omega⟩ = u r),
        ∏ i : Fin (l ^ m), W.prob ((v ᵥ* polarTransformMatrix K m) i) (y i) :=
  rfl

/-- At the final index `j` with `j.1 + 1 = l ^ m`, `polarTransformProb` collapses to a single
product over the channel outputs. -/
theorem polarTransformProb_last {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ)
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (j : Fin (l ^ m)) (hj : j.1 + 1 = l ^ m)
    (u : Fin (j.1 + 1) → ZMod 2) (y : Fin (l ^ m) → Y) :
    polarTransformProb K m W j u y =
      ∏ i : Fin (l ^ m),
        W.prob (((fun r : Fin (l ^ m) ↦ u ⟨r.1, by omega⟩) ᵥ* polarTransformMatrix K m) i)
          (y i) := by
  classical
  let v₀ : Fin (l ^ m) → ZMod 2 := fun r ↦ u ⟨r.1, by omega⟩
  rw [polarTransformProb_def, Finset.sum_eq_single v₀]
  · intro v hv hvne
    exfalso; apply hvne; ext r
    exact (Finset.mem_filter.mp hv).2 ⟨r.1, by rw [hj]; exact r.2⟩
  · intro hv₀
    exfalso; apply hv₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro r; rfl

private lemma digitReversalFun_zero_val (l : ℕ) (x : Fin (l ^ 0)) :
    (digitReversalFun l 0 x).1 = x.1 :=
  rfl

private lemma digitReversalFun_succ_val (l m : ℕ) (x : Fin (l ^ (m + 1))) :
    (digitReversalFun l (m + 1) x).1 =
      (x.1 % l) * l ^ m + (digitReversalFun l m ⟨x.1 / l,
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)⟩).1 :=
  rfl

private lemma kroneckerPower_succ_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (m : ℕ) (i j : Fin (l ^ (m + 1))) :
    kroneckerPower K (m + 1) i j =
      (K ⊗ₖ kroneckerPower K m)
        (finProdFinEquiv.symm (finCongr (pow_succ' l m) i))
        (finProdFinEquiv.symm (finCongr (pow_succ' l m) j)) :=
  rfl

private lemma digitReversalPerm_one_apply (l : ℕ) (x : Fin (l ^ 1)) :
    digitReversalPerm l 1 x = x := by
  ext
  rw [digitReversalPerm_apply, digitReversalFun_succ_val, digitReversalFun_zero_val]
  have hx : x.1 < l := by simpa using x.2
  simp only [pow_zero, mul_one, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, add_zero]

private lemma polarTransformMatrix_one_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i j : Fin (l ^ 1)) :
    polarTransformMatrix K 1 i j = K (i.cast (pow_one l)) (j.cast (pow_one l)) := by
  have h2eq : (finProdFinEquiv.symm (finCongr (pow_succ' l 0) j)).2 =
      (finProdFinEquiv.symm (finCongr (pow_succ' l 0) i)).2 := by
    ext
    have ha := (finProdFinEquiv.symm (finCongr (pow_succ' l 0) j)).2.2
    have hb := (finProdFinEquiv.symm (finCongr (pow_succ' l 0) i)).2.2
    simp only [pow_zero] at ha hb
    omega
  rw [polarTransformMatrix_apply, digitReversalPerm_one_apply, kroneckerPower_succ_apply,
    Matrix.kroneckerMap_apply, kroneckerPower_zero, h2eq, Matrix.one_apply_eq, mul_one]
  congr 1 <;>
  · ext
    simp [finProdFinEquiv, Fin.divNat, pow_zero]
    rfl

/-- Single-layer kernel processing probability $\mathbf{W}_1^{(\phi)}(u_0^\phi \mid y_0^{l-1})$
at phase $\phi \in [l]$ (`background.tex` Eq. (4)). -/
@[expose] noncomputable def singleLayerProb {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (phi : Fin l)
    (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin l → Y) : ℝ :=
  polarTransformProb K 1 W (phi.cast (pow_one l).symm) u (y ∘ finCongr (pow_one l))

/-- Explicit sum-of-products formula for `singleLayerProb K W phi u y`. -/
theorem singleLayerProb_eq_sum {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (phi : Fin l)
    (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin l → Y) :
    singleLayerProb K W phi u y =
      ∑ v ∈ Finset.univ.filter (fun v : Fin l → ZMod 2 ↦
          ∀ r : Fin (phi.1 + 1), v ⟨r.1, by omega⟩ = u r),
        ∏ i : Fin l, W.prob ((v ᵥ* K) i) (y i) := by
  classical
  unfold singleLayerProb polarTransformProb
  let e : (Fin (l ^ 1) → ZMod 2) ≃ (Fin l → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr (pow_one l))
  refine Finset.sum_nbij' e e.symm ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro r; simpa [e] using hv r
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro r; simpa [e] using hw r
  · intro v _; exact e.symm_apply_apply v
  · intro w _; exact e.apply_symm_apply w
  · intro v _
    rw [← (finCongr (pow_one l)).prod_comp fun i ↦ W.prob ((e v ᵥ* K) i) (y i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [vecMul, dotProduct, e, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply]
    rw [← (finCongr (pow_one l)).symm.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [polarTransformMatrix_one_apply]
    rfl

/-- **Equation (4)**: single-layer kernel processing at phase $\phi$
equals the marginal sum of full-length layer probabilities $\mathbf{W}_1^{(l-1)}$ over suffixes
$u_{\phi+1}^{l-1}$. -/
theorem singleLayerProb_eq_sum_last {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (phi : Fin l)
    (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin l → Y) :
    singleLayerProb K W phi u y =
      ∑ v ∈ Finset.univ.filter (fun v : Fin l → ZMod 2 ↦
          ∀ r : Fin (phi.1 + 1), v ⟨r.1, by omega⟩ = u r),
        singleLayerProb K W ⟨l - 1, Nat.sub_lt (Nat.pos_of_ne_zero
          (by rintro rfl; exact absurd phi.2 (by simp))) zero_lt_one⟩
          (fun r ↦ v ⟨r.1, by omega⟩) y := by
  rw [singleLayerProb_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [singleLayerProb_eq_sum]
  classical
  rw [Finset.sum_eq_single v]
  · intro w hw hwne
    exfalso; apply hwne; ext r
    have hl1 : l - 1 + 1 = l :=
      Nat.sub_add_cancel (Nat.pos_of_ne_zero (by rintro rfl; exact absurd phi.2 (by simp)))
    exact (Finset.mem_filter.mp hw).2 ⟨r.1, by simp only; omega⟩
  · intro hv; exfalso; apply hv; simp

/-- Block-transform operator $\theta_K[u_0^{(s+1)l-1}, j]_r = (u_{lr}^{l(r+1)-1} K)_j$
(`background.tex:37`). -/
@[expose] def blockTransform {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (s : ℕ)
    (w : Fin ((s + 1) * l) → ZMod 2) (j : Fin l) : Fin (s + 1) → ZMod 2 :=
  fun r ↦ ∑ q : Fin l, w ⟨l * r.1 + q.1, by nlinarith [r.2, q.2]⟩ * K q j

/-- Definitional unfolding of `blockTransform`. -/
theorem blockTransform_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (s : ℕ)
    (w : Fin ((s + 1) * l) → ZMod 2) (j : Fin l) (r : Fin (s + 1)) :
    blockTransform K s w j r =
      ∑ q : Fin l, w ⟨l * r.1 + q.1, by nlinarith [r.2, q.2]⟩ * K q j :=
  rfl

private lemma polarTransformMatrix_succ_apply {l m : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (r c : Fin (l ^ m)) (q j : Fin l) :
    polarTransformMatrix K (m + 1)
      ⟨l * r.1 + q.1, by rw [pow_succ']; nlinarith [r.2, q.2]⟩
      ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩ =
      K q j * polarTransformMatrix K m r c := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact absurd q.2 (by simp))
  let row : Fin (l ^ (m + 1)) := ⟨l * r.1 + q.1, by rw [pow_succ']; nlinarith [r.2, q.2]⟩
  let col : Fin (l ^ (m + 1)) := ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩
  have hrev : digitReversalPerm l (m + 1) row =
      ⟨q.1 * l ^ m + (digitReversalPerm l m r).1,
        by rw [pow_succ']; nlinarith [q.2, (digitReversalPerm l m r).2]⟩ := by
    ext
    rw [digitReversalPerm_apply, digitReversalFun_succ_val, digitReversalPerm_apply]
    have hmod : (l * r.1 + q.1) % l = q.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
    have hdiv : (⟨(l * r.1 + q.1) / l,
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact row.2)⟩ : Fin (l ^ m)) = r := by
      ext; simp only; rw [Nat.mul_add_div hlpos, Nat.div_eq_of_lt q.2, add_zero]
    rw [hmod, hdiv]
  rw [polarTransformMatrix_apply, hrev, kroneckerPower_succ_apply,
    Matrix.kroneckerMap_apply, polarTransformMatrix_apply]
  have h1 : finProdFinEquiv.symm
      (finCongr (pow_succ' l m)
        (⟨q.1 * l ^ m + (digitReversalPerm l m r).1,
          by rw [pow_succ']; nlinarith [q.2, (digitReversalPerm l m r).2]⟩ :
            Fin (l ^ (m + 1)))) =
      (q, digitReversalPerm l m r) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext; simp [finProdFinEquiv]; ring
  have h2 : finProdFinEquiv.symm (finCongr (pow_succ' l m) col) = (j, c) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext; simp [col, finProdFinEquiv]; ring
  rw [h1, h2]

private lemma vecMul_polarTransformMatrix_succ {l m : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (v : Fin (l ^ (m + 1)) → ZMod 2)
    (j : Fin l) (c : Fin (l ^ m)) :
    (v ᵥ* polarTransformMatrix K (m + 1))
        ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩ =
      ((fun r : Fin (l ^ m) ↦
          ∑ q : Fin l, v ⟨l * r.1 + q.1, by rw [pow_succ']; nlinarith [r.2, q.2]⟩ * K q j) ᵥ*
        polarTransformMatrix K m) c := by
  simp only [vecMul, dotProduct]
  let e : Fin (l ^ m) × Fin l ≃ Fin (l ^ (m + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ l m).symm)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have he : e (r, q) = ⟨l * r.1 + q.1, by rw [pow_succ']; nlinarith [r.2, q.2]⟩ := by
    ext; simp [e, finProdFinEquiv]; ring
  rw [he, polarTransformMatrix_succ_apply, mul_assoc]

/-- **Equation (2)**: recursive kernel decomposition expressing level-$(m+1)$
subchannel probabilities at index $s l + t$ in terms of level-$m$ subchannel probabilities at index
$s$ via the block transform $\theta_K$. -/
theorem polarTransformProb_recursive {l m : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsUnit K) {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (s : Fin (l ^ m)) (t : Fin l)
    (u : Fin (s.1 * l + t.1 + 1) → ZMod 2) (y : Fin (l ^ (m + 1)) → Y) :
    polarTransformProb K (m + 1) W
        ⟨s.1 * l + t.1, by rw [pow_succ]; nlinarith [s.2, t.2]⟩ u y =
      ∑ w ∈ Finset.univ.filter (fun w : Fin ((s.1 + 1) * l) → ZMod 2 ↦
          ∀ k : Fin (s.1 * l + t.1 + 1), w ⟨k.1, by
            have hsm : (s.1 + 1) * l = s.1 * l + l := Nat.succ_mul s.1 l
            have ht2 := t.2
            omega⟩ = u k),
        ∏ j : Fin l,
          polarTransformProb K m W s (blockTransform K s.1 w j)
            (fun c : Fin (l ^ m) ↦
              y ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩) := by
  classical
  have hlpos : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact absurd t.2 (by simp))
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  let SuffixIdx := {r : Fin (l ^ m) // s.1 < r.1}
  have hk_lt_full : ∀ k : Fin ((s.1 + 1) * l), k.1 < l ^ (m + 1) := fun k ↦ by
    calc k.1 < (s.1 + 1) * l := k.2
      _ ≤ l ^ m * l := Nat.mul_le_mul_right l (Nat.succ_le_of_lt s.2)
      _ = l ^ (m + 1) := (pow_succ l m).symm
  let splitEquiv : (Fin (l ^ (m + 1)) → ZMod 2) ≃
      (Fin ((s.1 + 1) * l) → ZMod 2) × (SuffixIdx → (Fin l → ZMod 2)) :=
    { toFun := fun v ↦
        (fun k ↦ v ⟨k.1, hk_lt_full k⟩,
         fun r q ↦ v ⟨l * r.1.1 + q.1, by rw [pow_succ']; nlinarith [r.1.2, q.2]⟩)
      invFun := fun p x ↦
        if hx : x.1 < (s.1 + 1) * l then p.1 ⟨x.1, hx⟩
        else
          have hr : s.1 < x.1 / l := by
            by_contra! hle
            have hlt : x.1 < (s.1 + 1) * l := by
              have hmod := Nat.mod_lt x.1 hlpos
              have hdm := Nat.div_add_mod x.1 l
              have hmul : l * (x.1 / l) ≤ l * s.1 := Nat.mul_le_mul_left l hle
              have hsm : (s.1 + 1) * l = l * s.1 + l := by ring
              omega
            exact hx hlt
          p.2 ⟨⟨x.1 / l, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)⟩, hr⟩
            ⟨x.1 % l, Nat.mod_lt x.1 hlpos⟩
      left_inv := fun v ↦ by
        ext x; dsimp only; split_ifs with hx
        · rfl
        · congr 1; ext; exact Nat.div_add_mod x.1 l
      right_inv := fun p ↦ by
        refine Prod.ext ?_ ?_
        · funext k; dsimp only; rw [dite_eq_left k.2]
        · funext r q; dsimp only
          have hnot : ¬ (l * r.1.1 + q.1 < (s.1 + 1) * l) := by
            have hmul : l * (s.1 + 1) ≤ l * r.1.1 :=
              Nat.mul_le_mul_left l (Nat.succ_le_of_lt r.2)
            have hsm : (s.1 + 1) * l = l * (s.1 + 1) := Nat.mul_comm _ _
            omega
          rw [dite_eq_right hnot]
          have hdiv : (l * r.1.1 + q.1) / l = r.1.1 := by
            rw [Nat.mul_add_div hlpos, Nat.div_eq_of_lt q.2, add_zero]
          have hmod : (l * r.1.1 + q.1) % l = q.1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
          refine congrArg₂ p.2 ?_ ?_
          · exact Subtype.ext (Fin.ext hdiv)
          · exact Fin.ext hmod }
  let mulKEquiv : (Fin l → ZMod 2) ≃ (Fin l → ZMod 2) :=
    { toFun := fun x ↦ x ᵥ* K
      invFun := fun y ↦ y ᵥ* K⁻¹
      left_inv := fun x ↦ by
        dsimp only; rw [vecMul_vecMul, Matrix.mul_nonsing_inv K hdet, vecMul_one]
      right_inv := fun y ↦ by
        dsimp only; rw [vecMul_vecMul, Matrix.nonsing_inv_mul K hdet, vecMul_one] }
  let suffixEquiv : (SuffixIdx → (Fin l → ZMod 2)) ≃ (Fin l → (SuffixIdx → ZMod 2)) :=
    (Equiv.piCongrRight fun _ ↦ mulKEquiv).trans (Equiv.piComm fun _ _ ↦ ZMod 2)
  let singleColEquiv : (Fin (l ^ m) → ZMod 2) ≃
      (Fin (s.1 + 1) → ZMod 2) × (SuffixIdx → ZMod 2) :=
    { toFun := fun v ↦
        (fun r ↦ v ⟨r.1, by omega⟩, fun r ↦ v r.1)
      invFun := fun p r ↦
        if hr : r.1 < s.1 + 1 then p.1 ⟨r.1, hr⟩ else p.2 ⟨r, by omega⟩
      left_inv := fun v ↦ by
        ext r; dsimp only; split_ifs <;> rfl
      right_inv := fun p ↦ by
        ext r
        · dsimp only; rw [dite_eq_left r.2]
        · dsimp only; rw [dite_eq_right (by have := r.2; omega)] }
  have hcol_vec : ∀ (w : Fin ((s.1 + 1) * l) → ZMod 2)
      (z : SuffixIdx → (Fin l → ZMod 2)) (j : Fin l),
      (fun r : Fin (l ^ m) ↦
        ∑ q : Fin l, (splitEquiv.symm (w, z))
          ⟨l * r.1 + q.1, by rw [pow_succ']; nlinarith [r.2, q.2]⟩ * K q j) =
      singleColEquiv.symm (blockTransform K s.1 w j, suffixEquiv z j) := by
    intro w z j
    ext r
    dsimp only [singleColEquiv, Equiv.coe_fn_symm_mk]
    split_ifs with hr
    · have hlt : ∀ q : Fin l, l * r.1 + q.1 < (s.1 + 1) * l := fun q ↦ by
        nlinarith [show r.1 < s.1 + 1 from hr, q.2]
      simp only [blockTransform, splitEquiv, Equiv.coe_fn_symm_mk]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [dite_eq_left (hlt q)]
    · have hnot : ∀ q : Fin l, ¬ (l * r.1 + q.1 < (s.1 + 1) * l) := fun q ↦ by
        have hmul : l * (s.1 + 1) ≤ l * r.1 := Nat.mul_le_mul_left l (by omega)
        have hsm : (s.1 + 1) * l = l * (s.1 + 1) := Nat.mul_comm _ _
        omega
      simp only [suffixEquiv, Equiv.trans_apply, mulKEquiv, splitEquiv, Equiv.coe_fn_symm_mk]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [dite_eq_right (hnot q)]
      have hdiv : (l * r.1 + q.1) / l = r.1 := by
        rw [Nat.mul_add_div hlpos, Nat.div_eq_of_lt q.2, add_zero]
      have hmod : (l * r.1 + q.1) % l = q.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
      congr 2
      · ext; exact hdiv
      · ext; exact hmod
  have hk_lt : ∀ k : Fin (s.1 * l + t.1 + 1), k.1 < (s.1 + 1) * l := fun k ↦ by
    have hsm : (s.1 + 1) * l = s.1 * l + l := Nat.succ_mul s.1 l
    have ht2 := t.2
    omega
  let outEquiv : Fin l × Fin (l ^ m) ≃ Fin (l ^ (m + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ' l m).symm)
  unfold polarTransformProb
  simp_rw [Finset.sum_filter]
  rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ∀ k : Fin (s.1 * l + t.1 + 1), w ⟨k.1, hk_lt k⟩ = u k
  · rw [ite_eq_left hw]
    have hsum_z :
        (∑ z : SuffixIdx → (Fin l → ZMod 2),
          if ∀ k : Fin (s.1 * l + t.1 + 1),
              (splitEquiv.symm (w, z)) ⟨k.1, hk_lt_full ⟨k.1, hk_lt k⟩⟩ = u k then
            ∏ i : Fin (l ^ (m + 1)),
              W.prob (((splitEquiv.symm (w, z)) ᵥ* polarTransformMatrix K (m + 1)) i) (y i)
          else 0) =
        ∑ z : SuffixIdx → (Fin l → ZMod 2),
          ∏ j : Fin l, ∏ c : Fin (l ^ m),
            W.prob ((singleColEquiv.symm (blockTransform K s.1 w j, suffixEquiv z j) ᵥ*
              polarTransformMatrix K m) c)
              (y ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcond : ∀ k : Fin (s.1 * l + t.1 + 1),
          (splitEquiv.symm (w, z)) ⟨k.1, hk_lt_full ⟨k.1, hk_lt k⟩⟩ = u k := fun k ↦ by
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, dite_eq_left (hk_lt k)]
        exact hw k
      rw [ite_eq_left hcond, ← outEquiv.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
      have hout : outEquiv (j, c) =
          ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩ := by
        ext; simp [outEquiv, finProdFinEquiv]; ring
      rw [hout, vecMul_polarTransformMatrix_succ, hcol_vec]
    rw [hsum_z, ← suffixEquiv.symm.sum_comp]
    simp_rw [Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (f := fun (j : Fin l) (η : SuffixIdx → ZMod 2) ↦
      ∏ c : Fin (l ^ m), W.prob ((singleColEquiv.symm (blockTransform K s.1 w j, η) ᵥ*
        polarTransformMatrix K m) c)
        (y ⟨j.1 * l ^ m + c.1, by rw [pow_succ']; nlinarith [j.2, c.2]⟩))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← singleColEquiv.symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (blockTransform K s.1 w j)]
    · refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hpref : ∀ r : Fin (s.1 + 1),
          (singleColEquiv.symm (blockTransform K s.1 w j, η)) ⟨r.1, by omega⟩ =
            blockTransform K s.1 w j r := fun r ↦ by
        simp only [singleColEquiv, Equiv.coe_fn_symm_mk, dite_eq_left r.2]
      rw [ite_eq_left hpref]
    · intro b _ hb
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      rw [ite_eq_right]
      intro hpref
      apply hb
      ext r
      have hr := hpref r
      simp only [singleColEquiv, Equiv.coe_fn_symm_mk, dite_eq_left r.2] at hr
      exact hr
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [ite_eq_right]
    intro hz
    apply hw
    intro k
    have h1 := hz k
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, dite_eq_left (hk_lt k)] at h1
    exact h1

/-- **Equation (3)**: successive cancellation (SC) decoder bit decision
$\widehat{u}_i$ given previous decoded bits $\widehat{u}_0^{i-1}$, frozen set $\mathcal{F}$,
frozen symbol assignment, and channel output $y_0^{n-1}$. -/
@[expose] noncomputable def scDecision {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ)
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (frozenSet : Finset (Fin (l ^ m)))
    (frozenVal : Fin (l ^ m) → ZMod 2) (y : Fin (l ^ m) → Y) (i : Fin (l ^ m))
    (prev : Fin i.1 → ZMod 2) : ZMod 2 :=
  if i ∈ frozenSet then frozenVal i
  else if polarTransformProb K m W i (Fin.snoc prev 0) y <
      polarTransformProb K m W i (Fin.snoc prev 1) y then 1 else 0

/-- At a frozen index `i ∈ frozenSet`, `scDecision` outputs `frozenVal i`. -/
theorem scDecision_of_mem {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ)
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {frozenSet : Finset (Fin (l ^ m))}
    (frozenVal : Fin (l ^ m) → ZMod 2) (y : Fin (l ^ m) → Y) {i : Fin (l ^ m)}
    (hi : i ∈ frozenSet) (prev : Fin i.1 → ZMod 2) :
    scDecision K m W frozenSet frozenVal y i prev = frozenVal i := by
  simp [scDecision, hi]

/-- At an unfrozen index `i ∉ frozenSet`, `scDecision` maximizes
`polarTransformProb K m W i (Fin.snoc prev b) y` over `b ∈ ZMod 2`. -/
theorem scDecision_spec_of_not_mem {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ)
    {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {frozenSet : Finset (Fin (l ^ m))}
    (frozenVal : Fin (l ^ m) → ZMod 2) (y : Fin (l ^ m) → Y) {i : Fin (l ^ m)}
    (hi : i ∉ frozenSet) (prev : Fin i.1 → ZMod 2) (b : ZMod 2) :
    polarTransformProb K m W i (Fin.snoc prev b) y ≤
      polarTransformProb K m W i
        (Fin.snoc prev (scDecision K m W frozenSet frozenVal y i prev)) y := by
  simp only [scDecision, hi, ↓reduceIte]
  fin_cases b <;> split_ifs with hlt
  · exact le_of_lt hlt
  · exact le_rfl
  · exact le_rfl
  · exact not_lt.mp hlt

/-- Multi-kernel polarizing transform $G_m = \mathcal{K}_1 \otimes \dots \otimes \mathcal{K}_m$
(`background.tex:59`) for a tuple of kernels $\mathcal{K}_i$ of dimensions $l_i$. -/
@[expose] def mixedKernelMatrix :
    {m : ℕ} → (dims : Fin m → ℕ) →
      (∀ i : Fin m, Matrix (Fin (dims i)) (Fin (dims i)) (ZMod 2)) →
      Matrix (Fin (∏ i : Fin m, dims i)) (Fin (∏ i : Fin m, dims i)) (ZMod 2)
  | 0, _, _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).submatrix
      (finCongr (by simp)) (finCongr (by simp))
  | m + 1, dims, kernels =>
    let rest := mixedKernelMatrix (fun i : Fin m ↦ dims i.succ) (fun i ↦ kernels i.succ)
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (kernels 0 ⊗ₖ rest)).submatrix
      (finCongr (Fin.prod_univ_succ dims)) (finCongr (Fin.prod_univ_succ dims))

/-- Base case `mixedKernelMatrix` at `m = 0` is the identity matrix. -/
@[simp, grind =]
theorem mixedKernelMatrix_zero (dims : Fin 0 → ℕ)
    (kernels : ∀ i : Fin 0, Matrix (Fin (dims i)) (Fin (dims i)) (ZMod 2)) :
    mixedKernelMatrix dims kernels = 1 := by
  ext i j
  simp [mixedKernelMatrix, Matrix.one_apply]

end ChannelProbabilities

/-! ### Kernel processing under equivalent additions and shortening (`shortening.tex` §II-B) -/

section ShortenedKernelProcessing

/-- Leading $(\phi + 1) \times (\phi + 1)$ principal submatrix $M^{(\phi)}$
(`shortening.tex:130`). -/
@[expose] def leadingSubmatrix {l : ℕ} (M : Matrix (Fin l) (Fin l) (ZMod 2)) (phi : Fin l) :
    Matrix (Fin (phi.1 + 1)) (Fin (phi.1 + 1)) (ZMod 2) :=
  M.submatrix (fun r : Fin (phi.1 + 1) ↦ ⟨r.1, by omega⟩)
    (fun c : Fin (phi.1 + 1) ↦ ⟨c.1, by omega⟩)

/-- Entrywise evaluation of `leadingSubmatrix`. -/
@[simp, grind =]
theorem leadingSubmatrix_apply {l : ℕ} (M : Matrix (Fin l) (Fin l) (ZMod 2)) (phi : Fin l)
    (r c : Fin (phi.1 + 1)) :
    leadingSubmatrix M phi r c = M ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ :=
  rfl

/-- Every upper-unitriangular matrix over $\mathbb{F}_2$ is invertible (`IsUnit`). -/
theorem IsUpperUnitriangular.isUnit {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUpperUnitriangular T) : IsUnit T := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular fun i j hij ↦ hT.1 i j hij]
  simp [hT.2]

/-- The inverse of an upper-unitriangular matrix over $\mathbb{F}_2$ is upper unitriangular. -/
theorem IsUpperUnitriangular.inv {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUpperUnitriangular T) : IsUpperUnitriangular T⁻¹ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  have hmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hcol : ∀ j : Fin l, ∀ d : ℕ, ∀ i : Fin l, l - 1 - i.1 = d →
      (j < i → T⁻¹ i j = 0) ∧ (i = j → T⁻¹ i j = 1) := by
    intro j d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd
      have hentry := congrFun (congrFun hmul i) j
      simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hT.2 i, one_mul] at hentry
      have hsum0 : j ≤ i → ∑ r ∈ Finset.univ.erase i, T i r * T⁻¹ r j = 0 := by
        intro hji
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        rcases lt_trichotomy r i with hlt | rfl | hgt
        · rw [hT.1 i r hlt, zero_mul]
        · exact absurd rfl hri
        · have hlt_d : l - 1 - r.1 < d := by have hir : i.1 < r.1 := hgt; have hr2 := r.2; omega
          rw [(ih (l - 1 - r.1) hlt_d r rfl).1 (lt_of_le_of_lt hji hgt), mul_zero]
      refine ⟨fun hji ↦ ?_, fun hij ↦ ?_⟩
      · rw [hsum0 (le_of_lt hji), add_zero, ite_eq_right (ne_of_gt hji)] at hentry; exact hentry
      · rw [hsum0 (le_of_eq hij.symm), add_zero, ite_eq_left hij] at hentry; exact hentry
  exact ⟨fun i j hji ↦ (hcol j (l - 1 - i.1) i rfl).1 hji,
    fun i ↦ (hcol i (l - 1 - i.1) i rfl).2 rfl⟩

private lemma vecMul_upperUnitriangular_prefix_iff {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUpperUnitriangular T)
    (phi : Fin l) (u : Fin (phi.1 + 1) → ZMod 2) (v : Fin l → ZMod 2) :
    (∀ r : Fin (phi.1 + 1), v ⟨r.1, by omega⟩ = u r) ↔
      (∀ c : Fin (phi.1 + 1), (v ᵥ* T) ⟨c.1, by omega⟩ = (u ᵥ* leadingSubmatrix T phi) c) := by
  have hfwd : ∀ (U : Matrix (Fin l) (Fin l) (ZMod 2)), IsUpperUnitriangular U →
      ∀ (u' : Fin (phi.1 + 1) → ZMod 2) (v' : Fin l → ZMod 2),
      (∀ r : Fin (phi.1 + 1), v' ⟨r.1, by omega⟩ = u' r) →
      (∀ c : Fin (phi.1 + 1), (v' ᵥ* U) ⟨c.1, by omega⟩ = (u' ᵥ* leadingSubmatrix U phi) c) := by
    intro U hU u' v' hv c
    simp only [vecMul, dotProduct, leadingSubmatrix_apply]
    let emb : Fin (phi.1 + 1) ↪ Fin l :=
      ⟨fun r ↦ ⟨r.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
    have hmap : ∑ r : Fin (phi.1 + 1), u' r * U ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ =
        ∑ r ∈ Finset.univ.map emb, v' r * U r ⟨c.1, by omega⟩ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change u' r * U ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ =
        v' ⟨r.1, by omega⟩ * U ⟨r.1, by omega⟩ ⟨c.1, by omega⟩
      rw [hv r]
    rw [hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have hgt : phi.1 < r.1 := by
      by_contra! hle
      exact hr (Finset.mem_map.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    rw [hU.1 r ⟨c.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)), mul_zero]
  constructor
  · exact hfwd T hT u v
  · intro hw r
    let v₀ : Fin l → ZMod 2 := fun idx ↦ if hidx : idx.1 < phi.1 + 1 then u ⟨idx.1, hidx⟩ else 0
    have hv₀_eq : ∀ c : Fin (phi.1 + 1), (v₀ ᵥ* T) ⟨c.1, by omega⟩ = (v ᵥ* T) ⟨c.1, by omega⟩ := by
      intro c
      rw [hfwd T hT u v₀ (fun s ↦ by simp only [v₀, s.2, ↓reduceDIte]), hw c]
    have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
    have hrec : ∀ x : Fin l → ZMod 2, ((x ᵥ* T) ᵥ* T⁻¹) ⟨r.1, by omega⟩ = x ⟨r.1, by omega⟩ :=
      fun x ↦ by rw [vecMul_vecMul, Matrix.mul_nonsing_inv T hdet, vecMul_one]
    rw [← hrec v]
    have hsum_eq : ((v ᵥ* T) ᵥ* T⁻¹) ⟨r.1, by omega⟩ = ((v₀ ᵥ* T) ᵥ* T⁻¹) ⟨r.1, by omega⟩ := by
      simp only [vecMul, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c.1 < phi.1 + 1
      · have hc' : c = ⟨c.1, by omega⟩ := Fin.ext rfl
        have h1 : (v ᵥ* T) ⟨c.1, by omega⟩ = (v₀ ᵥ* T) ⟨c.1, by omega⟩ := (hv₀_eq ⟨c.1, hc⟩).symm
        simp only [vecMul, dotProduct] at h1
        rw [hc', h1]
      · rw [hT.inv.1 c ⟨r.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)), mul_zero, mul_zero]
    rw [hsum_eq, hrec v₀]
    simp only [v₀, r.2, ↓reduceDIte]

/-- **Equation (11)**: for an upper-unitriangular matrix $T$, single-layer
kernel processing of $\widehat{K} = T K$ equals single-layer kernel processing of $K$ on
$u_0^\phi \cdot T^{(\phi)}$. -/
theorem singleLayerProb_upperUnitriangular_mul {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUpperUnitriangular T)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (phi : Fin l) (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin l → Y) :
    singleLayerProb (T * K) W phi u y =
      singleLayerProb K W phi (u ᵥ* leadingSubmatrix T phi) y := by
  classical
  rw [singleLayerProb_eq_sum, singleLayerProb_eq_sum]
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  let e : (Fin l → ZMod 2) ≃ (Fin l → ZMod 2) :=
    { toFun := fun v ↦ v ᵥ* T
      invFun := fun w ↦ w ᵥ* T⁻¹
      left_inv := fun v ↦ by
        dsimp only; rw [vecMul_vecMul, Matrix.mul_nonsing_inv T hdet, vecMul_one]
      right_inv := fun w ↦ by
        dsimp only; rw [vecMul_vecMul, Matrix.nonsing_inv_mul T hdet, vecMul_one] }
  refine Finset.sum_nbij' e e.symm ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (vecMul_upperUnitriangular_prefix_iff hT phi u v).mp hv
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine (vecMul_upperUnitriangular_prefix_iff hT phi u (e.symm w)).mpr ?_
    intro c
    have hew : e.symm w ᵥ* T = w := e.apply_symm_apply w
    rw [hew]
    exact hw c
  · intro v _; exact e.symm_apply_apply v
  · intro w _; exact e.apply_symm_apply w
  · intro v _
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [e, Equiv.coe_fn_mk, vecMul_vecMul]

/-- Inverse-oriented form of Equation (11) when $\widehat{K} = T^{-1} K$. -/
theorem singleLayerProb_upperUnitriangular_inv_mul {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUpperUnitriangular T)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (phi : Fin l) (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin l → Y) :
    singleLayerProb (T⁻¹ * K) W phi u y =
      singleLayerProb K W phi (u ᵥ* leadingSubmatrix T⁻¹ phi) y :=
  singleLayerProb_upperUnitriangular_mul hT.inv K W phi u y

/-- Extended input prefix $\tilde{u}_0^\psi$ for general reduced-form $t$-coordinate shortening
along retained row map $A^{(t)} : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,l$. -/
@[expose] noncomputable def reducedExtendInput {l m : ℕ} (rowMap : Fin m ↪ Fin l) (phi : Fin m)
    (u : Fin (phi.1 + 1) → ZMod 2) (s : Fin ((rowMap phi).1 + 1)) : ZMod 2 := by
  classical
  exact if h : ∃ i : Fin (phi.1 + 1), (rowMap ⟨i.1, by omega⟩).1 = s.1 then
    u (Classical.choose h)
  else 0

/-- Extended channel output $\tilde{y}_0^{l-1}$ for general reduced-form $t$-coordinate shortening
along retained column map $J^{(t)} : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,l$. -/
@[expose] noncomputable def reducedExtendOutput {l m : ℕ} (colMap : Fin m ↪ Fin l) {Y : Type*}
    (w₀ : Y) (y : Fin m → Y) (c : Fin l) : Y := by
  classical
  exact if h : ∃ d : Fin m, colMap d = c then y (Classical.choose h) else w₀

/-- **General $t$-coordinate Equation (12)**: for any invertible kernel $K$, upper-unitriangular
$T$, and strictly monotone retained row/column embeddings $A^{(t)}, J^{(t)}$ such that
$\widehat{K} = T K$ vanishes on $(\mathrm{range}\,A^{(t)}) \times (\mathrm{range}\,J^{(t)})^c$,
single-layer kernel processing of $\widehat{K}[A^{(t)}, J^{(t)}]$ at phase $\phi$ equals
single-layer kernel processing of $K$ at phase $A^{(t)}_\phi$ on
$\tilde{u}_0^\psi \cdot T^{(\psi)}$ and $\tilde{y}_0^{l-1}$. -/
theorem reducedShortenedSingleLayerProb_eq {l m : ℕ}
    (rowMap : Fin m ↪ Fin l) (hrow : StrictMono rowMap)
    (colMap : Fin m ↪ Fin l)
    {T K : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUpperUnitriangular T) (hK : IsUnit K)
    (hzero : ∀ (r j : Fin l), r ∈ Set.range rowMap → j ∉ Set.range colMap → (T * K) r j = 0)
    {Y : Type*} [Fintype Y] {W : BinaryDMC Y} {w₀ : Y} (hw₀ : IsZeroOutputSymbol W w₀)
    (phi : Fin m) (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin m → Y) :
    singleLayerProb ((T * K).submatrix rowMap colMap) W phi u y =
      singleLayerProb K W (rowMap phi)
        (reducedExtendInput rowMap phi u ᵥ* leadingSubmatrix T (rowMap phi))
        (reducedExtendOutput colMap w₀ y) := by
  classical
  let Khat := T * K
  have hKhat : IsUnit Khat := hT.isUnit.mul hK
  conv_rhs => rw [← singleLayerProb_upperUnitriangular_mul hT K]
  change singleLayerProb (Khat.submatrix rowMap colMap) W phi u y =
    singleLayerProb Khat W (rowMap phi)
      (reducedExtendInput rowMap phi u) (reducedExtendOutput colMap w₀ y)
  rw [singleLayerProb_eq_sum, singleLayerProb_eq_sum]
  let RemRow := {r : Fin l // r ∉ Set.range rowMap}
  let RemCol := {j : Fin l // j ∉ Set.range colMap}
  have hcard_row : Fintype.card RemRow = l - m := by
    have h1 := Fintype.card_subtype_compl (fun r : Fin l ↦ r ∈ Set.range rowMap)
    have h2 : Fintype.card {r : Fin l // r ∈ Set.range rowMap} = m :=
      (Fintype.card_congr (Equiv.ofInjective rowMap rowMap.injective)).symm.trans
        (Fintype.card_fin m)
    rw [Fintype.card_fin, h2] at h1; exact h1
  have hcard_col : Fintype.card RemCol = l - m := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin l ↦ j ∈ Set.range colMap)
    have h2 : Fintype.card {j : Fin l // j ∈ Set.range colMap} = m :=
      (Fintype.card_congr (Equiv.ofInjective colMap colMap.injective)).symm.trans
        (Fintype.card_fin m)
    rw [Fintype.card_fin, h2] at h1; exact h1
  let VSub : Submodule (ZMod 2) (Fin l → ZMod 2) :=
    { carrier := {x | ∀ r ∈ Set.range rowMap, x r = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy r hr ↦ by simp [hx r hr, hy r hr]
      smul_mem' := fun c _ hx r hr ↦ by simp [hx r hr] }
  let eSub : VSub ≃ₗ[ZMod 2] (RemRow → ZMod 2) :=
    { toFun := fun x r ↦ x.1 r.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨fun r ↦ if hr : r ∈ Set.range rowMap then 0 else z ⟨r, hr⟩,
        fun r hr ↦ dite_eq_left hr⟩
      left_inv := fun x ↦ by
        ext r; dsimp only; split_ifs with hr
        · exact (x.2 r hr).symm
        · rfl
      right_inv := fun z ↦ by
        ext r; dsimp only; split_ifs with hr
        · exact absurd hr r.2
        · rfl }
  have hfinrank : Module.finrank (ZMod 2) VSub = l - m := by
    rw [eSub.finrank_eq, Module.finrank_pi, hcard_row]
  let cols : RemCol → VSub := fun j ↦ ⟨fun r ↦ Khat r j.1, fun r hr ↦ hzero r j.1 hr j.2⟩
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hcomb :
        Khat *ᵥ (fun c : Fin l ↦ if hc : c ∈ Set.range colMap then 0 else a ⟨c, hc⟩) = 0 := by
      ext r
      have hr := congrFun (congrArg Subtype.val ha) r
      simp only [VSub, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hr
      change ∑ x : RemCol, a x * Khat r x.1 = 0 at hr
      simp only [mulVec, dotProduct, Pi.zero_apply]
      calc ∑ c : Fin l, Khat r c * (if hc : c ∈ Set.range colMap then 0 else a ⟨c, hc⟩)
          = ∑ c ∈ Finset.univ.filter (fun c : Fin l ↦ c ∉ Set.range colMap),
              Khat r c * (if hc : c ∈ Set.range colMap then 0 else a ⟨c, hc⟩) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
            have hmem : c ∈ Set.range colMap := by
              by_contra hnot
              exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            simp only [hmem, ↓reduceDIte, mul_zero]
        _ = ∑ x : RemCol, a x * Khat r x.1 := by
            rw [Finset.sum_subtype (Finset.univ.filter (fun c : Fin l ↦ c ∉ Set.range colMap))
              (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
              (fun c ↦ Khat r c * (if hc : c ∈ Set.range colMap then 0 else a ⟨c, hc⟩))]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [x.2, ↓reduceDIte]
            exact mul_comm _ _
        _ = 0 := hr
    have hdet : IsUnit Khat.det := (Matrix.isUnit_iff_isUnit_det Khat).mp hKhat
    have hvec0 : (fun c : Fin l ↦ if hc : c ∈ Set.range colMap then 0 else a ⟨c, hc⟩) = 0 := by
      have hinv := congrArg (Khat⁻¹ *ᵥ ·) hcomb
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul Khat hdet, one_mulVec, mulVec_zero] at hinv
      exact hinv
    have hj := congrFun hvec0 j.1
    simpa [j.2] using hj
  have hspan : Submodule.span (ZMod 2) (Set.range cols) = ⊤ := by
    by_cases hne : Nonempty RemCol
    · exact hli.span_eq_top_of_card_eq_finrank (by rw [hcard_col, hfinrank])
    · have hle : l ≤ m := by
        have hinj : Function.Injective
            (fun j : Fin l ↦ Classical.choose (not_not.mp fun hnot ↦ hne ⟨⟨j, hnot⟩⟩)) := by
          intro j₁ j₂ heq
          have hj1 := Classical.choose_spec (not_not.mp fun hnot ↦ hne ⟨⟨j₁, hnot⟩⟩)
          have hj2 := Classical.choose_spec (not_not.mp fun hnot ↦ hne ⟨⟨j₂, hnot⟩⟩)
          exact hj1.symm.trans ((congrArg colMap heq).trans hj2)
        simpa using Fintype.card_le_of_injective _ hinj
      have hfr0 : Module.finrank (ZMod 2) VSub = 0 := by omega
      have hbot : VSub = ⊥ :=
        (Submodule.finrank_eq_zero (R := ZMod 2) (M := Fin l → ZMod 2) (S := VSub)).mp hfr0
      ext x
      have hx0 : x.1 = 0 := by
        rw [← Submodule.mem_bot (R := ZMod 2), ← hbot]
        exact x.2
      have hx : x = 0 := Subtype.ext hx0
      subst hx
      exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.zero_mem _⟩
  have hrem_zero : ∀ z : RemRow → ZMod 2,
      (∀ j : RemCol, ∑ r : RemRow, z r * Khat r.1 j.1 = 0) → z = 0 := by
    intro z hz
    ext r₀
    have hx₀ :
        eSub.symm (Pi.single r₀ (1 : ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range cols) := by
      rw [hspan]; exact Submodule.mem_top
    have hdot_all : ∀ x₀ ∈ Submodule.span (ZMod 2) (Set.range cols),
        ∑ r : RemRow, z r * x₀.1 r.1 = 0 := by
      intro x₀ hx₀'
      induction hx₀' using Submodule.span_induction with
      | mem v hv => rcases hv with ⟨j, rfl⟩; exact hz j
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hx, hy, add_zero]
      | smul c x _ hx =>
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        calc ∑ r : RemRow, z r * (c * x.1 r.1)
            = c * ∑ r : RemRow, z r * x.1 r.1 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = 0 := by rw [hx, mul_zero]
    have hdot := hdot_all _ hx₀
    have hx₀_apply : ∀ r : RemRow,
        (eSub.symm (Pi.single r₀ (1 : ZMod 2))).1 r.1 =
          Pi.single (M := fun _ : RemRow ↦ ZMod 2) r₀ 1 r := by
      intro r
      dsimp only [eSub, LinearEquiv.coe_symm_mk]
      split_ifs with hr
      · exact absurd hr r.2
      · rfl
    simp only [hx₀_apply] at hdot
    rw [Finset.sum_eq_single r₀] at hdot
    · simpa using hdot
    · intro r _ hr; simp [hr]
    · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
  let splitDom : (Fin l → ZMod 2) ≃ (Fin m → ZMod 2) × (RemRow → ZMod 2) :=
    { toFun := fun w ↦ (fun i ↦ w (rowMap i), fun r ↦ w r.1)
      invFun := fun p r ↦
        if hr : ∃ i : Fin m, rowMap i = r then p.1 (Classical.choose hr)
        else p.2 ⟨r, fun hmem ↦ hr hmem⟩
      left_inv := fun w ↦ by
        ext r; dsimp only; split_ifs with hr
        · rw [Classical.choose_spec hr]
        · rfl
      right_inv := fun p ↦ by
        ext r
        · dsimp only
          have hr : ∃ i : Fin m, rowMap i = rowMap r := ⟨r, rfl⟩
          rw [dite_eq_left hr]
          exact congrArg p.1 (rowMap.injective (Classical.choose_spec hr))
        · dsimp only
          have hr : ¬ ∃ i : Fin m, rowMap i = r.1 := r.2
          rw [dite_eq_right hr] }
  have hprod_split : ∀ f : Fin l → ℝ,
      (∏ c : Fin l, f c) = (∏ d : Fin m, f (colMap d)) * (∏ j : RemCol, f j.1) := by
    intro f
    have hdisj : Disjoint (Finset.univ.map colMap)
        (Finset.univ.filter (fun c : Fin l ↦ c ∉ Set.range colMap)) :=
      Finset.disjoint_left.mpr fun _ hc1 hc2 ↦ by
        rcases Finset.mem_map.mp hc1 with ⟨d, _, rfl⟩
        exact (Finset.mem_filter.mp hc2).2 ⟨d, rfl⟩
    have hpart : (Finset.univ : Finset (Fin l)) =
        Finset.univ.map colMap ∪ Finset.univ.filter (fun c : Fin l ↦ c ∉ Set.range colMap) := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        true_and, true_iff]
      exact em _
    rw [hpart, Finset.prod_union hdisj, Finset.prod_map,
      Finset.prod_subtype (Finset.univ.filter (fun c : Fin l ↦ c ∉ Set.range colMap))
        (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) f]
  have hsum_row_split : ∀ g : Fin l → ZMod 2,
      (∑ r : Fin l, g r) = (∑ i : Fin m, g (rowMap i)) + (∑ r : RemRow, g r.1) := by
    intro g
    have hdisj : Disjoint (Finset.univ.map rowMap)
        (Finset.univ.filter (fun r : Fin l ↦ r ∉ Set.range rowMap)) :=
      Finset.disjoint_left.mpr fun _ hr1 hr2 ↦ by
        rcases Finset.mem_map.mp hr1 with ⟨i, _, rfl⟩
        exact (Finset.mem_filter.mp hr2).2 ⟨i, rfl⟩
    have hpart : (Finset.univ : Finset (Fin l)) =
        Finset.univ.map rowMap ∪ Finset.univ.filter (fun r : Fin l ↦ r ∉ Set.range rowMap) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        true_and, true_iff]
      exact em _
    rw [hpart, Finset.sum_union hdisj, Finset.sum_map,
      Finset.sum_subtype (Finset.univ.filter (fun r : Fin l ↦ r ∉ Set.range rowMap))
        (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) g]
  simp_rw [Finset.sum_filter]
  rw [← splitDom.symm.sum_comp, Fintype.sum_prod_type]
  have hpref_iff : ∀ v : Fin m → ZMod 2,
      (∀ s : Fin ((rowMap phi).1 + 1),
        (splitDom.symm (v, 0)) ⟨s.1, by omega⟩ = reducedExtendInput rowMap phi u s) ↔
      (∀ i : Fin (phi.1 + 1), v ⟨i.1, by omega⟩ = u i) := by
    intro v
    constructor
    · intro hv i
      have hs_lt : (rowMap ⟨i.1, by omega⟩).1 < (rowMap phi).1 + 1 := by
        have hle : (⟨i.1, by omega⟩ : Fin m) ≤ phi := Fin.le_def.mpr (Nat.lt_succ_iff.mp i.2)
        have hle2 := hrow.monotone hle
        omega
      let s : Fin ((rowMap phi).1 + 1) := ⟨(rowMap ⟨i.1, by omega⟩).1, hs_lt⟩
      have h1 := hv s
      have hex : ∃ i' : Fin (phi.1 + 1), (rowMap ⟨i'.1, by omega⟩).1 = s.1 := ⟨i, rfl⟩
      have hchoose : Classical.choose hex = i := by
        ext
        exact congrArg (Fin.val : Fin m → ℕ)
          (rowMap.injective (Fin.ext (Classical.choose_spec hex)))
      have h2 : reducedExtendInput rowMap phi u s = u i := by
        simp only [reducedExtendInput, dite_eq_left hex, hchoose]
      rw [h2] at h1
      have hex2 : ∃ i' : Fin m, rowMap i' = ⟨s.1, by omega⟩ := ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
      have hchoose2 : Classical.choose hex2 = ⟨i.1, by omega⟩ :=
        rowMap.injective (Classical.choose_spec hex2)
      simp only [splitDom, Equiv.coe_fn_symm_mk, dite_eq_left hex2, hchoose2] at h1
      exact h1
    · intro hv s
      by_cases hex : ∃ i : Fin (phi.1 + 1), (rowMap ⟨i.1, by omega⟩).1 = s.1
      · have h2 : reducedExtendInput rowMap phi u s = u (Classical.choose hex) := by
          simp only [reducedExtendInput, dite_eq_left hex]
        rw [h2]
        have hex2 : ∃ i' : Fin m, rowMap i' = ⟨s.1, by omega⟩ :=
          ⟨⟨(Classical.choose hex).1, by omega⟩, Fin.ext (Classical.choose_spec hex)⟩
        have hchoose2 : Classical.choose hex2 = ⟨(Classical.choose hex).1, by omega⟩ :=
          rowMap.injective
            ((Classical.choose_spec hex2).trans (Fin.ext (Classical.choose_spec hex)).symm)
        simp only [splitDom, Equiv.coe_fn_symm_mk, dite_eq_left hex2, hchoose2]
        exact hv (Classical.choose hex)
      · have hnot2 : ¬ ∃ i' : Fin m, rowMap i' = ⟨s.1, by omega⟩ := by
          rintro ⟨i', hi'⟩
          have hle_i : i'.1 ≤ phi.1 := by
            by_contra! hgt
            have hlt_r := hrow (Fin.lt_def.mpr hgt)
            have hs_val : (rowMap i').1 = s.1 := congrArg Fin.val hi'
            have hs2 := s.2
            omega
          exact hex ⟨⟨i'.1, Nat.lt_succ_of_le hle_i⟩, congrArg Fin.val hi'⟩
        simp [splitDom, reducedExtendInput, hex, hnot2]
  have hdom_map : ∀ (v : Fin m → ZMod 2) (z : RemRow → ZMod 2) (i : Fin m),
      (splitDom.symm (v, z)) (rowMap i) = v i := by
    intro v z i
    have hi : ∃ i' : Fin m, rowMap i' = rowMap i := ⟨i, rfl⟩
    simp only [splitDom, Equiv.coe_fn_symm_mk, dite_eq_left hi]
    congr 1
    exact rowMap.injective (Classical.choose_spec hi)
  have hdom_rem : ∀ (v : Fin m → ZMod 2) (z : RemRow → ZMod 2) (r : RemRow),
      (splitDom.symm (v, z)) r.1 = z r := fun v z r ↦ by
    have hr : ¬ ∃ i : Fin m, rowMap i = r.1 := r.2
    simp [splitDom, dite_eq_right hr]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single (0 : RemRow → ZMod 2)]
  · by_cases hp : ∀ i : Fin (phi.1 + 1), v ⟨i.1, by omega⟩ = u i
    · rw [ite_eq_left hp, ite_eq_left ((hpref_iff v).mpr hp), hprod_split]
      have hrem_one : (∏ j : RemCol,
          W.prob (((splitDom.symm (v, 0)) ᵥ* Khat) j.1)
            (reducedExtendOutput colMap w₀ y j.1)) = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        have h0i : ∀ i : Fin m, Khat (rowMap i) j.1 = 0 := fun i ↦ hzero (rowMap i) j.1 ⟨i, rfl⟩ j.2
        have hmul_j : ((splitDom.symm (v, 0)) ᵥ* Khat) j.1 = 0 := by
          simp only [vecMul, dotProduct]
          rw [hsum_row_split]
          simp [hdom_map, hdom_rem, h0i]
        have hj_not : ¬ ∃ d : Fin m, colMap d = j.1 := j.2
        rw [reducedExtendOutput, dite_eq_right hj_not, hmul_j, hw₀.1]
      rw [hrem_one, mul_one]
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      have hout_d : reducedExtendOutput colMap w₀ y (colMap d) = y d := by
        have hd : ∃ d' : Fin m, colMap d' = colMap d := ⟨d, rfl⟩
        simp only [reducedExtendOutput, dite_eq_left hd]
        congr 1
        exact colMap.injective (Classical.choose_spec hd)
      have hmul_d : ((splitDom.symm (v, 0)) ᵥ* Khat) (colMap d) =
          (v ᵥ* Khat.submatrix rowMap colMap) d := by
        simp only [vecMul, dotProduct, Matrix.submatrix_apply]
        rw [hsum_row_split]
        simp [hdom_map, hdom_rem]
      rw [hout_d, hmul_d]
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp ((hpref_iff v).mp h))]
  · intro z _ hz
    split_ifs with hp
    · rw [hprod_split]
      obtain ⟨j₀, hj₀⟩ : ∃ j : RemCol, ∑ r : RemRow, z r * Khat r.1 j.1 ≠ 0 := by
        by_contra! hall; exact hz (hrem_zero z hall)
      have hmul_j₀ : ((splitDom.symm (v, z)) ᵥ* Khat) j₀.1 ≠ 0 := by
        simp only [vecMul, dotProduct]
        rw [hsum_row_split]
        have hs1 : ∑ i : Fin m, (splitDom.symm (v, z)) (rowMap i) * Khat (rowMap i) j₀.1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have h0i : Khat (rowMap i) j₀.1 = 0 := hzero (rowMap i) j₀.1 ⟨i, rfl⟩ j₀.2
            rw [h0i, mul_zero]
        simp [hs1, hdom_rem, hj₀]
      have hj₀_not : ¬ ∃ d : Fin m, colMap d = j₀.1 := j₀.2
      have hfac0 : W.prob (((splitDom.symm (v, z)) ᵥ* Khat) j₀.1)
          (reducedExtendOutput colMap w₀ y j₀.1) = 0 := by
        rw [reducedExtendOutput, dite_eq_right hj₀_not, hw₀.prob_eq, ite_eq_right hmul_j₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hfac0, mul_zero]
    · rfl
  · intro hz0
    exact absurd (Finset.mem_univ _) hz0

/-- Extended input prefix $\tilde{u}_0^\psi$ for single-coordinate shortening on row $a$
(`shortening.tex:132`), placing $u_i$ at $a.\mathrm{succAbove}\,i$ for $i \le \phi$ and $0$ at
$a$ when $a \le \psi$. -/
@[expose] noncomputable def extendShortenedInput {n : ℕ} (a : Fin (n + 1)) (phi : Fin n)
    (u : Fin (phi.1 + 1) → ZMod 2) (r : Fin ((a.succAbove phi).1 + 1)) : ZMod 2 :=
  if hr : (⟨r.1, by omega⟩ : Fin (n + 1)) = a then 0
  else u ⟨(Classical.choose (Fin.exists_succAbove_eq hr)).1, by
    have hle := Fin.succAbove_le_succAbove_iff (p := a)
      (i := Classical.choose (Fin.exists_succAbove_eq hr)) (j := phi)
    rw [Classical.choose_spec (Fin.exists_succAbove_eq hr)] at hle
    exact Nat.lt_succ_of_le (hle.mp (Nat.lt_succ_iff.mp r.2))⟩

/-- At the removed row index $a$ (when $a \le a.\mathrm{succAbove}\,\phi$), `extendShortenedInput`
is $0$. -/
@[simp, grind =]
theorem extendShortenedInput_apply_removed {n : ℕ} (a : Fin (n + 1)) (phi : Fin n)
    (u : Fin (phi.1 + 1) → ZMod 2) (ha : a.1 ≤ (a.succAbove phi).1) :
    extendShortenedInput a phi u ⟨a.1, Nat.lt_succ_of_le ha⟩ = 0 := by
  simp [extendShortenedInput]

/-- At retained row index $a.\mathrm{succAbove}\,i$ ($i \le \phi$), `extendShortenedInput`
recovers $u_i$. -/
@[simp, grind =]
theorem extendShortenedInput_apply_succAbove {n : ℕ} (a : Fin (n + 1)) (phi : Fin n)
    (u : Fin (phi.1 + 1) → ZMod 2) (i : Fin (phi.1 + 1)) :
    extendShortenedInput a phi u
      ⟨(a.succAbove ⟨i.1, by omega⟩).1, by
        have hle : (a.succAbove ⟨i.1, by omega⟩).1 ≤ (a.succAbove phi).1 :=
          Fin.succAbove_le_succAbove_iff.mpr (Nat.lt_succ_iff.mp i.2)
        omega⟩ = u i := by
  have hne : (⟨(a.succAbove ⟨i.1, by omega⟩).1, by omega⟩ : Fin (n + 1)) ≠ a :=
    Fin.succAbove_ne a ⟨i.1, by omega⟩
  simp only [extendShortenedInput, dite_eq_right hne]
  congr 1
  ext
  exact congrArg (Fin.val : Fin n → ℕ) (predOfNe'_succAbove a ⟨i.1, by omega⟩)

/-- Extended channel output $\tilde{y}_0^n$ for shortening on column $j$, placing $w_0$ at
shortened column $j$ and $y_c$ at retained column $j.\mathrm{succAbove}\,c$. -/
@[expose] noncomputable def extendShortenedOutput {n : ℕ} (j : Fin (n + 1)) {Y : Type*}
    (w₀ : Y) (y : Fin n → Y) (c : Fin (n + 1)) : Y :=
  if hc : c = j then w₀ else y (Classical.choose (Fin.exists_succAbove_eq hc))

/-- At the shortened column $j$, `extendShortenedOutput` equals $w_0$. -/
@[simp, grind =]
theorem extendShortenedOutput_apply_self {n : ℕ} (j : Fin (n + 1)) {Y : Type*}
    (w₀ : Y) (y : Fin n → Y) :
    extendShortenedOutput j w₀ y j = w₀ := by
  simp [extendShortenedOutput]

/-- At retained column $j.\mathrm{succAbove}\,c$, `extendShortenedOutput` equals $y_c$. -/
@[simp, grind =]
theorem extendShortenedOutput_apply_succAbove {n : ℕ} (j : Fin (n + 1)) {Y : Type*}
    (w₀ : Y) (y : Fin n → Y) (c : Fin n) :
    extendShortenedOutput j w₀ y (j.succAbove c) = y c := by
  simp only [extendShortenedOutput, dite_eq_right (Fin.succAbove_ne j c)]
  congr 1
  exact predOfNe'_succAbove j c

/-- **Equation (12) (`shortening.tex:135-136`)**: single-layer kernel processing probability of
$s_{\{j\}}(K)$ at phase $\phi$ equals single-layer kernel processing of $K$ at extended phase
$\psi = a.\mathrm{succAbove}\,\phi$ on $\tilde{u}_0^\psi \cdot T^{(\psi)}$ and $\tilde{y}_0^n$. -/
theorem shortenedSingleLayerProb_eq {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1))
    {Y : Type*} [Fintype Y] {W : BinaryDMC Y} {w₀ : Y} (hw₀ : IsZeroOutputSymbol W w₀)
    (phi : Fin n) (u : Fin (phi.1 + 1) → ZMod 2) (y : Fin n → Y) :
    singleLayerProb (shortenSingleCoordinate K j) W phi u y =
      singleLayerProb K W ((lastNonzeroRowInCol K j).succAbove phi)
        (extendShortenedInput (lastNonzeroRowInCol K j) phi u ᵥ*
          leadingSubmatrix (shortenUpperTriangular K j)
            ((lastNonzeroRowInCol K j).succAbove phi))
        (extendShortenedOutput j w₀ y) := by
  let a := lastNonzeroRowInCol K j
  have hu_eq :
      reducedExtendInput (Fin.succAboveEmb a) phi u = extendShortenedInput a phi u := by
    ext s
    simp only [reducedExtendInput, extendShortenedInput]
    by_cases hsa : (⟨s.1, by omega⟩ : Fin (n + 1)) = a
    · have hnot :
          ¬ ∃ i : Fin (phi.1 + 1), (Fin.succAboveEmb a ⟨i.1, by omega⟩).1 = s.1 := by
        rintro ⟨i, hi⟩
        exact Fin.succAbove_ne a ⟨i.1, by omega⟩ (Fin.ext (hi.trans (congrArg Fin.val hsa)))
      rw [dite_eq_right hnot, dite_eq_left hsa]
    · let idx := predOfNe' a ⟨s.1, by omega⟩ hsa
      have hidx_le : idx.1 ≤ phi.1 := by
        have hle := Fin.succAbove_le_succAbove_iff (p := a) (i := idx) (j := phi)
        rw [succAbove_predOfNe'] at hle
        exact hle.mp (Nat.lt_succ_iff.mp s.2)
      let i₀ : Fin (phi.1 + 1) := ⟨idx.1, Nat.lt_succ_of_le hidx_le⟩
      have hex : ∃ i : Fin (phi.1 + 1), (Fin.succAboveEmb a ⟨i.1, by omega⟩).1 = s.1 :=
        ⟨i₀, congrArg Fin.val (succAbove_predOfNe' a ⟨s.1, by omega⟩ hsa)⟩
      have hch : Classical.choose hex = i₀ := by
        ext
        have hspec : a.succAbove ⟨(Classical.choose hex).1, by omega⟩ = a.succAbove idx :=
          (Fin.ext (Classical.choose_spec hex)).trans
            (succAbove_predOfNe' a ⟨s.1, by omega⟩ hsa).symm
        exact congrArg (Fin.val : Fin n → ℕ) (Fin.succAbove_right_injective (p := a) hspec)
      rw [dite_eq_left hex, dite_eq_right hsa, hch]
      rfl
  have hy_eq :
      reducedExtendOutput (Fin.succAboveEmb j) w₀ y = extendShortenedOutput j w₀ y := by
    ext c
    simp only [reducedExtendOutput, extendShortenedOutput]
    by_cases hcj : c = j
    · rw [hcj]
      have hnot : ¬ ∃ d : Fin n, Fin.succAboveEmb j d = j := by
        rintro ⟨d, hd⟩; exact Fin.succAbove_ne j d hd
      rw [dite_eq_right hnot, dite_eq_left rfl]
    · let d₀ := predOfNe' j c hcj
      have hex : ∃ d : Fin n, Fin.succAboveEmb j d = c := ⟨d₀, succAbove_predOfNe' j c hcj⟩
      have hch : Classical.choose hex = d₀ :=
        Fin.succAbove_right_injective (p := j)
          ((Classical.choose_spec hex).trans (succAbove_predOfNe' j c hcj).symm)
      rw [dite_eq_left hex, dite_eq_right hcj, hch]
      rfl
  have hzero : ∀ (r c : Fin (n + 1)),
      r ∈ Set.range (Fin.succAboveEmb a) → c ∉ Set.range (Fin.succAboveEmb j) →
      (shortenUpperTriangular K j * K) r c = 0 := by
    rintro r c ⟨d, rfl⟩ hc
    have hcj : c = j := by
      by_contra hne
      exact hc ⟨predOfNe' j c hne, succAbove_predOfNe' j c hne⟩
    subst hcj
    exact shortenSingleRowOp_apply_col_of_ne hK c (Fin.succAbove_ne a d)
  have hmain := reducedShortenedSingleLayerProb_eq (Fin.succAboveEmb a) (Fin.strictMono_succAbove a)
    (Fin.succAboveEmb j) (isUpperUnitriangular_shortenUpperTriangular K j) hK hzero hw₀ phi u y
  rw [hu_eq, hy_eq] at hmain
  exact hmain

end ShortenedKernelProcessing

/-! ### Source discrepancy disproofs (`shortening.tex` §II-B, Eqs. (11)–(12)) -/

section SourceErrata

/-- The noiseless binary-input channel $W(y \mid c) = \mathbf{1}_{c = y}$ over $\mathbb{F}_2$. -/
@[expose] def noiselessBinaryDMC : BinaryDMC (ZMod 2) where
  prob c y := if c.val = y.val then (1 : ℝ) else (0 : ℝ)
  nonneg c y := by by_cases h : c.val = y.val <;> simp [h]
  sum_one c := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rcases zmod_two_eq_zero_or_one' c with rfl | rfl <;> simp [ZMod.val_zero, ZMod.val_one]

private lemma noiselessBinaryDMC_prob (c y : ZMod 2) :
    noiselessBinaryDMC.prob c y = if c = y then 1 else 0 := by
  fin_cases c <;> fin_cases y <;> rfl

private lemma not_upperTriangular_three (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (h : ∀ π : Equiv.Perm (Fin 3), ¬ (M 1 (π 0) = 0 ∧ M 2 (π 0) = 0 ∧ M 2 (π 1) = 0)) :
    ¬ ∃ π : Equiv.Perm (Fin 3), ∀ i j : Fin 3, j < i → M i (π j) = 0 := by
  rintro ⟨π, hπ⟩
  exact h π ⟨hπ 1 0 (by decide), hπ 2 0 (by decide), hπ 2 1 (by decide)⟩

/-- `0 : ZMod 2` is a deterministic zero-output symbol for `noiselessBinaryDMC`. -/
theorem isZeroOutputSymbol_noiselessBinaryDMC : IsZeroOutputSymbol noiselessBinaryDMC 0 := by
  simp [IsZeroOutputSymbol, noiselessBinaryDMC_prob]

/-- Genuine $3 \times 3$ polarization kernel
$K_3 = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 1 & 0 & 0 \end{pmatrix}$ over $\mathbb{F}_2$
for which shortening column $j = 0$ removes row $a = 2 \neq j$. -/
@[expose] def counterexampleKernel3 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 1, 1; 1, 0, 0]

/-- `counterexampleKernel3` is a genuine $3 \times 3$ polarization kernel. -/
theorem isPolarizationKernel_counterexampleKernel3 :
    IsPolarizationKernel counterexampleKernel3 := by
  refine ⟨⟨⟨counterexampleKernel3, !![0, 0, 1; 1, 0, 1; 1, 1, 1], ?_, ?_⟩, rfl⟩,
    not_upperTriangular_three counterexampleKernel3 (by decide)⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- **Erratum 1 counterexample (`shortening.tex:133`, Eq. (12))**: when shortening
`counterexampleKernel3` on column $j = 0$ (where removed row $a = 2 \neq j$), placing $y = (1, 1)$
at retained row indices $A^{(1)} = (0, 1)$ and $w_0 = 0$ at removed row index $a = 2$ yields
probability $0$, disagreeing with $\widetilde{\mathbf{W}}_1^{(0)}((0) \mid (1, 1)) = 1$, whereas
placing $y$ at retained column indices $J^{(1)} = (1, 2)$ and $w_0 = 0$ at shortened column $j = 0$
agrees identically. -/
theorem shortening_tex_line133_row_index_discrepancy :
    let j : Fin 3 := 0
    let a := lastNonzeroRowInCol counterexampleKernel3 j
    let phi : Fin 2 := 0
    let u : Fin (phi.1 + 1) → ZMod 2 := fun _ ↦ 0
    let y : Fin 2 → ZMod 2 := ![1, 1]
    let uTrans := extendShortenedInput a phi u ᵥ*
      leadingSubmatrix (shortenUpperTriangular counterexampleKernel3 j) (a.succAbove phi)
    let yRowPlaced := extendShortenedOutput a 0 y
    let yColPlaced := extendShortenedOutput j 0 y
    singleLayerProb (shortenSingleCoordinate counterexampleKernel3 j)
        noiselessBinaryDMC phi u y = 1 ∧
      singleLayerProb counterexampleKernel3 noiselessBinaryDMC
        (a.succAbove phi) uTrans yColPlaced = 1 ∧
      singleLayerProb counterexampleKernel3 noiselessBinaryDMC
        (a.succAbove phi) uTrans yRowPlaced = 0 := by
  intro j a phi u y uTrans yRowPlaced yColPlaced
  have ha : a = 2 := by decide
  have hK'0 : shortenSingleCoordinate counterexampleKernel3 j = !![1, 0; 1, 1] := by
    ext i c; fin_cases i <;> fin_cases c <;> decide
  have hshort1 :
      singleLayerProb (shortenSingleCoordinate counterexampleKernel3 j)
        noiselessBinaryDMC phi u y = 1 := by
    rw [singleLayerProb_eq_sum, hK'0]
    let v₀ : Fin 2 → ZMod 2 := ![0, 1]
    rw [Finset.sum_eq_single v₀]
    · have hp01 : ∀ c : Fin 2,
          noiselessBinaryDMC.prob ((v₀ ᵥ* !![1, 0; 1, 1]) c) (y c) = 1 := fun c ↦ by
        fin_cases c <;>
          simp [v₀, y, noiselessBinaryDMC_prob, vecMul, dotProduct, Fin.sum_univ_two]
      exact Finset.prod_eq_one fun c _ ↦ hp01 c
    · intro v hv hvne
      have hv0 : v 0 = 0 := (Finset.mem_filter.mp hv).2 0
      rcases zmod_two_eq_zero_or_one' (v 1) with h1 | h1
      · have hne : (v ᵥ* !![1, 0; 1, 1]) 0 ≠ y 0 := by
          simp only [vecMul, dotProduct, Fin.sum_univ_two, hv0, h1, y, Matrix.cons_val_zero]
          decide
        rw [Fin.prod_univ_two]
        simp only [noiselessBinaryDMC_prob, ite_eq_right hne, zero_mul]
      · exact absurd (by ext i; fin_cases i <;> simp [v₀, hv0, h1]) hvne
    · intro hv₀
      apply False.elim (hv₀ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro r; fin_cases r; rfl
  refine ⟨hshort1, ?_, ?_⟩
  · rw [← shortenedSingleLayerProb_eq isPolarizationKernel_counterexampleKernel3.isUnit j
      isZeroOutputSymbol_noiselessBinaryDMC phi u y]
    exact hshort1
  · have hyr : yRowPlaced = extendShortenedOutput (2 : Fin 3) 0 y := by
      change extendShortenedOutput a 0 y = _; rw [ha]
    have hyr0 : yRowPlaced 0 = 1 := hyr ▸ extendShortenedOutput_apply_succAbove (2 : Fin 3) 0 y 0
    have hyr1 : yRowPlaced 1 = 1 := hyr ▸ extendShortenedOutput_apply_succAbove (2 : Fin 3) 0 y 1
    have hyr2 : yRowPlaced 2 = 0 := hyr ▸ extendShortenedOutput_apply_self (2 : Fin 3) 0 y
    have hphi0 : (a.succAbove phi).1 = 0 := by decide
    have hu0 : uTrans ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ = 0 := by
      have hext : extendShortenedInput a phi u ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ = 0 := by
        have h0 := extendShortenedInput_apply_succAbove a phi u ⟨0, by decide⟩
        have h0eq : (⟨(a.succAbove ⟨0, by decide⟩).1, by
            have hle : (a.succAbove ⟨0, by decide⟩).1 ≤ (a.succAbove phi).1 :=
              Fin.succAbove_le_succAbove_iff.mpr (by decide)
            omega⟩ : Fin ((a.succAbove phi).1 + 1)) =
            ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ := by
          ext; exact show (a.succAbove ⟨0, by decide⟩).1 = 0 by decide
        rw [h0eq] at h0; exact h0
      simp only [uTrans, vecMul, dotProduct, leadingSubmatrix_apply]
      rw [Finset.sum_eq_single ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩]
      · rw [hext, zero_mul]
      · intro r _ hr; exfalso; apply hr; ext; have hr2 := r.2; omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [singleLayerProb_eq_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw0 : w 0 = 0 :=
      ((Finset.mem_filter.mp hw).2 ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩).trans hu0
    have hne_c : ∃ c : Fin 3, (w ᵥ* counterexampleKernel3) c ≠ yRowPlaced c := by
      have h012 : ∀ (c : Fin 3) (yr : ZMod 2), yRowPlaced c = yr →
          w 0 * counterexampleKernel3 0 c + w 1 * counterexampleKernel3 1 c +
            w 2 * counterexampleKernel3 2 c ≠ yr →
          (w ᵥ* counterexampleKernel3) c ≠ yRowPlaced c := by
        intro c yr hyr' hne; rw [hyr']; simpa [vecMul, dotProduct, Fin.sum_univ_three] using hne
      rcases zmod_two_eq_zero_or_one' (w 1) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one' (w 2) with h2 | h2
      · exact ⟨0, h012 0 1 hyr0 (by simp [counterexampleKernel3, hw0, h1, h2])⟩
      · exact ⟨1, h012 1 1 hyr1 (by simp [counterexampleKernel3, hw0, h1, h2])⟩
      · exact ⟨0, h012 0 1 hyr0 (by simp [counterexampleKernel3, hw0, h1, h2])⟩
      · exact ⟨2, h012 2 0 hyr2 (by simp [counterexampleKernel3, hw0, h1, h2])⟩
    obtain ⟨c, hc⟩ := hne_c
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [noiselessBinaryDMC_prob, hc])

/-- **Erratum 2 counterexample (`shortening.tex:128,136`, Eqs. (11)–(12))**: for
$\widehat{K} = T K$ with upper-unitriangular $T = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\
0 & 0 & 1 \end{pmatrix}$ over $\mathbb{F}_2$ (where $T^{-1} \neq T$), evaluating
$\mathbf{W}_1^{(2)}$ at $u \cdot (T^{-1})^{(2)}$ gives $0$, whereas
$\widehat{\mathbf{W}}_1^{(2)}(u \mid y) = 1$. -/
theorem shortening_tex_eq11_inv_orientation_discrepancy :
    let T₃ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
    let K₃ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 1, 1, 0; 1, 0, 1]
    let phi : Fin 3 := 2
    let u : Fin 3 → ZMod 2 := ![1, 0, 0]
    let y : Fin 3 → ZMod 2 := ![0, 1, 0]
    IsUpperUnitriangular T₃ ∧
      singleLayerProb (T₃ * K₃) noiselessBinaryDMC phi u y = 1 ∧
      singleLayerProb K₃ noiselessBinaryDMC phi (u ᵥ* leadingSubmatrix T₃⁻¹ phi) y = 0 := by
  intro T₃ K₃ phi u y
  have hT₃ : IsUpperUnitriangular T₃ := by
    refine ⟨fun i r hir ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases r <;> first | exact absurd hir (by decide) | decide
    · fin_cases i <;> decide
  have hT₃_inv : T₃⁻¹ = !![1, 1, 1; 0, 1, 1; 0, 0, 1] := by
    apply Matrix.inv_eq_right_inv; ext row col; fin_cases row <;> fin_cases col <;> decide
  refine ⟨hT₃, ?_, ?_⟩
  · rw [singleLayerProb_upperUnitriangular_mul hT₃ K₃, singleLayerProb_eq_sum]
    let v₁ : Fin 3 → ZMod 2 := ![1, 1, 0]
    rw [Finset.sum_eq_single v₁]
    · have hprod : ∀ c : Fin 3, noiselessBinaryDMC.prob ((v₁ ᵥ* K₃) c) (y c) = 1 := fun c ↦ by
        fin_cases c <;>
          (simp only [v₁, K₃, y, noiselessBinaryDMC_prob, vecMul, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one]
           split_ifs with h
           · rfl
           · exact absurd (by decide) h)
      exact Finset.prod_eq_one fun c _ ↦ hprod c
    · intro v hv hvne
      apply False.elim (hvne ?_)
      ext r; have hr := (Finset.mem_filter.mp hv).2 r; fin_cases r <;> exact hr.trans (by decide)
    · intro hv₁
      refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩) hv₁
      fin_cases r <;> decide
  · rw [singleLayerProb_eq_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_eq : v = ![1, 1, 1] := by
      ext r; have hr := (Finset.mem_filter.mp hv).2 r
      fin_cases r <;> exact hr.trans (by rw [hT₃_inv]; decide)
    have hc : (v ᵥ* K₃) 0 ≠ y 0 := by
      rw [hv_eq]
      simp only [K₃, y, vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      decide
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [noiselessBinaryDMC_prob, hc])

end SourceErrata

/-! ### Intended-domain non-vacuity witnesses (`shortening.tex` §III-C, Table 1) -/

section NonVacuityWitnesses

/-- Explicit $4 \times 4$ matrix form of the Arıkan kernel $F_2 = \mathrm{arikanMatrix}\,2$. -/
theorem arikanMatrix_two_eq :
    arikanMatrix 2 = !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- $F_2 = \mathrm{arikanMatrix}\,2$ is a genuine $4 \times 4$ polarization kernel. -/
theorem isPolarizationKernel_arikanMatrix_two : IsPolarizationKernel (arikanMatrix 2) := by
  refine ⟨⟨⟨arikanMatrix 2, arikanMatrix 2, ?_, ?_⟩, rfl⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨π, hπ⟩
    have h30 := hπ 3 0 (by decide)
    rw [arikanMatrix_two_eq] at h30
    have hall1 : ∀ x : Fin 4,
        (!![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 1] :
          Matrix (Fin 4) (Fin 4) (ZMod 2)) 3 x = 1 := fun x ↦ by fin_cases x <;> rfl
    rw [hall1] at h30
    exact one_ne_zero h30

/-- The partial distances profile of $F_2 = \mathrm{arikanMatrix}\,2$ is $(1, 2, 2, 4)$, and
every row weight equals its partial distance. -/
theorem partialDistProfile_arikanMatrix_two :
    partialDistProfile (arikanMatrix 2) = ![1, 2, 2, 4] ∧
      ∀ i : Fin 4, hammingNorm ((arikanMatrix 2).row i) = partialDist (arikanMatrix 2) i := by
  have hwt : ∀ i : Fin 4, hammingNorm ((arikanMatrix 2).row i) = (![1, 2, 2, 4] : Fin 4 → ℕ) i :=
    fun i ↦ by fin_cases i <;> decide
  have hpdp : ∀ i : Fin 4, partialDist (arikanMatrix 2) i = (![1, 2, 2, 4] : Fin 4 → ℕ) i := by
    intro i
    apply le_antisymm
    · rw [← hwt i]; exact partialDist_le_hammingNorm (arikanMatrix 2) i
    · rw [le_partialDist_iff]
      intro c hc
      obtain ⟨a, ha0, rfl⟩ := mem_kernelCode_iff.mp hc
      have hvec : a ᵥ* arikanMatrix 2 =
          ![a ⟨0, by decide⟩, a ⟨1, by decide⟩, a ⟨2, by decide⟩, a ⟨3, by decide⟩] ᵥ*
            !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 1] := by
        rw [arikanMatrix_two_eq]; ext col
        fin_cases col <;> simp [vecMul, dotProduct, Fin.sum_univ_four]
      fin_cases i
      · change 1 ≤ hammingDist ((arikanMatrix 2).row 0) (a ᵥ* arikanMatrix 2)
        rcases zmod_two_eq_zero_or_one' (a ⟨1, by decide⟩) with h1 | h1 <;>
          rcases zmod_two_eq_zero_or_one' (a ⟨2, by decide⟩) with h2 | h2 <;>
          rcases zmod_two_eq_zero_or_one' (a ⟨3, by decide⟩) with h3 | h3 <;>
        · rw [hvec, arikanMatrix_two_eq, ha0 ⟨0, by decide⟩ (by decide), h1, h2, h3]; decide
      · change 2 ≤ hammingDist ((arikanMatrix 2).row 1) (a ᵥ* arikanMatrix 2)
        rcases zmod_two_eq_zero_or_one' (a ⟨2, by decide⟩) with h2 | h2 <;>
          rcases zmod_two_eq_zero_or_one' (a ⟨3, by decide⟩) with h3 | h3 <;>
        · rw [hvec, arikanMatrix_two_eq, ha0 ⟨0, by decide⟩ (by decide),
            ha0 ⟨1, by decide⟩ (by decide), h2, h3]; decide
      · change 2 ≤ hammingDist ((arikanMatrix 2).row 2) (a ᵥ* arikanMatrix 2)
        rcases zmod_two_eq_zero_or_one' (a ⟨3, by decide⟩) with h3 | h3 <;>
        · rw [hvec, arikanMatrix_two_eq, ha0 ⟨0, by decide⟩ (by decide),
            ha0 ⟨1, by decide⟩ (by decide), ha0 ⟨2, by decide⟩ (by decide), h3]; decide
      · change 4 ≤ hammingDist ((arikanMatrix 2).row 3) (a ᵥ* arikanMatrix 2)
        have hbot : kernelCode (arikanMatrix 2) 4 = ⊥ :=
          kernelCode_of_le (arikanMatrix 2) (by decide)
        have hc0 : a ᵥ* arikanMatrix 2 = 0 := by
          rw [show (↑((fun i : Fin 4 ↦ i) ⟨3, by decide⟩) + 1 : ℕ) = 4 by decide,
            hbot, Submodule.mem_bot] at hc
          exact hc
        rw [hc0, hammingDist_zero_right]; decide
  refine ⟨funext hpdp, fun i ↦ (hwt i).trans (hpdp i).symm⟩

/-- The error exponent of $F_2 = \mathrm{arikanMatrix}\,2$ equals $E(F_2) = 1/2$. -/
theorem kernelErrorExponent_arikanMatrix_two :
    kernelErrorExponent (arikanMatrix 2) = 1 / 2 := by
  have hpdp := partialDistProfile_arikanMatrix_two.1
  have h0 : partialDistProfile (arikanMatrix 2) 0 = 1 := congrFun hpdp 0
  have h1 : partialDistProfile (arikanMatrix 2) 1 = 2 := congrFun hpdp 1
  have h2 : partialDistProfile (arikanMatrix 2) 2 = 2 := congrFun hpdp 2
  have h3 : partialDistProfile (arikanMatrix 2) 3 = 4 := congrFun hpdp 3
  change (∑ i : Fin 4, Real.logb ((4 : ℕ) : ℝ) (partialDistProfile (arikanMatrix 2) i : ℝ)) /
    ((4 : ℕ) : ℝ) = 1 / 2
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  rw [Real.logb_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 4)]
  have hlog2 : Real.logb 4 2 = 1 / 2 := by
    rw [Real.logb, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    have hne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp [hne]
  rw [hlog2]; norm_num

/-- **Joint intended-domain non-vacuity witness**: shortening $F_2 = \mathrm{arikanMatrix}\,2$ at
column $j = 3$ produces a genuine $3 \times 3$ polarization kernel satisfying `IsShortenedKernelAt`
with PDP $(1, 2, 2)$ (realizing `partialDist_shortenSingle_of_weight_eq_pdp`), and shortening at
column $j = 1$ produces a genuine $3 \times 3$ polarization kernel with nonempty modified-row set
$\mathcal{X}_{\{1\}}(F_2)$ containing row $1$. -/
theorem arikanMatrix_two_shortening_witnesses :
    IsPolarizationKernel (shortenSingleCoordinate (arikanMatrix 2) 3) ∧
      IsShortenedKernelAt (arikanMatrix 2) 3 (shortenSingleCoordinate (arikanMatrix 2) 3) ∧
      partialDistProfile (shortenSingleCoordinate (arikanMatrix 2) 3) = ![1, 2, 2] ∧
      IsPolarizationKernel (shortenSingleCoordinate (arikanMatrix 2) 1) ∧
      IsShortenedKernelAt (arikanMatrix 2) 1 (shortenSingleCoordinate (arikanMatrix 2) 1) ∧
      (⟨1, by decide⟩ : Fin 4) ∈ singleModifiedRows (arikanMatrix 2) 1 := by
  have hK := isPolarizationKernel_arikanMatrix_two
  have hK'3 : shortenSingleCoordinate (arikanMatrix 2) 3 = !![1, 0, 0; 1, 1, 0; 1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hK'1 : shortenSingleCoordinate (arikanMatrix 2) 1 = !![1, 0, 0; 0, 1, 1; 1, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨isUnit_shortenSingleCoordinate hK.isUnit 3, ?_⟩,
    isShortenedKernelAt_shortenSingleCoordinate hK.isUnit 3, ?_,
    ⟨isUnit_shortenSingleCoordinate hK.isUnit 1, ?_⟩,
    isShortenedKernelAt_shortenSingleCoordinate hK.isUnit 1, by decide⟩
  · rw [hK'3]; exact not_upperTriangular_three _ (by decide)
  · ext k
    have ha3 : (lastNonzeroRowInCol (arikanMatrix 2) 3).1 = 3 := by decide
    have hlt3 : k.1 < (lastNonzeroRowInCol (arikanMatrix 2) 3).1 := by rw [ha3]; exact k.2
    have hmod3 : ∀ b : Fin 4, b ∉ singleModifiedRows (arikanMatrix 2) 3 := fun b ↦ by
      fin_cases b <;> decide
    have hlem := (partialDist_shortenSingle_of_weight_eq_pdp hK.isUnit
      partialDistProfile_arikanMatrix_two.2 3 k).2.2 hlt3 (hmod3 _)
    fin_cases k <;> exact hlem.trans (congrFun partialDistProfile_arikanMatrix_two.1 _)
  · rw [hK'1]; exact not_upperTriangular_three _ (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2110_07351
