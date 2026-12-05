module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V.A. Bovdi, V.P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group",
   arXiv:2104.11439, https://arxiv.org/abs/2104.11439, DOI:
   https://doi.org/10.1016/j.laa.2021.04.019. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11439.GeneratingSolutions

import Mathlib.Data.ZMod.QuotientRing

/-!
# Structure of Elements of the Zelisko Group over Cyclic Quotients

Formalization of Lemmas 9–11 and Theorem B of V. A. Bovdi and V. P. Shchedryk,
*Generating solutions of a linear equation and structure of elements of the Zelisko group*
(`arXiv:2104.11439v1`), characterizing the Zelisko group $\mathbf{G}_\Phi \le \mathrm{GL}_n(R_m)$
of a nonsingular Smith-ordered diagonal matrix $\Phi = \mathrm{diag}(\varphi_1, \dots, \varphi_n)$
over a proper nontrivial cyclic quotient $R_m = R / m R$ of a commutative Bézout domain $R$ of
stable range $1.5$.

## Main declarations

- **Permutation index sets and Lemma 9 (``, `\eqref{Eq:7}`, `\eqref{Eq:8}`)**:
  `Papers.arxiv_2104_11439.permUpperSet`,
  `Papers.arxiv_2104_11439.permLowerEqSet`,
  `Papers.arxiv_2104_11439.lemma9_perm_ratio_prod_eq`,
  `Papers.arxiv_2104_11439.lemma9_exists_generatingSolutions_perm_prod_eq`.
- **Triangular multiplier matrices and Lemmas 10–11 (``, ``)**:
  `Papers.arxiv_2104_11439.lowerScaleMatrix`,
  `Papers.arxiv_2104_11439.upperScaleMatrix`,
  `Papers.arxiv_2104_11439.lemma10_det_lowerScaleMatrix_eq_det_upperScaleMatrix`,
  `Papers.arxiv_2104_11439.lemma11_lowerScaleMatrix_mul_diagonal_eq`.
- **Theorem B (``, `\eqref{Eq:2}`) and intended-domain witnesses**:
  `Papers.arxiv_2104_11439.theoremB_mem_zeliskoGroup_iff_minGeneratingSolution`,
  `Papers.arxiv_2104_11439.theoremB_mem_zeliskoGroup_iff_generatingSolution`,
  `Papers.arxiv_2104_11439.theoremB_mem_zeliskoGroup_iff_exists_lowerScaleMatrix`,
  `Papers.arxiv_2104_11439.theoremAB_zmod36_nonvacuity_witness`,
  `Papers.arxiv_2104_11439.theoremAB_intQuot36_joint_witness`.

## Source correspondence

- `main.tex`:
  - Section 1 (``, `\eqref{Eq:2}`):
    `theoremB_mem_zeliskoGroup_iff_minGeneratingSolution`,
    `theoremB_mem_zeliskoGroup_iff_generatingSolution`,
    `theoremB_mem_zeliskoGroup_iff_exists_lowerScaleMatrix`.
  - Section 2 (``, `\eqref{Eq:7}`, `\eqref{Eq:8}`, ``, ``,
    `\eqref{Eq:9}`, and the proof of ``):
    `permUpperSet`, `permLowerEqSet`, `lemma9_perm_ratio_prod_eq`,
    `lemma9_exists_generatingSolutions_perm_prod_eq`, `lowerScaleMatrix`, `upperScaleMatrix`,
    `lemma10_det_lowerScaleMatrix_eq_det_upperScaleMatrix`,
    `lemma11_lowerScaleMatrix_mul_diagonal_eq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `` in Section 1.
-/

public section

universe u

namespace Papers.arxiv_2104_11439

open Matrix Ring

/-! ### Permutation index sets and Lemma 9 -/

section PermutationProd

/-- The upper-inversion index set $\mathfrak{I}_1(\sigma) = \{ i \in \mathrm{Fin}\,n \mid
\sigma(i) < i \}$ corresponding to columns $\binom{i}{\sigma(i)}$ with $i > \sigma(i)$. -/
def permUpperSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ σ i < i

/-- Membership characterization for `permUpperSet`. -/
@[simp, grind =]
theorem mem_permUpperSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ permUpperSet σ ↔ σ i < i := by
  simp [permUpperSet]

/-- The lower-or-fixed index set $\mathfrak{I}_2(\sigma) = \{ i \in \mathrm{Fin}\,n \mid
i \le \sigma(i) \}$ corresponding to columns $\binom{i}{\sigma(i)}$ with $i \le \sigma(i)$. -/
def permLowerEqSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i ≤ σ i

/-- Membership characterization for `permLowerEqSet`. -/
@[simp, grind =]
theorem mem_permLowerEqSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ permLowerEqSet σ ↔ i ≤ σ i := by
  simp [permLowerEqSet]

/-- **Lemma 9(a)** (``, `\eqref{Eq:7}`): For every permutation $\sigma \in S_n$,
\[
  \prod_{i \in \mathfrak{I}_1(\sigma)} \frac{i + 1}{\sigma(i) + 1} =
  \prod_{i \in \mathfrak{I}_2(\sigma)} \frac{\sigma(i) + 1}{i + 1}
\]
in $\mathbb{Q}$. -/
theorem lemma9_perm_ratio_prod_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∏ i ∈ permUpperSet σ, ((i.1 + 1 : ℚ) / ((σ i).1 + 1 : ℚ))) =
      ∏ i ∈ permLowerEqSet σ, (((σ i).1 + 1 : ℚ) / (i.1 + 1 : ℚ)) := by
  let x : Fin n → ℚ := fun i ↦ (i.1 + 1 : ℚ)
  have hx_ne : ∀ i : Fin n, x i ≠ 0 := fun i ↦ by
    dsimp [x]
    positivity
  have hlo_eq : permLowerEqSet σ = Finset.univ.filter (fun i : Fin n ↦ ¬ σ i < i) := by
    ext i
    simp [permLowerEqSet, not_lt]
  have hsplit_id :
      (∏ i ∈ permUpperSet σ, x i) * (∏ i ∈ permLowerEqSet σ, x i) = ∏ i : Fin n, x i := by
    rw [permUpperSet, hlo_eq]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i < i) x
  have hsplit_σ :
      (∏ i ∈ permUpperSet σ, x (σ i)) * (∏ i ∈ permLowerEqSet σ, x (σ i)) =
        ∏ i : Fin n, x (σ i) := by
    rw [permUpperSet, hlo_eq]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i < i)
      (fun i ↦ x (σ i))
  have hperm : (∏ i : Fin n, x (σ i)) = ∏ i : Fin n, x i := Equiv.prod_comp σ x
  have hd1 : (∏ i ∈ permUpperSet σ, x (σ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx_ne (σ i)
  have hd2 : (∏ i ∈ permLowerEqSet σ, x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx_ne i
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_div_iff hd1 hd2]
  calc (∏ i ∈ permUpperSet σ, x i) * (∏ i ∈ permLowerEqSet σ, x i)
      = ∏ i : Fin n, x i := hsplit_id
    _ = ∏ i : Fin n, x (σ i) := hperm.symm
    _ = (∏ i ∈ permUpperSet σ, x (σ i)) * (∏ i ∈ permLowerEqSet σ, x (σ i)) := hsplit_σ.symm
    _ = (∏ i ∈ permLowerEqSet σ, x (σ i)) * (∏ i ∈ permUpperSet σ, x (σ i)) := mul_comm _ _

/-- Helper: 3-point cocycle exchange identity for `up u v := if v < u then ψ u v else 1` and
`lo u v := if u ≤ v then ψ v u else 1`. -/
private lemma up_mul_up_mul_lo_eq {M : Type u} [CommMonoid M] {n : ℕ}
    (ψ : Fin n → Fin n → M) (hcocycle : ∀ ⦃i j k : Fin n⦄, j ≤ k → k ≤ i → ψ k j * ψ i k = ψ i j)
    (a b c : Fin n) :
    (if b < a then ψ a b else 1) * (if c < b then ψ b c else 1) * (if a ≤ c then ψ c a else 1) =
      (if a ≤ b then ψ b a else 1) * (if b ≤ c then ψ c b else 1) *
        (if c < a then ψ a c else 1) := by
  rcases lt_or_ge b a with hba | hab <;>
    rcases lt_or_ge c b with hcb | hbc <;>
    rcases lt_or_ge c a with hca | hac
  · simp only [hba, hcb, hca, not_le.mpr hba, not_le.mpr hcb, not_le.mpr hca,
      ite_true, ite_false, one_mul, mul_one]
    rw [mul_comm (ψ a b) (ψ b c)]
    exact hcocycle (le_of_lt hcb) (le_of_lt hba)
  · exact absurd (lt_trans hcb hba) (not_lt.mpr hac)
  · simp only [hba, not_lt.mpr hbc, hca, not_le.mpr hba, hbc, not_le.mpr hca,
      ite_true, ite_false, one_mul, mul_one]
    exact (hcocycle hbc (le_of_lt hca)).symm
  · simp only [hba, not_lt.mpr hbc, not_lt.mpr hac, not_le.mpr hba, hbc, hac,
      ite_true, ite_false, one_mul, mul_one]
    exact hcocycle (le_of_lt hba) hac
  · simp only [not_lt.mpr hab, hcb, hca, hab, not_le.mpr hcb, not_le.mpr hca,
      ite_true, ite_false, one_mul, mul_one]
    rw [mul_comm (ψ b a) (ψ a c)]
    exact (hcocycle (le_of_lt hca) hab).symm
  · simp only [not_lt.mpr hab, hcb, not_lt.mpr hac, hab, not_le.mpr hcb, hac,
      ite_true, ite_false, one_mul, mul_one]
    rw [mul_comm (ψ b c) (ψ c a)]
    exact hcocycle hac (le_of_lt hcb)
  · exact absurd (lt_of_lt_of_le hca hab) (not_lt.mpr hbc)
  · simp only [not_lt.mpr hab, not_lt.mpr hbc, not_lt.mpr hac, hab, hbc, hac,
      ite_false, ite_true, one_mul, mul_one]
    exact (hcocycle hab hbc).symm

/-- Helper: any 3-index cocycle $\psi_{ij}$ ($j \le i$) in a commutative monoid satisfies the
permutation ratio balance $\prod_{i \in \mathfrak{I}_1(\sigma)} \psi_{i, \sigma(i)} =
\prod_{i \in \mathfrak{I}_2(\sigma)} \psi_{\sigma(i), i}$ for every $\sigma \in S_n$. -/
private lemma cocycle_perm_prod_eq {M : Type u} [CommMonoid M] {n : ℕ}
    (ψ : Fin n → Fin n → M) (hdiag : ∀ i : Fin n, ψ i i = 1)
    (hcocycle : ∀ ⦃i j k : Fin n⦄, j ≤ k → k ≤ i → ψ k j * ψ i k = ψ i j) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)), σ.support.card = k →
      (∏ i ∈ permUpperSet σ, ψ i (σ i)) = ∏ i ∈ permLowerEqSet σ, ψ (σ i) i := by
  let up : Fin n → Fin n → M := fun u v ↦ if v < u then ψ u v else 1
  let lo : Fin n → Fin n → M := fun u v ↦ if u ≤ v then ψ v u else 1
  have hprod_eq : ∀ τ : Equiv.Perm (Fin n),
      ((∏ i ∈ permUpperSet τ, ψ i (τ i)) = ∏ i ∈ permLowerEqSet τ, ψ (τ i) i) ↔
        ((∏ i : Fin n, up i (τ i)) = ∏ i : Fin n, lo i (τ i)) := by
    intro τ
    have h1 : (∏ i ∈ permUpperSet τ, ψ i (τ i)) = ∏ i : Fin n, up i (τ i) := by
      simp only [permUpperSet, up, ← Finset.prod_filter]
    have h2 : (∏ i ∈ permLowerEqSet τ, ψ (τ i) i) = ∏ i : Fin n, lo i (τ i) := by
      simp only [permLowerEqSet, lo, ← Finset.prod_filter]
    rw [h1, h2]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro σ hcard
    rw [hprod_eq]
    by_cases hsupp : σ.support = ∅
    · have hσ1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hsupp
      subst hσ1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [up, lo, hdiag]
    · obtain ⟨a, ha_supp⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp
      have hab_ne : σ a ≠ a := Equiv.Perm.mem_support.mp ha_supp
      let b : Fin n := σ a
      let c : Fin n := σ b
      let τ : Equiv.Perm (Fin n) := σ * Equiv.swap a b
      have hτa : τ a = c := by simp [τ, b, c]
      have hτb : τ b = b := by simp [τ, b]
      have hτ_other : ∀ x : Fin n, x ≠ a → x ≠ b → τ x = σ x := by
        intro x hxa hxb
        simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      have hτ_card : τ.support.card < k := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Equiv.Perm.mem_support] at hx ⊢
          by_cases hxa : x = a
          · subst hxa; exact hab_ne
          · by_cases hxb : x = b
            · subst hxb; exact absurd hτb hx
            · rwa [hτ_other x hxa hxb] at hx
        · have hb_mem : b ∈ σ.support := by
            rw [Equiv.Perm.mem_support]
            intro hcb
            exact hab_ne (σ.injective hcb)
          have hb_not : b ∉ τ.support := by
            rw [Equiv.Perm.mem_support, not_not]
            exact hτb
          exact hb_not (hsub hb_mem)
      have h_ih : (∏ i : Fin n, up i (τ i)) = ∏ i : Fin n, lo i (τ i) :=
        (hprod_eq τ).mp (ih τ.support.card hτ_card τ rfl)
      let S : Finset (Fin n) := (Finset.univ.erase a).erase b
      have hb_mem_erase : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ b⟩
      have hsplit : ∀ (g : Fin n → Fin n → M) (π : Equiv.Perm (Fin n)),
          (∏ i : Fin n, g i (π i)) = g a (π a) * (g b (π b) * ∏ i ∈ S, g i (π i)) := by
        intro g π
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (π i)) (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i ↦ g i (π i)) hb_mem_erase]
      have hrest_up : (∏ i ∈ S, up i (σ i)) = ∏ i ∈ S, up i (τ i) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        rw [hτ_other x hx2.1 hx1.1]
      have hrest_lo : (∏ i ∈ S, lo i (σ i)) = ∏ i ∈ S, lo i (τ i) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        rw [hτ_other x hx2.1 hx1.1]
      have hup_b_τ : up b (τ b) = 1 := by simp [up, hτb]
      have hlo_b_τ : lo b (τ b) = 1 := by simp [lo, hτb, hdiag]
      rw [hsplit up σ, hsplit lo σ]
      rw [hsplit up τ, hsplit lo τ, hτa, hup_b_τ, hlo_b_τ, one_mul, one_mul,
        ← hrest_up, ← hrest_lo] at h_ih
      change up a b * (up b c * ∏ i ∈ S, up i (σ i)) = lo a b * (lo b c * ∏ i ∈ S, lo i (σ i))
      have h3 : up a b * up b c * lo a c = lo a b * lo b c * up a c :=
        up_mul_up_mul_lo_eq ψ hcocycle a b c
      rcases lt_or_ge c a with hca | hac
      · have hlo_ac : lo a c = 1 := by simp [lo, not_le.mpr hca]
        simp only [hlo_ac, one_mul, mul_one] at h_ih h3
        calc up a b * (up b c * ∏ i ∈ S, up i (σ i))
            = (up a b * up b c) * ∏ i ∈ S, up i (σ i) := by rw [mul_assoc]
          _ = (lo a b * lo b c * up a c) * ∏ i ∈ S, up i (σ i) := by rw [h3]
          _ = lo a b * lo b c * (up a c * ∏ i ∈ S, up i (σ i)) := by rw [mul_assoc]
          _ = lo a b * (lo b c * ∏ i ∈ S, lo i (σ i)) := by rw [h_ih, mul_assoc]
      · have hup_ac : up a c = 1 := by simp [up, not_lt.mpr hac]
        simp only [hup_ac, one_mul, mul_one] at h_ih h3
        calc up a b * (up b c * ∏ i ∈ S, up i (σ i))
            = (up a b * up b c) * ∏ i ∈ S, up i (σ i) := by rw [mul_assoc]
          _ = (up a b * up b c) * (lo a c * ∏ i ∈ S, lo i (σ i)) := by rw [h_ih]
          _ = (up a b * up b c * lo a c) * ∏ i ∈ S, lo i (σ i) := by rw [← mul_assoc]
          _ = (lo a b * lo b c) * ∏ i ∈ S, lo i (σ i) := by rw [h3]
          _ = lo a b * (lo b c * ∏ i ∈ S, lo i (σ i)) := by rw [mul_assoc]

/-- **Lemma 9(b)** (``, `\eqref{Eq:8}`): Let $R$ be a commutative Bézout domain of
stable range $1.5$, $m \in R \setminus \{0\}$, and $\Phi = \mathrm{diag}(\varphi_0, \dots,
\varphi_{n-1}) \in M_n(R_m)$ with $\varphi_0 \mid \varphi_1 \mid \cdots \mid \varphi_{n-1} \ne 0$.
Then there exists a family $\psi_{ij} \in R_m$ ($j \le i$) such that $\psi_{ii} = 1$,
$\psi_{ij}$ is a generating solution of $\varphi_j x = \varphi_i$ for all $j < i$, and for every
permutation $\sigma \in S_n$,
\[
  \prod_{i \in \mathfrak{I}_1(\sigma)} \psi_{i, \sigma(i)} =
  \prod_{i \in \mathfrak{I}_2(\sigma)} \psi_{\sigma(i), i}.
\] -/
theorem lemma9_exists_generatingSolutions_perm_prod_eq {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0) {n : ℕ}
    (φ : Fin n → R ⧸ Ideal.span {m}) (hdvd : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j) :
    ∃ ψ : Fin n → Fin n → R ⧸ Ideal.span {m},
      (∀ i : Fin n, ψ i i = 1) ∧
      (∀ ⦃i j : Fin n⦄, j < i → IsGeneratingSolution (φ j) (φ i) (ψ i j)) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (∏ i ∈ permUpperSet σ, ψ i (σ i)) = ∏ i ∈ permLowerEqSet σ, ψ (σ i) i) := by
  obtain ⟨ψ, hdiag, hgen, hcocycle⟩ := exists_cocycle_generatingSolutions hm φ hdvd
  exact ⟨ψ, hdiag, hgen, fun σ ↦ cocycle_perm_prod_eq ψ hdiag hcocycle σ.support.card σ rfl⟩

end PermutationProd

/-! ### Triangular multiplier matrices and Lemmas 10–11 -/

section MultiplierMatrices

/-- Lower-triangular entrywise scaling of $H \in M_n(S)$ by a family $\alpha_{ij}$ ($j < i$):
$(i, j)$-entry is $\alpha_{ij} H_{ij}$ for $j < i$ and $H_{ij}$ for $i \le j$. -/
@[expose] def lowerScaleMatrix {n : ℕ} {S : Type u} [Mul S] (α : Fin n → Fin n → S)
    (H : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ if j < i then α i j * H i j else H i j

/-- Entry evaluation of `lowerScaleMatrix`. -/
@[simp, grind =]
theorem lowerScaleMatrix_apply {n : ℕ} {S : Type u} [Mul S] (α : Fin n → Fin n → S)
    (H : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    lowerScaleMatrix α H i j = if j < i then α i j * H i j else H i j :=
  rfl

/-- Upper-triangular entrywise scaling of $H \in M_n(S)$ by a family $\beta_{ij}$ ($j < i$):
$(i, j)$-entry is $\beta_{ji} H_{ij}$ for $i < j$ and $H_{ij}$ for $j \le i$. -/
@[expose] def upperScaleMatrix {n : ℕ} {S : Type u} [Mul S] (β : Fin n → Fin n → S)
    (H : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ if i < j then β j i * H i j else H i j

/-- Entry evaluation of `upperScaleMatrix`. -/
@[simp, grind =]
theorem upperScaleMatrix_apply {n : ℕ} {S : Type u} [Mul S] (β : Fin n → Fin n → S)
    (H : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    upperScaleMatrix β H i j = if i < j then β j i * H i j else H i j :=
  rfl

/-- **Lemma 10** (``): If $\psi_{ij} \in S$ satisfies $\psi_{ii} = 1$ and the
permutation ratio product identity `\eqref{Eq:8}` for every $\sigma \in S_n$, then
`lowerScaleMatrix ψ H` and `upperScaleMatrix ψ H` have the same determinant for every
$H \in M_n(S)$. -/
theorem lemma10_det_lowerScaleMatrix_eq_det_upperScaleMatrix {n : ℕ} {S : Type u} [CommRing S]
    (ψ : Fin n → Fin n → S) (hdiag : ∀ i : Fin n, ψ i i = 1)
    (hperm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ permUpperSet σ, ψ i (σ i)) = ∏ i ∈ permLowerEqSet σ, ψ (σ i) i)
    (H : Matrix (Fin n) (Fin n) S) :
    (lowerScaleMatrix ψ H).det = (upperScaleMatrix ψ H).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hlo_eq : permLowerEqSet σ = Finset.univ.filter (fun i : Fin n ↦ ¬ σ i < i) := by
    ext i
    simp [permLowerEqSet, not_lt]
  have hsplitH : (∏ i : Fin n, H (σ i) i) =
      (∏ i ∈ permUpperSet σ, H (σ i) i) * ∏ i ∈ permLowerEqSet σ, H (σ i) i := by
    rw [permUpperSet, hlo_eq]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i < i)
      (fun i ↦ H (σ i) i)).symm
  have hL :
      (∏ i : Fin n, lowerScaleMatrix ψ H (σ i) i) =
        (∏ i ∈ permLowerEqSet σ, ψ (σ i) i) * ∏ i : Fin n, H (σ i) i := by
    have hsplit : (∏ i : Fin n, lowerScaleMatrix ψ H (σ i) i) =
        (∏ i ∈ permUpperSet σ, lowerScaleMatrix ψ H (σ i) i) *
          ∏ i ∈ permLowerEqSet σ, lowerScaleMatrix ψ H (σ i) i := by
      rw [permUpperSet, hlo_eq]
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i < i)
        (fun i ↦ lowerScaleMatrix ψ H (σ i) i)).symm
    have h1 : (∏ i ∈ permUpperSet σ, lowerScaleMatrix ψ H (σ i) i) =
        ∏ i ∈ permUpperSet σ, H (σ i) i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : ¬ (i < σ i) := not_lt.mpr (le_of_lt (mem_permUpperSet_iff.mp hi))
      simp [lowerScaleMatrix_apply, hnot]
    have h2 : (∏ i ∈ permLowerEqSet σ, lowerScaleMatrix ψ H (σ i) i) =
        (∏ i ∈ permLowerEqSet σ, ψ (σ i) i) * ∏ i ∈ permLowerEqSet σ, H (σ i) i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hle : i ≤ σ i := mem_permLowerEqSet_iff.mp hi
      rcases eq_or_lt_of_le hle with heq | hlt
      · simp [lowerScaleMatrix_apply, ← heq, hdiag]
      · simp [lowerScaleMatrix_apply, hlt]
    rw [hsplit, h1, h2, hsplitH]
    ring
  have hU :
      (∏ i : Fin n, upperScaleMatrix ψ H (σ i) i) =
        (∏ i ∈ permUpperSet σ, ψ i (σ i)) * ∏ i : Fin n, H (σ i) i := by
    have hsplit : (∏ i : Fin n, upperScaleMatrix ψ H (σ i) i) =
        (∏ i ∈ permUpperSet σ, upperScaleMatrix ψ H (σ i) i) *
          ∏ i ∈ permLowerEqSet σ, upperScaleMatrix ψ H (σ i) i := by
      rw [permUpperSet, hlo_eq]
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i < i)
        (fun i ↦ upperScaleMatrix ψ H (σ i) i)).symm
    have h1 : (∏ i ∈ permUpperSet σ, upperScaleMatrix ψ H (σ i) i) =
        (∏ i ∈ permUpperSet σ, ψ i (σ i)) * ∏ i ∈ permUpperSet σ, H (σ i) i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hlt : σ i < i := mem_permUpperSet_iff.mp hi
      simp [upperScaleMatrix_apply, hlt]
    have h2 : (∏ i ∈ permLowerEqSet σ, upperScaleMatrix ψ H (σ i) i) =
        ∏ i ∈ permLowerEqSet σ, H (σ i) i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : ¬ (σ i < i) := not_lt.mpr (mem_permLowerEqSet_iff.mp hi)
      simp [upperScaleMatrix_apply, hnot]
    rw [hsplit, h1, h2, hsplitH]
    ring
  rw [hL, hU, hperm σ]

/-- **Lemma 11** (``): Let $\Phi = \mathrm{diag}(\varphi_0, \dots, \varphi_{n-1})
\in M_n(S)$ over a commutative ring $S$. If $\alpha_{ij}, \beta_{ij} \in S$ satisfy
$\varphi_i = \varphi_j \alpha_{ij}$ and $\varphi_i = \varphi_j \beta_{ij}$ for all $j < i$,
then `lowerScaleMatrix α H * diagonal φ = diagonal φ * upperScaleMatrix β H` for every
$H \in M_n(S)$. -/
theorem lemma11_lowerScaleMatrix_mul_diagonal_eq {n : ℕ} {S : Type u} [CommRing S]
    (φ : Fin n → S) (α β : Fin n → Fin n → S)
    (hα : ∀ ⦃i j : Fin n⦄, j < i → φ i = φ j * α i j)
    (hβ : ∀ ⦃i j : Fin n⦄, j < i → φ i = φ j * β i j)
    (H : Matrix (Fin n) (Fin n) S) :
    lowerScaleMatrix α H * Matrix.diagonal φ = Matrix.diagonal φ * upperScaleMatrix β H := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, lowerScaleMatrix_apply, upperScaleMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ (j < i) := not_lt.mpr (le_of_lt hij)
    simp only [hnot, hij, ite_false, ite_true]
    rw [hβ hij]
    ring
  · simp [mul_comm]
  · have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hji)
    simp only [hji, hnot, ite_true, ite_false]
    rw [hα hji]
    ring

end MultiplierMatrices

/-! ### Theorem B and concrete non-vacuity witnesses -/

section TheoremB

/-- **Theorem B** (``, general generating-solution form): Let $R$ be a commutative
Bézout domain with $1 \ne 0$ of stable range $1.5$, let $m \in R \setminus \{0\}$, $R_m = R / m R$,
and $\Phi = \mathrm{diag}(\varphi_0, \dots, \varphi_{n-1}) \in M_n(R_m)$ with
$\varphi_0 \mid \varphi_1 \mid \cdots \mid \varphi_{n-1}$. For any choice of generating solutions
$\psi_{ij} \in R_m$ ($j < i$) of $\varphi_j x = \varphi_i$, an invertible matrix
$H \in \mathrm{GL}_n(R_m)$ belongs to the Zelisko group $\mathbf{G}_\Phi$ if and only if
$\psi_{ij} \mid H_{ij}$ for all $j < i$. (The paper states the non-degeneracy hypotheses
$m \notin U(R)$, $n \ge 2$, and $\varphi_{n-1} \ne 0$; the theorem holds in this strictly stronger
generality without them.) -/
theorem theoremB_mem_zeliskoGroup_iff_generatingSolution {R : Type u} [CommRing R]
    [IsDomain R] [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm0 : m ≠ 0)
    {n : ℕ} (φ : Fin n → R ⧸ Ideal.span {m})
    (hdvd : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j)
    (ψ : Fin n → Fin n → R ⧸ Ideal.span {m})
    (hψ : ∀ ⦃i j : Fin n⦄, j < i → IsGeneratingSolution (φ j) (φ i) (ψ i j))
    (H : GL (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal φ) ↔
      ∀ ⦃i j : Fin n⦄, j < i → ∃ h : R ⧸ Ideal.span {m},
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j = ψ i j * h := by
  let q := Ideal.Quotient.mk (Ideal.span {m})
  rw [Matrix.mem_zeliskoGroup_iff]
  constructor
  · rintro ⟨S, hS⟩ i j hji
    have hent : (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j * φ j =
        φ i * (S : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j := by
      have hij := congrFun (congrFun hS i) j
      simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using hij
    have hφi_eq : φ i = φ j * ψ i j := (hψ hji).eq.symm
    have hann_mem : (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j -
        ψ i j * (S : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j ∈
          (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} := by
      rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, sub_mul, hent, hφi_eq]
      ring
    obtain ⟨aᵢ, haᵢ⟩ := Ideal.Quotient.mk_surjective (φ i)
    obtain ⟨aⱼ, haⱼ⟩ := Ideal.Quotient.mk_surjective (φ j)
    obtain ⟨gᵢ, αᵢ, hspanᵢ, hmᵢ, _⟩ := Ring.exists_annihilator_quotient_span_eq hm0 aᵢ
    obtain ⟨gⱼ, αⱼ, hspanⱼ, hmⱼ, hannⱼ⟩ := Ring.exists_annihilator_quotient_span_eq hm0 aⱼ
    rw [← haⱼ, hannⱼ, Ideal.mem_span_singleton] at hann_mem
    obtain ⟨l, hl⟩ := hann_mem
    have hψ_dvd_αⱼ : ψ i j ∣ q αⱼ := by
      have hj_dvd_i : q aⱼ ∣ q aᵢ := by
        rw [haᵢ, haⱼ]
        exact hdvd (le_of_lt hji)
      obtain ⟨hα_dvd, hassoc_dual⟩ :=
        exists_generatingSolution_annihilator_dual hm0 hj_dvd_i hspanᵢ hmᵢ hspanⱼ hmⱼ
      obtain ⟨s_α, hs_α⟩ :=
        Ring.exists_isGeneratingSolution_quotient_span hm0 (q αᵢ) (q αⱼ)
          (let ⟨c, hc⟩ := hα_dvd; ⟨c, hc.symm⟩)
      have hψ_gen_q : IsGeneratingSolution (q aⱼ) (q aᵢ) (ψ i j) := by
        rw [haᵢ, haⱼ]
        exact hψ hji
      obtain ⟨e_dual, he_dual⟩ := hassoc_dual hψ_gen_q hs_α
      have hαⱼ_eq : q αⱼ = ψ i j * (q αᵢ * (e_dual : R ⧸ Ideal.span {m})) := by
        calc q αⱼ = q αᵢ * s_α := hs_α.eq.symm
          _ = q αᵢ * (ψ i j * (e_dual : R ⧸ Ideal.span {m})) := by rw [he_dual]
          _ = ψ i j * (q αᵢ * (e_dual : R ⧸ Ideal.span {m})) := by ring
      exact ⟨q αᵢ * (e_dual : R ⧸ Ideal.span {m}), hαⱼ_eq⟩
    obtain ⟨k, hk⟩ := hψ_dvd_αⱼ
    refine ⟨(S : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j + k * l, ?_⟩
    have hdiff_eq : (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j -
        ψ i j * (S : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j =
        ψ i j * (k * l) := by
      rw [hl, hk]
      ring
    linear_combination hdiff_eq
  · intro hdvd_H
    obtain ⟨ψ₀, hdiag₀, hgen₀, hperm₀⟩ :=
      lemma9_exists_generatingSolutions_perm_prod_eq hm0 φ hdvd
    have hassoc : ∀ ⦃i j : Fin n⦄ (hji : j < i),
        ∃ e : (R ⧸ Ideal.span {m})ˣ, ψ i j = ψ₀ i j * (e : R ⧸ Ideal.span {m}) := by
      intro i j hji
      obtain ⟨e, he⟩ := Ring.associated_of_isGeneratingSolution_quotient_span hm0
        (hgen₀ hji) (hψ hji)
      exact ⟨e, he.symm⟩
    let e : Fin n → Fin n → (R ⧸ Ideal.span {m})ˣ := fun i j ↦
      if hji : j < i then Classical.choose (hassoc hji) else 1
    have he_spec : ∀ ⦃i j : Fin n⦄ (hji : j < i),
        ψ i j = ψ₀ i j * (e i j : R ⧸ Ideal.span {m}) := by
      intro i j hji
      simp only [e, hji, ↓reduceDIte]
      exact Classical.choose_spec (hassoc hji)
    let h_coeff : Fin n → Fin n → R ⧸ Ideal.span {m} := fun i j ↦
      if hji : j < i then Classical.choose (hdvd_H hji)
      else (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j
    have hh_spec : ∀ ⦃i j : Fin n⦄ (hji : j < i),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j = ψ i j * h_coeff i j := by
      intro i j hji
      simp only [h_coeff, hji, ↓reduceDIte]
      exact Classical.choose_spec (hdvd_H hji)
    let H' : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}) := Matrix.of fun i j ↦
      if j < i then (e i j : R ⧸ Ideal.span {m}) * h_coeff i j
      else (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j
    have hH_eq_lower :
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) = lowerScaleMatrix ψ₀ H' := by
      ext i j
      rw [lowerScaleMatrix_apply]
      by_cases hji : j < i
      · simp only [hji, ite_true, H', Matrix.of_apply]
        rw [hh_spec hji, he_spec hji]
        ring
      · simp [hji, H']
    let H₁M : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}) := upperScaleMatrix ψ₀ H'
    have hdet_eq : H₁M.det = (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})).det := by
      rw [hH_eq_lower]
      exact (lemma10_det_lowerScaleMatrix_eq_det_upperScaleMatrix ψ₀ hdiag₀ hperm₀ H').symm
    have hH₁_unit : IsUnit H₁M.det := by
      rw [hdet_eq]
      exact H.det.isUnit
    let H₁ : GL (Fin n) (R ⧸ Ideal.span {m}) := Matrix.GeneralLinearGroup.mk'' H₁M hH₁_unit
    refine ⟨H₁, ?_⟩
    rw [hH_eq_lower]
    exact lemma11_lowerScaleMatrix_mul_diagonal_eq φ ψ₀ ψ₀
      (fun i j hji ↦ (hgen₀ hji).eq.symm) (fun i j hji ↦ (hgen₀ hji).eq.symm) H'

/-- **Theorem B** (``, minimal generating-solution form): Under a fixed
well-ordering on $R_m = R / m R$ ($m \in R \setminus \{0\}$) over a commutative Bézout domain $R$
with $1 \ne 0$ of stable range $1.5$, for $\Phi = \mathrm{diag}(\varphi_0, \dots, \varphi_{n-1})
\in M_n(R_m)$ with $\varphi_0 \mid \varphi_1 \mid \cdots \mid \varphi_{n-1}$, an invertible
matrix $H \in \mathrm{GL}_n(R_m)$ lies in $\mathbf{G}_\Phi$ if and only if for all $j < i$,
$H_{ij} = \widetilde{\frac{\varphi_i}{\varphi_j}} \cdot h_{ij}$ for some $h_{ij} \in R_m$. (The
paper states the non-degeneracy hypotheses $m \notin U(R)$, $n \ge 2$, and $\varphi_{n-1} \ne 0$;
the theorem holds in this strictly stronger generality without them.) -/
theorem theoremB_mem_zeliskoGroup_iff_minGeneratingSolution {R : Type u} [CommRing R]
    [IsDomain R] [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm0 : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {n : ℕ} (φ : Fin n → R ⧸ Ideal.span {m})
    (hdvd : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j)
    (H : GL (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal φ) ↔
      ∀ ⦃i j : Fin n⦄ (hji : j < i), ∃ h : R ⧸ Ideal.span {m},
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j =
          minGeneratingSolution hm0 (φ i) (φ j)
            (let ⟨c, hc⟩ := hdvd (le_of_lt hji); ⟨c, hc.symm⟩) * h := by
  rw [theoremB_mem_zeliskoGroup_iff_generatingSolution hm0 φ hdvd
    (fun i j ↦ if hji : j < i then
      minGeneratingSolution hm0 (φ i) (φ j) (let ⟨c, hc⟩ := hdvd (le_of_lt hji); ⟨c, hc.symm⟩)
      else 0)
    (fun i j hji ↦ by
      simp only [hji, ↓reduceDIte]
      exact minGeneratingSolution_isGeneratingSolution hm0 (φ i) (φ j)
        (let ⟨c, hc⟩ := hdvd (le_of_lt hji); ⟨c, hc.symm⟩)) H]
  refine ⟨fun h i j hji ↦ ?_, fun h i j hji ↦ ?_⟩
  · have := h hji
    simpa only [hji, ↓reduceDIte] using this
  · simpa only [hji, ↓reduceDIte] using h hji

/-- **Theorem B** (``, literal matrix form `\eqref{Eq:2}`): An invertible matrix
$H \in \mathrm{GL}_n(R_m)$ belongs to $\mathbf{G}_\Phi$ if and only if $H$ has the lower
triangular entrywise scaled structure `lowerScaleMatrix ψ M` for some $M \in M_n(R_m)$ where
$\psi_{ij} = \widetilde{\frac{\varphi_i}{\varphi_j}}$ for $j < i$. (The paper states the
non-degeneracy hypotheses $m \notin U(R)$, $n \ge 2$, and $\varphi_{n-1} \ne 0$; the theorem holds
in this strictly stronger generality without them.) -/
theorem theoremB_mem_zeliskoGroup_iff_exists_lowerScaleMatrix {R : Type u} [CommRing R]
    [IsDomain R] [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm0 : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {n : ℕ} (φ : Fin n → R ⧸ Ideal.span {m})
    (hdvd : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j) (H : GL (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal φ) ↔
      ∃ M : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) =
          lowerScaleMatrix
            (fun i j ↦ if hji : j < i then
              minGeneratingSolution hm0 (φ i) (φ j)
                (let ⟨c, hc⟩ := hdvd (le_of_lt hji); ⟨c, hc.symm⟩)
            else 0) M := by
  rw [theoremB_mem_zeliskoGroup_iff_minGeneratingSolution hm0 φ hdvd H]
  constructor
  · intro h
    let M : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}) := Matrix.of fun i j ↦
      if hji : j < i then Classical.choose (h hji)
      else (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j
    refine ⟨M, ?_⟩
    ext i j
    rw [lowerScaleMatrix_apply]
    by_cases hji : j < i
    · simp only [hji, ite_true, ↓reduceDIte, M, Matrix.of_apply]
      exact Classical.choose_spec (h hji)
    · simp [hji, M]
  · rintro ⟨M, hM⟩ i j hji
    refine ⟨M i j, ?_⟩
    have hij := congrFun (congrFun hM i) j
    simpa only [lowerScaleMatrix_apply, hji, ite_true, ↓reduceDIte] using hij

/-- Intended-domain non-vacuity and sharpness witness for Theorems A and B: over $R = \mathbb{Z}$,
$m = 36 \notin U(\mathbb{Z}) \cup \{0\}$, $n = 2$, and $\Phi = \mathrm{diag}(\overline{4},
\overline{24}) \in M_2(\mathbb{Z}/36\mathbb{Z})$ ($\overline{4} \mid \overline{24} \ne
\overline{0}$), the matrix $H = \bigl(\begin{smallmatrix} \overline{1} & \overline{1} \\
\overline{15} & \overline{16} \end{smallmatrix}\bigr) \in \mathrm{GL}_2(\mathbb{Z}/36\mathbb{Z})$
lies in $\mathbf{G}_\Phi$ (since $\overline{15}$ is a generating solution of
$\overline{4}\overline{x} = \overline{24}$), whereas the unitriangular matrix
$H' = \bigl(\begin{smallmatrix} \overline{1} & \overline{0} \\ \overline{1} & \overline{1}
\end{smallmatrix}\bigr) \in \mathrm{GL}_2(\mathbb{Z}/36\mathbb{Z})$ does not lie in
$\mathbf{G}_\Phi$ (since $\overline{15} \nmid \overline{1}$ in $\mathbb{Z}/36\mathbb{Z}$). -/
theorem theoremAB_zmod36_nonvacuity_witness :
    let Φ : Matrix (Fin 2) (Fin 2) (ZMod 36) := Matrix.diagonal ![4, 24]
    let H_in_M : Matrix (Fin 2) (Fin 2) (ZMod 36) := Matrix.of ![![1, 1], ![15, 16]]
    let H_out_M : Matrix (Fin 2) (Fin 2) (ZMod 36) := Matrix.of ![![1, 0], ![1, 1]]
    ((4 : ZMod 36) ∣ 24 ∧ (24 : ZMod 36) ≠ 0) ∧
      IsGeneratingSolution (4 : ZMod 36) 24 15 ∧
      IsUnit H_in_M.det ∧
      IsUnit H_out_M.det ∧
      Matrix.GeneralLinearGroup.mk'' H_in_M (by decide) ∈ zeliskoGroup Φ ∧
      Matrix.GeneralLinearGroup.mk'' H_out_M (by decide) ∉ zeliskoGroup Φ := by
  intro Φ H_in_M H_out_M
  have h4_24 : (4 : ZMod 36) ∣ 24 := ⟨6, rfl⟩
  have h24_ne : (24 : ZMod 36) ≠ 0 := by decide
  have hgen15 : IsGeneratingSolution (4 : ZMod 36) 24 15 := by
    simp only [isGeneratingSolution_iff]
    refine ⟨rfl, fun x hx ↦ ?_⟩
    refine ⟨29 * (x.val / 3 : ℕ), ?_⟩
    fin_cases x <;> first | exact absurd hx (by decide) | rfl
  have hdet_in : IsUnit H_in_M.det := by decide
  have hdet_out : IsUnit H_out_M.det := by decide
  refine ⟨⟨h4_24, h24_ne⟩, hgen15, hdet_in, hdet_out, ?_, ?_⟩
  · rw [Matrix.mem_zeliskoGroup_iff]
    refine ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![1, 15], ![1, 16]]) (by decide), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [Matrix.mem_zeliskoGroup_iff]
    rintro ⟨S, hS⟩
    have h10 := congrFun (congrFun hS 1) 0
    simp only [H_out_M, Φ, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10
    have hno : ∀ x : ZMod 36, (1 : ZMod 36) * 4 ≠ 24 * x := by decide
    exact hno (S 1 0) h10

/-- Joint intended-domain non-vacuity and sharpness witness on the exact cyclic quotient carrier
$R_m = \mathbb{Z} / (36)$: verifies simultaneously all standing hypotheses of Theorems A and B
($m = 36 \notin U(\mathbb{Z}) \cup \{0\}$, `IsDomain ℤ`, `IsBezout ℤ`, `HasStableRangeOneHalf ℤ`,
$\overline{4} \mid \overline{24} \ne \overline{0}$, and a well-ordering on
$\mathbb{Z} / (36)$), together with a generating solution of $\overline{4} x = \overline{24}$ and
invertible matrices $H_{\mathrm{in}} \in \mathbf{G}_\Phi$ and
$H_{\mathrm{out}} \notin \mathbf{G}_\Phi$ in $\mathrm{GL}_2(\mathbb{Z} / (36))$. -/
theorem theoremAB_intQuot36_joint_witness :
    let q : ℤ →+* (ℤ ⧸ Ideal.span {(36 : ℤ)}) := Ideal.Quotient.mk (Ideal.span {(36 : ℤ)})
    let φ : Fin 2 → ℤ ⧸ Ideal.span {(36 : ℤ)} := ![q 4, q 24]
    ((36 : ℤ) ≠ 0 ∧ ¬ IsUnit (36 : ℤ)) ∧
      (IsDomain ℤ ∧ IsBezout ℤ ∧ HasStableRangeOneHalf ℤ) ∧
      ((∀ ⦃i j : Fin 2⦄, i ≤ j → φ i ∣ φ j) ∧ φ 1 ≠ 0) ∧
      (∃ (lo : LinearOrder (ℤ ⧸ Ideal.span {(36 : ℤ)}))
        (_ : @WellFoundedLT (ℤ ⧸ Ideal.span {(36 : ℤ)}) lo.toLT),
        (∃ s, IsGeneratingSolution (φ 0) (φ 1) s) ∧
          (∃ H_in H_out : GL (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)}),
            H_in ∈ zeliskoGroup (Matrix.diagonal φ) ∧
            H_out ∉ zeliskoGroup (Matrix.diagonal φ))) := by
  intro q φ
  let e : (ℤ ⧸ Ideal.span {(36 : ℤ)}) ≃+* ZMod 36 := Int.quotientSpanNatEquivZMod 36
  have h4_dvd_24 : φ 0 ∣ φ 1 := by
    refine ⟨q 6, ?_⟩
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_mul]
    norm_num
  have hdvd : ∀ ⦃i j : Fin 2⦄, i ≤ j → φ i ∣ φ j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · exact h4_dvd_24
    · exact absurd hij (by decide)
    · exact dvd_rfl
  have hφ1_ne : φ 1 ≠ 0 := by
    intro h0
    have h0' : e (φ 1) = 0 := by rw [h0, map_zero]
    have hval : e (φ 1) = (24 : ZMod 36) := map_ofNat e 24
    rw [hval] at h0'
    exact absurd h0' (by decide)
  have hnot_unit36 : ¬ IsUnit (36 : ℤ) := by
    rw [Int.isUnit_iff]
    decide
  have _ : Finite (ℤ ⧸ Ideal.span {(36 : ℤ)}) := Finite.of_equiv (ZMod 36) e.symm.toEquiv
  let lo : LinearOrder (ℤ ⧸ Ideal.span {(36 : ℤ)}) :=
    LinearOrder.lift' (fun x ↦ (e x).val) ((ZMod.val_injective 36).comp e.injective)
  have wf : @WellFoundedLT (ℤ ⧸ Ideal.span {(36 : ℤ)}) lo.toLT := inferInstance
  let em : Matrix (Fin 2) (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)}) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod 36) := RingEquiv.mapMatrix e
  have hem_diag : em (Matrix.diagonal φ) = Matrix.diagonal ![4, 24] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [em, RingEquiv.mapMatrix_apply, φ, map_ofNat e 4, map_ofNat e 24]
  let H_in_z : GL (Fin 2) (ZMod 36) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![1, 1], ![15, 16]]) (by decide)
  let H_out_z : GL (Fin 2) (ZMod 36) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![1, 0], ![1, 1]]) (by decide)
  let H_in : GL (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)}) := Units.map em.symm.toMonoidHom H_in_z
  let H_out : GL (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)}) := Units.map em.symm.toMonoidHom H_out_z
  refine ⟨⟨by decide, hnot_unit36⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨hdvd, hφ1_ne⟩, lo, wf, ?_, H_in, H_out, ?_, ?_⟩
  · exact theoremA_exists_generatingSolution (by decide : (36 : ℤ) ≠ 0) (φ 0) (φ 1)
      ⟨q 6, (mul_comm _ _).trans (by
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_mul]
        norm_num)⟩
  · rw [Matrix.mem_zeliskoGroup_iff]
    obtain ⟨S_z, hS_z⟩ := Matrix.mem_zeliskoGroup_iff.mp
      theoremAB_zmod36_nonvacuity_witness.2.2.2.2.1
    refine ⟨Units.map em.symm.toMonoidHom S_z, ?_⟩
    apply em.injective
    have hem_Hin : em (H_in : Matrix (Fin 2) (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)})) =
        (H_in_z : Matrix (Fin 2) (Fin 2) (ZMod 36)) := em.apply_symm_apply _
    have hem_Sz : em ((Units.map em.symm.toMonoidHom S_z :
        GL (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)})) :
        Matrix (Fin 2) (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)})) =
        (S_z : Matrix (Fin 2) (Fin 2) (ZMod 36)) := em.apply_symm_apply _
    rw [map_mul, map_mul, hem_diag, hem_Hin, hem_Sz]
    exact hS_z
  · rw [Matrix.mem_zeliskoGroup_iff]
    rintro ⟨S_out, hS_out⟩
    apply theoremAB_zmod36_nonvacuity_witness.2.2.2.2.2
    rw [Matrix.mem_zeliskoGroup_iff]
    refine ⟨Units.map em.toMonoidHom S_out, ?_⟩
    have hem_Hout : em (H_out : Matrix (Fin 2) (Fin 2) (ℤ ⧸ Ideal.span {(36 : ℤ)})) =
        (H_out_z : Matrix (Fin 2) (Fin 2) (ZMod 36)) := em.apply_symm_apply _
    have hmap := congrArg em hS_out
    rw [map_mul, map_mul, hem_diag, hem_Hout] at hmap
    exact hmap

end TheoremB

end Papers.arxiv_2104_11439
