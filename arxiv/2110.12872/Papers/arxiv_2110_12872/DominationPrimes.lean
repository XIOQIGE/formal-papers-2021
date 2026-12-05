module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.MaximalCriterion

/-!
# Henriksen Domination Order and Prime Ideals $P_\Omega$ in $\mathfrak{A}$

This module formalizes Henriksen's domination order on a maximal ideal $M$ of $\mathfrak{A}$
(`Papers.arxiv_2110_12872.IntValuedEntire`) and the associated family of prime ideals
$P_\Omega$, corresponding to the Henriksen domination definitions (`main.tex:321-325`),
Remark 3.13 (``, `main.tex:326-329`), Lemma 3.14 (``, `main.tex:330-332`),
Lemma 3.15 (``, `main.tex:338-340`), and Theorem 3.16 (``, `main.tex:351-355`)
of Béchir Amri, *On the structure of the ring of integer-valued entire functions*
(`arXiv:2110.12872`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.domLE`, `IntValuedEntire.domLL`, `IntValuedEntire.domLE_def`,
  `IntValuedEntire.domLL_def`
* `IntValuedEntire.domLE_iff_exists_supOrderIrred_eq_one`
* `IntValuedEntire.domLE_total`
* `IntValuedEntire.domLE_of_mul_domLE_pow_two_mul`
* `IntValuedEntire.domLE_trans`, `IntValuedEntire.domLE_pow_left`,
  `IntValuedEntire.domLL_of_domLE_of_domLL`
* `IntValuedEntire.domPrimeSingleIdeal`, `IntValuedEntire.mem_domPrimeSingleIdeal_iff`,
  `IntValuedEntire.domPrimeSingleIdeal_le`, `IntValuedEntire.domPrimeSingleIdeal_antitone`,
  `IntValuedEntire.isPrime_domPrimeSingleIdeal`
* `IntValuedEntire.domPrimeIdeal`, `IntValuedEntire.mem_domPrimeIdeal_iff`,
  `IntValuedEntire.domPrimeIdeal_le`, `IntValuedEntire.domPrimeIdeal_singleton`,
  `IntValuedEntire.isPrime_domPrimeIdeal`

## Source correspondence

Corresponds to Section 3 (`main.tex:321-382`) of `arXiv:2110.12872`:
* Domination order (`main.tex:321-325`): `IntValuedEntire.domLE`, `IntValuedEntire.domLL`.
* Remark 3.13 (``, `main.tex:326-329`):
  `IntValuedEntire.domLE_iff_exists_supOrderIrred_eq_one`.
* Lemma 3.14 (``, `main.tex:330-332`): `IntValuedEntire.domLE_total`.
* Lemma 3.15 (``, `main.tex:338-340`): `IntValuedEntire.domLE_of_mul_domLE_pow_two_mul`.
* Theorem 3.16 (``, `main.tex:351-355`): `IntValuedEntire.domPrimeSingleIdeal`,
  `IntValuedEntire.isPrime_domPrimeSingleIdeal`, `IntValuedEntire.domPrimeIdeal`,
  `IntValuedEntire.isPrime_domPrimeIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section HenriksenOrderAndPrimeIdeals

/-- Henriksen domination preorder relative to a maximal ideal $M$: `domLE M g f` means
$f \ge g$ (i.e. $g, f \in M$ and there exists $e \in M$ with $\Pi(e) \subseteq \Pi(f) \cap \Pi(g)$
and $o(\delta, g) \le o(\delta, f)$ for all $\delta \in \Pi(e)$). -/
def domLE (M : Ideal IntValuedEntire) (g f : IntValuedEntire) : Prop :=
  g ∈ M ∧ f ∈ M ∧ ∃ e ∈ M,
    irredDivisors e ⊆ irredDivisors f ∩ irredDivisors g ∧
    ∀ δ ∈ irredDivisors e, orderIrred δ g ≤ orderIrred δ f

/-- Strong domination `domLL M g f` ($f \gg g$): $f \ge g^N$ for every positive integer $N$. -/
def domLL (M : Ideal IntValuedEntire) (g f : IntValuedEntire) : Prop :=
  ∀ N : ℕ, 0 < N → domLE M (g ^ N) f

/-- Definitional unfolding of `IntValuedEntire.domLE`. -/
theorem domLE_def (M : Ideal IntValuedEntire) (g f : IntValuedEntire) :
    domLE M g f ↔ g ∈ M ∧ f ∈ M ∧ ∃ e ∈ M,
      irredDivisors e ⊆ irredDivisors f ∩ irredDivisors g ∧
      ∀ δ ∈ irredDivisors e, orderIrred δ g ≤ orderIrred δ f := by
  rfl

/-- Definitional unfolding of `IntValuedEntire.domLL`. -/
theorem domLL_def (M : Ideal IntValuedEntire) (g f : IntValuedEntire) :
    domLL M g f ↔ ∀ N : ℕ, 0 < N → domLE M (g ^ N) f := by
  rfl

/-- **Remark 3.13** (``, `main.tex:326-329`, `arXiv:2110.12872`): in the definition of
`domLE M g f` ($f \ge g$), the witness $e \in M$ may always be chosen with $m(e) = 1$. -/
theorem domLE_iff_exists_supOrderIrred_eq_one {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g f : IntValuedEntire} :
    domLE M g f ↔ g ∈ M ∧ f ∈ M ∧ ∃ e ∈ M, supOrderIrred e = 1 ∧
      irredDivisors e ⊆ irredDivisors f ∩ irredDivisors g ∧
      ∀ δ ∈ irredDivisors e, orderIrred δ g ≤ orderIrred δ f := by
  constructor
  · intro h
    rw [domLE_def] at h
    rcases h with ⟨hgM, hfM, e, heM, hsub, hord⟩
    obtain ⟨d, hdM, hmd, _, hd_dvd⟩ :=
      exists_common_divisor_with_supOrderIrred_of_isMaximal hM (fun _ : Fin 1 ↦ e) (fun _ ↦ heM)
    have hd_sub : irredDivisors d ⊆ irredDivisors e := by
      intro δ hδ
      rw [mem_irredDivisors_iff] at hδ ⊢
      exact ⟨hδ.1, dvd_trans hδ.2 (hd_dvd 0)⟩
    exact ⟨hgM, hfM, d, hdM, hmd, hd_sub.trans hsub, fun δ hδ ↦ hord δ (hd_sub hδ)⟩
  · rintro ⟨hgM, hfM, e, heM, _, hsub, hord⟩
    rw [domLE_def]
    exact ⟨hgM, hfM, e, heM, hsub, hord⟩

/-- **Lemma 3.14** (``, `main.tex:330-332`, `arXiv:2110.12872`): for any $f, g \in M$,
$f \ge g$ or $g \ge f$. -/
theorem domLE_total {M : Ideal IntValuedEntire} (hM : M.IsMaximal) {f g : IntValuedEntire}
    (hf : f ∈ M) (hg : g ∈ M) : domLE M g f ∨ domLE M f g := by
  obtain ⟨d, hdM, hmd, _, hd_dvd⟩ :=
    exists_common_divisor_with_supOrderIrred_of_isMaximal hM ![f, g]
      (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
  have hd_sub : irredDivisors d ⊆ irredDivisors f ∩ irredDivisors g := by
    intro δ hδ
    rw [mem_irredDivisors_iff] at hδ
    exact ⟨mem_irredDivisors_iff.mpr ⟨hδ.1, dvd_trans hδ.2 (hd_dvd 0)⟩,
      mem_irredDivisors_iff.mpr ⟨hδ.1, dvd_trans hδ.2 (hd_dvd 1)⟩⟩
  let P : IntValuedEntire → Prop := fun δ ↦ orderIrred δ g ≤ orderIrred δ f
  have hP_assoc : ∀ {δ₁ δ₂ : IntValuedEntire}, Associated δ₁ δ₂ → (P δ₁ ↔ P δ₂) :=
    fun hass ↦ by
      dsimp only [P]
      rw [orderIrred_eq_of_associated hass g, orderIrred_eq_of_associated hass f]
  obtain ⟨v, w, hdvw, hv_eq, hw_eq⟩ :=
    exists_split_irredDivisors_of_supOrderIrred_eq_one hmd P hP_assoc
  by_cases hvM : v ∈ M
  · left
    rw [domLE_def]
    refine ⟨hg, hf, v, hvM, fun δ hδv ↦ ?_, fun δ hδv ↦ ?_⟩
    · have hmem : δ ∈ {δ ∈ irredDivisors d | P δ} := hv_eq ▸ hδv
      exact hd_sub hmem.1
    · have hmem : δ ∈ {δ ∈ irredDivisors d | P δ} := hv_eq ▸ hδv
      exact hmem.2
  · right
    have hwM : w ∈ M := (hM.isPrime.mem_or_mem (hdvw ▸ hdM)).resolve_left hvM
    rw [domLE_def]
    refine ⟨hf, hg, w, hwM, fun δ hδw ↦ ?_, fun δ hδw ↦ ?_⟩
    · have hmem : δ ∈ {δ ∈ irredDivisors d | ¬ P δ} := hw_eq ▸ hδw
      exact (hd_sub hmem.1).symm
    · have hmem : δ ∈ {δ ∈ irredDivisors d | ¬ P δ} := hw_eq ▸ hδw
      exact (not_le.mp hmem.2).le

private lemma enat_le_of_lt_add_le {a b c : ℕ∞} (hbc : b < c) (hle : c + c ≤ b + a) : c ≤ a := by
  cases b with
  | top => simp at hbc
  | coe b₀ =>
    cases c with
    | top =>
      cases a with
      | top => exact le_top
      | coe a₀ =>
        exfalso
        rw [top_add, ← Nat.cast_add] at hle
        exact not_le_of_gt (ENat.natCast_lt_top (b₀ + a₀)) hle
    | coe c₀ =>
      cases a with
      | top => exact le_top
      | coe a₀ =>
        have hbc' : b₀ < c₀ := by exact_mod_cast hbc
        have hle' : c₀ + c₀ ≤ b₀ + a₀ := by exact_mod_cast hle
        exact_mod_cast (by omega : c₀ ≤ a₀)

/-- **Lemma 3.15** (``, `main.tex:338-340`, `arXiv:2110.12872`): if $f_1, f_2, g \in M$
and $f_1 f_2 \ge g^{2N}$ for some $N > 0$, then $f_1 \ge g^N$ or $f_2 \ge g^N$. -/
theorem domLE_of_mul_domLE_pow_two_mul {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {f₁ f₂ g : IntValuedEntire} (hf₁ : f₁ ∈ M) (hf₂ : f₂ ∈ M) (hg : g ∈ M) {N : ℕ} (hN : 0 < N)
    (hle : domLE M (g ^ (2 * N)) (f₁ * f₂)) : domLE M (g ^ N) f₁ ∨ domLE M (g ^ N) f₂ := by
  rw [domLE_iff_exists_supOrderIrred_eq_one hM] at hle
  obtain ⟨_, _, e, heM, hme, hsub, hord⟩ := hle
  let P : IntValuedEntire → Prop := fun δ ↦ orderIrred δ (g ^ N) ≤ orderIrred δ f₁
  have hP_assoc : ∀ {δ₁ δ₂ : IntValuedEntire}, Associated δ₁ δ₂ → (P δ₁ ↔ P δ₂) :=
    fun hass ↦ by
      dsimp only [P]
      rw [orderIrred_eq_of_associated hass (g ^ N), orderIrred_eq_of_associated hass f₁]
  obtain ⟨d, q, hedq, hd_eq, hq_eq⟩ :=
    exists_split_irredDivisors_of_supOrderIrred_eq_one hme P hP_assoc
  have hgN_M : g ^ N ∈ M := Ideal.pow_mem_of_mem M hg N hN
  by_cases hdM : d ∈ M
  · left
    rw [domLE_def]
    refine ⟨hgN_M, hf₁, d, hdM, fun δ hδd ↦ ?_, fun δ hδd ↦ ?_⟩
    · have hδd_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδd).1
      have hmem : δ ∈ {δ ∈ irredDivisors e | P δ} := hd_eq ▸ hδd
      have hδe := hsub hmem.1
      have hδg2N : δ ∣ g ^ (2 * N) := (mem_irredDivisors_iff.mp hδe.2).2
      have hδgN : δ ∈ irredDivisors (g ^ N) := mem_irredDivisors_iff.mpr ⟨hδd_irr,
        (prime_iff_irreducible.mpr hδd_irr).dvd_of_dvd_pow (by rw [← pow_mul']; exact hδg2N)⟩
      have h1_le : 1 ≤ orderIrred δ (g ^ N) :=
        one_le_orderIrred_iff.mpr (mem_irredDivisors_iff.mp hδgN).2
      exact ⟨mem_irredDivisors_iff.mpr
        ⟨hδd_irr, one_le_orderIrred_iff.mp (h1_le.trans hmem.2)⟩, hδgN⟩
    · have hmem : δ ∈ {δ ∈ irredDivisors e | P δ} := hd_eq ▸ hδd
      exact hmem.2
  · right
    have hqM : q ∈ M := (hM.isPrime.mem_or_mem (hedq ▸ heM)).resolve_left hdM
    have hord_q : ∀ δ ∈ irredDivisors q, orderIrred δ (g ^ N) ≤ orderIrred δ f₂ := by
      intro δ hδq
      have hδq_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδq).1
      have hmem : δ ∈ {δ ∈ irredDivisors e | ¬ P δ} := hq_eq ▸ hδq
      have hlt : orderIrred δ f₁ < orderIrred δ (g ^ N) := not_le.mp hmem.2
      have hmul_ord := hord δ hmem.1
      rw [orderIrred_mul hδq_irr, pow_mul', orderIrred_pow hδq_irr (g ^ N) 2,
        Nat.cast_two, two_mul] at hmul_ord
      exact enat_le_of_lt_add_le hlt hmul_ord
    rw [domLE_def]
    refine ⟨hgN_M, hf₂, q, hqM, fun δ hδq ↦ ?_, hord_q⟩
    have hδq_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδq).1
    have hmem : δ ∈ {δ ∈ irredDivisors e | ¬ P δ} := hq_eq ▸ hδq
    have hδe := hsub hmem.1
    have hδg2N : δ ∣ g ^ (2 * N) := (mem_irredDivisors_iff.mp hδe.2).2
    have hδgN : δ ∈ irredDivisors (g ^ N) := mem_irredDivisors_iff.mpr ⟨hδq_irr,
      (prime_iff_irreducible.mpr hδq_irr).dvd_of_dvd_pow (by rw [← pow_mul']; exact hδg2N)⟩
    have h1_le : 1 ≤ orderIrred δ (g ^ N) :=
      one_le_orderIrred_iff.mpr (mem_irredDivisors_iff.mp hδgN).2
    exact ⟨mem_irredDivisors_iff.mpr
      ⟨hδq_irr, one_le_orderIrred_iff.mp (h1_le.trans (hord_q δ hδq))⟩, hδgN⟩

private lemma domLE_pow_mono {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {f g : IntValuedEntire} {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hle : domLE M (g ^ n) f) :
    domLE M (g ^ m) f := by
  rw [domLE_def] at hle ⊢
  obtain ⟨hg_n, hfM, e, heM, hsub, hord⟩ := hle
  have hgM : g ∈ M := hM.isPrime.mem_of_pow_mem n hg_n
  refine ⟨Ideal.pow_mem_of_mem M hgM m hm, hfM, e, heM, fun δ hδe ↦ ?_, fun δ hδe ↦ ?_⟩
  · have hδe_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe).1
    have hδ_n := hsub hδe
    have hδg : δ ∣ g := (prime_iff_irreducible.mpr hδe_irr).dvd_of_dvd_pow
      (mem_irredDivisors_iff.mp hδ_n.2).2
    exact ⟨hδ_n.1, mem_irredDivisors_iff.mpr ⟨hδe_irr, dvd_trans hδg (dvd_pow_self g hm.ne')⟩⟩
  · have hδe_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe).1
    calc orderIrred δ (g ^ m) = (m : ℕ∞) * orderIrred δ g := orderIrred_pow hδe_irr g m
      _ ≤ (n : ℕ∞) * orderIrred δ g := by gcongr
      _ = orderIrred δ (g ^ n) := (orderIrred_pow hδe_irr g n).symm
      _ ≤ orderIrred δ f := hord δ hδe

/-- Transitivity of Henriksen domination `domLE M` relative to a maximal ideal $M$. -/
theorem domLE_trans {M : Ideal IntValuedEntire} (hM : M.IsMaximal) {h g f : IntValuedEntire}
    (hhg : domLE M h g) (hgf : domLE M g f) : domLE M h f := by
  rw [domLE_def] at hhg hgf ⊢
  obtain ⟨hhM, _, e₁, he₁M, hsub₁, hord₁⟩ := hhg
  obtain ⟨_, hfM, e₂, he₂M, hsub₂, hord₂⟩ := hgf
  obtain ⟨d, hdM, hd_dvd⟩ :=
    exists_dvd_mem_of_isMaximal hM ![e₁, e₂] (Fin.forall_fin_two.mpr ⟨he₁M, he₂M⟩)
  have hd_sub₁ : irredDivisors d ⊆ irredDivisors e₁ := by
    intro δ hδ
    rw [mem_irredDivisors_iff] at hδ ⊢
    exact ⟨hδ.1, dvd_trans hδ.2 (hd_dvd 0)⟩
  have hd_sub₂ : irredDivisors d ⊆ irredDivisors e₂ := by
    intro δ hδ
    rw [mem_irredDivisors_iff] at hδ ⊢
    exact ⟨hδ.1, dvd_trans hδ.2 (hd_dvd 1)⟩
  refine ⟨hhM, hfM, d, hdM, fun δ hδd ↦ ?_, fun δ hδd ↦ ?_⟩
  · exact ⟨(hsub₂ (hd_sub₂ hδd)).1, (hsub₁ (hd_sub₁ hδd)).2⟩
  · exact (hord₁ δ (hd_sub₁ hδd)).trans (hord₂ δ (hd_sub₂ hδd))

/-- Monotonicity of powers under Henriksen domination `domLE M`. -/
theorem domLE_pow_left {M : Ideal IntValuedEntire} {g₁ g₂ : IntValuedEntire}
    (hle : domLE M g₁ g₂) {N : ℕ} (hN : 0 < N) : domLE M (g₁ ^ N) (g₂ ^ N) := by
  rw [domLE_def] at hle ⊢
  obtain ⟨hg₁M, hg₂M, e, heM, hsub, hord⟩ := hle
  refine ⟨Ideal.pow_mem_of_mem M hg₁M N hN, Ideal.pow_mem_of_mem M hg₂M N hN, e, heM,
    fun δ hδe ↦ ?_, fun δ hδe ↦ ?_⟩
  · have hδe_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe).1
    have hδ := hsub hδe
    exact ⟨mem_irredDivisors_iff.mpr
        ⟨hδe_irr, dvd_trans (mem_irredDivisors_iff.mp hδ.1).2 (dvd_pow_self g₂ hN.ne')⟩,
      mem_irredDivisors_iff.mpr
        ⟨hδe_irr, dvd_trans (mem_irredDivisors_iff.mp hδ.2).2 (dvd_pow_self g₁ hN.ne')⟩⟩
  · have hδe_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe).1
    rw [orderIrred_pow hδe_irr, orderIrred_pow hδe_irr]
    have := hord δ hδe
    gcongr

/-- If $g_2 \ge g_1$ and $f \gg g_2$, then $f \gg g_1$. -/
theorem domLL_of_domLE_of_domLL {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g₁ g₂ f : IntValuedEntire} (hle : domLE M g₁ g₂) (hll : domLL M g₂ f) : domLL M g₁ f := by
  rw [domLL_def] at hll ⊢
  exact fun N hN ↦ domLE_trans hM (domLE_pow_left hle hN) (hll N hN)

/-- The singleton Henriksen prime ideal $P_g = \{f \in M \mid f \gg g\}$ for $g \in M$. -/
def domPrimeSingleIdeal (M : Ideal IntValuedEntire) (hM : M.IsMaximal)
    (g : IntValuedEntire) (hg : g ∈ M) : Ideal IntValuedEntire where
  carrier := {f : IntValuedEntire | domLL M g f}
  zero_mem' N hN := by
    rw [domLE_def]
    refine ⟨Ideal.pow_mem_of_mem M hg N hN, M.zero_mem, g ^ N,
      Ideal.pow_mem_of_mem M hg N hN, fun δ hδ ↦ ?_, fun δ _ ↦ ?_⟩
    · exact ⟨mem_irredDivisors_iff.mpr ⟨(mem_irredDivisors_iff.mp hδ).1, dvd_zero δ⟩, hδ⟩
    · rw [orderIrred_zero]
      exact le_top
  add_mem' {f₁ f₂} hf₁ hf₂ N hN := by
    rw [Set.mem_ofPred_eq, domLL_def] at hf₁ hf₂
    have hf₁' := hf₁ N hN
    have hf₂' := hf₂ N hN
    rw [domLE_def] at hf₁' hf₂' ⊢
    obtain ⟨_, hf₁M, e₁, he₁M, hsub₁, hord₁⟩ := hf₁'
    obtain ⟨_, hf₂M, e₂, he₂M, hsub₂, hord₂⟩ := hf₂'
    obtain ⟨d, hdM, hd_dvd⟩ :=
      exists_dvd_mem_of_isMaximal hM ![e₁, e₂] (Fin.forall_fin_two.mpr ⟨he₁M, he₂M⟩)
    have hord_sum : ∀ δ ∈ irredDivisors d, orderIrred δ (g ^ N) ≤ orderIrred δ (f₁ + f₂) := by
      intro δ hδd
      have hδd' := mem_irredDivisors_iff.mp hδd
      have hδ₁ : δ ∈ irredDivisors e₁ :=
        mem_irredDivisors_iff.mpr ⟨hδd'.1, dvd_trans hδd'.2 (hd_dvd 0)⟩
      have hδ₂ : δ ∈ irredDivisors e₂ :=
        mem_irredDivisors_iff.mpr ⟨hδd'.1, dvd_trans hδd'.2 (hd_dvd 1)⟩
      exact (le_min (hord₁ δ hδ₁) (hord₂ δ hδ₂)).trans (min_le_orderIrred_add δ f₁ f₂)
    refine ⟨Ideal.pow_mem_of_mem M hg N hN, M.add_mem hf₁M hf₂M, d, hdM, fun δ hδd ↦ ?_, hord_sum⟩
    have hδd' := mem_irredDivisors_iff.mp hδd
    have hδ₁ : δ ∈ irredDivisors e₁ :=
      mem_irredDivisors_iff.mpr ⟨hδd'.1, dvd_trans hδd'.2 (hd_dvd 0)⟩
    have h1_le : 1 ≤ orderIrred δ (g ^ N) :=
      one_le_orderIrred_iff.mpr (mem_irredDivisors_iff.mp (hsub₁ hδ₁).2).2
    exact ⟨mem_irredDivisors_iff.mpr
      ⟨hδd'.1, one_le_orderIrred_iff.mp (h1_le.trans (hord_sum δ hδd))⟩, (hsub₁ hδ₁).2⟩
  smul_mem' c {f} hf N hN := by
    rw [Set.mem_ofPred_eq, domLL_def] at hf
    have hf' := hf N hN
    rw [domLE_def] at hf' ⊢
    obtain ⟨hgN, hfM, e, heM, hsub, hord⟩ := hf'
    refine ⟨hgN, M.mul_mem_left c hfM, e, heM, fun δ hδe ↦ ?_, fun δ hδe ↦ ?_⟩
    · have hδe_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe).1
      have hδf : δ ∣ f := (mem_irredDivisors_iff.mp (hsub hδe).1).2
      exact ⟨mem_irredDivisors_iff.mpr ⟨hδe_irr, dvd_mul_of_dvd_right hδf c⟩, (hsub hδe).2⟩
    · rw [smul_eq_mul, orderIrred_mul (mem_irredDivisors_iff.mp hδe).1]
      exact (hord δ hδe).trans le_add_self

/-- Membership characterization of the singleton Henriksen prime ideal $P_g$. -/
@[simp, grind =]
theorem mem_domPrimeSingleIdeal_iff {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g : IntValuedEntire} (hg : g ∈ M) {f : IntValuedEntire} :
    f ∈ domPrimeSingleIdeal M hM g hg ↔ domLL M g f := by
  rfl

/-- Every singleton Henriksen prime ideal $P_g$ is contained in $M$. -/
theorem domPrimeSingleIdeal_le {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g : IntValuedEntire} (hg : g ∈ M) : domPrimeSingleIdeal M hM g hg ≤ M := by
  intro _ hf
  rw [mem_domPrimeSingleIdeal_iff, domLL_def] at hf
  exact ((domLE_def _ _ _).mp (hf 1 one_pos)).2.1

/-- Singleton Henriksen prime ideals reverse the domination order: $g_2 \ge g_1$ implies
$P_{g_2} \subseteq P_{g_1}$. -/
theorem domPrimeSingleIdeal_antitone {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g₁ g₂ : IntValuedEntire} (hg₁ : g₁ ∈ M) (hg₂ : g₂ ∈ M) (hle : domLE M g₁ g₂) :
    domPrimeSingleIdeal M hM g₂ hg₂ ≤ domPrimeSingleIdeal M hM g₁ hg₁ := by
  intro _ hf
  rw [mem_domPrimeSingleIdeal_iff] at hf ⊢
  exact domLL_of_domLE_of_domLL hM hle hf

private lemma mem_domPrimeSingleIdeal_of_mul_of_not_mem {M : Ideal IntValuedEntire}
    (hM : M.IsMaximal) {g f₁ f₂ : IntValuedEntire} (hg : g ∈ M)
    (hprod : f₁ * f₂ ∈ domPrimeSingleIdeal M hM g hg) (hf₁M : f₁ ∉ M) :
    f₂ ∈ domPrimeSingleIdeal M hM g hg := by
  have hprodM : f₁ * f₂ ∈ M := domPrimeSingleIdeal_le hM hg hprod
  have hf₂M : f₂ ∈ M := (hM.isPrime.mem_or_mem hprodM).resolve_left hf₁M
  rw [mem_domPrimeSingleIdeal_iff, domLL_def] at hprod ⊢
  intro N hN
  obtain ⟨_, _, e, heM, hme, hsub, hord⟩ :=
    (domLE_iff_exists_supOrderIrred_eq_one hM).mp (hprod N hN)
  let P : IntValuedEntire → Prop := fun δ ↦ ¬ δ ∣ f₁
  have hP_assoc : ∀ {δ₁ δ₂ : IntValuedEntire}, Associated δ₁ δ₂ → (P δ₁ ↔ P δ₂) :=
    fun hass ↦ not_congr hass.dvd_iff_dvd_left
  obtain ⟨e₁, e₂, he_eq, he₁_eq, he₂_eq⟩ :=
    exists_split_irredDivisors_of_supOrderIrred_eq_one hme P hP_assoc
  have he₂_not : e₂ ∉ M := by
    intro he₂M
    obtain ⟨u, m, hmM, hum⟩ := exists_coprime_of_isMaximal_of_not_mem hM hf₁M
    obtain ⟨d, hdM, hd_dvd⟩ :=
      exists_dvd_mem_of_isMaximal hM ![e₂, m] (Fin.forall_fin_two.mpr ⟨he₂M, hmM⟩)
    obtain ⟨δ, hδ_irr, hδd⟩ :=
      exists_irred_dvd_of_not_isUnit (not_isUnit_of_mem_proper hM.ne_top hdM)
    have hδe₂ : δ ∈ irredDivisors e₂ :=
      mem_irredDivisors_iff.mpr ⟨hδ_irr, dvd_trans hδd (hd_dvd 0)⟩
    have hmem : δ ∈ {δ ∈ irredDivisors e | ¬ P δ} := he₂_eq ▸ hδe₂
    have hδf₁ : δ ∣ f₁ := of_not_not hmem.2
    have hδm : δ ∣ m := dvd_trans hδd (hd_dvd 1)
    have hδ1 : δ ∣ 1 := hum ▸ dvd_add (dvd_mul_of_dvd_right hδf₁ u) hδm
    exact hδ_irr.not_isUnit (isUnit_of_dvd_one hδ1)
  have he₁M : e₁ ∈ M := (hM.isPrime.mem_or_mem (he_eq ▸ heM)).resolve_right he₂_not
  rw [domLE_def]
  refine ⟨Ideal.pow_mem_of_mem M hg N hN, hf₂M, e₁, he₁M, fun δ hδe₁ ↦ ?_, fun δ hδe₁ ↦ ?_⟩
  · have hδe₁_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe₁).1
    have hmem : δ ∈ {δ ∈ irredDivisors e | P δ} := he₁_eq ▸ hδe₁
    have hδ := hsub hmem.1
    have hδf₂ : δ ∣ f₂ :=
      ((prime_iff_irreducible.mpr hδe₁_irr).dvd_or_dvd
        (mem_irredDivisors_iff.mp hδ.1).2).resolve_left hmem.2
    exact ⟨mem_irredDivisors_iff.mpr ⟨hδe₁_irr, hδf₂⟩, hδ.2⟩
  · have hδe₁_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe₁).1
    have hmem : δ ∈ {δ ∈ irredDivisors e | P δ} := he₁_eq ▸ hδe₁
    have hord_prod := hord δ hmem.1
    have hord_f₁ : orderIrred δ f₁ = 0 := orderIrred_eq_zero_iff.mpr hmem.2
    rwa [orderIrred_mul hδe₁_irr, hord_f₁, zero_add] at hord_prod

/-- **Theorem 3.16** (singleton case, ``, `main.tex:351-355`, `arXiv:2110.12872`): for
every $g \in M$, the ideal $P_g = \{f \in M \mid f \gg g\}$ is prime. -/
theorem isPrime_domPrimeSingleIdeal {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g : IntValuedEntire} (hg : g ∈ M) : (domPrimeSingleIdeal M hM g hg).IsPrime := by
  refine ⟨fun htop ↦ hM.ne_top (eq_top_mono (domPrimeSingleIdeal_le hM hg) htop),
    fun {f₁ f₂} hprod ↦ ?_⟩
  by_cases hf₁M : f₁ ∉ M
  · exact Or.inr (mem_domPrimeSingleIdeal_of_mul_of_not_mem hM hg hprod hf₁M)
  by_cases hf₂M : f₂ ∉ M
  · exact Or.inl (mem_domPrimeSingleIdeal_of_mul_of_not_mem hM hg (mul_comm f₁ f₂ ▸ hprod) hf₂M)
  push Not at hf₁M hf₂M
  by_contra hneither
  rw [not_or, mem_domPrimeSingleIdeal_iff, mem_domPrimeSingleIdeal_iff, domLL_def, domLL_def]
    at hneither
  push Not at hneither
  obtain ⟨⟨N₁, hN₁, hn₁⟩, ⟨N₂, hN₂, hn₂⟩⟩ := hneither
  let N := max N₁ N₂
  have hN : 0 < N := lt_of_lt_of_le hN₁ (le_max_left N₁ N₂)
  rw [mem_domPrimeSingleIdeal_iff, domLL_def] at hprod
  have h2N : domLE M (g ^ (2 * N)) (f₁ * f₂) := hprod (2 * N) (by omega)
  rcases domLE_of_mul_domLE_pow_two_mul hM hf₁M hf₂M hg hN h2N with hle₁ | hle₂
  · exact hn₁ (domLE_pow_mono hM hN₁ (le_max_left N₁ N₂) hle₁)
  · exact hn₂ (domLE_pow_mono hM hN₂ (le_max_right N₁ N₂) hle₂)

/-- The prime ideal $P_\Omega = \{f \in M \mid \forall g \in \Omega,\, f \gg g\}$ associated to a
subset $\Omega \subseteq M$ relative to a maximal ideal $M$ of $\mathfrak{A}$. -/
def domPrimeIdeal (M : Ideal IntValuedEntire) (hM : M.IsMaximal)
    (Ω : Set IntValuedEntire) (hΩ : Ω ⊆ M) : Ideal IntValuedEntire :=
  M ⊓ ⨅ g : {g : IntValuedEntire // g ∈ Ω}, domPrimeSingleIdeal M hM g.1 (hΩ g.2)

/-- Membership characterization of the Henriksen prime ideal $P_\Omega$. -/
@[simp, grind =]
theorem mem_domPrimeIdeal_iff {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {Ω : Set IntValuedEntire} (hΩ : Ω ⊆ M) {f : IntValuedEntire} :
    f ∈ domPrimeIdeal M hM Ω hΩ ↔ f ∈ M ∧ ∀ g ∈ Ω, domLL M g f := by
  simp only [domPrimeIdeal, Ideal.mem_inf, Ideal.mem_iInf, Subtype.forall,
    mem_domPrimeSingleIdeal_iff]

/-- Every Henriksen prime ideal $P_\Omega$ is contained in $M$. -/
theorem domPrimeIdeal_le {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {Ω : Set IntValuedEntire} (hΩ : Ω ⊆ M) : domPrimeIdeal M hM Ω hΩ ≤ M := by
  rw [domPrimeIdeal]
  exact inf_le_left

/-- For a singleton subset $\{g\} \subseteq M$, `domPrimeIdeal` coincides with
`domPrimeSingleIdeal`. -/
theorem domPrimeIdeal_singleton {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g : IntValuedEntire} (hg : g ∈ M) :
    domPrimeIdeal M hM {g} (Set.singleton_subset_iff.mpr hg) = domPrimeSingleIdeal M hM g hg := by
  ext f
  simp only [mem_domPrimeIdeal_iff, Set.mem_singleton_iff, forall_eq,
    mem_domPrimeSingleIdeal_iff]
  exact and_iff_right_of_imp fun hll ↦ domPrimeSingleIdeal_le hM hg hll

/-- **Theorem 3.16** (``, `main.tex:351-355`, `arXiv:2110.12872`): for any maximal ideal
$M$ of $\mathfrak{A}$ and any subset $\Omega \subseteq M$, the ideal $P_\Omega = \{f \in M \mid
f \gg g \text{ for all } g \in \Omega\}$ is prime. -/
theorem isPrime_domPrimeIdeal {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {Ω : Set IntValuedEntire} (hΩ : Ω ⊆ M) : (domPrimeIdeal M hM Ω hΩ).IsPrime := by
  refine ⟨fun htop ↦ hM.ne_top (eq_top_mono (domPrimeIdeal_le hM hΩ) htop),
    fun {f₁ f₂} hprod ↦ ?_⟩
  rw [mem_domPrimeIdeal_iff] at hprod
  have hprodM : f₁ * f₂ ∈ M := hprod.1
  by_cases hf₁M : f₁ ∉ M
  · right
    have hf₂M : f₂ ∈ M := (hM.isPrime.mem_or_mem hprodM).resolve_left hf₁M
    rw [mem_domPrimeIdeal_iff]
    refine ⟨hf₂M, fun g hgΩ ↦ ?_⟩
    have hf₁_not : f₁ ∉ domPrimeSingleIdeal M hM g (hΩ hgΩ) := fun h ↦
      hf₁M (domPrimeSingleIdeal_le hM (hΩ hgΩ) h)
    have hmem : f₁ * f₂ ∈ domPrimeSingleIdeal M hM g (hΩ hgΩ) :=
      (mem_domPrimeSingleIdeal_iff hM (hΩ hgΩ)).mpr (hprod.2 g hgΩ)
    exact (mem_domPrimeSingleIdeal_iff hM (hΩ hgΩ)).mp
      (((isPrime_domPrimeSingleIdeal hM (hΩ hgΩ)).mem_or_mem hmem).resolve_left hf₁_not)
  by_cases hf₂M : f₂ ∉ M
  · left
    have hf₁M : f₁ ∈ M := (hM.isPrime.mem_or_mem hprodM).resolve_right hf₂M
    rw [mem_domPrimeIdeal_iff]
    refine ⟨hf₁M, fun g hgΩ ↦ ?_⟩
    have hf₂_not : f₂ ∉ domPrimeSingleIdeal M hM g (hΩ hgΩ) := fun h ↦
      hf₂M (domPrimeSingleIdeal_le hM (hΩ hgΩ) h)
    have hmem : f₁ * f₂ ∈ domPrimeSingleIdeal M hM g (hΩ hgΩ) :=
      (mem_domPrimeSingleIdeal_iff hM (hΩ hgΩ)).mpr (hprod.2 g hgΩ)
    exact (mem_domPrimeSingleIdeal_iff hM (hΩ hgΩ)).mp
      (((isPrime_domPrimeSingleIdeal hM (hΩ hgΩ)).mem_or_mem hmem).resolve_right hf₂_not)
  push Not at hf₁M hf₂M
  by_contra hneither
  rw [not_or, mem_domPrimeIdeal_iff, mem_domPrimeIdeal_iff] at hneither
  push Not at hneither
  obtain ⟨hf₁, hf₂⟩ := hneither
  obtain ⟨g₁, hg₁, hn₁⟩ := hf₁ hf₁M
  obtain ⟨g₂, hg₂, hn₂⟩ := hf₂ hf₂M
  rw [← mem_domPrimeSingleIdeal_iff hM (hΩ hg₁)] at hn₁
  rw [← mem_domPrimeSingleIdeal_iff hM (hΩ hg₂)] at hn₂
  rcases domLE_total hM (hΩ hg₁) (hΩ hg₂) with h21 | h12
  · have hle : domPrimeSingleIdeal M hM g₁ (hΩ hg₁) ≤ domPrimeSingleIdeal M hM g₂ (hΩ hg₂) :=
      domPrimeSingleIdeal_antitone hM (hΩ hg₂) (hΩ hg₁) h21
    have hf₂_not : f₂ ∉ domPrimeSingleIdeal M hM g₁ (hΩ hg₁) := fun h ↦ hn₂ (hle h)
    have hf₁_not : f₁ ∉ domPrimeSingleIdeal M hM g₁ (hΩ hg₁) := hn₁
    have hmem : f₁ * f₂ ∈ domPrimeSingleIdeal M hM g₁ (hΩ hg₁) :=
      (mem_domPrimeSingleIdeal_iff hM (hΩ hg₁)).mpr (hprod.2 g₁ hg₁)
    exact ((isPrime_domPrimeSingleIdeal hM (hΩ hg₁)).mem_or_mem hmem).elim hf₁_not hf₂_not
  · have hle : domPrimeSingleIdeal M hM g₂ (hΩ hg₂) ≤ domPrimeSingleIdeal M hM g₁ (hΩ hg₁) :=
      domPrimeSingleIdeal_antitone hM (hΩ hg₁) (hΩ hg₂) h12
    have hf₁_not : f₁ ∉ domPrimeSingleIdeal M hM g₂ (hΩ hg₂) := fun h ↦ hn₁ (hle h)
    have hf₂_not : f₂ ∉ domPrimeSingleIdeal M hM g₂ (hΩ hg₂) := hn₂
    have hmem : f₁ * f₂ ∈ domPrimeSingleIdeal M hM g₂ (hΩ hg₂) :=
      (mem_domPrimeSingleIdeal_iff hM (hΩ hg₂)).mpr (hprod.2 g₂ hg₂)
    exact ((isPrime_domPrimeSingleIdeal hM (hΩ hg₂)).mem_or_mem hmem).elim hf₁_not hf₂_not

end HenriksenOrderAndPrimeIdeals

end IntValuedEntire

end Papers.arxiv_2110_12872
