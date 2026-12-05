module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00774.Switching

/-!
# Section 4 (Part 1): Coset Transversals, Switching Injectivity, and Equivalence Class Bounds

This module formalizes the counting ingredients for Section 4 (*Lower bound*) of Alexander M.
Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`):

1. **Canonical coset transversal of $\mathcal{R}_i$ in ${RM}_q((q - 1)m - 2, m)$**:
   - `tripleCosetSetoid`, `TripleCosetIndex`, `tripleCosetRep`, and `card_tripleCosetIndex`
     ($|\mathrm{TripleCosetIndex}| = q^{[m]_q - m}$).
2. **Injectivity of multi-coset switching and nonlinear subfamilies**:
   - `eq_and_eq_of_add_smul_piSingle_eq`: unique decomposition of `c + α • e_{P_i}` for
     `c ∈ rmCodimTwo F m` and `α : F`.
   - `multiSwitchedCode_injective`: distinct shift vectors $\lambda : \kappa \to F$ produce
     distinct quasi-perfect codes `multiSwitchedCode F P_i x lam`, yielding $q^{q^{[m]_q - m}}$
     distinct quasi-perfect codes with parameters $(n, q^{n - m - 1}, 3; 2)_q$.
   - `exists_nonlinear_multiSwitchedCode_finset`: there are at least $q^{q^{[m]_q - m} - 1}$
     distinct quasi-perfect codes with parameters $(n, q^{n - m - 1}, 3; 2)_q$ that are not
     equivalent to any linear code.
3. **Monomial matrices, group cardinality, and equivalence class size bound**:
   - `IsMonomialMatrix`, `monomialMatrixEquiv`, `natCard_isMonomialMatrix`,
     `areEquivalentCodes_iff_exists_isMonomialMatrix`, and `natCard_monomialGroup`
     ($(q - 1)^n n!$ for $n = q^m$).
   - `ncard_areEquivalentCodes_le` and `equivClassBound_lt_pow`: any equivalence class under
     `AreEquivalentCodes F` contains at most $(q - 1)^n n! \cdot q^n < q^{n(m + 2)}$ codes.
   - `exists_pairwise_not_areEquivalentCodes_subset` and
     `exists_pairwise_not_areEquivalentCodes_zero_mem_subset`: extraction of pairwise nonequivalent
     subsets (with zero-codeword representatives).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

section CosetTransversalSection

variable (F : Type*) [Field F] [Fintype F]

/-! ### 1. Canonical Coset Transversal of $\mathcal{R}_i$ in ${RM}_q((q - 1)m - 2, m)$ -/

/-- Equivalence relation on `rmCodimTwo F m` identifying two codewords whose difference lies in
`tripleSubspace F m P_i`. -/
def tripleCosetSetoid [DecidableEq F] (m : ℕ) (P_i : Fin m → F) :
    Setoid (rmCodimTwo F m) where
  r c₁ c₂ := (c₁ : (Fin m → F) → F) - (c₂ : (Fin m → F) → F) ∈ tripleSubspace F m P_i
  iseqv :=
    { refl := fun c ↦ by simp
      symm := fun {c₁ c₂} h ↦ by simpa using Submodule.neg_mem _ h
      trans := fun {c₁ c₂ c₃} h12 h23 ↦ by
        have : (c₁ : (Fin m → F) → F) - c₃ = (c₁ - c₂) + (c₂ - c₃) := by abel
        rw [this]
        exact Submodule.add_mem _ h12 h23 }

/-- The index type of cosets of $\mathcal{R}_i$ in ${RM}_q((q - 1)m - 2, m)$. -/
@[expose]
def TripleCosetIndex [DecidableEq F] (m : ℕ) (P_i : Fin m → F) : Type _ :=
  Quotient (tripleCosetSetoid F m P_i)

noncomputable instance instFintypeTripleCosetIndex [DecidableEq F] (m : ℕ) (P_i : Fin m → F) :
    Fintype (TripleCosetIndex F m P_i) :=
  Fintype.ofFinite (Quotient (tripleCosetSetoid F m P_i))

noncomputable instance instDecidableEqTripleCosetIndex [DecidableEq F] (m : ℕ)
    (P_i : Fin m → F) : DecidableEq (TripleCosetIndex F m P_i) :=
  Classical.decEq _

/-- Canonical representative word $\mathbf{x}_t \in {RM}_q((q - 1)m - 2, m)$ of a coset index
$t \in \mathrm{TripleCosetIndex}\ F\ m\ P_i$. -/
def tripleCosetRep [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (t : TripleCosetIndex F m P_i) : (Fin m → F) → F :=
  (Quotient.out t).1

/-- Definitional expansion of `tripleCosetRep`. -/
theorem tripleCosetRep_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (t : TripleCosetIndex F m P_i) :
    tripleCosetRep F m P_i t = (Quotient.out t).1 := by
  rfl

theorem tripleCosetRep_mem_rmCodimTwo [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (t : TripleCosetIndex F m P_i) :
    tripleCosetRep F m P_i t ∈ rmCodimTwo F m :=
  (Quotient.out t).2

theorem pairwise_disjoint_tripleCoset_tripleCosetRep [DecidableEq F] (m : ℕ)
    (P_i : Fin m → F) :
    Pairwise fun t₁ t₂ : TripleCosetIndex F m P_i ↦
      Disjoint (tripleCoset F m P_i (tripleCosetRep F m P_i t₁))
        (tripleCoset F m P_i (tripleCosetRep F m P_i t₂)) := by
  intro t₁ t₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  rw [mem_tripleCoset_iff] at hy₁ hy₂
  have hdiff : tripleCosetRep F m P_i t₁ - tripleCosetRep F m P_i t₂ ∈
      tripleSubspace F m P_i := by
    have : tripleCosetRep F m P_i t₁ - tripleCosetRep F m P_i t₂ =
        (y - tripleCosetRep F m P_i t₂) - (y - tripleCosetRep F m P_i t₁) := by abel
    rw [this]
    exact Submodule.sub_mem _ hy₂ hy₁
  rw [← Quotient.out_eq t₁, ← Quotient.out_eq t₂]
  exact Quotient.sound hdiff

/-- Bijection between `TripleCosetIndex F m P_i × tripleSubspace F m P_i` and `rmCodimTwo F m`
sending `(t, r)` to `r + x_t`. -/
private def tripleCosetProdEquiv [DecidableEq F] (m : ℕ) (P_i : Fin m → F) :
    TripleCosetIndex F m P_i × tripleSubspace F m P_i ≃ rmCodimTwo F m where
  toFun p :=
    ⟨p.2.1 + tripleCosetRep F m P_i p.1,
      Submodule.add_mem _ (tripleSubspace_le_rmCodimTwo F m P_i p.2.2)
        (tripleCosetRep_mem_rmCodimTwo F m P_i p.1)⟩
  invFun c :=
    let t : TripleCosetIndex F m P_i := Quotient.mk (tripleCosetSetoid F m P_i) c
    have hrel : (c : (Fin m → F) → F) - tripleCosetRep F m P_i t ∈ tripleSubspace F m P_i :=
      Quotient.exact (Quotient.out_eq t).symm
    (t, ⟨(c : (Fin m → F) → F) - tripleCosetRep F m P_i t, hrel⟩)
  left_inv := fun ⟨t, r⟩ ↦ by
    let c : rmCodimTwo F m :=
      ⟨r.1 + tripleCosetRep F m P_i t,
        Submodule.add_mem _ (tripleSubspace_le_rmCodimTwo F m P_i r.2)
          (tripleCosetRep_mem_rmCodimTwo F m P_i t)⟩
    have ht : Quotient.mk (tripleCosetSetoid F m P_i) c = t := by
      rw [← Quotient.out_eq t]
      apply Quotient.sound
      change c.1 - (Quotient.out t).1 ∈ tripleSubspace F m P_i
      dsimp [c, tripleCosetRep]
      rw [add_sub_cancel_right]
      exact r.2
    refine Prod.ext ht (Subtype.ext ?_)
    change c.1 - tripleCosetRep F m P_i (Quotient.mk (tripleCosetSetoid F m P_i) c) = r.1
    rw [ht]
    exact add_sub_cancel_right r.1 (tripleCosetRep F m P_i t)
  right_inv c := by
    ext1
    dsimp
    exact sub_add_cancel c.1 _

/-- For $q \ge 3$ and $m \ge 1$, the number of cosets of $\mathcal{R}_i$ in
${RM}_q((q - 1)m - 2, m)$ is $q^{[m]_q - m}$. -/
@[simp]
theorem card_tripleCosetIndex [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) (P_i : Fin m → F) :
    Fintype.card (TripleCosetIndex F m P_i) =
      Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m) := by
  classical
  have hcard := Fintype.card_congr (tripleCosetProdEquiv F m P_i)
  rw [Fintype.card_prod] at hcard
  have hcard_R : Fintype.card (tripleSubspace F m P_i) =
      Fintype.card F ^ (Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, finrank_tripleSubspace]
  have hcard_RM : Fintype.card (rmCodimTwo F m) =
      Fintype.card F ^ (Fintype.card F ^ m - m - 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, finrank_rmCodimTwo]
  rw [hcard_R, hcard_RM] at hcard
  have hm_le_qA : m ≤ QAnalogue.qInt (Fintype.card F) m := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · exact le_of_lt (lt_qInt_of_two_le (by omega) hm2)
  have hqA_le : QAnalogue.qInt (Fintype.card F) m + 1 ≤ Fintype.card F ^ m := by
    have h1 := qInt_nat_mul_sub_one (by omega : 1 ≤ Fintype.card F) m
    have h2 : QAnalogue.qInt (Fintype.card F) m ≤
        QAnalogue.qInt (Fintype.card F) m * (Fintype.card F - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hexp :
      QAnalogue.qInt (Fintype.card F) m - m +
        (Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1) =
      Fintype.card F ^ m - m - 1 := by omega
  have hmul :
      Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m) *
        Fintype.card F ^ (Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1) =
      Fintype.card F ^ (Fintype.card F ^ m - m - 1) := by
    rw [← pow_add, hexp]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) (hcard.trans hmul.symm)

/-! ### 2. Injectivity of Multi-Coset Switching and Nonlinear Subfamilies -/

/-- Because $\sum_{P} c(P) = 0$ for every $c \in {RM}_q((q - 1)m - 2, m)$ while
$\sum_{P} \mathbf{e}_{P_i}(P) = 1$, the decomposition $u = c + \alpha \mathbf{e}_{P_i}$ with
$c \in {RM}_q((q - 1)m - 2, m)$ and $\alpha \in F$ is unique. -/
theorem eq_and_eq_of_add_smul_piSingle_eq [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {c₁ c₂ : (Fin m → F) → F} (hc₁ : c₁ ∈ rmCodimTwo F m) (hc₂ : c₂ ∈ rmCodimTwo F m)
    {α₁ α₂ : F}
    (heq : c₁ + α₁ • (Pi.single P_i (1 : F) : (Fin m → F) → F) =
      c₂ + α₂ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) :
    c₁ = c₂ ∧ α₁ = α₂ := by
  have hsum₁ :
      (∑ P : Fin m → F, (c₁ + α₁ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) P) = α₁ := by
    simp [Finset.sum_add_distrib, ((mem_rmCodimTwo_iff F).mp hc₁).1, ← Finset.mul_sum]
  have hsum₂ :
      (∑ P : Fin m → F, (c₂ + α₂ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) P) = α₂ := by
    simp [Finset.sum_add_distrib, ((mem_rmCodimTwo_iff F).mp hc₂).1, ← Finset.mul_sum]
  have hα : α₁ = α₂ := by rw [← hsum₁, ← hsum₂, heq]
  subst hα
  exact ⟨add_right_cancel heq, rfl⟩

/-- **Injectivity of `multiSwitchedCode`** (Section 4, proof of Theorem 8, p. 6): for any family of
pairwise disjoint cosets $\mathcal{R}_i + \mathbf{x}_t \subseteq {RM}_q((q - 1)m - 2, m)$, the map
$\lambda \mapsto \mathrm{multiSwitchedCode}\ F\ P_i\ x\ \lambda$ is injective. -/
theorem multiSwitchedCode_injective [DecidableEq F] {m : ℕ} {κ : Type*}
    (P_i : Fin m → F) (x : κ → (Fin m → F) → F)
    (hx : ∀ t : κ, x t ∈ rmCodimTwo F m)
    (hdisj : Pairwise fun t₁ t₂ ↦
      Disjoint (tripleCoset F m P_i (x t₁)) (tripleCoset F m P_i (x t₂))) :
    Function.Injective (multiSwitchedCode F P_i x) := by
  intro lam₁ lam₂ hEq
  funext t
  have hmem₁ : x t + lam₁ t • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈
      multiSwitchedCode F P_i x lam₁ := by
    rw [mem_multiSwitchedCode_iff]
    refine ⟨t, ?_⟩
    rw [shiftedTripleCoset_eq_image]
    exact ⟨x t, self_mem_tripleCoset F m P_i (x t), rfl⟩
  rw [hEq, mem_multiSwitchedCode_iff] at hmem₁
  rcases hmem₁ with ⟨t', ht'⟩
  rw [shiftedTripleCoset_eq_image] at ht'
  rcases ht' with ⟨c, hc_t', hceq⟩
  have hc_rm : c ∈ rmCodimTwo F m := tripleCoset_subset_rmCodimTwo F P_i (hx t') hc_t'
  obtain ⟨hxc, hlam⟩ := eq_and_eq_of_add_smul_piSingle_eq F hc_rm (hx t) hceq
  have htt' : t' = t := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hc_t' (hxc.symm ▸ self_mem_tripleCoset F m P_i (x t))
  subst htt'
  exact hlam.symm

/-- By Theorem 7 and `multiSwitchedCode_injective`, the set of codes constructed by
`multiSwitchedCode` over the canonical coset transversal has cardinality $q^{q^{[m]_q - m}}$. -/
theorem card_image_multiSwitchedCode [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) (P_i : Fin m → F) :
    #(Finset.univ.image
        (multiSwitchedCode F P_i (tripleCosetRep F m P_i) :
          (TripleCosetIndex F m P_i → F) → Set ((Fin m → F) → F))) =
      Fintype.card F ^ (Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m)) := by
  classical
  rw [Finset.card_image_of_injective _
      (multiSwitchedCode_injective F P_i (tripleCosetRep F m P_i)
        (tripleCosetRep_mem_rmCodimTwo F m P_i)
        (pairwise_disjoint_tripleCoset_tripleCosetRep F m P_i)),
    Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    card_tripleCosetIndex F hq hm P_i]

/-- If `cosetSwitchedCode F m P_i Λ` is equivalent to a linear code, then `Λ` is closed under
affine combinations `Λ (a - b + c) = Λ a - Λ b + Λ c` on `rmCodimTwo F m`. -/
theorem shift_sub_add_of_areEquivalentCodes_isLinearCode [DecidableEq F] {m : ℕ}
    {P_i : Fin m → F} {Λ : ((Fin m → F) → F) → F}
    {C : Set ((Fin m → F) → F)} (hlin : IsLinearCode F C)
    (hequiv : AreEquivalentCodes F C (cosetSwitchedCode F m P_i Λ))
    {a b c : (Fin m → F) → F} (ha : a ∈ rmCodimTwo F m) (hb : b ∈ rmCodimTwo F m)
    (hc : c ∈ rmCodimTwo F m) :
    Λ (a - b + c) = Λ a - Λ b + Λ c := by
  rw [isLinearCode_def] at hlin
  rcases hlin with ⟨L, rfl⟩
  rw [areEquivalentCodes_def] at hequiv
  rcases hequiv with ⟨v, M, hEq⟩
  have haffine : ∀ u₁ ∈ cosetSwitchedCode F m P_i Λ,
      ∀ u₂ ∈ cosetSwitchedCode F m P_i Λ,
      ∀ u₃ ∈ cosetSwitchedCode F m P_i Λ,
      u₁ - u₂ + u₃ ∈ cosetSwitchedCode F m P_i Λ := by
    rw [hEq]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x₃, hx₃, rfl⟩
    refine ⟨x₁ - x₂ + x₃, Submodule.add_mem _ (Submodule.sub_mem _ hx₁ hx₂) hx₃, ?_⟩
    dsimp only
    rw [map_add, map_sub]
    abel
  have hu₁ : a + Λ a • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ cosetSwitchedCode F m P_i Λ :=
    (mem_cosetSwitchedCode_iff F).mpr ⟨a, ha, rfl⟩
  have hu₂ : b + Λ b • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ cosetSwitchedCode F m P_i Λ :=
    (mem_cosetSwitchedCode_iff F).mpr ⟨b, hb, rfl⟩
  have hu₃ : c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ cosetSwitchedCode F m P_i Λ :=
    (mem_cosetSwitchedCode_iff F).mpr ⟨c, hc, rfl⟩
  obtain ⟨d, hd, hdeq⟩ := (mem_cosetSwitchedCode_iff F).mp (haffine _ hu₁ _ hu₂ _ hu₃)
  have hcomb :
      (a + Λ a • (Pi.single P_i (1 : F) : (Fin m → F) → F)) -
          (b + Λ b • (Pi.single P_i (1 : F) : (Fin m → F) → F)) +
          (c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) =
        (a - b + c) + (Λ a - Λ b + Λ c) • (Pi.single P_i (1 : F) : (Fin m → F) → F) := by
    rw [add_smul, sub_smul]
    abel
  rw [hcomb] at hdeq
  have habc_rm : a - b + c ∈ rmCodimTwo F m :=
    Submodule.add_mem _ (Submodule.sub_mem _ ha hb) hc
  obtain ⟨rfl, hΛ⟩ := eq_and_eq_of_add_smul_piSingle_eq F hd habc_rm hdeq
  exact hΛ

/-- For $q \ge 3$ and $m \ge 2$, there exists a finite set of at least $q^{q^{[m]_q - m} - 1}$
distinct $q$-ary quasi-perfect codes with parameters $(n, q^{n - m - 1}, 3; 2)_q$, each
inequivalent to every linear code (hence nonlinear, and invariant under equivalence). -/
theorem exists_nonlinear_multiSwitchedCode_finset [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F) :
    ∃ X : Finset (Set ((Fin m → F) → F)),
      (∀ C ∈ X, IsNonlinearCode F C ∧
        (∀ L : Set ((Fin m → F) → F), IsLinearCode F L → ¬AreEquivalentCodes F L C) ∧
        IsQuasiPerfectCode C ∧
        HasCodeParameters F C (Fintype.card F ^ m)
          (Fintype.card F ^ (Fintype.card F ^ m - m - 1)) 3 2) ∧
      Fintype.card F ^ (Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m) - 1) ≤ #X := by
  classical
  let κ := TripleCosetIndex F m P_i
  let x := tripleCosetRep F m P_i
  have hx := tripleCosetRep_mem_rmCodimTwo F m P_i
  have hdisj := pairwise_disjoint_tripleCoset_tripleCosetRep F m P_i
  have hcard_κ := card_tripleCosetIndex F hq (by omega) P_i
  obtain ⟨z, hz_rm, hz_not_R⟩ := exists_mem_rmCodimTwo_notMem_tripleSubspace F hq hm P_i
  obtain ⟨μ, hμ0, hμ1⟩ := exists_ne_zero_ne_one_of_three_le_card F hq
  let a : (Fin m → F) → F := z
  let b : (Fin m → F) → F := μ • z
  let c : (Fin m → F) → F := (μ - 1) • z
  have ha_rm : a ∈ rmCodimTwo F m := hz_rm
  have hb_rm : b ∈ rmCodimTwo F m := Submodule.smul_mem _ μ hz_rm
  have hc_rm : c ∈ rmCodimTwo F m := Submodule.smul_mem _ (μ - 1) hz_rm
  have h0_rm : (0 : (Fin m → F) → F) ∈ rmCodimTwo F m := Submodule.zero_mem _
  let t₀ : κ := Quotient.mk (tripleCosetSetoid F m P_i) ⟨0, h0_rm⟩
  let t₁ : κ := Quotient.mk (tripleCosetSetoid F m P_i) ⟨a, ha_rm⟩
  let t₂ : κ := Quotient.mk (tripleCosetSetoid F m P_i) ⟨b, hb_rm⟩
  let t₃ : κ := Quotient.mk (tripleCosetSetoid F m P_i) ⟨c, hc_rm⟩
  have hmem_coset : ∀ (w : (Fin m → F) → F) (hw : w ∈ rmCodimTwo F m),
      w ∈ tripleCoset F m P_i (x (Quotient.mk (tripleCosetSetoid F m P_i) ⟨w, hw⟩)) := by
    intro w hw
    rw [mem_tripleCoset_iff]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (tripleCosetSetoid F m P_i) ⟨w, hw⟩)).symm
  have h0_t₀ : (0 : (Fin m → F) → F) ∈ tripleCoset F m P_i (x t₀) := hmem_coset 0 h0_rm
  have ha_t₁ : a ∈ tripleCoset F m P_i (x t₁) := hmem_coset a ha_rm
  have hb_t₂ : b ∈ tripleCoset F m P_i (x t₂) := hmem_coset b hb_rm
  have hc_t₃ : c ∈ tripleCoset F m P_i (x t₃) := hmem_coset c hc_rm
  have ht₂_ne_t₀ : t₂ ≠ t₀ := by
    intro h
    have hrel : b - 0 ∈ tripleSubspace F m P_i := Quotient.exact h
    apply hz_not_R
    have hμz : μ • z ∈ tripleSubspace F m P_i := by simpa [b] using hrel
    simpa [smul_smul, inv_mul_cancel₀ hμ0] using Submodule.smul_mem _ μ⁻¹ hμz
  have ht₂_ne_t₁ : t₂ ≠ t₁ := by
    intro h
    have hrel : b - a ∈ tripleSubspace F m P_i := Quotient.exact h
    apply hz_not_R
    have hμ1z : (μ - 1) • z ∈ tripleSubspace F m P_i := by
      have : b - a = (μ - 1) • z := by dsimp [a, b]; rw [sub_smul, one_smul]
      rwa [← this]
    have hμ1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
    simpa [smul_smul, inv_mul_cancel₀ hμ1_ne] using Submodule.smul_mem _ (μ - 1)⁻¹ hμ1z
  have ht₂_ne_t₃ : t₂ ≠ t₃ := by
    intro h
    have hrel : b - c ∈ tripleSubspace F m P_i := Quotient.exact h
    apply hz_not_R
    have : b - c = z := by dsimp [b, c]; rw [sub_smul, one_smul]; abel
    rwa [← this]
  let S_lam : Finset (κ → F) :=
    Finset.univ.filter (fun lam : κ → F ↦ lam t₂ = lam t₁ + lam t₃ - lam t₀ + 1)
  have hcard_Slam :
      Fintype.card F ^ (Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m) - 1) ≤ #S_lam := by
    let extLam : ({t : κ // t ≠ t₂} → F) → (κ → F) := fun f t ↦
      if h : t = t₂ then
        f ⟨t₁, ht₂_ne_t₁.symm⟩ + f ⟨t₃, ht₂_ne_t₃.symm⟩ - f ⟨t₀, ht₂_ne_t₀.symm⟩ + 1
      else f ⟨t, h⟩
    have hext_inj : Function.Injective extLam := by
      intro f₁ f₂ heq
      funext ⟨t, ht⟩
      have heval := congrFun heq t
      dsimp [extLam] at heval
      rwa [dite_eq_right ht, dite_eq_right ht] at heval
    have hext_mem : ∀ f : {t : κ // t ≠ t₂} → F, extLam f ∈ S_lam := by
      intro f
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [extLam]
      rw [dite_eq_left rfl, dite_eq_right ht₂_ne_t₁.symm, dite_eq_right ht₂_ne_t₃.symm,
        dite_eq_right ht₂_ne_t₀.symm]
    have hsub : Finset.univ.image extLam ⊆ S_lam := by
      intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨f, _, rfl⟩
      exact hext_mem f
    have hcard_img : #(Finset.univ.image extLam) =
        Fintype.card F ^ (Fintype.card F ^ (QAnalogue.qInt (Fintype.card F) m - m) - 1) := by
      have huniq : Fintype.card {t : κ // t = t₂} = 1 := Fintype.card_unique
      rw [Finset.card_image_of_injective _ hext_inj, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, huniq, hcard_κ]
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  refine ⟨S_lam.image (multiSwitchedCode F P_i x), ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨lam, hlam_mem, rfl⟩
    have hlam_eq : lam t₂ = lam t₁ + lam t₃ - lam t₀ + 1 :=
      (Finset.mem_filter.mp hlam_mem).2
    obtain ⟨hqp, hparams⟩ := theorem_7 F hq hm P_i x hcard_κ hx hdisj lam
    have hnot_lin : ∀ L : Set ((Fin m → F) → F), IsLinearCode F L →
        ¬AreEquivalentCodes F L (multiSwitchedCode F P_i x lam) := by
      intro L hlin hEqL
      obtain ⟨Λ, _, hΛ_apply, hEq⟩ :=
        multiSwitchedCode_eq_cosetSwitchedCode F hq hm P_i x hcard_κ hx hdisj lam
      have hequiv : AreEquivalentCodes F L (cosetSwitchedCode F m P_i Λ) :=
        hEq ▸ hEqL
      have hshift :=
        shift_sub_add_of_areEquivalentCodes_isLinearCode F hlin hequiv ha_rm hb_rm hc_rm
      have habc0 : a - b + c = 0 := by
        dsimp [a, b, c]
        rw [sub_smul, one_smul]
        abel
      rw [habc0, hΛ_apply t₀ h0_t₀, hΛ_apply t₁ ha_t₁, hΛ_apply t₂ hb_t₂, hΛ_apply t₃ hc_t₃]
        at hshift
      have h10 : (1 : F) = 0 := by
        calc
          (1 : F) = (lam t₁ + lam t₃ - lam t₀ + 1) - (lam t₁ + lam t₃ - lam t₀) := by ring
          _ = lam t₂ - (lam t₁ + lam t₃ - lam t₀) := by rw [hlam_eq]
          _ = 0 := by
            have : lam t₀ = lam t₁ - lam t₂ + lam t₃ := hshift
            rw [this]
            ring
      exact one_ne_zero h10
    refine ⟨?_, hnot_lin, hqp, hparams⟩
    rw [isNonlinearCode_def]
    intro hlin
    exact hnot_lin _ hlin (areEquivalentCodes_refl F _)
  · rw [Finset.card_image_of_injective _ (multiSwitchedCode_injective F P_i x hx hdisj)]
    exact hcard_Slam

end CosetTransversalSection

/-! ### 3. Monomial Matrices, Group Cardinality, and Equivalence Class Bound -/

/-- A square matrix `M : Matrix ι ι F` is a *monomial matrix* if it has the form
`M i j = if σ j = i then (u i : F) else 0` for some `u : ι → Fˣ` and `σ : Equiv.Perm ι`
(Section 1, p. 1; Section 4, p. 6). -/
def IsMonomialMatrix {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι F) : Prop :=
  ∃ (u : ι → Fˣ) (σ : Equiv.Perm ι), ∀ i j, M i j = if σ j = i then (u i : F) else 0

/-- Definitional expansion of `IsMonomialMatrix`. -/
theorem isMonomialMatrix_def {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι F) :
    IsMonomialMatrix M ↔
      ∃ (u : ι → Fˣ) (σ : Equiv.Perm ι), ∀ i j, M i j = if σ j = i then (u i : F) else 0 :=
  Iff.rfl

section MonomialAndEquivalence

variable (F : Type*) [Field F] [Fintype F]

omit [Fintype F] in
/-- Matrix formulation of `AreEquivalentCodes` using `IsMonomialMatrix` (Section 1, p. 1). -/
theorem areEquivalentCodes_iff_exists_isMonomialMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Set (ι → F)) :
    AreEquivalentCodes F C₁ C₂ ↔
      ∃ (v : ι → F) (M : Matrix ι ι F),
        IsMonomialMatrix M ∧ C₂ = (fun c ↦ v + c ᵥ* M) '' C₁ := by
  simpa only [isMonomialMatrix_def] using areEquivalentCodes_iff_exists_monomialMatrix C₁ C₂

omit [Fintype F] in
/-- Bijection between `((ι → Fˣ) × Equiv.Perm ι)` and `{M : Matrix ι ι F // IsMonomialMatrix M}`. -/
def monomialMatrixEquiv {ι : Type*} [DecidableEq ι] :
    ((ι → Fˣ) × Equiv.Perm ι) ≃ {M : Matrix ι ι F // IsMonomialMatrix M} :=
  Equiv.ofBijective
    (fun p ↦ ⟨Matrix.of fun i j ↦ if p.2 j = i then (p.1 i : F) else 0,
      ⟨p.1, p.2, fun _ _ ↦ rfl⟩⟩)
    ⟨fun ⟨u₁, σ₁⟩ ⟨u₂, σ₂⟩ h ↦ by
      have hmat : (Matrix.of fun i j ↦ if σ₁ j = i then (u₁ i : F) else 0) =
          Matrix.of fun i j ↦ if σ₂ j = i then (u₂ i : F) else 0 :=
        congrArg Subtype.val h
      have hσ : σ₁ = σ₂ := by
        ext j
        have hj := congrFun (congrFun hmat (σ₁ j)) j
        dsimp at hj
        rw [ite_eq_left rfl] at hj
        by_contra hne
        rw [ite_eq_right (Ne.symm hne)] at hj
        exact (u₁ (σ₁ j)).ne_zero hj
      subst hσ
      refine Prod.ext (funext fun i ↦ Units.ext ?_) rfl
      have hi := congrFun (congrFun hmat i) (σ₁.symm i)
      dsimp at hi
      simpa only [Equiv.apply_symm_apply, ↓reduceIte] using hi,
    fun ⟨M, hM⟩ ↦ by
      rcases (isMonomialMatrix_def M).mp hM with ⟨u, σ, hM_eq⟩
      exact ⟨(u, σ), Subtype.ext (Matrix.ext fun i j ↦ (hM_eq i j).symm)⟩⟩

/-- The number of $n \times n$ monomial matrices over `F` is $(q - 1)^n n!$ where $q = |F|$
and $n = q^m$ (Section 4, proof of Theorem 8, p. 6). -/
theorem natCard_isMonomialMatrix [DecidableEq F] (m : ℕ) :
    Nat.card {M : Matrix (Fin m → F) (Fin m → F) F // IsMonomialMatrix M} =
      (Fintype.card F - 1) ^ (Fintype.card F ^ m) * (Fintype.card F ^ m).factorial := by
  classical
  rw [← Nat.card_congr (monomialMatrixEquiv F (ι := Fin m → F)), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_units, Fintype.card_perm, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

omit [Fintype F] in
/-- The map `(u, e) ↦ monomialEquiv u e` from `(ι → Fˣ) × Equiv.Perm ι` to linear automorphisms of
`ι → F` is injective. -/
theorem monomialEquiv_injective {ι : Type*} :
    Function.Injective (fun p : (ι → Fˣ) × Equiv.Perm ι ↦ monomialEquiv p.1 p.2) := by
  classical
  rintro ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ h
  have he : e₁ = e₂ := by
    ext i
    have hi := congrFun (LinearEquiv.congr_fun h (Pi.single i 1)) (e₁ i)
    simp only [monomialEquiv_apply, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at hi
    by_contra hne
    have hne' : e₂.symm (e₁ i) ≠ i := fun h0 ↦
      hne ((e₂.apply_symm_apply (e₁ i)).symm.trans (congrArg e₂ h0))
    rw [Pi.single_eq_of_ne hne', mul_zero] at hi
    exact (u₁ i).ne_zero hi
  subst he
  refine Prod.ext (funext fun i ↦ Units.ext ?_) rfl
  have hi := congrFun (LinearEquiv.congr_fun h (Pi.single i 1)) (e₁ i)
  simpa [monomialEquiv_apply] using hi

omit [Fintype F] in
/-- Bijection between `((ι → Fˣ) × Equiv.Perm ι)` and `monomialGroup F ι`. -/
def monomialGroupEquiv {ι : Type*} :
    ((ι → Fˣ) × Equiv.Perm ι) ≃ monomialGroup F ι :=
  Equiv.ofBijective
    (fun p ↦ ⟨monomialEquiv p.1 p.2, monomialEquiv_mem_monomialGroup p.1 p.2⟩)
    ⟨fun _ _ h ↦ monomialEquiv_injective F (congrArg Subtype.val h),
      fun ⟨_, hf⟩ ↦ by
        rcases mem_monomialGroup.mp hf with ⟨u, e, rfl⟩
        exact ⟨(u, e), rfl⟩⟩

/-- Finite-type instance on `monomialGroup F (Fin m → F)` transferred across
`monomialGroupEquiv`. -/
noncomputable local instance instFintypeMonomialGroup (m : ℕ) :
    Fintype (monomialGroup F (Fin m → F)) := by
  classical
  exact Fintype.ofEquiv _ (monomialGroupEquiv F)

/-- The number of monomial transformations of `Fin m → F` over `F` is $(q - 1)^n n!$ where
$q = |F|$ and $n = q^m$ (Section 4, proof of Theorem 8, p. 6). -/
theorem natCard_monomialGroup (m : ℕ) :
    Nat.card (monomialGroup F (Fin m → F)) =
      (Fintype.card F - 1) ^ (Fintype.card F ^ m) * (Fintype.card F ^ m).factorial := by
  classical
  rw [← Nat.card_congr (monomialGroupEquiv F (ι := Fin m → F)), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_units, Fintype.card_perm, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Any equivalence class under `AreEquivalentCodes F` on `(Fin m → F) → F` contains at most
$(q - 1)^n n! \cdot q^n$ codes where $q = |F|$ and $n = q^m$
(Section 4, proof of Theorem 8, p. 6). -/
theorem ncard_areEquivalentCodes_le (m : ℕ)
    (C₀ : Set ((Fin m → F) → F)) :
    {C : Set ((Fin m → F) → F) | AreEquivalentCodes F C₀ C}.ncard ≤
      (Fintype.card F - 1) ^ (Fintype.card F ^ m) * (Fintype.card F ^ m).factorial *
        Fintype.card F ^ (Fintype.card F ^ m) := by
  classical
  let act : (((Fin m → F) → F) × monomialGroup F (Fin m → F)) → Set ((Fin m → F) → F) :=
    fun p ↦ (fun c ↦ p.1 + (p.2 : ((Fin m → F) → F) ≃ₗ[F] ((Fin m → F) → F)) c) '' C₀
  have heq : {C : Set ((Fin m → F) → F) | AreEquivalentCodes F C₀ C} = Set.range act := by
    ext C
    simp only [Set.mem_ofPred_eq, areEquivalentCodes_def, Set.mem_range, Prod.exists, act]
    exact ⟨fun ⟨v, M, h⟩ ↦ ⟨v, M, h.symm⟩, fun ⟨v, M, h⟩ ↦ ⟨v, M, h.symm⟩⟩
  have h1 : (Set.range act).ncard ≤
      Nat.card (((Fin m → F) → F) × monomialGroup F (Fin m → F)) := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ])
  rw [heq]
  refine h1.trans ?_
  rw [Nat.card_prod, natCard_monomialGroup, Nat.card_eq_fintype_card, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm (Fintype.card F ^ (Fintype.card F ^ m))]

/-- Elementary factorial bound $k! \le k^k$ for all $k \in \mathbb{N}$. -/
theorem factorial_le_self_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    calc
      (k + 1) * k.factorial ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left (k + 1) ih
      _ ≤ (k + 1) * (k + 1) ^ k :=
        Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

/-- For $q \ge 2$, $m \ge 1$, and $n = q^m$, the equivalence class size bound satisfies the strict
inequality $(q - 1)^n n! \cdot q^n < q^{n(m + 2)}$ (Section 4, proof of Theorem 8, p. 6). -/
theorem equivClassBound_lt_pow {q m : ℕ} (hq : 2 ≤ q) :
    let n := q ^ m
    (q - 1) ^ n * n.factorial * q ^ n < q ^ (n * (m + 2)) := by
  dsimp only
  let n := q ^ m
  have hn_pos : 0 < n := Nat.pow_pos (by omega)
  have h1 : (q - 1) ^ n < q ^ n :=
    Nat.pow_lt_pow_left (by omega : q - 1 < q) (by omega : n ≠ 0)
  have h2 : n.factorial ≤ q ^ (m * n) := by
    calc
      n.factorial ≤ n ^ n := factorial_le_self_pow n
      _ = (q ^ m) ^ n := rfl
      _ = q ^ (m * n) := by rw [← pow_mul]
  have h3 : (q - 1) ^ n * n.factorial < q ^ n * q ^ (m * n) := by
    calc
      (q - 1) ^ n * n.factorial ≤ (q - 1) ^ n * q ^ (m * n) := Nat.mul_le_mul_left _ h2
      _ < q ^ n * q ^ (m * n) := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
  have h4 : (q - 1) ^ n * n.factorial * q ^ n < q ^ n * q ^ (m * n) * q ^ n :=
    Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by omega))
  have hpow : q ^ n * q ^ (m * n) * q ^ n = q ^ (n * (m + 2)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  rwa [hpow] at h4

/-- General quotient-transversal pigeonhole lemma: if `R` is a symmetric reflexive relation on a
finite set `X` such that every `R`-neighborhood in `X` has size at most `B`, then `X` contains a
pairwise `R`-unrelated subset `S ⊆ X` with `#X ≤ #S * B`. -/
theorem exists_pairwise_not_rel_subset {α : Type*} (R : α → α → Prop)
    [DecidableRel R] (hrefl : ∀ x, R x x) (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    (B : ℕ) (X : Finset α)
    (hB : ∀ x ∈ X, #(X.filter (fun y ↦ R x y)) ≤ B) :
    ∃ S ⊆ X, (S : Set α).Pairwise (fun x y ↦ ¬R x y) ∧ #X ≤ #S * B := by
  classical
  induction hn : #X using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    by_cases hne : X.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let E := X.filter (fun y ↦ R x y)
      let X' := X.filter (fun y ↦ ¬R x y)
      have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hx, hrefl x⟩
      have hcard_split : #X = #E + #X' :=
        (Finset.card_filter_add_card_filter_not (fun y ↦ R x y)).symm
      have hE_pos : 0 < #E := Finset.card_pos.mpr ⟨x, hxE⟩
      have hX'_lt : #X' < k := by omega
      have hB' : ∀ x' ∈ X', #(X'.filter (fun y ↦ R x' y)) ≤ B := by
        intro x' hx'
        refine (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.filter_subset _ X))).trans (hB x' (Finset.mem_filter.mp hx').1)
      obtain ⟨S', hS'_sub, hS'_pair, hS'_bound⟩ := ih #X' hX'_lt X' hB' rfl
      refine ⟨insert x S', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hx (hS'_sub.trans (Finset.filter_subset _ X))
      · rw [Finset.coe_insert]
        refine Set.Pairwise.insert hS'_pair fun y hy _ ↦ ?_
        have hy_not : ¬R x y := (Finset.mem_filter.mp (hS'_sub hy)).2
        exact ⟨hy_not, fun h ↦ hy_not (hsymm h)⟩
      · have hx_not_S' : x ∉ S' := fun hxS' ↦
          (Finset.mem_filter.mp (hS'_sub hxS')).2 (hrefl x)
        have hE_le : #E ≤ B := hB x hx
        rw [Finset.card_insert_of_notMem hx_not_S', add_mul, one_mul]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp [← hn]⟩

/-- From any finite family `X` of codes on `(Fin m → F) → F`, one can extract a subset `S ⊆ X` of
pairwise nonequivalent codes satisfying `#X ≤ #S * ((q - 1)^n * n! * q^n)`. -/
theorem exists_pairwise_not_areEquivalentCodes_subset {m : ℕ}
    (X : Finset (Set ((Fin m → F) → F))) :
    ∃ S ⊆ X,
      (S : Set (Set ((Fin m → F) → F))).Pairwise (fun C₁ C₂ ↦ ¬AreEquivalentCodes F C₁ C₂) ∧
      #X ≤ #S * ((Fintype.card F - 1) ^ (Fintype.card F ^ m) *
        (Fintype.card F ^ m).factorial * Fintype.card F ^ (Fintype.card F ^ m)) := by
  classical
  refine exists_pairwise_not_rel_subset (AreEquivalentCodes F)
    (areEquivalentCodes_refl F) (fun _ _ ↦ areEquivalentCodes_symm) _ X ?_
  intro C₀ _
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard ?_).trans (ncard_areEquivalentCodes_le F m C₀)
  intro C hC
  rw [Finset.mem_coe, Finset.mem_filter] at hC
  exact hC.2

/-- Translating each chosen transversal representative in
`exists_pairwise_not_areEquivalentCodes_subset` yields a family `S` of pairwise nonequivalent
codes each containing `0`, satisfying the same cardinality lower bound
`#X ≤ #S * ((q - 1)^n * n! * q^n)`. -/
theorem exists_pairwise_not_areEquivalentCodes_zero_mem_subset {m : ℕ}
    (X : Finset (Set ((Fin m → F) → F))) (hX_ne : ∀ C ∈ X, C.Nonempty) :
    ∃ S : Finset (Set ((Fin m → F) → F)),
      (∀ C' ∈ S, (0 : (Fin m → F) → F) ∈ C' ∧ ∃ C ∈ X, AreEquivalentCodes F C C') ∧
      (S : Set (Set ((Fin m → F) → F))).Pairwise (fun C₁ C₂ ↦ ¬AreEquivalentCodes F C₁ C₂) ∧
      #X ≤ #S * ((Fintype.card F - 1) ^ (Fintype.card F ^ m) *
        (Fintype.card F ^ m).factorial * Fintype.card F ^ (Fintype.card F ^ m)) := by
  classical
  obtain ⟨S₀, hS₀_sub, hS₀_pair, hS₀_bound⟩ :=
    exists_pairwise_not_areEquivalentCodes_subset F X
  have hchoose : ∀ C : S₀,
      ∃ C' : Set ((Fin m → F) → F), AreEquivalentCodes F C.1 C' ∧ (0 : (Fin m → F) → F) ∈ C' :=
    fun C ↦ exists_areEquivalentCodes_zero_mem (hX_ne C.1 (hS₀_sub C.2))
  let f : S₀ → Set ((Fin m → F) → F) := fun C ↦ Classical.choose (hchoose C)
  have hf_spec : ∀ C : S₀, AreEquivalentCodes F C.1 (f C) ∧ (0 : (Fin m → F) → F) ∈ f C :=
    fun C ↦ Classical.choose_spec (hchoose C)
  have hf_inj : Function.Injective f := by
    intro C₁ C₂ hEq
    by_contra hne
    have hne_val : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
    have heq₁ : AreEquivalentCodes F C₁.1 (f C₁) := (hf_spec C₁).1
    have heq₂ : AreEquivalentCodes F C₂.1 (f C₁) := hEq ▸ (hf_spec C₂).1
    exact hS₀_pair C₁.2 C₂.2 hne_val
      (areEquivalentCodes_trans heq₁ (areEquivalentCodes_symm heq₂))
  refine ⟨S₀.attach.image f, ?_, ?_, ?_⟩
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, _, rfl⟩
    exact ⟨(hf_spec C).2, C.1, hS₀_sub C.2, (hf_spec C).1⟩
  · intro C'₁ hC'₁ C'₂ hC'₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC'₁) with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC'₂) with ⟨C₂, _, rfl⟩
    have hne_C : C₁.1 ≠ C₂.1 := fun h ↦ hne (by rw [Subtype.ext h])
    intro heq'
    exact hS₀_pair C₁.2 C₂.2 hne_C
      (areEquivalentCodes_trans (hf_spec C₁).1
        (areEquivalentCodes_trans heq' (areEquivalentCodes_symm (hf_spec C₂).1)))
  · rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]

end MonomialAndEquivalence

end Papers.arxiv_2111_00774

end
