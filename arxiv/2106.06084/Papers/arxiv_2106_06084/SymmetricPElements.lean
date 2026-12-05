module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06084.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Symmetric Group $p$-Elements and the Combinatorial Formula $u_n = h_n / n!$

This module formalizes the combinatorial interpretation of the Artin–Hasse exponential
coefficients $u_n = h_n / n!$ from Section 1 of Matthew Schmidt, *A determinant of the
Artin-Hasse exponential coefficients* (`arXiv:2106.06084v1`), proved under standard Lean axioms.

For a prime $p$, $h_n$ (`pElementCount p n`) counts the $p$-elements in the symmetric group
$S_n = \mathrm{Perm}(\mathrm{Fin}\;n)$. Decomposing $p$-elements in $S_{n+1}$ according to the
length $p^k$ of the cycle containing $n$ yields the recursion
$$h_{n+1} = \sum_{k=0}^{\lfloor \log_p(n+1) \rfloor} \frac{n!}{(n + 1 - p^k)!}\, h_{n + 1 - p^k},$$
which matches the recurrence for $n! \, u_n$ and gives $u_n = h_n / n!$.

## Main declarations

* `Papers.arxiv_2106_06084.isPElement_iff_orderOf_eq_pow_log`,
  `Papers.arxiv_2106_06084.isPElement_iff_exists_pow_eq_one`: characterizations of `IsPElement p`
  on finite types.
* `Papers.arxiv_2106_06084.isPElement_one`, `Papers.arxiv_2106_06084.IsPElement.conj`,
  `Papers.arxiv_2106_06084.isPElement_extendDomain_iff`: structural closure properties of
  `IsPElement p`.
* `Papers.arxiv_2106_06084.pElementCount_zero`: base count $h_0 = 1$.
* `Papers.arxiv_2106_06084.artinHasseU_eq_pElementCount_div_factorial`: the identity
  $u_n = h_n / n!$ for every prime $p$ and $n \in \mathbb{N}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_06084

open scoped Finset

/-- Characterization of `IsPElement` via `Nat.log`: for every `p : ℕ` and every permutation `σ` on
a finite type, `σ` is a `p`-element if and only if `orderOf σ = p ^ Nat.log p (orderOf σ)`. -/
theorem isPElement_iff_orderOf_eq_pow_log {p : ℕ} {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    IsPElement p σ ↔ orderOf σ = p ^ Nat.log p (orderOf σ) := by
  rw [isPElement_def]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨Nat.log p (orderOf σ), h⟩⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  rcases lt_trichotomy p 1 with hp0 | rfl | hp1
  · have hpz : p = 0 := by omega
    subst hpz
    rcases k with _ | k
    · simp only [Nat.log_zero_left, pow_zero] at hk ⊢; exact hk
    · rw [zero_pow (Nat.succ_ne_zero k)] at hk; omega
  · simp only [Nat.log_one_left, pow_zero, one_pow] at hk ⊢; exact hk
  · rw [hk, Nat.log_pow hp1]

/-- A permutation `σ` is a `p`-element (for prime `p`) if and only if
`σ ^ p ^ k = 1` for some `k : ℕ`. -/
theorem isPElement_iff_exists_pow_eq_one {p : ℕ} (hp : p.Prime) {α : Type*}
    (σ : Equiv.Perm α) :
    IsPElement p σ ↔ ∃ k : ℕ, σ ^ p ^ k = 1 := by
  rw [isPElement_def]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ pow_orderOf_eq_one σ⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨m, hm⟩

/-- The identity permutation is always a $p$-element ($1 = p^0$). -/
theorem isPElement_one (p : ℕ) {α : Type*} : IsPElement p (1 : Equiv.Perm α) :=
  Group.isPElement_one p

/-- Conjugation preserves `IsPElement`. -/
theorem IsPElement.conj {p : ℕ} {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsPElement p σ) : IsPElement p (τ * σ * τ⁻¹) :=
  let ⟨k, hk⟩ := (isPElement_def p σ).mp hσ
  (isPElement_def p _).mpr
    ⟨k, (orderOf_injective (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective σ).trans hk⟩

/-- Extending the domain of a permutation preserves `IsPElement`. -/
theorem isPElement_extendDomain_iff {p : ℕ} {α β : Type*}
    {P : β → Prop} [DecidablePred P] (e : α ≃ Subtype P) {σ : Equiv.Perm α} :
    IsPElement p (σ.extendDomain e) ↔ IsPElement p σ := by
  simp only [isPElement_def, ← Equiv.Perm.extendDomainHom_apply,
    orderOf_injective (Equiv.Perm.extendDomainHom e) (Equiv.Perm.extendDomainHom_injective e)]

/-- In $S_0$, the unique permutation is the identity, so $h_0 = 1$. -/
@[simp]
theorem pElementCount_zero (p : ℕ) : pElementCount p 0 = 1 := by
  rw [pElementCount_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))).filter (IsPElement p) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.card_singleton]

/-- At `0 : ℤ`, `pElementCountInt p 0 = 1`. -/
@[simp]
theorem pElementCountInt_zero (p : ℕ) : pElementCountInt p 0 = 1 := by
  simpa using pElementCountInt_natCast p 0

section OrbitDecomposition

private def lastCycleList {n L : ℕ} (f : Fin (L - 1) ↪ Fin n) : List (Fin (n + 1)) :=
  Fin.last n :: List.ofFn (fun i : Fin (L - 1) ↦ (f i).castSucc)

private lemma length_lastCycleList {n L : ℕ} (hL : 1 ≤ L) (f : Fin (L - 1) ↪ Fin n) :
    (lastCycleList f).length = L := by simp [lastCycleList]; omega

private lemma nodup_lastCycleList {n L : ℕ} (f : Fin (L - 1) ↪ Fin n) :
    (lastCycleList f).Nodup := by
  rw [lastCycleList, List.nodup_cons, List.nodup_ofFn]
  refine ⟨?_, fun i j hij ↦ f.injective (Fin.castSucc_injective n hij)⟩
  rw [List.mem_ofFn]
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last (f i) hi

private lemma last_mem_lastCycleList {n L : ℕ} (f : Fin (L - 1) ↪ Fin n) :
    Fin.last n ∈ lastCycleList f :=
  List.mem_cons_self

private def lastCycleCompl {n L : ℕ} (f : Fin (L - 1) ↪ Fin n) : Finset (Fin (n + 1)) :=
  Finset.univ \ (lastCycleList f).toFinset

private lemma card_lastCycleCompl {n L : ℕ} (hL1 : 1 ≤ L) (f : Fin (L - 1) ↪ Fin n) :
    (lastCycleCompl f).card = n + 1 - L := by
  rw [lastCycleCompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup (nodup_lastCycleList f), length_lastCycleList hL1]

private def lastCycleComplEquiv {n L : ℕ} (hL1 : 1 ≤ L) (f : Fin (L - 1) ↪ Fin n) :
    Fin (n + 1 - L) ≃ {x : Fin (n + 1) // x ∈ lastCycleCompl f} :=
  ((lastCycleCompl f).orderIsoOfFin (card_lastCycleCompl hL1 f)).toEquiv

private def buildPerm {n L : ℕ} (hL1 : 1 ≤ L)
    (f : Fin (L - 1) ↪ Fin n) (τ : Equiv.Perm (Fin (n + 1 - L))) : Equiv.Perm (Fin (n + 1)) :=
  (lastCycleList f).formPerm * τ.extendDomain (lastCycleComplEquiv hL1 f)

private lemma disjoint_lastCycle_extendDomain {n L : ℕ} (hL1 : 1 ≤ L)
    (f : Fin (L - 1) ↪ Fin n) (τ : Equiv.Perm (Fin (n + 1 - L))) :
    Equiv.Perm.Disjoint (lastCycleList f).formPerm
      (τ.extendDomain (lastCycleComplEquiv hL1 f)) := by
  intro x
  by_cases hx : x ∈ (lastCycleList f).toFinset
  · right
    exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [lastCycleCompl, hx])
  · left
    exact List.formPerm_apply_of_notMem (List.mem_toFinset.not.mp hx)

private lemma cycleOf_last_buildPerm {n L : ℕ} (hL1 : 1 ≤ L)
    (f : Fin (L - 1) ↪ Fin n) (τ : Equiv.Perm (Fin (n + 1 - L))) :
    (buildPerm hL1 f τ).cycleOf (Fin.last n) = (lastCycleList f).formPerm := by
  have hdisj := disjoint_lastCycle_extendDomain hL1 f τ
  have hfix : τ.extendDomain (lastCycleComplEquiv hL1 f) (Fin.last n) = Fin.last n :=
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [lastCycleCompl, last_mem_lastCycleList])
  rw [buildPerm, Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hdisj.commute _ hfix]
  by_cases hL2 : 2 ≤ L
  · have hlen : 2 ≤ (lastCycleList f).length := by rw [length_lastCycleList hL1]; exact hL2
    refine (List.isCycle_formPerm (nodup_lastCycleList f) hlen).cycleOf_eq ?_
    rwa [List.formPerm_apply_mem_ne_self_iff _ (nodup_lastCycleList f) _ (last_mem_lastCycleList f)]
  · obtain rfl : L = 1 := by omega
    have hsing : lastCycleList f = [Fin.last n] := by simp [lastCycleList]
    rw [hsing, List.formPerm_singleton, Equiv.Perm.cycleOf_one]

private lemma orderOf_formPerm_lastCycleList {n L : ℕ} (hL1 : 1 ≤ L)
    (f : Fin (L - 1) ↪ Fin n) :
    orderOf (lastCycleList f).formPerm = L := by
  by_cases hL2 : 2 ≤ L
  · have hlen : 2 ≤ (lastCycleList f).length := by rw [length_lastCycleList hL1]; exact hL2
    rw [(List.isCycle_formPerm (nodup_lastCycleList f) hlen).orderOf,
      List.support_formPerm_of_nodup _ (nodup_lastCycleList f),
      List.toFinset_card_of_nodup (nodup_lastCycleList f), length_lastCycleList hL1]
    intro x hx; rw [hx, List.length_singleton] at hlen; omega
  · obtain rfl : L = 1 := by omega
    have hsing : lastCycleList f = [Fin.last n] := by simp [lastCycleList]
    rw [hsing, List.formPerm_singleton, orderOf_one]

private lemma lcm_pow_self (p a b : ℕ) : Nat.lcm (p ^ a) (p ^ b) = p ^ max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact Nat.lcm_eq_right (Nat.pow_dvd_pow p hab)
  · rw [max_eq_left hba]; exact Nat.lcm_eq_left (Nat.pow_dvd_pow p hba)

private lemma isPElement_buildPerm {p n L : ℕ} (hL1 : 1 ≤ L)
    (hLp : ∃ k, L = p ^ k) (f : Fin (L - 1) ↪ Fin n) {τ : Equiv.Perm (Fin (n + 1 - L))}
    (hτ : IsPElement p τ) :
    IsPElement p (buildPerm hL1 f τ) := by
  rcases hLp with ⟨k, hk⟩
  obtain ⟨m, hm⟩ :=
    (isPElement_def p _).mp ((isPElement_extendDomain_iff (lastCycleComplEquiv hL1 f)).mpr hτ)
  have hord_c : orderOf (lastCycleList f).formPerm = p ^ k := by
    rw [orderOf_formPerm_lastCycleList hL1 f, hk]
  exact (isPElement_def p _).mpr ⟨max k m, by
    rw [buildPerm, (disjoint_lastCycle_extendDomain hL1 f τ).orderOf, hord_c, hm, lcm_pow_self]⟩

private lemma formPerm_lastCycleList_pow_last {n L : ℕ} (hL1 : 1 ≤ L)
    (f : Fin (L - 1) ↪ Fin n) (i : Fin (L - 1)) :
    ((lastCycleList f).formPerm ^ ((i : ℕ) + 1)) (Fin.last n) = (f i).castSucc := by
  have hi : (i : ℕ) + 1 < L := by have := i.2; omega
  have hnd := nodup_lastCycleList f
  rw [lastCycleList, List.formPerm_pow_apply_head _ _ hnd ((i : ℕ) + 1)]
  have hlen := length_lastCycleList hL1 f
  simp [lastCycleList] at hlen
  simp [hlen, Nat.mod_eq_of_lt hi]

private lemma buildPerm_injective {n L : ℕ} (hL1 : 1 ≤ L) :
    Function.Injective
      (fun pair : (Fin (L - 1) ↪ Fin n) × Equiv.Perm (Fin (n + 1 - L)) ↦
        buildPerm hL1 pair.1 pair.2) := by
  rintro ⟨f₁, τ₁⟩ ⟨f₂, τ₂⟩ heq
  have hcyc : (lastCycleList f₁).formPerm = (lastCycleList f₂).formPerm := by
    have := congr_arg (fun σ ↦ σ.cycleOf (Fin.last n)) heq
    rwa [cycleOf_last_buildPerm, cycleOf_last_buildPerm] at this
  have hf : f₁ = f₂ := by
    apply DFunLike.ext
    intro i
    have hcs : (f₁ i).castSucc = (f₂ i).castSucc := by
      rw [← formPerm_lastCycleList_pow_last hL1 f₁ i,
        ← formPerm_lastCycleList_pow_last hL1 f₂ i, hcyc]
    exact Fin.castSucc_injective n hcs
  subst hf
  have hτ_ext : τ₁.extendDomain (lastCycleComplEquiv hL1 f₁) =
      τ₂.extendDomain (lastCycleComplEquiv hL1 f₁) := mul_left_cancel heq
  rw [Equiv.Perm.extendDomainHom_injective (lastCycleComplEquiv hL1 f₁) hτ_ext]

private lemma exists_buildPerm_of_orderOf_cycleOf {p n L : ℕ} (hp : p.Prime)
    (hL1 : 1 ≤ L) {σ : Equiv.Perm (Fin (n + 1))}
    (hσp : IsPElement p σ) (hσL : orderOf (σ.cycleOf (Fin.last n)) = L) :
    ∃ (f : Fin (L - 1) ↪ Fin n) (τ : Equiv.Perm (Fin (n + 1 - L))),
      IsPElement p τ ∧ buildPerm hL1 f τ = σ := by
  set x₀ : Fin (n + 1) := Fin.last n
  set c : Equiv.Perm (Fin (n + 1)) := σ.cycleOf x₀
  have hc_pow_ne : ∀ i : Fin (L - 1), (σ ^ ((i : ℕ) + 1)) x₀ ≠ x₀ := by
    intro i hfix
    have hi_lt : (i : ℕ) + 1 < L := by have := i.2; omega
    have hx_ne : σ x₀ ≠ x₀ := fun hx ↦ by
      have hc1 : c = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hx
      rw [hc1, orderOf_one] at hσL; omega
    have hcyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf σ hx_ne
    rw [← Equiv.Perm.cycleOf_pow_apply_self σ x₀] at hfix
    have hc_pow1 : c ^ ((i : ℕ) + 1) = 1 :=
      (hcyc.pow_eq_one_iff' (by simpa [c] using hx_ne)).mpr hfix
    have hdvd : orderOf c ∣ (i : ℕ) + 1 := orderOf_dvd_of_pow_eq_one hc_pow1
    rw [hσL] at hdvd
    exact Nat.not_dvd_of_pos_of_lt (by omega) hi_lt hdvd
  let fFun : Fin (L - 1) → Fin n := fun i ↦
    ⟨((σ ^ ((i : ℕ) + 1)) x₀).1, by
      have hne := hc_pow_ne i
      have hlt := ((σ ^ ((i : ℕ) + 1)) x₀).2
      have hval_ne : ((σ ^ ((i : ℕ) + 1)) x₀).1 ≠ n := fun hv ↦ hne (Fin.ext hv)
      omega⟩
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    have hval : (fFun i).1 = (fFun j).1 := congr_arg Fin.val hij
    dsimp only [fFun] at hval
    have hpt : (c ^ ((i : ℕ) + 1)) x₀ = (c ^ ((j : ℕ) + 1)) x₀ := by
      rw [Equiv.Perm.cycleOf_pow_apply_self, Equiv.Perm.cycleOf_pow_apply_self]
      exact Fin.ext hval
    have hx_ne : σ x₀ ≠ x₀ := fun hx ↦ by
      have hc1 : c = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hx
      rw [hc1, orderOf_one] at hσL
      have := i.2; omega
    have hcyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf σ hx_ne
    have hc_eq : c ^ ((i : ℕ) + 1) = c ^ ((j : ℕ) + 1) :=
      hcyc.pow_eq_pow_iff.mpr ⟨x₀, by simpa [c] using hx_ne, hpt⟩
    have hi_lt : (i : ℕ) + 1 < orderOf c := by rw [hσL]; have := i.2; omega
    have hj_lt : (j : ℕ) + 1 < orderOf c := by rw [hσL]; have := j.2; omega
    have hmod := pow_inj_mod.mp hc_eq
    rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
    exact Fin.ext (by omega)
  let f : Fin (L - 1) ↪ Fin n := ⟨fFun, hf_inj⟩
  have htoList_of_ne : σ x₀ ≠ x₀ → lastCycleList f = σ.toList x₀ := fun hx ↦ by
    have hcard : c.support.card = L := by rw [← (Equiv.Perm.isCycle_cycleOf σ hx).orderOf, hσL]
    refine List.ext_getElem (by rw [length_lastCycleList hL1 f, Equiv.Perm.length_toList, hcard])
      fun m hm₁ hm₂ ↦ ?_
    rw [Equiv.Perm.getElem_toList]
    rcases m with _ | m
    · simp [lastCycleList, x₀]
    · simp only [lastCycleList, List.getElem_cons_succ, List.getElem_ofFn]; ext; rfl
  have hlist_formPerm : (lastCycleList f).formPerm = c := by
    by_cases hx : σ x₀ = x₀
    · have hc1 : c = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hx
      obtain rfl : L = 1 := by rw [← hσL, hc1, orderOf_one]
      have hsing : lastCycleList f = [x₀] := by simp [lastCycleList, x₀]
      rw [hsing, List.formPerm_singleton, hc1]
    · rw [htoList_of_ne hx, Equiv.Perm.formPerm_toList]
  let rem : Equiv.Perm (Fin (n + 1)) := c⁻¹ * σ
  have hrem_fix_list : ∀ y ∈ lastCycleList f, rem y = y := by
    intro y hy
    by_cases hx : σ x₀ = x₀
    · have hc1 : c = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hx
      obtain rfl : L = 1 := by rw [← hσL, hc1, orderOf_one]
      have hy_eq : y = x₀ := by simpa [lastCycleList, x₀] using hy
      simp [rem, hc1, hy_eq, hx]
    · rw [htoList_of_ne hx, Equiv.Perm.mem_toList_iff] at hy
      have hcy : c y = σ y := hy.1.cycleOf_apply
      change c.symm (σ y) = y
      rw [← hcy, c.symm_apply_apply]
  have hrem_mem_compl : ∀ y, rem y ∈ lastCycleCompl f ↔ y ∈ lastCycleCompl f := by
    intro y
    simp only [lastCycleCompl, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun hnot hy ↦ hnot (by rwa [hrem_fix_list y hy]),
      fun hnot hry ↦ hnot (by rwa [← rem.injective (hrem_fix_list (rem y) hry)])⟩
  let e := lastCycleComplEquiv hL1 f
  let τ : Equiv.Perm (Fin (n + 1 - L)) := e.permCongr.symm (rem.subtypePerm hrem_mem_compl)
  have hτ_ext : τ.extendDomain e = rem := by
    apply Equiv.Perm.ext; intro y
    by_cases hy : y ∈ lastCycleCompl f
    · conv_lhs => rw [show y = e (e.symm ⟨y, hy⟩) by simp]
      rw [Equiv.Perm.extendDomain_apply_image]; simp [τ]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hy]
      simp only [lastCycleCompl, Finset.mem_sdiff, Finset.mem_univ, true_and,
        List.mem_toFinset, not_not] at hy
      exact (hrem_fix_list y hy).symm
  have hbuild : buildPerm hL1 f τ = σ := by rw [buildPerm, hlist_formPerm, hτ_ext]; simp [rem]
  have hτ_p : IsPElement p τ := by
    obtain ⟨M, hM⟩ := (isPElement_def p σ).mp hσp
    rw [← hbuild, buildPerm, (disjoint_lastCycle_extendDomain hL1 f τ).orderOf] at hM
    have hdvd : orderOf (τ.extendDomain e) ∣ p ^ M := hM ▸ Nat.dvd_lcm_right _ _
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact (isPElement_extendDomain_iff e).mp ((isPElement_def p (τ.extendDomain e)).mpr ⟨r, hr⟩)
  exact ⟨f, τ, hτ_p, hbuild⟩

private lemma card_pElements_with_last_cycle_len {p n L : ℕ} (hp : p.Prime)
    (hL1 : 1 ≤ L) (hLp : ∃ k, L = p ^ k) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
        (fun σ ↦ IsPElement p σ ∧ orderOf (σ.cycleOf (Fin.last n)) = L)).card =
      n.descFactorial (L - 1) * pElementCount p (n + 1 - L) := by
  let dom : Finset ((Fin (L - 1) ↪ Fin n) × Equiv.Perm (Fin (n + 1 - L))) :=
    Finset.univ ×ˢ ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1 - L)))).filter (IsPElement p))
  let target : Finset (Equiv.Perm (Fin (n + 1))) :=
    (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
      (fun σ ↦ IsPElement p σ ∧ orderOf (σ.cycleOf (Fin.last n)) = L)
  have hbij : dom.card = target.card := by
    refine Finset.card_bij (fun pair _ ↦ buildPerm hL1 pair.1 pair.2) ?_ ?_ ?_
    · rintro ⟨f, τ⟩ hmem
      simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isPElement_buildPerm hL1 hLp f hmem, by
        rw [cycleOf_last_buildPerm, orderOf_formPerm_lastCycleList hL1]⟩
    · rintro ⟨f₁, τ₁⟩ _ ⟨f₂, τ₂⟩ _ heq; exact buildPerm_injective hL1 heq
    · intro σ hσ
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨f, τ, hτ, rfl⟩ := exists_buildPerm_of_orderOf_cycleOf hp hL1 hσ.1 hσ.2
      exact ⟨(f, τ), by simp [dom, hτ], rfl⟩
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, ← pElementCount_def]

private lemma pElementCount_succ_rec {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pElementCount p (n + 1) =
      ∑ k ∈ Finset.range (Nat.log p (n + 1) + 1),
        n.descFactorial (p ^ k - 1) * pElementCount p (n + 1 - p ^ k) := by
  let S : Finset (Equiv.Perm (Fin (n + 1))) :=
    (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter (IsPElement p)
  have hmaps : ∀ σ ∈ S,
      Nat.log p (orderOf (σ.cycleOf (Fin.last n))) ∈ Finset.range (Nat.log p (n + 1) + 1) := by
    intro σ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨M, hM⟩ := (isPElement_def p σ).mp hσ
    have hdvd : orderOf (σ.cycleOf (Fin.last n)) ∣ p ^ M :=
      hM ▸ Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ (Fin.last n)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hle : p ^ k ≤ n + 1 := by
      rw [← hk]
      by_cases hx : σ (Fin.last n) = Fin.last n
      · rw [(Equiv.Perm.cycleOf_eq_one_iff σ).mpr hx, orderOf_one]; omega
      · rw [(Equiv.Perm.isCycle_cycleOf σ hx).orderOf]
        exact le_trans (Finset.card_le_univ _) (by simp)
    rw [Finset.mem_range, Nat.lt_succ_iff, hk, Nat.log_pow hp.one_lt]
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle
  rw [pElementCount_def]
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : S.filter (fun σ ↦ Nat.log p (orderOf (σ.cycleOf (Fin.last n))) = k) =
      (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
        (fun σ ↦ IsPElement p σ ∧ orderOf (σ.cycleOf (Fin.last n)) = p ^ k) := by
    ext σ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hσ, hlog⟩ ↦ ⟨hσ, ?_⟩, fun ⟨hσ, hord⟩ ↦ ⟨hσ, by rw [hord, Nat.log_pow hp.one_lt]⟩⟩
    obtain ⟨M, hM⟩ := (isPElement_def p σ).mp hσ
    have hdvd : orderOf (σ.cycleOf (Fin.last n)) ∣ p ^ M :=
      hM ▸ Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ (Fin.last n)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [hj, Nat.log_pow hp.one_lt] at hlog
    rw [hj, hlog]
  rw [hfib, card_pElements_with_last_cycle_len hp (Nat.one_le_pow k p hp.pos) ⟨k, rfl⟩]

end OrbitDecomposition

private lemma constantCoeff_artinHasseExp_eq_one (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseExp p) = 1 := by
  rw [artinHasseExp_def, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℚ) (constantCoeff_artinHasseLog p) 0]
  simp

private lemma X_mul_derivative_artinHasseLog {p : ℕ} (hp : 1 < p) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseLog p) =
      Dwork.primePowIndicator p := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      Dwork.constantCoeff_primePowIndicator]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_artinHasseLog,
      Dwork.coeff_primePowIndicator]
    by_cases hpow : p ^ Nat.log p (k + 1) = k + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, Nat.succ_ne_zero k, hpow⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.succ_ne_zero k, hpow⟩ h]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      exact inv_mul_cancel₀ hne
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hpow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hpow, zero_mul]

private lemma artinHasseU_eq_dworkCoeff {p : ℕ} (hp : 1 < p) (n : ℕ) :
    artinHasseU p n = Dwork.artinHasseCoeff p n := by
  have hexp : artinHasseExp p = Dwork.artinHasseSeries p := by
    apply Dwork.eq_of_X_mul_derivative_eq (A := Dwork.primePowIndicator p)
    · exact Dwork.constantCoeff_primePowIndicator p
    · have hsubst : PowerSeries.HasSubst (artinHasseLog p) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseLog p)
      rw [artinHasseExp_def, PowerSeries.derivative_subst hsubst, PowerSeries.derivative_exp]
      calc
        (PowerSeries.X : PowerSeries ℚ) *
            ((PowerSeries.exp ℚ).subst (artinHasseLog p) *
              PowerSeries.derivative (artinHasseLog p)) =
          ((PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseLog p)) *
            (PowerSeries.exp ℚ).subst (artinHasseLog p) := by ring
        _ = Dwork.primePowIndicator p * (PowerSeries.exp ℚ).subst (artinHasseLog p) := by
          rw [X_mul_derivative_artinHasseLog hp]
    · exact Dwork.X_mul_derivative_artinHasseSeries hp
    · rw [constantCoeff_artinHasseExp_eq_one, Dwork.constantCoeff_artinHasseSeries]
  rw [artinHasseU_def, hexp, Dwork.coeff_artinHasseSeries]

private lemma artinHasseU_rec_finset_aux {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    artinHasseU p n =
      (1 / (n : ℚ)) * ∑ i ∈ Finset.range (Nat.log p n + 1), artinHasseU p (n - p ^ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [artinHasseU_eq_dworkCoeff hp (k + 1), Dwork.artinHasseCoeff_succ hp k]
  have hsum :
      (∑ m ∈ Finset.range (k + 2),
        if p ^ m ≤ k + 1 then Dwork.artinHasseCoeff p (k + 1 - p ^ m) else 0) =
      ∑ i ∈ Finset.range (Nat.log p (k + 1) + 1), artinHasseU p (k + 1 - p ^ i) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (k + 2)).filter (fun m ↦ p ^ m ≤ k + 1) =
        Finset.range (Nat.log p (k + 1) + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [← Nat.le_log_iff_pow_le hp (by omega)]
      have hlt : Nat.log p (k + 1) < p ^ Nat.log p (k + 1) := Nat.lt_pow_self hp
      have hle : p ^ Nat.log p (k + 1) ≤ k + 1 := Nat.pow_log_le_self p (by omega)
      omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun i _ ↦ (artinHasseU_eq_dworkCoeff hp _).symm
  rw [hsum, Nat.cast_add, Nat.cast_one]; ring

/-- **Combinatorial formula for the Artin–Hasse coefficients**: for every prime $p$ and
$n \in \mathbb{N}$, $u_n = h_n / n!$ where $h_n$ (`pElementCount p n`) is the number of
$p$-elements in $S_n$. -/
theorem artinHasseU_eq_pElementCount_div_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    artinHasseU p n = (pElementCount p n : ℚ) / (n.factorial : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · have hu0 : artinHasseU p 0 = 1 := by
        rw [artinHasseU_def, PowerSeries.coeff_zero_eq_constantCoeff,
          constantCoeff_artinHasseExp_eq_one]
      rw [hu0, pElementCount_zero]
      norm_num
    · rw [artinHasseU_rec_finset_aux hp.one_lt (by omega), pElementCount_succ_rec hp n,
        Nat.cast_sum, Finset.mul_sum]
      have hrhs : (∑ x ∈ Finset.range (Nat.log p (n + 1) + 1),
            ((n.descFactorial (p ^ x - 1) * pElementCount p (n + 1 - p ^ x) : ℕ) : ℚ)) /
            ((n + 1).factorial : ℚ) =
          ∑ x ∈ Finset.range (Nat.log p (n + 1) + 1),
            ((n.descFactorial (p ^ x - 1) * pElementCount p (n + 1 - p ^ x) : ℕ) : ℚ) /
              ((n + 1).factorial : ℚ) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hrhs]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_log_iff_pow_le hp.one_lt (by omega)] at hk
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      rw [ih (n + 1 - p ^ k) (by omega)]
      have hsub_eq : n - (p ^ k - 1) = n + 1 - p ^ k := by omega
      have hfac : (n + 1 - p ^ k).factorial * n.descFactorial (p ^ k - 1) = n.factorial :=
        hsub_eq ▸ Nat.factorial_mul_descFactorial (by omega)
      have hfac_succ : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hdesc_ne : (n.descFactorial (p ^ k - 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : p ^ k - 1 ≤ n)).ne'
      have hrem_ne : ((n + 1 - p ^ k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hfac_q : (n.factorial : ℚ) =
          ((n + 1 - p ^ k).factorial : ℚ) * (n.descFactorial (p ^ k - 1) : ℚ) := by
        exact_mod_cast hfac.symm
      rw [hfac_succ, hfac_q, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hdesc_ne, hrem_ne, hn1_ne]

end Papers.arxiv_2106_06084

end
