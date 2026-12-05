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
# Nearly Analytic Powers of Maximal Ideals in $\mathfrak{A}$

This module formalizes Theorem 3.12 (`main.tex:299-304`) of Béchir Amri, *On the structure of the
ring of integer-valued entire functions* (`arXiv:2110.12872`), showing that $\mathfrak{A}$
(`Papers.arxiv_2110_12872.IntValuedEntire`) is nearly analytic: the powers $(M^n)_{n \in
\mathbb{N}}$ of any maximal ideal $M$ form a strictly descending chain, and their intersection
$P^* = \bigcap_{n=1}^\infty M^n$ (identified with `⨅ n : ℕ, M ^ n` via `iInf_pow_eq_iInf_pos`)
is the greatest non-maximal prime ideal contained in $M$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.iInf_pow_eq_iInf_pos`, `IntValuedEntire.iInf_pow_eq_iInf_succ`
* `IntValuedEntire.strictAnti_pow_of_isMaximal`
* `IntValuedEntire.pairwise_ne_pow_of_isMaximal`
* `IntValuedEntire.isPrime_iInf_pow_of_isMaximal`
* `IntValuedEntire.isGreatest_iInf_pow_nonmaximal_prime`

## Source correspondence

Corresponds to Theorem 3.12 (`main.tex:299-304`) of `arXiv:2110.12872`:
* Theorem 3.12(i) (`main.tex:301-302`): `IntValuedEntire.strictAnti_pow_of_isMaximal`,
  `IntValuedEntire.pairwise_ne_pow_of_isMaximal`.
* Theorem 3.12(ii) (`main.tex:303`): `IntValuedEntire.iInf_pow_eq_iInf_pos`,
  `IntValuedEntire.isPrime_iInf_pow_of_isMaximal`,
  `IntValuedEntire.isGreatest_iInf_pow_nonmaximal_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section NearlyAnalyticPowers

/-- For any ideal $M$ of $\mathfrak{A}$, the infimum $\bigcap_{n \in \mathbb{N}} M^n$ coincides
with $\bigcap_{n \ge 1} M^n$ (matching $P^* = \bigcap_{n=1}^\infty M^n$ in Theorem 3.12(ii) of
`arXiv:2110.12872`). -/
theorem iInf_pow_eq_iInf_pos (M : Ideal IntValuedEntire) :
    (⨅ n : ℕ, M ^ n) = ⨅ (n : ℕ) (_ : 0 < n), M ^ n := by
  refine le_antisymm (le_iInf fun n ↦ le_iInf fun _ ↦ iInf_le _ n) ?_
  refine le_iInf fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k => exact iInf_le_of_le (k + 1) (iInf_le_of_le (Nat.succ_pos k) le_rfl)

/-- For any ideal $M$ of $\mathfrak{A}$, $\bigcap_{n \in \mathbb{N}} M^n$ equals
$\bigcap_{n \in \mathbb{N}} M^{n+1}$. -/
theorem iInf_pow_eq_iInf_succ (M : Ideal IntValuedEntire) :
    (⨅ n : ℕ, M ^ n) = ⨅ n : ℕ, M ^ (n + 1) := by
  refine le_antisymm (le_iInf fun n ↦ iInf_le _ (n + 1)) ?_
  refine le_iInf fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k => exact iInf_le _ k

private lemma exists_pow_dvd_of_mem_ideal_pow {M : Ideal IntValuedEntire} (hM : M.IsMaximal) :
    ∀ (n : ℕ) {g : IntValuedEntire}, 0 < n → g ∈ M ^ n → ∃ d ∈ M, d ^ n ∣ g
  | 0, _, hn, _ => absurd hn (lt_irrefl 0)
  | 1, g, _, hg => ⟨g, by simpa using hg, by simp⟩
  | n + 2, g, _, hg => by
    rw [pow_succ'] at hg
    refine Submodule.mul_induction_on (M := M) (N := M ^ (n + 1)) (r := g) hg ?_ ?_
    · intro x hx y hy
      obtain ⟨d₀, hd₀M, hd₀_dvd⟩ :=
        exists_pow_dvd_of_mem_ideal_pow hM (n + 1) (Nat.succ_pos n) hy
      obtain ⟨d, hdM, _, _, hd_all⟩ :=
        exists_common_divisor_with_supOrderIrred_of_isMaximal hM ![x, d₀]
          (Fin.forall_fin_two.mpr ⟨hx, hd₀M⟩)
      refine ⟨d, hdM, ?_⟩
      rw [pow_succ']
      exact mul_dvd_mul (hd_all 0) (dvd_trans (pow_dvd_pow_of_dvd (hd_all 1) (n + 1)) hd₀_dvd)
    · rintro x y ⟨d₁, hd₁M, hd₁_dvd⟩ ⟨d₂, hd₂M, hd₂_dvd⟩
      obtain ⟨d, hdM, _, _, hd_all⟩ :=
        exists_common_divisor_with_supOrderIrred_of_isMaximal hM ![d₁, d₂]
          (Fin.forall_fin_two.mpr ⟨hd₁M, hd₂M⟩)
      exact ⟨d, hdM, dvd_add (dvd_trans (pow_dvd_pow_of_dvd (hd_all 0) _) hd₁_dvd)
        (dvd_trans (pow_dvd_pow_of_dvd (hd_all 1) _) hd₂_dvd)⟩

/-- **Theorem 3.12(i)** (`arXiv:2110.12872`): for any maximal ideal $M$ of $\mathfrak{A}$, the
powers $(M^n)_{n \in \mathbb{N}}$ form a strictly descending chain. -/
theorem strictAnti_pow_of_isMaximal {M : Ideal IntValuedEntire} (hM : M.IsMaximal) :
    StrictAnti (fun n : ℕ ↦ M ^ n) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ n)) ?_
  intro heq
  obtain ⟨f, hfM, hmf⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM
  have hfn_mem : f ^ n ∈ M ^ (n + 1) := by
    rw [heq]
    exact Ideal.pow_mem_pow hfM n
  obtain ⟨d, hdM, hd_dvd⟩ := exists_pow_dvd_of_mem_ideal_pow hM (n + 1) (Nat.succ_pos n) hfn_mem
  have hd_nu : ¬ IsUnit d := not_isUnit_of_mem_proper hM.ne_top hdM
  obtain ⟨δ, hδ_irr, hδd⟩ := exists_irred_dvd_of_not_isUnit hd_nu
  have hδ_pow : δ ^ (n + 1) ∣ f ^ n := dvd_trans (pow_dvd_pow_of_dvd hδd (n + 1)) hd_dvd
  have hle_n1 : ((n + 1 : ℕ) : ℕ∞) ≤ orderIrred δ (f ^ n) :=
    le_orderIrred_iff_pow_dvd.mpr hδ_pow
  have hδf_le : orderIrred δ f ≤ 1 := by
    by_cases hδf : δ ∣ f
    · rw [← hmf, supOrderIrred_def]
      exact le_sSup ⟨δ, mem_irredDivisors_iff.mpr ⟨hδ_irr, hδf⟩, rfl⟩
    · rw [orderIrred_eq_zero_iff.mpr hδf]; exact bot_le
  have hpow_le : orderIrred δ (f ^ n) ≤ (n : ℕ∞) := by
    rw [orderIrred_pow hδ_irr]
    calc (n : ℕ∞) * orderIrred δ f ≤ (n : ℕ∞) * 1 := by gcongr
      _ = (n : ℕ∞) := mul_one _
  have hbad : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hle_n1.trans hpow_le
  have hbad' : n + 1 ≤ n := by exact_mod_cast hbad
  omega

/-- The powers $(M^n)_{n \in \mathbb{N}}$ of any maximal ideal $M$ of $\mathfrak{A}$ are pairwise
distinct (`Theorem 3.12(i)`). -/
theorem pairwise_ne_pow_of_isMaximal {M : Ideal IntValuedEntire} (hM : M.IsMaximal) :
    Pairwise (fun m n : ℕ ↦ M ^ m ≠ M ^ n) :=
  (strictAnti_pow_of_isMaximal hM).injective.pairwise_ne

/-- **Theorem 3.12(ii)** (primality, `arXiv:2110.12872`): for any maximal ideal $M$ of
$\mathfrak{A}$, the intersection $P^* = \bigcap_{n \ge 1} M^n$ is a prime ideal of $\mathfrak{A}$.
-/
theorem isPrime_iInf_pow_of_isMaximal {M : Ideal IntValuedEntire} (hM : M.IsMaximal) :
    (⨅ n : ℕ, M ^ n).IsPrime := by
  let Pstar : Ideal IntValuedEntire := ⨅ n : ℕ, M ^ n
  refine ⟨fun htop ↦ hM.ne_top ?_, fun {f₁ f₂} hprod ↦ ?_⟩
  · have hle : Pstar ≤ M := iInf_le_of_le 1 (by simp)
    exact eq_top_mono hle htop
  by_cases hf₁M : f₁ ∉ M
  · right
    obtain ⟨α, m, hmM, hαm⟩ := exists_coprime_of_isMaximal_of_not_mem hM hf₁M
    rw [Ideal.mem_iInf]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hprod_n1 : f₁ * f₂ ∈ M ^ (n + 1) := Ideal.mem_iInf.mp hprod (n + 1)
      have hf₂_eq : f₂ = α * (f₁ * f₂) + m * f₂ := by
        calc f₂ = (α * f₁ + m) * f₂ := by rw [hαm, one_mul]
          _ = α * (f₁ * f₂) + m * f₂ := by ring
      rw [hf₂_eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ α hprod_n1) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hmM ih
  by_cases hf₂M : f₂ ∉ M
  · left
    obtain ⟨α, m, hmM, hαm⟩ := exists_coprime_of_isMaximal_of_not_mem hM hf₂M
    rw [Ideal.mem_iInf]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hprod_n1 : f₁ * f₂ ∈ M ^ (n + 1) := Ideal.mem_iInf.mp hprod (n + 1)
      have hf₁_eq : f₁ = α * (f₂ * f₁) + m * f₁ := by
        calc f₁ = (α * f₂ + m) * f₁ := by rw [hαm, one_mul]
          _ = α * (f₂ * f₁) + m * f₁ := by ring
      rw [hf₁_eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ α (mul_comm f₂ f₁ ▸ hprod_n1)) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hmM ih
  push Not at hf₁M hf₂M
  by_cases hf₁P : f₁ ∈ Pstar
  · exact Or.inl hf₁P
  by_cases hf₂P : f₂ ∈ Pstar
  · exact Or.inr hf₂P
  exfalso
  classical
  have hex_r : ∃ k : ℕ, f₁ ∉ M ^ (k + 1) := by
    rw [Ideal.mem_iInf, not_forall] at hf₁P
    obtain ⟨k, hk⟩ := hf₁P
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, hk⟩
  have hex_s : ∃ k : ℕ, f₂ ∉ M ^ (k + 1) := by
    rw [Ideal.mem_iInf, not_forall] at hf₂P
    obtain ⟨k, hk⟩ := hf₂P
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, hk⟩
  let r := Nat.find hex_r
  let s := Nat.find hex_s
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
    have hspec := Nat.find_spec hex_r
    change f₁ ∉ M ^ (r + 1) at hspec
    rw [h0, zero_add, pow_one] at hspec
    exact hspec hf₁M
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by
    have hspec := Nat.find_spec hex_s
    change f₂ ∉ M ^ (s + 1) at hspec
    rw [h0, zero_add, pow_one] at hspec
    exact hspec hf₂M
  have hr_mem : f₁ ∈ M ^ r := by
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    simpa [hr'] using of_not_not (Nat.find_min hex_r (by omega : r' < r))
  have hs_mem : f₂ ∈ M ^ s := by
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
    simpa [hs'] using of_not_not (Nat.find_min hex_s (by omega : s' < s))
  have hr_not : f₁ ∉ M ^ (r + 1) := Nat.find_spec hex_r
  have hs_not : f₂ ∉ M ^ (s + 1) := Nat.find_spec hex_s
  obtain ⟨d₁, hd₁M, hd₁_dvd⟩ := exists_pow_dvd_of_mem_ideal_pow hM r hr_pos hr_mem
  obtain ⟨d₂, hd₂M, hd₂_dvd⟩ := exists_pow_dvd_of_mem_ideal_pow hM s hs_pos hs_mem
  obtain ⟨u, hu⟩ := hd₁_dvd
  obtain ⟨v, hv⟩ := hd₂_dvd
  obtain ⟨d, hdM, _, _, hd_all⟩ :=
    exists_common_divisor_with_supOrderIrred_of_isMaximal hM ![d₁, d₂]
      (Fin.forall_fin_two.mpr ⟨hd₁M, hd₂M⟩)
  obtain ⟨q₁, hq₁⟩ := hd_all 0
  obtain ⟨q₂, hq₂⟩ := hd_all 1
  change d₁ = d * q₁ at hq₁
  change d₂ = d * q₂ at hq₂
  have hu_not : u ∉ M := fun huM ↦ hr_not (by
    rw [hu, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hd₁M r) huM)
  have hv_not : v ∉ M := fun hvM ↦ hs_not (by
    rw [hv, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hd₂M s) hvM)
  have hq₁_not : q₁ ∉ M := fun hq₁M ↦ hr_not (by
    have hd₁_sq : d₁ ∈ M ^ 2 := by rw [hq₁, sq]; exact Ideal.mul_mem_mul hdM hq₁M
    have hpow2r : d₁ ^ r ∈ M ^ (2 * r) := by
      simpa [pow_mul] using Ideal.pow_mem_pow hd₁_sq r
    have hle : M ^ (2 * r) ≤ M ^ (r + 1) := Ideal.pow_le_pow_right (by omega)
    rw [hu]
    exact Ideal.mul_mem_right u _ (hle hpow2r))
  have hq₂_not : q₂ ∉ M := fun hq₂M ↦ hs_not (by
    have hd₂_sq : d₂ ∈ M ^ 2 := by rw [hq₂, sq]; exact Ideal.mul_mem_mul hdM hq₂M
    have hpow2s : d₂ ^ s ∈ M ^ (2 * s) := by
      simpa [pow_mul] using Ideal.pow_mem_pow hd₂_sq s
    have hle : M ^ (2 * s) ≤ M ^ (s + 1) := Ideal.pow_le_pow_right (by omega)
    rw [hv]
    exact Ideal.mul_mem_right v _ (hle hpow2s))
  let w : IntValuedEntire := u * v * q₁ ^ r * q₂ ^ s
  have hw_not : w ∉ M := by
    intro hwM
    rcases hM.isPrime.mem_or_mem hwM with huv1 | hq₂s
    · rcases hM.isPrime.mem_or_mem huv1 with huv0 | hq₁r
      · exact (hM.isPrime.mem_or_mem huv0).elim hu_not hv_not
      · exact hq₁_not (hM.isPrime.mem_of_pow_mem r hq₁r)
    · exact hq₂_not (hM.isPrime.mem_of_pow_mem s hq₂s)
  have hprod_eq1 : f₁ * f₂ = w * d ^ (r + s) := by
    rw [hu, hv, hq₁, hq₂]
    dsimp only [w]
    rw [mul_pow, mul_pow, pow_add]
    ring
  have hprod_mem_succ : f₁ * f₂ ∈ M ^ (r + s + 1) := Ideal.mem_iInf.mp hprod (r + s + 1)
  obtain ⟨b, hbM, a, ha⟩ :=
    exists_pow_dvd_of_mem_ideal_pow hM (r + s + 1) (Nat.succ_pos _) hprod_mem_succ
  obtain ⟨δ, hδM, _, hδ_nz, hδ_all⟩ :=
    exists_common_divisor_with_supOrderIrred_of_isMaximal hM ![d, b]
      (Fin.forall_fin_two.mpr ⟨hdM, hbM⟩)
  obtain ⟨d', hd'⟩ := hδ_all 0
  obtain ⟨b', hb'⟩ := hδ_all 1
  change d = δ * d' at hd'
  change b = δ * b' at hb'
  have hd'_not : d' ∉ M := fun hd'M ↦ hr_not (by
    have hd₁_sq : d₁ ∈ M ^ 2 := by
      rw [hq₁, hd', mul_assoc, sq]
      exact Ideal.mul_mem_mul hδM (Ideal.mul_mem_right q₁ M hd'M)
    have hpow2r : d₁ ^ r ∈ M ^ (2 * r) := by
      simpa [pow_mul] using Ideal.pow_mem_pow hd₁_sq r
    have hle : M ^ (2 * r) ≤ M ^ (r + 1) := Ideal.pow_le_pow_right (by omega)
    rw [hu]
    exact Ideal.mul_mem_right u _ (hle hpow2r))
  have hδ0 : δ ≠ 0 := fun h0 ↦ hδ_nz 0 (by simp [h0])
  have hcancel : w * d' ^ (r + s) = a * b' ^ (r + s + 1) * δ := by
    apply mul_left_cancel₀ (pow_ne_zero (r + s) hδ0)
    calc δ ^ (r + s) * (w * d' ^ (r + s))
        = w * (δ * d') ^ (r + s) := by rw [mul_pow]; ring
      _ = w * d ^ (r + s) := by rw [← hd']
      _ = f₁ * f₂ := hprod_eq1.symm
      _ = b ^ (r + s + 1) * a := ha
      _ = (δ * b') ^ (r + s + 1) * a := by rw [← hb']
      _ = δ ^ (r + s) * (a * b' ^ (r + s + 1) * δ) := by rw [mul_pow, pow_succ]; ring
  have hrhs_M : a * b' ^ (r + s + 1) * δ ∈ M := M.mul_mem_left _ hδM
  rw [← hcancel] at hrhs_M
  exact (hM.isPrime.mem_or_mem hrhs_M).elim hw_not fun h ↦
    hd'_not (hM.isPrime.mem_of_pow_mem _ h)

/-- **Theorem 3.12(ii)** (largest non-maximal prime, `arXiv:2110.12872`): for any maximal ideal
$M$ of $\mathfrak{A}$, $P^* = \bigcap_{n \ge 1} M^n$ is the greatest non-maximal prime ideal
contained in $M$. -/
theorem isGreatest_iInf_pow_nonmaximal_prime {M : Ideal IntValuedEntire} (hM : M.IsMaximal) :
    IsGreatest {P : Ideal IntValuedEntire | P.IsPrime ∧ ¬ P.IsMaximal ∧ P ≤ M}
      (⨅ n : ℕ, M ^ n) := by
  let Pstar : Ideal IntValuedEntire := ⨅ n : ℕ, M ^ n
  refine ⟨⟨isPrime_iInf_pow_of_isMaximal hM, fun hmax ↦ ?_, iInf_le_of_le 1 (by simp)⟩, ?_⟩
  · have hlt : M ^ 2 < M ^ 1 := strictAnti_pow_of_isMaximal hM (by norm_num)
    have hle2 : Pstar ≤ M ^ 2 := iInf_le_of_le 2 le_rfl
    have hltM : Pstar < M := lt_of_le_of_lt hle2 (by simpa using hlt)
    exact hltM.ne (hmax.eq_of_le hM.ne_top hltM.le)
  · intro P ⟨hP, hP_nmax, hPM⟩
    obtain ⟨f, hfM, hmf⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM
    obtain ⟨_, hfnz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf
    have hf_not_P : f ∉ P := fun hfP ↦
      hP_nmax ((isMaximal_iff_exists_supOrderIrred_eq_one hP).mpr ⟨f, hfP, hmf⟩)
    have hP_le_MP : P ≤ M * P := by
      intro g hgP
      obtain ⟨d, hd_span, _, _, _⟩ :=
        exists_gcd_of_disjoint_int (f := f) (g := g) (fun n ↦ Or.inl (hfnz n))
      obtain ⟨fs, hfs⟩ := Ideal.mem_span_singleton.mp
        (hd_span ▸ Ideal.subset_span (by simp : f ∈ ({f, g} : Set IntValuedEntire)))
      obtain ⟨gs, hgs⟩ := Ideal.mem_span_singleton.mp
        (hd_span ▸ Ideal.subset_span (by simp : g ∈ ({f, g} : Set IntValuedEntire)))
      have hd_M : d ∈ M := by
        obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hd_span ▸ Ideal.mem_span_singleton_self d)
        exact huv ▸ M.add_mem (M.mul_mem_left u hfM) (M.mul_mem_left v (hPM hgP))
      have hd_not_P : d ∉ P := fun hdP ↦ hf_not_P (hfs ▸ P.mul_mem_right fs hdP)
      have hgs_P : gs ∈ P := (hP.mem_or_mem (hgs ▸ hgP)).resolve_left hd_not_P
      rw [hgs]
      exact Ideal.mul_mem_mul hd_M hgs_P
    rw [le_iInf_iff]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      exact hP_le_MP.trans (Ideal.mul_mono_right ih)

end NearlyAnalyticPowers

end IntValuedEntire

end Papers.arxiv_2110_12872
