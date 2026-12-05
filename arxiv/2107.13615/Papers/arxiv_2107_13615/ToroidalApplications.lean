module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13615.BoxLatticePTMC
public import Papers.arxiv_2107_13615.ToroidalQuotient
public import Papers.arxiv_2107_13615.TwoRadiiLattice

/-!
# Toroidal Applications (`Remark apptor`) and Period Counterexample

Formalization of all three toroidal applications in `Remark apptor` (`dm051022.tex:226-239`)
together with a counterexample demonstrating the coordinate-period typographical discrepancy in the
first bullet (`C_{c_i k_i}` vs. `C_{(1 + c_i) k_i}`) of Dejter, Fuentes, and Araujo / Martinez
(`arXiv:2107.13615`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.t2_toroidal`
- `Papers.arxiv_2107_13615.t4_toroidal`
- `Papers.arxiv_2107_13615.t3_toroidal`
- `Papers.arxiv_2107_13615.apptor_bullet_one_counterexample`

## Source correspondence

- `dm051022.tex`:
  - `Remark apptor` bullet 1 (lines 229–232): `t2_toroidal`, `apptor_bullet_one_counterexample`.
  - `Remark apptor` bullet 2 (lines 233–235): `t3_toroidal`.
  - `Remark apptor` bullet 3 (lines 236–237): `t4_toroidal`.

## Formalization Notes

- `Remark apptor` bullet 1 (`dm051022.tex:232`) writes
  $\mathcal{T} = C_{c_1 k_1} \square \cdots \square C_{c_n k_n}$ ($1 < k_i$) instead of
  $\mathcal{T} = C_{(1 + c_1) k_1} \square \cdots \square C_{(1 + c_n) k_n}$ ($0 < k_i$), omitting
  the $+1$ from the lattice generator period $1 + c_i$ explicitly derived in the paragraph
  preceding Theorem `t2` (`dm051022.tex:206`). Theorem `apptor_bullet_one_counterexample` proves on
  the concrete $1$-box $H = [1, 2] \subset \mathbb{Z}^1$ ($n = 1$, $c_1 = 3$, $k_1 = 2$) that the
  canonical projection of the Theorem `t2` code onto $C_{c_1 k_1} = C_6$ covers the entire cycle
  and fails to be a $1$-PTMC$[H]$ in $C_6$, whereas `t2_toroidal` proves the repaired statement for
  all $0 < k_i$.
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

section ToroidalApplicationsSection

/-- For $n > 0$, $c_i \ge 2$, and $k_i > 0$, the $(1 + c_i)$-periodic lattice $n$-PTMC$[H]$ on the
coordinate box $H = \prod_i [1, c_i - 1]$ projects modulo $(1 + c_i) k_i$ onto a toroidal
$n$-PTMC$[H]$ in $\mathcal{T} = \square_i C_{(1 + c_i) k_i}$ whose distinct induced components lie
at graph distance at least $3$. -/
theorem t2_toroidal {n : ℕ} (hn : 0 < n) (c k : Fin n → ℕ) (hc : ∀ i, 2 ≤ c i)
    (hk : ∀ i, 0 < k i) :
    let H : Set (Fin n → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (1 : ℤ) ((c i : ℤ) - 1)
    let m : Fin n → ℕ := fun i ↦ (1 + c i) * k i
    let hmpos : ∀ i, 0 < m i := fun i ↦ Nat.mul_pos (by have := hc i; omega) (hk i)
    ∃ S : Set (Fin n → ℤ),
      IsLatticeTPTMC n n H S ∧
      IsPeriodic n (fun i ↦ 1 + c i) S ∧
      IsToroidalTPTMCWith n n m H (toroidalProj hmpos '' S) ∧
      (∀ D₁ D₂ : ((toroidalGrid n m).induce (toroidalProj hmpos '' S)).ConnectedComponent,
        D₁ ≠ D₂ →
        ∀ x ∈ inducedCompVerts (toroidalProj hmpos '' S) D₁,
        ∀ y ∈ inducedCompVerts (toroidalProj hmpos '' S) D₂,
        3 ≤ (toroidalGrid n m).dist x y) := by
  intro H m hmpos
  obtain ⟨-, -, S, hlat, hper, hdist, -⟩ := t2 hn c hc
  have htor := toroidalQuotient_of_isTPTMCWith hn hlat.isTPTMCWith hper hk
  have hpm : IsPeriodic n m S := isPeriodic_mul_of_isPeriodic hper hk
  have hm3 : ∀ i, 3 ≤ m i := htor.2.1
  have hdist_tor := three_le_dist_toroidal_of_three_le_intL1Dist hm3 hpm hdist
  exact ⟨S, hlat, hper, htor, hdist_tor⟩

/-- For $n \ge 3$ and $k_i > 0$, the canonical projection of `twoRadiiS n` onto
$C_{6 k_1} \square \cdots \square C_{6 k_{n-1}} \square C_{3 k_n}$ is a toroidal
$(1, n - 2)$-PTMC$[Q_{n-1}^2, Q_0^2]$ whose distinct induced components lie at graph distance at
least $3$. -/
theorem t4_toroidal {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    let p : Fin n → ℕ := fun i ↦ if i.1 < n - 1 then 6 else 3
    let m : Fin n → ℕ := fun i ↦ p i * k i
    let hmpos : ∀ i, 0 < m i := fun i ↦
      Nat.mul_pos (by dsimp only [p]; split_ifs <;> decide) (hk i)
    let Sbar := toroidalProj hmpos '' twoRadiiS n
    IsToroidalTwoRadiiPTMCWith n 1 (n - 2) m (twoRadiiH0 n) (twoRadiiH1 n) Sbar ∧
    (∀ D₁ D₂ : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      D₁ ≠ D₂ → ∀ x ∈ inducedCompVerts Sbar D₁, ∀ y ∈ inducedCompVerts Sbar D₂,
      3 ≤ (toroidalGrid n m).dist x y) := by
  intro p m hmpos Sbar
  obtain ⟨-, -, hlat, hper, -, hdist⟩ := t4 hn
  have hpm : IsPeriodic n m (twoRadiiS n) := isPeriodic_mul_of_isPeriodic hper hk
  have hm3 : ∀ i, 3 ≤ m i := fun i ↦ by
    have hki := hk i
    have hpi : 3 ≤ p i := by dsimp only [p]; split_ifs <;> decide
    dsimp only [m]; nlinarith
  have hwidth : ∀ C : ((SimpleGraph.intLatticeGraph n).induce (twoRadiiS n)).ConnectedComponent,
      ∀ u ∈ inducedCompVerts (twoRadiiS n) C, ∀ v ∈ inducedCompVerts (twoRadiiS n) C,
      ∀ i : Fin n, (u i - v i).natAbs + 3 ≤ m i := fun C u hu v hv i ↦ by
    have hw := (twoRadiiS_comp_translate_and_width hn C).2 u hu v hv i
    have hki := hk i
    dsimp only [m, p]
    by_cases hi : i.1 < n - 1 <;> simp only [hi, ↓reduceIte] at hw ⊢ <;> nlinarith
  have htor := toroidalQuotient_of_isTwoRadiiPTMC Nat.one_pos (by omega) hm3
    hlat.isTwoRadiiPTMC hpm (not_nonempty_iso_twoRadiiH0_twoRadiiH1 hn) hwidth
  exact ⟨htor, three_le_dist_toroidal_of_three_le_intL1Dist hm3 hpm hdist⟩

/-- For $k_1, k_2, k_3 > 0$, the canonical projection of `twoRadiiS 3` onto
$C_{6 k_1} \square C_{6 k_2} \square C_{3 k_3}$ is a toroidal $(1, 1)$-PTMC$[Q_2^2, Q_0^2]$ — and
in particular a PDS of the toroidal grid — whose distinct induced components lie at graph distance
at least $3$. -/
theorem t3_toroidal (k : Fin 3 → ℕ) (hk : ∀ i, 0 < k i) :
    let p : Fin 3 → ℕ := fun i ↦ if i.1 < 2 then 6 else 3
    let m : Fin 3 → ℕ := fun i ↦ p i * k i
    let hmpos : ∀ i, 0 < m i := fun i ↦
      Nat.mul_pos (by dsimp only [p]; split_ifs <;> decide) (hk i)
    let Sbar := toroidalProj hmpos '' twoRadiiS 3
    IsToroidalTwoRadiiPTMCWith 3 1 1 m (twoRadiiH0 3) (twoRadiiH1 3) Sbar ∧
    IsPDS (toroidalGrid 3 m) Sbar ∧
    (∀ D₁ D₂ : ((toroidalGrid 3 m).induce Sbar).ConnectedComponent,
      D₁ ≠ D₂ → ∀ x ∈ inducedCompVerts Sbar D₁, ∀ y ∈ inducedCompVerts Sbar D₂,
      3 ≤ (toroidalGrid 3 m).dist x y) := by
  intro p m hmpos Sbar
  obtain ⟨htor, hdist⟩ := t4_toroidal (by decide : 3 ≤ 3) k hk
  exact ⟨htor, isToroidalTwoRadiiPTMCWith_one_one_imp_isPDS htor, hdist⟩

/-- Counterexample showing that projecting a $(1 + c_i)$-periodic box code modulo $c_i k_i$ instead
of $(1 + c_i) k_i$ fails to preserve the PTMC property: for $n = 1$, $c_1 = 3$ (the $1$-box
$H = [1, 2]$ of length $c_1 - 2 = 1$), and $k_1 = 2 > 1$, the $(1 + c_1)$-periodic lattice
$1$-PTMC$[H]$ $S = \bigcup_{z \in \mathbb{Z}} (H + 4 z)$ projects modulo $c_1 k_1 = 6$ onto the
entire vertex set of $C_6$, so its canonical projection is not a toroidal $1$-PTMC$[H]$ in $C_6$. -/
theorem apptor_bullet_one_counterexample :
    let c : Fin 1 → ℕ := fun _ ↦ 3
    let k : Fin 1 → ℕ := fun _ ↦ 2
    let H : Set (Fin 1 → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (1 : ℤ) ((c i : ℤ) - 1)
    let S : Set (Fin 1 → ℤ) := ⋃ z : Fin 1 → ℤ, (· + fun i ↦ z i * ((1 + c i : ℕ) : ℤ)) '' H
    let m_lit : Fin 1 → ℕ := fun i ↦ c i * k i
    let hm_lit : ∀ i, 0 < m_lit i := fun _ ↦ by decide
    (∀ i, 1 < k i) ∧
    IsRBox 1 1 H ∧
    IsLatticeTPTMC 1 1 H S ∧
    toroidalProj hm_lit '' S = Set.univ ∧
    ¬ IsToroidalTPTMCWith 1 1 m_lit H (toroidalProj hm_lit '' S) := by
  intro c k H S m_lit hm_lit
  have hk_gt : ∀ i : Fin 1, 1 < k i := fun _ ↦ by decide
  have hc2 : ∀ i : Fin 1, 2 ≤ c i := fun _ ↦ by decide
  have hrbox : IsRBox 1 1 H := by
    refine ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ one_le_two, ?_, rfl⟩
    decide
  obtain ⟨hlat, -, -, -⟩ := t2_box Nat.one_pos (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ 2)
    (fun _ ↦ one_le_two)
  have hS_eq : (⋃ z : Fin 1 → ℤ, (· + fun i ↦ z i * (((2 : ℤ) - 1 + 3).natAbs : ℤ)) ''
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (1 : ℤ) 2)) = S := rfl
  rw [hS_eq] at hlat
  have hmem_S : ∀ (z a : ℤ), 1 ≤ a → a ≤ 2 → (fun _ : Fin 1 ↦ a + z * 4) ∈ S :=
    fun z a ha1 ha2 ↦ Set.mem_iUnion.mpr
      ⟨fun _ ↦ z, ⟨fun _ ↦ a, fun _ _ ↦ ⟨ha1, ha2⟩, funext fun _ ↦ rfl⟩⟩
  have huniv : toroidalProj hm_lit '' S = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_image]
    have hcase : ∀ y : Fin 6, ∃ u ∈ S, toroidalProj hm_lit u 0 = y := fun y ↦ by
      fin_cases y
      · exact ⟨fun _ ↦ 2 + 1 * 4, hmem_S 1 2 (by decide) (by decide), by decide⟩
      · exact ⟨fun _ ↦ 1 + 0 * 4, hmem_S 0 1 (by decide) (by decide), by decide⟩
      · exact ⟨fun _ ↦ 2 + 0 * 4, hmem_S 0 2 (by decide) (by decide), by decide⟩
      · exact ⟨fun _ ↦ 1 + 2 * 4, hmem_S 2 1 (by decide) (by decide), by decide⟩
      · exact ⟨fun _ ↦ 2 + 2 * 4, hmem_S 2 2 (by decide) (by decide), by decide⟩
      · exact ⟨fun _ ↦ 1 + 1 * 4, hmem_S 1 1 (by decide) (by decide), by decide⟩
    obtain ⟨u, huS, hu0⟩ := hcase (x 0)
    exact ⟨u, huS, funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hu0⟩
  refine ⟨hk_gt, hrbox, hlat, huniv, ?_⟩
  rw [huniv]
  intro htor
  have hm3 : ∀ i : Fin 1, 3 ≤ m_lit i := fun _ ↦ by decide
  have hconn_grid : (toroidalGrid 1 m_lit).Connected := toroidalGrid_connected hm3
  let x₀ : ∀ i : Fin 1, Fin (m_lit i) := fun _ ↦ ⟨0, by decide⟩
  let D₀ := ((toroidalGrid 1 m_lit).induce
    (Set.univ : Set (∀ i : Fin 1, Fin (m_lit i)))).connectedComponentMk ⟨x₀, trivial⟩
  have hD₀_univ : inducedCompVerts (G := toroidalGrid 1 m_lit) Set.univ D₀ = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, mem_inducedCompVerts, exists_true_left]
    obtain ⟨wk⟩ := hconn_grid y x₀
    let f : toroidalGrid 1 m_lit →g (toroidalGrid 1 m_lit).induce Set.univ :=
      ⟨fun z ↦ ⟨z, trivial⟩, fun hadj ↦ hadj⟩
    exact SimpleGraph.ConnectedComponent.sound ⟨wk.map f⟩
  obtain ⟨e⟩ := htor.2.2.2.2.2 D₀
  rw [hD₀_univ] at e
  have hcard_H : Nat.card H = 2 := by
    let g : Bool ≃ H :=
      { toFun := fun b ↦ ⟨fun _ ↦ if b then 2 else 1, fun _ _ ↦ by cases b <;> simp [c]⟩
        invFun := fun v ↦ decide (v.1 0 = 2)
        left_inv := fun b ↦ by cases b <;> rfl
        right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hvi := hv i (Set.mem_univ i)
          rw [Subsingleton.elim i 0] at hvi ⊢
          simp only [Set.mem_Icc, c] at hvi
          change (if decide (v 0 = 2) = true then (2 : ℤ) else 1) = v 0
          by_cases h2 : v 0 = 2
          · simp [h2]
          · simp [h2]; omega }
    exact (Nat.card_congr g.symm).trans (by simp)
  have hcard_univ : Nat.card (Set.univ : Set (∀ i : Fin 1, Fin (m_lit i))) = 6 := by
    let g : (∀ i : Fin 1, Fin 6) ≃ Set.univ :=
      { toFun := fun z ↦ ⟨z, trivial⟩
        invFun := fun z ↦ z.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr g.symm, Nat.card_eq_fintype_card, Fintype.card_pi, Fin.prod_univ_one,
      Fintype.card_fin]
  have heq_card : Nat.card H = Nat.card (Set.univ : Set (∀ i : Fin 1, Fin (m_lit i))) :=
    Nat.card_congr e.toEquiv
  rw [hcard_H, hcard_univ] at heq_card
  exact absurd heq_card (by decide)

end ToroidalApplicationsSection

end Papers.arxiv_2107_13615
