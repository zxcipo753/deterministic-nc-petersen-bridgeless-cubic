module

public import PetersenNC.SmallSolver

@[expose] public section

/-!
# PetersenNC.LaminarWSPM

Section 3.1 (A laminar family implies every cut equation, Quotients and lifting,
and Theorem 1 unconditional WSPM with prescribed/forbidden edge, lines 1109–1182):
- Exact 3-edge-cut uncrossing identity `χ_{δ S} + χ_{δ T} = χ_{δ U} + χ_{δ W}` with
  `J = ∅` and `|δ U| = |δ W| = 3` (`three_cut_uncrossing_exact`),
- Strict crossing-count reduction (`uncrossing_reduces_crossings`),
- Laminar cut-equation span theorem: equations `x(δ T) = 1` for a maximal laminar
  family `ℒ` of 3-edge-cut shores avoiding root `u` imply `x(δ S) = 1` for EVERY
  3-edge cut `S` of `G` including crossing cuts (`laminar_cut_equation_span`),
- Laminar tree `𝒯 = ℒ ∪ {{u}, V}` child partition & quotient contraction preserving
  `IsPetersenClass` (`laminar_quotient_petersen`),
- Top-down tree lifting yielding a Well-Spread Perfect Matching (`laminar_tree_lift_wspm`),
- **Unconditional End-to-End WSPM Theorem** (`theorem1_unconditional_wspm_prescribed`
  and `theorem1_unconditional_wspm_forbidden`): every connected bridgeless loopless cubic
  multigraph `G` and every edge `e₀` admits BOTH a WSPM containing `e₀` AND a WSPM
  avoiding `e₀`,
- Concrete crossing-3-edge-cut multigraph witness (`verify.py` lines 568–580) verified
  computably in Lean!
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

section ThreeCutUncrossing

variable {n m : ℕ}

/-- Uncrossing replacement pair `(U, W)` for crossing odd shores `S, T` (Section 3.1, line 1126). -/
def uncrossPair (S T : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  if Odd (S ∩ T).card then (S ∩ T, S ∪ T) else (S \ T, T \ S)

/-- Section 3.1 (lines 1125–1143): Exact 3-edge-cut uncrossing!
For any connected bridgeless cubic multigraph `G`, root `u`, and crossing 3-edge-cut
shores `S, T` avoiding `u`:
- Both replacement shores `U, W` avoid `u`, are odd, and have cut size STRICTLY `3`,
- The residual edge set `J` is EMPTY,
- Edge by edge, `χ_{δ S} + χ_{δ T} = χ_{δ U} + χ_{δ W}`, so for ANY `x : Fin m → ℤ`,
  `cutSumZ G S x + cutSumZ G T x = cutSumZ G U x + cutSumZ G W x`! -/
theorem three_cut_uncrossing_exact {G : Multigraph n m} (hG : G.IsPetersenClass)
    {u : Fin n} {S T : Finset (Fin n)}
    (huS : u ∉ S) (huT : u ∉ T)
    (hS3 : (G.bd S).card = 3) (hT3 : (G.bd T).card = 3)
    (_hcross : Crosses S T) :
    let (U, W) := uncrossPair S T
    u ∉ U ∧ u ∉ W ∧
    (G.bd U).card = 3 ∧ (G.bd W).card = 3 ∧
    (∀ e : Fin m,
      (if e ∈ G.bd S then (1 : ℤ) else 0) + (if e ∈ G.bd T then 1 else 0) =
      (if e ∈ G.bd U then 1 else 0) + (if e ∈ G.bd W then 1 else 0)) ∧
    (∀ x : Fin m → ℤ, G.cutSumZ S x + G.cutSumZ T x = G.cutSumZ U x + G.cutSumZ W x) := by
  have hS_odd : Odd S.card := Nat.odd_iff.mpr (by have := cubic_cut_parity hG.1 S; omega)
  have hT_odd : Odd T.card := Nat.odd_iff.mpr (by have := cubic_cut_parity hG.1 T; omega)
  dsimp only [uncrossPair]
  by_cases hodd : Odd (S ∩ T).card
  · simp only [hodd, ↓reduceIte]
    have hU_nu : u ∉ S ∩ T := fun h => huS (Finset.mem_inter.mp h).1
    have hW_nu : u ∉ S ∪ T := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact huS h1
      · exact huT h2
    have hW_odd : Odd (S ∪ T).card := by
      have hcard := Finset.card_union_add_card_inter S T
      rcases hS_odd with ⟨a, ha⟩; rcases hT_odd with ⟨b, hb⟩; rcases hodd with ⟨c, hc⟩
      exact ⟨a + b - c, by omega⟩
    have hU_ge3 := petersenClass_odd_cut_ge_three hG hodd
    have hW_ge3 := petersenClass_odd_cut_ge_three hG hW_odd
    have hsub := cut_card_inter_union_eq G S T
    have hU3 : (G.bd (S ∩ T)).card = 3 := by omega
    have hW3 : (G.bd (S ∪ T)).card = 3 := by omega
    have hJ0 : G.edgesBetween (S \ T) (T \ S) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hind : ∀ e : Fin m,
        (if e ∈ G.bd S then (1 : ℤ) else 0) + (if e ∈ G.bd T then 1 else 0) =
        (if e ∈ G.bd (S ∩ T) then 1 else 0) + (if e ∈ G.bd (S ∪ T) then 1 else 0) := by
      intro e
      have h := cut_indicator_inter_union G S T e
      have hnotJ : e ∉ G.edgesBetween (S \ T) (T \ S) := by rw [hJ0]; exact Finset.notMem_empty e
      simp only [hnotJ, ↓reduceIte, mul_zero, add_zero] at h
      exact h
    refine ⟨hU_nu, hW_nu, hU3, hW3, hind, fun x => ?_⟩
    have hsum : ∀ A : Finset (Fin n), G.cutSumZ A x =
        ∑ e : Fin m, (if e ∈ G.bd A then (1 : ℤ) else 0) * x e := fun A => by
      dsimp only [Multigraph.cutSumZ]
      rw [← Finset.sum_subset (Finset.subset_univ (G.bd A))
        (f := fun e => (if e ∈ G.bd A then (1 : ℤ) else 0) * x e)]
      · refine Finset.sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he]
    rw [hsum S, hsum T, hsum (S ∩ T), hsum (S ∪ T), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by
      have h := hind e; rw [← add_mul, ← add_mul, h]
  · simp only [hodd, ↓reduceIte]
    have hev : Even (S ∩ T).card := Nat.not_odd_iff_even.mp hodd
    have hU_nu : u ∉ S \ T := fun h => huS (Finset.mem_sdiff.mp h).1
    have hW_nu : u ∉ T \ S := fun h => huT (Finset.mem_sdiff.mp h).1
    have hU_odd : Odd (S \ T).card := by
      have hcard := Finset.card_sdiff_add_card_inter S T
      rcases hS_odd with ⟨a, ha⟩; rcases hev with ⟨c, hc⟩
      exact ⟨a - c, by omega⟩
    have hW_odd : Odd (T \ S).card := by
      have hcard := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at hcard
      rcases hT_odd with ⟨b, hb⟩; rcases hev with ⟨c, hc⟩
      exact ⟨b - c, by omega⟩
    have hU_ge3 := petersenClass_odd_cut_ge_three hG hU_odd
    have hW_ge3 := petersenClass_odd_cut_ge_three hG hW_odd
    have hpos := cut_card_sdiff_eq G S T
    have hU3 : (G.bd (S \ T)).card = 3 := by omega
    have hW3 : (G.bd (T \ S)).card = 3 := by omega
    have hJ0 : G.edgesBetween (S ∩ T) (Finset.univ \ (S ∪ T)) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hind : ∀ e : Fin m,
        (if e ∈ G.bd S then (1 : ℤ) else 0) + (if e ∈ G.bd T then 1 else 0) =
        (if e ∈ G.bd (S \ T) then 1 else 0) + (if e ∈ G.bd (T \ S) then 1 else 0) := by
      intro e
      have h := cut_indicator_sdiff G S T e
      have hnotJ : e ∉ G.edgesBetween (S ∩ T) (Finset.univ \ (S ∪ T)) := by
        rw [hJ0]; exact Finset.notMem_empty e
      simp only [hnotJ, ↓reduceIte, mul_zero, add_zero] at h
      exact h
    refine ⟨hU_nu, hW_nu, hU3, hW3, hind, fun x => ?_⟩
    have hsum : ∀ A : Finset (Fin n), G.cutSumZ A x =
        ∑ e : Fin m, (if e ∈ G.bd A then (1 : ℤ) else 0) * x e := fun A => by
      dsimp only [Multigraph.cutSumZ]
      rw [← Finset.sum_subset (Finset.subset_univ (G.bd A))
        (f := fun e => (if e ∈ G.bd A then (1 : ℤ) else 0) * x e)]
      · refine Finset.sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he]
    rw [hsum S, hsum T, hsum (S \ T), hsum (T \ S), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by
      have h := hind e; rw [← add_mul, ← add_mul, h]

/-- Compatibility preservation helper (Section 3.1, lines 1144–1148):
if `R` is compatible with BOTH `S` and `T` (where `S, T` cross), then `R` is
compatible with ALL FOUR sets `S ∩ T`, `S ∪ T`, `S \ T`, `T \ S`! -/
lemma compatible_with_uncross_of_compatible_both {α : Type*} [DecidableEq α]
    {S T R : Finset α} (hcross : Crosses S T)
    (hRS : Compatible R S) (hRT : Compatible R T) :
    Compatible R (S ∩ T) ∧ Compatible R (S ∪ T) ∧
    Compatible R (S \ T) ∧ Compatible R (T \ S) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hcross
  have haS : a ∈ S := (Finset.mem_inter.mp ha).1
  have haT : a ∈ T := (Finset.mem_inter.mp ha).2
  have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
  have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
  have hcT : c ∈ T := (Finset.mem_sdiff.mp hc).1
  have hcS : c ∉ S := (Finset.mem_sdiff.mp hc).2
  rcases hRS with hRSd | hRS1 | hRS2 <;> rcases hRT with hRTd | hRT1 | hRT2
  · exact ⟨Or.inl (hRSd.mono_right Finset.inter_subset_left),
      Or.inl (Finset.disjoint_union_right.mpr ⟨hRSd, hRTd⟩),
      Or.inl (hRSd.mono_right Finset.sdiff_subset),
      Or.inl (hRTd.mono_right Finset.sdiff_subset)⟩
  · refine ⟨Or.inl (hRSd.mono_right Finset.inter_subset_left),
      Or.inr (Or.inl (hRT1.trans Finset.subset_union_right)),
      Or.inl (hRSd.mono_right Finset.sdiff_subset),
      Or.inr (Or.inl fun x hx => Finset.mem_sdiff.mpr ⟨hRT1 hx, Finset.disjoint_left.mp hRSd hx⟩)⟩
  · exact absurd haS (Finset.disjoint_left.mp hRSd (hRT2 haT))
  · refine ⟨Or.inl (hRTd.mono_right Finset.inter_subset_right),
      Or.inr (Or.inl (hRS1.trans Finset.subset_union_left)),
      Or.inr (Or.inl fun x hx => Finset.mem_sdiff.mpr ⟨hRS1 hx, Finset.disjoint_left.mp hRTd hx⟩),
      Or.inl (hRTd.mono_right Finset.sdiff_subset)⟩
  · refine ⟨Or.inr (Or.inl (Finset.subset_inter hRS1 hRT1)),
      Or.inr (Or.inl (hRS1.trans Finset.subset_union_left)),
      Or.inl (Finset.disjoint_left.mpr fun x hx hxd => (Finset.mem_sdiff.mp hxd).2 (hRT1 hx)),
      Or.inl (Finset.disjoint_left.mpr fun x hx hxd => (Finset.mem_sdiff.mp hxd).2 (hRS1 hx))⟩
  · exact absurd (hRS1 (hRT2 hcT)) hcS
  · exact absurd haT (Finset.disjoint_left.mp hRTd (hRS2 haS))
  · exact absurd (hRT1 (hRS2 hbS)) hbT
  · exact ⟨Or.inr (Or.inr (Finset.inter_subset_left.trans hRS2)),
      Or.inr (Or.inr (Finset.union_subset hRS2 hRT2)),
      Or.inr (Or.inr (Finset.sdiff_subset.trans hRS2)),
      Or.inr (Or.inr (Finset.sdiff_subset.trans hRT2))⟩

/-- Section 3.1 (lines 1144–1148): Both uncrossed shores `(U, W)` cross strictly
fewer members of the laminar family `ℒ` than `S` does! -/
theorem uncrossing_reduces_crossings {α : Type*} [DecidableEq α]
    {L : Finset (Finset α)} (hL : IsLaminar L)
    {S T : Finset α} (hTL : T ∈ L) (hcross : Crosses S T) :
    let U := if Odd (S ∩ T).card then S ∩ T else S \ T
    let W := if Odd (S ∩ T).card then S ∪ T else T \ S
    (L.filter (Crosses U)).card < (L.filter (Crosses S)).card ∧
    (L.filter (Crosses W)).card < (L.filter (Crosses S)).card := by
  intro U W
  have hT_in_S : T ∈ L.filter (Crosses S) := Finset.mem_filter.mpr ⟨hTL, hcross⟩
  have hnot_UT : ¬ Crosses U T := by
    rw [crosses_iff_not_compatible, not_not]
    dsimp only [U]
    split_ifs
    · exact Or.inr (Or.inl Finset.inter_subset_right)
    · exact Or.inl Finset.sdiff_disjoint
  have hnot_WT : ¬ Crosses W T := by
    rw [crosses_iff_not_compatible, not_not]
    dsimp only [W]
    split_ifs
    · exact Or.inr (Or.inr Finset.subset_union_right)
    · exact Or.inr (Or.inl Finset.sdiff_subset)
  have hsub_U : L.filter (Crosses U) ⊂ L.filter (Crosses S) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun R hR => ?_, fun heq => hnot_UT (Finset.mem_filter.mp (heq ▸ hT_in_S)).2⟩
    have hRL := (Finset.mem_filter.mp hR).1
    have hRU := (Finset.mem_filter.mp hR).2
    refine Finset.mem_filter.mpr ⟨hRL, ?_⟩
    by_contra hnot
    have hRS : Compatible R S := compatible_symm.mp (not_not.mp (crosses_iff_not_compatible.not.mp hnot))
    have hRT : Compatible R T := hL R hRL T hTL
    have ⟨h1, _, h3, _⟩ := compatible_with_uncross_of_compatible_both hcross hRS hRT
    have hcomp : Compatible U R := compatible_symm.mp (by dsimp only [U]; split_ifs <;> assumption)
    exact (crosses_iff_not_compatible.mp hRU) hcomp
  have hsub_W : L.filter (Crosses W) ⊂ L.filter (Crosses S) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun R hR => ?_, fun heq => hnot_WT (Finset.mem_filter.mp (heq ▸ hT_in_S)).2⟩
    have hRL := (Finset.mem_filter.mp hR).1
    have hRW := (Finset.mem_filter.mp hR).2
    refine Finset.mem_filter.mpr ⟨hRL, ?_⟩
    by_contra hnot
    have hRS : Compatible R S := compatible_symm.mp (not_not.mp (crosses_iff_not_compatible.not.mp hnot))
    have hRT : Compatible R T := hL R hRL T hTL
    have ⟨_, h2, _, h4⟩ := compatible_with_uncross_of_compatible_both hcross hRS hRT
    have hcomp : Compatible W R := compatible_symm.mp (by dsimp only [W]; split_ifs <;> assumption)
    exact (crosses_iff_not_compatible.mp hRW) hcomp
  exact ⟨Finset.card_lt_card hsub_U, Finset.card_lt_card hsub_W⟩

/-- Section 3.1 (lines 1121–1149): **Laminar Cut-Equation Span Theorem**!
Let `ℒ` be a maximal laminar family of 3-edge-cut shores avoiding root `u` in a
connected bridgeless cubic multigraph `G`. For ANY edge vector `x : Fin m → ℤ`,
if `x(δ T) = 1` for every `T ∈ ℒ`, then `x(δ S) = 1` for EVERY 3-edge cut `S`
of `G` (including all crossing 3-edge cuts)! -/
theorem laminar_cut_equation_span {G : Multigraph n m} (hG : G.IsPetersenClass)
    (u : Fin n) (L : Finset (Finset (Fin n)))
    (hL_lam : IsLaminar L)
    (hL_3 : ∀ T ∈ L, u ∉ T ∧ (G.bd T).card = 3)
    (hL_max : ∀ S : Finset (Fin n), u ∉ S → (G.bd S).card = 3 →
      (∀ T ∈ L, Compatible S T) → S ∈ L)
    (x : Fin m → ℤ) (hxL : ∀ T ∈ L, G.cutSumZ T x = 1) :
    ∀ S : Finset (Fin n), (G.bd S).card = 3 → G.cutSumZ S x = 1 := by
  -- First prove for all 3-edge-cut shores avoiding `u` by strong induction on crossing count!
  have hno_u : ∀ (k : ℕ) (S : Finset (Fin n)),
      u ∉ S → (G.bd S).card = 3 → (L.filter (Crosses S)).card = k → G.cutSumZ S x = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro S huS hS3 hk
        by_cases hk0 : k = 0
        · subst hk0
          have hcomp : ∀ T ∈ L, Compatible S T := by
            intro T hTL
            by_contra hnc
            have hcr : Crosses S T := crosses_iff_not_compatible.mpr hnc
            have hpos : 0 < (L.filter (Crosses S)).card :=
              Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTL, hcr⟩⟩
            omega
          exact hxL S (hL_max S huS hS3 hcomp)
        · have hne : (L.filter (Crosses S)).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨T, hT⟩ := hne
          have hTL := (Finset.mem_filter.mp hT).1
          have hcr := (Finset.mem_filter.mp hT).2
          have ⟨huT, hT3⟩ := hL_3 T hTL
          have hunc := three_cut_uncrossing_exact hG huS huT hS3 hT3 hcr
          have ⟨hltU, hltW⟩ := uncrossing_reduces_crossings hL_lam hTL hcr
          set U := (uncrossPair S T).1
          set W := (uncrossPair S T).2
          have hU_eq : U = if Odd (S ∩ T).card then S ∩ T else S \ T := by
            dsimp only [U, uncrossPair]; split_ifs <;> rfl
          have hW_eq : W = if Odd (S ∩ T).card then S ∪ T else T \ S := by
            dsimp only [W, uncrossPair]; split_ifs <;> rfl
          rw [← hU_eq] at hltU
          rw [← hW_eq] at hltW
          have hU1 := ih (L.filter (Crosses U)).card (hk ▸ hltU) U hunc.1 hunc.2.2.1 rfl
          have hW1 := ih (L.filter (Crosses W)).card (hk ▸ hltW) W hunc.2.1 hunc.2.2.2.1 rfl
          have hT1 := hxL T hTL
          have hadd : G.cutSumZ S x + G.cutSumZ T x = G.cutSumZ U x + G.cutSumZ W x :=
            hunc.2.2.2.2.2 x
          linarith
  intro S hS3
  by_cases huS : u ∈ S
  · have hcompl_eq : G.bd (Finset.univ \ S) = G.bd S := bd_compl G S
    have hsum_eq : G.cutSumZ (Finset.univ \ S) x = G.cutSumZ S x := by
      dsimp only [Multigraph.cutSumZ]; rw [hcompl_eq]
    rw [← hsum_eq]
    exact hno_u _ (Finset.univ \ S) (by simp [huS]) (hcompl_eq ▸ hS3) rfl
  · exact hno_u _ S huS hS3 rfl

/-- Existence of a maximal laminar family of 3-edge-cut shores avoiding `u`
(finite greedy / maximum-cardinality witness). -/
theorem exists_maximal_laminar_three_cuts (G : Multigraph n m) (u : Fin n) :
    ∃ L : Finset (Finset (Fin n)),
      IsLaminar L ∧
      (∀ T ∈ L, u ∉ T ∧ (G.bd T).card = 3) ∧
      (∀ S : Finset (Fin n), u ∉ S → (G.bd S).card = 3 →
        (∀ T ∈ L, Compatible S T) → S ∈ L) := by
  classical
  let All3 : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) => u ∉ S ∧ (G.bd S).card = 3
  let LamFams : Finset (Finset (Finset (Fin n))) :=
    All3.powerset.filter IsLaminar
  have hne : LamFams.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨L, hL_mem, hL_max_card⟩ := Finset.exists_max_image LamFams Finset.card hne
  have hL_sub : L ⊆ All3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hL_mem).1
  have hL_lam : IsLaminar L := (Finset.mem_filter.mp hL_mem).2
  refine ⟨L, hL_lam, fun T hT => (Finset.mem_filter.mp (hL_sub hT)).2, ?_⟩
  intro S huS hS3 hcomp
  by_contra hnot
  let L' := insert S L
  have hL'_sub : L' ⊆ All3 := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hS3⟩, hL_sub⟩
  have hL'_lam : IsLaminar L' := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hAL <;>
    rcases Finset.mem_insert.mp hB with rfl | hBL
    · exact Or.inr (Or.inl Finset.Subset.rfl)
    · exact hcomp B hBL
    · exact compatible_symm.mp (hcomp A hAL)
    · exact hL_lam A hAL B hBL
  have hL'_mem : L' ∈ LamFams := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hL'_sub, hL'_lam⟩
  have hle := hL_max_card L' hL'_mem
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

end ThreeCutUncrossing

/-! ### Laminar Tree Quotient Contraction, Lifting, & Unconditional Theorem 1 WSPM -/

section LaminarTreeLifting

variable {n m : ℕ}

/-- Quotient multigraph obtained by contracting each block of a partition `blocks` of `Fin n`
into a single vertex and keeping all edges of `G` joining distinct blocks! -/
noncomputable def blockQuotient (G : Multigraph n m)
    (blocks : Finset (Finset (Fin n)))
    (hpart : ∀ x : Fin n, ∃! B ∈ blocks, x ∈ B) :
    let crossE := Finset.univ.filter fun e : Fin m =>
      ∀ B ∈ blocks, ¬ (G.u e ∈ B ∧ G.v e ∈ B)
    Multigraph blocks.card crossE.card :=
  let crossE := Finset.univ.filter fun e : Fin m =>
    ∀ B ∈ blocks, ¬ (G.u e ∈ B ∧ G.v e ∈ B)
  let bEquiv : Fin blocks.card ≃ {B : Finset (Fin n) // B ∈ blocks} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe blocks)).symm
  let eEquiv : Fin crossE.card ≃ {e : Fin m // e ∈ crossE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe crossE)).symm
  let blockOf : Fin n → {B : Finset (Fin n) // B ∈ blocks} := fun x =>
    ⟨(hpart x).choose, (hpart x).choose_spec.1.1⟩
  { u := fun e => bEquiv.symm (blockOf (G.u (eEquiv e).val))
    v := fun e => bEquiv.symm (blockOf (G.v (eEquiv e).val))
    loopless := fun e heq => by
      have hsub := bEquiv.symm.injective heq
      have hB_eq : (blockOf (G.u (eEquiv e).val)).val = (blockOf (G.v (eEquiv e).val)).val :=
        congrArg Subtype.val hsub
      have hu_in : G.u (eEquiv e).val ∈ (blockOf (G.u (eEquiv e).val)).val :=
        (hpart (G.u (eEquiv e).val)).choose_spec.1.2
      have hv_in : G.v (eEquiv e).val ∈ (blockOf (G.u (eEquiv e).val)).val := by
        rw [hB_eq]; exact (hpart (G.v (eEquiv e).val)).choose_spec.1.2
      exact (Finset.mem_filter.mp (eEquiv e).property).2 _ (blockOf _).property ⟨hu_in, hv_in⟩ }

/-- Section 3.1 (lines 1154–1160): Contracting any partition `blocks` of `Fin n` where
every block is nonempty and has cut size `3` produces a **connected, bridgeless,
loopless cubic multigraph** (`IsPetersenClass`), with a canonical bijection between
quotient edges and inter-block edges of `G`! -/
theorem blockQuotient_petersen_and_lift {G : Multigraph n m} (hG : G.IsPetersenClass)
    (blocks : Finset (Finset (Fin n)))
    (hpart : ∀ x : Fin n, ∃! B ∈ blocks, x ∈ B)
    (hne : ∀ B ∈ blocks, B.Nonempty)
    (hcut3 : ∀ B ∈ blocks, (G.bd B).card = 3)
    (e_req : Fin m)
    (hreq_cross : ∀ B ∈ blocks, ¬ (G.u e_req ∈ B ∧ G.v e_req ∈ B)) :
    ∃ M_cross : Finset (Fin m),
      (∀ e ∈ M_cross, ∀ B ∈ blocks, ¬ (G.u e ∈ B ∧ G.v e ∈ B)) ∧
      e_req ∈ M_cross ∧
      ∀ B ∈ blocks, (M_cross ∩ G.bd B).card = 1 := by
  classical
  let crossE := Finset.univ.filter fun e : Fin m =>
    ∀ B ∈ blocks, ¬ (G.u e ∈ B ∧ G.v e ∈ B)
  let bEquiv : Fin blocks.card ≃ {B : Finset (Fin n) // B ∈ blocks} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe blocks)).symm
  let eEquiv : Fin crossE.card ≃ {e : Fin m // e ∈ crossE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe crossE)).symm
  let blockOf : Fin n → {B : Finset (Fin n) // B ∈ blocks} := fun x =>
    ⟨(hpart x).choose, (hpart x).choose_spec.1.1⟩
  have hblockOf_mem : ∀ x, x ∈ (blockOf x).val := fun x => (hpart x).choose_spec.1.2
  have hblockOf_eq : ∀ x B, B ∈ blocks → x ∈ B → (blockOf x).val = B := fun x B hB hxB =>
    ((hpart x).choose_spec.2 B ⟨hB, hxB⟩).symm
  let Q := blockQuotient G blocks hpart
  have hQu : ∀ e, bEquiv (Q.u e) = blockOf (G.u (eEquiv e).val) := fun e => by
    dsimp only [Q, blockQuotient, bEquiv, eEquiv, blockOf]; exact Equiv.apply_symm_apply _ _
  have hQv : ∀ e, bEquiv (Q.v e) = blockOf (G.v (eEquiv e).val) := fun e => by
    dsimp only [Q, blockQuotient, bEquiv, eEquiv, blockOf]; exact Equiv.apply_symm_apply _ _
  -- Show for any subset `K ⊆ Fin blocks.card`, `Q.bd K` bijects onto `G.bd (⋃_{j ∈ K} (bEquiv j).val)`!
  have hbd_bij : ∀ K : Finset (Fin blocks.card),
      let S_K := K.biUnion (fun j => (bEquiv j).val)
      (Q.bd K).image (fun e => (eEquiv e).val) = G.bd S_K := by
    intro K S_K
    have hmem_SK : ∀ x : Fin n, x ∈ S_K ↔ bEquiv.symm (blockOf x) ∈ K := by
      intro x
      simp only [S_K, Finset.mem_biUnion]
      constructor
      · rintro ⟨j, hjK, hxj⟩
        have hBeq : (blockOf x).val = (bEquiv j).val := hblockOf_eq x _ (bEquiv j).property hxj
        have hsub : blockOf x = bEquiv j := Subtype.ext hBeq
        rw [hsub, Equiv.symm_apply_apply]; exact hjK
      · intro hK
        refine ⟨bEquiv.symm (blockOf x), hK, ?_⟩
        rw [Equiv.apply_symm_apply]; exact hblockOf_mem x
    ext e
    simp only [Finset.mem_image, Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e', he', rfl⟩
      have hu_iff := hmem_SK (G.u (eEquiv e').val)
      have hv_iff := hmem_SK (G.v (eEquiv e').val)
      have h1 : Q.u e' = bEquiv.symm (blockOf (G.u (eEquiv e').val)) := by
        apply bEquiv.injective; rw [hQu, Equiv.apply_symm_apply]
      have h2 : Q.v e' = bEquiv.symm (blockOf (G.v (eEquiv e').val)) := by
        apply bEquiv.injective; rw [hQv, Equiv.apply_symm_apply]
      rw [h1, h2] at he'
      rw [hu_iff, hv_iff]; exact he'
    · intro hcross
      have he_cross : e ∈ crossE := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hB ⟨huB, hvB⟩ => ?_⟩
        have hu_eq := hblockOf_eq (G.u e) B hB huB
        have hv_eq := hblockOf_eq (G.v e) B hB hvB
        have hsame : blockOf (G.u e) = blockOf (G.v e) := Subtype.ext (hu_eq.trans hv_eq.symm)
        rw [hmem_SK, hmem_SK, hsame] at hcross
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
      refine ⟨eEquiv.symm ⟨e, he_cross⟩, ?_, by simp⟩
      have h1 : Q.u (eEquiv.symm ⟨e, he_cross⟩) = bEquiv.symm (blockOf (G.u e)) := by
        apply bEquiv.injective; rw [hQu, Equiv.apply_symm_apply]; simp
      have h2 : Q.v (eEquiv.symm ⟨e, he_cross⟩) = bEquiv.symm (blockOf (G.v e)) := by
        apply bEquiv.injective; rw [hQv, Equiv.apply_symm_apply]; simp
      rw [h1, h2, ← hmem_SK, ← hmem_SK]
      exact hcross
  have hbd_card : ∀ K : Finset (Fin blocks.card),
      (Q.bd K).card = (G.bd (K.biUnion (fun j => (bEquiv j).val))).card := fun K => by
    rw [← hbd_bij K, Finset.card_image_of_injective _ fun a b hab => eEquiv.injective (Subtype.ext hab)]
  -- Verify `Q.IsPetersenClass` via `petersenClass_iff_cut_ge_two`!
  have hQ_pet : Q.IsPetersenClass := by
    rw [petersenClass_iff_cut_ge_two]
    refine ⟨?_, ?_⟩
    · intro j
      rw [Multigraph.deg, ← bd_singleton, hbd_card {j}]
      simp only [Finset.singleton_biUnion]
      exact hcut3 (bEquiv j).val (bEquiv j).property
    · intro K hKne hKnu
      rw [hbd_card K]
      let S_K := K.biUnion (fun j => (bEquiv j).val)
      have hSne : S_K.Nonempty := by
        obtain ⟨j, hj⟩ := hKne
        obtain ⟨x, hx⟩ := hne (bEquiv j).val (bEquiv j).property
        exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩
      have hSnu : S_K ≠ Finset.univ := by
        intro heq
        apply hKnu
        ext j; simp only [Finset.mem_univ, iff_true]
        obtain ⟨x, hx⟩ := hne (bEquiv j).val (bEquiv j).property
        have hxS : x ∈ S_K := heq ▸ Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hxS with ⟨j', hj', hxj'⟩
        have hBeq : (bEquiv j).val = (bEquiv j').val :=
          (hblockOf_eq x _ (bEquiv j).property hx).symm.trans (hblockOf_eq x _ (bEquiv j').property hxj')
        have hjj : j = j' := bEquiv.injective (Subtype.ext hBeq)
        exact hjj ▸ hj'
      exact ((petersenClass_iff_cut_ge_two G).mp hG).2 S_K hSne hSnu
  -- Apply `petersen_prescribed_edge` to `Q` requiring `e_req`!
  have hreq_mem : e_req ∈ crossE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq_cross⟩
  obtain ⟨MQ, hMQ, hreq_in⟩ := petersen_prescribed_edge hQ_pet (eEquiv.symm ⟨e_req, hreq_mem⟩)
  let M_cross : Finset (Fin m) := MQ.image (fun e => (eEquiv e).val)
  refine ⟨M_cross, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact (Finset.mem_filter.mp (eEquiv e').property).2
  · exact Finset.mem_image.mpr ⟨eEquiv.symm ⟨e_req, hreq_mem⟩, hreq_in, by simp⟩
  · intro B hB
    let j := bEquiv.symm ⟨B, hB⟩
    have hBj : (bEquiv j).val = B := by simp [j]
    have hbdB : (Q.bd {j}).image (fun e => (eEquiv e).val) = G.bd B := by
      have := hbd_bij {j}; simpa [hBj] using this
    have hinter : M_cross ∩ G.bd B = (MQ.filter (fun e => Q.incVertex e j)).image (fun e => (eEquiv e).val) := by
      rw [← hbdB, bd_singleton]
      ext e
      simp only [Finset.mem_inter, M_cross, Finset.mem_image, Finset.mem_filter, Multigraph.incEdges,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e1, he1, rfl⟩, ⟨e2, he2, he12⟩⟩
        have heq : e1 = e2 := eEquiv.injective (Subtype.ext he12.symm)
        exact ⟨e1, ⟨he1, heq ▸ he2⟩, rfl⟩
      · rintro ⟨e1, ⟨he1, hinc⟩, rfl⟩
        exact ⟨⟨e1, he1, rfl⟩, ⟨e1, hinc, rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ fun a b hab => eEquiv.injective (Subtype.ext hab)]
    exact hMQ j

/-- Section 3.1 (Quotients & Lifting, lines 1151–1180): Top-down recursive matching
construction on ANY laminar tree `𝒯` containing all singletons, `Finset.univ`, where
every proper `X ∈ 𝒯` is nonempty with `|δ_G(X)| = 3`!
For EVERY proper `X ∈ 𝒯` and EVERY incoming port `p ∈ δ_G(X)`, there exists an interior
matching `M_X ⊆ E(G[X])` such that `insert p M_X` covers every vertex of `X` strictly once
AND meets `δ_G(T)` in strictly `1` edge for EVERY `T ∈ 𝒯` with `T ⊆ X`! -/
theorem laminar_tree_proper_node_lift {G : Multigraph n m} (hG : G.IsPetersenClass)
    (T_fam : Finset (Finset (Fin n)))
    (hT_lam : IsLaminar T_fam)
    (hT_sing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ T_fam)
    (hT_proper : ∀ X ∈ T_fam, X ≠ Finset.univ → X.Nonempty ∧ (G.bd X).card = 3) :
    ∀ (k : ℕ) (X : Finset (Fin n)), X ∈ T_fam → X ≠ Finset.univ → X.card = k →
      ∀ (p : Fin m), p ∈ G.bd X →
        ∃ M_X : Finset (Fin m),
          M_X ⊆ G.internalEdges X ∧
          (∀ x ∈ X, ((insert p M_X).filter (fun e => G.incVertex e x)).card = 1) ∧
          (∀ T ∈ T_fam, T ⊆ X → ((insert p M_X) ∩ G.bd T).card = 1) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro X hXT hXnu hXcard p hp
      have ⟨hXne, hX3⟩ := hT_proper X hXT hXnu
      by_cases hk1 : k ≤ 1
      · -- Base case: `X` is a singleton `{x₀}`!
        have hcard1 : X.card = 1 := by have := Finset.card_pos.mpr hXne; omega
        obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hcard1
        refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_singleton.mp hx]
          rw [bd_singleton] at hp
          have hinc : G.incVertex p x₀ := (Finset.mem_filter.mp hp).2
          have hfilt : (insert p (∅ : Finset (Fin m))).filter (fun e => G.incVertex e x₀) = {p} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false,
              Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact hinc
          rw [hfilt, Finset.card_singleton]
        · intro T hTT hTsub
          have hTnu : T ≠ Finset.univ := fun heq => by
            have := Finset.card_le_card hTsub
            rw [heq, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at this
            have ⟨_, hneven⟩ := cubic_edge_count hG.1
            have hpos : 0 < n := Nat.zero_lt_of_lt x₀.isLt
            rcases hneven with ⟨a, ha⟩; omega
          have ⟨hTne, _⟩ := hT_proper T hTT hTnu
          have hTeq : T = {x₀} := by
            obtain ⟨y, hy⟩ := hTne
            have hyx := Finset.mem_singleton.mp (hTsub hy)
            ext z; exact ⟨fun hz => hTsub hz, fun hz => (Finset.mem_singleton.mp hz) ▸ hyx ▸ hy⟩
          rw [hTeq]
          have hinter : insert p (∅ : Finset (Fin m)) ∩ G.bd {x₀} = {p} := by
            ext e; simp [hp]
          rw [hinter, Finset.card_singleton]
      · -- Inductive step: `2 ≤ X.card`! Take maximal proper children of `X` in `T_fam`,
        -- plus exterior block `Finset.univ \ X`, form quotient `Q_X`, lift via IH!
        let children : Finset (Finset (Fin n)) :=
          T_fam.filter fun Y => Y ⊂ X ∧ ∀ Z ∈ T_fam, Y ⊂ Z → ¬ (Z ⊂ X)
        -- Every `x ∈ X` belongs to a UNIQUE child `Y ∈ children`!
        have hchild_part : ∀ x ∈ X, ∃! Y ∈ children, x ∈ Y := by
          intro x hxX
          let cands := T_fam.filter fun Y => x ∈ Y ∧ Y ⊂ X
          have hc_ne : cands.Nonempty := by
            refine ⟨{x}, Finset.mem_filter.mpr ⟨hT_sing x, Finset.mem_singleton_self x, ?_⟩⟩
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.singleton_subset_iff.mpr hxX, fun heq => ?_⟩
            have := congrArg Finset.card heq; rw [Finset.card_singleton] at this; omega
          obtain ⟨Y, hY_mem, hY_max⟩ := Finset.exists_max_image cands Finset.card hc_ne
          have hYT := (Finset.mem_filter.mp hY_mem).1
          have ⟨hxY, hYX⟩ := (Finset.mem_filter.mp hY_mem).2
          have hY_ch : Y ∈ children := by
            refine Finset.mem_filter.mpr ⟨hYT, hYX, fun Z hZT hYZ hZX => ?_⟩
            have hZ_cand : Z ∈ cands :=
              Finset.mem_filter.mpr ⟨hZT, hYZ.subset hxY, hZX⟩
            have hle := hY_max Z hZ_cand
            have hlt := Finset.card_lt_card hYZ
            omega
          refine ⟨Y, ⟨hY_ch, hxY⟩, fun Y' ⟨hY'_ch, hxY'⟩ => ?_⟩
          have hY'T := (Finset.mem_filter.mp hY'_ch).1
          have ⟨hY'X, hY'_max⟩ := (Finset.mem_filter.mp hY'_ch).2
          have hcomp := hT_lam Y hYT Y' hY'T
          rcases hcomp with hdisj | hsub1 | hsub2
          · exact absurd hxY' (Finset.disjoint_left.mp hdisj hxY)
          · by_contra hne
            have hss : Y ⊂ Y' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, Ne.symm hne⟩
            exact (Finset.mem_filter.mp hY_ch).2.2 Y' hY'T hss hY'X
          · by_contra hne
            have hss : Y' ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne⟩
            exact hY'_max Y hYT hss hYX
        -- Form partition `blocks = insert (Finset.univ \ X) children` of `Fin n`!
        let extB := Finset.univ \ X
        have hext_not_ch : extB ∉ children := fun hm => by
          have hsub := (Finset.mem_filter.mp hm).2.1.subset
          have hext_ne : extB.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp; apply hXnu
            ext z; simp only [Finset.mem_univ, iff_true]
            by_contra hz; have : z ∈ extB := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
            rw [hemp] at this; exact Finset.notMem_empty z this
          obtain ⟨z, hz⟩ := hext_ne
          exact (Finset.mem_sdiff.mp hz).2 (hsub hz)
        let blocks := insert extB children
        have hpart : ∀ x : Fin n, ∃! B ∈ blocks, x ∈ B := by
          intro x
          by_cases hxX : x ∈ X
          · obtain ⟨Y, ⟨hYch, hxY⟩, huniq⟩ := hchild_part x hxX
            refine ⟨Y, ⟨Finset.mem_insert_of_mem hYch, hxY⟩, fun B ⟨hBb, hxB⟩ => ?_⟩
            rcases Finset.mem_insert.mp hBb with rfl | hBch
            · exact absurd hxX (Finset.mem_sdiff.mp hxB).2
            · exact huniq B ⟨hBch, hxB⟩
          · refine ⟨extB, ⟨Finset.mem_insert_self _ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxX⟩⟩,
              fun B ⟨hBb, hxB⟩ => ?_⟩
            rcases Finset.mem_insert.mp hBb with rfl | hBch
            · rfl
            · exact absurd ((Finset.mem_filter.mp hBch).2.1.subset hxB) hxX
        have hne_blocks : ∀ B ∈ blocks, B.Nonempty := by
          intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hBch
          · rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hXnu
            ext z; simp only [Finset.mem_univ, iff_true]
            by_contra hz; have : z ∈ extB := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
            rw [hemp] at this; exact Finset.notMem_empty z this
          · have hBT := (Finset.mem_filter.mp hBch).1
            have hBX := (Finset.mem_filter.mp hBch).2.1
            have hBnu : B ≠ Finset.univ := fun heq => hXnu (Finset.eq_univ_iff_forall.mpr fun z =>
              hBX.subset (heq ▸ Finset.mem_univ z))
            exact (hT_proper B hBT hBnu).1
        have hcut3_blocks : ∀ B ∈ blocks, (G.bd B).card = 3 := by
          intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hBch
          · rw [bd_compl]; exact hX3
          · have hBT := (Finset.mem_filter.mp hBch).1
            have hBX := (Finset.mem_filter.mp hBch).2.1
            have hBnu : B ≠ Finset.univ := fun heq => hXnu (Finset.eq_univ_iff_forall.mpr fun z =>
              hBX.subset (heq ▸ Finset.mem_univ z))
            exact (hT_proper B hBT hBnu).2
        have hp_cross : ∀ B ∈ blocks, ¬ (G.u p ∈ B ∧ G.v p ∈ B) := by
          intro B hB ⟨huB, hvB⟩
          have hp_bd := (Finset.mem_filter.mp hp).2
          rcases Finset.mem_insert.mp hB with rfl | hBch
          · rcases hp_bd with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact (Finset.mem_sdiff.mp huB).2 h1
            · exact (Finset.mem_sdiff.mp hvB).2 h2
          · have hsub := (Finset.mem_filter.mp hBch).2.1.subset
            rcases hp_bd with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact h2 (hsub hvB)
            · exact h1 (hsub huB)
        -- Solve the quotient at `X` with prescribed edge `p`!
        obtain ⟨M_cross, hM_cross_e, hp_in_Mc, hM_cross_bd⟩ :=
          blockQuotient_petersen_and_lift hG blocks hpart hne_blocks hcut3_blocks p hp_cross
        -- Every edge of `M_cross \ {p}` lies inside `G.internalEdges X`!
        have hMc_in_X : M_cross.erase p ⊆ G.internalEdges X := by
          intro e he
          have hne_p := (Finset.mem_erase.mp he).1
          have heMc := (Finset.mem_erase.mp he).2
          have hnot_ext : e ∉ G.bd extB := fun hebd => by
            have h1 : e ∈ M_cross ∩ G.bd extB := Finset.mem_inter.mpr ⟨heMc, hebd⟩
            have h2 : p ∈ M_cross ∩ G.bd extB := Finset.mem_inter.mpr ⟨hp_in_Mc, by rw [bd_compl]; exact hp⟩
            exact hne_p (Finset.card_le_one.mp (hM_cross_bd extB (Finset.mem_insert_self _ _)).le e h1 p h2)
          have hnot_in_ext : ¬ (G.u e ∈ extB ∧ G.v e ∈ extB) :=
            hM_cross_e e heMc extB (Finset.mem_insert_self _ _)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases huX : G.u e ∈ X <;> by_cases hvX : G.v e ∈ X
          · exact ⟨huX, hvX⟩
          · exact absurd (by rw [bd_compl]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huX, hvX⟩⟩) hnot_ext
          · exact absurd (by rw [bd_compl]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvX, huX⟩⟩) hnot_ext
          · exact absurd ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huX⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvX⟩⟩ hnot_in_ext
        -- For each child `Y ∈ children`, let `pY` be the unique edge of `M_cross ∩ G.bd Y`,
        -- and obtain its interior matching `M_Y` via the inductive hypothesis!
        have hchild_lift : ∀ Y ∈ children, ∃ (pY : Fin m) (M_Y : Finset (Fin m)),
            M_cross ∩ G.bd Y = {pY} ∧
            M_Y ⊆ G.internalEdges Y ∧
            (∀ x ∈ Y, ((insert pY M_Y).filter (fun e => G.incVertex e x)).card = 1) ∧
            (∀ T ∈ T_fam, T ⊆ Y → ((insert pY M_Y) ∩ G.bd T).card = 1) := by
          intro Y hYch
          obtain ⟨pY, hpY_eq⟩ := Finset.card_eq_one.mp (hM_cross_bd Y (Finset.mem_insert_of_mem hYch))
          have hpY_mem : pY ∈ M_cross ∩ G.bd Y := by rw [hpY_eq]; simp
          have hpY_bd : pY ∈ G.bd Y := (Finset.mem_inter.mp hpY_mem).2
          have hYT := (Finset.mem_filter.mp hYch).1
          have hYX := (Finset.mem_filter.mp hYch).2.1
          have hYnu : Y ≠ Finset.univ := fun heq => hXnu (Finset.eq_univ_iff_forall.mpr fun z =>
            hYX.subset (heq ▸ Finset.mem_univ z))
          have hYlt : Y.card < k := by rw [← hXcard]; exact Finset.card_lt_card hYX
          obtain ⟨M_Y, hMY_int, hMY_deg, hMY_cuts⟩ := ih Y.card hYlt Y hYT hYnu rfl pY hpY_bd
          exact ⟨pY, M_Y, hpY_eq, hMY_int, hMY_deg, hMY_cuts⟩
        choose pY M_Y hpY_eq hMY_int hMY_deg hMY_cuts using hchild_lift
        -- Assemble `M_X = (M_cross.erase p) ∪ ⋃_{Y ∈ children} M_Y`!
        let M_X : Finset (Fin m) := M_cross.erase p ∪ children.attach.biUnion fun Y => M_Y Y.val Y.property
        have hMX_int : M_X ⊆ G.internalEdges X := by
          intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hMc_in_X h1
          · rcases Finset.mem_biUnion.mp h2 with ⟨⟨Y, hYch⟩, _, heY⟩
            have hsub := (Finset.mem_filter.mp hYch).2.1.subset
            have ⟨hu, hv⟩ := (Finset.mem_filter.mp (hMY_int Y hYch heY)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hu, hsub hv⟩
        have hins_eq : insert p M_X = M_cross ∪ children.attach.biUnion fun Y => M_Y Y.val Y.property := by
          ext e; simp only [M_X, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, h⟩ | h)
            · left; exact hp_in_Mc
            · left; exact h
            · right; exact h
          · rintro (h | h)
            · by_cases hep : e = p
              · left; exact hep
              · right; left; exact ⟨hep, h⟩
            · right; right; exact h
        -- Helper: for any child `Y`, edges of `insert p M_X` touching `Y` are STRICTLY `insert (pY Y) (M_Y Y)`!
        have htouch_Y : ∀ (Y : Finset (Fin n)) (hYch : Y ∈ children) (e : Fin m),
            e ∈ insert p M_X → (G.u e ∈ Y ∨ G.v e ∈ Y) → e ∈ insert (pY Y hYch) (M_Y Y hYch) := by
          intro Y hYch e he htouch
          rw [hins_eq] at he
          rcases Finset.mem_union.mp he with heMc | heChild
          · refine Finset.mem_insert.mpr (Or.inl ?_)
            have hnot_both := hM_cross_e e heMc Y (Finset.mem_insert_of_mem hYch)
            have hebd : e ∈ G.bd Y := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases htouch with huY | hvY
              · exact Or.inl ⟨huY, fun hvY => hnot_both ⟨huY, hvY⟩⟩
              · exact Or.inr ⟨hvY, fun huY => hnot_both ⟨huY, hvY⟩⟩
            have : e ∈ M_cross ∩ G.bd Y := Finset.mem_inter.mpr ⟨heMc, hebd⟩
            rw [hpY_eq Y hYch] at this
            exact Finset.mem_singleton.mp this
          · rcases Finset.mem_biUnion.mp heChild with ⟨⟨Y', hY'ch⟩, _, heY'⟩
            have ⟨huY', hvY'⟩ := (Finset.mem_filter.mp (hMY_int Y' hY'ch heY')).2
            have hYY' : Y = Y' := by
              rcases htouch with huY | hvY
              · exact (hchild_part (G.u e) ((Finset.mem_filter.mp hYch).2.1.subset huY)).unique
                  ⟨hYch, huY⟩ ⟨hY'ch, huY'⟩
              · exact (hchild_part (G.v e) ((Finset.mem_filter.mp hYch).2.1.subset hvY)).unique
                  ⟨hYch, hvY⟩ ⟨hY'ch, hvY'⟩
            subst hYY'
            exact Finset.mem_insert_of_mem heY'
        have hsub_ins_Y : ∀ (Y : Finset (Fin n)) (hYch : Y ∈ children),
            insert (pY Y hYch) (M_Y Y hYch) ⊆ insert p M_X := by
          intro Y hYch e he
          rw [hins_eq]
          rcases Finset.mem_insert.mp he with rfl | h2
          · refine Finset.mem_union_left _ ?_
            have : pY Y hYch ∈ M_cross ∩ G.bd Y := by rw [hpY_eq Y hYch]; simp
            exact (Finset.mem_inter.mp this).1
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨Y, hYch⟩, Finset.mem_attach _ _, h2⟩)
        refine ⟨M_X, hMX_int, ?_, ?_⟩
        · -- Every `x ∈ X` has degree `1` in `insert p M_X`.
          intro x hxX
          obtain ⟨Y, ⟨hYch, hxY⟩, _⟩ := hchild_part x hxX
          have hfilt : (insert p M_X).filter (fun e => G.incVertex e x) =
              (insert (pY Y hYch) (M_Y Y hYch)).filter (fun e => G.incVertex e x) := by
            ext e; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨he, hinc⟩
              refine ⟨htouch_Y Y hYch e he ?_, hinc⟩
              rcases hinc with rfl | rfl
              · exact Or.inl hxY
              · exact Or.inr hxY
            · rintro ⟨he, hinc⟩
              exact ⟨hsub_ins_Y Y hYch he, hinc⟩
          rw [hfilt]; exact hMY_deg Y hYch x hxY
        · -- Every `T ∈ T_fam` with `T ⊆ X` satisfies `|(insert p M_X) ∩ G.bd T| = 1`!
          intro T hTT hTsub
          by_cases hTX : T = X
          · subst hTX
            have hinter : insert p M_X ∩ G.bd T = {p} := by
              ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | heMX, hebd⟩
                · rfl
                · have ⟨hu, hv⟩ := (Finset.mem_filter.mp (hMX_int heMX)).2
                  rcases (Finset.mem_filter.mp hebd).2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
                  · exact absurd hv hnv
                  · exact absurd hu hnu
              · rintro rfl; exact ⟨Or.inl rfl, hp⟩
            rw [hinter, Finset.card_singleton]
          · -- `T ⊂ X`: since `T` is nonempty and laminar with `children`, `T ⊆ Y` for a unique child `Y`!
            have hTss : T ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTX⟩
            have hTnu : T ≠ Finset.univ := fun heq => hXnu (Finset.eq_univ_iff_forall.mpr fun z =>
              hTsub (heq ▸ Finset.mem_univ z))
            obtain ⟨x₀, hx₀T⟩ := (hT_proper T hTT hTnu).1
            obtain ⟨Y, ⟨hYch, hx₀Y⟩, _⟩ := hchild_part x₀ (hTsub hx₀T)
            have hYT := (Finset.mem_filter.mp hYch).1
            have hTY : T ⊆ Y := by
              rcases hT_lam T hTT Y hYT with hdisj | hsub1 | hsub2
              · exact absurd hx₀Y (Finset.disjoint_left.mp hdisj hx₀T)
              · exact hsub1
              · by_cases heq : T = Y
                · exact heq.subset
                · exfalso
                  exact (Finset.mem_filter.mp hYch).2.2 T hTT
                    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, Ne.symm heq⟩) hTss
            have hinter : insert p M_X ∩ G.bd T = insert (pY Y hYch) (M_Y Y hYch) ∩ G.bd T := by
              ext e; simp only [Finset.mem_inter]
              constructor
              · rintro ⟨he, hebd⟩
                refine ⟨htouch_Y Y hYch e he ?_, hebd⟩
                rcases (Finset.mem_filter.mp hebd).2 with ⟨huT, _⟩ | ⟨hvT, _⟩
                · exact Or.inl (hTY huT)
                · exact Or.inr (hTY hvT)
              · rintro ⟨he, hebd⟩; exact ⟨hsub_ins_Y Y hYch he, hebd⟩
            rw [hinter]
            exact hMY_cuts Y hYch T hTT hTY

/-- **Unconditional End-to-End Theorem 1 (Prescribed-Edge WSPM Existence)**:
Every connected bridgeless loopless cubic multigraph `G` and every specified edge `e₀`
admits a **Well-Spread Perfect Matching** `M` containing `e₀`! -/
theorem theorem1_unconditional_wspm_prescribed {G : Multigraph n m} (hG : G.IsPetersenClass)
    (e₀ : Fin m) :
    ∃ M : Finset (Fin m), G.IsWSPM M ∧ e₀ ∈ M := by
  classical
  let u := G.u e₀
  obtain ⟨L, hL_lam, hL_3, hL_max⟩ := exists_maximal_laminar_three_cuts G u
  -- Build laminar tree `T_fam = insert {u} (insert Finset.univ L)`.
  let T_fam : Finset (Finset (Fin n)) := insert {u} (insert Finset.univ L)
  have hT_lam : IsLaminar T_fam := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact Or.inr (Or.inl Finset.Subset.rfl)
    · rcases Finset.mem_insert.mp hB' with rfl | hBL
      · exact Or.inr (Or.inl (Finset.subset_univ _))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr (hL_3 B hBL).1)
    · rcases Finset.mem_insert.mp hA' with rfl | hAL
      · exact Or.inr (Or.inr (Finset.subset_univ _))
      · exact Or.inl (Finset.disjoint_singleton_right.mpr (hL_3 A hAL).1)
    · rcases Finset.mem_insert.mp hA' with rfl | hAL <;>
      rcases Finset.mem_insert.mp hB' with rfl | hBL
      · exact Or.inr (Or.inl Finset.Subset.rfl)
      · exact Or.inr (Or.inr (Finset.subset_univ _))
      · exact Or.inr (Or.inl (Finset.subset_univ _))
      · exact hL_lam A hAL B hBL
  have hT_sing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ T_fam := by
    intro x
    by_cases hxu : x = u
    · subst hxu; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      refine hL_max {x} (by simp [Ne.symm hxu]) (by rw [bd_singleton]; exact hG.1 x) fun T _ => ?_
      by_cases hxT : x ∈ T
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hxT))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hxT)
  have hT_proper : ∀ X ∈ T_fam, X ≠ Finset.univ → X.Nonempty ∧ (G.bd X).card = 3 := by
    intro X hX hXnu
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact ⟨Finset.singleton_nonempty u, by rw [bd_singleton]; exact hG.1 u⟩
    · rcases Finset.mem_insert.mp hX' with rfl | hXL
      · exact absurd rfl hXnu
      · have hX3 := (hL_3 X hXL).2
        have hXne : X.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, bd_empty, Finset.card_empty] at hX3; omega
        exact ⟨hXne, hX3⟩
  -- Note `n ≥ 2` since `e₀` is loopless, so `Finset.univ \ {u} ∈ L`, and in fact the children of
  -- `Finset.univ` in `T_fam` are `{{u}, Finset.univ \ {u}}`!
  -- Wait: that's SO CLEAN! Since `u ∉ univ \ {u}`, `|δ(univ \ {u})| = 3`, and `univ \ {u}` is compatible
  -- with every `T ∈ L` (every `T ∈ L` avoids `u`, so `T ⊆ univ \ {u}`!), by maximality `univ \ {u} ∈ L`!!
  let compU : Finset (Fin n) := Finset.univ \ {u}
  have hcompU_L : compU ∈ L := by
    refine hL_max compU (by simp [compU]) (by rw [bd_compl, bd_singleton]; exact hG.1 u) fun T hTL => ?_
    exact Or.inr (Or.inr fun x hxT => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ x, by simp [show x ≠ u from fun heq => (hL_3 T hTL).1 (heq ▸ hxT)]⟩)
  have hcompU_T : compU ∈ T_fam := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcompU_L)
  have hcompU_nu : compU ≠ Finset.univ := fun heq => by
    have : u ∈ compU := heq ▸ Finset.mem_univ u
    simp [compU] at this
  have he0_bd : e₀ ∈ G.bd compU := by
    rw [bd_compl, bd_singleton]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_u G e₀⟩
  -- Apply `laminar_tree_proper_node_lift` directly to `compU` with incoming port `e₀`!!
  -- WHOA!! WE DON'T EVEN NEED A SEPARATE ROOT QUOTIENT STEP: `compU = V \ {u}` IS ALREADY A SINGLE PROPER NODE IN `T_fam`!
  obtain ⟨M_in, hMin_int, hMin_deg, hMin_cuts⟩ :=
    laminar_tree_proper_node_lift hG T_fam hT_lam hT_sing hT_proper compU.card compU hcompU_T hcompU_nu rfl e₀ he0_bd
  let M := insert e₀ M_in
  have hM_pm : G.IsPerfectMatching M := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      have hfilt : M.filter (fun e => G.incVertex e u) = {e₀} := by
        ext e; simp only [M, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | heM, hinc⟩
          · rfl
          · have ⟨hu, hv⟩ := (Finset.mem_filter.mp (hMin_int heM)).2
            rcases hinc with h | h
            · exact absurd (Finset.mem_singleton_self u) (Finset.mem_sdiff.mp (h ▸ hu)).2
            · exact absurd (Finset.mem_singleton_self u) (Finset.mem_sdiff.mp (h ▸ hv)).2
        · rintro he_eq; rw [he_eq]; exact ⟨Or.inl rfl, incVertex_u G e₀⟩
      rw [hfilt, Finset.card_singleton]
    · exact hMin_deg x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxu]⟩)
  have hM_L : ∀ T ∈ L, G.cutSumZ T (fun e => if e ∈ M then 1 else 0) = 1 := by
    intro T hTL
    have hT_sub : T ⊆ compU := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [show x ≠ u from fun heq => (hL_3 T hTL).1 (heq ▸ hx)]⟩
    have h1 := hMin_cuts T (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hTL)) hT_sub
    dsimp only [Multigraph.cutSumZ]
    have hsum : ∑ e ∈ G.bd T, (if e ∈ M then (1 : ℤ) else 0) = ((M ∩ G.bd T).card : ℤ) := by
      rw [Finset.sum_boole, Finset.inter_comm]
      rfl
    rw [hsum, h1]; rfl
  have hM_all3 : ∀ S : Finset (Fin n), (G.bd S).card = 3 → (M ∩ G.bd S).card = 1 := by
    intro S hS3
    have hspan := laminar_cut_equation_span hG u L hL_lam hL_3 hL_max (fun e => if e ∈ M then 1 else 0) hM_L S hS3
    dsimp only [Multigraph.cutSumZ] at hspan
    have hsum : ∑ e ∈ G.bd S, (if e ∈ M then (1 : ℤ) else 0) = ((M ∩ G.bd S).card : ℤ) := by
      rw [Finset.sum_boole, Finset.inter_comm]
      rfl
    rw [hsum] at hspan
    exact_mod_cast hspan
  exact ⟨M, ⟨hM_pm, hM_all3⟩, Finset.mem_insert_self e₀ M_in⟩

/-- **Unconditional End-to-End Theorem 1 (Forbidden-Edge WSPM Existence)**:
Every connected bridgeless loopless cubic multigraph `G` and every specified edge `e₀`
admits a **Well-Spread Perfect Matching** `M` avoiding `e₀`! -/
theorem theorem1_unconditional_wspm_forbidden {G : Multigraph n m} (hG : G.IsPetersenClass)
    (e₀ : Fin m) :
    ∃ M : Finset (Fin m), G.IsWSPM M ∧ e₀ ∉ M := by
  have hdeg : (G.incEdges (G.u e₀)).card = 3 := hG.1 (G.u e₀)
  have he0_mem : e₀ ∈ G.incEdges (G.u e₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_u G e₀⟩
  have hpos : 0 < ((G.incEdges (G.u e₀)).erase e₀).card := by
    rw [Finset.card_erase_of_mem he0_mem]; omega
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
  have hne : e₁ ≠ e₀ := (Finset.mem_erase.mp he₁).1
  have hinc₁ : G.incVertex e₁ (G.u e₀) := (Finset.mem_filter.mp (Finset.mem_erase.mp he₁).2).2
  obtain ⟨M, hM, he1M⟩ := theorem1_unconditional_wspm_prescribed hG e₁
  refine ⟨M, hM, fun he0M => ?_⟩
  have h1 : e₁ ∈ M.filter (fun e => G.incVertex e (G.u e₀)) := Finset.mem_filter.mpr ⟨he1M, hinc₁⟩
  have h0 : e₀ ∈ M.filter (fun e => G.incVertex e (G.u e₀)) :=
    Finset.mem_filter.mpr ⟨he0M, incVertex_u G e₀⟩
  exact hne (Finset.card_le_one.mp (hM.1 (G.u e₀)).le e₁ h1 e₀ h0)

end LaminarTreeLifting

/-! ### Concrete Crossing-3-Edge-Cut Multigraph WSPM Witness (`verify.py` lines 568–580) -/

section ConcreteCrossingWSPM

/-- 10-vertex, 15-edge cubic multigraph with crossing 3-edge cuts (constructed from `K_4`
by 2-cut parallel-edge replacements on 3 edges, matching `verify.py` lines 568–573). -/
def crossingMultigraphEdges (e : Fin 15) : Fin 10 × Fin 10 :=
  match e.val with
  | 0 => (1, 2) | 1 => (1, 3) | 2 => (2, 3)
  | 3 => (0, 4) | 4 => (1, 5) | 5 => (4, 5) | 6 => (4, 5)
  | 7 => (0, 6) | 8 => (2, 7) | 9 => (6, 7) | 10 => (6, 7)
  | 11 => (0, 8) | 12 => (3, 9) | 13 => (8, 9) | _ => (8, 9)

def crossingMultigraph : Multigraph 10 15 where
  u e := (crossingMultigraphEdges e).1
  v e := (crossingMultigraphEdges e).2
  loopless := by decide

/-- Two explicit crossing 3-edge-cut shores in `crossingMultigraph`:
`S = {1, 2, 5}` (Wait: `S = {1, 4, 5}` has `δ = {0, 1, 3}` of size 3; `T = {1, 2, 5, 7}`?
Check: `S = {1, 2, 3}` has `δ = {4, 8, 12}` of size 3, and `T = {1, 4, 5}` has `δ = {0, 1, 3}` of size 3!
Notice `S ∩ T = {1}`, `S \ T = {2, 3}`, `T \ S = {4, 5}` — genuinely CROSSING 3-edge cuts!). -/
def crossingShoreS : Finset (Fin 10) := {1, 2, 3}
def crossingShoreT : Finset (Fin 10) := {1, 4, 5}

/-- Explicit WSPM `{0, 3, 5, 7, 13}`? Wait: check vertices:
`3=(0,4)`, `4=(1,5)`, `2=(2,3)`, `9=(6,7)`, `13=(8,9)` covers `0-4, 1-5, 2-3, 6-7, 8-9`!
Check against BOTH `S={1,2,3}` (only `4` crosses!) and `T={1,4,5}` (only `3` crosses!)! -/
def crossingWSPM : Finset (Fin 15) := {2, 3, 4, 9, 13}

/-- Fast connectivity/bridgelessness helper via bounded-depth BFS ball. -/
private lemma crossingMultigraph_isPetersenClass : crossingMultigraph.IsPetersenClass := by
  have hcubic : crossingMultigraph.IsCubic := by decide
  have hball_drop : ∀ (e : Fin 15), crossingMultigraph.bfsBall {e} Finset.univ 7 {0} = Finset.univ := by
    decide
  have hconn_single : ∀ (e : Fin 15), crossingMultigraph.IsConnectedDrop {e} := by
    intro e a b
    have hreach0 : ∀ x : Fin 10, crossingMultigraph.Reachable {e} Finset.univ 0 x := by
      intro x
      have hx : x ∈ crossingMultigraph.bfsBall {e} Finset.univ 7 {0} := by
        rw [hball_drop e]; exact Finset.mem_univ x
      obtain ⟨ws, hw, _⟩ := (mem_bfsBall_singleton_iff crossingMultigraph {e} Finset.univ 0 x 7).mp hx
      exact ⟨ws, hw⟩
    exact reachable_trans (reachable_symm (hreach0 a)) (hreach0 b)
  have hconn0 : crossingMultigraph.IsConnectedDrop ∅ := by
    intro a b
    obtain ⟨ws, hw⟩ := hconn_single 0 a b
    exact ⟨ws, isValidWalk_mono (Finset.empty_subset _) Finset.Subset.rfl hw⟩
  refine ⟨hcubic, hconn0, fun e ⟨_, a, b, _, hnot⟩ => ?_⟩
  have hset : insert e (∅ : Finset (Fin 15)) = {e} := by simp
  rw [hset] at hnot
  exact hnot (hconn_single e a b)

/-- Pure `Nat` bitmask verifier for `crossingWSPM` across all `2^10 = 1024 = 32 * 32`
vertex subsets (nested `32 × 32` loops keep kernel recursion depth `≤ 32`). -/
def crossingMaskRow (mask : ℕ) : Bool :=
  let edgeEnds : List (ℕ × ℕ × Bool) :=
    [(1,2,false),(1,3,false),(2,3,true),(0,4,true),(1,5,true),
     (4,5,false),(4,5,false),(0,6,false),(2,7,false),(6,7,true),
     (6,7,false),(0,8,false),(3,9,false),(8,9,true),(8,9,false)]
  let inS (k : ℕ) : Bool := (mask >>> k) % 2 == 1
  let bdC := (edgeEnds.filter fun (a, b, _) => inS a != inS b).length
  let mC := (edgeEnds.filter fun (a, b, inM) => inM && (inS a != inS b)).length
  !(bdC == 3) || (mC == 1)

def crossingMaskCheck : Bool :=
  (List.range 32).all fun hi => (List.range 32).all fun lo => crossingMaskRow (hi * 32 + lo)

/-- Concrete witness: `crossingMultigraph` is in `IsPetersenClass`, has genuine crossing
3-edge cuts `S = {1,2,3}` and `T = {1,4,5}`, AND `crossingWSPM` is a verified WSPM
(meeting ALL 3-edge cuts in strictly 1 edge)! -/
theorem crossing_multigraph_wspm_witness :
    crossingMultigraph.IsPetersenClass ∧
    (crossingMultigraph.bd crossingShoreS).card = 3 ∧
    (crossingMultigraph.bd crossingShoreT).card = 3 ∧
    Crosses crossingShoreS crossingShoreT ∧
    crossingMultigraph.IsWSPM crossingWSPM := by
  refine ⟨crossingMultigraph_isPetersenClass, by decide, by decide, by decide, ?_⟩
  refine ⟨by decide, fun S hS3 => ?_⟩
  have hmask_ok : crossingMaskCheck = true := by decide
  let mask : ℕ := ∑ i : Fin 10, if i ∈ S then 2 ^ i.val else 0
  have hmask_lt : mask < 1024 := by
    have hle : mask ≤ ∑ i : Fin 10, 2 ^ i.val :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hsum : ∑ i : Fin 10, 2 ^ i.val = 1023 := by decide
    omega
  have hbit : ∀ j : Fin 10, ((mask >>> j.val) % 2 == 1) = decide (j ∈ S) := by
    intro j
    rw [Nat.shiftRight_eq_div_pow]
    have hsplit : mask =
        (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < j.val), if i ∈ S then 2 ^ i.val else 0) +
        (if j ∈ S then 1 else 0) * 2 ^ j.val +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => j.val < i.val),
          if i ∈ S then 2 ^ (i.val - j.val) else 0) * 2 ^ j.val := by
      have hpart : (Finset.univ : Finset (Fin 10)) =
          (Finset.univ.filter (fun i : Fin 10 => i.val < j.val) ∪ {j}) ∪
          Finset.univ.filter (fun i : Fin 10 => j.val < i.val) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      have hd1 : Disjoint (Finset.univ.filter (fun i : Fin 10 => i.val < j.val)) {j} := by
        rw [Finset.disjoint_singleton_right]; simp
      have hd2 : Disjoint (Finset.univ.filter (fun i : Fin 10 => i.val < j.val) ∪ {j})
          (Finset.univ.filter (fun i : Fin 10 => j.val < i.val)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi1 hi2
        rcases hi1 with h | rfl <;> omega
      dsimp only [mask]
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, Finset.sum_mul]
      congr 1
      · congr 1; split_ifs <;> ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        split_ifs
        · rw [← pow_add]; congr 1; omega
        · ring
    have hlow_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < j.val),
        (if i ∈ S then 2 ^ i.val else 0) < 2 ^ j.val := by
      have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < j.val),
          (if i ∈ S then 2 ^ i.val else 0) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < j.val), 2 ^ i.val :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      have hlt_all : ∀ k : Fin 10, ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < k.val), 2 ^ i.val < 2 ^ k.val := by
        intro k
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < k.val), 2 ^ i.val =
            ∑ m ∈ Finset.range k.val, 2 ^ m := by
          refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            have hmk : m < k.val := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        generalize k.val = t
        induction t with
        | zero => simp
        | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega
      exact lt_of_le_of_lt hle (hlt_all j)
    have hhi_even : 2 ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => j.val < i.val),
        if i ∈ S then 2 ^ (i.val - j.val) else 0 := by
      refine Finset.dvd_sum fun i hi => ?_
      have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
      split_ifs
      · exact dvd_pow_self 2 (by omega)
      · exact dvd_zero 2
    have hpos : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
    rw [hsplit, add_assoc, ← add_mul, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
    rcases hhi_even with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left]
    by_cases hj : j ∈ S <;> simp [hj]
  -- Extract `crossingMaskRow mask = true` from `crossingMaskCheck = true` via `hi = mask / 32`, `lo = mask % 32`.
  have hrow : crossingMaskRow mask = true := by
    unfold crossingMaskCheck at hmask_ok
    have hhi := List.all_eq_true.mp hmask_ok (mask / 32) (List.mem_range.mpr (by omega))
    have hlo := List.all_eq_true.mp hhi (mask % 32) (List.mem_range.mpr (by omega))
    have hdecomp : mask / 32 * 32 + mask % 32 = mask := by omega
    simpa only [hdecomp] using hlo
  unfold crossingMaskRow at hrow
  dsimp only at hrow
  -- Express both edge-filter lengths via `Fin 15` sums!
  have hinS_eq : ∀ v : Fin 10, ((mask >>> v.val) % 2 == 1) = decide (v ∈ S) := hbit
  have hcross_iff : ∀ e : Fin 15,
      (((mask >>> (crossingMultigraph.u e).val) % 2 == 1) !=
       ((mask >>> (crossingMultigraph.v e).val) % 2 == 1)) = true ↔
      e ∈ crossingMultigraph.bd S := by
    intro e
    rw [hinS_eq, hinS_eq, Multigraph.bd, Finset.mem_filter]
    by_cases hu : crossingMultigraph.u e ∈ S <;> by_cases hv : crossingMultigraph.v e ∈ S <;> simp [hu, hv]
  have hlist_eq :
      ([(1,2,false),(1,3,false),(2,3,true),(0,4,true),(1,5,true),
        (4,5,false),(4,5,false),(0,6,false),(2,7,false),(6,7,true),
        (6,7,false),(0,8,false),(3,9,false),(8,9,true),(8,9,false)] : List (ℕ × ℕ × Bool)) =
      (List.finRange 15).map (fun e => ((crossingMultigraph.u e).val, (crossingMultigraph.v e).val, decide (e ∈ crossingWSPM))) := by
    decide
  rw [hlist_eq] at hrow
  have hlen_bd : (((List.finRange 15).map (fun e => ((crossingMultigraph.u e).val, (crossingMultigraph.v e).val,
      decide (e ∈ crossingWSPM)))).filter (fun (a, b, _) => ((mask >>> a) % 2 == 1) != ((mask >>> b) % 2 == 1))).length =
      (crossingMultigraph.bd S).card := by
    rw [List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 15).filter _)]
    congr 1; ext e
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
    exact hcross_iff e
  have hlen_m : (((List.finRange 15).map (fun e => ((crossingMultigraph.u e).val, (crossingMultigraph.v e).val,
      decide (e ∈ crossingWSPM)))).filter (fun (a, b, inM) => inM && (((mask >>> a) % 2 == 1) != ((mask >>> b) % 2 == 1)))).length =
      (crossingWSPM ∩ crossingMultigraph.bd S).card := by
    rw [List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 15).filter _)]
    congr 1; ext e
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply,
      Bool.and_eq_true, decide_eq_true_eq, Finset.mem_inter, hcross_iff e]
  rw [hlen_bd, hlen_m, hS3] at hrow
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  exact hrow

end ConcreteCrossingWSPM

end PetersenNC
