module

public import PetersenNC.Defs
public import PetersenNC.Basic
public import PetersenNC.CertifiedCycle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PetersenNC

open Finset

/-!
# Section 2.1–2.2: Expander Splitting, Density Without Short Even Cycles,
# Fault-Tolerant Diameter, Witness Existence, and Lemma 2 (`lem:nest`)

Formalizes the complete analytic and combinatorial machinery of Sections 2.1–2.2
of the manuscript:
1. Induced-subgraph cut algebra (`inducedCut`, submodularity, posimodularity,
   clean-set cut invariance, induced handshaking).
2. Recursive expander decomposition with exact charging bound `k * |crossE| ≤ |W| * h`
   and mark bound `d ≤ 3|Z| + 2|crossE|` (`eq:exp`, `eq:marks`).
3. No-short-even-cycle density bound `4 |E(V)| ≤ 5 |V|` in simple triangle-free
   subcubic graphs of order `≤ 2^h` with no even cycle of length `≤ 256 h`
   (using exact `2 * 60^64 < 61^64`, low-boundary BFS ball, and vertex-disjoint
   fundamental odd cycles of length `≥ 5`).
4. Counting reduction `m ≤ 7(|Z| + d + L a)` (`eq:count`) and absorption (`eq:absorb`).
5. Expander fault-tolerant diameter `≤ 2(2kq + 12kh + 2)` (using exact
   `2 * (6k)^(12k) < (6k+1)^(12k)` for all `k ≥ 1`) and witness existence (`eq:witness`).
6. Lemma 2 (`lem:nest`): Nesting across different cycles under both the large-piece
   (`|H| > 4K`) and small-piece (common-root) rules.
-/

section ListIndexingHelpers

lemma list_get_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).get ⟨i, by simp; omega⟩ = l₁.get ⟨i, hi⟩ := by
  simp [List.get_eq_getElem, List.getElem_append_left hi]

lemma list_get_append_right {α : Type*} {l₁ l₂ : List α} {i : ℕ}
    (hle : l₁.length ≤ i) (hi : i < (l₁ ++ l₂).length) :
    (l₁ ++ l₂).get ⟨i, hi⟩ = l₂.get ⟨i - l₁.length, by simp at hi; omega⟩ := by
  simp [List.get_eq_getElem, List.getElem_append_right hle]

lemma list_get_reverse {α : Type*} (l : List α) (i : Fin l.reverse.length) :
    l.reverse.get i = l.get ⟨l.length - 1 - i.val, by have := i.isLt; simp at this; omega⟩ := by
  simp [List.get_eq_getElem, List.getElem_reverse]

lemma list_get_take {α : Type*} (l : List α) (k : ℕ) (i : Fin (l.take k).length) :
    (l.take k).get i = l.get ⟨i.val, by have := i.isLt; simp at this; omega⟩ := by
  simp [List.get_eq_getElem, List.getElem_take]

lemma list_get_drop {α : Type*} (l : List α) (k : ℕ) (i : Fin (l.drop k).length) :
    (l.drop k).get i = l.get ⟨k + i.val, by have := i.isLt; simp at this; omega⟩ := by
  simp [List.get_eq_getElem, List.getElem_drop]

lemma list_get_map {α β : Type*} (f : α → β) (l : List α) (i : Fin (l.map f).length) :
    (l.map f).get i = f (l.get ⟨i.val, by have := i.isLt; simp at this; omega⟩) := by
  simp [List.get_eq_getElem, List.getElem_map]

lemma list_get_range (k : ℕ) (i : Fin (List.range k).length) :
    (List.range k).get i = i.val := by
  simp [List.get_eq_getElem, List.getElem_range]

lemma list_exists_concat_eq_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ pre a, l = pre ++ [a] := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨[], x, rfl⟩
      | cons y ys =>
          obtain ⟨pre, a, hcat⟩ := ih (List.cons_ne_nil y ys)
          exact ⟨x :: pre, a, by rw [hcat]; rfl⟩

end ListIndexingHelpers

section InducedCutAlgebra

variable {n m : ℕ}

/-- The cut of `S` inside the induced subgraph `G[H]`: edges of `G.internalEdges H`
with one endpoint in `S` and one outside `S`. -/
def Multigraph.inducedCut (G : Multigraph n m) (H S : Finset (Fin n)) : Finset (Fin m) :=
  G.bd S ∩ G.internalEdges H

/-- Submodularity of induced cuts inside any piece `H`:
`|δ_H(A ∩ B)| + |δ_H(A ∪ B)| ≤ |δ_H(A)| + |δ_H(B)|`. -/
theorem inducedCut_submodular (G : Multigraph n m) (H A B : Finset (Fin n)) :
    (G.inducedCut H (A ∩ B)).card + (G.inducedCut H (A ∪ B)).card ≤
    (G.inducedCut H A).card + (G.inducedCut H B).card := by
  have hind : ∀ S : Finset (Fin n),
      (G.inducedCut H S).card =
        ∑ e ∈ G.internalEdges H, if e ∈ G.bd S then 1 else 0 := by
    intro S
    rw [Multigraph.inducedCut, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [hind (A ∩ B), hind (A ∪ B), hind A, hind B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := cut_indicator_inter_union G A B e
  have hle : ((if e ∈ G.bd (A ∩ B) then (1 : ℤ) else 0) + if e ∈ G.bd (A ∪ B) then 1 else 0) ≤
      (if e ∈ G.bd A then 1 else 0) + if e ∈ G.bd B then 1 else 0 := by
    have hnn : (0 : ℤ) ≤ 2 * (if e ∈ G.edgesBetween (A \ B) (B \ A) then 1 else 0) := by
      split_ifs <;> omega
    omega
  by_cases h1 : e ∈ G.bd (A ∩ B) <;> by_cases h2 : e ∈ G.bd (A ∪ B) <;>
  by_cases h3 : e ∈ G.bd A <;> by_cases h4 : e ∈ G.bd B <;>
  (simp only [h1, h2, h3, h4, ↓reduceIte] at hle ⊢; omega)

/-- Posimodularity of induced cuts inside any piece `H`:
`|δ_H(A \ B)| + |δ_H(B \ A)| ≤ |δ_H(A)| + |δ_H(B)|`. -/
theorem inducedCut_posimodular (G : Multigraph n m) (H A B : Finset (Fin n)) :
    (G.inducedCut H (A \ B)).card + (G.inducedCut H (B \ A)).card ≤
    (G.inducedCut H A).card + (G.inducedCut H B).card := by
  have hind : ∀ S : Finset (Fin n),
      (G.inducedCut H S).card =
        ∑ e ∈ G.internalEdges H, if e ∈ G.bd S then 1 else 0 := by
    intro S
    rw [Multigraph.inducedCut, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [hind (A \ B), hind (B \ A), hind A, hind B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := cut_indicator_sdiff G A B e
  have hle : ((if e ∈ G.bd (A \ B) then (1 : ℤ) else 0) + if e ∈ G.bd (B \ A) then 1 else 0) ≤
      (if e ∈ G.bd A then 1 else 0) + if e ∈ G.bd B then 1 else 0 := by
    have hnn : (0 : ℤ) ≤ 2 * (if e ∈ G.edgesBetween (A ∩ B) (Finset.univ \ (A ∪ B)) then 1 else 0) := by
      split_ifs <;> omega
    omega
  by_cases h1 : e ∈ G.bd (A \ B) <;> by_cases h2 : e ∈ G.bd (B \ A) <;>
  by_cases h3 : e ∈ G.bd A <;> by_cases h4 : e ∈ G.bd B <;>
  (simp only [h1, h2, h3, h4, ↓reduceIte] at hle ⊢; omega)

/-- Induced cut complement invariance inside `H`: `δ_H(H \ S) = δ_H(S)` when `S ⊆ H`. -/
theorem inducedCut_compl (G : Multigraph n m) (H S : Finset (Fin n)) (_hSH : S ⊆ H) :
    G.inducedCut H (H \ S) = G.inducedCut H S := by
  ext e
  simp only [Multigraph.inducedCut, Finset.mem_inter, Multigraph.bd, Multigraph.internalEdges,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨_, hu⟩, hv⟩ | ⟨⟨_, hv⟩, hu⟩, huH, hvH⟩
    · exact ⟨Or.inr ⟨by tauto, hu⟩, huH, hvH⟩
    · exact ⟨Or.inl ⟨by tauto, hv⟩, huH, hvH⟩
  · rintro ⟨⟨hu, hv⟩ | ⟨hv, hu⟩, huH, hvH⟩
    · exact ⟨Or.inr ⟨⟨hvH, hv⟩, fun h => h.2 hu⟩, huH, hvH⟩
    · exact ⟨Or.inl ⟨⟨huH, hu⟩, fun h => h.2 hv⟩, huH, hvH⟩

/-- If `S ⊆ H` consists solely of unmarked vertices (every `v ∈ S` has degree 3 inside `G[H]`
and `G` is cubic), then `δ_H S = δ_G S` (`clean_cut_eq_full_cut`). -/
theorem clean_cut_eq_full_cut {G : Multigraph n m} (hcubic : G.IsCubic)
    (H S : Finset (Fin n)) (_hSH : S ⊆ H)
    (hclean : ∀ v ∈ S, (G.incEdges v ∩ G.internalEdges H).card = 3) :
    G.inducedCut H S = G.bd S := by
  ext e
  simp only [Multigraph.inducedCut, Finset.mem_inter, and_iff_left_iff_imp]
  intro hbd
  have hinc_in : ∀ x ∈ S, G.incVertex e x → e ∈ G.internalEdges H := by
    intro x hx hinc
    have hsub : G.incEdges x ∩ G.internalEdges H ⊆ G.incEdges x := Finset.inter_subset_left
    have hcard : (G.incEdges x ∩ G.internalEdges H).card = (G.incEdges x).card := by
      rw [hclean x hx]; exact (hcubic x).symm
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have he_inc : e ∈ G.incEdges x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    rw [← heq] at he_inc
    exact (Finset.mem_inter.mp he_inc).2
  rcases (Finset.mem_filter.mp hbd).2 with ⟨huS, _⟩ | ⟨hvS, _⟩
  · exact hinc_in (G.u e) huS (incVertex_u G e)
  · exact hinc_in (G.v e) hvS (incVertex_v G e)

/-- Exact degree-sum / handshaking identity in any induced subgraph `G[V]`:
`∑_{v ∈ V} deg_V(v) = 2 * |E(V)|`. -/
theorem induced_handshaking (G : Multigraph n m) (V : Finset (Fin n)) :
    ∑ v ∈ V, (G.incEdges v ∩ G.internalEdges V).card = 2 * (G.internalEdges V).card := by
  have hrew : ∀ v ∈ V, (G.incEdges v ∩ G.internalEdges V).card =
      ∑ e ∈ G.internalEdges V, if G.u e = v ∨ G.v e = v then 1 else 0 := by
    intro v _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff : e ∈ G.incEdges v ↔ G.u e = v ∨ G.v e = v := by
      rw [Multigraph.incEdges, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Multigraph.incVertex]
    simp only [hiff]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hterm : ∀ e ∈ G.internalEdges V,
      (∑ v ∈ V, if G.u e = v ∨ G.v e = v then 1 else 0) = 2 := by
    intro e he
    have ⟨huV, hvV⟩ := (Finset.mem_filter.mp he).2
    have hne : G.u e ≠ G.v e := G.loopless e
    have hfilt : V.filter (fun v => G.u e = v ∨ G.v e = v) = {G.u e, G.v e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact ⟨huV, Or.inl rfl⟩
        · exact ⟨hvV, Or.inr rfl⟩
    rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Degree-sum identity with boundary for any subset `U ⊆ V`:
`∑_{v ∈ U} deg_V(v) = 2 * |E(U)| + |δ_V(U)|`. -/
theorem induced_deg_sum_with_bd (G : Multigraph n m) (V U : Finset (Fin n)) (hUV : U ⊆ V) :
    ∑ v ∈ U, (G.incEdges v ∩ G.internalEdges V).card =
      2 * (G.internalEdges U).card + (G.inducedCut V U).card := by
  have hrew : ∀ v ∈ U, (G.incEdges v ∩ G.internalEdges V).card =
      ∑ e ∈ G.internalEdges V, if G.u e = v ∨ G.v e = v then 1 else 0 := by
    intro v _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff : e ∈ G.incEdges v ↔ G.u e = v ∨ G.v e = v := by
      rw [Multigraph.incEdges, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Multigraph.incVertex]
    simp only [hiff]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hsub_int : G.internalEdges U ⊆ G.internalEdges V := by
    intro e he
    have ⟨hu, hv⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUV hu, hUV hv⟩
  have hsub_cut : G.inducedCut V U ⊆ G.internalEdges V := Finset.inter_subset_right
  have hdisj : Disjoint (G.internalEdges U) (G.inducedCut V U) := by
    rw [Finset.disjoint_left]
    intro e heU heCut
    have ⟨huU, hvU⟩ := (Finset.mem_filter.mp heU).2
    have hbd := (Finset.mem_filter.mp (Finset.mem_inter.mp heCut).1).2
    rcases hbd with ⟨_, hnv⟩ | ⟨_, hnu⟩
    · exact hnv hvU
    · exact hnu huU
  have hcount : ∀ e ∈ G.internalEdges V,
      (∑ v ∈ U, if G.u e = v ∨ G.v e = v then 1 else 0) =
      (if e ∈ G.internalEdges U then 2 else 0) + (if e ∈ G.inducedCut V U then 1 else 0) := by
    intro e heV
    have hne : G.u e ≠ G.v e := G.loopless e
    by_cases huU : G.u e ∈ U <;> by_cases hvU : G.v e ∈ U
    · have heU : e ∈ G.internalEdges U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU, hvU⟩
      have heC : e ∉ G.inducedCut V U := Finset.disjoint_left.mp hdisj heU
      simp only [heU, heC, ↓reduceIte, add_zero]
      have hfilt : U.filter (fun v => G.u e = v ∨ G.v e = v) = {G.u e, G.v e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · rintro (rfl | rfl) <;> [exact ⟨huU, Or.inl rfl⟩; exact ⟨hvU, Or.inr rfl⟩]
      rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
    · have heU : e ∉ G.internalEdges U := fun h => hvU (Finset.mem_filter.mp h).2.2
      have heC : e ∈ G.inducedCut V U := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huU, hvU⟩⟩, heV⟩
      simp only [heU, heC, ↓reduceIte, zero_add]
      have hfilt : U.filter (fun v => G.u e = v ∨ G.v e = v) = {G.u e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, h | h⟩
          · exact h.symm
          · exact absurd (h ▸ hv) hvU
        · rintro rfl; exact ⟨huU, Or.inl rfl⟩
      rw [← Finset.card_filter, hfilt, Finset.card_singleton]
    · have heU : e ∉ G.internalEdges U := fun h => huU (Finset.mem_filter.mp h).2.1
      have heC : e ∈ G.inducedCut V U := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvU, huU⟩⟩, heV⟩
      simp only [heU, heC, ↓reduceIte, zero_add]
      have hfilt : U.filter (fun v => G.u e = v ∨ G.v e = v) = {G.v e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, h | h⟩
          · exact absurd (h ▸ hv) huU
          · exact h.symm
        · rintro rfl; exact ⟨hvU, Or.inr rfl⟩
      rw [← Finset.card_filter, hfilt, Finset.card_singleton]
    · have heU : e ∉ G.internalEdges U := fun h => huU (Finset.mem_filter.mp h).2.1
      have heC : e ∉ G.inducedCut V U := fun h => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huU h1
        · exact hvU h1
      simp only [heU, heC, ↓reduceIte, add_zero]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hno : ¬ (G.u e = v ∨ G.v e = v) := by
        rintro (rfl | rfl)
        · exact huU hv
        · exact hvU hv
      simp [hno]
  rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib]
  have h1 : ∑ e ∈ G.internalEdges V, (if e ∈ G.internalEdges U then 2 else 0) =
      2 * (G.internalEdges U).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_int,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ e ∈ G.internalEdges V, (if e ∈ G.inducedCut V U then 1 else 0) =
      (G.inducedCut V U).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_cut,
      Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Edge partition when removing a subset `B ⊆ V`:
`E(V) = E(B) ⊔ δ_V(B) ⊔ E(V \ B)`. -/
theorem internalEdges_partition (G : Multigraph n m) (V B : Finset (Fin n)) (hBV : B ⊆ V) :
    (G.internalEdges V).card =
      (G.internalEdges B).card + (G.inducedCut V B).card + (G.internalEdges (V \ B)).card := by
  have hd1 : Disjoint (G.internalEdges B) (G.inducedCut V B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have ⟨hu, hv⟩ := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
    · exact hnv hv
    · exact hnu hu
  have hd2 : Disjoint (G.internalEdges B ∪ G.inducedCut V B) (G.internalEdges (V \ B)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have ⟨hu, hv⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hB | hC
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mp hB).2.1
    · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hC).1).2 with ⟨huB, _⟩ | ⟨hvB, _⟩
      · exact (Finset.mem_sdiff.mp hu).2 huB
      · exact (Finset.mem_sdiff.mp hv).2 hvB
  have hunion : G.internalEdges V = G.internalEdges B ∪ G.inducedCut V B ∪ G.internalEdges (V \ B) := by
    ext e
    simp only [Finset.mem_union, Multigraph.inducedCut, Finset.mem_inter, Multigraph.internalEdges,
      Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨huV, hvV⟩
      by_cases huB : G.u e ∈ B <;> by_cases hvB : G.v e ∈ B
      · exact Or.inl (Or.inl ⟨huB, hvB⟩)
      · exact Or.inl (Or.inr ⟨Or.inl ⟨huB, hvB⟩, huV, hvV⟩)
      · exact Or.inl (Or.inr ⟨Or.inr ⟨hvB, huB⟩, huV, hvV⟩)
      · exact Or.inr ⟨⟨huV, huB⟩, ⟨hvV, hvB⟩⟩
    · rintro ((⟨huB, hvB⟩ | ⟨_, huV, hvV⟩) | ⟨⟨huV, _⟩, ⟨hvV, _⟩⟩)
      · exact ⟨hBV huB, hBV hvB⟩
      · exact ⟨huV, hvV⟩
      · exact ⟨huV, hvV⟩
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

end InducedCutAlgebra

/-! ### 1. Expander Decomposition & Charging Bound (`eq:exp`, `eq:marks`) -/

section ExpanderSplitting

variable {n m : ℕ}

/-- Section 2.1 (`eq:exp`): A piece `H` is a `1/k`-expander if every `S ⊆ H` has
`k * |δ_H S| ≥ min(|S|, |H \ S|)`. -/
def IsExpanderPiece (G : Multigraph n m) (k : ℕ) (H : Finset (Fin n)) : Prop :=
  ∀ S ⊆ H, min S.card (H \ S).card ≤ k * (G.inducedCut H S).card

/-- Recursive expander splitting with exact halving charging bound (Section 2.1):
for any vertex set `W` of size `|W| ≤ 2^t` and any `k ≥ 1`, there is a partition `P`
of `W` into nonempty pairwise-disjoint `1/k`-expander pieces such that the cross-piece
edges `crossE = E(W) \ ⋃_{H ∈ P} E(H)` satisfy `k * |crossE| ≤ |W| * t`! -/
theorem expander_decomposition_exists (G : Multigraph n m) (k : ℕ) (_hk : 1 ≤ k) :
    ∀ (s t : ℕ) (W : Finset (Fin n)), W.card ≤ s → W.card ≤ 2 ^ t →
    ∃ P : Finset (Finset (Fin n)),
      (∀ H ∈ P, H.Nonempty) ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      P.biUnion id = W ∧
      (∀ H ∈ P, IsExpanderPiece G k H) ∧
      k * (G.internalEdges W \ P.biUnion G.internalEdges).card ≤ W.card * t := by
  intro s
  induction s with
  | zero =>
      intro t W hWs _
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hWs)
      subst hW0
      refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
      have hemp : G.internalEdges ∅ = ∅ := by ext e; simp [Multigraph.internalEdges]
      simp [hemp]
  | succ s ih =>
      intro t W hWs hWt
      by_cases hexp : IsExpanderPiece G k W
      · by_cases hW0 : W = ∅
        · subst hW0
          refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
          have hemp : G.internalEdges ∅ = ∅ := by ext e; simp [Multigraph.internalEdges]
          simp [hemp]
        · refine ⟨{W}, by simp [Finset.nonempty_iff_ne_empty.mpr hW0], by simp, by simp,
            by simpa using hexp, ?_⟩
          simp
      · unfold IsExpanderPiece at hexp
        push Not at hexp
        obtain ⟨S₀, hS₀W, hlt₀⟩ := hexp
        let S : Finset (Fin n) := if S₀.card ≤ (W \ S₀).card then S₀ else W \ S₀
        have hSW : S ⊆ W := by
          dsimp only [S]; split_ifs
          · exact hS₀W
          · exact Finset.sdiff_subset
        have hS_le : S.card ≤ (W \ S).card := by
          dsimp only [S]; split_ifs with h
          · exact h
          · have hcomp : W \ (W \ S₀) = S₀ := Finset.sdiff_sdiff_eq_self hS₀W
            rw [hcomp]; omega
        have hcut_eq : G.inducedCut W S = G.inducedCut W S₀ := by
          dsimp only [S]; split_ifs
          · rfl
          · exact inducedCut_compl G W S₀ hS₀W
        have hS_sparse : k * (G.inducedCut W S).card < S.card := by
          rw [hcut_eq]
          dsimp only [S]; split_ifs with h
          · rw [min_eq_left h] at hlt₀; exact hlt₀
          · rw [min_eq_right (by omega)] at hlt₀; exact hlt₀
        have hS_pos : 0 < S.card := by omega
        have hWS_pos : 0 < (W \ S).card := by omega
        have hadd : S.card + (W \ S).card = W.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hSW
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht_eq : t = 0 := by omega
          rw [ht_eq, pow_zero] at hWt; omega
        have hS_pow : S.card ≤ 2 ^ (t - 1) := by
          have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        obtain ⟨P₁, hP1_ne, hP1_disj, hP1_u, hP1_exp, hP1_c⟩ :=
          ih (t - 1) S (by omega) hS_pow
        obtain ⟨P₂, hP2_ne, hP2_disj, hP2_u, hP2_exp, hP2_c⟩ :=
          ih t (W \ S) (by omega) (by omega)
        have hP1_sub_S : ∀ H ∈ P₁, H ⊆ S := fun H hH => by
          rw [← hP1_u]; exact Finset.subset_biUnion_of_mem id hH
        have hP2_sub_WS : ∀ H ∈ P₂, H ⊆ W \ S := fun H hH => by
          rw [← hP2_u]; exact Finset.subset_biUnion_of_mem id hH
        refine ⟨P₁ ∪ P₂, ?_, ?_, ?_, ?_, ?_⟩
        · intro H hH
          rcases Finset.mem_union.mp hH with h1 | h2
          · exact hP1_ne H h1
          · exact hP2_ne H h2
        · intro A hA B hB hne
          show Disjoint A B
          rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
          rcases Finset.mem_union.mp hB with hB1 | hB2
          · exact hP1_disj hA1 hB1 hne
          · exact Disjoint.mono (hP1_sub_S A hA1) (hP2_sub_WS B hB2) disjoint_sdiff_self_right
          · exact Disjoint.mono (hP2_sub_WS A hA2) (hP1_sub_S B hB1) disjoint_sdiff_self_left
          · exact hP2_disj hA2 hB2 hne
        · rw [Finset.union_biUnion, hP1_u, hP2_u, Finset.union_sdiff_of_subset hSW]
        · intro H hH
          rcases Finset.mem_union.mp hH with h1 | h2
          · exact hP1_exp H h1
          · exact hP2_exp H h2
        · have hsub_cross : G.internalEdges W \ (P₁ ∪ P₂).biUnion G.internalEdges ⊆
              G.inducedCut W S ∪
              (G.internalEdges S \ P₁.biUnion G.internalEdges) ∪
              (G.internalEdges (W \ S) \ P₂.biUnion G.internalEdges) := by
            intro e he
            have ⟨heW, heNot⟩ := Finset.mem_sdiff.mp he
            have ⟨huW, hvW⟩ := (Finset.mem_filter.mp heW).2
            rw [Finset.union_biUnion, Finset.mem_union, not_or] at heNot
            by_cases huS : G.u e ∈ S <;> by_cases hvS : G.v e ∈ S
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hvS⟩, heNot.1⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huS, hvS⟩⟩, heW⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvS, huS⟩⟩, heW⟩
            · refine Finset.mem_union_right _ ?_
              exact Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨huW, huS⟩,
                  Finset.mem_sdiff.mpr ⟨hvW, hvS⟩⟩, heNot.2⟩
          have hcard_le : (G.internalEdges W \ (P₁ ∪ P₂).biUnion G.internalEdges).card ≤
              (G.inducedCut W S).card +
              (G.internalEdges S \ P₁.biUnion G.internalEdges).card +
              (G.internalEdges (W \ S) \ P₂.biUnion G.internalEdges).card :=
            (Finset.card_le_card hsub_cross).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hmul : k * (G.internalEdges W \ (P₁ ∪ P₂).biUnion G.internalEdges).card ≤
              k * (G.inducedCut W S).card +
              k * (G.internalEdges S \ P₁.biUnion G.internalEdges).card +
              k * (G.internalEdges (W \ S) \ P₂.biUnion G.internalEdges).card := by
            calc k * (G.internalEdges W \ (P₁ ∪ P₂).biUnion G.internalEdges).card
                ≤ k * ((G.inducedCut W S).card +
                    (G.internalEdges S \ P₁.biUnion G.internalEdges).card +
                    (G.internalEdges (W \ S) \ P₂.biUnion G.internalEdges).card) :=
                  Nat.mul_le_mul_left k hcard_le
              _ = _ := by ring
          have ht_eq : S.card + S.card * (t - 1) = S.card * t := by
            have : S.card * 1 + S.card * (t - 1) = S.card * (1 + (t - 1)) := (Nat.mul_add _ _ _).symm
            rw [mul_one, show 1 + (t - 1) = t by omega] at this
            exact this
          have hwt : S.card * t + (W \ S).card * t = W.card * t := by
            rw [← Nat.add_mul, hadd]
          omega

/-- Section 2.1 (`eq:marks`): Mark count bound!
If `P` partitions `Finset.univ \ Z` in a cubic graph `G`, and `D` is the set of
vertices in `Finset.univ \ Z` of internal degree `< 3` in their piece, then
`|D| ≤ 3 * |Z| + 2 * |crossE|`. -/
theorem marks_count_bound {G : Multigraph n m} (hcubic : G.IsCubic)
    (Z : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (hdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (_hunion : P.biUnion id = Finset.univ \ Z) :
    let crossE := G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges
    let D := (Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)
    D.card ≤ 3 * Z.card + 2 * crossE.card := by
  intro crossE D
  let badE := G.bd Z ∪ crossE
  have hdeg_ge : D.card ≤ ∑ v ∈ D, (G.incEdges v ∩ badE).card := by
    calc D.card = ∑ _v ∈ D, 1 := by simp
      _ ≤ ∑ v ∈ D, (G.incEdges v ∩ badE).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv_out, H, hHP, hvH, hdeg_lt⟩ := Finset.mem_filter.mp hv
          have hcard3 : (G.incEdges v).card = 3 := hcubic v
          have hnot_sub : ¬ (G.incEdges v ⊆ G.internalEdges H) := by
            intro hsub
            have heq : G.incEdges v ∩ G.internalEdges H = G.incEdges v :=
              Finset.inter_eq_left.mpr hsub
            rw [heq, hcard3] at hdeg_lt; omega
          obtain ⟨e, he_inc, he_notH⟩ := Finset.not_subset.mp hnot_sub
          have he_bad : e ∈ badE := by
            have hinc : G.incVertex e v := (Finset.mem_filter.mp he_inc).2
            have hv_nZ : v ∉ Z := (Finset.mem_sdiff.mp hv_out).2
            by_cases hothZ : G.otherEnd e v ∈ Z
            · refine Finset.mem_union_left _ ?_
              simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hinc with h | h
              · exact Or.inr ⟨by simpa [← h, otherEnd_u] using hothZ, h.symm ▸ hv_nZ⟩
              · exact Or.inl ⟨by simpa [← h, otherEnd_v] using hothZ, h.symm ▸ hv_nZ⟩
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hinc with h | h
                · exact ⟨h.symm ▸ hv_out, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [← h, otherEnd_u] using hothZ⟩⟩
                · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [← h, otherEnd_v] using hothZ⟩, h.symm ▸ hv_out⟩
              · intro he_inP
                rcases Finset.mem_biUnion.mp he_inP with ⟨H', hH'P, heH'⟩
                have hvH' : v ∈ H' := by
                  rcases hinc with h | h
                  · exact h ▸ (Finset.mem_filter.mp heH').2.1
                  · exact h ▸ (Finset.mem_filter.mp heH').2.2
                have hHH' : H = H' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj hHP hH'P hne) hvH hvH'
                exact he_notH (hHH' ▸ heH')
          exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he_inc, he_bad⟩⟩
  have hsum_bd : ∑ v ∈ D, (G.incEdges v ∩ G.bd Z).card ≤ (G.bd Z).card := by
    have hrew : ∀ v ∈ D, (G.incEdges v ∩ G.bd Z).card =
        ∑ e ∈ G.bd Z, if G.u e = v ∨ G.v e = v then 1 else 0 := by
      intro v _
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : e ∈ G.incEdges v ↔ G.u e = v ∨ G.v e = v := by
        rw [Multigraph.incEdges, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Multigraph.incVertex]
      simp only [hiff]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    calc ∑ e ∈ G.bd Z, ∑ v ∈ D, (if G.u e = v ∨ G.v e = v then 1 else 0)
        ≤ ∑ _e ∈ G.bd Z, 1 := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          have haD := (Finset.mem_filter.mp ha).1
          have hbD := (Finset.mem_filter.mp hb).1
          have ha_nZ : a ∉ Z := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haD).1).2
          have hb_nZ : b ∉ Z := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbD).1).2
          have hbd := (Finset.mem_filter.mp he).2
          rcases hbd with ⟨huZ, _⟩ | ⟨hvZ, _⟩ <;>
          rcases (Finset.mem_filter.mp ha).2 with ha1 | ha1 <;>
          rcases (Finset.mem_filter.mp hb).2 with hb1 | hb1
          · exact absurd (ha1 ▸ huZ) ha_nZ
          · exact absurd (ha1 ▸ huZ) ha_nZ
          · exact absurd (hb1 ▸ huZ) hb_nZ
          · exact ha1.symm.trans hb1
          · exact ha1.symm.trans hb1
          · exact absurd (hb1 ▸ hvZ) hb_nZ
          · exact absurd (ha1 ▸ hvZ) ha_nZ
          · exact absurd (ha1 ▸ hvZ) ha_nZ
      _ = (G.bd Z).card := by simp
  have hsum_cr : ∑ v ∈ D, (G.incEdges v ∩ crossE).card ≤ 2 * crossE.card := by
    have hrew : ∀ v ∈ D, (G.incEdges v ∩ crossE).card =
        ∑ e ∈ crossE, if G.u e = v ∨ G.v e = v then 1 else 0 := by
      intro v _
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : e ∈ G.incEdges v ↔ G.u e = v ∨ G.v e = v := by
        rw [Multigraph.incEdges, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Multigraph.incVertex]
      simp only [hiff]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    calc ∑ e ∈ crossE, ∑ v ∈ D, (if G.u e = v ∨ G.v e = v then 1 else 0)
        ≤ ∑ _e ∈ crossE, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← Finset.card_filter]
          have hsub : D.filter (fun v => G.u e = v ∨ G.v e = v) ⊆ {G.u e, G.v e} := by
            intro v hv
            rcases (Finset.mem_filter.mp hv).2 with h | h
            · exact Finset.mem_insert.mpr (Or.inl h.symm)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm))
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      _ = 2 * crossE.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbd_le : (G.bd Z).card ≤ 3 * Z.card := by
    have h1 := induced_deg_sum_with_bd G Finset.univ Z (Finset.subset_univ Z)
    have hint_univ : G.internalEdges Finset.univ = Finset.univ := by
      ext e; simp [Multigraph.internalEdges]
    have hcut_univ : G.inducedCut Finset.univ Z = G.bd Z := by
      rw [Multigraph.inducedCut, hint_univ, Finset.inter_univ]
    rw [hint_univ, hcut_univ] at h1
    have hsum3 : ∑ v ∈ Z, (G.incEdges v ∩ Finset.univ).card = 3 * Z.card := by
      calc ∑ v ∈ Z, (G.incEdges v ∩ Finset.univ).card
          = ∑ v ∈ Z, (G.incEdges v).card := by simp
        _ = ∑ _v ∈ Z, 3 := Finset.sum_congr rfl fun v _ => hcubic v
        _ = 3 * Z.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hsplit : ∑ v ∈ D, (G.incEdges v ∩ badE).card ≤
      (∑ v ∈ D, (G.incEdges v ∩ G.bd Z).card) + ∑ v ∈ D, (G.incEdges v ∩ crossE).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_le _ _
  omega

end ExpanderSplitting

/-! ### 2. Density Without Short Even Cycles (`4 |E| ≤ 5 |V|`, Section 2.1) -/

section NoShortEvenCycleDensity

variable {n m : ℕ}

/-- Exact integer inequality `(1 + 1/60)^64 > 2` (Section 2.1, line 464). -/
theorem density_growth_base : 2 * (60 : ℕ) ^ 64 < 61 ^ 64 := by
  decide

/-- Generalized power growth: `2^h * 60^(64 h) < 61^(64 h)` for all `h ≥ 1`. -/
lemma density_growth_pow (h : ℕ) (hh : 1 ≤ h) :
    2 ^ h * 60 ^ (64 * h) < 61 ^ (64 * h) := by
  have h1 : 2 * 60 ^ 64 < 61 ^ 64 := density_growth_base
  have hpow : (2 * 60 ^ 64) ^ h < (61 ^ 64) ^ h := Nat.pow_lt_pow_left h1 (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  exact hpow

/-- In any subcubic induced subgraph `G[V]` of order `|V| ≤ 2^h` (`h ≥ 1`) with `x ∈ V`,
there exists a BFS ball `B = G.bfsBall ∅ V r {x}` of radius `r ≤ 64 * h` with
`20 * |δ_V B| ≤ |B|`! -/
theorem low_boundary_ball_exists {G : Multigraph n m} {V : Finset (Fin n)}
    (hsub3 : ∀ v ∈ V, (G.incEdges v ∩ G.internalEdges V).card ≤ 3)
    (h : ℕ) (hh : 1 ≤ h) (hV_le : V.card ≤ 2 ^ h) (x : Fin n) (hx : x ∈ V) :
    ∃ r ≤ 64 * h,
      let B := G.bfsBall ∅ V r {x}
      B ⊆ V ∧ x ∈ B ∧ 20 * (G.inducedCut V B).card ≤ B.card := by
  have hsubV : ∀ r : ℕ, G.bfsBall ∅ V r {x} ⊆ V := by
    intro r y hy
    obtain ⟨ws, hw, _⟩ := (mem_bfsBall_singleton_iff G ∅ V x y r).mp hy
    exact isValidWalk_end_mem hw
  have hxB : ∀ r : ℕ, x ∈ G.bfsBall ∅ V r {x} := by
    intro r
    exact (mem_bfsBall_singleton_iff G ∅ V x x r).mpr ⟨[], ⟨rfl, hx⟩, by simp⟩
  have hstep_grow : ∀ r : ℕ,
      (G.inducedCut V (G.bfsBall ∅ V r {x})).card ≤
        3 * ((G.bfsBall ∅ V (r + 1) {x}).card - (G.bfsBall ∅ V r {x}).card) := by
    intro r
    let B := G.bfsBall ∅ V r {x}
    let B' := G.bfsBall ∅ V (r + 1) {x}
    have hBB' : B ⊆ B' := by
      intro y hy
      obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G ∅ V x y r).mp hy
      exact (mem_bfsBall_singleton_iff G ∅ V x y (r + 1)).mpr ⟨ws, hw, by omega⟩
    have hcard_diff : (B' \ B).card = B'.card - B.card := Finset.card_sdiff_of_subset hBB'
    rw [← hcard_diff]
    have hex_end : ∀ e ∈ G.inducedCut V B,
        ∃ y ∈ B' \ B, e ∈ G.incEdges y ∩ G.internalEdges V := by
      intro e he
      have hebd := (Finset.mem_inter.mp he).1
      have heV := (Finset.mem_inter.mp he).2
      have ⟨huV, hvV⟩ := (Finset.mem_filter.mp heV).2
      rcases (Finset.mem_filter.mp hebd).2 with ⟨huB, hv_nB⟩ | ⟨hvB, hu_nB⟩
      · refine ⟨G.v e, Finset.mem_sdiff.mpr ⟨?_, hv_nB⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_v G e⟩, heV⟩⟩
        obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G ∅ V x (G.u e) r).mp huB
        have h1 : G.IsValidWalk ∅ V (G.u e) (G.v e) [e] :=
          ⟨huV, Finset.notMem_empty _, incVertex_u G e, otherEnd_u G e, by rw [otherEnd_u]; exact hvV⟩
        exact (mem_bfsBall_singleton_iff G ∅ V x (G.v e) (r + 1)).mpr
          ⟨ws ++ [e], isValidWalk_append hw h1, by simp; omega⟩
      · refine ⟨G.u e, Finset.mem_sdiff.mpr ⟨?_, hu_nB⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_u G e⟩, heV⟩⟩
        obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G ∅ V x (G.v e) r).mp hvB
        have h1 : G.IsValidWalk ∅ V (G.v e) (G.u e) [e] :=
          ⟨hvV, Finset.notMem_empty _, incVertex_v G e, otherEnd_v G e, by rw [otherEnd_v]; exact huV⟩
        exact (mem_bfsBall_singleton_iff G ∅ V x (G.u e) (r + 1)).mpr
          ⟨ws ++ [e], isValidWalk_append hw h1, by simp; omega⟩
    have hsub_u : G.inducedCut V B ⊆ (B' \ B).biUnion (fun y => G.incEdges y ∩ G.internalEdges V) := by
      intro e he
      obtain ⟨y, hy, hey⟩ := hex_end e he
      exact Finset.mem_biUnion.mpr ⟨y, hy, hey⟩
    calc (G.inducedCut V B).card
        ≤ ((B' \ B).biUnion (fun y => G.incEdges y ∩ G.internalEdges V)).card :=
          Finset.card_le_card hsub_u
      _ ≤ ∑ y ∈ B' \ B, (G.incEdges y ∩ G.internalEdges V).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B' \ B, 3 := Finset.sum_le_sum fun y hy =>
            hsub3 y (hsubV (r + 1) (Finset.mem_sdiff.mp hy).1)
      _ = 3 * (B' \ B).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hno
  push Not at hno
  have hge_all : ∀ r < 64 * h,
      61 * (G.bfsBall ∅ V r {x}).card ≤ 60 * (G.bfsBall ∅ V (r + 1) {x}).card := by
    intro r hr
    have hgt : (G.bfsBall ∅ V r {x}).card < 20 * (G.inducedCut V (G.bfsBall ∅ V r {x})).card := by
      by_contra hle; exact hno r (by omega) ⟨hsubV r, hxB r, by omega⟩
    have hst := hstep_grow r
    have hBB' : (G.bfsBall ∅ V r {x}).card ≤ (G.bfsBall ∅ V (r + 1) {x}).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G ∅ V x y r).mp hy
      exact (mem_bfsBall_singleton_iff G ∅ V x y (r + 1)).mpr ⟨ws, hw, by omega⟩
    omega
  have hpow_le : ∀ r ≤ 64 * h,
      61 ^ r ≤ 60 ^ r * (G.bfsBall ∅ V r {x}).card := by
    intro r
    induction r with
    | zero =>
        intro _
        have h1 : 1 ≤ (G.bfsBall ∅ V 0 {x}).card := Finset.card_pos.mpr ⟨x, hxB 0⟩
        simpa using h1
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hstep := hge_all r (by omega)
        calc 61 ^ (r + 1) = 61 * 61 ^ r := by rw [pow_succ, mul_comm]
          _ ≤ 61 * (60 ^ r * (G.bfsBall ∅ V r {x}).card) := Nat.mul_le_mul_left 61 hprev
          _ = 60 ^ r * (61 * (G.bfsBall ∅ V r {x}).card) := by ring
          _ ≤ 60 ^ r * (60 * (G.bfsBall ∅ V (r + 1) {x}).card) := Nat.mul_le_mul_left _ hstep
          _ = 60 ^ (r + 1) * (G.bfsBall ∅ V (r + 1) {x}).card := by rw [pow_succ]; ring
  have hfinal := hpow_le (64 * h) le_rfl
  have hB_le_V : (G.bfsBall ∅ V (64 * h) {x}).card ≤ 2 ^ h :=
    (Finset.card_le_card (hsubV (64 * h))).trans hV_le
  have hlt := density_growth_pow h hh
  have hle : 60 ^ (64 * h) * (G.bfsBall ∅ V (64 * h) {x}).card ≤ 2 ^ h * 60 ^ (64 * h) := by
    rw [mul_comm (2 ^ h)]
    exact Nat.mul_le_mul_left _ hB_le_V
  omega

/-- A simple, triangle-free induced subgraph `G[V]` has no parallel edges (length-2 cycle)
and no triangles (length-3 cycle). -/
def IsSimpleTriangleFreeOn (G : Multigraph n m) (V : Finset (Fin n)) : Prop :=
  (∀ e₁ ∈ G.internalEdges V, ∀ e₂ ∈ G.internalEdges V,
    ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂)) → e₁ = e₂) ∧
  (∀ e₁ ∈ G.internalEdges V, ∀ e₂ ∈ G.internalEdges V, ∀ e₃ ∈ G.internalEdges V,
    ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
    G.joins e₁ a b → G.joins e₂ b c → G.joins e₃ c a → False)

/-- Graph-theoretic formulation of "no simple even cycle of length `≤ L` inside `G[V]`". -/
def HasNoShortEvenCycleOn (G : Multigraph n m) (V : Finset (Fin n)) (L : ℕ) : Prop :=
  ∀ (vs : List (Fin n)) (es : List (Fin m)),
    (∀ v ∈ vs, v ∈ V) →
    G.IsSimpleEvenCycle vs es →
    es.length > L

/-- Helper: extract a simple cycle from a simple path `(vs, es)` (`vs.length = es.length + 1`,
`vs.Nodup`, `es.Nodup`, `es ⊆ T`) closed by a single nontree edge `e ∉ es` joining its ends. -/
lemma simple_cycle_of_path_plus_edge {G : Multigraph n m}
    (vs : List (Fin n)) (es : List (Fin m)) (e : Fin m)
    (hlen : vs.length = es.length + 1)
    (hge2 : 2 ≤ es.length)
    (hvnodup : vs.Nodup)
    (henodup : es.Nodup)
    (he_not : e ∉ es)
    (hstep : ∀ (i : ℕ) (hi : i < es.length),
      G.joins (es.get ⟨i, hi⟩) (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, by omega⟩))
    (hclose : G.joins e (vs.get ⟨es.length, by omega⟩) (vs.get ⟨0, by omega⟩)) :
    G.IsSimpleCycle vs (es ++ [e]) := by
  refine ⟨by omega, by simp [hlen], hvnodup, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨henodup, List.nodup_singleton e, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact fun h => he_not (h ▸ ha)⟩
  · intro i hi hie
    by_cases hlt : i < es.length
    · have hget_e : (es ++ [e]).get ⟨i, hie⟩ = es.get ⟨i, hlt⟩ := list_get_append_left hlt
      have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hget_e]
      simpa only [hmod] using hstep i hlt
    · have hi_eq : i = es.length := by omega
      have hget_e : (es ++ [e]).get ⟨i, hie⟩ = e := by
        subst hi_eq; simp
      have hmod : (i + 1) % vs.length = 0 := by
        rw [hi_eq, ← hlen]; exact Nat.mod_self _
      have hv_i : vs.get ⟨i, hi⟩ = vs.get ⟨es.length, by omega⟩ := by
        congr 1; exact Fin.ext hi_eq
      rw [hget_e, hv_i]
      simpa only [hmod] using hclose

/-- BFS spanning tree structure on a ball `B = G.bfsBall ∅ V r {x}`:
every vertex `v ∈ B` has a BFS distance `dist v ≤ r`, and every `v ∈ B \ {x}` has a
parent `parentV v ∈ B` with `dist (parentV v) + 1 = dist v` joined by `parentE v ∈ T`,
with `|T| + 1 = |B|`! -/
structure BFSTree (G : Multigraph n m) (B : Finset (Fin n)) (x : Fin n) (r : ℕ) where
  dist : Fin n → ℕ
  parentV : Fin n → Fin n
  parentE : Fin n → Option (Fin m)
  edges : Finset (Fin m)
  hx_mem : x ∈ B
  hdist_x : dist x = 0
  hdist_le : ∀ v ∈ B, dist v ≤ r
  hedges_sub : edges ⊆ G.internalEdges B
  hcard : edges.card + 1 = B.card
  hparent : ∀ v ∈ B, v ≠ x →
    ∃ e ∈ edges, parentE v = some e ∧ parentV v ∈ B ∧
      dist (parentV v) + 1 = dist v ∧ G.joins e v (parentV v)
  hparent_x : parentE x = none
  hedges_eq : ∀ e ∈ edges, ∃ v ∈ B, v ≠ x ∧ parentE v = some e

/-- Existence of a BFS spanning tree on any ball `B = G.bfsBall ∅ V r {x}` (`x ∈ V`). -/
theorem bfsTree_exists (G : Multigraph n m) (V : Finset (Fin n))
    (r : ℕ) (x : Fin n) (hx : x ∈ V) :
    Nonempty (BFSTree G (G.bfsBall ∅ V r {x}) x r) := by
  classical
  let B := G.bfsBall ∅ V r {x}
  have hxB : x ∈ B := (mem_bfsBall_singleton_iff G ∅ V x x r).mpr ⟨[], ⟨rfl, hx⟩, by simp⟩
  have hex_d : ∀ v ∈ B, ∃ d, v ∈ G.bfsBall ∅ V d {x} := fun v hv => ⟨r, hv⟩
  let dist : Fin n → ℕ := fun v => if hv : v ∈ B then Nat.find (hex_d v hv) else 0
  have hdist_spec : ∀ v (hv : v ∈ B), v ∈ G.bfsBall ∅ V (dist v) {x} := fun v hv => by
    simp only [dist, dite_eq_left hv]; exact Nat.find_spec (hex_d v hv)
  have hdist_min : ∀ v (hv : v ∈ B) (d : ℕ), v ∈ G.bfsBall ∅ V d {x} → dist v ≤ d := fun v hv d hd => by
    simp only [dist, dite_eq_left hv]; exact Nat.find_min' (hex_d v hv) hd
  have hdist_x : dist x = 0 := by
    have h0 : x ∈ G.bfsBall ∅ V 0 {x} :=
      (mem_bfsBall_singleton_iff G ∅ V x x 0).mpr ⟨[], ⟨rfl, hx⟩, by simp⟩
    exact Nat.le_zero.mp (hdist_min x hxB 0 h0)
  have hdist_le_r : ∀ v ∈ B, dist v ≤ r := fun v hv => hdist_min v hv r hv
  have hpred_exists : ∀ v ∈ B, v ≠ x →
      ∃ p ∈ B, dist p + 1 = dist v ∧ ∃ e ∈ G.internalEdges B, G.joins e v p := by
    intro v hvB hvx
    have hd_pos : 0 < dist v := by
      by_contra h0
      have hd0 : dist v = 0 := by omega
      have hmem0 := hdist_spec v hvB
      rw [hd0] at hmem0
      obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G ∅ V x v 0).mp hmem0
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      exact hvx hw.1.symm
    have hmem := hdist_spec v hvB
    obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G ∅ V x v (dist v)).mp hmem
    have hws_ne : ws ≠ [] := by rintro rfl; exact hvx hw.1.symm
    obtain ⟨pre, e, hcat⟩ := list_exists_concat_eq_of_ne_nil hws_ne
    rw [hcat] at hlen hw
    have hsplit_last : ∀ (l : List (Fin m)) (a : Fin n),
        G.IsValidWalk ∅ V a v (l ++ [e]) →
        ∃ p ∈ V, G.IsValidWalk ∅ V a p l ∧ G.joins e p v := by
      intro l
      induction l with
      | nil =>
          intro a hwl
          rcases hwl with ⟨ha, _, hinc, hrest⟩
          rcases hrest with ⟨hoth, _⟩
          exact ⟨a, ha, ⟨rfl, ha⟩, joins_iff_inc_other.mpr ⟨hinc, hoth⟩⟩
      | cons f fs ih =>
          intro a ⟨ha, hfnd, hfinc, hfrest⟩
          obtain ⟨p, hpV, hpwalk, hjo⟩ := ih (G.otherEnd f a) hfrest
          exact ⟨p, hpV, ⟨ha, hfnd, hfinc, hpwalk⟩, hjo⟩
    obtain ⟨p, hpV, hpre_w, hjo_pv⟩ := hsplit_last pre x hw
    have hpre_len : pre.length ≤ dist v - 1 := by simp at hlen; omega
    have hp_ball : p ∈ G.bfsBall ∅ V (dist v - 1) {x} :=
      (mem_bfsBall_singleton_iff G ∅ V x p (dist v - 1)).mpr ⟨pre, hpre_w, hpre_len⟩
    have hpB : p ∈ B := by
      have hdr := hdist_le_r v hvB
      exact (mem_bfsBall_singleton_iff G ∅ V x p r).mpr ⟨pre, hpre_w, by omega⟩
    have hdp_le : dist p ≤ dist v - 1 := hdist_min p hpB (dist v - 1) hp_ball
    have hdv_le : dist v ≤ dist p + 1 := by
      obtain ⟨wsp, hwp, hlenp⟩ := (mem_bfsBall_singleton_iff G ∅ V x p (dist p)).mp (hdist_spec p hpB)
      have hvV : v ∈ V := isValidWalk_end_mem hw
      have h1 : G.IsValidWalk ∅ V p v [e] := by
        obtain ⟨hinc, hoth⟩ := joins_iff_inc_other.mp hjo_pv
        exact ⟨hpV, Finset.notMem_empty _, hinc, hoth, hoth ▸ hvV⟩
      have hv_ball : v ∈ G.bfsBall ∅ V (dist p + 1) {x} :=
        (mem_bfsBall_singleton_iff G ∅ V x v (dist p + 1)).mpr
          ⟨wsp ++ [e], isValidWalk_append hwp h1, by simp; omega⟩
      exact hdist_min v hvB (dist p + 1) hv_ball
    have he_intB : e ∈ G.internalEdges B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hjo_pv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨hu.symm ▸ hpB, hv.symm ▸ hvB⟩
      · exact ⟨hu.symm ▸ hvB, hv.symm ▸ hpB⟩
    exact ⟨p, hpB, by omega, e, he_intB, joins_symm.mp hjo_pv⟩
  let parentV : Fin n → Fin n := fun v =>
    if h : v ∈ B ∧ v ≠ x then (hpred_exists v h.1 h.2).choose else x
  let parentE : Fin n → Option (Fin m) := fun v =>
    if h : v ∈ B ∧ v ≠ x then some (hpred_exists v h.1 h.2).choose_spec.2.2.choose else none
  let T : Finset (Fin m) := (B.erase x).biUnion fun v =>
    match parentE v with | some e => {e} | none => ∅
  -- Distinct vertices `v₁ ≠ v₂` in `B \ {x}` have distinct `parentE` (since `parentE v` joins `v` to a strictly lower `dist`!).
  have hpe_spec : ∀ v (hvB : v ∈ B) (hvx : v ≠ x),
      ∃ e ∈ G.internalEdges B, parentE v = some e ∧ parentV v ∈ B ∧
        dist (parentV v) + 1 = dist v ∧ G.joins e v (parentV v) := by
    intro v hvB hvx
    have h : v ∈ B ∧ v ≠ x := ⟨hvB, hvx⟩
    refine ⟨(hpred_exists v hvB hvx).choose_spec.2.2.choose,
      (hpred_exists v hvB hvx).choose_spec.2.2.choose_spec.1,
      by simp only [parentE, dite_eq_left h],
      by simp only [parentV, dite_eq_left h]; exact (hpred_exists v hvB hvx).choose_spec.1,
      by simp only [parentV, dite_eq_left h]; exact (hpred_exists v hvB hvx).choose_spec.2.1,
      by simp only [parentV, dite_eq_left h]; exact (hpred_exists v hvB hvx).choose_spec.2.2.choose_spec.2⟩
  have hpe_inj : ∀ v₁ ∈ B.erase x, ∀ v₂ ∈ B.erase x, ∀ e : Fin m,
      parentE v₁ = some e → parentE v₂ = some e → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ e h1 h2
    obtain ⟨e₁, _, he1, _, hd1, hjo1⟩ := hpe_spec v₁ (Finset.mem_erase.mp hv₁).2 (Finset.mem_erase.mp hv₁).1
    obtain ⟨e₂, _, he2, _, hd2, hjo2⟩ := hpe_spec v₂ (Finset.mem_erase.mp hv₂).2 (Finset.mem_erase.mp hv₂).1
    have h1' : e₁ = e := Option.some.inj (he1.symm.trans h1)
    have h2' : e₂ = e := Option.some.inj (he2.symm.trans h2)
    subst h1'
    rw [h2'] at hjo2
    -- `e` joins `(v₁, parentV v₁)` AND `(v₂, parentV v₂)`. Since `dist v₁ > dist (parentV v₁)` and `dist v₂ > dist (parentV v₂)`,
    -- the higher-distance endpoint MUST be unique, so `v₁ = v₂`!
    rcases hjo1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hjo2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · exact hu1.symm.trans hu2
    · have ha : v₁ = parentV v₂ := hu1.symm.trans hu2
      have hb : parentV v₁ = v₂ := hv1.symm.trans hv2
      rw [hb, ha] at hd1; omega
    · have ha : parentV v₁ = v₂ := hu1.symm.trans hu2
      have hb : v₁ = parentV v₂ := hv1.symm.trans hv2
      rw [ha, hb] at hd1; omega
    · exact hv1.symm.trans hv2
  have hT_card : T.card = (B.erase x).card := by
    symm
    refine Finset.card_bij
      (fun v hv => (hpred_exists v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1).choose_spec.2.2.choose)
      ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
      have h : v ∈ B ∧ v ≠ x := ⟨(Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
      simp [parentE, dite_eq_left h]
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ ∈ B ∧ v₁ ≠ x := ⟨(Finset.mem_erase.mp hv₁).2, (Finset.mem_erase.mp hv₁).1⟩
      have h2 : v₂ ∈ B ∧ v₂ ≠ x := ⟨(Finset.mem_erase.mp hv₂).2, (Finset.mem_erase.mp hv₂).1⟩
      exact hpe_inj v₁ hv₁ v₂ hv₂
        (hpred_exists v₁ h1.1 h1.2).choose_spec.2.2.choose
        (by simp [parentE, dite_eq_left h1])
        (by simp [parentE, dite_eq_left h2, heq])
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨v, hv, hev⟩
      have h : v ∈ B ∧ v ≠ x := ⟨(Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
      simp only [parentE, dite_eq_left h, Finset.mem_singleton] at hev
      exact ⟨v, hv, hev.symm⟩
  refine ⟨⟨dist, parentV, parentE, T, hxB, hdist_x, hdist_le_r, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨v, hv, hev⟩
    obtain ⟨e', he'B, hpe, _, _, _⟩ := hpe_spec v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1
    rw [hpe] at hev
    rw [Finset.mem_singleton.mp hev]; exact he'B
  · rw [hT_card, Finset.card_erase_of_mem hxB]
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
    dsimp only [B] at hpos ⊢; omega
  · intro v hvB hvx
    obtain ⟨e, _, hpe, hpB, hd, hjo⟩ := hpe_spec v hvB hvx
    refine ⟨e, Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvx, hvB⟩, by rw [hpe]; simp⟩,
      hpe, hpB, hd, hjo⟩
  · simp [parentE]
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨v, hv, hev⟩
    have hvx := (Finset.mem_erase.mp hv).1
    have hvB := (Finset.mem_erase.mp hv).2
    obtain ⟨e', _, hpe, _, _, _⟩ := hpe_spec v hvB hvx
    rw [hpe] at hev
    exact ⟨v, hvB, hvx, by rw [hpe, Finset.mem_singleton.mp hev]⟩

/-- Walk from a vertex `v ∈ B` up to the root `x` along a `BFSTree`: returns `(vs, es)`
where `vs` starts at `v`, ends at `x`, has `vs.length = dist v + 1`, `es.length = dist v`,
strictly decreasing distances (hence `vs.Nodup`, `es.Nodup`), and `es ⊆ T.edges`. -/
def BFSTree.rootWalk {G : Multigraph n m} {B : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G B x r) : ℕ → Fin n → List (Fin n) × List (Fin m)
  | 0, v => ([v], [])
  | fuel + 1, v =>
      match T.parentE v with
      | none => ([v], [])
      | some e =>
          let recRes := T.rootWalk fuel (T.parentV v)
          (v :: recRes.1, e :: recRes.2)

lemma BFSTree.rootWalk_len {G : Multigraph n m} {B : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G B x r) :
    ∀ (d : ℕ) (v : Fin n), v ∈ B → T.dist v = d →
    (T.rootWalk d v).1.length = d + 1 ∧ (T.rootWalk d v).2.length = d := by
  intro d
  induction d with
  | zero => intro v _ _; simp [BFSTree.rootWalk]
  | succ d ih =>
      intro v hvB hd
      have hvx : v ≠ x := by rintro rfl; have := T.hdist_x; omega
      obtain ⟨e, _, hpe, hpB, hdp, _⟩ := T.hparent v hvB hvx
      have hih := ih (T.parentV v) hpB (by omega)
      simp [BFSTree.rootWalk, hpe, hih.1, hih.2]

/-- Complete structural invariants of `T.rootWalk (T.dist v) v` for every `v ∈ B`. -/
lemma BFSTree.rootWalk_spec {G : Multigraph n m} {B : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G B x r) :
    ∀ (d : ℕ) (v : Fin n) (hvB : v ∈ B) (hd : T.dist v = d),
    let p := T.rootWalk d v
    p.1.length = d + 1 ∧
    p.2.length = d ∧
    p.1.get ⟨0, by dsimp only [p]; have := (T.rootWalk_len d v hvB hd).1; omega⟩ = v ∧
    p.1.get ⟨d, by dsimp only [p]; have := (T.rootWalk_len d v hvB hd).1; omega⟩ = x ∧
    (∀ w ∈ p.1, w ∈ B ∧ T.dist w ≤ d) ∧
    (∀ i (hi : i < d), T.dist (p.1.get ⟨i, by dsimp only [p]; have := (T.rootWalk_len d v hvB hd).1; omega⟩) = d - i) ∧
    p.1.Nodup ∧
    p.2.Nodup ∧
    (∀ e ∈ p.2, e ∈ T.edges) ∧
    (∀ i (hi : i < d), G.joins (p.2.get ⟨i, by dsimp only [p]; have := (T.rootWalk_len d v hvB hd).2; omega⟩)
      (p.1.get ⟨i, by dsimp only [p]; have := (T.rootWalk_len d v hvB hd).1; omega⟩)
      (p.1.get ⟨i + 1, by dsimp only [p]; have := (T.rootWalk_len d v hvB hd).1; omega⟩)) := by
  intro d
  induction d with
  | zero =>
      intro v hvB hd0
      have hvx : v = x := by
        by_contra hne
        obtain ⟨_, _, _, _, hd, _⟩ := T.hparent v hvB hne
        omega
      subst hvx
      refine ⟨rfl, rfl, rfl, rfl, fun w hw => ?_, fun i hi => absurd hi (Nat.not_lt_zero i),
        List.nodup_singleton _, List.nodup_nil, fun _ h => absurd h (List.not_mem_nil),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      rw [List.mem_singleton.mp hw]; exact ⟨T.hx_mem, by omega⟩
  | succ d ih =>
      intro v hvB hd
      have hvx : v ≠ x := by rintro rfl; have := T.hdist_x; omega
      obtain ⟨e, heT, hpe, hpB, hdp, hjo⟩ := T.hparent v hvB hvx
      have hdp_eq : T.dist (T.parentV v) = d := by omega
      have hih := ih (T.parentV v) hpB hdp_eq
      set q := T.rootWalk d (T.parentV v)
      have hwalk : T.rootWalk (d + 1) v = (v :: q.1, e :: q.2) := by
        dsimp only [BFSTree.rootWalk]; rw [hpe]
      have h1len : (T.rootWalk (d + 1) v).1.length = d + 1 + 1 := (T.rootWalk_len (d + 1) v hvB hd).1
      have h2len : (T.rootWalk (d + 1) v).2.length = d + 1 := (T.rootWalk_len (d + 1) v hvB hd).2
      have hget1 : ∀ (k : ℕ) (hk : k < (T.rootWalk (d + 1) v).1.length),
          (T.rootWalk (d + 1) v).1.get ⟨k, hk⟩ = (v :: q.1).get ⟨k, by rw [hwalk] at hk; exact hk⟩ := by
        intro k hk; simp [List.get_eq_getElem, hwalk]
      have hget2 : ∀ (k : ℕ) (hk : k < (T.rootWalk (d + 1) v).2.length),
          (T.rootWalk (d + 1) v).2.get ⟨k, hk⟩ = (e :: q.2).get ⟨k, by rw [hwalk] at hk; exact hk⟩ := by
        intro k hk; simp [List.get_eq_getElem, hwalk]
      have hv_not_q1 : v ∉ q.1 := fun hm => by
        have := (hih.2.2.2.2.1 v hm).2; omega
      have he_not_q2 : e ∉ q.2 := fun hm => by
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hm
        have hj := hih.2.2.2.2.2.2.2.2.2 idx.val (by rw [← hih.2.1]; exact idx.isLt)
        have hq2_eq : q.2.get ⟨idx.val, by have := (T.rootWalk_len d (T.parentV v) hpB hdp_eq).2; omega⟩ = e := hidx
        rw [hq2_eq] at hj
        have hv_end : G.incVertex e v := (joins_iff_inc_other.mp hjo).1
        have hv_in_q : v ∈ q.1 := by
          rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hv_end with h | h
          · rw [← h, hu]; exact List.get_mem _ _
          · rw [← h, hv]; exact List.get_mem _ _
          · rw [← h, hu]; exact List.get_mem _ _
          · rw [← h, hv]; exact List.get_mem _ _
        exact hv_not_q1 hv_in_q
      refine ⟨h1len, h2len, by rw [hget1]; rfl, by rw [hget1]; exact hih.2.2.2.1, ?_, ?_,
        by rw [hwalk]; exact List.nodup_cons.mpr ⟨hv_not_q1, hih.2.2.2.2.2.2.1⟩,
        by rw [hwalk]; exact List.nodup_cons.mpr ⟨he_not_q2, hih.2.2.2.2.2.2.2.1⟩, ?_, ?_⟩
      · intro w hw; rw [hwalk] at hw
        rcases List.mem_cons.mp hw with rfl | hmq
        · exact ⟨hvB, hd.le⟩
        · have ⟨h1, h2⟩ := hih.2.2.2.2.1 w hmq; exact ⟨h1, by omega⟩
      · intro i hi
        rw [hget1]
        cases i with
        | zero => simpa using hd
        | succ j =>
            have := hih.2.2.2.2.2.1 j (by omega)
            simpa [Nat.succ_sub_succ] using this
      · intro f hf; rw [hwalk] at hf
        rcases List.mem_cons.mp hf with rfl | hmq
        · exact heT
        · exact hih.2.2.2.2.2.2.2.2.1 f hmq
      · intro i hi
        rw [hget2, hget1, hget1]
        cases i with
        | zero =>
            have h0 : q.1[0]'(by rw [hih.1]; omega) = T.parentV v := hih.2.2.1
            simpa only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, h0] using hjo
        | succ j =>
            simpa using hih.2.2.2.2.2.2.2.2.2 j (by omega)

/-- Every vertex in `T.rootWalk` uniquely determines its suffix down to the root `x`. -/
lemma BFSTree.rootWalk_suffix_eq {G : Multigraph n m} {B : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G B x r) (v : Fin n) (hvB : v ∈ B) :
    ∀ (k : ℕ) (hk : k ≤ T.dist v),
      let p := T.rootWalk (T.dist v) v
      let w := p.1.get ⟨k, by dsimp only [p]; have := (T.rootWalk_len (T.dist v) v hvB rfl).1; omega⟩
      p.1.drop k = (T.rootWalk (T.dist w) w).1 ∧
      p.2.drop k = (T.rootWalk (T.dist w) w).2 := by
  intro k
  induction k generalizing v with
  | zero =>
      intro _
      have h0 := (T.rootWalk_spec (T.dist v) v hvB rfl).2.2.1
      simp only [List.drop_zero, h0, and_self]
  | succ k ih =>
      intro hk
      have hdv_pos : 0 < T.dist v := by omega
      have hvx : v ≠ x := by rintro rfl; rw [T.hdist_x] at hdv_pos; omega
      obtain ⟨e, _, hpe, hpB, hdp, _⟩ := T.hparent v hvB hvx
      have hwalk : T.rootWalk (T.dist v) v =
          (v :: (T.rootWalk (T.dist (T.parentV v)) (T.parentV v)).1,
           e :: (T.rootWalk (T.dist (T.parentV v)) (T.parentV v)).2) := by
        have hsucc : T.dist v = T.dist (T.parentV v) + 1 := by omega
        conv_lhs => rw [hsucc]
        dsimp only [BFSTree.rootWalk]; rw [hpe]
      have hih := ih (T.parentV v) hpB (by omega)
      have hw_eq : (T.rootWalk (T.dist v) v).1.get ⟨k + 1, by have := (T.rootWalk_len (T.dist v) v hvB rfl).1; omega⟩ =
          (T.rootWalk (T.dist (T.parentV v)) (T.parentV v)).1.get ⟨k, by have := (T.rootWalk_len (T.dist (T.parentV v)) (T.parentV v) hpB rfl).1; omega⟩ := by
        simp [List.get_eq_getElem, hwalk]
      dsimp only
      rw [hw_eq]
      simp only [hwalk, List.drop_succ_cons]
      exact hih

/-- Fundamental cycle of a nontree edge `e ∈ E(B) \ T.edges` in a BFS tree `T`:
returns a simple cycle `(vs, es)` in `G[B]` whose edge list consists of tree edges plus `e`
and has length `≤ 2 * r + 1`. -/
theorem BFSTree.fundamentalCycle_exists {G : Multigraph n m} {V : Finset (Fin n)}
    {x : Fin n} {r : ℕ} (T : BFSTree G (G.bfsBall ∅ V r {x}) x r)
    (hsimp : IsSimpleTriangleFreeOn G V) (hBV : G.bfsBall ∅ V r {x} ⊆ V)
    (e : Fin m) (heB : e ∈ G.internalEdges (G.bfsBall ∅ V r {x})) (heT : e ∉ T.edges) :
    ∃ (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleCycle vs es ∧
      3 ≤ es.length ∧
      (∀ v ∈ vs, v ∈ G.bfsBall ∅ V r {x}) ∧
      es.length ≤ 2 * r + 1 ∧
      e ∈ es ∧
      (∀ f ∈ es, f = e ∨ f ∈ T.edges) ∧
      -- Every vertex on `vs` is on `rootWalk u` or `rootWalk v` above their LCA!
      ∃ (pu pv : List (Fin n)) (eu ev : List (Fin m)),
        vs = pu ++ pv.reverse ∧ es = eu ++ ev.reverse ++ [e] ∧
        pu.length = eu.length + 1 ∧ pv.length = ev.length ∧
        (∀ f ∈ eu, f ∈ T.edges) ∧ (∀ f ∈ ev, f ∈ T.edges) := by
  classical
  let B := G.bfsBall ∅ V r {x}
  have ⟨huB, hvB⟩ := (Finset.mem_filter.mp heB).2
  set pu_full := T.rootWalk (T.dist (G.u e)) (G.u e)
  set pv_full := T.rootWalk (T.dist (G.v e)) (G.v e)
  have hsu := T.rootWalk_spec (T.dist (G.u e)) (G.u e) huB rfl
  have hsv := T.rootWalk_spec (T.dist (G.v e)) (G.v e) hvB rfl
  have hpu_f1 : pu_full.1.length = T.dist (G.u e) + 1 := hsu.1
  have hpu_f2 : pu_full.2.length = T.dist (G.u e) := hsu.2.1
  have hpv_f1 : pv_full.1.length = T.dist (G.v e) + 1 := hsv.1
  have hpv_f2 : pv_full.2.length = T.dist (G.v e) := hsv.2.1
  -- Both `pu_full.1` and `pv_full.1` contain the root `x`! Find the FIRST index `iu` in `pu_full.1`
  -- whose vertex lies in `pv_full.1`.
  have hex_lca : ∃ iu, ∃ (h : iu < pu_full.1.length), pu_full.1.get ⟨iu, h⟩ ∈ pv_full.1 := by
    refine ⟨T.dist (G.u e), by omega, ?_⟩
    rw [hsu.2.2.2.1, ← hsv.2.2.2.1]
    exact List.get_mem _ _
  let iu := Nat.find hex_lca
  have ⟨hiu_lt, hiu_mem⟩ := Nat.find_spec hex_lca
  let w := pu_full.1.get ⟨iu, hiu_lt⟩
  obtain ⟨iv_fin, hiv_eq⟩ := List.mem_iff_get.mp hiu_mem
  let iv := iv_fin.val
  have hiv_lt : iv < pv_full.1.length := iv_fin.isLt
  have hiu_min : ∀ k (hk : k < iu), pu_full.1.get ⟨k, by dsimp only [iu] at hk; omega⟩ ∉ pv_full.1 := fun k hk => by
    intro hm
    exact Nat.find_min hex_lca hk ⟨by dsimp only [iu] at hk; omega, hm⟩
  -- Take `pu = pu_full.1.take (iu + 1)`, `eu = pu_full.2.take iu`,
  -- `pv = pv_full.1.take iv`, `ev = pv_full.2.take iv`!
  -- Wait: `pu` goes `u → ... → w` (length `iu + 1`, edges `eu` of length `iu`),
  -- and `pv_full.1.take (iv + 1)` goes `v → ... → w` (length `iv + 1`, edges `ev` of length `iv`).
  -- Reversing `(pv_full.1.take iv)` goes `prev(w) → ... → v` (length `iv`), so `vs = pu ++ (pv_full.1.take iv).reverse`
  -- starts at `u`, reaches `w` at index `iu`, then walks down to `v` at index `iu + iv`, and closes via `e`!
  let pu := pu_full.1.take (iu + 1)
  let eu := pu_full.2.take iu
  let pv_ext := pv_full.1.take (iv + 1)
  let pv_tail := pv_full.1.take iv
  let ev := pv_full.2.take iv
  let vs := pu ++ pv_tail.reverse
  let es_path := eu ++ ev.reverse
  have hpu_len : pu.length = iu + 1 := by simp [pu, Nat.min_eq_left (by omega : iu + 1 ≤ pu_full.1.length)]
  have heu_len : eu.length = iu := by simp [eu, Nat.min_eq_left (by omega : iu ≤ pu_full.2.length)]
  have hpvt_len : pv_tail.length = iv := by simp [pv_tail, Nat.min_eq_left (by omega : iv ≤ pv_full.1.length)]
  have hev_len : ev.length = iv := by simp [ev, Nat.min_eq_left (by omega : iv ≤ pv_full.2.length)]
  have hvs_len : vs.length = iu + iv + 1 := by simp [vs, hpu_len, hpvt_len]; omega
  have hesp_len : es_path.length = iu + iv := by simp [es_path, heu_len, hev_len]
  -- Disjointness of `pu` and `pv_tail`!
  have hdisj_pv : ∀ a ∈ pu, a ∉ pv_tail := by
    intro a hapu hapvt
    obtain ⟨ka, hka⟩ := List.mem_iff_get.mp hapu
    obtain ⟨kb, hkb⟩ := List.mem_iff_get.mp hapvt
    have hka_eq : pu_full.1.get ⟨ka.val, by omega⟩ = a := by
      rw [← hka]; simp [pu]
    have hkb_eq : pv_full.1.get ⟨kb.val, by omega⟩ = a := by
      rw [← hkb]; simp [pv_tail]
    by_cases hlt : ka.val < iu
    · exact hiu_min ka.val hlt (by rw [hka_eq, ← hkb_eq]; exact List.get_mem _ _)
    · have hkeq : ka.val = iu := by omega
      have haw : a = w := by rw [← hka_eq]; congr 1; exact Fin.ext hkeq
      -- `a = w = pv_full.1[iv]`, contradicting `kb.val < iv` by `pv_full.1.Nodup`!
      have hdup := (List.nodup_iff_injective_get.mp hsv.2.2.2.2.2.2.1)
        (show pv_full.1.get ⟨kb.val, by omega⟩ = pv_full.1.get iv_fin by rw [hkb_eq, haw, hiv_eq])
      have hval := congrArg Fin.val hdup
      dsimp only at hval
      have : kb.val < iv := by rw [← hpvt_len]; exact kb.isLt
      omega
  have hvs_nodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨hsu.2.2.2.2.2.2.1.take, List.nodup_reverse.mpr hsv.2.2.2.2.2.2.1.take, fun a ha b hb => ?_⟩
    intro heq
    exact hdisj_pv a ha (List.mem_reverse.mp (heq ▸ hb))
  -- Disjointness of `eu` and `ev` (an edge in `eu` has an endpoint in `pu_full.1.take iu`, disjoint from `pv_full.1`!).
  have hdisj_ev : ∀ f ∈ eu, f ∉ ev := by
    intro f hfeu hfev
    obtain ⟨ka, hka⟩ := List.mem_iff_get.mp hfeu
    obtain ⟨kb, hkb⟩ := List.mem_iff_get.mp hfev
    have hka_lt : ka.val < iu := by rw [← heu_len]; exact ka.isLt
    have hkb_lt : kb.val < iv := by rw [← hev_len]; exact kb.isLt
    have hfa : pu_full.2.get ⟨ka.val, by omega⟩ = f := by rw [← hka]; simp [eu]
    have hfb : pv_full.2.get ⟨kb.val, by omega⟩ = f := by rw [← hkb]; simp [ev]
    have hjoa := hsu.2.2.2.2.2.2.2.2.2 ka.val (by omega)
    have hjob := hsv.2.2.2.2.2.2.2.2.2 kb.val (by omega)
    rw [hfa] at hjoa; rw [hfb] at hjob
    -- Endpoint `pu_full.1[ka]` of `f` has `ka < iu` so it is NOT in `pv_full.1`, impossible since both endpoints of `f` are in `pv_full.1`!
    have ha_nmem := hiu_min ka.val hka_lt
    rcases hjoa with ⟨hu1, _⟩ | ⟨_, hv1⟩ <;> rcases hjob with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · exact ha_nmem (by rw [← hu1, hu2]; exact List.get_mem _ _)
    · exact ha_nmem (by rw [← hu1, hu2]; exact List.get_mem _ _)
    · exact ha_nmem (by rw [← hv1, hv2]; exact List.get_mem _ _)
    · exact ha_nmem (by rw [← hv1, hv2]; exact List.get_mem _ _)
  have hesp_nodup : es_path.Nodup := by
    rw [List.nodup_append]
    refine ⟨hsu.2.2.2.2.2.2.2.1.take, List.nodup_reverse.mpr hsv.2.2.2.2.2.2.2.1.take, fun a ha b hb => ?_⟩
    intro heq
    exact hdisj_ev a ha (List.mem_reverse.mp (heq ▸ hb))
  have hesp_in_T : ∀ f ∈ es_path, f ∈ T.edges := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hsu.2.2.2.2.2.2.2.2.1 f (List.mem_of_mem_take h1)
    · exact hsv.2.2.2.2.2.2.2.2.1 f (List.mem_of_mem_take (List.mem_reverse.mp h2))
  have he_not_esp : e ∉ es_path := fun hm => heT (hesp_in_T e hm)
  -- Step joins along `es_path`!
  have hstep_path : ∀ (i : ℕ) (hi : i < es_path.length),
      G.joins (es_path.get ⟨i, hi⟩) (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, by omega⟩) := by
    intro i hi
    by_cases hiu_i : i < iu
    · have he_i : es_path.get ⟨i, hi⟩ = pu_full.2.get ⟨i, by omega⟩ := by
        dsimp only [es_path]; rw [list_get_append_left (by omega)]; simp [eu]
      have hv_i : vs.get ⟨i, by omega⟩ = pu_full.1.get ⟨i, by omega⟩ := by
        dsimp only [vs]; rw [list_get_append_left (by omega)]; simp [pu]
      have hv_i1 : vs.get ⟨i + 1, by omega⟩ = pu_full.1.get ⟨i + 1, by omega⟩ := by
        dsimp only [vs]; rw [list_get_append_left (by omega)]; simp [pu]
      rw [he_i, hv_i, hv_i1]
      exact hsu.2.2.2.2.2.2.2.2.2 i (by omega)
    · -- `iu ≤ i < iu + iv`: walking DOWN `ev.reverse` from `w` to `v`!
      let j := iu + iv - 1 - i
      have hj_lt : j < iv := by omega
      have he_i : es_path.get ⟨i, hi⟩ = pv_full.2.get ⟨j, by omega⟩ := by
        dsimp only [es_path]
        rw [list_get_append_right (by omega)]
        simp only [list_get_reverse, heu_len, hev_len, ev, list_get_take]
        congr 1; exact Fin.ext (by dsimp only [j]; omega)
      have hv_i : vs.get ⟨i, by omega⟩ = pv_full.1.get ⟨j + 1, by omega⟩ := by
        by_cases hi_eq : i = iu
        · have hj1 : j + 1 = iv := by omega
          dsimp only [vs]
          rw [list_get_append_left (by omega)]
          simp only [pu, list_get_take]
          have h1 : pu_full.1.get ⟨i, by omega⟩ = pu_full.1.get ⟨Nat.find hex_lca, hiu_lt⟩ := by
            congr 1; exact Fin.ext hi_eq
          rw [h1, ← hiv_eq]; congr 1; exact Fin.ext hj1.symm
        · dsimp only [vs]
          rw [list_get_append_right (by omega)]
          simp only [list_get_reverse, hpu_len, hpvt_len, pv_tail, list_get_take]
          congr 1; exact Fin.ext (by dsimp only [j]; omega)
      have hv_i1 : vs.get ⟨i + 1, by omega⟩ = pv_full.1.get ⟨j, by omega⟩ := by
        dsimp only [vs]
        rw [list_get_append_right (by omega)]
        simp only [list_get_reverse, hpu_len, hpvt_len, pv_tail, list_get_take]
        congr 1; exact Fin.ext (by dsimp only [j]; omega)
      rw [he_i, hv_i, hv_i1]
      exact joins_symm.mp (hsv.2.2.2.2.2.2.2.2.2 j (by omega))
  -- Closing edge `e` joins `vs[iu + iv] = G.v e` to `vs[0] = G.u e`!
  have hvs_0 : vs.get ⟨0, by omega⟩ = G.u e := by
    dsimp only [vs]; rw [list_get_append_left (by omega)]; simpa [pu] using hsu.2.2.1
  have hvs_last : vs.get ⟨es_path.length, by omega⟩ = G.v e := by
    by_cases hiv0 : iv = 0
    · have hlen_e : es_path.length = iu := by omega
      dsimp only [vs]; rw [list_get_append_left (by omega)]
      simp only [pu, list_get_take]
      have h1 : pu_full.1.get ⟨es_path.length, by omega⟩ = pu_full.1.get ⟨Nat.find hex_lca, hiu_lt⟩ := by
        congr 1; exact Fin.ext hlen_e
      rw [h1, ← hiv_eq]
      have : iv_fin = ⟨0, by omega⟩ := Fin.ext hiv0
      rw [this]; exact hsv.2.2.1
    · dsimp only [vs]; rw [list_get_append_right (by omega)]
      simp only [list_get_reverse, hpu_len, hpvt_len, hesp_len, pv_tail, list_get_take]
      have : (⟨iv - 1 - (iu + iv - (iu + 1)), by omega⟩ : Fin pv_full.1.length) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this]; exact hsv.2.2.1
  -- Show `es_path.length ≥ 2` using looplessness and simplicity of `G[V]`!
  have hge2 : 2 ≤ es_path.length := by
    by_contra hlt2
    rcases (show es_path.length = 0 ∨ es_path.length = 1 by omega) with h0 | h1
    · have heq : G.u e = G.v e := by
        rw [← hvs_0, ← hvs_last]; congr 1; exact Fin.ext h0.symm
      exact G.loopless e heq
    · -- Length 1: `es_path[0] ∈ T.edges` joins `G.u e` and `G.v e` — parallel to `e`, contradicting simplicity!
      have hj0 := hstep_path 0 (by omega)
      have h0v : vs.get ⟨0, by omega⟩ = G.u e := hvs_0
      have h1v : vs.get ⟨1, by omega⟩ = G.v e := by rw [← hvs_last]; congr 1; exact Fin.ext h1.symm
      rw [h0v, h1v] at hj0
      let f0 := es_path.get ⟨0, by omega⟩
      have hf0T : f0 ∈ T.edges := hesp_in_T f0 (List.get_mem _ _)
      have hf0V : f0 ∈ G.internalEdges V := by
        have hf0B := T.hedges_sub hf0T
        have ⟨a, b⟩ := (Finset.mem_filter.mp hf0B).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBV a, hBV b⟩
      have heV : e ∈ G.internalEdges V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBV huB, hBV hvB⟩
      have heq : f0 = e := hsimp.1 f0 hf0V e heV hj0
      exact heT (heq ▸ hf0T)
  have hclose : G.joins e (vs.get ⟨es_path.length, by omega⟩) (vs.get ⟨0, by omega⟩) := by
    rw [hvs_last, hvs_0]; exact joins_symm.mp (Or.inl ⟨rfl, rfl⟩)
  have hcyc : G.IsSimpleCycle vs (es_path ++ [e]) :=
    simple_cycle_of_path_plus_edge vs es_path e (by omega) hge2 hvs_nodup hesp_nodup he_not_esp hstep_path hclose
  refine ⟨vs, es_path ++ [e], hcyc, by simp; omega, ?_, ?_, by simp, ?_, pu, pv_tail, eu, ev, rfl, rfl,
    by omega, ?_, fun f hf => hsu.2.2.2.2.2.2.2.2.1 f (List.mem_of_mem_take hf),
    fun f hf => hsv.2.2.2.2.2.2.2.2.1 f (List.mem_of_mem_take hf)⟩
  · intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact (hsu.2.2.2.2.1 z (List.mem_of_mem_take h1)).1
    · exact (hsv.2.2.2.2.1 z (List.mem_of_mem_take (List.mem_reverse.mp h2))).1
  · have hru := T.hdist_le (G.u e) huB
    have hrv := T.hdist_le (G.v e) hvB
    simp only [List.length_append, List.length_singleton, hesp_len]
    omega
  · intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact Or.inr (hesp_in_T f h1)
    · exact Or.inl (List.mem_singleton.mp h2)
  · omega

/-- Uniqueness of simple paths in a `BFSTree`: any two vertex-simple paths in `T.edges`
joining the same endpoints `a` and `b` have the EXACT same vertex list (and hence same length)! -/
lemma BFSTree.unique_simple_path {G : Multigraph n m} {B : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G B x r) :
    ∀ (vs₁ vs₂ : List (Fin n)) (es₁ es₂ : List (Fin m))
      (hlen1 : vs₁.length = es₁.length + 1) (hlen2 : vs₂.length = es₂.length + 1),
      vs₁.Nodup → vs₂.Nodup →
      (∀ f ∈ es₁, f ∈ T.edges) → (∀ f ∈ es₂, f ∈ T.edges) →
      (∀ i (hi : i < es₁.length), G.joins (es₁.get ⟨i, hi⟩) (vs₁.get ⟨i, by omega⟩) (vs₁.get ⟨i + 1, by omega⟩)) →
      (∀ i (hi : i < es₂.length), G.joins (es₂.get ⟨i, hi⟩) (vs₂.get ⟨i, by omega⟩) (vs₂.get ⟨i + 1, by omega⟩)) →
      vs₁.get ⟨0, by omega⟩ = vs₂.get ⟨0, by omega⟩ →
      vs₁.get ⟨es₁.length, by omega⟩ = vs₂.get ⟨es₂.length, by omega⟩ →
      vs₁ = vs₂ := by
  -- Every tree edge joins some `v ∈ B \ {x}` to `T.parentV v` with `dist (parentV v) + 1 = dist v`.
  have hedge_parent : ∀ e ∈ T.edges, ∀ a b : Fin n, G.joins e a b →
      (a ∈ B ∧ a ≠ x ∧ T.parentV a = b ∧ T.dist b + 1 = T.dist a) ∨
      (b ∈ B ∧ b ≠ x ∧ T.parentV b = a ∧ T.dist a + 1 = T.dist b) := by
    intro e heT a b hjo
    obtain ⟨v, hvB, hvx, hpe⟩ := T.hedges_eq e heT
    obtain ⟨e', _, hpe', _, hd, hjo'⟩ := T.hparent v hvB hvx
    have hee' : e' = e := Option.some.inj (hpe'.symm.trans hpe)
    subst hee'
    rcases hjo with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hjo' with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · left; have ha : a = v := hu1.symm.trans hu2; have hb : b = T.parentV v := hv1.symm.trans hv2
      subst ha; subst hb; exact ⟨hvB, hvx, rfl, hd⟩
    · right; have ha : a = T.parentV v := hu1.symm.trans hu2; have hb : b = v := hv1.symm.trans hv2
      subst ha; subst hb; exact ⟨hvB, hvx, rfl, hd⟩
    · right; have ha : a = T.parentV v := hv1.symm.trans hv2; have hb : b = v := hu1.symm.trans hu2
      subst ha; subst hb; exact ⟨hvB, hvx, rfl, hd⟩
    · left; have ha : a = v := hv1.symm.trans hv2; have hb : b = T.parentV v := hu1.symm.trans hu2
      subst ha; subst hb; exact ⟨hvB, hvx, rfl, hd⟩
  have hno_peak : ∀ (vs : List (Fin n)) (es : List (Fin m)) (hlen : vs.length = es.length + 1),
      vs.Nodup → (∀ f ∈ es, f ∈ T.edges) →
      (∀ i (hi : i < es.length), G.joins (es.get ⟨i, hi⟩) (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, by omega⟩)) →
      ∀ (i : ℕ) (hi : i + 1 < es.length),
        T.dist (vs.get ⟨i, by omega⟩) < T.dist (vs.get ⟨i + 1, by omega⟩) →
        T.dist (vs.get ⟨i + 1, by omega⟩) < T.dist (vs.get ⟨i + 2, by omega⟩) := by
    intro vs es hlen hnodup hesT hstep i hi hup
    have hj1 := hedge_parent (es.get ⟨i, by omega⟩) (hesT _ (List.get_mem _ _)) _ _ (hstep i (by omega))
    have hj2 := hedge_parent (es.get ⟨i + 1, by omega⟩) (hesT _ (List.get_mem _ _)) _ _ (hstep (i + 1) hi)
    rcases hj1 with ⟨_, _, _, h1⟩ | ⟨_, _, hp1, _⟩
    · omega
    · rcases hj2 with ⟨_, _, hp2, _⟩ | ⟨_, _, _, h2⟩
      · have heq : vs.get ⟨i, by omega⟩ = vs.get ⟨i + 2, by omega⟩ := hp1.symm.trans hp2
        have hinj := List.nodup_iff_injective_get.mp hnodup heq
        have hval := congrArg Fin.val hinj; dsimp only at hval; omega
      · have hidx : (⟨i + 1 + 1, by omega⟩ : Fin vs.length) = ⟨i + 2, by omega⟩ := Fin.ext rfl
        rw [hidx] at h2; omega
  have hup_mono : ∀ (vs : List (Fin n)) (es : List (Fin m)) (hlen : vs.length = es.length + 1),
      vs.Nodup → (∀ f ∈ es, f ∈ T.edges) →
      (∀ i (hi : i < es.length), G.joins (es.get ⟨i, hi⟩) (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, by omega⟩)) →
      ∀ (k : ℕ) (hk : k ≤ es.length) (h1 : 1 ≤ es.length),
        T.dist (vs.get ⟨0, by omega⟩) < T.dist (vs.get ⟨1, by omega⟩) →
        k ≥ 1 → T.dist (vs.get ⟨0, by omega⟩) < T.dist (vs.get ⟨k, by omega⟩) := by
    intro vs es hlen hnodup hesT hstep k
    induction k with
    | zero => intro _ _ _ h1; omega
    | succ k ih =>
        intro hk hlen1 h01 _
        by_cases hk0 : k = 0
        · subst hk0; exact h01
        · have hprev := ih (by omega) hlen1 h01 (by omega)
          have hstep_up : ∀ j (hj : j < es.length),
              T.dist (vs.get ⟨j, by omega⟩) < T.dist (vs.get ⟨j + 1, by omega⟩) := by
            intro j
            induction j with
            | zero => intro _; exact h01
            | succ j' ihj => intro hj'; exact hno_peak vs es hlen hnodup hesT hstep j' hj' (ihj (by omega))
          have hlast := hstep_up k (by omega)
          omega
  have hstep_start : ∀ (vs : List (Fin n)) (es : List (Fin m)) (hlen : vs.length = es.length + 1)
      (h1 : 1 ≤ es.length), vs.Nodup → (∀ f ∈ es, f ∈ T.edges) →
      (∀ i (hi : i < es.length), G.joins (es.get ⟨i, hi⟩) (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, by omega⟩)) →
      T.dist (vs.get ⟨es.length, by omega⟩) ≤ T.dist (vs.get ⟨0, by omega⟩) →
      vs.get ⟨1, by omega⟩ = T.parentV (vs.get ⟨0, by omega⟩) := by
    intro vs es hlen h1 hnodup hesT hstep hle
    have hj0 := hedge_parent (es.get ⟨0, by omega⟩) (hesT _ (List.get_mem _ _)) _ _ (hstep 0 (by omega))
    rcases hj0 with ⟨_, _, hp, _⟩ | ⟨_, _, _, hd⟩
    · exact hp.symm
    · have h01 : T.dist (vs.get ⟨0, by omega⟩) < T.dist (vs.get ⟨1, by omega⟩) := by
        have hd' : T.dist (vs.get ⟨0, by omega⟩) + 1 = T.dist (vs.get ⟨1, by omega⟩) := hd
        omega
      have hgt := hup_mono vs es hlen hnodup hesT hstep es.length le_rfl h1 h01 h1
      omega
  intro vs₁ vs₂ es₁ es₂ hlen1 hlen2 hnd1 hnd2 hT1 hT2 hst1 hst2 h0 hlast
  suffices ∀ (L : ℕ) (vs₁ vs₂ : List (Fin n)) (es₁ es₂ : List (Fin m))
      (_hL : es₁.length + es₂.length ≤ L)
      (hlen1 : vs₁.length = es₁.length + 1) (hlen2 : vs₂.length = es₂.length + 1),
      vs₁.Nodup → vs₂.Nodup →
      (∀ f ∈ es₁, f ∈ T.edges) → (∀ f ∈ es₂, f ∈ T.edges) →
      (∀ i (hi : i < es₁.length), G.joins (es₁.get ⟨i, hi⟩) (vs₁.get ⟨i, by omega⟩) (vs₁.get ⟨i + 1, by omega⟩)) →
      (∀ i (hi : i < es₂.length), G.joins (es₂.get ⟨i, hi⟩) (vs₂.get ⟨i, by omega⟩) (vs₂.get ⟨i + 1, by omega⟩)) →
      vs₁.get ⟨0, by omega⟩ = vs₂.get ⟨0, by omega⟩ →
      vs₁.get ⟨es₁.length, by omega⟩ = vs₂.get ⟨es₂.length, by omega⟩ →
      vs₁ = vs₂ by
    exact this (es₁.length + es₂.length) vs₁ vs₂ es₁ es₂ le_rfl hlen1 hlen2 hnd1 hnd2 hT1 hT2 hst1 hst2 h0 hlast
  intro L
  induction L with
  | zero =>
      intro vs₁ vs₂ es₁ es₂ hL hlen1 hlen2 _ _ _ _ _ _ h0 _
      have he1 : es₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have he2 : es₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst he1; subst he2
      rcases vs₁ with _ | ⟨a, _ | _⟩ <;> simp at hlen1
      rcases vs₂ with _ | ⟨b, _ | _⟩ <;> simp at hlen2
      simpa using h0
  | succ L ih =>
      intro vs₁ vs₂ es₁ es₂ hL hlen1 hlen2 hnd1 hnd2 hT1 hT2 hst1 hst2 h0 hlast
      -- Handle empty cases first (`a = b` forces BOTH to be empty!).
      have hsame_end_nil : ∀ (vs : List (Fin n)) (es : List (Fin m)) (hl : vs.length = es.length + 1),
          vs.Nodup →
          vs.get ⟨0, by omega⟩ = vs.get ⟨es.length, by omega⟩ → es.length = 0 := by
        intro vs es hl hnd heq
        have hinj := List.nodup_iff_injective_get.mp hnd heq
        have hval := congrArg Fin.val hinj; dsimp only at hval; omega
      by_cases h10 : es₁.length = 0
      · have h20 : es₂.length = 0 := hsame_end_nil vs₂ es₂ hlen2 hnd2
          (by rw [← h0, ← hlast]; congr 1; exact Fin.ext h10.symm)
        rw [h10] at hlen1; rw [h20] at hlen2
        rcases vs₁ with _ | ⟨a, _ | _⟩ <;> simp at hlen1
        rcases vs₂ with _ | ⟨b, _ | _⟩ <;> simp at hlen2
        simpa using h0
      · by_cases h20 : es₂.length = 0
        · have h10' : es₁.length = 0 := hsame_end_nil vs₁ es₁ hlen1 hnd1
            (by rw [h0, hlast]; congr 1; exact Fin.ext h20.symm)
          omega
        · -- Both `es₁.length ≥ 1` and `es₂.length ≥ 1`!
          by_cases hdist : T.dist (vs₁.get ⟨es₁.length, by omega⟩) ≤ T.dist (vs₁.get ⟨0, by omega⟩)
          · -- Both paths MUST start by stepping to `T.parentV a`!
            have hv1_1 := hstep_start vs₁ es₁ hlen1 (by omega) hnd1 hT1 hst1 hdist
            have hdist2 : T.dist (vs₂.get ⟨es₂.length, by omega⟩) ≤ T.dist (vs₂.get ⟨0, by omega⟩) := by
              rw [← h0, ← hlast]; exact hdist
            have hv2_1 := hstep_start vs₂ es₂ hlen2 (by omega) hnd2 hT2 hst2 hdist2
            rcases vs₁ with _ | ⟨a₁, t₁⟩; · simp at hlen1
            rcases vs₂ with _ | ⟨a₂, t₂⟩; · simp at hlen2
            rcases es₁ with _ | ⟨f₁, fs₁⟩; · simp at h10
            rcases es₂ with _ | ⟨f₂, fs₂⟩; · simp at h20
            have ha_eq : a₁ = a₂ := by simpa using h0
            subst ha_eq
            have ht_eq : t₁ = t₂ := by
              refine ih t₁ t₂ fs₁ fs₂ (by simp at hL; omega) (by simp at hlen1; omega)
                (by simp at hlen2; omega) (List.nodup_cons.mp hnd1).2 (List.nodup_cons.mp hnd2).2
                (fun f hf => hT1 f (List.mem_cons_of_mem _ hf))
                (fun f hf => hT2 f (List.mem_cons_of_mem _ hf))
                (fun i hi => by simpa using hst1 (i + 1) (by simp; omega))
                (fun i hi => by simpa using hst2 (i + 1) (by simp; omega)) ?_ ?_
              · simpa using hv1_1.trans hv2_1.symm
              · simpa using hlast
            rw [ht_eq]
          · -- Otherwise `dist (end) > dist (start)`: reverse BOTH paths and apply the exact same step!
            have hrev_spec : ∀ (vs : List (Fin n)) (es : List (Fin m)) (hlen : vs.length = es.length + 1),
                vs.Nodup → (∀ f ∈ es, f ∈ T.edges) →
                (∀ i (hi : i < es.length), G.joins (es.get ⟨i, hi⟩) (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, by omega⟩)) →
                ∀ i (hi : i < es.reverse.length),
                  G.joins (es.reverse.get ⟨i, hi⟩)
                    (vs.reverse.get ⟨i, by simp only [List.length_reverse] at hi ⊢; omega⟩)
                    (vs.reverse.get ⟨i + 1, by simp only [List.length_reverse] at hi ⊢; omega⟩) := by
              intro vs es hlen _ _ hst i hi
              simp only [List.length_reverse] at hi
              have h1 : es.reverse.get ⟨i, by simp only [List.length_reverse]; omega⟩ = es.get ⟨es.length - 1 - i, by omega⟩ := by
                exact list_get_reverse es ⟨i, by simp only [List.length_reverse]; omega⟩
              have h2 : vs.reverse.get ⟨i, by simp only [List.length_reverse]; omega⟩ = vs.get ⟨es.length - i, by omega⟩ := by
                simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              have h3 : vs.reverse.get ⟨i + 1, by simp only [List.length_reverse]; omega⟩ = vs.get ⟨es.length - 1 - i, by omega⟩ := by
                simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [h1, h2, h3]
              have hj := hst (es.length - 1 - i) (by omega)
              have hidx : (⟨es.length - 1 - i + 1, by omega⟩ : Fin vs.length) = ⟨es.length - i, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx] at hj
              exact joins_symm.mp hj
            have hdist_r1 : T.dist (vs₁.reverse.get ⟨es₁.reverse.length, by simp only [List.length_reverse]; omega⟩) ≤
                T.dist (vs₁.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩) := by
              have ha : vs₁.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ = vs₁.get ⟨es₁.length, by omega⟩ := by
                simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              have hb : vs₁.reverse.get ⟨es₁.reverse.length, by simp only [List.length_reverse]; omega⟩ = vs₁.get ⟨0, by omega⟩ := by
                simp only [list_get_reverse, List.length_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [ha, hb]; omega
            have hdist_r2 : T.dist (vs₂.reverse.get ⟨es₂.reverse.length, by simp only [List.length_reverse]; omega⟩) ≤
                T.dist (vs₂.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩) := by
              have ha : vs₂.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ = vs₂.get ⟨es₂.length, by omega⟩ := by
                simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              have hb : vs₂.reverse.get ⟨es₂.reverse.length, by simp only [List.length_reverse]; omega⟩ = vs₂.get ⟨0, by omega⟩ := by
                simp only [list_get_reverse, List.length_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [ha, hb, ← h0, ← hlast]; omega
            have hst_r1 := hrev_spec vs₁ es₁ hlen1 hnd1 hT1 hst1
            have hst_r2 := hrev_spec vs₂ es₂ hlen2 hnd2 hT2 hst2
            have hv1_1 := hstep_start vs₁.reverse es₁.reverse (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
              (List.nodup_reverse.mpr hnd1) (fun f hf => hT1 f (List.mem_reverse.mp hf)) hst_r1 hdist_r1
            have hv2_1 := hstep_start vs₂.reverse es₂.reverse (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
              (List.nodup_reverse.mpr hnd2) (fun f hf => hT2 f (List.mem_reverse.mp hf)) hst_r2 hdist_r2
            have hr0 : vs₁.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ = vs₂.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ := by
              have ha : vs₁.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ = vs₁.get ⟨es₁.length, by omega⟩ := by
                simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              have hb : vs₂.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ = vs₂.get ⟨es₂.length, by omega⟩ := by
                simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [ha, hb]; exact hlast
            have hrlast : vs₁.reverse.get ⟨es₁.reverse.length, by simp only [List.length_reverse]; omega⟩ =
                vs₂.reverse.get ⟨es₂.reverse.length, by simp only [List.length_reverse]; omega⟩ := by
              have ha : vs₁.reverse.get ⟨es₁.reverse.length, by simp only [List.length_reverse]; omega⟩ = vs₁.get ⟨0, by omega⟩ := by
                simp only [list_get_reverse, List.length_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              have hb : vs₂.reverse.get ⟨es₂.reverse.length, by simp only [List.length_reverse]; omega⟩ = vs₂.get ⟨0, by omega⟩ := by
                simp only [list_get_reverse, List.length_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [ha, hb]; exact h0
            have hrev_eq : vs₁.reverse = vs₂.reverse := by
              have hlenr1 : vs₁.reverse.length = es₁.reverse.length + 1 := by simp only [List.length_reverse]; omega
              have hlenr2 : vs₂.reverse.length = es₂.reverse.length + 1 := by simp only [List.length_reverse]; omega
              have hL' : es₁.reverse.length + es₂.reverse.length ≤ L + 1 := by simp only [List.length_reverse]; omega
              cases hr1 : vs₁.reverse with
              | nil => simp [hr1] at hlenr1
              | cons b₁ t₁ =>
                cases hr2 : vs₂.reverse with
                | nil => simp [hr2] at hlenr2
                | cons b₂ t₂ =>
                  cases hre1 : es₁.reverse with
                  | nil =>
                    have : es₁.length = 0 := by simpa using congrArg List.length hre1
                    omega
                  | cons g₁ gs₁ =>
                    cases hre2 : es₂.reverse with
                    | nil =>
                      have : es₂.length = 0 := by simpa using congrArg List.length hre2
                      omega
                    | cons g₂ gs₂ =>
                      have hb_eq : b₁ = b₂ := by simpa [hr1, hr2] using hr0
                      subst hb_eq
                      have hnd_r1 : (b₁ :: t₁).Nodup := hr1 ▸ (List.nodup_reverse.mpr hnd1)
                      have hnd_r2 : (b₁ :: t₂).Nodup := hr2 ▸ (List.nodup_reverse.mpr hnd2)
                      have hT_r1 : ∀ f ∈ g₁ :: gs₁, f ∈ T.edges := fun f hf => hT1 f (List.mem_reverse.mp (hre1 ▸ hf))
                      have hT_r2 : ∀ f ∈ g₂ :: gs₂, f ∈ T.edges := fun f hf => hT2 f (List.mem_reverse.mp (hre2 ▸ hf))
                      have hlen_bt1 : (b₁ :: t₁).length = (g₁ :: gs₁).length + 1 := by
                        rw [← hr1, ← hre1]; exact hlenr1
                      have hlen_bt2 : (b₁ :: t₂).length = (g₂ :: gs₂).length + 1 := by
                        rw [← hr2, ← hre2]; exact hlenr2
                      have hst_r1' : ∀ i (hi : i < (g₁ :: gs₁).length),
                          G.joins ((g₁ :: gs₁).get ⟨i, hi⟩) ((b₁ :: t₁).get ⟨i, by omega⟩)
                            ((b₁ :: t₁).get ⟨i + 1, by omega⟩) := by
                        intro i hi
                        have h := hst_r1 i (by rw [hre1]; exact hi)
                        have he : es₁.reverse.get ⟨i, by rw [hre1]; exact hi⟩ = (g₁ :: gs₁).get ⟨i, hi⟩ := by
                          simp [List.get_eq_getElem, hre1]
                        have hv1 : vs₁.reverse.get ⟨i, by rw [hr1]; omega⟩ = (b₁ :: t₁).get ⟨i, by omega⟩ := by
                          simp [List.get_eq_getElem, hr1]
                        have hv2 : vs₁.reverse.get ⟨i + 1, by rw [hr1]; omega⟩ = (b₁ :: t₁).get ⟨i + 1, by omega⟩ := by
                          simp [List.get_eq_getElem, hr1]
                        rw [← he, ← hv1, ← hv2]; exact h
                      have hst_r2' : ∀ i (hi : i < (g₂ :: gs₂).length),
                          G.joins ((g₂ :: gs₂).get ⟨i, hi⟩) ((b₁ :: t₂).get ⟨i, by omega⟩)
                            ((b₁ :: t₂).get ⟨i + 1, by omega⟩) := by
                        intro i hi
                        have h := hst_r2 i (by rw [hre2]; exact hi)
                        have he : es₂.reverse.get ⟨i, by rw [hre2]; exact hi⟩ = (g₂ :: gs₂).get ⟨i, hi⟩ := by
                          simp [List.get_eq_getElem, hre2]
                        have hv1 : vs₂.reverse.get ⟨i, by rw [hr2]; omega⟩ = (b₁ :: t₂).get ⟨i, by omega⟩ := by
                          simp [List.get_eq_getElem, hr2]
                        have hv2 : vs₂.reverse.get ⟨i + 1, by rw [hr2]; omega⟩ = (b₁ :: t₂).get ⟨i + 1, by omega⟩ := by
                          simp [List.get_eq_getElem, hr2]
                        rw [← he, ← hv1, ← hv2]; exact h
                      have ht_eq : t₁ = t₂ := by
                        refine ih t₁ t₂ gs₁ gs₂ (by rw [hre1, hre2] at hL'; simp at hL'; omega)
                          (by simp at hlen_bt1; omega)
                          (by simp at hlen_bt2; omega)
                          (List.nodup_cons.mp hnd_r1).2 (List.nodup_cons.mp hnd_r2).2
                          (fun f hf => hT_r1 f (List.mem_cons_of_mem _ hf))
                          (fun f hf => hT_r2 f (List.mem_cons_of_mem _ hf))
                          (fun i hi => by simpa using hst_r1' (i + 1) (by simp; omega))
                          (fun i hi => by simpa using hst_r2' (i + 1) (by simp; omega)) ?_ ?_
                        · have h1' : t₁.get ⟨0, by simp at hlen_bt1; omega⟩ = T.parentV b₁ := by
                            simpa [hr1] using hv1_1
                          have h2' : t₂.get ⟨0, by simp at hlen_bt2; omega⟩ = T.parentV b₁ := by
                            simpa [hr2] using hv2_1
                          exact h1'.trans h2'.symm
                        · simpa [hr1, hr2, hre1, hre2] using hrlast
                      rw [ht_eq]
            exact List.reverse_injective hrev_eq

private def outerA1 (vs₁ : List (Fin n)) (i0 i1 : ℕ) : List (Fin n) :=
  (vs₁.take (i0 + 1)).reverse ++ (vs₁.drop (i1 + 1)).reverse

private def outerE1 (es1p : List (Fin m)) (e₁ : Fin m) (i0 i1 : ℕ) : List (Fin m) :=
  (es1p.take i0).reverse ++ [e₁] ++ (es1p.drop i1).reverse

private def outerA2 (vs₂' : List (Fin n)) (j0 j1 : ℕ) : List (Fin n) :=
  (vs₂'.drop j1) ++ (vs₂'.take j0)

private def outerE2 (es2p' : List (Fin m)) (e₂ : Fin m) (j0 j1 : ℕ) : List (Fin m) :=
  (es2p'.drop j1) ++ [e₂] ++ (es2p'.take j0)

private lemma outerA1_len (vs₁ : List (Fin n)) (i0 i1 : ℕ) (hi01 : i0 < i1) (hi1 : i1 < vs₁.length) :
    (outerA1 vs₁ i0 i1).length = vs₁.length - (i1 - i0) := by
  simp only [outerA1, List.length_append, List.length_reverse, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : i0 + 1 ≤ vs₁.length)]; omega

private lemma outerE1_len (es1p : List (Fin m)) (e₁ : Fin m) (i0 i1 : ℕ)
    (hi01 : i0 < i1) (hi1 : i1 ≤ es1p.length) :
    (outerE1 es1p e₁ i0 i1).length = es1p.length + 1 - (i1 - i0) := by
  simp only [outerE1, List.length_append, List.length_reverse, List.length_take, List.length_drop,
    List.length_singleton, Nat.min_eq_left (by omega : i0 ≤ es1p.length)]; omega

private lemma outerA2_len (vs₂' : List (Fin n)) (j0 j1 : ℕ) (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length) :
    (outerA2 vs₂' j0 j1).length = vs₂'.length - (j1 - j0) := by
  simp only [outerA2, List.length_append, List.length_drop, List.length_take,
    Nat.min_eq_left (by omega : j0 ≤ vs₂'.length)]; omega

private lemma outerE2_len (es2p' : List (Fin m)) (e₂ : Fin m) (j0 j1 : ℕ)
    (hj01 : j0 < j1) (hj1 : j1 ≤ es2p'.length) :
    (outerE2 es2p' e₂ j0 j1).length = es2p'.length + 1 - (j1 - j0) := by
  simp only [outerE2, List.length_append, List.length_drop, List.length_take,
    List.length_singleton, Nat.min_eq_left (by omega : j0 ≤ es2p'.length)]; omega

private lemma outerV_b1 (vs₁ vs₂' : List (Fin n)) (i0 i1 j0 j1 : ℕ)
    (hi01 : i0 < i1) (hi1 : i1 < vs₁.length) (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length)
    (t : ℕ) (ht : t < i0 + 1) :
    (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨t, by
      rw [List.length_append, outerA1_len vs₁ i0 i1 hi01 hi1, outerA2_len vs₂' j0 j1 hj01 hj1]; omega⟩ =
    vs₁.get ⟨i0 - t, by omega⟩ := by
  have h1 := outerA1_len vs₁ i0 i1 hi01 hi1
  rw [list_get_append_left (by omega : t < (outerA1 vs₁ i0 i1).length)]
  unfold outerA1
  have hlen : ((vs₁.take (i0 + 1)).reverse).length = i0 + 1 := by
    simp [Nat.min_eq_left (by omega : i0 + 1 ≤ vs₁.length)]
  rw [list_get_append_left (by omega : t < ((vs₁.take (i0 + 1)).reverse).length),
      list_get_reverse, list_get_take]
  congr 1; exact Fin.ext (by dsimp only; simp only [List.length_take, Nat.min_eq_left (by omega : i0 + 1 ≤ vs₁.length)]; omega)

private lemma outerV_b2 (vs₁ vs₂' : List (Fin n)) (i0 i1 j0 j1 : ℕ)
    (hi01 : i0 < i1) (hi1 : i1 < vs₁.length) (_hj01 : j0 < j1) (_hj1 : j1 < vs₂'.length)
    (t : ℕ) (ht : i0 + 1 ≤ t) (ht2 : t < (outerA1 vs₁ i0 i1).length) :
    (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨t, by rw [List.length_append]; omega⟩ =
    vs₁.get ⟨vs₁.length - 1 - (t - (i0 + 1)), by
      have := outerA1_len vs₁ i0 i1 hi01 hi1; omega⟩ := by
  have ht2' : t < vs₁.length - (i1 - i0) := by have := outerA1_len vs₁ i0 i1 hi01 hi1; omega
  rw [list_get_append_left ht2]
  unfold outerA1 at ht2 ⊢
  have hlen : ((vs₁.take (i0 + 1)).reverse).length = i0 + 1 := by
    simp [Nat.min_eq_left (by omega : i0 + 1 ≤ vs₁.length)]
  rw [list_get_append_right (by omega : ((vs₁.take (i0 + 1)).reverse).length ≤ t),
      list_get_reverse, list_get_drop]
  congr 1; exact Fin.ext (by dsimp only; simp only [hlen, List.length_drop]; omega)

private lemma outerV_b3 (vs₁ vs₂' : List (Fin n)) (i0 i1 j0 j1 : ℕ)
    (_hi01 : i0 < i1) (_hi1 : i1 < vs₁.length) (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length)
    (t : ℕ) (ht : (outerA1 vs₁ i0 i1).length ≤ t)
    (ht2 : t < (outerA1 vs₁ i0 i1).length + (vs₂'.length - j1)) :
    (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨t, by
      rw [List.length_append, outerA2_len vs₂' j0 j1 hj01 hj1]; omega⟩ =
    vs₂'.get ⟨j1 + (t - (outerA1 vs₁ i0 i1).length), by omega⟩ := by
  rw [list_get_append_right ht]
  unfold outerA2
  rw [list_get_append_left (by simp only [List.length_drop]; omega), list_get_drop]

private lemma outerV_b4 (vs₁ vs₂' : List (Fin n)) (i0 i1 j0 j1 : ℕ)
    (_hi01 : i0 < i1) (_hi1 : i1 < vs₁.length) (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length)
    (t : ℕ) (ht : (outerA1 vs₁ i0 i1).length + (vs₂'.length - j1) ≤ t)
    (ht2 : t < (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length) :
    (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨t, ht2⟩ =
    vs₂'.get ⟨t - ((outerA1 vs₁ i0 i1).length + (vs₂'.length - j1)), by
      have := outerA2_len vs₂' j0 j1 hj01 hj1; rw [List.length_append] at ht2; omega⟩ := by
  rw [list_get_append_right (by omega : (outerA1 vs₁ i0 i1).length ≤ t)]
  unfold outerA2
  rw [list_get_append_right (by simp only [List.length_drop]; omega), list_get_take]
  congr 1; exact Fin.ext (by dsimp only; simp only [List.length_drop]; omega)

/-- Helper (first half `k < (outerE1 ...).length`) for `outer_even_cycle_from_shared_subpath`. -/
private lemma outer_cycle_steps_left {G : Multigraph n m}
    (vs₁ vs₂' : List (Fin n)) (es1p es2p' : List (Fin m)) (e₁ e₂ : Fin m)
    (i0 i1 j0 j1 : ℕ)
    (hvs1_len : vs₁.length = es1p.length + 1)
    (hvs2'_len : vs₂'.length = es2p'.length + 1)
    (hi01 : i0 < i1) (hi1 : i1 < vs₁.length)
    (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length)
    (hq_eq : j1 - j0 = i1 - i0)
    (hstep1p : ∀ i (hi : i < es1p.length),
      G.joins (es1p.get ⟨i, hi⟩) (vs₁.get ⟨i, by omega⟩) (vs₁.get ⟨i + 1, by omega⟩))
    (hcl1 : G.joins e₁ (vs₁.get ⟨es1p.length, by omega⟩) (vs₁.get ⟨0, by omega⟩))
    (hvs2'_j1 : vs₂'.get ⟨j1, by omega⟩ = vs₁.get ⟨i1, by omega⟩)
    (k : ℕ) (hk : k < (outerE1 es1p e₁ i0 i1).length) :
    G.joins ((outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, by rw [List.length_append]; omega⟩)
      ((outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by
        rw [List.length_append, outerA1_len vs₁ i0 i1 hi01 hi1, outerA2_len vs₂' j0 j1 hj01 hj1]
        have := outerE1_len es1p e₁ i0 i1 hi01 (by omega); omega⟩)
      ((outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨(k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length,
        Nat.mod_lt _ (by
          rw [List.length_append, outerA1_len vs₁ i0 i1 hi01 hi1, outerA2_len vs₂' j0 j1 hj01 hj1]; omega)⟩) := by
  have hA1 := outerA1_len vs₁ i0 i1 hi01 hi1
  have hE1 := outerE1_len es1p e₁ i0 i1 hi01 (by omega)
  have hA2 := outerA2_len vs₂' j0 j1 hj01 hj1
  have hVL : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = (outerA1 vs₁ i0 i1).length + (outerA2 vs₂' j0 j1).length :=
    List.length_append
  have hlen_t1 : ((es1p.take i0).reverse).length = i0 := by simp [Nat.min_eq_left (by omega : i0 ≤ es1p.length)]
  have hmod : (k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = k + 1 := Nat.mod_eq_of_lt (by omega)
  have hmod_fin : (⟨(k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length,
      Nat.mod_lt _ (by omega)⟩ : Fin (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length) = ⟨k + 1, by omega⟩ :=
    Fin.ext hmod
  rw [hmod_fin]
  by_cases hc1 : k < i0
  · have he_k : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, by rw [List.length_append]; omega⟩ =
        es1p.get ⟨i0 - 1 - k, by omega⟩ := by
      rw [list_get_append_left hk]; unfold outerE1
      rw [list_get_append_left (by rw [List.length_append, hlen_t1, List.length_singleton]; omega),
          list_get_append_left (by omega : k < ((es1p.take i0).reverse).length),
          list_get_reverse, list_get_take]
      congr 1; exact Fin.ext (by dsimp only; simp only [List.length_take, Nat.min_eq_left (by omega : i0 ≤ es1p.length)])
    rw [he_k, outerV_b1 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 k (by omega),
        outerV_b1 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega)]
    have hj := hstep1p (i0 - 1 - k) (by omega)
    have hidx1 : (⟨i0 - 1 - k, by omega⟩ : Fin vs₁.length) = ⟨i0 - (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨i0 - 1 - k + 1, by omega⟩ : Fin vs₁.length) = ⟨i0 - k, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2] at hj; exact joins_symm.mp hj
  · by_cases hc2 : k = i0
    · have he_k : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, by rw [List.length_append]; omega⟩ = e₁ := by
        rw [list_get_append_left hk]; unfold outerE1
        rw [list_get_append_left (by rw [List.length_append, hlen_t1, List.length_singleton]; omega),
            list_get_append_right (by omega : ((es1p.take i0).reverse).length ≤ k)]
        simp
      have hv_k : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by omega⟩ = vs₁.get ⟨0, by omega⟩ := by
        rw [outerV_b1 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 k (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [he_k, hv_k]
      by_cases hlast1 : i1 + 1 = vs₁.length
      · have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k + 1, by omega⟩ = vs₁.get ⟨es1p.length, by omega⟩ := by
          rw [outerV_b3 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
          have h0 : (⟨j1 + (k + 1 - (outerA1 vs₁ i0 i1).length), by omega⟩ : Fin vs₂'.length) = ⟨j1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h0, hvs2'_j1]; congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hv_k1]; exact joins_symm.mp hcl1
      · have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k + 1, by omega⟩ = vs₁.get ⟨es1p.length, by omega⟩ := by
          rw [outerV_b2 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hv_k1]; exact joins_symm.mp hcl1
    · have he_k : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, by rw [List.length_append]; omega⟩ =
          es1p.get ⟨es1p.length - 1 - (k - (i0 + 1)), by omega⟩ := by
        have hk' : k < es1p.length + 1 - (i1 - i0) := by omega
        rw [list_get_append_left hk]; unfold outerE1 at hk ⊢
        rw [list_get_append_right (by rw [List.length_append, hlen_t1, List.length_singleton]; omega),
            list_get_reverse, list_get_drop]
        congr 1; exact Fin.ext (by dsimp only; simp only [List.length_append, hlen_t1, List.length_singleton, List.length_drop]; omega)
      have hv_k : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by omega⟩ =
          vs₁.get ⟨es1p.length - (k - (i0 + 1)), by omega⟩ := by
        rw [outerV_b2 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 k (by omega) (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k + 1, by omega⟩ =
          vs₁.get ⟨es1p.length - 1 - (k - (i0 + 1)), by omega⟩ := by
        by_cases hlast_seg : k + 1 = (outerA1 vs₁ i0 i1).length
        · rw [outerV_b3 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
          have h0 : (⟨j1 + (k + 1 - (outerA1 vs₁ i0 i1).length), by omega⟩ : Fin vs₂'.length) = ⟨j1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h0, hvs2'_j1]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [outerV_b2 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
      rw [he_k, hv_k, hv_k1]
      have hj := hstep1p (es1p.length - 1 - (k - (i0 + 1))) (by omega)
      have hidx2 : (⟨es1p.length - 1 - (k - (i0 + 1)) + 1, by omega⟩ : Fin vs₁.length) =
          ⟨es1p.length - (k - (i0 + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx2] at hj; exact joins_symm.mp hj

/-- Helper (second half `(outerE1 ...).length ≤ k`) for `outer_even_cycle_from_shared_subpath`. -/
private lemma outer_cycle_steps_right {G : Multigraph n m}
    (vs₁ vs₂' : List (Fin n)) (es1p es2p' : List (Fin m)) (e₁ e₂ : Fin m)
    (i0 i1 j0 j1 : ℕ)
    (hvs1_len : vs₁.length = es1p.length + 1)
    (hvs2'_len : vs₂'.length = es2p'.length + 1)
    (hi01 : i0 < i1) (hi1 : i1 < vs₁.length)
    (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length)
    (hq_eq : j1 - j0 = i1 - i0)
    (hstep2p' : ∀ i (hi : i < es2p'.length),
      G.joins (es2p'.get ⟨i, hi⟩) (vs₂'.get ⟨i, by omega⟩) (vs₂'.get ⟨i + 1, by omega⟩))
    (hclose2' : G.joins e₂ (vs₂'.get ⟨es2p'.length, by omega⟩) (vs₂'.get ⟨0, by omega⟩))
    (hvs2'_j0 : vs₂'.get ⟨j0, by omega⟩ = vs₁.get ⟨i0, by omega⟩)
    (k : ℕ) (hk_ge : (outerE1 es1p e₁ i0 i1).length ≤ k)
    (hk_lt : k < (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).length) :
    G.joins ((outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, hk_lt⟩)
      ((outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by
        rw [List.length_append, outerA1_len vs₁ i0 i1 hi01 hi1, outerA2_len vs₂' j0 j1 hj01 hj1]
        rw [List.length_append, outerE1_len es1p e₁ i0 i1 hi01 (by omega),
            outerE2_len es2p' e₂ j0 j1 hj01 (by omega)] at hk_lt; omega⟩)
      ((outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨(k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length,
        Nat.mod_lt _ (by
          rw [List.length_append, outerA1_len vs₁ i0 i1 hi01 hi1, outerA2_len vs₂' j0 j1 hj01 hj1]; omega)⟩) := by
  have hA1 := outerA1_len vs₁ i0 i1 hi01 hi1
  have hE1 := outerE1_len es1p e₁ i0 i1 hi01 (by omega)
  have hA2 := outerA2_len vs₂' j0 j1 hj01 hj1
  have hE2 := outerE2_len es2p' e₂ j0 j1 hj01 (by omega)
  have hVL : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = (outerA1 vs₁ i0 i1).length + (outerA2 vs₂' j0 j1).length :=
    List.length_append
  have hEL : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).length = (outerE1 es1p e₁ i0 i1).length + (outerE2 es2p' e₂ j0 j1).length :=
    List.length_append
  have hlen_d2 : (es2p'.drop j1).length = es2p'.length - j1 := by simp
  by_cases hc4 : k < (outerE1 es1p e₁ i0 i1).length + (es2p'.length - j1)
  · have he_k : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, hk_lt⟩ =
        es2p'.get ⟨j1 + (k - (outerE1 es1p e₁ i0 i1).length), by omega⟩ := by
      rw [list_get_append_right hk_ge]; unfold outerE2
      rw [list_get_append_left (by rw [List.length_append, hlen_d2, List.length_singleton]; omega),
          list_get_append_left (by omega : k - (outerE1 es1p e₁ i0 i1).length < (es2p'.drop j1).length),
          list_get_drop]
    have hmod : (k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = k + 1 := Nat.mod_eq_of_lt (by omega)
    have hv_k : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by omega⟩ =
        vs₂'.get ⟨j1 + (k - (outerE1 es1p e₁ i0 i1).length), by omega⟩ := by
      rw [outerV_b3 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 k (by omega) (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨(k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length, Nat.mod_lt _ (by omega)⟩ =
        vs₂'.get ⟨j1 + (k - (outerE1 es1p e₁ i0 i1).length) + 1, by omega⟩ := by
      rw [show (⟨(k + 1) % _, _⟩ : Fin _) = ⟨k + 1, by omega⟩ from Fin.ext hmod,
          outerV_b3 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [he_k, hv_k, hv_k1]
    exact hstep2p' (j1 + (k - (outerE1 es1p e₁ i0 i1).length)) (by omega)
  · by_cases hc5 : k = (outerE1 es1p e₁ i0 i1).length + (es2p'.length - j1)
    · have he_k : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, hk_lt⟩ = e₂ := by
        rw [list_get_append_right hk_ge]; unfold outerE2
        rw [list_get_append_left (by rw [List.length_append, hlen_d2, List.length_singleton]; omega),
            list_get_append_right (by omega : (es2p'.drop j1).length ≤ k - (outerE1 es1p e₁ i0 i1).length)]
        simp
      have hv_k : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by omega⟩ = vs₂'.get ⟨es2p'.length, by omega⟩ := by
        rw [outerV_b3 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 k (by omega) (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [he_k, hv_k]
      by_cases hj0_zero : j0 = 0
      · have hwrap : (k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = 0 := by
          rw [show k + 1 = (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length by omega]; exact Nat.mod_self _
        have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨(k + 1) % _, Nat.mod_lt _ (by omega)⟩ =
            vs₂'.get ⟨0, by omega⟩ := by
          rw [show (⟨(k + 1) % _, _⟩ : Fin _) = ⟨0, by omega⟩ from Fin.ext hwrap,
              outerV_b1 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 0 (by omega),
              show (⟨i0 - 0, by omega⟩ : Fin vs₁.length) = ⟨i0, by omega⟩ from Fin.ext (by dsimp only; omega),
              ← hvs2'_j0]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hv_k1]; exact hclose2'
      · have hmod : (k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨(k + 1) % _, Nat.mod_lt _ (by omega)⟩ =
            vs₂'.get ⟨0, by omega⟩ := by
          rw [show (⟨(k + 1) % _, _⟩ : Fin _) = ⟨k + 1, by omega⟩ from Fin.ext hmod,
              outerV_b4 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hv_k1]; exact hclose2'
    · have he_k : (outerE1 es1p e₁ i0 i1 ++ outerE2 es2p' e₂ j0 j1).get ⟨k, hk_lt⟩ =
          es2p'.get ⟨k - ((outerE1 es1p e₁ i0 i1).length + (es2p'.length - j1) + 1), by omega⟩ := by
        rw [list_get_append_right hk_ge]; unfold outerE2
        rw [list_get_append_right (by rw [List.length_append, hlen_d2, List.length_singleton]; omega),
            list_get_take]
        congr 1; exact Fin.ext (by dsimp only; simp only [List.length_append, hlen_d2, List.length_singleton]; omega)
      have hv_k : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨k, by omega⟩ =
          vs₂'.get ⟨k - ((outerE1 es1p e₁ i0 i1).length + (es2p'.length - j1) + 1), by omega⟩ := by
        rw [outerV_b4 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 k (by omega) (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      have hv_k1 : (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).get ⟨(k + 1) % _, Nat.mod_lt _ (by omega)⟩ =
          vs₂'.get ⟨k - ((outerE1 es1p e₁ i0 i1).length + (es2p'.length - j1) + 1) + 1, by omega⟩ := by
        by_cases hwrap_last : k + 1 = (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length
        · have hwrap : (k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = 0 := by
            rw [hwrap_last]; exact Nat.mod_self _
          rw [show (⟨(k + 1) % _, _⟩ : Fin _) = ⟨0, by omega⟩ from Fin.ext hwrap,
              outerV_b1 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 0 (by omega),
              show (⟨i0 - 0, by omega⟩ : Fin vs₁.length) = ⟨i0, by omega⟩ from Fin.ext (by dsimp only; omega),
              ← hvs2'_j0]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hmod : (k + 1) % (outerA1 vs₁ i0 i1 ++ outerA2 vs₂' j0 j1).length = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [show (⟨(k + 1) % _, _⟩ : Fin _) = ⟨k + 1, by omega⟩ from Fin.ext hmod,
              outerV_b4 vs₁ vs₂' i0 i1 j0 j1 hi01 hi1 hj01 hj1 (k + 1) (by omega) (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
      rw [he_k, hv_k, hv_k1]
      exact hstep2p' (k - ((outerE1 es1p e₁ i0 i1).length + (es2p'.length - j1) + 1)) (by omega)

/-- Standalone outer even-cycle builder for `no_short_even_cycle_density` and Lemma 3:
glues the two outer arcs of two odd fundamental cycles sharing a maximal tree subpath
`i0..i1` / `j0..j1` of length `q = i1 - i0 = j1 - j0 ≥ 1` into a simple even cycle in `V`
of length `vs₁.length + vs₂'.length - 2 * q`. -/
lemma outer_even_cycle_from_shared_subpath {G : Multigraph n m}
    (V : Finset (Fin n)) (hsimp : IsSimpleTriangleFreeOn G V)
    (vs₁ vs₂' : List (Fin n)) (es1p es2p' : List (Fin m)) (e₁ e₂ : Fin m)
    (i0 i1 j0 j1 : ℕ)
    (hvs1_len : vs₁.length = es1p.length + 1)
    (hvs2'_len : vs₂'.length = es2p'.length + 1)
    (hi01 : i0 < i1) (hi1 : i1 < vs₁.length)
    (hj01 : j0 < j1) (hj1 : j1 < vs₂'.length)
    (hq_eq : j1 - j0 = i1 - i0)
    (hvs1_nd : vs₁.Nodup) (hvs2'_nd : vs₂'.Nodup)
    (hes1p_nd : es1p.Nodup) (hes2'_nd : es2p'.Nodup)
    (he1_ne_e2 : e₁ ≠ e₂)
    (he1_not1p : e₁ ∉ es1p) (he1_not2p : e₁ ∉ es2p') (he2_not2p : e₂ ∉ es2p')
    (hvs1_inV : ∀ w ∈ vs₁, w ∈ V) (hvs2'_inV : ∀ w ∈ vs₂', w ∈ V)
    (hinter_bounds : ∀ (k : Fin vs₁.length), vs₁.get k ∈ vs₂' → i0 ≤ k.val ∧ k.val ≤ i1)
    (hodd1 : Odd vs₁.length) (hodd2 : Odd vs₂'.length)
    (hstep1p : ∀ i (hi : i < es1p.length),
      G.joins (es1p.get ⟨i, hi⟩) (vs₁.get ⟨i, by omega⟩) (vs₁.get ⟨i + 1, by omega⟩))
    (hstep2p' : ∀ i (hi : i < es2p'.length),
      G.joins (es2p'.get ⟨i, hi⟩) (vs₂'.get ⟨i, by omega⟩) (vs₂'.get ⟨i + 1, by omega⟩))
    (hcl1 : G.joins e₁ (vs₁.get ⟨es1p.length, by omega⟩) (vs₁.get ⟨0, by omega⟩))
    (hclose2' : G.joins e₂ (vs₂'.get ⟨es2p'.length, by omega⟩) (vs₂'.get ⟨0, by omega⟩))
    (hvs2'_j0 : vs₂'.get ⟨j0, by omega⟩ = vs₁.get ⟨i0, by omega⟩)
    (hvs2'_j1 : vs₂'.get ⟨j1, by omega⟩ = vs₁.get ⟨i1, by omega⟩) :
    ∃ (vsNew : List (Fin n)) (esNew : List (Fin m)),
      G.IsSimpleEvenCycle vsNew esNew ∧
      (∀ w ∈ vsNew, w ∈ V) ∧
      esNew.length = vs₁.length + vs₂'.length - 2 * (i1 - i0) := by
  let q := i1 - i0
  let A1 : List (Fin n) := outerA1 vs₁ i0 i1
  let E1 : List (Fin m) := outerE1 es1p e₁ i0 i1
  let A2 : List (Fin n) := outerA2 vs₂' j0 j1
  let E2 : List (Fin m) := outerE2 es2p' e₂ j0 j1
  let vsNew := A1 ++ A2
  let esNew := E1 ++ E2
  have hA1_len : A1.length = vs₁.length - q := outerA1_len vs₁ i0 i1 hi01 hi1
  have hE1_len : E1.length = vs₁.length - q := by
    dsimp only [E1, q]; rw [outerE1_len es1p e₁ i0 i1 hi01 (by omega)]; omega
  have hA2_len : A2.length = vs₂'.length - q := by
    dsimp only [A2, q]; rw [outerA2_len vs₂' j0 j1 hj01 hj1]; omega
  have hE2_len : E2.length = vs₂'.length - q := by
    dsimp only [E2, q]; rw [outerE2_len es2p' e₂ j0 j1 hj01 (by omega)]; omega
  have hlen_new : vsNew.length = esNew.length := by simp [vsNew, esNew, hA1_len, hE1_len, hA2_len, hE2_len]
  have hlen_eq : esNew.length = vs₁.length + vs₂'.length - 2 * q := by
    simp only [esNew, List.length_append, hE1_len, hE2_len]; omega
  have hNew_even : Even esNew.length := by
    rcases hodd1 with ⟨k1, hk1⟩
    rcases hodd2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2 + 1 - q, ?_⟩
    have hq_le1 : q ≤ vs₁.length - 1 := by omega
    have hq_le2 : q ≤ vs₂'.length - 1 := by omega
    omega
  have hA1_disj_A2 : ∀ w ∈ A1, w ∉ A2 := by
    intro w hw1 hw2
    have hw_in1 : w ∈ vs₁ := by
      rcases List.mem_append.mp hw1 with h | h
      · exact List.mem_of_mem_take (List.mem_reverse.mp h)
      · exact List.mem_of_mem_drop (List.mem_reverse.mp h)
    have hw_in2 : w ∈ vs₂' := by
      rcases List.mem_append.mp hw2 with h | h
      · exact List.mem_of_mem_drop h
      · exact List.mem_of_mem_take h
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hw_in1
    have ⟨hk_ge, hk_le⟩ := hinter_bounds k (hk ▸ hw_in2)
    have hk_eq : k.val = i0 := by
      rcases List.mem_append.mp hw1 with h | h
      · obtain ⟨t, ht⟩ := List.mem_iff_get.mp (List.mem_reverse.mp h)
        have htk : vs₁.get ⟨t.val, by have := t.isLt; simp at this; omega⟩ = vs₁.get k := by
          rw [hk, ← ht]; simp
        have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hvs1_nd htk)
        dsimp only at heq
        have ht_lt : t.val < i0 + 1 := by have := t.isLt; simp at this; omega
        omega
      · obtain ⟨t, ht⟩ := List.mem_iff_get.mp (List.mem_reverse.mp h)
        have htk : vs₁.get ⟨i1 + 1 + t.val, by have := t.isLt; simp at this; omega⟩ = vs₁.get k := by
          rw [hk, ← ht]; simp
        have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hvs1_nd htk)
        dsimp only at heq; omega
    have hw_eq_j0 : w = vs₂'.get ⟨j0, by omega⟩ := by
      rw [hvs2'_j0, ← hk]; congr 1; exact Fin.ext hk_eq
    rcases List.mem_append.mp hw2 with h | h
    · obtain ⟨t, ht⟩ := List.mem_iff_get.mp h
      have htj : vs₂'.get ⟨j1 + t.val, by have := t.isLt; simp at this; omega⟩ = vs₂'.get ⟨j0, by omega⟩ := by
        rw [← hw_eq_j0, ← ht]; simp
      have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hvs2'_nd htj)
      dsimp only at heq; omega
    · obtain ⟨t, ht⟩ := List.mem_iff_get.mp h
      have htj : vs₂'.get ⟨t.val, by have := t.isLt; simp at this; omega⟩ = vs₂'.get ⟨j0, by omega⟩ := by
        rw [← hw_eq_j0, ← ht]; simp
      have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hvs2'_nd htj)
      dsimp only at heq
      have ht_lt : t.val < j0 := by have := t.isLt; simp at this; omega
      omega
  have hvsNew_nd : vsNew.Nodup := by
    have hA1_nd : A1.Nodup := by
      dsimp only [A1, outerA1]
      rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hvs1_nd.take, List.nodup_reverse.mpr hvs1_nd.drop, fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨t1, ht1⟩ := List.mem_iff_get.mp (List.mem_reverse.mp ha)
      obtain ⟨t2, ht2⟩ := List.mem_iff_get.mp (List.mem_reverse.mp hb)
      have h12 : vs₁.get ⟨t1.val, by have := t1.isLt; simp at this; omega⟩ =
          vs₁.get ⟨i1 + 1 + t2.val, by have := t2.isLt; simp at this; omega⟩ := by
        simpa [list_get_take, list_get_drop] using ht1.trans ht2.symm
      have hval := congrArg Fin.val (List.nodup_iff_injective_get.mp hvs1_nd h12)
      dsimp only at hval
      have ht1_lt : t1.val < i0 + 1 := by have := t1.isLt; simp at this; omega
      omega
    have hA2_nd : A2.Nodup := by
      dsimp only [A2, outerA2]
      rw [List.nodup_append]
      refine ⟨hvs2'_nd.drop, hvs2'_nd.take, fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨t1, ht1⟩ := List.mem_iff_get.mp ha
      obtain ⟨t2, ht2⟩ := List.mem_iff_get.mp hb
      have h12 : vs₂'.get ⟨j1 + t1.val, by have := t1.isLt; simp at this; omega⟩ =
          vs₂'.get ⟨t2.val, by have := t2.isLt; simp at this; omega⟩ := by
        simpa [list_get_take, list_get_drop] using ht1.trans ht2.symm
      have hval := congrArg Fin.val (List.nodup_iff_injective_get.mp hvs2'_nd h12)
      dsimp only at hval
      have ht2_lt : t2.val < j0 := by have := t2.isLt; simp at this; omega
      omega
    rw [List.nodup_append]
    exact ⟨hA1_nd, hA2_nd, fun a ha b hb heq => hA1_disj_A2 a ha (heq ▸ hb)⟩
  have hesNew_nd : esNew.Nodup := by
    have hE1_nd : E1.Nodup := by
      have htake_drop : ((es1p.take i0).reverse ++ (es1p.drop i1).reverse).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_reverse.mpr hes1p_nd.take, List.nodup_reverse.mpr hes1p_nd.drop, fun a ha b hb heq => ?_⟩
        subst heq
        obtain ⟨t1, ht1⟩ := List.mem_iff_get.mp (List.mem_reverse.mp ha)
        obtain ⟨t2, ht2⟩ := List.mem_iff_get.mp (List.mem_reverse.mp hb)
        have h12 : es1p.get ⟨t1.val, by have := t1.isLt; simp at this; omega⟩ =
            es1p.get ⟨i1 + t2.val, by have := t2.isLt; simp at this; omega⟩ := by
          simpa [list_get_take, list_get_drop] using ht1.trans ht2.symm
        have hval := congrArg Fin.val (List.nodup_iff_injective_get.mp hes1p_nd h12)
        dsimp only at hval
        have ht1_lt : t1.val < i0 := by have := t1.isLt; simp at this; omega
        omega
      dsimp only [E1, outerE1]; rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_reverse.mpr hes1p_nd.take, List.nodup_singleton e₁, fun a ha b hb heq => ?_⟩,
        List.nodup_reverse.mpr hes1p_nd.drop, fun a ha b hb heq => ?_⟩
      · rw [List.mem_singleton.mp hb] at heq; subst heq
        exact he1_not1p (List.mem_of_mem_take (List.mem_reverse.mp ha))
      · rcases List.mem_append.mp ha with ha1 | ha2
        · rw [List.nodup_append] at htake_drop; exact htake_drop.2.2 a ha1 b hb heq
        · rw [List.mem_singleton.mp ha2] at heq; subst heq
          exact he1_not1p (List.mem_of_mem_drop (List.mem_reverse.mp hb))
    have hE2_nd : E2.Nodup := by
      have hdrop_take : ((es2p'.drop j1) ++ (es2p'.take j0)).Nodup := by
        rw [List.nodup_append]
        refine ⟨hes2'_nd.drop, hes2'_nd.take, fun a ha b hb heq => ?_⟩
        subst heq
        obtain ⟨t1, ht1⟩ := List.mem_iff_get.mp ha
        obtain ⟨t2, ht2⟩ := List.mem_iff_get.mp hb
        have h12 : es2p'.get ⟨j1 + t1.val, by have := t1.isLt; simp at this; omega⟩ =
            es2p'.get ⟨t2.val, by have := t2.isLt; simp at this; omega⟩ := by
          simpa [list_get_take, list_get_drop] using ht1.trans ht2.symm
        have hval := congrArg Fin.val (List.nodup_iff_injective_get.mp hes2'_nd h12)
        dsimp only at hval
        have ht2_lt : t2.val < j0 := by have := t2.isLt; simp at this; omega
        omega
      dsimp only [E2, outerE2]; rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hes2'_nd.drop, List.nodup_singleton e₂, fun a ha b hb heq => ?_⟩,
        hes2'_nd.take, fun a ha b hb heq => ?_⟩
      · rw [List.mem_singleton.mp hb] at heq; subst heq
        exact he2_not2p (List.mem_of_mem_drop ha)
      · rcases List.mem_append.mp ha with ha1 | ha2
        · rw [List.nodup_append] at hdrop_take; exact hdrop_take.2.2 a ha1 b hb heq
        · rw [List.mem_singleton.mp ha2] at heq; subst heq
          exact he2_not2p (List.mem_of_mem_take hb)
    have hE1_disj_E2 : ∀ f ∈ E1, f ∉ E2 := by
      intro f hf1 hf2
      have hf2_ends : ∀ w, G.incVertex f w → w ∈ vs₂' := by
        intro w hw
        rcases List.mem_append.mp hf2 with hf2a | hf2b
        · rcases List.mem_append.mp hf2a with hdrop | he2m
          · obtain ⟨t, ht⟩ := List.mem_iff_get.mp hdrop
            have hj := hstep2p' (j1 + t.val) (by have := t.isLt; simp at this; omega)
            have hfeq : es2p'.get ⟨j1 + t.val, by have := t.isLt; simp at this; omega⟩ = f := by
              rw [← ht]; simp
            rw [hfeq] at hj
            rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hw with h | h <;>
              first | (rw [← h, hu]; exact List.get_mem _ _) | (rw [← h, hv]; exact List.get_mem _ _)
          · rw [List.mem_singleton.mp he2m] at hw
            rcases hclose2' with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hw with h | h <;>
              first | (rw [← h, hu]; exact List.get_mem _ _) | (rw [← h, hv]; exact List.get_mem _ _)
        · obtain ⟨t, ht⟩ := List.mem_iff_get.mp hf2b
          have hj := hstep2p' t.val (by have := t.isLt; simp at this; omega)
          have hfeq : es2p'.get ⟨t.val, by have := t.isLt; simp at this; omega⟩ = f := by
            rw [← ht]; simp
          rw [hfeq] at hj
          rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hw with h | h <;>
            first | (rw [← h, hu]; exact List.get_mem _ _) | (rw [← h, hv]; exact List.get_mem _ _)
      rcases List.mem_append.mp hf1 with hf1a | hf1b
      · rcases List.mem_append.mp hf1a with htake | he1m
        · obtain ⟨t, ht⟩ := List.mem_iff_get.mp (List.mem_reverse.mp htake)
          have ht_lt : t.val < i0 := by have := t.isLt; simp at this; omega
          have hj := hstep1p t.val (by omega)
          have hfeq : es1p.get ⟨t.val, by omega⟩ = f := by rw [← ht]; simp
          rw [hfeq] at hj
          have hmem2 : vs₁.get ⟨t.val, by omega⟩ ∈ vs₂' := hf2_ends _ (joins_iff_inc_other.mp hj).1
          have hge := (hinter_bounds ⟨t.val, by omega⟩ hmem2).1
          dsimp only at hge; omega
        · rw [List.mem_singleton.mp he1m] at hf2
          rcases List.mem_append.mp hf2 with hf2a | hf2b
          · rcases List.mem_append.mp hf2a with h1 | h2
            · exact he1_not2p (List.mem_of_mem_drop h1)
            · exact he1_ne_e2 (List.mem_singleton.mp h2)
          · exact he1_not2p (List.mem_of_mem_take hf2b)
      · obtain ⟨t, ht⟩ := List.mem_iff_get.mp (List.mem_reverse.mp hf1b)
        have hj := hstep1p (i1 + t.val) (by have := t.isLt; simp at this; omega)
        have hfeq : es1p.get ⟨i1 + t.val, by have := t.isLt; simp at this; omega⟩ = f := by rw [← ht]; simp
        rw [hfeq] at hj
        have hmem2 : vs₁.get ⟨i1 + t.val + 1, by have := t.isLt; simp at this; omega⟩ ∈ vs₂' :=
          hf2_ends _ (joins_iff_inc_other.mp (joins_symm.mp hj)).1
        have hle := (hinter_bounds ⟨i1 + t.val + 1, by have := t.isLt; simp at this; omega⟩ hmem2).2
        dsimp only at hle; omega
    rw [List.nodup_append]
    exact ⟨hE1_nd, hE2_nd, fun a ha b hb heq => hE1_disj_E2 a ha (heq ▸ hb)⟩
  have hstepNew : ∀ (k : ℕ) (hk : k < esNew.length),
      G.joins (esNew.get ⟨k, hk⟩) (vsNew.get ⟨k, by omega⟩)
        (vsNew.get ⟨(k + 1) % vsNew.length, Nat.mod_lt _ (by omega)⟩) := by
    intro k hk
    by_cases hkl : k < E1.length
    · exact outer_cycle_steps_left vs₁ vs₂' es1p es2p' e₁ e₂ i0 i1 j0 j1
        hvs1_len hvs2'_len hi01 hi1 hj01 hj1 hq_eq hstep1p hcl1 hvs2'_j1 k hkl
    · exact outer_cycle_steps_right vs₁ vs₂' es1p es2p' e₁ e₂ i0 i1 j0 j1
        hvs1_len hvs2'_len hi01 hi1 hj01 hj1 hq_eq hstep2p' hclose2' hvs2'_j0 k (Nat.le_of_not_lt hkl) hk
  have hvsNew_inV : ∀ w ∈ vsNew, w ∈ V := fun w hw => by
    rcases List.mem_append.mp hw with ha | hb
    · rcases List.mem_append.mp ha with h | h
      · exact hvs1_inV w (List.mem_of_mem_take (List.mem_reverse.mp h))
      · exact hvs1_inV w (List.mem_of_mem_drop (List.mem_reverse.mp h))
    · rcases List.mem_append.mp hb with h | h
      · exact hvs2'_inV w (List.mem_of_mem_drop h)
      · exact hvs2'_inV w (List.mem_of_mem_take h)
  have hNew_ge3 : 3 ≤ esNew.length := by
    have hge2 : 2 ≤ esNew.length := by
      have h1 : 1 ≤ E1.length := by rw [hE1_len]; omega
      have h2 : 1 ≤ E2.length := by rw [hE2_len]; omega
      simp only [esNew, List.length_append]; omega
    by_contra hlt3
    have hlen2 : esNew.length = 2 := by omega
    have hvs2_l : vsNew.length = 2 := by omega
    have hj0 := hstepNew 0 (by omega)
    have hj1 := hstepNew 1 (by omega)
    have hmod0 : (0 + 1) % vsNew.length = 1 := by rw [hvs2_l]
    have hmod1 : (1 + 1) % vsNew.length = 0 := by rw [hvs2_l]
    have hmk_inV : ∀ idx (hidx : idx < esNew.length), esNew.get ⟨idx, hidx⟩ ∈ G.internalEdges V := by
      intro idx hidx
      have hj := hstepNew idx hidx
      have h1 := hvsNew_inV _ (List.get_mem vsNew ⟨idx, by omega⟩)
      have h2 := hvsNew_inV _ (List.get_mem vsNew ⟨(idx + 1) % vsNew.length, Nat.mod_lt _ (by omega)⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> [exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩; exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩]
    have hj0' : G.joins (esNew.get ⟨0, by omega⟩) (vsNew.get ⟨0, by omega⟩) (vsNew.get ⟨1, by omega⟩) := by
      simpa only [hmod0] using hj0
    have hj1' : G.joins (esNew.get ⟨1, by omega⟩) (vsNew.get ⟨0, by omega⟩) (vsNew.get ⟨1, by omega⟩) :=
      joins_symm.mp (by simpa only [hmod1] using hj1)
    have hsame : esNew.get ⟨0, by omega⟩ = esNew.get ⟨1, by omega⟩ := by
      refine hsimp.1 _ (hmk_inV 0 (by omega)) _ (hmk_inV 1 (by omega)) ?_
      rcases hj0' with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hj1' with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact Or.inl ⟨hu1.trans hu2.symm, hv1.trans hv2.symm⟩
      · exact Or.inr ⟨hu1.trans hv2.symm, hv1.trans hu2.symm⟩
      · exact Or.inr ⟨hu1.trans hv2.symm, hv1.trans hu2.symm⟩
      · exact Or.inl ⟨hu1.trans hu2.symm, hv1.trans hv2.symm⟩
    have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hesNew_nd hsame)
    dsimp only at hinj; omega
  have hNew_ge4 : 4 ≤ vsNew.length := by rcases hNew_even with ⟨k, hk⟩; omega
  exact ⟨vsNew, esNew,
    ⟨⟨by omega, hlen_new.symm, hvsNew_nd, hesNew_nd, fun k _ hk => hstepNew k hk⟩,
     hNew_ge4, by rwa [hlen_new]⟩,
    hvsNew_inV, hlen_eq⟩

/-- Section 2.1: **Density Without Short Even Cycles** (`4 * |E(V)| ≤ 5 * |V|`)!
Every simple, triangle-free, subcubic induced subgraph `G[V]` of order `|V| ≤ 2^h` (`h ≥ 1`)
with NO simple even cycle of length `≤ 256 * h` satisfies `4 * |E(V)| ≤ 5 * |V|`! -/
theorem no_short_even_cycle_density {G : Multigraph n m} (h : ℕ) (hh : 1 ≤ h) :
    ∀ (s : ℕ) (V : Finset (Fin n)),
      V.card ≤ s → V.card ≤ 2 ^ h →
      (∀ v ∈ V, (G.incEdges v ∩ G.internalEdges V).card ≤ 3) →
      IsSimpleTriangleFreeOn G V →
      HasNoShortEvenCycleOn G V (256 * h) →
      4 * (G.internalEdges V).card ≤ 5 * V.card := by
  intro s
  induction s with
  | zero =>
      intro V hVs _ _ _ _
      have hV0 : V = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hVs)
      subst hV0
      have hemp : G.internalEdges ∅ = ∅ := by ext e; simp [Multigraph.internalEdges]
      simp [hemp]
  | succ s ih =>
      intro V hVs hVpow hsub3 hsimp hnoEven
      by_cases hV0 : V = ∅
      · subst hV0
        have hemp : G.internalEdges ∅ = ∅ := by ext e; simp [Multigraph.internalEdges]
        simp [hemp]
      · obtain ⟨x, hxV⟩ := Finset.nonempty_iff_ne_empty.mpr hV0
        obtain ⟨r, hr_le, hBV, hxB, hbd_le⟩ := low_boundary_ball_exists hsub3 h hh hVpow x hxV
        let B := G.bfsBall ∅ V r {x}
        obtain ⟨T⟩ := bfsTree_exists G V r x hxV
        let nonTree := G.internalEdges B \ T.edges
        -- For every nontree edge `e ∈ nonTree`, obtain its fundamental cycle `(vs_e, es_e)`.
        have hfund : ∀ e ∈ nonTree, ∃ (vs : List (Fin n)) (es : List (Fin m)),
            G.IsSimpleCycle vs es ∧
            3 ≤ es.length ∧
            (∀ v ∈ vs, v ∈ B) ∧
            es.length ≤ 2 * r + 1 ∧
            e ∈ es ∧
            (∀ f ∈ es, f = e ∨ f ∈ T.edges) ∧
            es.getLast? = some e := by
          intro e he
          obtain ⟨vs, es, hcyc, hge3, hvB, hlen, hemem, hsubT, pu, pv, eu, ev, _, hes_eq, _, _, _, _⟩ :=
            T.fundamentalCycle_exists hsimp hBV e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
          refine ⟨vs, es, hcyc, hge3, hvB, hlen, hemem, hsubT, ?_⟩
          rw [hes_eq]; simp
        choose vsF esF hF_cyc hF_ge3 hF_inB hF_len hF_mem hF_subT hF_last using hfund
        have hF_last_get : ∀ (e : Fin m) (he : e ∈ nonTree),
            (esF e he).get ⟨(esF e he).length - 1, by have := hF_ge3 e he; omega⟩ = e := by
          intro e he
          have hgl := hF_last e he
          have hpos : 0 < (esF e he).length := by have := hF_ge3 e he; omega
          rw [List.getLast?_eq_getElem?] at hgl
          rw [List.getElem?_eq_getElem (by omega)] at hgl
          exact Option.some.inj hgl
        -- Every fundamental cycle has ODD length `≥ 5`!
        have hF_odd_ge5 : ∀ (e : Fin m) (he : e ∈ nonTree),
            Odd (esF e he).length ∧ 5 ≤ (esF e he).length := by
          intro e he
          have hcyc := hF_cyc e he
          have hlen := hF_len e he
          have hge3 := hF_ge3 e he
          have hvl_eq : (vsF e he).length = (esF e he).length := hcyc.2.1.symm
          have hnot_even : ¬ Even (esF e he).length := by
            intro hev
            have hge4 : 4 ≤ (vsF e he).length := by
              rcases hev with ⟨k, hk⟩; omega
            have hgt := hnoEven (vsF e he) (esF e he) (fun v hv => hBV (hF_inB e he v hv))
              ⟨hcyc, hge4, by rwa [hvl_eq]⟩
            omega
          have hodd : Odd (esF e he).length := Nat.not_even_iff_odd.mp hnot_even
          have hne3 : (esF e he).length ≠ 3 := by
            intro h3
            have hvl : (vsF e he).length = 3 := by omega
            let a := (vsF e he).get ⟨0, by omega⟩
            let b := (vsF e he).get ⟨1, by omega⟩
            let c := (vsF e he).get ⟨2, by omega⟩
            have hab : a ≠ b := fun h => by
              have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 h); dsimp only at this; omega
            have hbc : b ≠ c := fun h => by
              have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 h); dsimp only at this; omega
            have hac : a ≠ c := fun h => by
              have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 h); dsimp only at this; omega
            have hj0 := hcyc.2.2.2.2 0 (by omega) (by omega)
            have hj1 := hcyc.2.2.2.2 1 (by omega) (by omega)
            have hj2 := hcyc.2.2.2.2 2 (by omega) (by omega)
            have hinV : ∀ (k : ℕ) (hk : k < (esF e he).length), (esF e he).get ⟨k, hk⟩ ∈ G.internalEdges V := by
              intro k hk
              have hjk := hcyc.2.2.2.2 k (by omega) hk
              have h1 := hBV (hF_inB e he _ (List.get_mem (vsF e he) ⟨k, by omega⟩))
              have h2 := hBV (hF_inB e he _ (List.get_mem (vsF e he) ⟨(k + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩))
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hjk with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩
              · exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩
            have hmod0 : (0 + 1) % (vsF e he).length = 1 := by rw [hvl]
            have hmod1 : (1 + 1) % (vsF e he).length = 2 := by rw [hvl]
            have hmod2 : (2 + 1) % (vsF e he).length = 0 := by rw [hvl]
            have hj0' : G.joins ((esF e he).get ⟨0, by omega⟩) a b := by
              have h := hj0
              rw [show (⟨(0 + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ : Fin (vsF e he).length) = ⟨1, by omega⟩ from Fin.ext hmod0] at h
              exact h
            have hj1' : G.joins ((esF e he).get ⟨1, by omega⟩) b c := by
              have h := hj1
              rw [show (⟨(1 + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ : Fin (vsF e he).length) = ⟨2, by omega⟩ from Fin.ext hmod1] at h
              exact h
            have hj2' : G.joins ((esF e he).get ⟨2, by omega⟩) c a := by
              have h := hj2
              rw [show (⟨(2 + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ : Fin (vsF e he).length) = ⟨0, by omega⟩ from Fin.ext hmod2] at h
              exact h
            exact hsimp.2 _ (hinV 0 (by omega)) _ (hinV 1 (by omega)) _ (hinV 2 (by omega))
              a b c hab hbc hac hj0' hj1' hj2'
          rcases hodd with ⟨k, hk⟩
          exact ⟨⟨k, hk⟩, by omega⟩
        -- Key step: DISTINCT nontree edges `e₁ ≠ e₂` have VERTEX-DISJOINT fundamental cycles!
        have hF_disj : ∀ (e₁ : Fin m) (he₁ : e₁ ∈ nonTree) (e₂ : Fin m) (he₂ : e₂ ∈ nonTree),
            e₁ ≠ e₂ → Disjoint (vsF e₁ he₁).toFinset (vsF e₂ he₂).toFinset := by
          intro e₁ he₁ e₂ he₂ hne
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rw [List.mem_toFinset] at hz1 hz2
          -- Since `z` lies on both simple cycles, `z` has 2 incident edges in `esF e₁` and 2 in `esF e₂`,
          -- all inside `G.incEdges z ∩ G.internalEdges V` (size `≤ 3`), so `esF e₁` and `esF e₂` share a TREE edge `f`!
          have hinc2 : ∀ (e : Fin m) (he : e ∈ nonTree) (w : Fin n), w ∈ vsF e he →
              2 ≤ ((esF e he).toFinset ∩ (G.incEdges w ∩ G.internalEdges V)).card := by
            intro e he w hw
            have hcyc := hF_cyc e he
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hw
            let L := (esF e he).length
            have hL3 : 3 ≤ L := hF_ge3 e he
            have hvl : (vsF e he).length = L := hcyc.2.1.symm
            let p_idx : ℕ := (idx.val + L - 1) % L
            have hp_lt : p_idx < L := Nat.mod_lt _ (by omega)
            have hi_lt : idx.val < L := by rw [← hvl]; exact idx.isLt
            let f1 := (esF e he).get ⟨idx.val, hi_lt⟩
            let f2 := (esF e he).get ⟨p_idx, hp_lt⟩
            have hp_val : p_idx = if idx.val = 0 then L - 1 else idx.val - 1 := by
              dsimp only [p_idx]
              split_ifs with h0
              · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
              · rw [show idx.val + L - 1 = (idx.val - 1) + L by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
            have hf12 : f1 ≠ f2 := fun heq => by
              have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.2.1 heq)
              dsimp only at hinj
              split_ifs at hp_val <;> omega
            have hmem_pair : ∀ f ∈ ({f1, f2} : Finset (Fin m)),
                f ∈ (esF e he).toFinset ∩ (G.incEdges w ∩ G.internalEdges V) := by
              intro f hf
              have hcheck : ∀ (k : ℕ) (hk : k < L), G.incVertex ((esF e he).get ⟨k, hk⟩) w →
                  (esF e he).get ⟨k, hk⟩ ∈ (esF e he).toFinset ∩ (G.incEdges w ∩ G.internalEdges V) := by
                intro k hk hinc
                refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _),
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, ?_⟩⟩
                have hjk := hcyc.2.2.2.2 k (by omega) hk
                have h1 := hBV (hF_inB e he _ (List.get_mem (vsF e he) ⟨k, by omega⟩))
                have h2 := hBV (hF_inB e he _ (List.get_mem (vsF e he) ⟨(k + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩))
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hjk with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> [exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩; exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩]
              rcases Finset.mem_insert.mp hf with rfl | hf2
              · refine hcheck idx.val hi_lt ?_
                have hj := hcyc.2.2.2.2 idx.val (by omega) hi_lt
                rw [hidx] at hj
                exact (joins_iff_inc_other.mp hj).1
              · rw [Finset.mem_singleton.mp hf2]
                refine hcheck p_idx hp_lt ?_
                have hj := hcyc.2.2.2.2 p_idx (by omega) hp_lt
                have hmod : (p_idx + 1) % (vsF e he).length = idx.val := by
                  have h' : (p_idx + 1) % L = idx.val := by
                    rw [hp_val]; split_ifs with h0
                    · rw [show L - 1 + 1 = L by omega, Nat.mod_self, h0]
                    · rw [show idx.val - 1 + 1 = idx.val by omega]; exact Nat.mod_eq_of_lt hi_lt
                  rwa [← hvl] at h'
                have hget : (vsF e he).get ⟨(p_idx + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ = w := by
                  rw [← hidx]; congr 1; exact Fin.ext hmod
                rw [hget] at hj
                exact (joins_iff_inc_other.mp (joins_symm.mp hj)).1
            have hsub : ({f1, f2} : Finset (Fin m)) ⊆ (esF e he).toFinset ∩ (G.incEdges w ∩ G.internalEdges V) :=
              hmem_pair
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hf12] at this
            exact this
          let S1 := (esF e₁ he₁).toFinset ∩ (G.incEdges z ∩ G.internalEdges V)
          let S2 := (esF e₂ he₂).toFinset ∩ (G.incEdges z ∩ G.internalEdges V)
          have hS12_sub : S1 ∪ S2 ⊆ G.incEdges z ∩ G.internalEdges V :=
            Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
          have hcard_u : (S1 ∪ S2).card ≤ 3 :=
            (Finset.card_le_card hS12_sub).trans (hsub3 z (hBV (hF_inB e₁ he₁ z hz1)))
          have hcard_inter : 0 < (S1 ∩ S2).card := by
            have h1 := hinc2 e₁ he₁ z hz1
            have h2 := hinc2 e₂ he₂ z hz2
            have hu := Finset.card_union_add_card_inter S1 S2
            dsimp only [S1, S2] at hcard_u hu ⊢
            omega
          obtain ⟨f_sh, hf_sh⟩ := Finset.card_pos.mp hcard_inter
          have hf1 : f_sh ∈ esF e₁ he₁ := List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hf_sh).1).1
          have hf2 : f_sh ∈ esF e₂ he₂ := List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hf_sh).2).1
          have hf_ne_e1 : f_sh ≠ e₁ := by
            intro heq; subst heq
            rcases hF_subT e₂ he₂ f_sh hf2 with h | h
            · exact hne h
            · exact (Finset.mem_sdiff.mp he₁).2 h
          have hf_ne_e2 : f_sh ≠ e₂ := by
            intro heq; subst heq
            rcases hF_subT e₁ he₁ f_sh hf1 with h | h
            · exact hne h.symm
            · exact (Finset.mem_sdiff.mp he₂).2 h
          -- Extract tree paths `P₁ = (vs₁, es1p)` and `P₂ = (vs₂, es2p)` by dropping the last edge `e₁`, `e₂`!
          let vs₁ := vsF e₁ he₁
          let es1p := (esF e₁ he₁).take ((esF e₁ he₁).length - 1)
          let vs₂ := vsF e₂ he₂
          let es2p := (esF e₂ he₂).take ((esF e₂ he₂).length - 1)
          have hcyc1 := hF_cyc e₁ he₁
          have hcyc2 := hF_cyc e₂ he₂
          have hvs1_len : vs₁.length = (esF e₁ he₁).length := hcyc1.2.1.symm
          have hvs2_len : vs₂.length = (esF e₂ he₂).length := hcyc2.2.1.symm
          have hvs1_len' : (vsF e₁ he₁).length = (esF e₁ he₁).length := hcyc1.2.1.symm
          have hvs2_len' : (vsF e₂ he₂).length = (esF e₂ he₂).length := hcyc2.2.1.symm
          have hL1 := (hF_odd_ge5 e₁ he₁).2
          have hL2 := (hF_odd_ge5 e₂ he₂).2
          have hes1_split : esF e₁ he₁ = es1p ++ [e₁] := by
            have h := List.take_append_drop ((esF e₁ he₁).length - 1) (esF e₁ he₁)
            have hdrop : (esF e₁ he₁).drop ((esF e₁ he₁).length - 1) = [e₁] := by
              have hlen_d : ((esF e₁ he₁).drop ((esF e₁ he₁).length - 1)).length = 1 := by simp; omega
              cases hd : (esF e₁ he₁).drop ((esF e₁ he₁).length - 1) with
              | nil => simp [hd] at hlen_d
              | cons a as =>
                cases as with
                | nil =>
                  have ha : a = (esF e₁ he₁).get ⟨(esF e₁ he₁).length - 1, by omega⟩ := by
                    have hget := congrArg (fun l => l[0]?) hd
                    simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at hget
                    rw [List.getElem?_eq_getElem (by omega)] at hget
                    exact (Option.some.inj hget).symm
                  rw [ha, hF_last_get e₁ he₁]
                | cons _ _ => simp [hd] at hlen_d
            rw [hdrop] at h; exact h.symm
          have hes2_split : esF e₂ he₂ = es2p ++ [e₂] := by
            have h := List.take_append_drop ((esF e₂ he₂).length - 1) (esF e₂ he₂)
            have hdrop : (esF e₂ he₂).drop ((esF e₂ he₂).length - 1) = [e₂] := by
              have hlen_d : ((esF e₂ he₂).drop ((esF e₂ he₂).length - 1)).length = 1 := by simp; omega
              cases hd : (esF e₂ he₂).drop ((esF e₂ he₂).length - 1) with
              | nil => simp [hd] at hlen_d
              | cons a as =>
                cases as with
                | nil =>
                  have ha : a = (esF e₂ he₂).get ⟨(esF e₂ he₂).length - 1, by omega⟩ := by
                    have hget := congrArg (fun l => l[0]?) hd
                    simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at hget
                    rw [List.getElem?_eq_getElem (by omega)] at hget
                    exact (Option.some.inj hget).symm
                  rw [ha, hF_last_get e₂ he₂]
                | cons _ _ => simp [hd] at hlen_d
            rw [hdrop] at h; exact h.symm
          have h1p_len : es1p.length = (esF e₁ he₁).length - 1 := by simp [es1p]
          have h2p_len : es2p.length = (esF e₂ he₂).length - 1 := by simp [es2p]
          have h1p_T : ∀ f ∈ es1p, f ∈ T.edges := fun f hf => by
            have hf_all : f ∈ esF e₁ he₁ := by rw [hes1_split]; exact List.mem_append_left _ hf
            rcases hF_subT e₁ he₁ f hf_all with rfl | hT
            · have hnd := hcyc1.2.2.2.1; rw [hes1_split, List.nodup_append] at hnd
              exact absurd rfl (hnd.2.2 f hf f (List.mem_singleton_self f))
            · exact hT
          have h2p_T : ∀ f ∈ es2p, f ∈ T.edges := fun f hf => by
            have hf_all : f ∈ esF e₂ he₂ := by rw [hes2_split]; exact List.mem_append_left _ hf
            rcases hF_subT e₂ he₂ f hf_all with rfl | hT
            · have hnd := hcyc2.2.2.2.1; rw [hes2_split, List.nodup_append] at hnd
              exact absurd rfl (hnd.2.2 f hf f (List.mem_singleton_self f))
            · exact hT
          -- Shared edge `f_sh` belongs to BOTH `es1p` and `es2p`, so `vs₁` and `vs₂` share AT LEAST TWO vertices!
          have hf1p : f_sh ∈ es1p := by
            rw [hes1_split, List.mem_append, List.mem_singleton] at hf1
            exact hf1.resolve_right hf_ne_e1
          have hf2p : f_sh ∈ es2p := by
            rw [hes2_split, List.mem_append, List.mem_singleton] at hf2
            exact hf2.resolve_right hf_ne_e2
          -- Indices in `vs₁` that appear in `vs₂`:
          let idxSet : Finset (Fin vs₁.length) := Finset.univ.filter fun i => vs₁.get i ∈ vs₂
          have hidx_card2 : 2 ≤ idxSet.card := by
            obtain ⟨k1, hk1⟩ := List.mem_iff_get.mp hf1p
            have hk1_lt : k1.val < es1p.length := k1.isLt
            have hj := hcyc1.2.2.2.2 k1.val (by omega) (by omega)
            have he_eq : (esF e₁ he₁).get ⟨k1.val, by omega⟩ = f_sh := by
              rw [← hk1]; simp [es1p]
            have hmod : (k1.val + 1) % vs₁.length = k1.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [he_eq] at hj
            -- Both endpoints of `f_sh` are in `vs₂` since `f_sh ∈ es2p`!
            obtain ⟨k2, hk2⟩ := List.mem_iff_get.mp hf2p
            have hk2_lt : k2.val < es2p.length := k2.isLt
            have hj2 := hcyc2.2.2.2.2 k2.val (by omega) (by omega)
            have he2_eq : (esF e₂ he₂).get ⟨k2.val, by omega⟩ = f_sh := by
              rw [← hk2]; simp [es2p]
            rw [he2_eq] at hj2
            have hends_in2 : ∀ w, G.incVertex f_sh w → w ∈ vs₂ := by
              intro w hw
              rcases hj2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hw with h | h
              · rw [← h, hu]; exact List.get_mem _ _
              · rw [← h, hv]; exact List.get_mem _ _
              · rw [← h, hu]; exact List.get_mem _ _
              · rw [← h, hv]; exact List.get_mem _ _
            let iA : Fin vs₁.length := ⟨k1.val, by omega⟩
            let iB : Fin vs₁.length := ⟨k1.val + 1, by omega⟩
            have hiAB : iA ≠ iB := fun h => by have := congrArg Fin.val h; dsimp only [iA, iB] at this; omega
            have hA_in : iA ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hends_in2 _ (joins_iff_inc_other.mp hj).1⟩
            have hB_in : iB ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hends_in2 _ (by
                have hj' := joins_symm.mp hj
                have hget : vs₁.get ⟨(k1.val + 1) % vs₁.length, Nat.mod_lt _ (by omega)⟩ = vs₁.get iB := by
                  congr 1; exact Fin.ext hmod
                rw [hget] at hj'
                exact (joins_iff_inc_other.mp hj').1)⟩
            have hpair : ({iA, iB} : Finset (Fin vs₁.length)) ⊆ idxSet :=
              Finset.insert_subset_iff.mpr ⟨hA_in, Finset.singleton_subset_iff.mpr hB_in⟩
            have := Finset.card_le_card hpair
            rw [Finset.card_pair hiAB] at this
            exact this
          have hidx_ne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
          let iMin := idxSet.min' hidx_ne
          let iMax := idxSet.max' hidx_ne
          have hiMin_lt_Max : iMin.val < iMax.val := by
            have hle : iMin ≤ iMax := Finset.min'_le idxSet iMax (Finset.max'_mem idxSet hidx_ne)
            by_contra hge
            have heq : iMin = iMax := le_antisymm hle (Fin.le_iff_val_le_val.mpr (by omega))
            have hcard1 : idxSet.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
              have h1 := Finset.min'_le idxSet a ha
              have h2 := Finset.le_max' idxSet a ha
              have h3 := Finset.min'_le idxSet b hb
              have h4 := Finset.le_max' idxSet b hb
              have h2' : a ≤ iMin := heq ▸ h2
              have h4' : b ≤ iMin := heq ▸ h4
              exact (le_antisymm h2' h1).trans (le_antisymm h4' h3).symm
            omega
          let i0 := iMin.val
          let i1 := iMax.val
          -- Helper to extract the slice `(vs.drop a).take (b - a + 1)` and edges `(es.drop a).take (b - a)`
          -- along any tree path `P`.
          have hstep1p : ∀ i (hi : i < es1p.length),
              G.joins (es1p.get ⟨i, hi⟩) (vs₁.get ⟨i, by omega⟩)
                (vs₁.get ⟨i + 1, by omega⟩) := by
            intro i hi
            have hj := hcyc1.2.2.2.2 i (by omega) (by omega)
            have he_eq : (esF e₁ he₁).get ⟨i, by omega⟩ = es1p.get ⟨i, hi⟩ := by simp [es1p]
            have hmod : (i + 1) % (vsF e₁ he₁).length = i + 1 := Nat.mod_eq_of_lt (by omega)
            rw [he_eq] at hj
            simpa only [hmod] using hj
          have hstep2p : ∀ i (hi : i < es2p.length),
              G.joins (es2p.get ⟨i, hi⟩) (vs₂.get ⟨i, by omega⟩)
                (vs₂.get ⟨i + 1, by omega⟩) := by
            intro i hi
            have hj := hcyc2.2.2.2.2 i (by omega) (by omega)
            have he_eq : (esF e₂ he₂).get ⟨i, by omega⟩ = es2p.get ⟨i, hi⟩ := by simp [es2p]
            have hmod : (i + 1) % (vsF e₂ he₂).length = i + 1 := Nat.mod_eq_of_lt (by omega)
            rw [he_eq] at hj
            simpa only [hmod] using hj
          -- Locate `a = vs₁[i0]` and `b = vs₁[i1]` on `vs₂` (at indices `jA, jB`).
          have ha_in2 : vs₁.get iMin ∈ vs₂ := (Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)).2
          have hb_in2 : vs₁.get iMax ∈ vs₂ := (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
          obtain ⟨jA, hjA⟩ := List.mem_iff_get.mp ha_in2
          obtain ⟨jB, hjB⟩ := List.mem_iff_get.mp hb_in2
          have hjAB_ne : jA.val ≠ jB.val := by
            intro heq
            have h1 : vs₁.get iMin = vs₁.get iMax := by rw [← hjA, ← hjB]; congr 1; exact Fin.ext heq
            have h2 := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc1.2.2.1 h1)
            omega
          -- Orient `P₂` so `j0 < j1` (using `vs₂'`, `es2p'` = `(vs₂, es2p)` if `jA < jB`, else `(vs₂.reverse, es2p.reverse)`!).
          let flip : Bool := decide (jB.val < jA.val)
          let vs₂' : List (Fin n) := if flip then vs₂.reverse else vs₂
          let es2p' : List (Fin m) := if flip then es2p.reverse else es2p
          let j0 : ℕ := if flip then vs₂.length - 1 - jA.val else jA.val
          let j1 : ℕ := if flip then vs₂.length - 1 - jB.val else jB.val
          have hvs2'_len : vs₂'.length = es2p'.length + 1 := by
            dsimp only [vs₂', es2p']; split_ifs
            · simp only [List.length_reverse]; omega
            · omega
          have hvs2'_eq_len : vs₂'.length = vs₂.length := by dsimp only [vs₂']; split_ifs <;> simp
          have hes2'_eq_len : es2p'.length = es2p.length := by dsimp only [es2p']; split_ifs <;> simp
          have hj0_lt_j1 : j0 < j1 := by
            dsimp only [j0, j1, flip]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
          have hj1_lt : j1 < vs₂'.length := by
            dsimp only [j1, vs₂', flip]; split_ifs
            · simp only [List.length_reverse]; omega
            · omega
          have hvs2'_nd : vs₂'.Nodup := by
            dsimp only [vs₂']; split_ifs
            · exact List.nodup_reverse.mpr hcyc2.2.2.1
            · exact hcyc2.2.2.1
          have hes2'_nd : es2p'.Nodup := by
            have hnd2 : es2p.Nodup := by
              have h := hcyc2.2.2.2.1; rw [hes2_split, List.nodup_append] at h; exact h.1
            dsimp only [es2p']; split_ifs
            · exact List.nodup_reverse.mpr hnd2
            · exact hnd2
          have hes2'_T : ∀ f ∈ es2p', f ∈ T.edges := by
            intro f hf; dsimp only [es2p'] at hf; split_ifs at hf
            · exact h2p_T f (List.mem_reverse.mp hf)
            · exact h2p_T f hf
          have hvs2'_mem : ∀ w, w ∈ vs₂' ↔ w ∈ vs₂ := by
            intro w; dsimp only [vs₂']; split_ifs <;> simp
          have hvs2'_j0 : vs₂'.get ⟨j0, by omega⟩ = vs₁.get iMin := by
            rw [List.get_eq_getElem]
            by_cases hfl : flip = true
            · simp only [vs₂', j0, hfl, ↓reduceIte, List.getElem_reverse]
              rw [← hjA, List.get_eq_getElem]; congr 1; omega
            · simp only [vs₂', j0, hfl]
              exact hjA
          have hvs2'_j1 : vs₂'.get ⟨j1, by omega⟩ = vs₁.get iMax := by
            rw [List.get_eq_getElem]
            by_cases hfl : flip = true
            · simp only [vs₂', j1, hfl, ↓reduceIte, List.getElem_reverse]
              rw [← hjB, List.get_eq_getElem]; congr 1; omega
            · simp only [vs₂', j1, hfl]
              exact hjB
          have hstep2p' : ∀ i (hi : i < es2p'.length),
              G.joins (es2p'.get ⟨i, hi⟩) (vs₂'.get ⟨i, by omega⟩) (vs₂'.get ⟨i + 1, by omega⟩) := by
            intro i hi
            simp only [List.get_eq_getElem]
            by_cases hfl : flip = true
            · simp only [es2p', vs₂', hfl, ↓reduceIte, List.getElem_reverse]
              have hk : es2p.length - 1 - i < es2p.length := by simp [es2p', hfl] at hi; omega
              have hj := hstep2p (es2p.length - 1 - i) hk
              simp only [List.get_eq_getElem] at hj
              have harg1 : vs₂[vs₂.length - 1 - (i + 1)] = vs₂[es2p.length - 1 - i] := by congr 1; omega
              have harg2 : vs₂[vs₂.length - 1 - i] = vs₂[es2p.length - 1 - i + 1] := by congr 1; omega
              rw [harg1, harg2]
              exact joins_symm.mp hj
            · simp only [es2p', vs₂', hfl]
              exact hstep2p i (by simpa [hes2'_eq_len] using hi)
          have hclose2' : G.joins e₂ (vs₂'.get ⟨es2p'.length, by omega⟩) (vs₂'.get ⟨0, by omega⟩) := by
            have hcl := hcyc2.2.2.2.2 es2p.length (by omega) (by omega)
            have he2_l : (esF e₂ he₂).get ⟨es2p.length, by omega⟩ = e₂ := by
              simpa [h2p_len] using hF_last_get e₂ he₂
            have hmod : (es2p.length + 1) % (vsF e₂ he₂).length = 0 := by
              rw [show es2p.length + 1 = (vsF e₂ he₂).length by omega]; exact Nat.mod_self _
            rw [he2_l] at hcl
            have hcl' : G.joins e₂ (vs₂.get ⟨es2p.length, by omega⟩) (vs₂.get ⟨0, by omega⟩) := by
              simpa only [hmod] using hcl
            simp only [List.get_eq_getElem] at hcl' ⊢
            by_cases hfl : flip = true
            · simp only [vs₂', es2p', hfl, ↓reduceIte, List.getElem_reverse, List.length_reverse]
              have h0' : vs₂.length - 1 - es2p.length = 0 := by omega
              have h1' : vs₂.length - 1 - 0 = es2p.length := by omega
              simp only [h0', h1']
              exact joins_symm.mp hcl'
            · simp only [vs₂', es2p', hfl]; exact hcl'
          -- Apply `T.unique_simple_path` to the subpaths of `P₁` (indices `i0..i1`) and `P₂'` (indices `j0..j1`)!
          let subV1 := (vs₁.drop i0).take (i1 - i0 + 1)
          let subE1 := (es1p.drop i0).take (i1 - i0)
          let subV2 := (vs₂'.drop j0).take (j1 - j0 + 1)
          let subE2 := (es2p'.drop j0).take (j1 - j0)
          have hsubV1_len : subV1.length = i1 - i0 + 1 := by
            simp [subV1, Nat.min_eq_left (by omega : i1 - i0 + 1 ≤ vs₁.length - i0)]
          have hsubE1_len : subE1.length = i1 - i0 := by
            simp [subE1, Nat.min_eq_left (by omega : i1 - i0 ≤ es1p.length - i0)]
          have hsubV2_len : subV2.length = j1 - j0 + 1 := by
            simp [subV2, Nat.min_eq_left (by omega : j1 - j0 + 1 ≤ vs₂'.length - j0)]
          have hsubE2_len : subE2.length = j1 - j0 := by
            simp [subE2, Nat.min_eq_left (by omega : j1 - j0 ≤ es2p'.length - j0)]
          have hsub_eq : subV1 = subV2 := by
            refine T.unique_simple_path subV1 subV2 subE1 subE2 (by omega) (by omega)
              hcyc1.2.2.1.drop.take hvs2'_nd.drop.take
              (fun f hf => h1p_T f (List.mem_of_mem_drop (List.mem_of_mem_take hf)))
              (fun f hf => hes2'_T f (List.mem_of_mem_drop (List.mem_of_mem_take hf)))
              (fun k hk => by
                have hk' : k < i1 - i0 := by omega
                have h1 : subE1.get ⟨k, hk⟩ = es1p.get ⟨i0 + k, by omega⟩ := by
                  simp [subE1]
                have h2 : subV1.get ⟨k, by omega⟩ = vs₁.get ⟨i0 + k, by omega⟩ := by
                  simp [subV1]
                have h3 : subV1.get ⟨k + 1, by omega⟩ = vs₁.get ⟨i0 + k + 1, by omega⟩ := by
                  simp only [List.get_eq_getElem, subV1, List.getElem_take, List.getElem_drop, add_assoc]
                rw [h1, h2, h3]; exact hstep1p (i0 + k) (by omega))
              (fun k hk => by
                have hk' : k < j1 - j0 := by omega
                have h1 : subE2.get ⟨k, hk⟩ = es2p'.get ⟨j0 + k, by omega⟩ := by
                  simp [subE2]
                have h2 : subV2.get ⟨k, by omega⟩ = vs₂'.get ⟨j0 + k, by omega⟩ := by
                  simp [subV2]
                have h3 : subV2.get ⟨k + 1, by omega⟩ = vs₂'.get ⟨j0 + k + 1, by omega⟩ := by
                  simp only [List.get_eq_getElem, subV2, List.getElem_take, List.getElem_drop, add_assoc]
                rw [h1, h2, h3]; exact hstep2p' (j0 + k) (by omega))
              ?_ ?_
            · have h1 : subV1.get ⟨0, by omega⟩ = vs₁.get iMin := by simp [subV1, i0]
              have h2 : subV2.get ⟨0, by omega⟩ = vs₂'.get ⟨j0, by omega⟩ := by simp [subV2]
              rw [h1, h2, hvs2'_j0]
            · have h1 : subV1.get ⟨subE1.length, by omega⟩ = vs₁.get iMax := by
                simp only [subV1, list_get_take, list_get_drop, hsubE1_len]
                congr 1; exact Fin.ext (by dsimp only [i0, i1]; omega)
              have h2 : subV2.get ⟨subE2.length, by omega⟩ = vs₂'.get ⟨j1, by omega⟩ := by
                simp only [subV2, list_get_take, list_get_drop, hsubE2_len]
                congr 1; exact Fin.ext (by dsimp only; omega)
              rw [h1, h2, hvs2'_j1]
          -- Common subpath length `q = i1 - i0 = j1 - j0 ≥ 1`!
          have hq_eq : j1 - j0 = i1 - i0 := by
            have := congrArg List.length hsub_eq; omega
          have h1p_nd : es1p.Nodup := by
            have h := hcyc1.2.2.2.1; rw [hes1_split, List.nodup_append] at h; exact h.1
          have hcl1 : G.joins e₁ (vs₁.get ⟨es1p.length, by omega⟩) (vs₁.get ⟨0, by omega⟩) := by
            have hj := hcyc1.2.2.2.2 es1p.length (by omega) (by omega)
            have he1_l : (esF e₁ he₁).get ⟨es1p.length, by omega⟩ = e₁ := by
              simpa [h1p_len] using hF_last_get e₁ he₁
            have hmod : (es1p.length + 1) % (vsF e₁ he₁).length = 0 := by
              rw [show es1p.length + 1 = (vsF e₁ he₁).length by omega]; exact Nat.mod_self _
            rw [he1_l] at hj
            simpa only [hmod] using hj
          obtain ⟨vsNew, esNew, hNew_even, hvsNew_inV, hlen_eq⟩ :=
            outer_even_cycle_from_shared_subpath V hsimp vs₁ vs₂' es1p es2p' e₁ e₂ i0 i1 j0 j1
              (by omega) hvs2'_len hiMin_lt_Max iMax.isLt hj0_lt_j1 hj1_lt hq_eq
              hcyc1.2.2.1 hvs2'_nd h1p_nd hes2'_nd hne
              (fun hm => (Finset.mem_sdiff.mp he₁).2 (h1p_T e₁ hm))
              (fun hm => (Finset.mem_sdiff.mp he₁).2 (hes2'_T e₁ hm))
              (fun hm => (Finset.mem_sdiff.mp he₂).2 (hes2'_T e₂ hm))
              (fun w hw => hBV (hF_inB e₁ he₁ w hw))
              (fun w hw => hBV (hF_inB e₂ he₂ w ((hvs2'_mem w).mp hw)))
              (fun k hk =>
                have hk_in : k ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvs2'_mem _).mp hk⟩
                ⟨Finset.min'_le idxSet k hk_in, Finset.le_max' idxSet k hk_in⟩)
              (by simpa [hcyc1.2.1] using (hF_odd_ge5 e₁ he₁).1)
              (by rw [hvs2'_eq_len]; simpa [hcyc2.2.1] using (hF_odd_ge5 e₂ he₂).1)
              hstep1p hstep2p' hcl1 hclose2' hvs2'_j0 hvs2'_j1
          have hgt := hnoEven vsNew esNew hvsNew_inV hNew_even
          have h1 := hF_len e₁ he₁; have h2 := hF_len e₂ he₂
          have hlen_c1 : vs₁.length = (esF e₁ he₁).length := hcyc1.2.1.symm
          have hlen_c2 : vs₂'.length = (esF e₂ he₂).length := by rw [hvs2'_eq_len, hcyc2.2.1]
          have hlen_vn : vsNew.length = esNew.length := hNew_even.1.2.1.symm
          omega
        -- Therefore `5 * |nonTree| ≤ |B|`!
        have hnonTree_bound : 5 * nonTree.card ≤ B.card := by
          have hdisj_attach : (nonTree.attach : Set {e : Fin m // e ∈ nonTree}).PairwiseDisjoint
              (fun e => (vsF e.val e.property).toFinset) := by
            intro a _ b _ hne
            show Disjoint _ _
            exact hF_disj a.val a.property b.val b.property (fun h => hne (Subtype.ext h))
          have hbi_sub : nonTree.attach.biUnion (fun e => (vsF e.val e.property).toFinset) ⊆ B := by
            intro w hw
            rcases Finset.mem_biUnion.mp hw with ⟨e, _, hwe⟩
            exact hF_inB e.val e.property w (List.mem_toFinset.mp hwe)
          calc 5 * nonTree.card
              = ∑ _e ∈ nonTree.attach, 5 := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
            _ ≤ ∑ e ∈ nonTree.attach, (vsF e.val e.property).toFinset.card := by
                refine Finset.sum_le_sum fun e _ => ?_
                rw [List.toFinset_card_of_nodup (hF_cyc e.val e.property).2.2.1,
                    ← (hF_cyc e.val e.property).2.1]
                exact (hF_odd_ge5 e.val e.property).2
            _ = (nonTree.attach.biUnion (fun e => (vsF e.val e.property).toFinset)).card :=
                (Finset.card_biUnion hdisj_attach).symm
            _ ≤ B.card := Finset.card_le_card hbi_sub
        -- Combine `|E(B)| = |T| + |nonTree| ≤ |B| - 1 + |B|/5` with `20 * |δ_V B| ≤ |B|` -> `4 * (|E(B)| + |δ_V B|) ≤ 5 * |B|`!
        have hEB_eq : (G.internalEdges B).card = T.edges.card + nonTree.card := by
          have h := Finset.card_sdiff_add_card_eq_card T.hedges_sub
          change nonTree.card + T.edges.card = (G.internalEdges B).card at h
          omega
        have hT_card : T.edges.card + 1 = B.card := T.hcard
        have hbd_le' : 20 * (G.inducedCut V B).card ≤ B.card := hbd_le
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hxB⟩
        have hball_step : 4 * ((G.internalEdges B).card + (G.inducedCut V B).card) ≤ 5 * B.card := by
          omega
        -- Apply IH to `W = V \ B` (strictly smaller since `x ∈ B ⊆ V`)!
        let W := V \ B
        have hW_sub : W ⊆ V := Finset.sdiff_subset
        have hrem_card : W.card + B.card = V.card := Finset.card_sdiff_add_card_eq_card hBV
        have hW_int : G.internalEdges W ⊆ G.internalEdges V := fun e he => by
          have ⟨hu, hv'⟩ := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_sub hu, hW_sub hv'⟩
        have hrem_dens := ih W (by omega) (by omega)
          (fun v hv => (Finset.card_le_card (Finset.inter_subset_inter_left hW_int)).trans (hsub3 v (hW_sub hv)))
          ⟨fun e₁ h1 e₂ h2 h => hsimp.1 e₁ (hW_int h1) e₂ (hW_int h2) h,
           fun e₁ h1 e₂ h2 e₃ h3 a b c hab hbc hac j1 j2 j3 =>
             hsimp.2 e₁ (hW_int h1) e₂ (hW_int h2) e₃ (hW_int h3) a b c hab hbc hac j1 j2 j3⟩
          (fun vs es hv hc => hnoEven vs es (fun v h => hW_sub (hv v h)) hc)
        have hpart : (G.internalEdges V).card =
            (G.internalEdges B).card + (G.inducedCut V B).card + (G.internalEdges W).card :=
          internalEdges_partition G V B hBV
        omega

end NoShortEvenCycleDensity

/-! ### 3. Counting (`eq:count`) & Absorption (`eq:absorb`) -/

section CountingAndAbsorption

variable {n m : ℕ}

/-- Section 2.1 (`eq:count`): Counting reduction!
In a cubic graph `G` on `n` vertices, if `U` is the remaining clean vertex set (with `4 |E(U)| ≤ 5 |U|`),
and all vertices outside `U` belong to `Z`, marks `D`, or `a` removed cycles of length `≤ L`
(so `n - |U| ≤ |Z| + |D| + L * a`), then `n ≤ 7 * (|Z| + |D| + L * a)`! -/
theorem counting_reduction {G : Multigraph n m} (hcubic : G.IsCubic)
    (U : Finset (Fin n)) (hU_dens : 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (zCard dCard L a : ℕ) (hrem : n - U.card ≤ zCard + dCard + L * a) :
    n ≤ 7 * (zCard + dCard + L * a) := by
  -- Handshaking on `U` in `G`: `3 |U| = 2 |E(U)| + |δ(U)|`, so `|δ(U)| ≥ |U| / 2`.
  have h1 := induced_deg_sum_with_bd G Finset.univ U (Finset.subset_univ U)
  have hint_u : G.internalEdges Finset.univ = Finset.univ := by ext e; simp [Multigraph.internalEdges]
  have hcut_u : G.inducedCut Finset.univ U = G.bd U := by rw [Multigraph.inducedCut, hint_u, Finset.inter_univ]
  rw [hint_u, hcut_u] at h1
  have hdeg3U : ∑ v ∈ U, (G.incEdges v ∩ Finset.univ).card = 3 * U.card := by
    calc ∑ v ∈ U, (G.incEdges v ∩ Finset.univ).card
        = ∑ v ∈ U, (G.incEdges v).card := by simp
      _ = ∑ _v ∈ U, 3 := Finset.sum_congr rfl fun v _ => hcubic v
      _ = 3 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Handshaking on `univ \ U`: `|δ(U)| = |δ(univ \ U)| ≤ 3 * (n - |U|)`!
  have h2 := induced_deg_sum_with_bd G Finset.univ (Finset.univ \ U) (Finset.subset_univ _)
  have hcut_c : G.inducedCut Finset.univ (Finset.univ \ U) = G.bd (Finset.univ \ U) := by
    rw [Multigraph.inducedCut, hint_u, Finset.inter_univ]
  rw [hint_u, hcut_c, bd_compl] at h2
  have hdeg3C : ∑ v ∈ Finset.univ \ U, (G.incEdges v ∩ Finset.univ).card = 3 * (Finset.univ \ U).card := by
    calc ∑ v ∈ Finset.univ \ U, (G.incEdges v ∩ Finset.univ).card
        = ∑ v ∈ Finset.univ \ U, (G.incEdges v).card := by simp
      _ = ∑ _v ∈ Finset.univ \ U, 3 := Finset.sum_congr rfl fun v _ => hcubic v
      _ = 3 * (Finset.univ \ U).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomp_card : (Finset.univ \ U).card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  -- `2 |δ(U)| ≥ |U|` and `|δ(U)| ≤ 3 (n - |U|)` ⟹ `|U| ≤ 6 (n - |U|)` ⟹ `n ≤ 7 (n - |U|)`!
  omega

/-- Section 2.1 (`eq:absorb`): Absorption algebra!
Combining `n ≤ 7 (|Z| + d + L a)` (`eq:count`), `k * d ≤ 3 k |Z| + 2 n h` (`eq:marks`),
and `a ≤ 2 (Q + 2) d`, with `A = 1 + 2 L (Q + 2)` yields:
1. `k * n ≤ 7 * (1 + 3 * A) * k * |Z| + 14 * A * n * h`, and
2. Whenever `28 * A * h ≤ k`, `n ≤ 14 * (1 + 3 * A) * |Z|`, and if `|Z| ≤ 4 * |B|`,
   `n ≤ 56 * (1 + 3 * A) * |B|`! -/
theorem absorption_progress (n zCard bCard dCard L a Q h k : ℕ)
    (hk : 1 ≤ k)
    (hcount : n ≤ 7 * (zCard + dCard + L * a))
    (hmarks : k * dCard ≤ 3 * k * zCard + 2 * n * h)
    (hcycles : a ≤ 2 * (Q + 2) * dCard) :
    let A := 1 + 2 * L * (Q + 2)
    k * n ≤ 7 * (1 + 3 * A) * k * zCard + 14 * A * n * h ∧
    (28 * A * h ≤ k → n ≤ 14 * (1 + 3 * A) * zCard) ∧
    (28 * A * h ≤ k → zCard ≤ 4 * bCard → n ≤ 56 * (1 + 3 * A) * bCard) := by
  intro A
  have h1 : dCard + L * a ≤ A * dCard := by
    dsimp only [A]
    calc dCard + L * a
        ≤ dCard + L * (2 * (Q + 2) * dCard) := Nat.add_le_add_left (Nat.mul_le_mul_left L hcycles) dCard
      _ = (1 + 2 * L * (Q + 2)) * dCard := by ring
  have h2 : n ≤ 7 * zCard + 7 * (A * dCard) := by
    calc n ≤ 7 * (zCard + (dCard + L * a)) := by simpa [add_assoc] using hcount
      _ ≤ 7 * (zCard + A * dCard) := Nat.mul_le_mul_left 7 (Nat.add_le_add_left h1 zCard)
      _ = 7 * zCard + 7 * (A * dCard) := by ring
  have habsorb : k * n ≤ 7 * (1 + 3 * A) * k * zCard + 14 * A * n * h := by
    calc k * n
        ≤ k * (7 * zCard + 7 * (A * dCard)) := Nat.mul_le_mul_left k h2
      _ = 7 * k * zCard + 7 * A * (k * dCard) := by ring
      _ ≤ 7 * k * zCard + 7 * A * (3 * k * zCard + 2 * n * h) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (7 * A) hmarks) _
      _ = 7 * (1 + 3 * A) * k * zCard + 14 * A * n * h := by ring
  refine ⟨habsorb, ?_, ?_⟩
  · intro hthresh
    have hmul : 2 * (14 * A * n * h) ≤ k * n := by
      calc 2 * (14 * A * n * h) = (28 * A * h) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n hthresh
    have h2kn : k * n ≤ 14 * (1 + 3 * A) * k * zCard := by linarith
    have h2kn' : k * n ≤ k * (14 * (1 + 3 * A) * zCard) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h2kn
    exact Nat.le_of_mul_le_mul_left h2kn' (by omega)
  · intro hthresh hZB
    have hmul : 2 * (14 * A * n * h) ≤ k * n := by
      calc 2 * (14 * A * n * h) = (28 * A * h) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n hthresh
    have h2kn : k * n ≤ 14 * (1 + 3 * A) * k * zCard := by linarith
    have h2kn' : k * n ≤ k * (14 * (1 + 3 * A) * zCard) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h2kn
    have hnz : n ≤ 14 * (1 + 3 * A) * zCard := Nat.le_of_mul_le_mul_left h2kn' (by omega)
    calc n ≤ 14 * (1 + 3 * A) * zCard := hnz
      _ ≤ 14 * (1 + 3 * A) * (4 * bCard) := Nat.mul_le_mul_left _ hZB
      _ = 56 * (1 + 3 * A) * bCard := by ring

end CountingAndAbsorption

/-! ### 4. Expander Fault-Tolerant Diameter & Witness Existence (Section 2.2) -/

section FaultTolerantDiameter

variable {n m : ℕ}

/-- Elementary Bernoulli lower bound: `(a + 1) ^ r ≥ a ^ r + r * a ^ (r - 1)` for `r ≥ 1`. -/
lemma nat_bernoulli_ge (a : ℕ) : ∀ r : ℕ, 1 ≤ r → a ^ r + r * a ^ (r - 1) ≤ (a + 1) ^ r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
      intro _
      cases r with
      | zero => simp
      | succ r' =>
          have hprev := ih (by omega)
          have hmul : (a ^ (r' + 1) + (r' + 1) * a ^ r') * (a + 1) ≤ (a + 1) ^ (r' + 1) * (a + 1) :=
            Nat.mul_le_mul_right (a + 1) hprev
          rw [← pow_succ] at hmul
          have hexp : a ^ (r' + 2) + (r' + 2) * a ^ (r' + 1) ≤ (a ^ (r' + 1) + (r' + 1) * a ^ r') * (a + 1) := by
            have h1 : a ^ (r' + 2) = a ^ (r' + 1) * a := pow_succ a (r' + 1)
            have h2 : a ^ (r' + 1) = a ^ r' * a := pow_succ a r'
            have hid : (a ^ (r' + 1) + (r' + 1) * a ^ r') * (a + 1) =
                a ^ (r' + 2) + (r' + 2) * a ^ (r' + 1) + (r' + 1) * a ^ r' := by
              rw [h1, h2]; ring
            omega
          exact hexp.trans hmul

/-- Exact integer inequality `(1 + 1/(6k))^(12k) > 2` for ALL `k ≥ 1` (Section 2.2, line 517):
`((6k + 1)^(6k)) ≥ 2 * (6k)^(6k)` by Bernoulli, squaring gives `4 * (6k)^(12k) > 2 * (6k)^(12k)`! -/
theorem expander_growth_base (k : ℕ) (hk : 1 ≤ k) :
    2 * (6 * k) ^ (12 * k) < (6 * k + 1) ^ (12 * k) := by
  have h1 : 2 * (6 * k) ^ (6 * k) ≤ (6 * k + 1) ^ (6 * k) := by
    have hb := nat_bernoulli_ge (6 * k) (6 * k) (by omega)
    have hpow : (6 * k) * (6 * k) ^ (6 * k - 1) = (6 * k) ^ (6 * k) := by
      calc (6 * k) * (6 * k) ^ (6 * k - 1) = (6 * k) ^ (6 * k - 1) * (6 * k) := mul_comm _ _
        _ = (6 * k) ^ ((6 * k - 1) + 1) := (pow_succ _ _).symm
        _ = (6 * k) ^ (6 * k) := by congr 1; omega
    rw [hpow] at hb
    omega
  have hsq : (2 * (6 * k) ^ (6 * k)) ^ 2 ≤ ((6 * k + 1) ^ (6 * k)) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  rw [mul_pow, ← pow_mul, ← pow_mul] at hsq
  have hpos : 0 < (6 * k) ^ (12 * k) := Nat.pow_pos (by omega)
  have h12 : 6 * k * 2 = 12 * k := by ring
  rw [h12] at hsq
  omega

/-- Section 2.2 (lines 511–518): **Expander Fault-Tolerant Diameter**!
In any subcubic `1/k`-expander piece `H` of order `|H| ≤ 2^h` (`k, h ≥ 1`), after deleting
any edge set `drop` of size `|drop| ≤ q`, any two vertices `x, y ∈ H` that remain connected
in `G[H] - drop` are connected by a valid walk in `G[H] - drop` of length AT MOST
`2 * (2 * k * q + 12 * k * h + 2)`! -/
theorem expander_fault_tolerant_diameter {G : Multigraph n m} {H : Finset (Fin n)}
    (hsub3 : ∀ v ∈ H, (G.incEdges v ∩ G.internalEdges H).card ≤ 3)
    (k h : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hexp : IsExpanderPiece G k H) (hH_pow : H.card ≤ 2 ^ h)
    (drop : Finset (Fin m)) (q : ℕ) (hq : drop.card ≤ q)
    {x y : Fin n} (hx : x ∈ H) (hy : y ∈ H)
    (hreach : G.Reachable drop H x y) :
    ∃ ws : List (Fin m), G.IsValidWalk drop H x y ws ∧
      ws.length ≤ 2 * (2 * k * q + 12 * k * h + 2) := by
  let R₀ := 2 * k * q + 12 * k * h + 2
  -- Key claim: for any `z ∈ H`, either `B(z, R₀)` has exhausted its component in `H - drop`,
  -- OR `2 * |B(z, R₀)| > |H|`!
  have hball_big : ∀ z ∈ H,
      (∀ w ∈ H, G.Reachable drop H z w → w ∈ G.bfsBall drop H R₀ {z}) ∨
      H.card < 2 * (G.bfsBall drop H R₀ {z}).card := by
    intro z hzH
    have hsubH : ∀ r : ℕ, G.bfsBall drop H r {z} ⊆ H := fun r w hw => by
      obtain ⟨ws, hws, _⟩ := (mem_bfsBall_singleton_iff G drop H z w r).mp hw
      exact isValidWalk_end_mem hws
    have hmono : ∀ r₁ r₂, r₁ ≤ r₂ → G.bfsBall drop H r₁ {z} ⊆ G.bfsBall drop H r₂ {z} := fun r₁ r₂ hle w hw => by
      obtain ⟨ws, hws, hl⟩ := (mem_bfsBall_singleton_iff G drop H z w r₁).mp hw
      exact (mem_bfsBall_singleton_iff G drop H z w r₂).mpr ⟨ws, hws, by omega⟩
    -- If `B_{r+1} = B_r`, then `B_r` ALREADY contains the entire connected component of `z` in `H - drop`!
    have hstall : ∀ r ≤ R₀, G.bfsBall drop H (r + 1) {z} = G.bfsBall drop H r {z} →
        ∀ w ∈ H, G.Reachable drop H z w → w ∈ G.bfsBall drop H R₀ {z} := by
      intro r hr heq w _ ⟨ws, hws⟩
      suffices ∀ (l : List (Fin m)) (a : Fin n),
          G.IsValidWalk drop H a w l → a ∈ G.bfsBall drop H r {z} → w ∈ G.bfsBall drop H r {z} by
        exact hmono r R₀ hr (this ws z hws ((mem_bfsBall_singleton_iff G drop H z z r).mpr ⟨[], ⟨rfl, hzH⟩, by simp⟩))
      intro l
      induction l with
      | nil => intro a hwl ha; rw [← hwl.1]; exact ha
      | cons e es ih =>
          intro a ⟨haH, hend, hinc, hrest⟩ haB
          have hothH : G.otherEnd e a ∈ H := isValidWalk_start_mem hrest
          have hothB1 : G.otherEnd e a ∈ G.bfsBall drop H (r + 1) {z} := by
            obtain ⟨ws_a, hwa, hlena⟩ := (mem_bfsBall_singleton_iff G drop H z a r).mp haB
            have hstep1 : G.IsValidWalk drop H a (G.otherEnd e a) [e] :=
              ⟨haH, hend, hinc, rfl, hothH⟩
            exact (mem_bfsBall_singleton_iff G drop H z (G.otherEnd e a) (r + 1)).mpr
              ⟨ws_a ++ [e], isValidWalk_append hwa hstep1, by simp; omega⟩
          rw [heq] at hothB1
          exact ih (G.otherEnd e a) hrest hothB1
    -- 1-step surviving boundary growth bound: `|δ_H B_r \ drop| ≤ 3 * (|B_{r+1}| - |B_r|)`!
    have hstep_grow : ∀ r : ℕ,
        (G.inducedCut H (G.bfsBall drop H r {z}) \ drop).card ≤
          3 * ((G.bfsBall drop H (r + 1) {z}).card - (G.bfsBall drop H r {z}).card) := by
      intro r
      let B := G.bfsBall drop H r {z}
      let B' := G.bfsBall drop H (r + 1) {z}
      have hBB' : B ⊆ B' := hmono r (r + 1) (Nat.le_succ r)
      have hcard_diff : (B' \ B).card = B'.card - B.card := Finset.card_sdiff_of_subset hBB'
      rw [← hcard_diff]
      have hsub_u : G.inducedCut H B \ drop ⊆ (B' \ B).biUnion (fun w => G.incEdges w ∩ G.internalEdges H) := by
        intro e he
        have heCut := (Finset.mem_sdiff.mp he).1
        have heNotD := (Finset.mem_sdiff.mp he).2
        have hebd := (Finset.mem_inter.mp heCut).1
        have heH := (Finset.mem_inter.mp heCut).2
        have ⟨huH, hvH⟩ := (Finset.mem_filter.mp heH).2
        rcases (Finset.mem_filter.mp hebd).2 with ⟨huB, hv_nB⟩ | ⟨hvB, hu_nB⟩
        · refine Finset.mem_biUnion.mpr ⟨G.v e, Finset.mem_sdiff.mpr ⟨?_, hv_nB⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_v G e⟩, heH⟩⟩
          obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G drop H z (G.u e) r).mp huB
          have h1 : G.IsValidWalk drop H (G.u e) (G.v e) [e] :=
            ⟨huH, heNotD, incVertex_u G e, otherEnd_u G e, by rw [otherEnd_u]; exact hvH⟩
          exact (mem_bfsBall_singleton_iff G drop H z (G.v e) (r + 1)).mpr
            ⟨ws ++ [e], isValidWalk_append hw h1, by simp; omega⟩
        · refine Finset.mem_biUnion.mpr ⟨G.u e, Finset.mem_sdiff.mpr ⟨?_, hu_nB⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_u G e⟩, heH⟩⟩
          obtain ⟨ws, hw, hlen⟩ := (mem_bfsBall_singleton_iff G drop H z (G.v e) r).mp hvB
          have h1 : G.IsValidWalk drop H (G.v e) (G.u e) [e] :=
            ⟨hvH, heNotD, incVertex_v G e, otherEnd_v G e, by rw [otherEnd_v]; exact huH⟩
          exact (mem_bfsBall_singleton_iff G drop H z (G.u e) (r + 1)).mpr
            ⟨ws ++ [e], isValidWalk_append hw h1, by simp; omega⟩
      calc (G.inducedCut H B \ drop).card
          ≤ ((B' \ B).biUnion (fun w => G.incEdges w ∩ G.internalEdges H)).card := Finset.card_le_card hsub_u
        _ ≤ ∑ w ∈ B' \ B, (G.incEdges w ∩ G.internalEdges H).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ B' \ B, 3 := Finset.sum_le_sum fun w hw => hsub3 w (hsubH (r + 1) (Finset.mem_sdiff.mp hw).1)
        _ = 3 * (B' \ B).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Case split: did ANY step `r < R₀` stall (`B_{r+1} = B_r`)?
    by_cases hex_stall : ∃ r < R₀, G.bfsBall drop H (r + 1) {z} = G.bfsBall drop H r {z}
    · obtain ⟨r, hr, heq⟩ := hex_stall
      exact Or.inl (hstall r (by omega) heq)
    · right
      push Not at hex_stall
      -- Every step `r < R₀` strictly increases `|B_r|` by at least `1`!
      have hstrict : ∀ r < R₀, (G.bfsBall drop H r {z}).card + 1 ≤ (G.bfsBall drop H (r + 1) {z}).card := by
        intro r hr
        have hss : G.bfsBall drop H r {z} ⊂ G.bfsBall drop H (r + 1) {z} :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hmono r (r + 1) (Nat.le_succ r), Ne.symm (hex_stall r hr)⟩
        exact Finset.card_lt_card hss
      -- After `r₁ = 2 * k * q` steps, `|B_{r₁}| ≥ 2 * k * q + 1`!
      let r1 := 2 * k * q
      have hr1_ge : ∀ t ≤ r1, t + 1 ≤ (G.bfsBall drop H t {z}).card := by
        intro t
        induction t with
        | zero =>
            intro _
            have h1 : 1 ≤ (G.bfsBall drop H 0 {z}).card :=
              Finset.card_pos.mpr ⟨z, (mem_bfsBall_singleton_iff G drop H z z 0).mpr ⟨[], ⟨rfl, hzH⟩, by simp⟩⟩
            omega
        | succ t ih =>
            intro ht
            have h1 := ih (by omega)
            have h2 := hstrict t (by omega)
            omega
      have hB_r1 : 2 * k * q + 1 ≤ (G.bfsBall drop H r1 {z}).card := hr1_ge r1 le_rfl
      -- Suppose for contradiction that `2 * |B_{R₀}| ≤ |H|`: then for ALL `t ∈ [r1, r1 + 12 k h]`,
      -- `2 * |B_t| ≤ |H|` AND `|B_t| ≥ 2 k q`, so `6 k * |B_{t+1}| ≥ (6 k + 1) * |B_t|`!
      by_contra hle_half
      push Not at hle_half
      have hgrow_step : ∀ j < 12 * k * h,
          (6 * k + 1) * (G.bfsBall drop H (r1 + j) {z}).card ≤
            (6 * k) * (G.bfsBall drop H (r1 + j + 1) {z}).card := by
        intro j hj
        let B := G.bfsBall drop H (r1 + j) {z}
        have hB_half : 2 * B.card ≤ H.card := by
          have hle := Finset.card_le_card (hmono (r1 + j) R₀ (by omega))
          dsimp only [B]; omega
        have hB_ge : 2 * k * q ≤ B.card := by
          have hle := Finset.card_le_card (hmono r1 (r1 + j) (by omega))
          dsimp only [B]; omega
        have hexpB := hexp B (hsubH (r1 + j))
        have hcomp_B : B.card + (H \ B).card = H.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (hsubH (r1 + j))
        rw [min_eq_left (by omega : B.card ≤ (H \ B).card)] at hexpB
        have hsdiff_card : (G.inducedCut H B).card - drop.card ≤ (G.inducedCut H B \ drop).card :=
          Finset.le_card_sdiff drop (G.inducedCut H B)
        have hst := hstep_grow (r1 + j)
        have hBB' : B.card ≤ (G.bfsBall drop H (r1 + j + 1) {z}).card :=
          Finset.card_le_card (hmono (r1 + j) (r1 + j + 1) (Nat.le_succ _))
        -- `2 * k * |δ_H B \ drop| ≥ 2 * k * (|δ_H B| - q) ≥ 2 * |B| - 2 k q ≥ |B|`,
        -- and `3 * (|B'| - |B|) ≥ |δ_H B \ drop|`, so `6 k * (|B'| - |B|) ≥ |B|`!
        have h2k_cut : B.card ≤ 2 * k * (G.inducedCut H B \ drop).card := by
          have hmul2 : 2 * B.card ≤ 2 * k * (G.inducedCut H B).card := by
            calc 2 * B.card ≤ 2 * (k * (G.inducedCut H B).card) := Nat.mul_le_mul_left 2 hexpB
              _ = 2 * k * (G.inducedCut H B).card := by ring
          have hmulq : 2 * k * drop.card ≤ 2 * k * q := Nat.mul_le_mul_left (2 * k) hq
          have hdiff : 2 * k * (G.inducedCut H B).card - 2 * k * drop.card ≤
              2 * k * (G.inducedCut H B \ drop).card := by
            rw [← Nat.mul_sub]
            exact Nat.mul_le_mul_left (2 * k) hsdiff_card
          omega
        have h6k : B.card ≤ 6 * k * ((G.bfsBall drop H (r1 + j + 1) {z}).card - B.card) := by
          calc B.card ≤ 2 * k * (G.inducedCut H B \ drop).card := h2k_cut
            _ ≤ 2 * k * (3 * ((G.bfsBall drop H (r1 + j + 1) {z}).card - B.card)) :=
                Nat.mul_le_mul_left (2 * k) hst
            _ = 6 * k * ((G.bfsBall drop H (r1 + j + 1) {z}).card - B.card) := by ring
        rw [Nat.mul_sub] at h6k
        have hle_mul : 6 * k * B.card ≤ 6 * k * (G.bfsBall drop H (r1 + j + 1) {z}).card :=
          Nat.mul_le_mul_left (6 * k) hBB'
        have hB_add : B.card + 6 * k * B.card ≤ 6 * k * (G.bfsBall drop H (r1 + j + 1) {z}).card := by omega
        calc (6 * k + 1) * B.card = B.card + 6 * k * B.card := by ring
          _ ≤ 6 * k * (G.bfsBall drop H (r1 + j + 1) {z}).card := hB_add
      have hpow_ge : ∀ j ≤ 12 * k * h,
          (6 * k + 1) ^ j ≤ (6 * k) ^ j * (G.bfsBall drop H (r1 + j) {z}).card := by
        intro j
        induction j with
        | zero =>
            intro _
            have h1 : 1 ≤ (G.bfsBall drop H r1 {z}).card := by omega
            simpa using h1
        | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hst := hgrow_step j (by omega)
            calc (6 * k + 1) ^ (j + 1) = (6 * k + 1) * (6 * k + 1) ^ j := by rw [pow_succ, mul_comm]
              _ ≤ (6 * k + 1) * ((6 * k) ^ j * (G.bfsBall drop H (r1 + j) {z}).card) :=
                  Nat.mul_le_mul_left _ hprev
              _ = (6 * k) ^ j * ((6 * k + 1) * (G.bfsBall drop H (r1 + j) {z}).card) := by ring
              _ ≤ (6 * k) ^ j * ((6 * k) * (G.bfsBall drop H (r1 + j + 1) {z}).card) :=
                  Nat.mul_le_mul_left _ hst
              _ = (6 * k) ^ (j + 1) * (G.bfsBall drop H (r1 + (j + 1)) {z}).card := by
                  rw [pow_succ]; ring_nf
      have hfinal := hpow_ge (12 * k * h) le_rfl
      have hB_le : (G.bfsBall drop H (r1 + 12 * k * h) {z}).card ≤ 2 ^ h :=
        (Finset.card_le_card (hsubH (r1 + 12 * k * h))).trans hH_pow
      have hpow_gt : 2 ^ h * (6 * k) ^ (12 * k * h) < (6 * k + 1) ^ (12 * k * h) := by
        have h1 := expander_growth_base k hk
        have hp := Nat.pow_lt_pow_left h1 (by omega : h ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul] at hp
        exact hp
      have hmul_le : (6 * k) ^ (12 * k * h) * (G.bfsBall drop H (r1 + 12 * k * h) {z}).card ≤
          2 ^ h * (6 * k) ^ (12 * k * h) := by
        rw [mul_comm (2 ^ h)]; exact Nat.mul_le_mul_left _ hB_le
      omega
  -- Now intersect the balls around `x` and `y`!
  rcases hball_big x hx with hx_all | hx_big
  · obtain ⟨ws, hws, hlen⟩ := (mem_bfsBall_singleton_iff G drop H x y R₀).mp (hx_all y hy hreach)
    exact ⟨ws, hws, by omega⟩
  · rcases hball_big y hy with hy_all | hy_big
    · obtain ⟨ws, hws, hlen⟩ := (mem_bfsBall_singleton_iff G drop H y x R₀).mp (hy_all x hx (reachable_symm hreach))
      exact ⟨ws.reverse, isValidWalk_reverse hws, by simp; omega⟩
    · -- Both `B(x, R₀)` and `B(y, R₀)` have size `> |H| / 2`, so they MUST share a vertex `w ∈ H`!
      have hinter_ne : (G.bfsBall drop H R₀ {x} ∩ G.bfsBall drop H R₀ {y}).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint (G.bfsBall drop H R₀ {x}) (G.bfsBall drop H R₀ {y}) :=
          Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hsub : G.bfsBall drop H R₀ {x} ∪ G.bfsBall drop H R₀ {y} ⊆ H :=
          Finset.union_subset
            (fun w hw => by obtain ⟨ws, hws, _⟩ := (mem_bfsBall_singleton_iff G drop H x w R₀).mp hw; exact isValidWalk_end_mem hws)
            (fun w hw => by obtain ⟨ws, hws, _⟩ := (mem_bfsBall_singleton_iff G drop H y w R₀).mp hw; exact isValidWalk_end_mem hws)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        omega
      obtain ⟨w, hw⟩ := hinter_ne
      obtain ⟨ws1, hws1, hlen1⟩ := (mem_bfsBall_singleton_iff G drop H x w R₀).mp (Finset.mem_inter.mp hw).1
      obtain ⟨ws2, hws2, hlen2⟩ := (mem_bfsBall_singleton_iff G drop H y w R₀).mp (Finset.mem_inter.mp hw).2
      exact ⟨ws1 ++ ws2.reverse, isValidWalk_append hws1 (isValidWalk_reverse hws2), by simp; omega⟩

/-- Section 2.2 (`eq:witness`): **Witness Existence Dichotomy**!
Given a `1/k`-expander piece `H` of order `≤ 2^h` and an even cycle `(vs, es)` in `H`
with alternating half `F ⊆ G.internalEdges H` of size `|F| ≤ L`:
EITHER there exists a cut witness `X ⊆ H` with `δ_H X ∩ F ≠ ∅` and `|δ_H X \ F| ≤ 1`,
OR `(vs, es, F)` admits a complete fault-tolerant `CycleCert` supported INSIDE `H`
with every walk of length `≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2)`! -/
theorem witness_or_cycle_certificate {G : Multigraph n m} {H : Finset (Fin n)}
    (hsub3 : ∀ v ∈ H, (G.incEdges v ∩ G.internalEdges H).card ≤ 3)
    (k h L : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hexp : IsExpanderPiece G k H) (hH_pow : H.card ≤ 2 ^ h)
    (F : Finset (Fin m)) (hFH : F ⊆ G.internalEdges H) (hF_le : F.card ≤ L) :
    (∃ X ⊆ H, (G.inducedCut H X ∩ F).Nonempty ∧ (G.inducedCut H X \ F).card ≤ 1) ∨
    (∀ e ∈ F,
      (∃ ws : List (Fin m), G.IsValidWalk F H (G.u e) (G.v e) ws ∧
        ws.length ≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2)) ∧
      (∀ f ∈ G.internalEdges H,
        ∃ ws : List (Fin m), G.IsValidWalk (insert f F) H (G.u e) (G.v e) ws ∧
          ws.length ≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2))) := by
  by_cases hwit : ∃ X ⊆ H, (G.inducedCut H X ∩ F).Nonempty ∧ (G.inducedCut H X \ F).card ≤ 1
  · exact Or.inl hwit
  · right
    push Not at hwit
    -- Helper: if `e ∈ F` and `drop ⊆ insert f F` with `drop \ F` having size `≤ 1`,
    -- then `G.u e` reaches `G.v e` in `H - drop` (otherwise `X = reachSet drop H (G.u e)` is a witness!).
    have hconn : ∀ (e : Fin m) (heF : e ∈ F) (extra : Finset (Fin m)), extra.card ≤ 1 →
        G.Reachable (F ∪ extra) H (G.u e) (G.v e) := by
      intro e heF extra hextra
      by_contra hnot
      have ⟨huH, hvH⟩ := (Finset.mem_filter.mp (hFH heF)).2
      let X := G.reachSet (F ∪ extra) H (G.u e)
      have hXH : X ⊆ H := fun w hw => isValidWalk_end_mem ((mem_reachSet_iff G (F ∪ extra) H (G.u e) w).mp hw).choose_spec
      have huX : G.u e ∈ X := (mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.u e)).mpr (reachable_refl huH)
      have hv_nX : G.v e ∉ X := fun hm => hnot ((mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.v e)).mp hm)
      have he_cut : e ∈ G.inducedCut H X ∩ F :=
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huX, hv_nX⟩⟩, hFH heF⟩, heF⟩
      -- Every edge of `δ_H X` MUST lie in `F ∪ extra` (otherwise its outside endpoint would be reachable!).
      have hcut_sub : G.inducedCut H X \ F ⊆ extra := by
        intro g hg
        have hgCut := (Finset.mem_sdiff.mp hg).1
        have hgNotF := (Finset.mem_sdiff.mp hg).2
        have hgbd := (Finset.mem_inter.mp hgCut).1
        have hgH := (Finset.mem_inter.mp hgCut).2
        have ⟨hguH, hgvH⟩ := (Finset.mem_filter.mp hgH).2
        by_contra hgNotE
        have hgNotFE : g ∉ F ∪ extra := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hgNotF h1
          · exact hgNotE h2
        rcases (Finset.mem_filter.mp hgbd).2 with ⟨hguX, hgv_nX⟩ | ⟨hgvX, hgu_nX⟩
        · have hr := (mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.u e)).mp huX
          have hru := (mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.u g)).mp hguX
          have hstep : G.Reachable (F ∪ extra) H (G.u g) (G.v g) :=
            ⟨[g], hguH, hgNotFE, incVertex_u G g, otherEnd_u G g, by rw [otherEnd_u]; exact hgvH⟩
          exact hgv_nX ((mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.v g)).mpr (reachable_trans hru hstep))
        · have hrv := (mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.v g)).mp hgvX
          have hstep : G.Reachable (F ∪ extra) H (G.v g) (G.u g) :=
            ⟨[g], hgvH, hgNotFE, incVertex_v G g, otherEnd_v G g, by rw [otherEnd_v]; exact hguH⟩
          exact hgu_nX ((mem_reachSet_iff G (F ∪ extra) H (G.u e) (G.u g)).mpr (reachable_trans hrv hstep))
      have hcard_le : (G.inducedCut H X \ F).card ≤ 1 := (Finset.card_le_card hcut_sub).trans hextra
      have hgt := hwit X hXH ⟨e, he_cut⟩
      omega
    intro e heF
    have ⟨huH, hvH⟩ := (Finset.mem_filter.mp (hFH heF)).2
    refine ⟨?_, fun f _ => ?_⟩
    · have hr := hconn e heF ∅ (by simp)
      rw [Finset.union_empty] at hr
      exact expander_fault_tolerant_diameter hsub3 k h hk hh hexp hH_pow F (L + 1) (by omega) huH hvH hr
    · have hr := hconn e heF {f} (by simp)
      have hcard_u : (F ∪ {f}).card ≤ L + 1 := (Finset.card_union_le F {f}).trans (by simp; omega)
      have hset : F ∪ {f} = insert f F := by ext g; simp
      rw [hset] at hr hcard_u
      exact expander_fault_tolerant_diameter hsub3 k h hk hh hexp hH_pow (insert f F) (L + 1) hcard_u huH hvH hr

end FaultTolerantDiameter

/-! ### 5. Lemma 2 (`lem:nest`): Nesting Across Different Cycles (Section 2.2) -/

section LemmaTwoNesting

variable {n m : ℕ}

/-- Witness cost `c_F(X) = |δ_H X \ F|`. -/
def witnessCost (G : Multigraph n m) (H : Finset (Fin n)) (F : Finset (Fin m)) (X : Finset (Fin n)) : ℕ :=
  (G.inducedCut H X \ F).card

/-- Admissibility of a witness `X ⊆ H` for alternating half `F` under the paper's dual rule
(Section 2.2, lines 523–527):
- Large piece (`|H| > 4 K`): `|X| ≤ K`;
- Small piece (`|H| ≤ 4 K`): `root ∉ X` (for a fixed common root `root ∈ H`).
Plus `δ_H X ∩ F ≠ ∅` and `c_F(X) ≤ 1`. -/
def IsAdmissibleWitness (G : Multigraph n m) (H : Finset (Fin n)) (K : ℕ) (root : Fin n)
    (F : Finset (Fin m)) (X : Finset (Fin n)) : Prop :=
  X ⊆ H ∧
  (G.inducedCut H X ∩ F).Nonempty ∧
  (G.inducedCut H X \ F).card ≤ 1 ∧
  (if 4 * K < H.card then X.card ≤ K else root ∉ X)

/-- Chosen minimal witness `X` for `(H, F)`: admissible, minimizing `(c_F(X), |X|)`
lexicographically among all admissible witnesses for `(H, F)`! -/
def IsChosenWitness (G : Multigraph n m) (H : Finset (Fin n)) (K : ℕ) (root : Fin n)
    (F : Finset (Fin m)) (X : Finset (Fin n)) : Prop :=
  IsAdmissibleWitness G H K root F X ∧
  ∀ X', IsAdmissibleWitness G H K root F X' →
    (G.inducedCut H X \ F).card < (G.inducedCut H X' \ F).card ∨
    ((G.inducedCut H X \ F).card = (G.inducedCut H X' \ F).card ∧ X.card ≤ X'.card)

/-- A vertex set `V_C` of a cycle lies wholly inside or wholly outside a set `X`
when `|δ_H X \ F| ≤ 1` and the cycle is edge-disjoint from `F` (by cut parity on a cycle:
a cycle crosses ANY cut an even number of times, so `≤ 1` forces `0` crossings!). -/
lemma cycle_wholly_inside_or_outside {G : Multigraph n m} {H : Finset (Fin n)}
    {F : Finset (Fin m)} {X : Finset (Fin n)} (hcost : (G.inducedCut H X \ F).card ≤ 1)
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleCycle vs es)
    (hvsH : ∀ v ∈ vs, v ∈ H) (hdisj : Disjoint es.toFinset F) :
    vs.toFinset ⊆ X ∨ Disjoint vs.toFinset X := by
  -- Every cycle edge crossing `X` belongs to `δ_H X \ F` (size `≤ 1`).
  -- Count crossings around the cycle: `∑_{k < L} 1[vs[k] ∈ X ≠ vs[(k+1)%L] ∈ X]` is EVEN!
  let L := es.length
  have hvl : vs.length = L := hcyc.2.1.symm
  have hL_pos : 0 < L := by have := hcyc.1; omega
  have hmod_lt : ∀ m, m % L < vs.length := fun m => hvl.symm ▸ Nat.mod_lt m hL_pos
  -- If `vs` has BOTH a vertex in `X` and a vertex outside `X`, there are AT LEAST TWO transitions around the cycle!
  by_contra hsplit
  push Not at hsplit
  obtain ⟨hnot_sub, hnot_disj⟩ := hsplit
  obtain ⟨a, ha_cyc, ha_nX⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨b, hb_cyc, hb_X⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨ia, hia⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha_cyc)
  obtain ⟨ib, hib⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb_cyc)
  have hex_out : ∃ k, ∃ (hk : k < L),
      vs.get ⟨k, by omega⟩ ∈ X ∧ vs.get ⟨(k + 1) % L, hmod_lt _⟩ ∉ X := by
    let P (t : ℕ) : Prop := vs.get ⟨(ib.val + t) % L, hmod_lt _⟩ ∉ X
    have hex : ∃ t, P t := by
      refine ⟨(ia.val + L - ib.val) % L, ?_⟩
      dsimp only [P]
      have hidx : (ib.val + (ia.val + L - ib.val) % L) % L = ia.val := by
        have hia_lt : ia.val < L := by rw [← hvl]; exact ia.isLt
        have hib_lt : ib.val < L := by rw [← hvl]; exact ib.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show ib.val + (ia.val + L - ib.val) = ia.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hia_lt]
      have hget : vs.get ⟨(ib.val + (ia.val + L - ib.val) % L) % L, hmod_lt _⟩ = a := by
        rw [← hia]; congr 1; exact Fin.ext hidx
      rw [hget]; exact ha_nX
    classical
    let t0 := Nat.find hex
    have ht0_spec : P t0 := Nat.find_spec hex
    have ht0_pos : 0 < t0 := by
      by_contra h0; have ht : t0 = 0 := by omega
      rw [ht] at ht0_spec; dsimp only [P] at ht0_spec
      have hidx : (ib.val + 0) % L = ib.val := Nat.mod_eq_of_lt (by rw [← hvl]; exact ib.isLt)
      have hget : vs.get ⟨(ib.val + 0) % L, hmod_lt _⟩ = b := by
        rw [← hib]; congr 1; exact Fin.ext hidx
      rw [hget] at ht0_spec; exact ht0_spec hb_X
    have hprev : ¬ P (t0 - 1) := Nat.find_min hex (by omega)
    dsimp only [P] at hprev ht0_spec
    push Not at hprev
    let k := (ib.val + (t0 - 1)) % L
    have hk_lt : k < L := Nat.mod_lt _ hL_pos
    have hk1 : (k + 1) % L = (ib.val + t0) % L := by
      dsimp only [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    exact ⟨k, hk_lt, hprev, by
      rw [show (⟨(k + 1) % L, hmod_lt _⟩ : Fin vs.length) = ⟨(ib.val + t0) % L, hmod_lt _⟩ from Fin.ext hk1]
      exact ht0_spec⟩
  have hex_in : ∃ k, ∃ (hk : k < L),
      vs.get ⟨k, by omega⟩ ∉ X ∧ vs.get ⟨(k + 1) % L, hmod_lt _⟩ ∈ X := by
    let P (t : ℕ) : Prop := vs.get ⟨(ia.val + t) % L, hmod_lt _⟩ ∈ X
    have hex : ∃ t, P t := by
      refine ⟨(ib.val + L - ia.val) % L, ?_⟩
      dsimp only [P]
      have hidx : (ia.val + (ib.val + L - ia.val) % L) % L = ib.val := by
        have hia_lt : ia.val < L := by rw [← hvl]; exact ia.isLt
        have hib_lt : ib.val < L := by rw [← hvl]; exact ib.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show ia.val + (ib.val + L - ia.val) = ib.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hib_lt]
      have hget : vs.get ⟨(ia.val + (ib.val + L - ia.val) % L) % L, hmod_lt _⟩ = b := by
        rw [← hib]; congr 1; exact Fin.ext hidx
      rw [hget]; exact hb_X
    classical
    let t0 := Nat.find hex
    have ht0_spec : P t0 := Nat.find_spec hex
    have ht0_pos : 0 < t0 := by
      by_contra h0; have ht : t0 = 0 := by omega
      rw [ht] at ht0_spec; dsimp only [P] at ht0_spec
      have hidx : (ia.val + 0) % L = ia.val := Nat.mod_eq_of_lt (by rw [← hvl]; exact ia.isLt)
      have hget : vs.get ⟨(ia.val + 0) % L, hmod_lt _⟩ = a := by
        rw [← hia]; congr 1; exact Fin.ext hidx
      rw [hget] at ht0_spec; exact ha_nX ht0_spec
    have hprev : ¬ P (t0 - 1) := Nat.find_min hex (by omega)
    dsimp only [P] at hprev ht0_spec
    let k := (ia.val + (t0 - 1)) % L
    have hk_lt : k < L := Nat.mod_lt _ hL_pos
    have hk1 : (k + 1) % L = (ia.val + t0) % L := by
      dsimp only [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    exact ⟨k, hk_lt, hprev, by
      rw [show (⟨(k + 1) % L, hmod_lt _⟩ : Fin vs.length) = ⟨(ia.val + t0) % L, hmod_lt _⟩ from Fin.ext hk1]
      exact ht0_spec⟩
  obtain ⟨k1, hk1, h1in, h1out⟩ := hex_out
  obtain ⟨k2, hk2, h2out, h2in⟩ := hex_in
  have hk_ne : k1 ≠ k2 := fun heq => h2out (heq ▸ h1in)
  let e1 := es.get ⟨k1, hk1⟩
  let e2 := es.get ⟨k2, hk2⟩
  have he12 : e1 ≠ e2 := fun heq =>
    hk_ne (congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.2.1 heq))
  have hmem_cut : ∀ (k : ℕ) (hk : k < L),
      ((vs.get ⟨k, by omega⟩ ∈ X ∧ vs.get ⟨(k + 1) % L, hmod_lt _⟩ ∉ X) ∨
       (vs.get ⟨k, by omega⟩ ∉ X ∧ vs.get ⟨(k + 1) % L, hmod_lt _⟩ ∈ X)) →
      es.get ⟨k, hk⟩ ∈ G.inducedCut H X \ F := by
    intro k hk hcr
    have hj := hcyc.2.2.2.2 k (by omega) hk
    have hmod_eq : (⟨(k + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
        ⟨(k + 1) % L, hmod_lt _⟩ := Fin.ext (by dsimp only; exact congrArg (fun x => (k + 1) % x) hvl)
    rw [hmod_eq] at hj
    have hv1H := hvsH _ (List.get_mem vs ⟨k, by omega⟩)
    have hv2H := hvsH _ (List.get_mem vs ⟨(k + 1) % L, hmod_lt _⟩)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.get_mem es ⟨k, hk⟩))⟩
    · rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩
      · exact Or.inr ⟨hv.symm ▸ h2, hu.symm ▸ h1⟩
      · exact Or.inr ⟨hv.symm ▸ h1, hu.symm ▸ h2⟩
      · exact Or.inl ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩
    · rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> [exact ⟨hu.symm ▸ hv1H, hv.symm ▸ hv2H⟩; exact ⟨hu.symm ▸ hv2H, hv.symm ▸ hv1H⟩]
  have he1_m := hmem_cut k1 hk1 (Or.inl ⟨h1in, h1out⟩)
  have he2_m := hmem_cut k2 hk2 (Or.inr ⟨h2out, h2in⟩)
  exact he12 (Finset.card_le_one.mp hcost e1 he1_m e2 he2_m)

/-- **Lemma 2 (`lem:nest` — Nesting Across Different Cycles, Section 2.2, lines 532–567)**!
Let `X` and `Y` be chosen minimal witnesses for two vertex-disjoint cycles `C_i` (half `F_i`)
and `C_j` (half `F_j`) inside a `1/k`-expander piece `H` (where `k * (L / 2 + 1) ≤ K`, ensuring
any shore of cost `≤ 1` and size `≤ 2 K < |H| / 2` in a large piece has size `≤ K`!).
Then:
1. If `V(C_j) ⊆ X`, then **`Y ⊂ X`** (strict containment!), AND
2. If `¬(V(C_j) ⊆ X)` and `¬(V(C_i) ⊆ Y)`, then **`Disjoint X Y`**! -/
theorem lem_nest_different_cycles {G : Multigraph n m} {H : Finset (Fin n)}
    {L_bound k K : ℕ} {root : Fin n}
    (hexp : IsExpanderPiece G k H)
    (hK_bound : ∀ F : Finset (Fin m), F.card ≤ L_bound / 2 → k * (F.card + 1) ≤ K)
    {Vi Vj : Finset (Fin n)} {Fi Fj : Finset (Fin m)}
    (hViH : Vi ⊆ H) (hVjH : Vj ⊆ H)
    (hFi_sub : Fi ⊆ G.internalEdges Vi) (hFj_sub : Fj ⊆ G.internalEdges Vj)
    (hFi_le : Fi.card ≤ L_bound / 2) (hFj_le : Fj.card ≤ L_bound / 2)
    (_hV_disj : Disjoint Vi Vj)
    {X Y : Finset (Fin n)}
    (hX : IsChosenWitness G H K root Fi X)
    (hY : IsChosenWitness G H K root Fj Y)
    (hVj_whole : Vj ⊆ X ∨ Disjoint Vj X)
    (hVi_whole : Vi ⊆ Y ∨ Disjoint Vi Y) :
    (Vj ⊆ X → Y ⊂ X) ∧
    (¬ Vj ⊆ X → ¬ Vi ⊆ Y → Disjoint X Y) := by
  have hXH : X ⊆ H := hX.1.1
  have hYH : Y ⊆ H := hY.1.1
  -- Key helper: `δ_H S ∩ F` only depends on `S ∩ V_C` (and `S ∩ V_C` vs `V_C \ S` have the SAME intersection with `F`!).
  have hcutF_eq_of_same : ∀ {V_C : Finset (Fin n)} {F : Finset (Fin m)}
      (_hVC : V_C ⊆ H) (hF : F ⊆ G.internalEdges V_C) (S₁ S₂ : Finset (Fin n)),
      (S₁ ∩ V_C = S₂ ∩ V_C ∨ S₁ ∩ V_C = V_C \ S₂) →
      G.inducedCut H S₁ ∩ F = G.inducedCut H S₂ ∩ F := by
    intro V_C F hVC hF S₁ S₂ hrel
    ext e
    simp only [Finset.mem_inter, Multigraph.inducedCut, Multigraph.bd, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor <;> rintro ⟨⟨hcr, heH⟩, heF⟩
    · refine ⟨⟨?_, heH⟩, heF⟩
      have ⟨huV, hvV⟩ := (Finset.mem_filter.mp (hF heF)).2
      rcases hrel with heq | hcompl
      · have hiff : ∀ z ∈ V_C, z ∈ S₁ ↔ z ∈ S₂ := fun z hz => by
          have := Finset.ext_iff.mp heq z
          simp only [Finset.mem_inter, hz, and_true] at this; exact this
        rw [← hiff _ huV, ← hiff _ hvV]; exact hcr
      · have hiff : ∀ z ∈ V_C, z ∈ S₁ ↔ z ∉ S₂ := fun z hz => by
          have := Finset.ext_iff.mp hcompl z
          simp only [Finset.mem_inter, Finset.mem_sdiff, hz, and_true, true_and] at this; exact this
        rw [hiff _ huV, hiff _ hvV] at hcr
        rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨not_not.mp h2, h1⟩
        · exact Or.inl ⟨not_not.mp h2, h1⟩
    · refine ⟨⟨?_, heH⟩, heF⟩
      have ⟨huV, hvV⟩ := (Finset.mem_filter.mp (hF heF)).2
      rcases hrel with heq | hcompl
      · have hiff : ∀ z ∈ V_C, z ∈ S₁ ↔ z ∈ S₂ := fun z hz => by
          have := Finset.ext_iff.mp heq z
          simp only [Finset.mem_inter, hz, and_true] at this; exact this
        rw [hiff _ huV, hiff _ hvV]; exact hcr
      · have hiff : ∀ z ∈ V_C, z ∈ S₁ ↔ z ∉ S₂ := fun z hz => by
          have := Finset.ext_iff.mp hcompl z
          simp only [Finset.mem_inter, Finset.mem_sdiff, hz, and_true, true_and] at this; exact this
        rw [hiff _ huV, hiff _ hvV]
        rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, not_not.mpr h1⟩
        · exact Or.inl ⟨h2, not_not.mpr h1⟩
  -- Helper: admissibility of any `S ⊆ H` whose cut meets `F` with `c_F(S) ≤ 1` and `|S| ≤ 2 K` (large) or `root ∉ S` (small)!
  have hadm_of_small : ∀ {F : Finset (Fin m)} (hFle : F.card ≤ L_bound / 2) {S : Finset (Fin n)}
      (hSH : S ⊆ H) (hne : (G.inducedCut H S ∩ F).Nonempty) (hc : (G.inducedCut H S \ F).card ≤ 1)
      (hrule : if 4 * K < H.card then S.card ≤ 2 * K else root ∉ S),
      IsAdmissibleWitness G H K root F S := by
    intro F hFle S hSH hne hc hrule
    refine ⟨hSH, hne, hc, ?_⟩
    split_ifs with hlg
    · simp only [hlg, ↓reduceIte] at hrule
      have hexpS := hexp S hSH
      have hcomp : S.card + (H \ S).card = H.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hSH
      have hmin : min S.card (H \ S).card = S.card := min_eq_left (by omega)
      rw [hmin] at hexpS
      have hcut_le : (G.inducedCut H S).card ≤ F.card + 1 := by
        have hpart := Finset.card_sdiff_add_card_inter (G.inducedCut H S) F
        have hinter : (G.inducedCut H S ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hk_le : k * (G.inducedCut H S).card ≤ K :=
        (Nat.mul_le_mul_left k hcut_le).trans (hK_bound F hFle)
      omega
    · simp only [hlg, ↓reduceIte] at hrule
      exact hrule
  -- Cost-sum inequality helper: if `|δ_H A| + |δ_H B| ≤ |δ_H X| + |δ_H Y|` AND
  -- `δ_H A ∩ Fi = δ_H X ∩ Fi` and `δ_H B ∩ Fj = δ_H Y ∩ Fj`, then `c_{Fi}(A) + c_{Fj}(B) ≤ c_{Fi}(X) + c_{Fj}(Y)`,
  -- AND BOTH `A` and `B` must be admissible with EQUAL cost (`c(A) = c(X), c(B) = c(Y)`)!
  have hcost_eq_both : ∀ (A B : Finset (Fin n)),
      A ⊆ H → B ⊆ H →
      (G.inducedCut H A).card + (G.inducedCut H B).card ≤
        (G.inducedCut H X).card + (G.inducedCut H Y).card →
      G.inducedCut H A ∩ Fi = G.inducedCut H X ∩ Fi →
      G.inducedCut H B ∩ Fj = G.inducedCut H Y ∩ Fj →
      (if 4 * K < H.card then A.card ≤ 2 * K else root ∉ A) →
      (if 4 * K < H.card then B.card ≤ 2 * K else root ∉ B) →
      IsAdmissibleWitness G H K root Fi A ∧ IsAdmissibleWitness G H K root Fj B ∧
      (G.inducedCut H A \ Fi).card = (G.inducedCut H X \ Fi).card ∧
      (G.inducedCut H B \ Fj).card = (G.inducedCut H Y \ Fj).card := by
    intro A B hAH hBH hsum_le hAi hBj hruleA hruleB
    have hsplitA := Finset.card_sdiff_add_card_inter (G.inducedCut H A) Fi
    have hsplitX := Finset.card_sdiff_add_card_inter (G.inducedCut H X) Fi
    have hsplitB := Finset.card_sdiff_add_card_inter (G.inducedCut H B) Fj
    have hsplitY := Finset.card_sdiff_add_card_inter (G.inducedCut H Y) Fj
    have hcost_sum : (G.inducedCut H A \ Fi).card + (G.inducedCut H B \ Fj).card ≤
        (G.inducedCut H X \ Fi).card + (G.inducedCut H Y \ Fj).card := by
      rw [hAi] at hsplitA; rw [hBj] at hsplitB; omega
    have hcX : (G.inducedCut H X \ Fi).card ≤ 1 := hX.1.2.2.1
    have hcY : (G.inducedCut H Y \ Fj).card ≤ 1 := hY.1.2.2.1
    have hneA : (G.inducedCut H A ∩ Fi).Nonempty := hAi ▸ hX.1.2.1
    have hneB : (G.inducedCut H B ∩ Fj).Nonempty := hBj ▸ hY.1.2.1
    -- Neither cost can be `≥ 2` (since if `c(A) ≥ 2`, then `c(X) = c(Y) = 1` and `c(B) = 0`,
    -- making `B` admissible with `c(B) = 0 < 1 = c(Y)`, contradicting minimality of `Y`!).
    have hcA_le1 : (G.inducedCut H A \ Fi).card ≤ 1 := by
      by_contra hgt
      have hcB0 : (G.inducedCut H B \ Fj).card = 0 := by omega
      have hBadm := hadm_of_small hFj_le hBH hneB (by omega) hruleB
      have hminY := hY.2 B hBadm
      omega
    have hcB_le1 : (G.inducedCut H B \ Fj).card ≤ 1 := by
      by_contra hgt
      have hcA0 : (G.inducedCut H A \ Fi).card = 0 := by omega
      have hAadm := hadm_of_small hFi_le hAH hneA (by omega) hruleA
      have hminX := hX.2 A hAadm
      omega
    have hAadm := hadm_of_small hFi_le hAH hneA hcA_le1 hruleA
    have hBadm := hadm_of_small hFj_le hBH hneB hcB_le1 hruleB
    have hminX := hX.2 A hAadm
    have hminY := hY.2 B hBadm
    have hgeA : (G.inducedCut H X \ Fi).card ≤ (G.inducedCut H A \ Fi).card := by rcases hminX with h | ⟨h, _⟩ <;> omega
    have hgeB : (G.inducedCut H Y \ Fj).card ≤ (G.inducedCut H B \ Fj).card := by rcases hminY with h | ⟨h, _⟩ <;> omega
    exact ⟨hAadm, hBadm, by omega, by omega⟩
  -- Row 2 excluded first: `¬ (Vj ⊆ X ∧ Vi ⊆ Y)`!
  have hnot_both : ¬ (Vj ⊆ X ∧ Vi ⊆ Y) := by
    rintro ⟨hVjX, hViY⟩
    -- Assign `A = Y \ X` to `i` and `B = X \ Y` to `j` (Row 2 of uncrossing table)!
    have hAi : G.inducedCut H (Y \ X) ∩ Fi = G.inducedCut H X ∩ Fi := by
      refine hcutF_eq_of_same hViH hFi_sub (Y \ X) X (Or.inr ?_)
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, hzX⟩, hzVi⟩; exact ⟨hzVi, hzX⟩
      · rintro ⟨hzVi, hzX⟩; exact ⟨⟨hViY hzVi, hzX⟩, hzVi⟩
    have hBj : G.inducedCut H (X \ Y) ∩ Fj = G.inducedCut H Y ∩ Fj := by
      refine hcutF_eq_of_same hVjH hFj_sub (X \ Y) Y (Or.inr ?_)
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, hzY⟩, hzVj⟩; exact ⟨hzVj, hzY⟩
      · rintro ⟨hzVj, hzY⟩; exact ⟨⟨hVjX hzVj, hzY⟩, hzVj⟩
    have hpos_le := inducedCut_posimodular G H Y X
    have hruleA : if 4 * K < H.card then (Y \ X).card ≤ 2 * K else root ∉ Y \ X := by
      split_ifs with hlg
      · have hle : (Y \ X).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
        have hYK := hY.1.2.2.2; simp only [hlg, ↓reduceIte] at hYK; omega
      · have hYr := hY.1.2.2.2; simp only [hlg, ↓reduceIte] at hYr
        exact fun hm => hYr (Finset.mem_sdiff.mp hm).1
    have hruleB : if 4 * K < H.card then (X \ Y).card ≤ 2 * K else root ∉ X \ Y := by
      split_ifs with hlg
      · have hle : (X \ Y).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
        have hXK := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXK; omega
      · have hXr := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXr
        exact fun hm => hXr (Finset.mem_sdiff.mp hm).1
    obtain ⟨hAadm, hBadm, hcA, hcB⟩ := hcost_eq_both (Y \ X) (X \ Y)
      (Finset.sdiff_subset.trans hYH) (Finset.sdiff_subset.trans hXH)
      (by omega) hAi hBj hruleA hruleB
    have hleX : X.card ≤ (Y \ X).card := by rcases hX.2 (Y \ X) hAadm with h | ⟨_, h⟩ <;> omega
    have hleY : Y.card ≤ (X \ Y).card := by rcases hY.2 (X \ Y) hBadm with h | ⟨_, h⟩ <;> omega
    -- Yet `(X \ Y).card + (X ∩ Y).card = X.card` and `(Y \ X).card + (X ∩ Y).card = Y.card`,
    -- and `X ∩ Y` is NONEMPTY because `Y` splits `Fj ⊆ E(Vj)` (so `Y ∩ Vj ≠ ∅`, hence `Y ∩ X ≠ ∅`)!
    have hXY_ne : (X ∩ Y).Nonempty := by
      obtain ⟨e, he⟩ := hY.1.2.1
      have heFj := (Finset.mem_inter.mp he).2
      have hebd := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1).2
      have ⟨huV, hvV⟩ := (Finset.mem_filter.mp (hFj_sub heFj)).2
      rcases hebd with ⟨huY, _⟩ | ⟨hvY, _⟩
      · exact ⟨G.u e, Finset.mem_inter.mpr ⟨hVjX huV, huY⟩⟩
      · exact ⟨G.v e, Finset.mem_inter.mpr ⟨hVjX hvV, hvY⟩⟩
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2
    have hpos : 0 < (X ∩ Y).card := Finset.card_pos.mpr hXY_ne
    omega
  constructor
  · -- Part 1: `Vj ⊆ X → Y ⊂ X` (Row 3: `A = X ∪ Y`, `B = X ∩ Y`)!
    intro hVjX
    have hVi_disjY : Disjoint Vi Y := by
      rcases hVi_whole with hViY | hdisj
      · exact absurd ⟨hVjX, hViY⟩ hnot_both
      · exact hdisj
    have hAi : G.inducedCut H (X ∪ Y) ∩ Fi = G.inducedCut H X ∩ Fi := by
      refine hcutF_eq_of_same hViH hFi_sub (X ∪ Y) X (Or.inl ?_)
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hzX | hzY, hzVi⟩
        · exact ⟨hzX, hzVi⟩
        · exact absurd hzY (Finset.disjoint_left.mp hVi_disjY hzVi)
      · rintro ⟨hzX, hzVi⟩; exact ⟨Or.inl hzX, hzVi⟩
    have hBj : G.inducedCut H (X ∩ Y) ∩ Fj = G.inducedCut H Y ∩ Fj := by
      refine hcutF_eq_of_same hVjH hFj_sub (X ∩ Y) Y (Or.inl ?_)
      ext z; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨_, hzY⟩, hzVj⟩; exact ⟨hzY, hzVj⟩
      · rintro ⟨hzY, hzVj⟩; exact ⟨⟨hVjX hzVj, hzY⟩, hzVj⟩
    have hsub_le := inducedCut_submodular G H X Y
    have hruleA : if 4 * K < H.card then (X ∪ Y).card ≤ 2 * K else root ∉ X ∪ Y := by
      split_ifs with hlg
      · have hXK := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXK
        have hYK := hY.1.2.2.2; simp only [hlg, ↓reduceIte] at hYK
        have := Finset.card_union_le X Y; omega
      · have hXr := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXr
        have hYr := hY.1.2.2.2; simp only [hlg, ↓reduceIte] at hYr
        simp [hXr, hYr]
    have hruleB : if 4 * K < H.card then (X ∩ Y).card ≤ 2 * K else root ∉ X ∩ Y := by
      split_ifs with hlg
      · have hXK := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXK
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := X) (s₂ := Y)); omega
      · have hXr := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXr
        exact fun hm => hXr (Finset.mem_inter.mp hm).1
    obtain ⟨_, hBadm, _, hcB⟩ := hcost_eq_both (X ∪ Y) (X ∩ Y)
      (Finset.union_subset hXH hYH) (Finset.inter_subset_left.trans hXH)
      (by omega) hAi hBj hruleA hruleB
    have hleY : Y.card ≤ (X ∩ Y).card := by rcases hY.2 (X ∩ Y) hBadm with h | ⟨_, h⟩ <;> omega
    have hY_eq : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hleY
    have hY_sub_X : Y ⊆ X := fun z hz => (Finset.mem_inter.mp (hY_eq.symm ▸ hz)).1
    -- Strictness: `Y` splits `Fj ⊆ E(Vj)`, so some vertex of `Vj ⊆ X` lies OUTSIDE `Y`!
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hY_sub_X, fun heq => ?_⟩
    obtain ⟨e, he⟩ := hY.1.2.1
    have heFj := (Finset.mem_inter.mp he).2
    have hebd := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1).2
    have ⟨huV, hvV⟩ := (Finset.mem_filter.mp (hFj_sub heFj)).2
    rcases hebd with ⟨_, hnv⟩ | ⟨_, hnu⟩
    · exact hnv (heq ▸ hVjX hvV)
    · exact hnu (heq ▸ hVjX huV)
  · -- Part 2: `¬ Vj ⊆ X → ¬ Vi ⊆ Y → Disjoint X Y` (Row 1: `A = X \ Y`, `B = Y \ X`)!
    intro hnotVj hnotVi
    have hVj_disjX : Disjoint Vj X := hVj_whole.resolve_left hnotVj
    have hVi_disjY : Disjoint Vi Y := hVi_whole.resolve_left hnotVi
    have hAi : G.inducedCut H (X \ Y) ∩ Fi = G.inducedCut H X ∩ Fi := by
      refine hcutF_eq_of_same hViH hFi_sub (X \ Y) X (Or.inl ?_)
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hzX, _⟩, hzVi⟩; exact ⟨hzX, hzVi⟩
      · rintro ⟨hzX, hzVi⟩; exact ⟨⟨hzX, Finset.disjoint_left.mp hVi_disjY hzVi⟩, hzVi⟩
    have hBj : G.inducedCut H (Y \ X) ∩ Fj = G.inducedCut H Y ∩ Fj := by
      refine hcutF_eq_of_same hVjH hFj_sub (Y \ X) Y (Or.inl ?_)
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hzY, _⟩, hzVj⟩; exact ⟨hzY, hzVj⟩
      · rintro ⟨hzY, hzVj⟩; exact ⟨⟨hzY, Finset.disjoint_left.mp hVj_disjX hzVj⟩, hzVj⟩
    have hpos_le := inducedCut_posimodular G H X Y
    have hruleA : if 4 * K < H.card then (X \ Y).card ≤ 2 * K else root ∉ X \ Y := by
      split_ifs with hlg
      · have hXK := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXK
        have := Finset.card_le_card (Finset.sdiff_subset (s := X) (t := Y)); omega
      · have hXr := hX.1.2.2.2; simp only [hlg, ↓reduceIte] at hXr
        exact fun hm => hXr (Finset.mem_sdiff.mp hm).1
    have hruleB : if 4 * K < H.card then (Y \ X).card ≤ 2 * K else root ∉ Y \ X := by
      split_ifs with hlg
      · have hYK := hY.1.2.2.2; simp only [hlg, ↓reduceIte] at hYK
        have := Finset.card_le_card (Finset.sdiff_subset (s := Y) (t := X)); omega
      · have hYr := hY.1.2.2.2; simp only [hlg, ↓reduceIte] at hYr
        exact fun hm => hYr (Finset.mem_sdiff.mp hm).1
    obtain ⟨hAadm, hBadm, hcA, hcB⟩ := hcost_eq_both (X \ Y) (Y \ X)
      (Finset.sdiff_subset.trans hXH) (Finset.sdiff_subset.trans hYH)
      hpos_le hAi hBj hruleA hruleB
    have hleX : X.card ≤ (X \ Y).card := by rcases hX.2 (X \ Y) hAadm with h | ⟨_, h⟩ <;> omega
    have h1 := Finset.card_sdiff_add_card_inter X Y
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

end LemmaTwoNesting

end PetersenNC
