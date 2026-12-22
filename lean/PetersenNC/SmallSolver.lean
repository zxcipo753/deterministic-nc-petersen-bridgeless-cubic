module

public import PetersenNC.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# PetersenNC.SmallSolver

Section 1.1 & Section 1.2 (local matching existence):
- Tutte–Berge upper bound on arbitrary loopless multigraphs (`tutte_berge_multigraph`),
- Full Tutte's 1-factor theorem (sufficiency) via Lovász's involution-orbit proof
  (`tutte_sufficiency_multigraph`),
- Prescribed-edge Tutte inequality `3 o(J - S) ≤ 3 |S| + 4` and unconditional
  prescribed-edge & forbidden-edge Petersen theorems (`petersen_prescribed_edge`,
  `petersen_forbidden_edge`),
- 3-port shore Tutte inequality and existence of all three 1-port interior matchings,
- 2-port shore existence of both 0-port and 2-port interior matchings.
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

/-- Parity helper: for any finite family `F` of finite sets, the sum of their cardinalities
has the same parity as the number of odd-cardinality sets in `F`. -/
lemma sum_card_mod_two_eq_odd_filter {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) :
    (∑ C ∈ F, C.card) % 2 = (F.filter (fun C => Odd C.card)).card % 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert A S hA ih =>
      rw [Finset.sum_insert hA, Finset.filter_insert]
      by_cases ho : Odd A.card
      · simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem (fun hm => hA (Finset.mem_filter.mp hm).1)]
        rcases ho with ⟨k, hk⟩
        omega
      · simp only [ho, ↓reduceIte]
        have hev : Even A.card := Nat.not_odd_iff_even.mp ho
        rcases hev with ⟨k, hk⟩
        omega

section TutteBerge

variable {n m : ℕ}

/-- Handshaking identity for an arbitrary matching `M` on a vertex subset `C`:
`∑_{x ∈ C} deg_M(x) = 2 |M ∩ E(G[C])| + |M ∩ δ(C)|`. -/
lemma matching_deg_sum_on (G : Multigraph n m) (M : Finset (Fin m)) (C : Finset (Fin n)) :
    ∑ x ∈ C, (M.filter (fun e => G.incVertex e x)).card =
      2 * (M ∩ G.internalEdges C).card + (M ∩ G.bd C).card := by
  have h1 : ∑ x ∈ C, (M.filter (fun e => G.incVertex e x)).card =
      ∑ e ∈ M, (C.filter (fun x => G.incVertex e x)).card := by
    calc ∑ x ∈ C, (M.filter (fun e => G.incVertex e x)).card
        = ∑ x ∈ C, ∑ e ∈ M, if G.incVertex e x then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
      _ = ∑ e ∈ M, ∑ x ∈ C, if G.incVertex e x then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ M, (C.filter (fun x => G.incVertex e x)).card :=
          Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
  rw [h1]
  calc ∑ e ∈ M, (C.filter (fun x => G.incVertex e x)).card
      = ∑ e ∈ M, ((if e ∈ G.internalEdges C then 2 else 0) + (if e ∈ G.bd C then 1 else 0)) :=
        Finset.sum_congr rfl fun e _ => edge_endpoint_count_in G C e
    _ = (∑ e ∈ M, if e ∈ G.internalEdges C then 2 else 0) +
        (∑ e ∈ M, if e ∈ G.bd C then 1 else 0) := Finset.sum_add_distrib
    _ = 2 * (M ∩ G.internalEdges C).card + (M ∩ G.bd C).card := by
        simp [Finset.sum_ite_mem, mul_comm]

/-- For a matching `M`, `∑_{x ∈ Fin n} deg_M(x) = 2 |M|`. -/
lemma matching_deg_sum_univ (G : Multigraph n m) (M : Finset (Fin m)) :
    ∑ x : Fin n, (M.filter (fun e => G.incVertex e x)).card = 2 * M.card := by
  have h := matching_deg_sum_on G M Finset.univ
  have hint : M ∩ G.internalEdges Finset.univ = M := by
    ext e; simp [Multigraph.internalEdges]
  rw [hint, bd_univ, Finset.inter_empty, Finset.card_empty] at h
  omega

/-- Every edge of `δ_G(C)` for a component `C` of `G - S` has its outside endpoint in `S`. -/
lemma comp_bd_other_in_S {G : Multigraph n m} {S C : Finset (Fin n)}
    (hC : C ∈ G.components ∅ (Finset.univ \ S)) {e : Fin m} (he : e ∈ G.bd C) :
    (G.u e ∈ C ∧ G.v e ∈ S) ∨ (G.v e ∈ C ∧ G.u e ∈ S) := by
  simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · left; refine ⟨hu, ?_⟩
    by_contra hnot
    have hallow : G.v e ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    exact hv (component_no_edge_in_allow hC (Finset.notMem_empty e) hu hallow)
  · right; refine ⟨hv, ?_⟩
    by_contra hnot
    have hallow : G.u e ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    have hreach : G.Reachable ∅ (Finset.univ \ S) x (G.u e) := by
      refine reachable_trans ((mem_reachSet_iff G ∅ (Finset.univ \ S) x (G.v e)).mp hv) ?_
      refine ⟨[e], reachSet_subset_allow G ∅ (Finset.univ \ S) x hv,
        Finset.notMem_empty e, incVertex_v G e, ?_⟩
      rw [otherEnd_v]
      exact ⟨rfl, hallow⟩
    exact hu ((mem_reachSet_iff G ∅ (Finset.univ \ S) x (G.u e)).mpr hreach)

/-- Tutte–Berge upper bound on any loopless multigraph:
`o(G - S) + 2 |M| ≤ n + |S|` for every matching `M` and vertex set `S`. -/
theorem tutte_berge_multigraph (G : Multigraph n m) (M : Finset (Fin m))
    (hM : G.IsMatching M) (S : Finset (Fin n)) :
    G.oddCompCount S + 2 * M.card ≤ n + S.card := by
  let OC := (G.components ∅ (Finset.univ \ S)).filter (fun C => Odd C.card)
  let free : Fin n → Prop := fun x => (M.filter (fun e => G.incVertex e x)).card = 0
  have hC_ge : ∀ C ∈ OC, 1 ≤ (C.filter free).card + (M ∩ G.bd C).card := by
    intro C hC
    have hodd : Odd C.card := (Finset.mem_filter.mp hC).2
    have hdeg := matching_deg_sum_on G M C
    have hfree_sum : (C.filter free).card + ∑ x ∈ C, (M.filter (fun e => G.incVertex e x)).card =
        C.card := by
      calc (C.filter free).card + ∑ x ∈ C, (M.filter (fun e => G.incVertex e x)).card
          = (∑ x ∈ C, if free x then 1 else 0) +
              ∑ x ∈ C, (M.filter (fun e => G.incVertex e x)).card := by
            rw [Finset.card_filter]
        _ = ∑ x ∈ C, ((if free x then 1 else 0) + (M.filter (fun e => G.incVertex e x)).card) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ _x ∈ C, 1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hle := hM x
            dsimp only [free]
            split_ifs with h0 <;> omega
        _ = C.card := by simp
    rcases hodd with ⟨k, hk⟩
    omega
  have hdisj : Set.PairwiseDisjoint (OC : Set (Finset (Fin n))) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact components_pairwise_disjoint G ∅ (Finset.univ \ S) C₁
      (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hne
  have hfree_le : ∑ C ∈ OC, (C.filter free).card ≤ (Finset.univ.filter free).card := by
    have hdisj_f : Set.PairwiseDisjoint (OC : Set (Finset (Fin n))) (fun C => C.filter free) := by
      intro C₁ hC₁ C₂ hC₂ hne
      exact (hdisj hC₁ hC₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisj_f]
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_biUnion.mp hx with ⟨C, _, hxC⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxC).2⟩
  have hfree_univ : (Finset.univ.filter free).card + 2 * M.card = n := by
    have hsum := matching_deg_sum_univ G M
    have htot : (Finset.univ.filter free).card +
        ∑ x : Fin n, (M.filter (fun e => G.incVertex e x)).card = n := by
      calc (Finset.univ.filter free).card +
            ∑ x : Fin n, (M.filter (fun e => G.incVertex e x)).card
          = (∑ x : Fin n, if free x then 1 else 0) +
              ∑ x : Fin n, (M.filter (fun e => G.incVertex e x)).card := by
            rw [Finset.card_filter]
        _ = ∑ x : Fin n, ((if free x then 1 else 0) +
              (M.filter (fun e => G.incVertex e x)).card) := (Finset.sum_add_distrib).symm
        _ = ∑ _x : Fin n, 1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hle := hM x
            dsimp only [free]
            split_ifs with h0 <;> omega
        _ = n := by simp
    omega
  have hbd_disj : Set.PairwiseDisjoint (OC : Set (Finset (Fin n))) (fun C => M ∩ G.bd C) := by
    intro C₁ hC₁ C₂ hC₂ hne
    show Disjoint (M ∩ G.bd C₁) (M ∩ G.bd C₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := comp_bd_other_in_S (Finset.mem_filter.mp hC₁).1 (Finset.mem_inter.mp he₁).2
    have h2 := comp_bd_other_in_S (Finset.mem_filter.mp hC₂).1 (Finset.mem_inter.mp he₂).2
    have hC₁S : Disjoint C₁ S := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨x, _, rfl⟩
      exact Finset.disjoint_left.mpr fun v hv hvS =>
        (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ S) x hv)).2 hvS
    have hC₂S : Disjoint C₂ S := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨x, _, rfl⟩
      exact Finset.disjoint_left.mpr fun v hv hvS =>
        (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ S) x hv)).2 hvS
    have h12 : Disjoint C₁ C₂ := hdisj hC₁ hC₂ hne
    rcases h1 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
    · exact Finset.disjoint_left.mp h12 hu1 hu2
    · exact Finset.disjoint_left.mp hC₁S hu1 hu2
    · exact Finset.disjoint_left.mp hC₂S hu2 hu1
    · exact Finset.disjoint_left.mp h12 hv1 hv2
  let E_out := OC.biUnion (fun C => M ∩ G.bd C)
  have hE_out_card : ∑ C ∈ OC, (M ∩ G.bd C).card = E_out.card :=
    (Finset.card_biUnion hbd_disj).symm
  have hE_out_le_S : E_out.card ≤ S.card := by
    let hitS : Fin m → Fin n := fun e => if G.u e ∈ S then G.u e else G.v e
    have hmaps : ∀ e ∈ E_out, hitS e ∈ S ∧ e ∈ M ∧ G.incVertex e (hitS e) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
      rcases Finset.mem_inter.mp heC with ⟨heM, hebd⟩
      have hother := comp_bd_other_in_S (Finset.mem_filter.mp hC).1 hebd
      dsimp only [hitS]
      rcases hother with ⟨_, hvS⟩ | ⟨_, huS⟩
      · by_cases huS : G.u e ∈ S
        · simp [huS, heM, incVertex_u]
        · simp [huS, hvS, heM, incVertex_v]
      · simp [huS, heM, incVertex_u]
    have hinj : Set.InjOn hitS (E_out : Set (Fin m)) := by
      intro e₁ he₁ e₂ he₂ heq
      have ⟨_, hM₁, hinc₁⟩ := hmaps e₁ he₁
      have ⟨_, hM₂, hinc₂⟩ := hmaps e₂ he₂
      rw [heq] at hinc₁
      have hle := hM (hitS e₂)
      have h1 : e₁ ∈ M.filter (fun e => G.incVertex e (hitS e₂)) :=
        Finset.mem_filter.mpr ⟨hM₁, hinc₁⟩
      have h2 : e₂ ∈ M.filter (fun e => G.incVertex e (hitS e₂)) :=
        Finset.mem_filter.mpr ⟨hM₂, hinc₂⟩
      exact Finset.card_le_one.mp hle e₁ h1 e₂ h2
    calc E_out.card = (E_out.image hitS).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
          exact (hmaps e he).1
  have hsum_ge : OC.card ≤ ∑ C ∈ OC, ((C.filter free).card + (M ∩ G.bd C).card) := by
    calc OC.card = ∑ _C ∈ OC, 1 := by simp
      _ ≤ ∑ C ∈ OC, ((C.filter free).card + (M ∩ G.bd C).card) :=
        Finset.sum_le_sum hC_ge
  rw [Finset.sum_add_distrib, hE_out_card] at hsum_ge
  have hoc_eq : G.oddCompCount S = OC.card := rfl
  omega

end TutteBerge

/-! ### Full Tutte's Theorem (Sufficiency) via Lovász's Involution-Orbit Proof -/

section TutteSufficiency

open scoped Classical in
/-- A perfect matching of a simple graph represented as a fixed-point-free involution. -/
def HasPMInvolution {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, (∀ x, H.Adj x (f x)) ∧ (∀ x, f (f x) = x)

/-- Simple walk validity inside `allow`. -/
def SGWalk {n : ℕ} (H : SimpleGraph (Fin n)) (allow : Finset (Fin n)) :
    Fin n → Fin n → ℕ → Prop
  | a, b, 0 => a = b ∧ a ∈ allow
  | a, b, k + 1 => a ∈ allow ∧ ∃ c ∈ allow, H.Adj a c ∧ SGWalk H allow c b k

lemma sgWalk_trans {n : ℕ} {H : SimpleGraph (Fin n)} {allow : Finset (Fin n)}
    {a b c : Fin n} {k₁ k₂ : ℕ}
    (h₁ : SGWalk H allow a b k₁) (h₂ : SGWalk H allow b c k₂) :
    SGWalk H allow a c (k₁ + k₂) := by
  induction k₁ generalizing a with
  | zero =>
      rcases h₁ with ⟨rfl, _⟩
      simpa using h₂
  | succ k₁ ih =>
      rcases h₁ with ⟨ha, d, hd, had, hrest⟩
      rw [Nat.succ_add]
      exact ⟨ha, d, hd, had, ih hrest⟩

lemma sgWalk_symm {n : ℕ} {H : SimpleGraph (Fin n)} {allow : Finset (Fin n)}
    {a b : Fin n} {k : ℕ} (h : SGWalk H allow a b k) :
    SGWalk H allow b a k := by
  induction k generalizing a with
  | zero =>
      rcases h with ⟨rfl, ha⟩
      exact ⟨rfl, ha⟩
  | succ k ih =>
      rcases h with ⟨ha, c, hc, hac, hrest⟩
      have h1 : SGWalk H allow b c k := ih hrest
      have h2 : SGWalk H allow c a 1 := ⟨hc, a, ha, hac.symm, rfl, ha⟩
      simpa using sgWalk_trans h1 h2

lemma sgWalk_end_mem {n : ℕ} {H : SimpleGraph (Fin n)} {allow : Finset (Fin n)}
    {a b : Fin n} {k : ℕ} (h : SGWalk H allow a b k) : b ∈ allow := by
  induction k generalizing a with
  | zero => exact h.1 ▸ h.2
  | succ k ih =>
      rcases h with ⟨_, _, _, _, hrest⟩
      exact ih hrest

/-- Reachable component of `x` in `H[allow]` (defined directly via `SGWalk`, avoiding
any `DecidableRel` instance diamond inside the Lovász proof). -/
noncomputable def sgReachSet {n : ℕ} (H : SimpleGraph (Fin n))
    (allow : Finset (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical
  exact allow.filter (fun y => ∃ k, SGWalk H allow x y k)

noncomputable def sgComponents {n : ℕ} (H : SimpleGraph (Fin n))
    (allow : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  allow.image (sgReachSet H allow)

noncomputable def sgOddCompCount {n : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : ℕ := by
  classical
  exact ((sgComponents H (Finset.univ \ S)).filter (fun C => Odd C.card)).card

lemma mem_sgReachSet_iff {n : ℕ} (H : SimpleGraph (Fin n))
    (allow : Finset (Fin n)) (x y : Fin n) :
    y ∈ sgReachSet H allow x ↔ ∃ k, SGWalk H allow x y k := by
  classical
  simp only [sgReachSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun ⟨k, hw⟩ => ⟨sgWalk_end_mem hw, k, hw⟩⟩

lemma sgReachSet_self {n : ℕ} {H : SimpleGraph (Fin n)}
    {allow : Finset (Fin n)} {x : Fin n} (hx : x ∈ allow) :
    x ∈ sgReachSet H allow x :=
  (mem_sgReachSet_iff H allow x x).mpr ⟨0, rfl, hx⟩

lemma sgReachSet_eq_of_mem {n : ℕ} {H : SimpleGraph (Fin n)}
    {allow : Finset (Fin n)} {x y : Fin n} (hy : y ∈ sgReachSet H allow x) :
    sgReachSet H allow y = sgReachSet H allow x := by
  ext z
  simp only [mem_sgReachSet_iff] at hy ⊢
  rcases hy with ⟨k, hxy⟩
  exact ⟨fun ⟨j, hyz⟩ => ⟨k + j, sgWalk_trans hxy hyz⟩,
    fun ⟨j, hxz⟩ => ⟨k + j, sgWalk_trans (sgWalk_symm hxy) hxz⟩⟩

lemma sgComponents_disjoint {n : ℕ} (H : SimpleGraph (Fin n))
    (allow : Finset (Fin n)) :
    Set.PairwiseDisjoint (sgComponents H allow : Set (Finset (Fin n))) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  show Disjoint C₁ C₂
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
  exact hne ((sgReachSet_eq_of_mem hz₁).symm.trans (sgReachSet_eq_of_mem hz₂))

lemma sgComponents_biUnion {n : ℕ} (H : SimpleGraph (Fin n))
    (allow : Finset (Fin n)) :
    (sgComponents H allow).biUnion id = allow := by
  ext z
  simp only [Finset.mem_biUnion, id_eq, sgComponents, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, hz⟩
    obtain ⟨k, hw⟩ := (mem_sgReachSet_iff H allow x z).mp hz
    exact sgWalk_end_mem hw
  · intro hz
    exact ⟨sgReachSet H allow z, ⟨z, hz, rfl⟩, sgReachSet_self hz⟩

lemma sgWalk_mono {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)}
    (hle : ∀ x y, H₁.Adj x y → H₂.Adj x y) {allow : Finset (Fin n)}
    {a b : Fin n} {k : ℕ} (hw : SGWalk H₁ allow a b k) :
    SGWalk H₂ allow a b k := by
  induction k generalizing a with
  | zero => exact hw
  | succ k ih =>
      rcases hw with ⟨ha, c, hc, hac, hrest⟩
      exact ⟨ha, c, hc, hle _ _ hac, ih hrest⟩

/-- Adding edges can only decrease `sgOddCompCount`. -/
lemma sgOddCompCount_mono {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)}
    (hle : ∀ x y, H₁.Adj x y → H₂.Adj x y) (S : Finset (Fin n)) :
    sgOddCompCount H₂ S ≤ sgOddCompCount H₁ S := by
  classical
  let allow := Finset.univ \ S
  let OC₁ := (sgComponents H₁ allow).filter (fun C => Odd C.card)
  let OC₂ := (sgComponents H₂ allow).filter (fun C => Odd C.card)
  have hsub : ∀ C₂ ∈ OC₂, ∃ C₁ ∈ OC₁, C₁ ⊆ C₂ := by
    intro C₂ hC₂
    have hC₂_mem := (Finset.mem_filter.mp hC₂).1
    have hC₂_odd := (Finset.mem_filter.mp hC₂).2
    let parts := (sgComponents H₁ allow).filter (fun C₁ => C₁ ⊆ C₂)
    have hpart_union : parts.biUnion id = C₂ := by
      ext z
      simp only [Finset.mem_biUnion, id_eq, parts, Finset.mem_filter]
      constructor
      · rintro ⟨C₁, ⟨_, hsub⟩, hz⟩; exact hsub hz
      · intro hz
        have hz_allow : z ∈ allow := by
          rcases Finset.mem_image.mp hC₂_mem with ⟨x, _, rfl⟩
          obtain ⟨k, hw⟩ := (mem_sgReachSet_iff H₂ allow x z).mp hz
          exact sgWalk_end_mem hw
        refine ⟨sgReachSet H₁ allow z, ⟨Finset.mem_image.mpr ⟨z, hz_allow, rfl⟩, ?_⟩,
          sgReachSet_self hz_allow⟩
        intro w hw
        obtain ⟨k, hwk⟩ := (mem_sgReachSet_iff H₁ allow z w).mp hw
        rcases Finset.mem_image.mp hC₂_mem with ⟨x, _, rfl⟩
        rw [← sgReachSet_eq_of_mem hz]
        exact (mem_sgReachSet_iff H₂ allow z w).mpr ⟨k, sgWalk_mono hle hwk⟩
    have hparts_disj : Set.PairwiseDisjoint (parts : Set (Finset (Fin n))) id := by
      intro A hA B hB hne
      exact sgComponents_disjoint H₁ allow (Finset.mem_filter.mp hA).1
        (Finset.mem_filter.mp hB).1 hne
    have hcard_eq : C₂.card = ∑ C₁ ∈ parts, C₁.card := by
      rw [← hpart_union, Finset.card_biUnion hparts_disj]; rfl
    by_contra hnone
    push Not at hnone
    have heven : ∀ C₁ ∈ parts, Even C₁.card := by
      intro C₁ hC₁
      rcases Finset.mem_filter.mp hC₁ with ⟨hmem, hsub'⟩
      by_contra hnot
      rw [Nat.not_even_iff_odd] at hnot
      exact hnone C₁ (Finset.mem_filter.mpr ⟨hmem, hnot⟩) hsub'
    have hmod := sum_card_mod_two_eq_odd_filter parts
    have hfilt0 : parts.filter (fun C => Odd C.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro C₁ hC₁
      exact Nat.not_odd_iff_even.mpr (heven C₁ hC₁)
    rw [← hcard_eq, hfilt0, Finset.card_empty] at hmod
    rcases hC₂_odd with ⟨k, hk⟩
    omega
  choose f hf_mem hf_sub using hsub
  let g : Finset (Fin n) → Finset (Fin n) := fun C => if h : C ∈ OC₂ then f C h else ∅
  have hg_inj : Set.InjOn g (OC₂ : Set (Finset (Fin n))) := by
    intro A hA B hB hab
    have hA' : A ∈ OC₂ := hA
    have hB' : B ∈ OC₂ := hB
    have hfab : f A hA' = f B hB' := by simpa [g, hA', hB'] using hab
    by_contra hne
    have hdisj : Disjoint A B := sgComponents_disjoint H₂ allow
      (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1 hne
    have hC₁_odd := (Finset.mem_filter.mp (hf_mem A hA')).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rcases hC₁_odd with ⟨k, hk⟩; omega : 0 < (f A hA').card)
    exact Finset.disjoint_left.mp hdisj (hf_sub A hA' hz) (hf_sub B hB' (hfab ▸ hz))
  have hle_card : OC₂.card ≤ OC₁.card :=
    calc OC₂.card = (OC₂.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ OC₁.card := Finset.card_le_card fun C₁ hC₁ => by
          rcases Finset.mem_image.mp hC₁ with ⟨C₂, hC₂, rfl⟩
          simp only [g, hC₂, ↓reduceDIte]
          exact hf_mem C₂ hC₂
  exact hle_card

/-- Every finite even set `S` admits a fixed-point-free involution pairing elements of `S`. -/
lemma even_finset_pairing {α : Type*} [DecidableEq α] (S : Finset α) (heven : Even S.card) :
    ∃ f : α → α, (∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) := by
  classical
  rcases heven with ⟨k, hk⟩
  induction k generalizing S with
  | zero =>
      have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0
      exact ⟨id, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hpos2 : 0 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb'⟩ := Finset.card_pos.mp hpos2
      have hba : b ≠ a := (Finset.mem_erase.mp hb').1
      have hb : b ∈ S := (Finset.mem_erase.mp hb').2
      let S' := (S.erase a).erase b
      have hcard' : S'.card = k + k := by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
      obtain ⟨f', hf'⟩ := ih S' hcard'
      refine ⟨fun x => if x = a then b else if x = b then a else f' x, ?_⟩
      intro x hx
      by_cases hxa : x = a
      · subst hxa; simp [hb, hba]
      · by_cases hxb : x = b
        · subst hxb; simp [ha, hba, hba.symm]
        · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          have ⟨h1, h2, h3⟩ := hf' x hx'
          have hfa : f' x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1
          have hfb : f' x ≠ b := (Finset.mem_erase.mp h1).1
          have hfS : f' x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
          simp [hxa, hxb, hfa, hfb, hfS, h2, h3]

/-- Helper: Any two fixed-point-free involutions `f₁, f₂` on `Fin n` induce disjoint
`g`-orbits for `y` and `f₁ y`, where `g = f₂ ∘ f₁`. -/
lemma involution_orbits_disjoint {n : ℕ} (f₁ f₂ : Fin n → Fin n)
    (h1inv : ∀ x, f₁ (f₁ x) = x) (h2inv : ∀ x, f₂ (f₂ x) = x)
    (h1ne : ∀ x, f₁ x ≠ x) (h2ne : ∀ x, f₂ x ≠ x) (y : Fin n) :
    let e₁ : Equiv.Perm (Fin n) := ⟨f₁, f₁, h1inv, h1inv⟩
    let e₂ : Equiv.Perm (Fin n) := ⟨f₂, f₂, h2inv, h2inv⟩
    let g : Equiv.Perm (Fin n) := e₂ * e₁
    ∀ i j : ℤ, (g ^ i) y ≠ f₁ ((g ^ j) y) := by
  intro e₁ e₂ g i j hEq
  have he1_app : ∀ v, e₁ v = f₁ v := fun _ => rfl
  have he2_app : ∀ v, e₂ v = f₂ v := fun _ => rfl
  have he1_inv : e₁⁻¹ = e₁ := Equiv.ext fun _ => rfl
  have he1_sq : e₁ * e₁ = 1 := Equiv.ext fun v => h1inv v
  have hstep : e₁ * g * e₁⁻¹ = g⁻¹ := by
    rw [he1_inv]
    refine Equiv.ext fun v => ?_
    have hgv : g (f₁ (f₂ v)) = v := by
      change f₂ (f₁ (f₁ (f₂ v))) = v
      rw [h1inv, h2inv]
    have h1 : (e₁ * g * e₁) v = f₁ (f₂ v) := by
      change f₁ (f₂ (f₁ (f₁ v))) = f₁ (f₂ v)
      rw [h1inv]
    rw [h1]
    exact (Equiv.Perm.eq_inv_iff_eq.mpr hgv)
  have hconj : ∀ k : ℤ, ∀ v : Fin n, f₁ ((g ^ k) v) = (g ^ (-k)) (f₁ v) := by
    have hpow : ∀ k : ℤ, e₁ * g ^ k * e₁⁻¹ = g ^ (-k) := by
      intro k
      induction k using Int.induction_on with
      | zero => simp [he1_inv, he1_sq]
      | succ k ih =>
          rw [zpow_add_one]
          have hmul : e₁ * (g ^ (k : ℤ) * g) * e₁⁻¹ = (e₁ * g ^ (k : ℤ) * e₁⁻¹) * (e₁ * g * e₁⁻¹) := by
            rw [he1_inv]
            calc e₁ * (g ^ (k : ℤ) * g) * e₁ = e₁ * g ^ (k : ℤ) * (1 * g) * e₁ := by simp [mul_assoc]
              _ = e₁ * g ^ (k : ℤ) * ((e₁ * e₁) * g) * e₁ := by rw [he1_sq]
              _ = e₁ * g ^ (k : ℤ) * e₁ * (e₁ * g * e₁) := by simp [mul_assoc]
          rw [hmul, ih, hstep, neg_add, zpow_add, zpow_neg_one]
      | pred k ih =>
          have hstep_inv : e₁ * g⁻¹ * e₁⁻¹ = g := by
            calc e₁ * g⁻¹ * e₁⁻¹ = e₁ * (e₁ * g * e₁⁻¹) * e₁⁻¹ := by rw [hstep]
              _ = (e₁ * e₁) * g * (e₁ * e₁) := by rw [he1_inv]; simp only [mul_assoc]
              _ = g := by rw [he1_sq, one_mul, mul_one]
          have hmul : e₁ * (g ^ (-(k : ℤ)) * g⁻¹) * e₁⁻¹ =
              (e₁ * g ^ (-(k : ℤ)) * e₁⁻¹) * (e₁ * g⁻¹ * e₁⁻¹) := by
            rw [he1_inv]
            calc e₁ * (g ^ (-(k : ℤ)) * g⁻¹) * e₁ = e₁ * g ^ (-(k : ℤ)) * (1 * g⁻¹) * e₁ := by simp [mul_assoc]
              _ = e₁ * g ^ (-(k : ℤ)) * ((e₁ * e₁) * g⁻¹) * e₁ := by rw [he1_sq]
              _ = e₁ * g ^ (-(k : ℤ)) * e₁ * (e₁ * g⁻¹ * e₁) := by simp [mul_assoc]
          calc e₁ * g ^ (-(k : ℤ) - 1) * e₁⁻¹
              = e₁ * (g ^ (-(k : ℤ)) * g⁻¹) * e₁⁻¹ := by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
            _ = g ^ (-(-(k : ℤ))) * g := by rw [hmul, ih, hstep_inv]
            _ = g ^ (-(-(k : ℤ) - 1)) := by
                have hne : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by omega
                rw [hne, zpow_add_one]
    intro k v
    have hv := congrArg (fun p : Equiv.Perm (Fin n) => p (f₁ v)) (hpow k)
    change f₁ ((g ^ k) (f₁ (f₁ v))) = (g ^ (-k)) (f₁ v) at hv
    rwa [h1inv] at hv
  have he1y : f₁ y = (g ^ (i + j)) y := by
    have h1 : (g ^ i) y = (g ^ (-j)) (f₁ y) := by rw [← hconj j y]; exact hEq
    have h2 := congrArg (g ^ j) h1
    simp only [← Equiv.Perm.mul_apply, ← zpow_add] at h2
    rw [add_neg_cancel, zpow_zero, Equiv.Perm.one_apply, add_comm] at h2
    exact h2.symm
  have hshift : ∀ k : ℤ, f₁ ((g ^ k) y) = (g ^ (i + j - k)) y := by
    intro k
    rw [hconj k y, he1y, ← Equiv.Perm.mul_apply, ← zpow_add]
    have hsub : -k + (i + j) = i + j - k := by omega
    rw [hsub]
  rcases Int.even_or_odd (i + j) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hfix := hshift m
    have hsub : i + j - m = m := by omega
    rw [hsub] at hfix
    exact h1ne ((g ^ m) y) hfix
  · have hfix := hshift m
    have hsub : i + j - m = m + 1 := by omega
    rw [hsub] at hfix
    have h2fix : f₂ (f₁ ((g ^ m) y)) = f₁ ((g ^ m) y) := by
      calc f₂ (f₁ ((g ^ m) y)) = (g ^ (1 : ℤ)) ((g ^ m) y) := by
            rw [zpow_one]; rfl
        _ = (g ^ (m + 1)) y := by rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
        _ = f₁ ((g ^ m) y) := hfix.symm
    exact h2ne (f₁ ((g ^ m) y)) h2fix

/-- Full Tutte's 1-factor theorem (sufficiency) for simple graphs on `Fin n` via Lovász's proof. -/
theorem tutte_sufficiency_simple {n : ℕ} (H : SimpleGraph (Fin n))
    (htutte : ∀ S : Finset (Fin n), sgOddCompCount H S ≤ S.card) :
    HasPMInvolution H := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  by_contra hno
  let edgeCount : SimpleGraph (Fin n) → ℕ := fun G =>
    (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
  let IsBad : SimpleGraph (Fin n) → Prop := fun G =>
    (∀ S : Finset (Fin n), sgOddCompCount G S ≤ S.card) ∧ ¬ HasPMInvolution G
  have hex : ∃ d : ℕ, ∃ G : SimpleGraph (Fin n), IsBad G ∧ n * n - edgeCount G = d :=
    ⟨n * n - edgeCount H, H, ⟨htutte, hno⟩, rfl⟩
  let dmin := Nat.find hex
  obtain ⟨G, ⟨hGtutte, hGno⟩, hGd⟩ := Nat.find_spec hex
  have hmax : ∀ a b : Fin n, a ≠ b → ¬ G.Adj a b →
      ∃ f : Fin n → Fin n,
        (∀ x, G.Adj x (f x) ∨ (x = a ∧ f x = b) ∨ (x = b ∧ f x = a)) ∧
        (∀ x, f (f x) = x) ∧ f a = b ∧ f b = a := by
    intro a b hab hnab
    let G' : SimpleGraph (Fin n) :=
      { Adj := fun x y => G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        symm := ⟨by
          intro x y h
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨by
          intro x h
          rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact G.loopless.irrefl x h
          · exact hab h2
          · exact hab h2.symm⟩ }
    have hGtutte' : ∀ S, sgOddCompCount G' S ≤ S.card := fun S =>
      (sgOddCompCount_mono (fun _ _ h => Or.inl h) S).trans (hGtutte S)
    have hlt : edgeCount G < edgeCount G' := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun p hp => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Or.inl hp
      · have heq_ab := Finset.ext_iff.mp heq (a, b)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heq_ab
        exact hnab (heq_ab.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hle_nn : edgeCount G' ≤ n * n := by
      calc edgeCount G' ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
        _ = n * n := by simp
    have hnotbad : ¬ IsBad G' := fun hbad =>
      Nat.find_min hex (show n * n - edgeCount G' < dmin by omega) ⟨G', hbad, rfl⟩
    have hpm : HasPMInvolution G' := by
      by_contra hnp
      exact hnotbad ⟨hGtutte', hnp⟩
    obtain ⟨f, hfadj, hfinv⟩ := hpm
    have hfa : f a = b := by
      by_contra hne
      apply hGno
      refine ⟨f, fun x => ?_, hfinv⟩
      rcases hfadj x with h | ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
      · exact h
      · exact absurd (hxa ▸ hxb) hne
      · have : f a = b := by rw [← hxa, hfinv, hxb]
        exact absurd this hne
    have hfb : f b = a := by rw [← hfa, hfinv]
    exact ⟨f, hfadj, hfinv, hfa, hfb⟩
  -- `n` must be even since `sgOddCompCount G ∅ = 0`.
  have hn_even : Even n := by
    have h0 : sgOddCompCount G ∅ = 0 := Nat.le_zero.mp (hGtutte ∅)
    have hsum : n = ∑ C ∈ sgComponents G (Finset.univ \ ∅), C.card := by
      have hu := sgComponents_biUnion G (Finset.univ \ ∅)
      have hc := Finset.card_biUnion (sgComponents_disjoint G (Finset.univ \ ∅))
      rw [hu, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hmod := sum_card_mod_two_eq_odd_filter (sgComponents G (Finset.univ \ ∅))
    have h0' : ((sgComponents G (Finset.univ \ ∅)).filter (fun C => Odd C.card)).card = 0 := h0
    rw [← hsum, h0'] at hmod
    exact Nat.even_iff.mpr (by omega)
  let U : Finset (Fin n) := Finset.univ.filter (fun v => ∀ w, w ≠ v → G.Adj v w)
  let comps := sgComponents G (Finset.univ \ U)
  by_cases hcliques : ∀ C ∈ comps, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b
  · -- Case 1: Every component of `G - U` is a clique.
    let OC := comps.filter (fun C => Odd C.card)
    have hOC_le : OC.card ≤ U.card := hGtutte U
    -- Match each odd component to a distinct vertex of `U` via Finset.exists_injOn_of_card_le / lists.
    have hmatch_odd : ∃ pairU : Finset (Fin n) → Fin n,
        ∃ repC : Finset (Fin n) → Fin n,
        (∀ C ∈ OC, pairU C ∈ U ∧ repC C ∈ C) ∧
        Set.InjOn pairU (OC : Set (Finset (Fin n))) := by
      by_cases hOC0 : OC = ∅
      · have hd : Fin n := ⟨0, by omega⟩
        exact ⟨fun _ => hd, fun _ => hd,
          fun _ h => absurd h (by rw [hOC0]; exact Finset.notMem_empty _),
          fun _ h => absurd h (by rw [hOC0]; exact Finset.notMem_empty _)⟩
      · obtain ⟨C₀, hC₀⟩ := Finset.nonempty_iff_ne_empty.mpr hOC0
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by
          have := Finset.card_pos.mpr ⟨C₀, hC₀⟩; omega : 0 < U.card)
        let lOC := OC.toList
        let lU := U.toList
        have hlen : lOC.length ≤ lU.length := by simpa [lOC, lU] using hOC_le
        have hne_C : ∀ C ∈ OC, C.Nonempty := fun C hC =>
          Finset.card_pos.mp (by rcases (Finset.mem_filter.mp hC).2 with ⟨k, hk⟩; omega)
        let idxOf : Finset (Fin n) → ℕ := fun C => lOC.idxOf C
        have hidx_lt : ∀ C ∈ OC, idxOf C < lOC.length := fun C hC =>
          List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hC)
        refine ⟨fun C => if h : C ∈ OC then lU.get ⟨idxOf C, lt_of_lt_of_le (hidx_lt C h) hlen⟩ else u₀,
          fun C => if h : C ∈ OC then (hne_C C h).choose else u₀, ?_, ?_⟩
        · intro C hC
          simp only [hC, ↓reduceDIte]
          exact ⟨Finset.mem_toList.mp (List.get_mem lU _), (hne_C C hC).choose_spec⟩
        · intro C₁ hC₁ C₂ hC₂ heq
          have h1' : C₁ ∈ OC := hC₁
          have h2' : C₂ ∈ OC := hC₂
          simp only [h1', h2', ↓reduceDIte] at heq
          have hidx_eq : idxOf C₁ = idxOf C₂ :=
            congrArg Fin.val ((List.nodup_iff_injective_get.mp U.nodup_toList) heq)
          have h1 : lOC.get ⟨idxOf C₁, hidx_lt C₁ h1'⟩ = C₁ := List.idxOf_get _
          have h2 : lOC.get ⟨idxOf C₂, hidx_lt C₂ h2'⟩ = C₂ := List.idxOf_get _
          rw [← h1, ← h2]; congr 1; exact Fin.ext hidx_eq
    obtain ⟨pairU, repC, hpr, hpinj⟩ := hmatch_odd
    let Uused := OC.image pairU
    let Urem := U \ Uused
    have hUused_sub : Uused ⊆ U := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨C, hC, rfl⟩; exact (hpr C hC).1
    have hUrem_even : Even Urem.card := by
      have hU_eq : Urem.card + OC.card = U.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hUused_sub
        rw [Finset.card_image_of_injOn hpinj] at h1
        exact h1
      have htot : U.card + ∑ C ∈ comps, C.card = n := by
        have h1 := sgComponents_biUnion G (Finset.univ \ U)
        have hc := Finset.card_biUnion (sgComponents_disjoint G (Finset.univ \ U))
        rw [h1] at hc
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        change (Finset.univ \ U).card = ∑ C ∈ comps, C.card at hc
        omega
      have hmod := sum_card_mod_two_eq_odd_filter comps
      have hoc_def : (comps.filter (fun C => Odd C.card)).card = OC.card := rfl
      rcases hn_even with ⟨a, ha⟩
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨fUrem, hfUrem⟩ := even_finset_pairing Urem hUrem_even
    have hcomp_pair : ∀ C ∈ comps, ∃ fC : Fin n → Fin n,
        let body := if C ∈ OC then C.erase (repC C) else C
        ∀ x ∈ body, fC x ∈ body ∧ fC x ≠ x ∧ fC (fC x) = x := by
      intro C hC
      by_cases hodd : C ∈ OC
      · have hev : Even (C.erase (repC C)).card := by
          rw [Finset.card_erase_of_mem (hpr C hodd).2]
          rcases (Finset.mem_filter.mp hodd).2 with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        obtain ⟨fC, hfC⟩ := even_finset_pairing (C.erase (repC C)) hev
        exact ⟨fC, by simpa [hodd] using hfC⟩
      · have hev : Even C.card := Nat.not_odd_iff_even.mp fun ho =>
          hodd (Finset.mem_filter.mpr ⟨hC, ho⟩)
        obtain ⟨fC, hfC⟩ := even_finset_pairing C hev
        exact ⟨fC, by simpa [hodd] using hfC⟩
    choose fC hfC using hcomp_pair
    -- Define `invU : Fin n → Finset (Fin n)` mapping `u ∈ Uused` to its unique `C ∈ OC`.
    have hUused_inv : ∀ u, u ∈ Uused → ∃ C ∈ OC, pairU C = u := fun u hu => Finset.mem_image.mp hu
    let compOf : Fin n → Finset (Fin n) := sgReachSet G (Finset.univ \ U)
    let f : Fin n → Fin n := fun x =>
      if hxU : x ∈ U then
        if hxu : x ∈ Uused then repC (hUused_inv x hxu).choose
        else fUrem x
      else
        let C := compOf x
        if hC : C ∈ comps then
          if C ∈ OC then
            if x = repC C then pairU C else fC C hC x
          else fC C hC x
        else x
    -- Clean reduction lemmas for `f` avoiding `simp` unfolding!
    have hf_Uused : ∀ x (hxU : x ∈ U) (hxu : x ∈ Uused),
        f x = repC (hUused_inv x hxu).choose := fun x hxU hxu => by
      dsimp only [f]; rw [dite_eq_left hxU, dite_eq_left hxu]
    have hf_Urem : ∀ x (hxU : x ∈ U) (hxu : x ∉ Uused),
        f x = fUrem x := fun x hxU hxu => by
      dsimp only [f]; rw [dite_eq_left hxU, dite_eq_right hxu]
    have hf_rep : ∀ x (hxU : x ∉ U) (hC : compOf x ∈ comps),
        compOf x ∈ OC → x = repC (compOf x) → f x = pairU (compOf x) := by
      intro x hxU hC hodd hrep
      dsimp only [f]; rw [dite_eq_right hxU, dite_eq_left hC, ite_eq_left hodd, ite_eq_left hrep]
    have hf_odd_body : ∀ x (hxU : x ∉ U) (hC : compOf x ∈ comps),
        compOf x ∈ OC → x ≠ repC (compOf x) → f x = fC (compOf x) hC x := by
      intro x hxU hC hodd hrep
      dsimp only [f]; rw [dite_eq_right hxU, dite_eq_left hC, ite_eq_left hodd, ite_eq_right hrep]
    have hf_even : ∀ x (hxU : x ∉ U) (hC : compOf x ∈ comps),
        compOf x ∉ OC → f x = fC (compOf x) hC x := by
      intro x hxU hC hodd
      dsimp only [f]; rw [dite_eq_right hxU, dite_eq_left hC, ite_eq_right hodd]
    have hcomp_in_allow : ∀ C ∈ comps, ∀ v ∈ C, v ∉ U := by
      intro C hC v hv
      have hallow : v ∈ Finset.univ \ U := by
        rw [← sgComponents_biUnion G (Finset.univ \ U)]
        exact Finset.mem_biUnion.mpr ⟨C, hC, hv⟩
      exact (Finset.mem_sdiff.mp hallow).2
    apply hGno
    refine ⟨f, ?_, ?_⟩
    · intro x
      by_cases hxU : x ∈ U
      · by_cases hxu : x ∈ Uused
        · rw [hf_Uused x hxU hxu]
          set C := (hUused_inv x hxu).choose
          have hC_OC : C ∈ OC := (hUused_inv x hxu).choose_spec.1
          have hrep_nU : repC C ∉ U := hcomp_in_allow C (Finset.mem_filter.mp hC_OC).1 (repC C) (hpr C hC_OC).2
          exact (Finset.mem_filter.mp hxU).2 (repC C) (fun heq => hrep_nU (heq ▸ hxU))
        · rw [hf_Urem x hxU hxu]
          exact (Finset.mem_filter.mp hxU).2 _ (hfUrem x (Finset.mem_sdiff.mpr ⟨hxU, hxu⟩)).2.1
      · have hC : compOf x ∈ comps := Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, rfl⟩
        have hxC : x ∈ compOf x := sgReachSet_self (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
        by_cases hodd : compOf x ∈ OC
        · by_cases hrep : x = repC (compOf x)
          · rw [hf_rep x hxU hC hodd hrep]
            have hpU := (hpr _ hodd).1
            exact ((Finset.mem_filter.mp hpU).2 x (fun heq => hxU (heq ▸ hpU))).symm
          · rw [hf_odd_body x hxU hC hodd hrep]
            have hstep := hfC (compOf x) hC
            simp only [hodd, ↓reduceIte] at hstep
            have ⟨h1, h2, _⟩ := hstep x (Finset.mem_erase.mpr ⟨hrep, hxC⟩)
            exact hcliques (compOf x) hC x hxC _ (Finset.mem_erase.mp h1).2 h2.symm
        · rw [hf_even x hxU hC hodd]
          have hstep := hfC (compOf x) hC
          simp only [hodd, ↓reduceIte] at hstep
          have ⟨h1, h2, _⟩ := hstep x hxC
          exact hcliques (compOf x) hC x hxC _ h1 h2.symm
    · intro x
      by_cases hxU : x ∈ U
      · by_cases hxu : x ∈ Uused
        · rw [hf_Uused x hxU hxu]
          set C := (hUused_inv x hxu).choose
          have hC_OC : C ∈ OC := (hUused_inv x hxu).choose_spec.1
          have hpair : pairU C = x := (hUused_inv x hxu).choose_spec.2
          have hC_comp : C ∈ comps := (Finset.mem_filter.mp hC_OC).1
          have hrepC : repC C ∈ C := (hpr C hC_OC).2
          have hrep_nU : repC C ∉ U := hcomp_in_allow C hC_comp (repC C) hrepC
          have hcomp_eq : compOf (repC C) = C := by
            rcases Finset.mem_image.mp hC_comp with ⟨v, _, hvC⟩
            rw [← hvC] at hrepC ⊢; exact sgReachSet_eq_of_mem hrepC
          rw [hf_rep (repC C) hrep_nU (hcomp_eq.symm ▸ hC_comp) (hcomp_eq.symm ▸ hC_OC) (by rw [hcomp_eq]),
            hcomp_eq, hpair]
        · rw [hf_Urem x hxU hxu]
          have ⟨h1, _, h3⟩ := hfUrem x (Finset.mem_sdiff.mpr ⟨hxU, hxu⟩)
          rw [hf_Urem _ (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h1).2, h3]
      · have hC : compOf x ∈ comps := Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, rfl⟩
        have hxC : x ∈ compOf x := sgReachSet_self (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
        by_cases hodd : compOf x ∈ OC
        · by_cases hrep : x = repC (compOf x)
          · rw [hf_rep x hxU hC hodd hrep]
            have hpU : pairU (compOf x) ∈ U := (hpr _ hodd).1
            have hpu : pairU (compOf x) ∈ Uused := Finset.mem_image.mpr ⟨compOf x, hodd, rfl⟩
            rw [hf_Uused _ hpU hpu]
            have hchoose : (hUused_inv (pairU (compOf x)) hpu).choose = compOf x :=
              hpinj (hUused_inv _ hpu).choose_spec.1 hodd (hUused_inv _ hpu).choose_spec.2
            rw [hchoose, ← hrep]
          · rw [hf_odd_body x hxU hC hodd hrep]
            have hstep := hfC (compOf x) hC
            simp only [hodd, ↓reduceIte] at hstep
            have ⟨h1, _, h3⟩ := hstep x (Finset.mem_erase.mpr ⟨hrep, hxC⟩)
            have h1C : fC (compOf x) hC x ∈ compOf x := (Finset.mem_erase.mp h1).2
            have h1rep : fC (compOf x) hC x ≠ repC (compOf x) := (Finset.mem_erase.mp h1).1
            have h1nU : fC (compOf x) hC x ∉ U := hcomp_in_allow (compOf x) hC _ h1C
            have hcomp_eq : compOf (fC (compOf x) hC x) = compOf x := sgReachSet_eq_of_mem h1C
            rw [hf_odd_body _ h1nU (hcomp_eq.symm ▸ hC) (hcomp_eq.symm ▸ hodd) (hcomp_eq.symm ▸ h1rep)]
            have hconv : fC (compOf (fC (compOf x) hC x)) (hcomp_eq.symm ▸ hC) (fC (compOf x) hC x) =
                fC (compOf x) hC (fC (compOf x) hC x) := by
              congr 1
            rw [hconv, h3]
        · rw [hf_even x hxU hC hodd]
          have hstep := hfC (compOf x) hC
          simp only [hodd, ↓reduceIte] at hstep
          have ⟨h1, _, h3⟩ := hstep x hxC
          have h1nU : fC (compOf x) hC x ∉ U := hcomp_in_allow (compOf x) hC _ h1
          have hcomp_eq : compOf (fC (compOf x) hC x) = compOf x := sgReachSet_eq_of_mem h1
          rw [hf_even _ h1nU (hcomp_eq.symm ▸ hC) (hcomp_eq.symm ▸ hodd)]
          have hconv : fC (compOf (fC (compOf x) hC x)) (hcomp_eq.symm ▸ hC) (fC (compOf x) hC x) =
              fC (compOf x) hC (fC (compOf x) hC x) := by
            congr 1
          rw [hconv, h3]
  · -- Case 2: Some component of `G - U` is not a clique!
    push Not at hcliques
    obtain ⟨C, hC, a₀, ha₀, b₀, hb₀, hab₀, hnab₀⟩ := hcliques
    have hex_pair : ∃ k, ∃ x z : Fin n, x ∈ C ∧ z ∈ C ∧ x ≠ z ∧ ¬ G.Adj x z ∧
        SGWalk G (Finset.univ \ U) x z k := by
      rcases Finset.mem_image.mp hC with ⟨r, _, rfl⟩
      have h1 := (mem_sgReachSet_iff G (Finset.univ \ U) r a₀).mp ha₀
      have h2 := (mem_sgReachSet_iff G (Finset.univ \ U) r b₀).mp hb₀
      rcases h1 with ⟨k1, hw1⟩; rcases h2 with ⟨k2, hw2⟩
      exact ⟨k1 + k2, a₀, b₀, ha₀, hb₀, hab₀, hnab₀, sgWalk_trans (sgWalk_symm hw1) hw2⟩
    set d := Nat.find hex_pair with hd_def
    obtain ⟨x, z, hxC, hzC, hxz, hnxz, hwxz⟩ := Nat.find_spec hex_pair
    rw [← hd_def] at hwxz
    have hd_ge2 : 2 ≤ d := by
      cases hd0 : d with
      | zero => rw [hd0] at hwxz; exact absurd hwxz.1 hxz
      | succ d1 =>
          cases d1 with
          | zero =>
              rw [hd0] at hwxz
              rcases hwxz with ⟨_, c, _, hxc, rfl, _⟩
              exact absurd hxc hnxz
          | succ _ => omega
    have hxyz : ∃ y z' : Fin n, y ∉ U ∧ G.Adj x y ∧ G.Adj y z' ∧ x ≠ z' ∧ ¬ G.Adj x z' := by
      obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      rw [hd'] at hwxz
      rcases hwxz with ⟨hx_allow, y, hy_allow, hxy, _, z', hz'_allow, hyz', hrest⟩
      have hy_nU : y ∉ U := (Finset.mem_sdiff.mp hy_allow).2
      have hxz'_ne : x ≠ z' := by
        intro heq; subst heq
        exact Nat.find_min hex_pair (show d' < d by omega) ⟨x, z, hxC, hzC, hxz, hnxz, hrest⟩
      have hnxz' : ¬ G.Adj x z' := by
        intro hadj
        exact Nat.find_min hex_pair (show d' + 1 < d by omega)
          ⟨x, z, hxC, hzC, hxz, hnxz, hx_allow, z', hz'_allow, hadj, hrest⟩
      exact ⟨y, z', hy_nU, hxy, hyz', hxz'_ne, hnxz'⟩
    obtain ⟨y, z', hy_nU, hxy, hyz', hxz'_ne, hnxz'⟩ := hxyz
    have hex_w : ∃ w : Fin n, w ≠ y ∧ ¬ G.Adj y w := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hy_nU
      obtain ⟨w, hwy, hnyw⟩ := hy_nU
      exact ⟨w, hwy, hnyw⟩
    obtain ⟨w, hwy, hnyw⟩ := hex_w
    obtain ⟨f₁, hf1adj, hf1inv, hf1x, hf1z⟩ := hmax x z' hxz'_ne hnxz'
    obtain ⟨f₂, hf2adj, hf2inv, hf2y, hf2w⟩ := hmax y w hwy.symm hnyw
    have hf1ne : ∀ v, f₁ v ≠ v := by
      intro v heq
      rcases hf1adj v with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact G.loopless.irrefl v (by rwa [heq] at h)
      · exact hxz'_ne (heq.symm.trans h2)
      · exact hxz'_ne (h2.symm.trans heq)
    have hf2ne : ∀ v, f₂ v ≠ v := by
      intro v heq
      rcases hf2adj v with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact G.loopless.irrefl v (by rwa [heq] at h)
      · exact hwy.symm (heq.symm.trans h2)
      · exact hwy.symm (h2.symm.trans heq)
    let e₁ : Equiv.Perm (Fin n) := ⟨f₁, f₁, hf1inv, hf1inv⟩
    let e₂ : Equiv.Perm (Fin n) := ⟨f₂, f₂, hf2inv, hf2inv⟩
    let g : Equiv.Perm (Fin n) := e₂ * e₁
    have hex_per : ∃ L : ℕ, 0 < L ∧ (g ^ L) y = y := by
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) => (g ^ t.val) y) hcard
      have hlt : ∃ p q : ℕ, p < q ∧ (g ^ p) y = (g ^ q) y := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
        · exact ⟨i.val, j.val, h1, heq⟩
        · exact ⟨j.val, i.val, h1, heq.symm⟩
      obtain ⟨p, q, hpq, hgpq⟩ := hlt
      refine ⟨q - p, by omega, ?_⟩
      have h1 : (g ^ p) ((g ^ (q - p)) y) = (g ^ p) y := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show p + (q - p) = q by omega, hgpq]
      exact (g ^ p).injective h1
    let L := Nat.find hex_per
    have hL_pos : 0 < L := (Nat.find_spec hex_per).1
    have hL_eq : (g ^ L) y = y := (Nat.find_spec hex_per).2
    let a : ℕ → Fin n := fun t => (g ^ t) y
    let b : ℕ → Fin n := fun t => f₁ (a t)
    have ha_inj : ∀ i j, i < L → j < L → a i = a j → i = j := by
      intro i j hi hj hij
      by_contra hne
      have hlt : ∃ p q, p < q ∧ q < L ∧ a p = a q := by
        rcases lt_or_gt_of_ne hne with h1 | h1
        · exact ⟨i, j, h1, hj, hij⟩
        · exact ⟨j, i, h1, hi, hij.symm⟩
      obtain ⟨p, q, hpq, hqL, hapq⟩ := hlt
      have hper : (g ^ (q - p)) y = y := by
        have h1 : (g ^ p) ((g ^ (q - p)) y) = (g ^ p) y := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show p + (q - p) = q by omega]
          exact hapq.symm
        exact (g ^ p).injective h1
      exact Nat.find_min hex_per (show q - p < L by omega) ⟨by omega, hper⟩
    have hab_disj : ∀ i j : ℕ, a i ≠ b j := fun i j => by
      simpa [a, b, zpow_natCast] using involution_orbits_disjoint f₁ f₂ hf1inv hf2inv hf1ne hf2ne y i j
    have hb_inj : ∀ i j, i < L → j < L → b i = b j → i = j := by
      intro i j hi hj hij
      apply ha_inj i j hi hj
      have := congrArg f₁ hij
      simpa [b, hf1inv] using this
    have hf2_b : ∀ t : ℕ, f₂ (b t) = a (t + 1) := by
      intro t
      show g ((g ^ t) y) = (g ^ (t + 1)) y
      rw [← Equiv.Perm.mul_apply, pow_succ']
    have ha_L : a L = y := hL_eq
    have hb_last : b (L - 1) = w := by
      have h1 : f₂ (b (L - 1)) = y := by
        rw [hf2_b, show L - 1 + 1 = L by omega, ha_L]
      have := congrArg f₂ h1
      simpa [hf2inv, hf2y] using this
    let Aset : Finset (Fin n) := (Finset.range L).image a
    let Bset : Finset (Fin n) := (Finset.range L).image b
    let S : Finset (Fin n) := Aset ∪ Bset
    have hS_f1 : ∀ v, v ∈ S ↔ f₁ v ∈ S := by
      have hdir : ∀ v, v ∈ S → f₁ v ∈ S := by
        intro v hv
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, by simp [b, hf1inv]⟩)
      exact fun v => ⟨hdir v, fun h => by simpa [hf1inv] using hdir (f₁ v) h⟩
    have hS_f2 : ∀ v, v ∈ S ↔ f₂ v ∈ S := by
      have hdir : ∀ v, v ∈ S → f₂ v ∈ S := by
        intro v hv
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          have htL : t < L := Finset.mem_range.mp ht
          by_cases ht0 : t = 0
          · subst ht0
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), ?_⟩)
            rw [hb_last]; exact hf2y.symm
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), ?_⟩)
            have h1 := hf2_b (t - 1)
            rw [show t - 1 + 1 = t by omega] at h1
            have := congrArg f₂ h1
            simpa [hf2inv] using this
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          have htL : t < L := Finset.mem_range.mp ht
          by_cases hlast : t + 1 = L
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, ?_⟩)
            rw [hf2_b, hlast, ha_L]; rfl
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), (hf2_b t).symm⟩)
      exact fun v => ⟨hdir v, fun h => by simpa [hf2inv] using hdir (f₂ v) h⟩
    have hyS : y ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, rfl⟩)
    have hwS : w ∈ S := (hS_f2 y).mp hyS |> fun h => by simpa [hf2y] using h
    by_cases hxS : x ∈ S
    · have hA_hit : ∃ c d : Fin n, c ∈ Aset ∧ d = f₁ c ∧
          ((c = x ∧ d = z') ∨ (c = z' ∧ d = x)) ∧ G.Adj y d := by
        rcases Finset.mem_union.mp hxS with hxA | hxB
        · exact ⟨x, z', hxA, hf1x.symm, Or.inl ⟨rfl, rfl⟩, hyz'⟩
        · rcases Finset.mem_image.mp hxB with ⟨t, ht, htx⟩
          have hz'A : z' ∈ Aset := Finset.mem_image.mpr ⟨t, ht, by rw [← hf1x, ← htx]; simp [b, hf1inv]⟩
          exact ⟨z', x, hz'A, hf1z.symm, Or.inr ⟨rfl, rfl⟩, hxy.symm⟩
      obtain ⟨c, d, hcA, hdc, hcd_xz, hyd⟩ := hA_hit
      rcases Finset.mem_image.mp hcA with ⟨k, hk_range, hkc⟩
      have hkL : k < L := Finset.mem_range.mp hk_range
      have hk0 : 0 < k := by
        by_contra h0
        have hk0' : k = 0 := by omega
        subst hk0'
        have hyc : y = c := hkc
        rcases hcd_xz with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact G.loopless.irrefl y (hyc ▸ hxy)
        · exact G.loopless.irrefl y (hyc ▸ hyz')
      have hdb : d = b k := by rw [hdc, ← hkc]
      let P₁ : Finset (Fin n) := ((Finset.Icc 1 k).image a) ∪ ((Finset.range k).image b)
      let P₂ : Finset (Fin n) := ((Finset.Ioo k L).image a) ∪ ((Finset.Ioo k L).image b)
      have hP1_f2 : ∀ v ∈ P₁, f₂ v ∈ P₁ ∧ v ≠ y ∧ v ≠ w := by
        intro v hv
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          have ht1 := Finset.mem_Icc.mp ht
          have hf2a : f₂ (a t) = b (t - 1) := by
            have h1 := hf2_b (t - 1)
            rw [show t - 1 + 1 = t by omega] at h1
            have := congrArg f₂ h1
            simpa [hf2inv] using this.symm
          refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), hf2a.symm⟩),
            ?_, ?_⟩
          · intro heq; have := ha_inj t 0 (by omega) hL_pos heq; omega
          · intro heq; rw [← hb_last] at heq; exact hab_disj t (L - 1) heq
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          have htk := Finset.mem_range.mp ht
          refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hf2_b t).symm⟩),
            ?_, ?_⟩
          · intro heq; exact (hab_disj 0 t) heq.symm
          · intro heq; rw [← hb_last] at heq
            have := hb_inj t (L - 1) (by omega) (by omega) heq; omega
      have hP2_f1 : ∀ v ∈ P₂, f₁ v ∈ P₂ ∧ v ≠ x ∧ v ≠ z' := by
        intro v hv
        have hnot_cd : ∀ u, u ≠ c → u ≠ d → u ≠ x ∧ u ≠ z' := by
          intro u huc hud
          rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨huc, hud⟩
          · exact ⟨hud, huc⟩
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          have htkL := Finset.mem_Ioo.mp ht
          refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩), ?_⟩
          apply hnot_cd
          · intro heq; rw [← hkc] at heq; have := ha_inj t k htkL.2 hkL heq; omega
          · intro heq; rw [hdb] at heq; exact hab_disj t k heq
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          have htkL := Finset.mem_Ioo.mp ht
          refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, by simp [b, hf1inv]⟩), ?_⟩
          apply hnot_cd
          · intro heq; rw [← hkc] at heq; exact (hab_disj k t) heq.symm
          · intro heq; rw [hdb] at heq; have := hb_inj t k htkL.2 hkL heq; omega
      have hdisj_yd_P1 : y ∉ P₁ ∧ d ∉ P₁ := by
        refine ⟨fun hy1 => (hP1_f2 y hy1).2.1 rfl, fun hd1 => ?_⟩
        rcases Finset.mem_union.mp hd1 with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, _, ht⟩
          rw [hdb] at ht; exact hab_disj t k ht
        · rcases Finset.mem_image.mp hB with ⟨t, ht, htb⟩
          have htk := Finset.mem_range.mp ht
          rw [hdb] at htb; have := hb_inj t k (by omega) hkL htb; omega
      have hdisj_yd_P2 : y ∉ P₂ ∧ d ∉ P₂ := by
        refine ⟨fun hy2 => ?_, fun hd2 => ?_⟩
        · rcases Finset.mem_union.mp hy2 with hA | hB
          · rcases Finset.mem_image.mp hA with ⟨t, ht, hta⟩
            have htkL := Finset.mem_Ioo.mp ht
            have := ha_inj t 0 htkL.2 hL_pos hta; omega
          · rcases Finset.mem_image.mp hB with ⟨t, _, htb⟩
            exact (hab_disj 0 t) htb.symm
        · have ⟨_, hnx, hnz⟩ := hP2_f1 d hd2
          rcases hcd_xz with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hnz rfl
          · exact hnx rfl
      have hP1_P2_disj : Disjoint P₁ P₂ := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_union.mp hv1 with hA1 | hB1 <;>
        rcases Finset.mem_union.mp hv2 with hA2 | hB2
        · rcases Finset.mem_image.mp hA1 with ⟨t1, ht1, rfl⟩
          rcases Finset.mem_image.mp hA2 with ⟨t2, ht2, ht12⟩
          have h1 := Finset.mem_Icc.mp ht1; have h2 := Finset.mem_Ioo.mp ht2
          have := ha_inj t2 t1 h2.2 (by omega) ht12; omega
        · rcases Finset.mem_image.mp hA1 with ⟨t1, _, rfl⟩
          rcases Finset.mem_image.mp hB2 with ⟨t2, _, ht12⟩
          exact hab_disj t1 t2 ht12.symm
        · rcases Finset.mem_image.mp hB1 with ⟨t1, _, rfl⟩
          rcases Finset.mem_image.mp hA2 with ⟨t2, _, ht12⟩
          exact hab_disj t2 t1 ht12
        · rcases Finset.mem_image.mp hB1 with ⟨t1, ht1, rfl⟩
          rcases Finset.mem_image.mp hB2 with ⟨t2, ht2, ht12⟩
          have h1 := Finset.mem_range.mp ht1; have h2 := Finset.mem_Ioo.mp ht2
          have := hb_inj t2 t1 h2.2 (by omega) ht12; omega
      have hP1_sub : P₁ ⊆ S := fun v hv => by
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          have h1 := Finset.mem_Icc.mp ht
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          have h1 := Finset.mem_range.mp ht
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
      have hP2_sub : P₂ ⊆ S := fun v hv => by
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          have h1 := Finset.mem_Ioo.mp ht
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr h1.2, rfl⟩)
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          have h1 := Finset.mem_Ioo.mp ht
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr h1.2, rfl⟩)
      have hS_cover : ∀ v ∈ S, v = y ∨ v = d ∨ v ∈ P₁ ∨ v ∈ P₂ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
          have htL := Finset.mem_range.mp ht
          by_cases ht0 : t = 0
          · left; subst ht0; rfl
          · by_cases htk : t ≤ k
            · right; right; left
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, htk⟩, rfl⟩)
            · right; right; right
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_Ioo.mpr ⟨by omega, htL⟩, rfl⟩)
        · rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
          have htL := Finset.mem_range.mp ht
          by_cases htk : t < k
          · right; right; left
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr htk, rfl⟩)
          · by_cases hteq : t = k
            · right; left; subst hteq; exact hdb.symm
            · right; right; right
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_Ioo.mpr ⟨by omega, htL⟩, rfl⟩)
      let fstar : Fin n → Fin n := fun v =>
        if v = y then d
        else if v = d then y
        else if v ∈ P₁ then f₂ v
        else if v ∈ P₂ then f₁ v
        else f₂ v
      have hyd_ne : y ≠ d := fun heq => G.loopless.irrefl y (heq ▸ hyd)
      have hdS : d ∈ S := by rw [hdc]; exact (hS_f1 c).mp (Finset.mem_union_left _ hcA)
      apply hGno
      refine ⟨fstar, ?_, ?_⟩
      · intro v
        by_cases hvy : v = y
        · rw [hvy]; show G.Adj y (fstar y); dsimp only [fstar]; rw [ite_eq_left rfl]; exact hyd
        · by_cases hvd : v = d
          · rw [hvd]; show G.Adj d (fstar d); dsimp only [fstar]; rw [ite_eq_right (hvd ▸ hvy), ite_eq_left rfl]; exact hyd.symm
          · by_cases hv1 : v ∈ P₁
            · have hf : fstar v = f₂ v := by dsimp only [fstar]; rw [ite_eq_right hvy, ite_eq_right hvd, ite_eq_left hv1]
              rw [hf]
              have ⟨_, hny, hnw⟩ := hP1_f2 v hv1
              rcases hf2adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact h
              · exact absurd rfl hny
              · exact absurd rfl hnw
            · by_cases hv2 : v ∈ P₂
              · have hf : fstar v = f₁ v := by
                  dsimp only [fstar]; rw [ite_eq_right hvy, ite_eq_right hvd, ite_eq_right hv1, ite_eq_left hv2]
                rw [hf]
                have ⟨_, hnx, hnz⟩ := hP2_f1 v hv2
                rcases hf1adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact h
                · exact absurd rfl hnx
                · exact absurd rfl hnz
              · have hf : fstar v = f₂ v := by
                  dsimp only [fstar]; rw [ite_eq_right hvy, ite_eq_right hvd, ite_eq_right hv1, ite_eq_right hv2]
                rw [hf]
                have hv_nS : v ∉ S := fun hvS => by
                  rcases hS_cover v hvS with h | h | h | h
                  · exact hvy h
                  · exact hvd h
                  · exact hv1 h
                  · exact hv2 h
                rcases hf2adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact h
                · exact absurd hyS hv_nS
                · exact absurd hwS hv_nS
      · intro v
        by_cases hvy : v = y
        · rw [hvy]
          have h1 : fstar y = d := by dsimp only [fstar]; rw [ite_eq_left rfl]
          rw [h1]; dsimp only [fstar]; rw [ite_eq_right hyd_ne.symm, ite_eq_left rfl]
        · by_cases hvd : v = d
          · rw [hvd]
            have h1 : fstar d = y := by dsimp only [fstar]; rw [ite_eq_right (hvd ▸ hvy), ite_eq_left rfl]
            rw [h1]; dsimp only [fstar]; rw [ite_eq_left rfl]
          · by_cases hv1 : v ∈ P₁
            · have h1 : fstar v = f₂ v := by dsimp only [fstar]; rw [ite_eq_right hvy, ite_eq_right hvd, ite_eq_left hv1]
              rw [h1]
              have ⟨hfv1, _, _⟩ := hP1_f2 v hv1
              have hn1 : f₂ v ≠ y := fun h => hdisj_yd_P1.1 (h ▸ hfv1)
              have hn2 : f₂ v ≠ d := fun h => hdisj_yd_P1.2 (h ▸ hfv1)
              dsimp only [fstar]; rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hfv1, hf2inv]
            · by_cases hv2 : v ∈ P₂
              · have h1 : fstar v = f₁ v := by
                  dsimp only [fstar]; rw [ite_eq_right hvy, ite_eq_right hvd, ite_eq_right hv1, ite_eq_left hv2]
                rw [h1]
                have ⟨hfv2, _, _⟩ := hP2_f1 v hv2
                have hn1 : f₁ v ≠ y := fun h => hdisj_yd_P2.1 (h ▸ hfv2)
                have hn2 : f₁ v ≠ d := fun h => hdisj_yd_P2.2 (h ▸ hfv2)
                have hn3 : f₁ v ∉ P₁ := Finset.disjoint_right.mp hP1_P2_disj hfv2
                dsimp only [fstar]; rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left hfv2, hf1inv]
              · have h1 : fstar v = f₂ v := by
                  dsimp only [fstar]; rw [ite_eq_right hvy, ite_eq_right hvd, ite_eq_right hv1, ite_eq_right hv2]
                rw [h1]
                have hv_nS : v ∉ S := fun hvS => by
                  rcases hS_cover v hvS with h | h | h | h
                  · exact hvy h
                  · exact hvd h
                  · exact hv1 h
                  · exact hv2 h
                have hfv_nS : f₂ v ∉ S := fun h => hv_nS ((hS_f2 v).mpr h)
                have hn1 : f₂ v ≠ y := fun h => hfv_nS (h ▸ hyS)
                have hn2 : f₂ v ≠ d := fun h => hfv_nS (h ▸ hdS)
                have hn3 : f₂ v ∉ P₁ := fun h => hfv_nS (hP1_sub h)
                have hn4 : f₂ v ∉ P₂ := fun h => hfv_nS (hP2_sub h)
                dsimp only [fstar]; rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4, hf2inv]
    · have hz'S : z' ∉ S := fun h => hxS (by rw [← hf1z]; exact (hS_f1 z').mp h)
      let fstar : Fin n → Fin n := fun v => if v ∈ S then f₁ v else f₂ v
      apply hGno
      refine ⟨fstar, ?_, ?_⟩
      · intro v
        by_cases hvS : v ∈ S
        · have h1 : fstar v = f₁ v := by dsimp only [fstar]; rw [ite_eq_left hvS]
          rw [h1]
          rcases hf1adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h
          · exact absurd hvS hxS
          · exact absurd hvS hz'S
        · have h1 : fstar v = f₂ v := by dsimp only [fstar]; rw [ite_eq_right hvS]
          rw [h1]
          rcases hf2adj v with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h
          · exact absurd hyS hvS
          · exact absurd hwS hvS
      · intro v
        by_cases hvS : v ∈ S
        · have h1 : fstar v = f₁ v := by dsimp only [fstar]; rw [ite_eq_left hvS]
          rw [h1]; dsimp only [fstar]; rw [ite_eq_left ((hS_f1 v).mp hvS), hf1inv]
        · have h1 : fstar v = f₂ v := by dsimp only [fstar]; rw [ite_eq_right hvS]
          have h2 : f₂ v ∉ S := fun h => hvS ((hS_f2 v).mpr h)
          rw [h1]; dsimp only [fstar]; rw [ite_eq_right h2, hf2inv]

/-- Underlying simple graph of a loopless multigraph. -/
def underlyingSimple {n m : ℕ} (G : Multigraph n m) : SimpleGraph (Fin n) where
  Adj x y := G.AdjDrop ∅ x y
  symm := ⟨fun _ _ h => adjDrop_symm.mp h⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨e, _, ⟨rfl, h2⟩ | ⟨h2, rfl⟩⟩
    · exact G.loopless e h2.symm
    · exact G.loopless e h2⟩

lemma reachSet_eq_sgReachSet {n m : ℕ} (G : Multigraph n m)
    (allow : Finset (Fin n)) (x : Fin n) :
    G.reachSet ∅ allow x = sgReachSet (underlyingSimple G) allow x := by
  ext y
  rw [mem_reachSet_iff, mem_sgReachSet_iff]
  constructor
  · rintro ⟨ws, hw⟩
    refine ⟨ws.length, ?_⟩
    induction ws generalizing x with
    | nil => exact hw
    | cons e es ih =>
        rcases hw with ⟨hx, _, hinc, hrest⟩
        have hadj : (underlyingSimple G).Adj x (G.otherEnd e x) :=
          ⟨e, Finset.notMem_empty e, joins_iff_inc_other.mpr ⟨hinc, rfl⟩⟩
        exact ⟨hx, G.otherEnd e x, isValidWalk_start_mem hrest, hadj, ih (G.otherEnd e x) hrest⟩
  · rintro ⟨k, hw⟩
    induction k generalizing x with
    | zero => exact ⟨[], hw⟩
    | succ k ih =>
        rcases hw with ⟨hx, c, _, hadj, hrest⟩
        rcases hadj with ⟨e, _, hj⟩
        obtain ⟨ws, hws⟩ := ih c hrest
        rcases joins_iff_inc_other.mp hj with ⟨hinc, hoth⟩
        exact ⟨e :: ws, hx, Finset.notMem_empty e, hinc, hoth.symm ▸ hws⟩

lemma oddCompCount_eq_sgOddCompCount {n m : ℕ} (G : Multigraph n m) (S : Finset (Fin n)) :
    G.oddCompCount S = sgOddCompCount (underlyingSimple G) S := by
  classical
  dsimp only [Multigraph.oddCompCount, sgOddCompCount, Multigraph.components, sgComponents]
  congr 1
  ext C
  simp [reachSet_eq_sgReachSet]

/-- Full Tutte's 1-factor theorem (sufficiency) for arbitrary loopless multigraphs! -/
theorem tutte_sufficiency_multigraph {n m : ℕ} (G : Multigraph n m)
    (htutte : ∀ S : Finset (Fin n), G.oddCompCount S ≤ S.card) :
    ∃ M : Finset (Fin m), G.IsPerfectMatching M := by
  classical
  have hsg : ∀ S, sgOddCompCount (underlyingSimple G) S ≤ S.card := fun S => by
    rw [← oddCompCount_eq_sgOddCompCount]; exact htutte S
  obtain ⟨f, hfadj, hfinv⟩ := tutte_sufficiency_simple (underlyingSimple G) hsg
  have hex_edge : ∀ x : Fin n, ∃ e : Fin m, G.joins e x (f x) := fun x => by
    have h : G.AdjDrop ∅ x (f x) := hfadj x
    rcases h with ⟨e, _, hj⟩; exact ⟨e, hj⟩
  let pickEdge : Fin n → Fin m := fun x => (hex_edge x).choose
  have hpick_joins : ∀ x, G.joins (pickEdge x) x (f x) := fun x => (hex_edge x).choose_spec
  let reps : Finset (Fin n) := Finset.univ.filter (fun x => x.val < (f x).val)
  let M : Finset (Fin m) := reps.image pickEdge
  refine ⟨M, fun x => ?_⟩
  have hfx_ne : f x ≠ x := fun heq => by
    have h := hfadj x
    rw [heq] at h
    exact (underlyingSimple G).loopless.irrefl x h
  let r := if x.val < (f x).val then x else f x
  have hr_rep : r ∈ reps := by
    simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and, r]
    split_ifs with h
    · exact h
    · rw [hfinv]; have := Fin.val_ne_of_ne hfx_ne; omega
  have hr_inc : G.incVertex (pickEdge r) x := by
    by_cases hlt : x.val < (f x).val
    · have hr_eq : r = x := ite_eq_left hlt
      rw [hr_eq]; exact (joins_iff_inc_other.mp (hpick_joins x)).1
    · have hr_eq : r = f x := ite_eq_right hlt
      rw [hr_eq]
      have hj := hpick_joins (f x)
      rw [hfinv] at hj
      exact (joins_iff_inc_other.mp (joins_symm.mp hj)).1
  have hfilter_eq : M.filter (fun e => G.incVertex e x) = {pickEdge r} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hinc⟩
      have hj := hpick_joins y
      have hy_lt : y.val < (f y).val := (Finset.mem_filter.mp hy).2
      have hx_or : x = y ∨ x = f y := by
        rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h <;> simp_all
      rcases hx_or with rfl | rfl
      · have hr_eq : r = x := ite_eq_left hy_lt
        rw [hr_eq]
      · have hnot : ¬ (f y).val < (f (f y)).val := by rw [hfinv]; omega
        have hr_eq : r = f (f y) := ite_eq_right hnot
        rw [hr_eq, hfinv]
    · rintro rfl
      exact ⟨⟨r, hr_rep, rfl⟩, hr_inc⟩
  rw [hfilter_eq, Finset.card_singleton]

end TutteSufficiency

/-! ### Induced Submultigraphs, Prescribed/Forbidden Edge Petersen Theorems, & 2/3-Port Shores -/

section PrescribedAndPorts

variable {n m : ℕ}

/-- Equivalence: `G[W]` admits a perfect matching iff every `S ⊆ W` satisfies
`oddCompCount_on W S ≤ S.card`. -/
theorem induced_tutte_sufficiency (G : Multigraph n m) (W : Finset (Fin n))
    (htutte : ∀ S : Finset (Fin n), S ⊆ W →
      ((G.components ∅ (W \ S)).filter (fun C => Odd C.card)).card ≤ S.card) :
    ∃ M : Finset (Fin m), G.IsPerfectMatchingOn W M := by
  classical
  let vEquiv : Fin W.card ≃ {x : Fin n // x ∈ W} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let eEquiv : Fin (G.internalEdges W).card ≃ {e : Fin m // e ∈ G.internalEdges W} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (G.internalEdges W))).symm
  let H : Multigraph W.card (G.internalEdges W).card :=
    { u := fun e => vEquiv.symm ⟨G.u (eEquiv e).val, (Finset.mem_filter.mp (eEquiv e).property).2.1⟩
      v := fun e => vEquiv.symm ⟨G.v (eEquiv e).val, (Finset.mem_filter.mp (eEquiv e).property).2.2⟩
      loopless := fun e heq => by
        have := congrArg (fun z => (vEquiv z).val) heq
        simp only [Equiv.apply_symm_apply] at this
        exact G.loopless (eEquiv e).val this }
  have hHu : ∀ e, (vEquiv (H.u e)).val = G.u (eEquiv e).val := fun e => by simp [H]
  have hHv : ∀ e, (vEquiv (H.v e)).val = G.v (eEquiv e).val := fun e => by simp [H]
  let liftV : Finset (Fin W.card) → Finset (Fin n) := fun S => S.image (fun x => (vEquiv x).val)
  have hlift_sub : ∀ S, liftV S ⊆ W := fun S y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact (vEquiv x).property
  have hlift_card : ∀ S, (liftV S).card = S.card := fun S =>
    Finset.card_image_of_injective S fun a b hab => vEquiv.injective (Subtype.ext hab)
  have hreach_iff : ∀ (S : Finset (Fin W.card)) (a b : Fin W.card),
      H.Reachable ∅ (Finset.univ \ S) a b ↔
        G.Reachable ∅ (W \ liftV S) (vEquiv a).val (vEquiv b).val := by
    intro S a b
    have hmem_allow : ∀ x : Fin W.card,
        x ∈ Finset.univ \ S ↔ (vEquiv x).val ∈ W \ liftV S := by
      intro x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, (vEquiv x).property,
        liftV, Finset.mem_image]
      constructor
      · intro hx ⟨y, hyS, hyx⟩
        exact hx ((vEquiv.injective (Subtype.ext hyx)) ▸ hyS)
      · intro h hxS
        exact h ⟨x, hxS, rfl⟩
    constructor
    · rintro ⟨ws, hw⟩
      refine ⟨ws.map (fun e => (eEquiv e).val), ?_⟩
      induction ws generalizing a with
      | nil =>
          rcases hw with ⟨rfl, ha⟩
          exact ⟨rfl, (hmem_allow a).mp ha⟩
      | cons e es ih =>
          rcases hw with ⟨ha, _, hinc, hrest⟩
          refine ⟨(hmem_allow a).mp ha, Finset.notMem_empty _, ?_, ?_⟩
          · rcases hinc with h1 | h1
            · left; rw [← hHu e, h1]
            · right; rw [← hHv e, h1]
          · have hoth : (vEquiv (H.otherEnd e a)).val = G.otherEnd (eEquiv e).val (vEquiv a).val := by
              rcases hinc with h1 | h1
              · rw [← h1, otherEnd_u, hHv e, hHu e, otherEnd_u]
              · rw [← h1, otherEnd_v, hHu e, hHv e, otherEnd_v]
            rw [← hoth]
            exact ih (H.otherEnd e a) hrest
    · rintro ⟨ws, hw⟩
      have hlift_walk : ∀ (l : List (Fin m)) (x y : Fin W.card),
          G.IsValidWalk ∅ (W \ liftV S) (vEquiv x).val (vEquiv y).val l →
          ∃ l' : List (Fin (G.internalEdges W).card), H.IsValidWalk ∅ (Finset.univ \ S) x y l' := by
        intro l
        induction l with
        | nil =>
            intro x y hwl
            have hxy : x = y := vEquiv.injective (Subtype.ext hwl.1)
            exact ⟨[], hxy, (hmem_allow x).mpr hwl.2⟩
        | cons e es ih =>
            intro x y hwl
            rcases hwl with ⟨hx, _, hinc, hrest⟩
            have hoth_mem : G.otherEnd e (vEquiv x).val ∈ W \ liftV S :=
              isValidWalk_start_mem hrest
            have he_int : e ∈ G.internalEdges W := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hinc with hu | hv
              · exact ⟨hu.symm ▸ (vEquiv x).property, by simpa [← hu, otherEnd_u] using (Finset.mem_sdiff.mp hoth_mem).1⟩
              · exact ⟨by simpa [← hv, otherEnd_v] using (Finset.mem_sdiff.mp hoth_mem).1, hv.symm ▸ (vEquiv x).property⟩
            let e' := eEquiv.symm ⟨e, he_int⟩
            have he'_val : (eEquiv e').val = e := by simp [e']
            let z := vEquiv.symm ⟨G.otherEnd e (vEquiv x).val, (Finset.mem_sdiff.mp hoth_mem).1⟩
            have hz_val : (vEquiv z).val = G.otherEnd e (vEquiv x).val := by simp [z]
            obtain ⟨l', hl'⟩ := ih z y (hz_val.symm ▸ hrest)
            have hinc' : H.incVertex e' x := by
              rcases hinc with hu | hv
              · left; apply vEquiv.injective; apply Subtype.ext; rw [hHu e', he'_val, hu]
              · right; apply vEquiv.injective; apply Subtype.ext; rw [hHv e', he'_val, hv]
            have hoth' : H.otherEnd e' x = z := by
              apply vEquiv.injective; apply Subtype.ext
              rw [hz_val]
              rcases hinc' with h1 | h1
              · rw [← h1, otherEnd_u, hHv e', hHu e', he'_val, otherEnd_u]
              · rw [← h1, otherEnd_v, hHu e', hHv e', he'_val, otherEnd_v]
            exact ⟨e' :: l', (hmem_allow x).mpr hx, Finset.notMem_empty _, hinc', hoth' ▸ hl'⟩
      exact hlift_walk ws a b hw
  have hHtutte : ∀ S : Finset (Fin W.card), H.oddCompCount S ≤ S.card := by
    intro S
    have hcomp_eq : (H.components ∅ (Finset.univ \ S)).image liftV =
        G.components ∅ (W \ liftV S) := by
      ext C
      simp only [Finset.mem_image, Multigraph.components]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨(vEquiv a).val, ?_, ?_⟩
        · have ha_s : a ∉ S := (Finset.mem_sdiff.mp ha).2
          refine Finset.mem_sdiff.mpr ⟨(vEquiv a).property, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨b, hbS, hba⟩
          exact ha_s ((vEquiv.injective (Subtype.ext hba)) ▸ hbS)
        · ext y
          simp only [liftV, Finset.mem_image, mem_reachSet_iff, hreach_iff]
          constructor
          · intro hy
            have hyW : y ∈ W := (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (W \ liftV S)
              (vEquiv a).val ((mem_reachSet_iff G ∅ (W \ liftV S) (vEquiv a).val y).mpr hy))).1
            exact ⟨vEquiv.symm ⟨y, hyW⟩, by simpa using hy, by simp⟩
          · rintro ⟨b, hb, rfl⟩; exact hb
      · rintro ⟨y, hy, rfl⟩
        have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
        let a := vEquiv.symm ⟨y, hyW⟩
        have ha : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun haS =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨a, haS, by simp [a]⟩)⟩
        refine ⟨H.reachSet ∅ (Finset.univ \ S) a, ⟨a, ha, rfl⟩, ?_⟩
        ext z
        simp only [liftV, Finset.mem_image, mem_reachSet_iff, hreach_iff]
        have hay : (vEquiv a).val = y := by simp [a]
        rw [hay]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hz
          have hzW : z ∈ W := (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (W \ liftV S)
            y ((mem_reachSet_iff G ∅ (W \ liftV S) y z).mpr hz))).1
          exact ⟨vEquiv.symm ⟨z, hzW⟩, by simpa using hz, by simp⟩
    have hcard_eq : H.oddCompCount S =
        ((G.components ∅ (W \ liftV S)).filter (fun C => Odd C.card)).card := by
      dsimp only [Multigraph.oddCompCount]
      rw [← hcomp_eq]
      have hcomm : ((H.components ∅ (Finset.univ \ S)).image liftV).filter (fun C => Odd C.card) =
          ((H.components ∅ (Finset.univ \ S)).filter (fun C => Odd C.card)).image liftV := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hodd⟩; rw [hlift_card] at hodd; exact ⟨A, ⟨hA, hodd⟩, rfl⟩
        · rintro ⟨A, ⟨hA, hodd⟩, rfl⟩; rw [hlift_card]; exact ⟨⟨A, hA, rfl⟩, hodd⟩
      rw [hcomm, Finset.card_image_of_injective]
      intro A B hAB
      ext x
      have hx : (vEquiv x).val ∈ liftV A ↔ (vEquiv x).val ∈ liftV B := by rw [hAB]
      simp only [liftV, Finset.mem_image] at hx
      constructor
      · intro hxA; rcases hx.mp ⟨x, hxA, rfl⟩ with ⟨y, hyB, hyx⟩
        exact (vEquiv.injective (Subtype.ext hyx)) ▸ hyB
      · intro hxB; rcases hx.mpr ⟨x, hxB, rfl⟩ with ⟨y, hyA, hyx⟩
        exact (vEquiv.injective (Subtype.ext hyx)) ▸ hyA
    rw [hcard_eq, ← hlift_card S]
    exact htutte (liftV S) (hlift_sub S)
  obtain ⟨MH, hMH⟩ := tutte_sufficiency_multigraph H hHtutte
  refine ⟨MH.image (fun e => (eEquiv e).val), ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact (Finset.mem_filter.mp (eEquiv e').property).2
  · intro x hxW
    let x' := vEquiv.symm ⟨x, hxW⟩
    have hx'_val : (vEquiv x').val = x := by simp [x']
    have hfilt : (MH.image (fun e => (eEquiv e).val)).filter (fun e => G.incVertex e x) =
        (MH.filter (fun e' => H.incVertex e' x')).image (fun e' => (eEquiv e').val) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, hinc⟩
        refine ⟨e', ⟨he', ?_⟩, rfl⟩
        rcases hinc with hu | hv
        · left; apply vEquiv.injective; apply Subtype.ext; rw [hHu e', hx'_val, hu]
        · right; apply vEquiv.injective; apply Subtype.ext; rw [hHv e', hx'_val, hv]
      · rintro ⟨e', ⟨he', hinc⟩, rfl⟩
        refine ⟨⟨e', he', rfl⟩, ?_⟩
        rcases hinc with hu | hv
        · left; rw [← hHu e', hu, hx'_val]
        · right; rw [← hHv e', hv, hx'_val]
    rw [hfilt, Finset.card_image_of_injective _ fun a b hab => eEquiv.injective (Subtype.ext hab)]
    exact hMH x'

/-- Section 1.1: Prescribed-edge Tutte inequality `3 o(J - S) ≤ 3 |S| + 4` for `J = G - {u, v}`. -/
theorem prescribed_edge_tutte_ineq {G : Multigraph n m} (hG : G.IsPetersenClass)
    (e₀ : Fin m) (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ \ {G.u e₀, G.v e₀}) :
    3 * ((G.components ∅ ((Finset.univ \ {G.u e₀, G.v e₀}) \ S)).filter
      (fun C => Odd C.card)).card ≤ 3 * S.card + 4 := by
  let T := S ∪ {G.u e₀, G.v e₀}
  have hdiff : (Finset.univ \ {G.u e₀, G.v e₀}) \ S = Finset.univ \ T := by
    ext x; simp [T]; tauto
  rw [hdiff]
  let OC := (G.components ∅ (Finset.univ \ T)).filter (fun C => Odd C.card)
  have hbd_disj : Set.PairwiseDisjoint (OC : Set (Finset (Fin n))) (fun C => G.bd C) := by
    intro C₁ hC₁ C₂ hC₂ hne
    show Disjoint (G.bd C₁) (G.bd C₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := comp_bd_other_in_S (Finset.mem_filter.mp hC₁).1 he₁
    have h2 := comp_bd_other_in_S (Finset.mem_filter.mp hC₂).1 he₂
    have hdisjC := components_pairwise_disjoint G ∅ (Finset.univ \ T) C₁
      (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hne
    have hC1T : Disjoint C₁ T := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨x, _, rfl⟩
      exact Finset.disjoint_left.mpr fun v hv hvT =>
        (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ T) x hv)).2 hvT
    have hC2T : Disjoint C₂ T := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨x, _, rfl⟩
      exact Finset.disjoint_left.mpr fun v hv hvT =>
        (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ T) x hv)).2 hvT
    rcases h1 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
    · exact Finset.disjoint_left.mp hdisjC hu1 hu2
    · exact Finset.disjoint_left.mp hC1T hu1 hu2
    · exact Finset.disjoint_left.mp hC2T hu2 hu1
    · exact Finset.disjoint_left.mp hdisjC hv1 hv2
  have hbd_sub : OC.biUnion (fun C => G.bd C) ⊆ G.bd T := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
    have hCmem := (Finset.mem_filter.mp hC).1
    have hCT : Disjoint C T := by
      rcases Finset.mem_image.mp hCmem with ⟨x, _, rfl⟩
      exact Finset.disjoint_left.mpr fun v hv hvT =>
        (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ T) x hv)).2 hvT
    rcases comp_bd_other_in_S hCmem heC with ⟨huC, hvT⟩ | ⟨hvC, huT⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvT, Finset.disjoint_left.mp hCT huC⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huT, Finset.disjoint_left.mp hCT hvC⟩⟩
  have h3oc : 3 * OC.card ≤ (G.bd T).card := by
    calc 3 * OC.card = ∑ _C ∈ OC, 3 := by simp [mul_comm]
      _ ≤ ∑ C ∈ OC, (G.bd C).card := Finset.sum_le_sum fun C hC =>
          petersenClass_odd_cut_ge_three hG (Finset.mem_filter.mp hC).2
      _ = (OC.biUnion (fun C => G.bd C)).card := (Finset.card_biUnion hbd_disj).symm
      _ ≤ (G.bd T).card := Finset.card_le_card hbd_sub
  have hdisj_S : Disjoint S {G.u e₀, G.v e₀} := by
    rw [Finset.disjoint_left]
    intro x hxS hxuv
    exact (Finset.mem_sdiff.mp (hS hxS)).2 hxuv
  have hT_card : T.card = S.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_S, Finset.card_pair (G.loopless e₀)]
  have hint_pos : 1 ≤ (G.internalEdges T).card :=
    Finset.card_pos.mpr ⟨e₀, by simp [Multigraph.internalEdges, T]⟩
  have hhand := cubic_handshaking_set hG.1 T
  change 3 * OC.card ≤ 3 * S.card + 4
  omega

/-- Helper: parity of odd components of `G[W \ S]` when `W` has even order and `S ⊆ W`. -/
lemma odd_comp_parity_even_W (G : Multigraph n m) {W S : Finset (Fin n)}
    (hWev : Even W.card) (hS : S ⊆ W) :
    ((G.components ∅ (W \ S)).filter (fun C => Odd C.card)).card % 2 = S.card % 2 := by
  let comps := G.components ∅ (W \ S)
  have hunion : comps.biUnion id = W \ S := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, comps, Multigraph.components, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, hx⟩; exact reachSet_subset_allow G ∅ (W \ S) a hx
    · intro hx; exact ⟨G.reachSet ∅ (W \ S) x, ⟨x, hx, rfl⟩, reachSet_self_mem hx⟩
  have hdisj : Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id := fun A hA B hB hne =>
    components_pairwise_disjoint G ∅ (W \ S) A hA B hB hne
  have hcard_ws : (W \ S).card = ∑ C ∈ comps, C.card := by
    have hc := Finset.card_biUnion hdisj
    rw [hunion] at hc
    exact hc
  have hws_add : (W \ S).card + S.card = W.card := Finset.card_sdiff_add_card_eq_card hS
  have hmod := sum_card_mod_two_eq_odd_filter comps
  rcases hWev with ⟨a, ha⟩
  change (comps.filter (fun C => Odd C.card)).card % 2 = S.card % 2
  omega

/-- Unconditional Petersen theorem with one prescribed edge (Section 1.1). -/
theorem petersen_prescribed_edge {G : Multigraph n m} (hG : G.IsPetersenClass)
    (e₀ : Fin m) :
    ∃ M : Finset (Fin m), G.IsPerfectMatching M ∧ e₀ ∈ M := by
  let W := Finset.univ \ {G.u e₀, G.v e₀}
  have hW_even : Even W.card := by
    have ⟨_, hn_even⟩ := cubic_edge_count hG.1
    have hcard : W.card + 2 = n := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({G.u e₀, G.v e₀} : Finset (Fin n)))
      rw [Finset.card_pair (G.loopless e₀), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    rcases hn_even with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have htutte : ∀ S : Finset (Fin n), S ⊆ W →
      ((G.components ∅ (W \ S)).filter (fun C => Odd C.card)).card ≤ S.card := by
    intro S hS
    have h3 : 3 * ((G.components ∅ (W \ S)).filter (fun C => Odd C.card)).card ≤ 3 * S.card + 4 :=
      prescribed_edge_tutte_ineq hG e₀ S hS
    have hpar := odd_comp_parity_even_W G hW_even hS
    omega
  obtain ⟨M', hM'int, hM'deg⟩ := induced_tutte_sufficiency G W htutte
  refine ⟨insert e₀ M', ?_, Finset.mem_insert_self e₀ M'⟩
  intro x
  by_cases hxu : x = G.u e₀
  · subst hxu
    have hfilt : (insert e₀ M').filter (fun e => G.incVertex e (G.u e₀)) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | heM', hinc⟩
        · rfl
        · have ⟨huW, hvW⟩ := hM'int e heM'
          rcases hinc with hu | hv
          · exact absurd (by simp : G.u e₀ ∈ ({G.u e₀, G.v e₀} : Finset (Fin n)))
              (Finset.mem_sdiff.mp (hu ▸ huW)).2
          · exact absurd (by simp : G.u e₀ ∈ ({G.u e₀, G.v e₀} : Finset (Fin n)))
              (Finset.mem_sdiff.mp (hv ▸ hvW)).2
      · rintro rfl; exact ⟨Or.inl rfl, incVertex_u G e⟩
    rw [hfilt, Finset.card_singleton]
  · by_cases hxv : x = G.v e₀
    · subst hxv
      have hfilt : (insert e₀ M').filter (fun e => G.incVertex e (G.v e₀)) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | heM', hinc⟩
          · rfl
          · have ⟨huW, hvW⟩ := hM'int e heM'
            rcases hinc with hu | hv
            · exact absurd (by simp : G.v e₀ ∈ ({G.u e₀, G.v e₀} : Finset (Fin n)))
                (Finset.mem_sdiff.mp (hu ▸ huW)).2
            · exact absurd (by simp : G.v e₀ ∈ ({G.u e₀, G.v e₀} : Finset (Fin n)))
                (Finset.mem_sdiff.mp (hv ▸ hvW)).2
        · rintro rfl; exact ⟨Or.inl rfl, incVertex_v G e⟩
      rw [hfilt, Finset.card_singleton]
    · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxu, hxv]⟩
      have hnot_inc : ¬ G.incVertex e₀ x := by
        rintro (h | h)
        · exact hxu h.symm
        · exact hxv h.symm
      have hfilt : (insert e₀ M').filter (fun e => G.incVertex e x) =
          M'.filter (fun e => G.incVertex e x) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hi⟩
          · exact absurd hi hnot_inc
          · exact ⟨h, hi⟩
        · rintro ⟨h, hi⟩; exact ⟨Or.inr h, hi⟩
      rw [hfilt]
      exact hM'deg x hxW

/-- Unconditional Petersen theorem with one forbidden edge (Section 1.1). -/
theorem petersen_forbidden_edge {G : Multigraph n m} (hG : G.IsPetersenClass)
    (e₀ : Fin m) :
    ∃ M : Finset (Fin m), G.IsPerfectMatching M ∧ e₀ ∉ M := by
  have hdeg : (G.incEdges (G.u e₀)).card = 3 := hG.1 (G.u e₀)
  have he0_mem : e₀ ∈ G.incEdges (G.u e₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, incVertex_u G e₀⟩
  have hpos : 0 < ((G.incEdges (G.u e₀)).erase e₀).card := by
    rw [Finset.card_erase_of_mem he0_mem]; omega
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
  have hne : e₁ ≠ e₀ := (Finset.mem_erase.mp he₁).1
  have hinc₁ : G.incVertex e₁ (G.u e₀) := (Finset.mem_filter.mp (Finset.mem_erase.mp he₁).2).2
  obtain ⟨M, hM, he1M⟩ := petersen_prescribed_edge hG e₁
  refine ⟨M, hM, fun he0M => ?_⟩
  have h1 : e₁ ∈ M.filter (fun e => G.incVertex e (G.u e₀)) := Finset.mem_filter.mpr ⟨he1M, hinc₁⟩
  have h0 : e₀ ∈ M.filter (fun e => G.incVertex e (G.u e₀)) :=
    Finset.mem_filter.mpr ⟨he0M, incVertex_u G e₀⟩
  exact hne (Finset.card_le_one.mp (hM (G.u e₀)).le e₁ h1 e₀ h0)

/-- Section 1.2 (Three ports): For any 3-edge cut shore `X` and any port `p ∈ δ(X)` with
inside endpoint `u ∈ X`, `3 o(G[X] - u - S) ≤ 3 |S| + 4` and `G[X - {u}]` has a perfect matching! -/
theorem three_port_tutte_and_lift {G : Multigraph n m} (hG : G.IsPetersenClass)
    (X : Finset (Fin n)) (h3 : (G.bd X).card = 3)
    (p : Fin m) (hp : p ∈ G.bd X) (u : Fin n) (huX : u ∈ X) (hinc : G.incVertex p u) :
    (∀ S : Finset (Fin n), S ⊆ X.erase u →
      3 * ((G.components ∅ ((X.erase u) \ S)).filter (fun C => Odd C.card)).card ≤
        3 * S.card + 4) ∧
    ∃ M : Finset (Fin m), G.IsPerfectMatchingOn (X.erase u) M := by
  have hineq : ∀ S : Finset (Fin n), S ⊆ X.erase u →
      3 * ((G.components ∅ ((X.erase u) \ S)).filter (fun C => Odd C.card)).card ≤
        3 * S.card + 4 := by
    intro S _hS
    let T := (Finset.univ \ X) ∪ insert u S
    have hallow : (X.erase u) \ S = Finset.univ \ T := by
      ext x; simp only [T, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union,
        Finset.mem_insert, Finset.mem_univ, true_and]; tauto
    rw [hallow]
    let OC := (G.components ∅ (Finset.univ \ T)).filter (fun C => Odd C.card)
    have hbd_disj : Set.PairwiseDisjoint (OC : Set (Finset (Fin n))) (fun C => G.bd C) := by
      intro C₁ hC₁ C₂ hC₂ hne
      show Disjoint (G.bd C₁) (G.bd C₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have h1 := comp_bd_other_in_S (Finset.mem_filter.mp hC₁).1 he₁
      have h2 := comp_bd_other_in_S (Finset.mem_filter.mp hC₂).1 he₂
      have hdisjC := components_pairwise_disjoint G ∅ (Finset.univ \ T) C₁
        (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hne
      have hC1T : Disjoint C₁ T := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨x, _, rfl⟩
        exact Finset.disjoint_left.mpr fun v hv hvT =>
          (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ T) x hv)).2 hvT
      have hC2T : Disjoint C₂ T := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨x, _, rfl⟩
        exact Finset.disjoint_left.mpr fun v hv hvT =>
          (Finset.mem_sdiff.mp (reachSet_subset_allow G ∅ (Finset.univ \ T) x hv)).2 hvT
      rcases h1 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
      · exact Finset.disjoint_left.mp hdisjC hu1 hu2
      · exact Finset.disjoint_left.mp hC1T hu1 hu2
      · exact Finset.disjoint_left.mp hC2T hu2 hu1
      · exact Finset.disjoint_left.mp hdisjC hv1 hv2
    let E_cap := (G.bd X).erase p ∪ ((G.incEdges u).erase p ∪ S.biUnion G.incEdges)
    have hbd_sub : OC.biUnion (fun C => G.bd C) ⊆ E_cap := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
      have hCmem := (Finset.mem_filter.mp hC).1
      have hCsub : C ⊆ X.erase u := by
        rcases Finset.mem_image.mp hCmem with ⟨x, _, rfl⟩
        intro v hv
        have hvT := reachSet_subset_allow G ∅ (Finset.univ \ T) x hv
        rw [← hallow] at hvT
        exact (Finset.mem_sdiff.mp hvT).1
      have hep_ne : e ≠ p := by
        rintro rfl
        have hp_bd := Finset.mem_filter.mp hp
        have hC_ne_u : u ∉ C := fun huC => (Finset.mem_erase.mp (hCsub huC)).1 rfl
        have hC_in_X : ∀ v ∈ C, v ∈ X := fun v hv => (Finset.mem_erase.mp (hCsub hv)).2
        have hpe := comp_bd_other_in_S hCmem heC
        rcases hinc with hu | hv
        · rcases hpe with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hC_ne_u (hu ▸ h1)
          · have hvX := hC_in_X _ h2
            rcases hp_bd.2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
            · exact hnv hvX
            · exact hnu (hu.symm ▸ huX)
        · rcases hpe with ⟨h1, _⟩ | ⟨h2, _⟩
          · have huX' := hC_in_X _ h1
            rcases hp_bd.2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
            · exact hnv (hv.symm ▸ huX)
            · exact hnu huX'
          · exact hC_ne_u (hv ▸ h2)
      have hother_in : ∃ v ∈ T, G.incVertex e v ∧ (∃ w ∈ C, G.joins e w v) := by
        rcases comp_bd_other_in_S hCmem heC with ⟨huC, hvT⟩ | ⟨hvC, huT⟩
        · exact ⟨G.v e, hvT, incVertex_v G e, G.u e, huC, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨G.u e, huT, incVertex_u G e, G.v e, hvC, Or.inr ⟨rfl, rfl⟩⟩
      rcases hother_in with ⟨v, hvT, hincv, w, hwC, hjwv⟩
      rcases Finset.mem_union.mp hvT with hv_out | hv_uS
      · have hv_nX : v ∉ X := (Finset.mem_sdiff.mp hv_out).2
        have hw_X : w ∈ X := (Finset.mem_erase.mp (hCsub hwC)).2
        have he_bdX : e ∈ G.bd X := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hjwv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hw_X, hv_nX⟩
          · exact Or.inr ⟨hw_X, hv_nX⟩
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hep_ne, he_bdX⟩)
      · rcases Finset.mem_insert.mp hv_uS with rfl | hvS
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hep_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincv⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincv⟩⟩))
    have hE_cap_card : E_cap.card ≤ 3 * S.card + 4 := by
      have hp_inc : p ∈ G.incEdges u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      have h1 : ((G.bd X).erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, h3]
      have h2 : ((G.incEdges u).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hp_inc]; have := hG.1 u; dsimp [Multigraph.deg] at this; omega
      have h3S : (S.biUnion G.incEdges).card ≤ 3 * S.card := by
        calc (S.biUnion G.incEdges).card
            ≤ ∑ s ∈ S, (G.incEdges s).card := Finset.card_biUnion_le
          _ = ∑ _s ∈ S, 3 := Finset.sum_congr rfl fun s _ => hG.1 s
          _ = 3 * S.card := by simp [mul_comm]
      have hu1 := Finset.card_union_le ((G.bd X).erase p) ((G.incEdges u).erase p ∪ S.biUnion G.incEdges)
      have hu2 := Finset.card_union_le ((G.incEdges u).erase p) (S.biUnion G.incEdges)
      change ((G.bd X).erase p ∪ ((G.incEdges u).erase p ∪ S.biUnion G.incEdges)).card ≤ 3 * S.card + 4
      omega
    calc 3 * OC.card = ∑ _C ∈ OC, 3 := by simp [mul_comm]
      _ ≤ ∑ C ∈ OC, (G.bd C).card := Finset.sum_le_sum fun C hC =>
          petersenClass_odd_cut_ge_three hG (Finset.mem_filter.mp hC).2
      _ = (OC.biUnion (fun C => G.bd C)).card := (Finset.card_biUnion hbd_disj).symm
      _ ≤ E_cap.card := Finset.card_le_card hbd_sub
      _ ≤ 3 * S.card + 4 := hE_cap_card
  refine ⟨hineq, ?_⟩
  have hX_odd : Odd X.card := by
    have hpar := cubic_cut_parity hG.1 X
    rw [h3] at hpar
    exact Nat.odd_iff.mpr (by omega)
  have hXu_even : Even (X.erase u).card := by
    rw [Finset.card_erase_of_mem huX]
    rcases hX_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  refine induced_tutte_sufficiency G (X.erase u) fun S hS => ?_
  have h3le := hineq S hS
  have hpar := odd_comp_parity_even_W G hXu_even hS
  omega

/-- Section 1.2 (Two ports): Across any 2-edge cut shore `X`, BOTH the 0-port pattern
and the 2-port pattern (with distinct inside endpoints `u₁ ≠ u₂`) exist! -/
theorem two_port_both_patterns_exist {G : Multigraph n m} (hG : G.IsPetersenClass)
    (X : Finset (Fin n)) (_hXne : X.Nonempty) (_hXnu : X ≠ Finset.univ)
    (h2 : (G.bd X).card = 2) :
    (∃ M₀ : Finset (Fin m), G.IsPerfectMatchingOn X M₀) ∧
    (∃ p₁ p₂ : Fin m, p₁ ≠ p₂ ∧ G.bd X = {p₁, p₂} ∧
      ∃ u₁ u₂ : Fin n, u₁ ∈ X ∧ u₂ ∈ X ∧ u₁ ≠ u₂ ∧
        G.incVertex p₁ u₁ ∧ G.incVertex p₂ u₂ ∧
        ∃ M₂ : Finset (Fin m), G.IsPerfectMatchingOn (X \ {u₁, u₂}) M₂) := by
  obtain ⟨p₁, p₂, hpne, hbd_eq⟩ := Finset.card_eq_two.mp h2
  have hp1_bd : p₁ ∈ G.bd X := by rw [hbd_eq]; simp
  have hp2_bd : p₂ ∈ G.bd X := by rw [hbd_eq]; simp
  have hex_in : ∀ p ∈ G.bd X, ∃ u ∈ X, G.incVertex p u ∧ G.otherEnd p u ∉ X := by
    intro p hp
    simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨G.u p, hu, incVertex_u G p, by rwa [otherEnd_u]⟩
    · exact ⟨G.v p, hv, incVertex_v G p, by rwa [otherEnd_v]⟩
  obtain ⟨u₁, hu₁X, hinc₁, hout₁⟩ := hex_in p₁ hp1_bd
  obtain ⟨u₂, hu₂X, hinc₂, hout₂⟩ := hex_in p₂ hp2_bd
  have hu12_ne : u₁ ≠ u₂ := by
    intro heq
    subst heq
    by_cases hsing : X = {u₁}
    · subst hsing
      rw [bd_singleton] at h2
      have := hG.1 u₁
      dsimp [Multigraph.deg] at this
      omega
    · have hne' : (X.erase u₁).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hsing
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxne
          have : x ∈ X.erase u₁ := Finset.mem_erase.mpr ⟨hxne, hx⟩
          rw [hemp] at this; exact Finset.notMem_empty x this
        · rintro rfl; exact hu₁X
      have hnu' : X.erase u₁ ≠ Finset.univ := fun heq =>
        (Finset.mem_erase.mp (heq ▸ Finset.mem_univ u₁)).1 rfl
      have hcut2 := ((petersenClass_iff_cut_ge_two G).mp hG).2 (X.erase u₁) hne' hnu'
      have hsub : G.bd (X.erase u₁) ⊆ (G.incEdges u₁) \ {p₁, p₂} := by
        intro e he
        simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at he
        have he_not_bd : e ∉ G.bd X := by
          intro hbd
          rw [hbd_eq] at hbd
          rcases Finset.mem_insert.mp hbd with rfl | h2'
          · rcases he with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
            · rcases hinc₁ with h | h
              · exact h1 h
              · exact hout₁ (by rw [← h, otherEnd_v] at *; exact h2)
            · rcases hinc₁ with h | h
              · exact hout₁ (by rw [← h, otherEnd_u] at *; exact h2)
              · exact h1 h
          · have rfl_p2 : e = p₂ := Finset.mem_singleton.mp h2'
            subst rfl_p2
            rcases he with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
            · rcases hinc₂ with h | h
              · exact h1 h
              · exact hout₂ (by rw [← h, otherEnd_v] at *; exact h2)
            · rcases hinc₂ with h | h
              · exact hout₂ (by rw [← h, otherEnd_u] at *; exact h2)
              · exact h1 h
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          fun hmem => he_not_bd (by rw [hbd_eq]; exact hmem)⟩
        rcases he with ⟨⟨_, huX'⟩, hnot⟩ | ⟨⟨_, hvX'⟩, hnot⟩
        · by_cases hvX : G.v e ∈ X
          · right; by_contra hne'; exact hnot ⟨hne', hvX⟩
          · exact absurd (show e ∈ G.bd X from Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huX', hvX⟩⟩) he_not_bd
        · by_cases huX' : G.u e ∈ X
          · left; by_contra hne'; exact hnot ⟨hne', huX'⟩
          · exact absurd (show e ∈ G.bd X from Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvX', huX'⟩⟩) he_not_bd
      have hcard_le : ((G.incEdges u₁) \ {p₁, p₂}).card ≤ 1 := by
        have hsub2 : ({p₁, p₂} : Finset (Fin m)) ⊆ G.incEdges u₁ := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | h2'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc₁⟩
          · rw [Finset.mem_singleton.mp h2']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc₂⟩
        have h1 := Finset.card_sdiff_add_card_eq_card hsub2
        rw [Finset.card_pair hpne] at h1
        have hdeg := hG.1 u₁
        dsimp [Multigraph.deg] at hdeg
        omega
      have := (Finset.card_le_card hsub).trans hcard_le
      omega
  refine ⟨?_, p₁, p₂, hpne, hbd_eq, u₁, u₂, hu₁X, hu₂X, hu12_ne, hinc₁, hinc₂, ?_⟩
  · obtain ⟨M, hM, hp1_out⟩ := petersen_forbidden_edge hG p₁
    have hdisj : M ∩ G.bd X = ∅ := by
      rcases perfectMatching_two_cut hG.1 hM h2 with h0 | h2'
      · exact Finset.card_eq_zero.mp h0
      · exfalso
        have hsub : M ∩ G.bd X = G.bd X :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have : p₁ ∈ M ∩ G.bd X := hsub.symm ▸ hp1_bd
        exact hp1_out (Finset.mem_inter.mp this).1
    refine ⟨M ∩ G.internalEdges X, fun e he => (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2,
      fun x hxX => ?_⟩
    have hfilt : (M ∩ G.internalEdges X).filter (fun e => G.incVertex e x) =
        M.filter (fun e => G.incVertex e x) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_inter, Multigraph.internalEdges, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨heM, hinc⟩
        refine ⟨⟨heM, ?_⟩, hinc⟩
        rcases hinc with rfl | rfl
        · refine ⟨hxX, ?_⟩
          by_contra hv_nX
          have hebd : e ∈ G.bd X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hxX, hv_nX⟩⟩
          have : e ∈ M ∩ G.bd X := Finset.mem_inter.mpr ⟨heM, hebd⟩
          rw [hdisj] at this; exact Finset.notMem_empty e this
        · refine ⟨?_, hxX⟩
          by_contra hu_nX
          have hebd : e ∈ G.bd X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hxX, hu_nX⟩⟩
          have : e ∈ M ∩ G.bd X := Finset.mem_inter.mpr ⟨heM, hebd⟩
          rw [hdisj] at this; exact Finset.notMem_empty e this
    rw [hfilt]; exact hM x
  · obtain ⟨M, hM, hp1_in⟩ := petersen_prescribed_edge hG p₁
    have hboth : M ∩ G.bd X = {p₁, p₂} := by
      rcases perfectMatching_two_cut hG.1 hM h2 with h0 | h2'
      · exfalso
        have : p₁ ∈ M ∩ G.bd X := Finset.mem_inter.mpr ⟨hp1_in, hp1_bd⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty p₁ this
      · have hsub := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega : (G.bd X).card ≤ (M ∩ G.bd X).card)
        rw [hsub, hbd_eq]
    have hp2_in : p₂ ∈ M := (Finset.mem_inter.mp (by rw [hboth]; simp)).1
    refine ⟨M ∩ G.internalEdges (X \ {u₁, u₂}),
      fun e he => (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2,
      fun x hx => ?_⟩
    have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
    have hx_ne1 : x ≠ u₁ := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
    have hx_ne2 : x ≠ u₂ := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
    have hfilt : (M ∩ G.internalEdges (X \ {u₁, u₂})).filter (fun e => G.incVertex e x) =
        M.filter (fun e => G.incVertex e x) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_inter, Multigraph.internalEdges, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨heM, hinc⟩
        refine ⟨⟨heM, ?_⟩, hinc⟩
        have he_ne_p1 : e ≠ p₁ := by
          rintro rfl
          rcases hinc₁ with h | h <;> rcases hinc with h' | h'
          · exact hx_ne1 (h'.symm.trans h)
          · exact hout₁ (by rw [← h, otherEnd_u]; exact h'.symm ▸ hxX)
          · exact hout₁ (by rw [← h, otherEnd_v]; exact h'.symm ▸ hxX)
          · exact hx_ne1 (h'.symm.trans h)
        have he_ne_p2 : e ≠ p₂ := by
          rintro rfl
          rcases hinc₂ with h | h <;> rcases hinc with h' | h'
          · exact hx_ne2 (h'.symm.trans h)
          · exact hout₂ (by rw [← h, otherEnd_u]; exact h'.symm ▸ hxX)
          · exact hout₂ (by rw [← h, otherEnd_v]; exact h'.symm ▸ hxX)
          · exact hx_ne2 (h'.symm.trans h)
        have he_not_bd : e ∉ G.bd X := fun hbd => by
          have : e ∈ M ∩ G.bd X := Finset.mem_inter.mpr ⟨heM, hbd⟩
          rw [hboth] at this
          rcases Finset.mem_insert.mp this with rfl | h2'
          · exact he_ne_p1 rfl
          · exact he_ne_p2 (Finset.mem_singleton.mp h2')
        have hnot_u1 : ¬ G.incVertex e u₁ := fun h => by
          have h1 : e ∈ M.filter (fun e' => G.incVertex e' u₁) := Finset.mem_filter.mpr ⟨heM, h⟩
          have h2 : p₁ ∈ M.filter (fun e' => G.incVertex e' u₁) := Finset.mem_filter.mpr ⟨hp1_in, hinc₁⟩
          exact he_ne_p1 (Finset.card_le_one.mp (hM u₁).le e h1 p₁ h2)
        have hnot_u2 : ¬ G.incVertex e u₂ := fun h => by
          have h1 : e ∈ M.filter (fun e' => G.incVertex e' u₂) := Finset.mem_filter.mpr ⟨heM, h⟩
          have h2 : p₂ ∈ M.filter (fun e' => G.incVertex e' u₂) := Finset.mem_filter.mpr ⟨hp2_in, hinc₂⟩
          exact he_ne_p2 (Finset.card_le_one.mp (hM u₂).le e h1 p₂ h2)
        have hu_inX : G.u e ∈ X := by
          rcases hinc with rfl | rfl
          · exact hxX
          · by_contra hu_nX
            exact he_not_bd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hxX, hu_nX⟩⟩)
        have hv_inX : G.v e ∈ X := by
          rcases hinc with rfl | rfl
          · by_contra hv_nX
            exact he_not_bd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hxX, hv_nX⟩⟩)
          · exact hxX
        refine ⟨Finset.mem_sdiff.mpr ⟨hu_inX, ?_⟩, Finset.mem_sdiff.mpr ⟨hv_inX, ?_⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnot_u1 (Or.inl h), fun h => hnot_u2 (Or.inl h)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnot_u1 (Or.inr h), fun h => hnot_u2 (Or.inr h)⟩
    rw [hfilt]; exact hM x

end PrescribedAndPorts

end PetersenNC
