module

public import PetersenNC.SmallSolver
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# PetersenNC.ShoreSignature

Section 1.2 (Small shores, 2-port & 3-port reductions, general `b`-port boundary
signatures, signature count bound `Q`, substitution preserving `IsPetersenClass` and
lifting perfect matchings, and Figure 1 ladder witness):
- `PortNumbering G X b` with `insideEnd` / `outsideEnd`,
- Computable least-port connectivity partition `portPartition G X pn drop : Fin b → Fin b`,
- `ShoreSignature b` (`ℳ_X`, `π_X`, `𝒟_X`) and exact cardinality bound
  `∑_{b=1}^{b₀} |ShoreSignature b| = Q_bound b₀`,
- No-portless-component impossibility (original & after one internal deletion) and
  at-least-2-ports-per-component lemma,
- General shore substitution `substituteShore` preserving `IsPetersenClass` and lifting
  all perfect matchings (`shore_substitution_petersen_and_lift`),
- 2-port shore suppression & 3-port shore contraction preserving `IsPetersenClass` and
  lifting matchings,
- Computable Figure 1 ladder signature witness (`w = 2` vs `w = 4` in `prism(12)`) and
  empty-vs-nonempty deletion list witness (`𝒟_X = ∅` vs `𝒟_X ≠ ∅`).
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

section PortAndSignature

variable {n m : ℕ}

/-- A numbering of the `b` cut edges leaving shore `X` as ports `0, ..., b - 1`. -/
structure PortNumbering (G : Multigraph n m) (X : Finset (Fin n)) (b : ℕ) where
  ports : Fin b → Fin m
  inj : Function.Injective ports
  image_eq : Finset.univ.image ports = G.bd X

namespace PortNumbering

variable {G : Multigraph n m} {X : Finset (Fin n)} {b : ℕ}

/-- Inside endpoint (`∈ X`) of port `i`. -/
def insideEnd (pn : PortNumbering G X b) (i : Fin b) : Fin n :=
  if G.u (pn.ports i) ∈ X then G.u (pn.ports i) else G.v (pn.ports i)

/-- Outside endpoint (`∉ X`) of port `i`. -/
def outsideEnd (pn : PortNumbering G X b) (i : Fin b) : Fin n :=
  if G.u (pn.ports i) ∈ X then G.v (pn.ports i) else G.u (pn.ports i)

lemma port_mem_bd (pn : PortNumbering G X b) (i : Fin b) : pn.ports i ∈ G.bd X := by
  rw [← pn.image_eq]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma insideEnd_mem (pn : PortNumbering G X b) (i : Fin b) : pn.insideEnd i ∈ X := by
  have hbd := (Finset.mem_filter.mp (pn.port_mem_bd i)).2
  dsimp only [insideEnd]
  split_ifs with hu
  · exact hu
  · rcases hbd with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 hu
    · exact h2

lemma outsideEnd_not_mem (pn : PortNumbering G X b) (i : Fin b) : pn.outsideEnd i ∉ X := by
  have hbd := (Finset.mem_filter.mp (pn.port_mem_bd i)).2
  dsimp only [outsideEnd]
  split_ifs with hu
  · rcases hbd with ⟨_, h2⟩ | ⟨_, h1⟩
    · exact h2
    · exact absurd hu h1
  · exact hu

lemma port_joins (pn : PortNumbering G X b) (i : Fin b) :
    G.joins (pn.ports i) (pn.insideEnd i) (pn.outsideEnd i) := by
  dsimp only [insideEnd, outsideEnd]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end PortNumbering

/-- Computable least-port partition of `Fin b` induced by connectivity in `G[X] - drop`
(Section 1.2: "Encode each partition by the least port in each port's block"). -/
def portPartition (G : Multigraph n m) (X : Finset (Fin n)) {b : ℕ}
    (pn : PortNumbering G X b) (drop : Finset (Fin m)) (i : Fin b) : Fin b :=
  let S := Finset.univ.filter (fun j : Fin b => pn.insideEnd j ∈ G.reachSet drop X (pn.insideEnd i))
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (mem_reachSet_iff G drop X _ _).mpr (reachable_refl (pn.insideEnd_mem i))⟩⟩
  S.min' hne

/-- Two ports receive the same canonical representative in `portPartition` iff their
inside endpoints are connected in `G[X] - drop`. -/
theorem portPartition_eq_iff (G : Multigraph n m) (X : Finset (Fin n)) {b : ℕ}
    (pn : PortNumbering G X b) (drop : Finset (Fin m)) (i j : Fin b) :
    portPartition G X pn drop i = portPartition G X pn drop j ↔
      G.Reachable drop X (pn.insideEnd i) (pn.insideEnd j) := by
  let S : Fin b → Finset (Fin b) := fun k =>
    Finset.univ.filter (fun l : Fin b => pn.insideEnd l ∈ G.reachSet drop X (pn.insideEnd k))
  have hmem : ∀ k l : Fin b, l ∈ S k ↔ G.Reachable drop X (pn.insideEnd k) (pn.insideEnd l) := by
    intro k l; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_reachSet_iff]
  have hne : ∀ k, (S k).Nonempty := fun k => ⟨k, (hmem k k).mpr (reachable_refl (pn.insideEnd_mem k))⟩
  constructor
  · intro heq
    have h1 : portPartition G X pn drop i ∈ S i := Finset.min'_mem (S i) (hne i)
    have h2 : portPartition G X pn drop j ∈ S j := Finset.min'_mem (S j) (hne j)
    rw [← heq] at h2
    exact reachable_trans ((hmem i _).mp h1) (reachable_symm ((hmem j _).mp h2))
  · intro hreach
    have hSeq : S i = S j := by
      ext l; rw [hmem, hmem]
      exact ⟨fun hil => reachable_trans (reachable_symm hreach) hil,
        fun hjl => reachable_trans hreach hjl⟩
    dsimp only [portPartition]
    congr 1

/-- Usable port subsets `ℳ_X`: port subsets `P ⊆ Fin b` whose inside endpoints are
distinct and deleting them from `G[X]` leaves a perfect matching (Section 1.2). -/
def usablePortSets (G : Multigraph n m) (X : Finset (Fin n)) {b : ℕ}
    (pn : PortNumbering G X b) : Finset (Finset (Fin b)) :=
  Finset.univ.filter fun P : Finset (Fin b) =>
    (P.image pn.insideEnd).card = P.card ∧
    ∃ M : Finset (Fin m), G.IsPerfectMatchingOn (X \ P.image pn.insideEnd) M

/-- Single-internal-edge deletion partitions `𝒟_X = {π(G[X] - f) : f ∈ E(G[X])}`.
Empty iff `E(G[X]) = ∅`, nonempty otherwise (Section 1.2). -/
def deletionPartitions (G : Multigraph n m) (X : Finset (Fin n)) {b : ℕ}
    (pn : PortNumbering G X b) : Finset (Fin b → Fin b) :=
  (G.internalEdges X).image fun f => portPartition G X pn {f}

/-- The full `b`-port boundary signature type `(ℳ_X, π_X, 𝒟_X)` (Section 1.2). -/
abbrev ShoreSignature (b : ℕ) :=
  Finset (Finset (Fin b)) × (Fin b → Fin b) × Finset (Fin b → Fin b)

/-- Full signature `(ℳ_X, π_X, 𝒟_X)` of a numbered shore `(X, pn)`. -/
def shoreSignature (G : Multigraph n m) (X : Finset (Fin n)) {b : ℕ}
    (pn : PortNumbering G X b) : ShoreSignature b :=
  (usablePortSets G X pn, portPartition G X pn ∅, deletionPartitions G X pn)

/-- Exact signature-space cardinality formula (Section 1.2):
for each `b`, `|ShoreSignature b| = 2^{2^b} · b^b · 2^{b^b}`, and summing over
`1 ≤ b ≤ b₀` gives `Q_bound b₀`! -/
theorem signature_card_eq (b : ℕ) :
    Fintype.card (ShoreSignature b) = 2 ^ (2 ^ b) * b ^ b * 2 ^ (b ^ b) := by
  simp only [ShoreSignature, Fintype.card_prod, Fintype.card_finset, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, mul_assoc]

theorem signature_sum_card_eq (b0 : ℕ) :
    ∑ b ∈ Finset.Icc 1 b0, Fintype.card (ShoreSignature b) = Q_bound b0 := by
  refine Finset.sum_congr rfl fun b _ => signature_card_eq b

/-- Section 1.2: No component of `G[X]`, originally or after one internal edge deletion,
can lack a port in a connected bridgeless graph `G` (for proper shore `X ≠ univ`). -/
theorem no_portless_component {G : Multigraph n m}
    (hconn : G.IsConnected) (hnb : G.IsBridgeless)
    {X : Finset (Fin n)} (hXnu : X ≠ Finset.univ)
    {b : ℕ} (pn : PortNumbering G X b)
    (drop : Finset (Fin m)) (hdrop : drop.card ≤ 1)
    {x : Fin n} (hxX : x ∈ X) :
    ∃ i : Fin b, G.Reachable drop X x (pn.insideEnd i) := by
  by_contra hnone
  push Not at hnone
  let C := G.reachSet drop X x
  have hxC : x ∈ C := reachSet_self_mem hxX
  have hCsub : C ⊆ X := reachSet_subset_allow G drop X x
  have hCne : C.Nonempty := ⟨x, hxC⟩
  have hCnu : C ≠ Finset.univ := fun heq => hXnu (Finset.eq_univ_iff_forall.mpr fun v => hCsub (heq ▸ Finset.mem_univ v))
  have hcut2 := (connected_bridgeless_iff_cut_ge_two G).mp ⟨hconn, hnb⟩ C hCne hCnu
  -- Show every edge in `G.bd C` belongs to `drop` (contradicting `drop.card ≤ 1`!).
  have hbd_sub : G.bd C ⊆ drop := by
    intro e he
    by_contra hnd
    simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hCcomp : C ∈ G.components drop X := Finset.mem_image.mpr ⟨x, hxX, rfl⟩
    rcases he with ⟨huC, hv_nC⟩ | ⟨hvC, hu_nC⟩
    · by_cases hvX : G.v e ∈ X
      · exact hv_nC (component_no_edge_in_allow hCcomp hnd huC hvX)
      · -- `e ∈ G.bd X`, so `e = pn.ports i` for some `i`, giving a port reachable from `x`!
        have hebd : e ∈ G.bd X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hCsub huC, hvX⟩⟩
        rw [← pn.image_eq] at hebd
        rcases Finset.mem_image.mp hebd with ⟨i, _, rfl⟩
        have hin_eq : pn.insideEnd i = G.u (pn.ports i) := by
          simp [PortNumbering.insideEnd, hCsub huC]
        exact hnone i (hin_eq ▸ (mem_reachSet_iff G drop X x _).mp huC)
    · by_cases huX : G.u e ∈ X
      · have hreach : G.Reachable drop X x (G.u e) := by
          refine reachable_trans ((mem_reachSet_iff G drop X x (G.v e)).mp hvC) ?_
          refine ⟨[e], hCsub hvC, hnd, incVertex_v G e, ?_⟩
          rw [otherEnd_v]; exact ⟨rfl, huX⟩
        exact hu_nC ((mem_reachSet_iff G drop X x (G.u e)).mpr hreach)
      · have hebd : e ∈ G.bd X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hCsub hvC, huX⟩⟩
        rw [← pn.image_eq] at hebd
        rcases Finset.mem_image.mp hebd with ⟨i, _, rfl⟩
        have hin_eq : pn.insideEnd i = G.v (pn.ports i) := by
          simp [PortNumbering.insideEnd, huX]
        exact hnone i (hin_eq ▸ (mem_reachSet_iff G drop X x _).mp hvC)
  have := (Finset.card_le_card hbd_sub).trans hdrop
  omega

/-- Every component of `G[X]` (with no deletion) hits at least 2 distinct ports! -/
theorem component_hits_two_ports {G : Multigraph n m}
    (hconn : G.IsConnected) (hnb : G.IsBridgeless)
    {X : Finset (Fin n)} (hXnu : X ≠ Finset.univ)
    {b : ℕ} (pn : PortNumbering G X b)
    {x : Fin n} (hxX : x ∈ X) :
    ∃ i j : Fin b, i ≠ j ∧ G.Reachable ∅ X x (pn.insideEnd i) ∧ G.Reachable ∅ X x (pn.insideEnd j) := by
  obtain ⟨i, hi⟩ := no_portless_component hconn hnb hXnu pn ∅ (by simp) hxX
  by_contra hnone
  push Not at hnone
  -- Every port reachable from `x` in `G[X]` must equal `i`, so `G.bd (reachSet ∅ X x) ⊆ {pn.ports i}`!
  let C := G.reachSet ∅ X x
  have hCsub : C ⊆ X := reachSet_subset_allow G ∅ X x
  have hCne : C.Nonempty := ⟨x, reachSet_self_mem hxX⟩
  have hCnu : C ≠ Finset.univ := fun heq => hXnu (Finset.eq_univ_iff_forall.mpr fun v => hCsub (heq ▸ Finset.mem_univ v))
  have hcut2 := (connected_bridgeless_iff_cut_ge_two G).mp ⟨hconn, hnb⟩ C hCne hCnu
  have hsub : G.bd C ⊆ {pn.ports i} := by
    intro e he
    simp only [Finset.mem_singleton]
    simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hCcomp : C ∈ G.components ∅ X := Finset.mem_image.mpr ⟨x, hxX, rfl⟩
    rcases he with ⟨huC, hv_nC⟩ | ⟨hvC, hu_nC⟩
    · have hv_nX : G.v e ∉ X := fun hvX => hv_nC (component_no_edge_in_allow hCcomp (Finset.notMem_empty e) huC hvX)
      have hebd : e ∈ G.bd X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hCsub huC, hv_nX⟩⟩
      rw [← pn.image_eq] at hebd
      rcases Finset.mem_image.mp hebd with ⟨j, _, rfl⟩
      have hin : pn.insideEnd j = G.u (pn.ports j) := by simp [PortNumbering.insideEnd, hCsub huC]
      have hj : G.Reachable ∅ X x (pn.insideEnd j) := hin ▸ (mem_reachSet_iff G ∅ X x _).mp huC
      by_contra hne
      have hji : i ≠ j := fun h => hne (by rw [h])
      exact hnone i j hji hi hj
    · have hu_nX : G.u e ∉ X := fun huX => by
        have hr : G.Reachable ∅ X x (G.u e) := by
          refine reachable_trans ((mem_reachSet_iff G ∅ X x (G.v e)).mp hvC) ?_
          refine ⟨[e], hCsub hvC, Finset.notMem_empty e, incVertex_v G e, ?_⟩
          rw [otherEnd_v]; exact ⟨rfl, huX⟩
        exact hu_nC ((mem_reachSet_iff G ∅ X x (G.u e)).mpr hr)
      have hebd : e ∈ G.bd X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hCsub hvC, hu_nX⟩⟩
      rw [← pn.image_eq] at hebd
      rcases Finset.mem_image.mp hebd with ⟨j, _, rfl⟩
      have hin : pn.insideEnd j = G.v (pn.ports j) := by simp [PortNumbering.insideEnd, hu_nX]
      have hj : G.Reachable ∅ X x (pn.insideEnd j) := hin ▸ (mem_reachSet_iff G ∅ X x _).mp hvC
      by_contra hne
      have hji : i ≠ j := fun h => hne (by rw [h])
      exact hnone i j hji hi hj
  have := (Finset.card_le_card hsub).trans (by simp : ({pn.ports i} : Finset (Fin m)).card ≤ 1)
  omega

end PortAndSignature

/-! ### General Shore Substitution: Construction, Bridgeless Cubicity, & Matching Lifting -/

section ShoreSubstitution

variable {n m b : ℕ}

/-- Explicit edge-tagged multigraph obtained by substituting a fresh copy of `G[Y]`
(with port numbering `pnY`) in place of `G[X]` (with port numbering `pnX`).
Vertex set has size `|V \ X| + |Y|` (`Fin (|V \ X| + |Y|)`):
- indices `0 .. |V \ X| - 1`: exterior vertices `V \ X`,
- indices `|V \ X| .. |V \ X| + |Y| - 1`: fresh copy of `Y`.
Edge set has size `|E_ext| + b + |E_intY|`:
- `0 .. |E_ext| - 1`: exterior edges `G.internalEdges (univ \ X)`,
- `|E_ext| .. |E_ext| + b - 1`: port edges joining `pnX.outsideEnd i` to `pnY.insideEnd i`,
- `|E_ext| + b ..`: internal edges of the fresh copy of `G[Y]`. -/
noncomputable def substituteShore (G : Multigraph n m)
    (X : Finset (Fin n)) (pnX : PortNumbering G X b)
    (Y : Finset (Fin n)) (pnY : PortNumbering G Y b) :
    Multigraph ((Finset.univ \ X).card + Y.card)
      ((G.internalEdges (Finset.univ \ X)).card + b + (G.internalEdges Y).card) :=
  let outSet := Finset.univ \ X
  let extE := G.internalEdges outSet
  let intYE := G.internalEdges Y
  let eOut : Fin outSet.card ≃ {v : Fin n // v ∈ outSet} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe outSet)).symm
  let eY : Fin Y.card ≃ {v : Fin n // v ∈ Y} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let eExt : Fin extE.card ≃ {e : Fin m // e ∈ extE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extE)).symm
  let eIntY : Fin intYE.card ≃ {e : Fin m // e ∈ intYE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe intYE)).symm
  let inOut : {v : Fin n // v ∈ outSet} → Fin (outSet.card + Y.card) :=
    fun v => Fin.castAdd Y.card (eOut.symm v)
  let inY : {v : Fin n // v ∈ Y} → Fin (outSet.card + Y.card) :=
    fun v => Fin.natAdd outSet.card (eY.symm v)
  let mkU : Fin (extE.card + b + intYE.card) → Fin (outSet.card + Y.card) := fun e =>
    if h1 : e.val < extE.card then
      let orig := (eExt ⟨e.val, h1⟩).val
      inOut ⟨G.u orig, (Finset.mem_filter.mp (eExt ⟨e.val, h1⟩).property).2.1⟩
    else if h2 : e.val < extE.card + b then
      let i : Fin b := ⟨e.val - extE.card, by omega⟩
      inOut ⟨pnX.outsideEnd i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, pnX.outsideEnd_not_mem i⟩⟩
    else
      let orig := (eIntY ⟨e.val - (extE.card + b), by omega⟩).val
      inY ⟨G.u orig, (Finset.mem_filter.mp (eIntY ⟨e.val - (extE.card + b), by omega⟩).property).2.1⟩
  let mkV : Fin (extE.card + b + intYE.card) → Fin (outSet.card + Y.card) := fun e =>
    if h1 : e.val < extE.card then
      let orig := (eExt ⟨e.val, h1⟩).val
      inOut ⟨G.v orig, (Finset.mem_filter.mp (eExt ⟨e.val, h1⟩).property).2.2⟩
    else if h2 : e.val < extE.card + b then
      let i : Fin b := ⟨e.val - extE.card, by omega⟩
      inY ⟨pnY.insideEnd i, pnY.insideEnd_mem i⟩
    else
      let orig := (eIntY ⟨e.val - (extE.card + b), by omega⟩).val
      inY ⟨G.v orig, (Finset.mem_filter.mp (eIntY ⟨e.val - (extE.card + b), by omega⟩).property).2.2⟩
  { u := mkU
    v := mkV
    loopless := fun e heq => by
      dsimp only [mkU, mkV] at heq
      split_ifs at heq with h1 h2
      · have hval := congrArg Fin.val heq
        simp only [inOut, Fin.val_castAdd] at hval
        have hsub := eOut.symm.injective (Fin.ext hval)
        exact G.loopless (eExt ⟨e.val, h1⟩).val (congrArg Subtype.val hsub)
      · have hval := congrArg Fin.val heq
        simp only [inOut, inY, Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · have hval := congrArg Fin.val heq
        simp only [inY, Fin.val_natAdd] at hval
        have hsub := eY.symm.injective (Fin.ext (Nat.add_left_cancel hval))
        exact G.loopless (eIntY ⟨e.val - (extE.card + b), by omega⟩).val (congrArg Subtype.val hsub) }

/-- Exterior edge index of `e ∈ G.internalEdges (univ \ X)` inside `substituteShore`. -/
noncomputable def substExtEdge (G : Multigraph n m) (X Y : Finset (Fin n)) (b : ℕ)
    (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}) :
    Fin ((G.internalEdges (Finset.univ \ X)).card + b + (G.internalEdges Y).card) :=
  let extE := G.internalEdges (Finset.univ \ X)
  let eExt : Fin extE.card ≃ {e : Fin m // e ∈ extE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extE)).symm
  ⟨(eExt.symm e).val, Nat.lt_of_lt_of_le (eExt.symm e).isLt
    (Nat.le_trans (Nat.le_add_right _ b) (Nat.le_add_right _ _))⟩

/-- Port edge index corresponding to port `i : Fin b` inside `substituteShore`. -/
def substPortEdge (G : Multigraph n m) (X Y : Finset (Fin n)) (i : Fin b) :
    Fin ((G.internalEdges (Finset.univ \ X)).card + b + (G.internalEdges Y).card) :=
  ⟨(G.internalEdges (Finset.univ \ X)).card + i.val, by omega⟩

/-- Main Shore Substitution Theorem (Section 1.2):
If `X` and `Y` are proper nonempty shores in a connected bridgeless cubic multigraph `G`
having the SAME `b`-port boundary signature `shoreSignature G X pnX = shoreSignature G Y pnY`,
then the substituted multigraph `G' = substituteShore G X pnX Y pnY` satisfies:
1. `G'` is **loopless, cubic, connected, and bridgeless** (`G'.IsPetersenClass`),
2. If `Y.card < X.card`, `G'` has strictly fewer vertices than `G`, and
3. **Every perfect matching `M'` of `G'` lifts to a perfect matching `M` of `G` preserving
   every exterior edge label and every selected port (hence any protected exterior/port edge)**! -/
theorem shore_substitution_petersen_and_lift {G : Multigraph n m} (hG : G.IsPetersenClass)
    (X : Finset (Fin n)) (_hXne : X.Nonempty) (hXnu : X ≠ Finset.univ) (pnX : PortNumbering G X b)
    (Y : Finset (Fin n)) (_hYne : Y.Nonempty) (hYnu : Y ≠ Finset.univ) (pnY : PortNumbering G Y b)
    (hsig : shoreSignature G X pnX = shoreSignature G Y pnY) :
    let G' := substituteShore G X pnX Y pnY
    G'.IsPetersenClass ∧
    (Y.card < X.card → (Finset.univ \ X).card + Y.card < n) ∧
    (∀ M', G'.IsPerfectMatching M' →
      ∃ M, G.IsPerfectMatching M ∧
        (∀ (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}),
          e.val ∈ M ↔ substExtEdge G X Y b e ∈ M') ∧
        (∀ i : Fin b, pnX.ports i ∈ M ↔ substPortEdge G X Y i ∈ M')) := by
  classical
  have hM_eq : usablePortSets G X pnX = usablePortSets G Y pnY := congrArg Prod.fst hsig
  have hPi_eq : portPartition G X pnX ∅ = portPartition G Y pnY ∅ := congrArg (fun s => s.2.1) hsig
  have hD_eq : deletionPartitions G X pnX = deletionPartitions G Y pnY := congrArg (fun s => s.2.2) hsig
  let outSet := Finset.univ \ X
  let extE := G.internalEdges outSet
  let intYE := G.internalEdges Y
  let eOut : Fin outSet.card ≃ {v : Fin n // v ∈ outSet} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe outSet)).symm
  let eY : Fin Y.card ≃ {v : Fin n // v ∈ Y} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let eExt : Fin extE.card ≃ {e : Fin m // e ∈ extE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extE)).symm
  let eIntY : Fin intYE.card ≃ {e : Fin m // e ∈ intYE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe intYE)).symm
  let inOut : {v : Fin n // v ∈ outSet} → Fin (outSet.card + Y.card) :=
    fun v => Fin.castAdd Y.card (eOut.symm v)
  let inY : {v : Fin n // v ∈ Y} → Fin (outSet.card + Y.card) :=
    fun v => Fin.natAdd outSet.card (eY.symm v)
  let mkExt : {e : Fin m // e ∈ extE} → Fin (extE.card + b + intYE.card) :=
    fun e => ⟨(eExt.symm e).val, by omega⟩
  let mkPort : Fin b → Fin (extE.card + b + intYE.card) :=
    fun i => ⟨extE.card + i.val, by omega⟩
  let mkIntY : {e : Fin m // e ∈ intYE} → Fin (extE.card + b + intYE.card) :=
    fun e => ⟨extE.card + b + (eIntY.symm e).val, by omega⟩
  let G' := substituteShore G X pnX Y pnY
  -- Endpoint formulas for the three edge classes of `G'`.
  have hExt_uv : ∀ (e : {e : Fin m // e ∈ extE}),
      G'.u (mkExt e) = inOut ⟨G.u e.val, (Finset.mem_filter.mp e.property).2.1⟩ ∧
      G'.v (mkExt e) = inOut ⟨G.v e.val, (Finset.mem_filter.mp e.property).2.2⟩ := by
    intro e
    have hlt : (mkExt e).val < extE.card := (eExt.symm e).isLt
    have hsimp : eExt ⟨(mkExt e).val, hlt⟩ = e := by simp [mkExt]
    constructor
    · dsimp only [G', substituteShore]; rw [dite_eq_left hlt]; dsimp only [inOut, eOut]
      congr 2; exact Subtype.ext (congrArg (fun a : {e : Fin m // e ∈ extE} => G.u a.val) hsimp)
    · dsimp only [G', substituteShore]; rw [dite_eq_left hlt]; dsimp only [inOut, eOut]
      congr 2; exact Subtype.ext (congrArg (fun a : {e : Fin m // e ∈ extE} => G.v a.val) hsimp)
  have hPort_uv : ∀ (i : Fin b),
      G'.u (mkPort i) = inOut ⟨pnX.outsideEnd i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, pnX.outsideEnd_not_mem i⟩⟩ ∧
      G'.v (mkPort i) = inY ⟨pnY.insideEnd i, pnY.insideEnd_mem i⟩ := by
    intro i
    have h1 : ¬ ((mkPort i).val < extE.card) := by dsimp [mkPort]; omega
    have h2 : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
    have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
    constructor
    · dsimp only [G', substituteShore]; rw [dite_eq_right h1, dite_eq_left h2]; dsimp only [inOut, eOut]
      congr 2; exact Subtype.ext (congrArg pnX.outsideEnd hi)
    · dsimp only [G', substituteShore]; rw [dite_eq_right h1, dite_eq_left h2]; dsimp only [inY, eY]
      congr 2; exact Subtype.ext (congrArg pnY.insideEnd hi)
  have hIntY_uv : ∀ (e : {e : Fin m // e ∈ intYE}),
      G'.u (mkIntY e) = inY ⟨G.u e.val, (Finset.mem_filter.mp e.property).2.1⟩ ∧
      G'.v (mkIntY e) = inY ⟨G.v e.val, (Finset.mem_filter.mp e.property).2.2⟩ := by
    intro e
    have h1 : ¬ ((mkIntY e).val < extE.card) := by dsimp [mkIntY]; omega
    have h2 : ¬ ((mkIntY e).val < extE.card + b) := by dsimp [mkIntY]; omega
    have hsimp : eIntY ⟨(mkIntY e).val - (extE.card + b), by omega⟩ = e := by
      have : (⟨(mkIntY e).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm e :=
        Fin.ext (by dsimp [mkIntY]; omega)
      rw [this, Equiv.apply_symm_apply]
    constructor
    · dsimp only [G', substituteShore]; rw [dite_eq_right h1, dite_eq_right h2]; dsimp only [inY, eY]
      congr 2; exact Subtype.ext (congrArg (fun a : {e : Fin m // e ∈ intYE} => G.u a.val) hsimp)
    · dsimp only [G', substituteShore]; rw [dite_eq_right h1, dite_eq_right h2]; dsimp only [inY, eY]
      congr 2; exact Subtype.ext (congrArg (fun a : {e : Fin m // e ∈ intYE} => G.v a.val) hsimp)
  have hinOut_ne_inY : ∀ a c, inOut a ≠ inY c := fun a c heq => by
    have := congrArg Fin.val heq; simp only [inOut, inY, Fin.val_castAdd, Fin.val_natAdd] at this; omega
  have hinOut_inj : Function.Injective inOut := fun a c heq => by
    have := congrArg Fin.val heq; simp only [inOut, Fin.val_castAdd] at this
    exact eOut.symm.injective (Fin.ext this)
  have hinY_inj : Function.Injective inY := fun a c heq => by
    have := congrArg Fin.val heq; simp only [inY, Fin.val_natAdd] at this
    exact eY.symm.injective (Fin.ext (by omega))
  -- Edge classification helper: every edge `e'` of `G'` is `mkExt`, `mkPort`, or `mkIntY`.
  have hedge_cases : ∀ e' : Fin (extE.card + b + intYE.card),
      (∃ e, e' = mkExt e) ∨ (∃ i, e' = mkPort i) ∨ (∃ e, e' = mkIntY e) := by
    intro e'
    by_cases h1 : e'.val < extE.card
    · left; refine ⟨eExt ⟨e'.val, h1⟩, Fin.ext ?_⟩; simp [mkExt]
    · by_cases h2 : e'.val < extE.card + b
      · right; left; refine ⟨⟨e'.val - extE.card, by omega⟩, Fin.ext ?_⟩; dsimp [mkPort]; omega
      · right; right; refine ⟨eIntY ⟨e'.val - (extE.card + b), by omega⟩, Fin.ext ?_⟩
        simp only [mkIntY, Equiv.symm_apply_apply]; omega
  -- Part 1a: `G'` is cubic!
  have hG'_cubic : G'.IsCubic := by
    intro w
    -- Map incident edges of `w` in `G'` bijectively to incident edges of the corresponding original vertex in `G`!
    by_cases hw : w.val < outSet.card
    · let vsub := eOut ⟨w.val, hw⟩
      have hw_eq : w = inOut vsub := Fin.ext (by simp [inOut, vsub])
      let mapToG : Fin (extE.card + b + intYE.card) → Fin m := fun e' =>
        if h1 : e'.val < extE.card then (eExt ⟨e'.val, h1⟩).val
        else if h2 : e'.val < extE.card + b then pnX.ports ⟨e'.val - extE.card, by omega⟩
        else (eIntY ⟨e'.val - (extE.card + b), by omega⟩).val
      have hcard_eq : (G'.incEdges w).card = (G.incEdges vsub.val).card := by
        refine Finset.card_bij (fun e' _ => mapToG e') ?_ ?_ ?_
        · intro e' he'
          have hinc := (Finset.mem_filter.mp he').2
          rw [hw_eq] at hinc
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hedge_cases e' with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨e, rfl⟩
          · have hlt : (mkExt e).val < extE.card := (eExt.symm e).isLt
            simp only [mapToG, dite_eq_left hlt, mkExt, Fin.eta, Equiv.apply_symm_apply]
            have ⟨hu, hv⟩ := hExt_uv e
            rcases hinc with h | h
            · left; exact congrArg Subtype.val (hinOut_inj (hu.symm.trans h))
            · right; exact congrArg Subtype.val (hinOut_inj (hv.symm.trans h))
          · have h1 : ¬ (mkPort i).val < extE.card := by dsimp [mkPort]; omega
            have h2 : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
            have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
            simp only [mapToG, dite_eq_right h1, dite_eq_left h2, hi]
            have ⟨hu, hv⟩ := hPort_uv i
            rcases hinc with h | h
            · have hv_eq : pnX.outsideEnd i = vsub.val := congrArg Subtype.val (hinOut_inj (hu.symm.trans h))
              rw [← hv_eq]; exact (joins_iff_inc_other.mp (joins_symm.mp (pnX.port_joins i))).1
            · exact absurd (hv.symm.trans h).symm (hinOut_ne_inY _ _)
          · have ⟨hu, hv⟩ := hIntY_uv e
            rcases hinc with h | h
            · exact absurd (hu.symm.trans h).symm (hinOut_ne_inY _ _)
            · exact absurd (hv.symm.trans h).symm (hinOut_ne_inY _ _)
        · intro e1 he1 e2 he2 heq
          have hinc1 := (Finset.mem_filter.mp he1).2
          have hinc2 := (Finset.mem_filter.mp he2).2
          rw [hw_eq] at hinc1 hinc2
          -- Neither `e1` nor `e2` can be `mkIntY`.
          have hnotY : ∀ e', G'.incVertex e' (inOut vsub) → ¬ (∃ e, e' = mkIntY e) := by
            rintro _ hinc ⟨e, rfl⟩
            have ⟨hu, hv⟩ := hIntY_uv e
            rcases hinc with h | h
            · exact hinOut_ne_inY _ _ (hu.symm.trans h).symm
            · exact hinOut_ne_inY _ _ (hv.symm.trans h).symm
          rcases hedge_cases e1 with ⟨a1, rfl⟩ | ⟨i1, rfl⟩ | h3 <;>
          rcases hedge_cases e2 with ⟨a2, rfl⟩ | ⟨i2, rfl⟩ | h4
          · have hlt1 : (mkExt a1).val < extE.card := (eExt.symm a1).isLt
            have hlt2 : (mkExt a2).val < extE.card := (eExt.symm a2).isLt
            simp only [mapToG, dite_eq_left hlt1, dite_eq_left hlt2, mkExt, Fin.eta, Equiv.apply_symm_apply] at heq
            congr 1; exact Subtype.ext heq
          · exfalso
            have hlt1 : (mkExt a1).val < extE.card := (eExt.symm a1).isLt
            have h1' : ¬ (mkPort i2).val < extE.card := by dsimp [mkPort]; omega
            have h2' : (mkPort i2).val < extE.card + b := by dsimp [mkPort]; omega
            have hi2 : (⟨(mkPort i2).val - extE.card, by omega⟩ : Fin b) = i2 := Fin.ext (by dsimp [mkPort]; omega)
            simp only [mapToG, dite_eq_left hlt1, mkExt, Fin.eta, Equiv.apply_symm_apply, dite_eq_right h1', dite_eq_left h2', hi2] at heq
            have hbd := pnX.port_mem_bd i2
            rw [← heq] at hbd
            have ⟨hu, hv⟩ := (Finset.mem_filter.mp a1.property).2
            rcases (Finset.mem_filter.mp hbd).2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (Finset.mem_sdiff.mp hu).2 h1
            · exact (Finset.mem_sdiff.mp hv).2 h1
          · exact absurd h4 (hnotY _ hinc2)
          · exfalso
            have h1' : ¬ (mkPort i1).val < extE.card := by dsimp [mkPort]; omega
            have h2' : (mkPort i1).val < extE.card + b := by dsimp [mkPort]; omega
            have hi1 : (⟨(mkPort i1).val - extE.card, by omega⟩ : Fin b) = i1 := Fin.ext (by dsimp [mkPort]; omega)
            have hlt2 : (mkExt a2).val < extE.card := (eExt.symm a2).isLt
            simp only [mapToG, dite_eq_right h1', dite_eq_left h2', hi1, dite_eq_left hlt2, mkExt, Fin.eta, Equiv.apply_symm_apply] at heq
            have hbd := pnX.port_mem_bd i1
            rw [heq] at hbd
            have ⟨hu, hv⟩ := (Finset.mem_filter.mp a2.property).2
            rcases (Finset.mem_filter.mp hbd).2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (Finset.mem_sdiff.mp hu).2 h1
            · exact (Finset.mem_sdiff.mp hv).2 h1
          · have h1' : ¬ (mkPort i1).val < extE.card := by dsimp [mkPort]; omega
            have h2' : (mkPort i1).val < extE.card + b := by dsimp [mkPort]; omega
            have hi1 : (⟨(mkPort i1).val - extE.card, by omega⟩ : Fin b) = i1 := Fin.ext (by dsimp [mkPort]; omega)
            have h3' : ¬ (mkPort i2).val < extE.card := by dsimp [mkPort]; omega
            have h4' : (mkPort i2).val < extE.card + b := by dsimp [mkPort]; omega
            have hi2 : (⟨(mkPort i2).val - extE.card, by omega⟩ : Fin b) = i2 := Fin.ext (by dsimp [mkPort]; omega)
            simp only [mapToG, dite_eq_right h1', dite_eq_left h2', hi1, dite_eq_right h3', dite_eq_left h4', hi2] at heq
            rw [pnX.inj heq]
          · exact absurd h4 (hnotY _ hinc2)
          · exact absurd h3 (hnotY _ hinc1)
          · exact absurd h3 (hnotY _ hinc1)
          · exact absurd h3 (hnotY _ hinc1)
        · intro e he
          have hinc := (Finset.mem_filter.mp he).2
          have hv_out : vsub.val ∉ X := (Finset.mem_sdiff.mp vsub.property).2
          by_cases hoth : G.otherEnd e vsub.val ∈ X
          · have hebd : e ∈ G.bd X := by
              simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hinc with h | h
              · right; exact ⟨by rw [← h, otherEnd_u] at hoth; exact hoth, h.symm ▸ hv_out⟩
              · left; exact ⟨by rw [← h, otherEnd_v] at hoth; exact hoth, h.symm ▸ hv_out⟩
            rw [← pnX.image_eq] at hebd
            rcases Finset.mem_image.mp hebd with ⟨i, _, rfl⟩
            refine ⟨mkPort i, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hw_eq]; left; rw [(hPort_uv i).1]
              congr 1; apply Subtype.ext
              have hout : pnX.outsideEnd i = vsub.val := by
                dsimp [PortNumbering.outsideEnd]
                rcases hinc with h | h
                · have hnv : ¬ G.u (pnX.ports i) ∈ X := h.symm ▸ hv_out
                  simp only [hnv, ↓reduceIte]; exact h
                · have huX : G.u (pnX.ports i) ∈ X := by rw [← h, otherEnd_v] at hoth; exact hoth
                  simp only [huX, ↓reduceIte]; exact h
              exact hout
            · have h1' : ¬ (mkPort i).val < extE.card := by dsimp [mkPort]; omega
              have h2' : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
              have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
              simp [mapToG, dite_eq_right h1', dite_eq_left h2', hi]
          · have he_ext : e ∈ extE := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hinc with h | h
              · exact ⟨h.symm ▸ vsub.property, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [← h, otherEnd_u] using hoth⟩⟩
              · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [← h, otherEnd_v] using hoth⟩, h.symm ▸ vsub.property⟩
            refine ⟨mkExt ⟨e, he_ext⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hw_eq]
              have ⟨hu, hv⟩ := hExt_uv ⟨e, he_ext⟩
              rcases hinc with h | h
              · left; rw [hu]; congr 1; exact Subtype.ext h
              · right; rw [hv]; congr 1; exact Subtype.ext h
            · have hlt : (mkExt ⟨e, he_ext⟩).val < extE.card := (eExt.symm ⟨e, he_ext⟩).isLt
              simp [mapToG, dite_eq_left hlt, mkExt]
      rw [Multigraph.deg, hcard_eq]
      exact hG.1 vsub.val
    · -- `w` is in the fresh copy of `Y`: symmetric bijection to `G.incEdges ysub.val`!
      have hwlt : w.val < outSet.card + Y.card := w.isLt
      let ysub := eY ⟨w.val - outSet.card, by omega⟩
      have hw_eq : w = inY ysub := Fin.ext (by simp [inY, ysub]; omega)
      let mapToG : Fin (extE.card + b + intYE.card) → Fin m := fun e' =>
        if h1 : e'.val < extE.card then (eExt ⟨e'.val, h1⟩).val
        else if h2 : e'.val < extE.card + b then pnY.ports ⟨e'.val - extE.card, by omega⟩
        else (eIntY ⟨e'.val - (extE.card + b), by omega⟩).val
      have hcard_eq : (G'.incEdges w).card = (G.incEdges ysub.val).card := by
        refine Finset.card_bij (fun e' _ => mapToG e') ?_ ?_ ?_
        · intro e' he'
          have hinc := (Finset.mem_filter.mp he').2
          rw [hw_eq] at hinc
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hedge_cases e' with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨e, rfl⟩
          · have ⟨hu, hv⟩ := hExt_uv e
            rcases hinc with h | h
            · exact absurd (hu.symm.trans h) (hinOut_ne_inY _ _)
            · exact absurd (hv.symm.trans h) (hinOut_ne_inY _ _)
          · have h1 : ¬ (mkPort i).val < extE.card := by dsimp [mkPort]; omega
            have h2 : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
            have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
            simp only [mapToG, dite_eq_right h1, dite_eq_left h2, hi]
            have ⟨hu, hv⟩ := hPort_uv i
            rcases hinc with h | h
            · exact absurd (hu.symm.trans h) (hinOut_ne_inY _ _)
            · have hy_eq : pnY.insideEnd i = ysub.val := congrArg Subtype.val (hinY_inj (hv.symm.trans h))
              rw [← hy_eq]; exact (joins_iff_inc_other.mp (pnY.port_joins i)).1
          · have h1 : ¬ (mkIntY e).val < extE.card := by dsimp [mkIntY]; omega
            have h2 : ¬ (mkIntY e).val < extE.card + b := by dsimp [mkIntY]; omega
            have hsimp : eIntY ⟨(mkIntY e).val - (extE.card + b), by omega⟩ = e := by
              have : (⟨(mkIntY e).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm e :=
                Fin.ext (by dsimp [mkIntY]; omega)
              rw [this, Equiv.apply_symm_apply]
            simp only [mapToG, dite_eq_right h1, dite_eq_right h2, hsimp]
            have ⟨hu, hv⟩ := hIntY_uv e
            rcases hinc with h | h
            · left; exact congrArg Subtype.val (hinY_inj (hu.symm.trans h))
            · right; exact congrArg Subtype.val (hinY_inj (hv.symm.trans h))
        · intro e1 he1 e2 he2 heq
          have hinc1 := (Finset.mem_filter.mp he1).2
          have hinc2 := (Finset.mem_filter.mp he2).2
          rw [hw_eq] at hinc1 hinc2
          have hnotExt : ∀ e', G'.incVertex e' (inY ysub) → ¬ (∃ e, e' = mkExt e) := by
            rintro _ hinc ⟨e, rfl⟩
            have ⟨hu, hv⟩ := hExt_uv e
            rcases hinc with h | h
            · exact hinOut_ne_inY _ _ (hu.symm.trans h)
            · exact hinOut_ne_inY _ _ (hv.symm.trans h)
          rcases hedge_cases e1 with h1 | ⟨i1, rfl⟩ | ⟨a1, rfl⟩ <;>
          rcases hedge_cases e2 with h2 | ⟨i2, rfl⟩ | ⟨a2, rfl⟩
          · exact absurd h1 (hnotExt _ hinc1)
          · exact absurd h1 (hnotExt _ hinc1)
          · exact absurd h1 (hnotExt _ hinc1)
          · exact absurd h2 (hnotExt _ hinc2)
          · have h1' : ¬ (mkPort i1).val < extE.card := by dsimp [mkPort]; omega
            have h2' : (mkPort i1).val < extE.card + b := by dsimp [mkPort]; omega
            have hi1 : (⟨(mkPort i1).val - extE.card, by omega⟩ : Fin b) = i1 := Fin.ext (by dsimp [mkPort]; omega)
            have h3' : ¬ (mkPort i2).val < extE.card := by dsimp [mkPort]; omega
            have h4' : (mkPort i2).val < extE.card + b := by dsimp [mkPort]; omega
            have hi2 : (⟨(mkPort i2).val - extE.card, by omega⟩ : Fin b) = i2 := Fin.ext (by dsimp [mkPort]; omega)
            simp only [mapToG, dite_eq_right h1', dite_eq_left h2', hi1, dite_eq_right h3', dite_eq_left h4', hi2] at heq
            rw [pnY.inj heq]
          · exfalso
            have h1' : ¬ (mkPort i1).val < extE.card := by dsimp [mkPort]; omega
            have h2' : (mkPort i1).val < extE.card + b := by dsimp [mkPort]; omega
            have hi1 : (⟨(mkPort i1).val - extE.card, by omega⟩ : Fin b) = i1 := Fin.ext (by dsimp [mkPort]; omega)
            have h3' : ¬ (mkIntY a2).val < extE.card := by dsimp [mkIntY]; omega
            have h4' : ¬ (mkIntY a2).val < extE.card + b := by dsimp [mkIntY]; omega
            have hs2 : eIntY ⟨(mkIntY a2).val - (extE.card + b), by omega⟩ = a2 := by
              have : (⟨(mkIntY a2).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm a2 :=
                Fin.ext (by dsimp [mkIntY]; omega)
              rw [this, Equiv.apply_symm_apply]
            simp only [mapToG, dite_eq_right h1', dite_eq_left h2', hi1, dite_eq_right h3', dite_eq_right h4', hs2] at heq
            have hbd := pnY.port_mem_bd i1
            rw [heq] at hbd
            have ⟨hu, hv⟩ := (Finset.mem_filter.mp a2.property).2
            rcases (Finset.mem_filter.mp hbd).2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
            · exact hnv hv
            · exact hnu hu
          · exact absurd h2 (hnotExt _ hinc2)
          · exfalso
            have h1' : ¬ (mkIntY a1).val < extE.card := by dsimp [mkIntY]; omega
            have h2' : ¬ (mkIntY a1).val < extE.card + b := by dsimp [mkIntY]; omega
            have hs1 : eIntY ⟨(mkIntY a1).val - (extE.card + b), by omega⟩ = a1 := by
              have : (⟨(mkIntY a1).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm a1 :=
                Fin.ext (by dsimp [mkIntY]; omega)
              rw [this, Equiv.apply_symm_apply]
            have h3' : ¬ (mkPort i2).val < extE.card := by dsimp [mkPort]; omega
            have h4' : (mkPort i2).val < extE.card + b := by dsimp [mkPort]; omega
            have hi2 : (⟨(mkPort i2).val - extE.card, by omega⟩ : Fin b) = i2 := Fin.ext (by dsimp [mkPort]; omega)
            simp only [mapToG, dite_eq_right h1', dite_eq_right h2', hs1, dite_eq_right h3', dite_eq_left h4', hi2] at heq
            have hbd := pnY.port_mem_bd i2
            rw [← heq] at hbd
            have ⟨hu, hv⟩ := (Finset.mem_filter.mp a1.property).2
            rcases (Finset.mem_filter.mp hbd).2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
            · exact hnv hv
            · exact hnu hu
          · have h1' : ¬ (mkIntY a1).val < extE.card := by dsimp [mkIntY]; omega
            have h2' : ¬ (mkIntY a1).val < extE.card + b := by dsimp [mkIntY]; omega
            have hs1 : eIntY ⟨(mkIntY a1).val - (extE.card + b), by omega⟩ = a1 := by
              have : (⟨(mkIntY a1).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm a1 :=
                Fin.ext (by dsimp [mkIntY]; omega)
              rw [this, Equiv.apply_symm_apply]
            have h3' : ¬ (mkIntY a2).val < extE.card := by dsimp [mkIntY]; omega
            have h4' : ¬ (mkIntY a2).val < extE.card + b := by dsimp [mkIntY]; omega
            have hs2 : eIntY ⟨(mkIntY a2).val - (extE.card + b), by omega⟩ = a2 := by
              have : (⟨(mkIntY a2).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm a2 :=
                Fin.ext (by dsimp [mkIntY]; omega)
              rw [this, Equiv.apply_symm_apply]
            simp only [mapToG, dite_eq_right h1', dite_eq_right h2', hs1, dite_eq_right h3', dite_eq_right h4', hs2] at heq
            congr 1; exact Subtype.ext heq
        · intro e he
          have hinc := (Finset.mem_filter.mp he).2
          by_cases hoth : G.otherEnd e ysub.val ∈ Y
          · have he_int : e ∈ intYE := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hinc with h | h
              · exact ⟨h.symm ▸ ysub.property, by simpa [← h, otherEnd_u] using hoth⟩
              · exact ⟨by simpa [← h, otherEnd_v] using hoth, h.symm ▸ ysub.property⟩
            refine ⟨mkIntY ⟨e, he_int⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hw_eq]
              have ⟨hu, hv⟩ := hIntY_uv ⟨e, he_int⟩
              rcases hinc with h | h
              · left; rw [hu]; congr 1; exact Subtype.ext h
              · right; rw [hv]; congr 1; exact Subtype.ext h
            · have h1' : ¬ (mkIntY ⟨e, he_int⟩).val < extE.card := by dsimp [mkIntY]; omega
              have h2' : ¬ (mkIntY ⟨e, he_int⟩).val < extE.card + b := by dsimp [mkIntY]; omega
              have hs : eIntY ⟨(mkIntY ⟨e, he_int⟩).val - (extE.card + b), by omega⟩ = ⟨e, he_int⟩ := by
                have : (⟨(mkIntY ⟨e, he_int⟩).val - (extE.card + b), by omega⟩ : Fin intYE.card) = eIntY.symm ⟨e, he_int⟩ :=
                  Fin.ext (by dsimp [mkIntY]; omega)
                rw [this, Equiv.apply_symm_apply]
              simp [mapToG, dite_eq_right h1', dite_eq_right h2', hs]
          · have hebd : e ∈ G.bd Y := by
              simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hinc with h | h
              · left; exact ⟨h.symm ▸ ysub.property, by simpa [← h, otherEnd_u] using hoth⟩
              · right; exact ⟨h.symm ▸ ysub.property, by simpa [← h, otherEnd_v] using hoth⟩
            rw [← pnY.image_eq] at hebd
            rcases Finset.mem_image.mp hebd with ⟨i, _, rfl⟩
            refine ⟨mkPort i, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hw_eq]; right; rw [(hPort_uv i).2]
              congr 1; apply Subtype.ext
              dsimp [PortNumbering.insideEnd]
              rcases hinc with h | h
              · have huY : G.u (pnY.ports i) ∈ Y := h.symm ▸ ysub.property
                simp only [huY, ↓reduceIte]; exact h
              · have hu_nY : ¬ G.u (pnY.ports i) ∈ Y := by simpa [← h, otherEnd_v] using hoth
                simp only [hu_nY, ↓reduceIte]; exact h
            · have h1' : ¬ (mkPort i).val < extE.card := by dsimp [mkPort]; omega
              have h2' : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
              have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
              simp [mapToG, dite_eq_right h1', dite_eq_left h2', hi]
      rw [Multigraph.deg, hcard_eq]
      exact hG.1 ysub.val
  -- Helper: Lift any walk inside `Y` avoiding `dropY` to a walk in `G'` avoiding `dropG'`.
  have hliftY : ∀ (dropY : Finset (Fin m)) (dropG' : Finset (Fin (extE.card + b + intYE.card)))
      (_hdrop : ∀ e : {e : Fin m // e ∈ intYE}, mkIntY e ∈ dropG' → e.val ∈ dropY)
      {a c : Fin n} (ha : a ∈ Y) (hc : c ∈ Y),
      G.Reachable dropY Y a c →
      G'.Reachable dropG' Finset.univ (inY ⟨a, ha⟩) (inY ⟨c, hc⟩) := by
    intro dropY dropG' hdrop a c ha hc ⟨ws, hw⟩
    induction ws generalizing a with
    | nil =>
        rcases hw with ⟨rfl, _⟩
        exact reachable_refl (Finset.mem_univ _)
    | cons e es ih =>
        rcases hw with ⟨_, hnd, hinc, hrest⟩
        have hothY : G.otherEnd e a ∈ Y := isValidWalk_start_mem hrest
        have he_int : e ∈ intYE := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hinc with h | h
          · exact ⟨h.symm ▸ ha, by simpa [← h, otherEnd_u] using hothY⟩
          · exact ⟨by simpa [← h, otherEnd_v] using hothY, h.symm ▸ ha⟩
        have ⟨hu', hv'⟩ := hIntY_uv ⟨e, he_int⟩
        have hstep : G'.Reachable dropG' Finset.univ (inY ⟨a, ha⟩) (inY ⟨G.otherEnd e a, hothY⟩) := by
          refine ⟨[mkIntY ⟨e, he_int⟩], Finset.mem_univ _, fun hm => hnd (hdrop ⟨e, he_int⟩ hm), ?_, ?_⟩
          · rcases hinc with h | h
            · left; rw [hu']; congr 1; exact Subtype.ext h
            · right; rw [hv']; congr 1; exact Subtype.ext h
          · refine ⟨?_, Finset.mem_univ _⟩
            rcases hinc with h | h
            · have hu_eq : G'.u (mkIntY ⟨e, he_int⟩) = inY ⟨a, ha⟩ := by rw [hu']; congr 1; exact Subtype.ext h
              rw [← hu_eq, otherEnd_u, hv']; congr 1; apply Subtype.ext; dsimp only; rw [← h, otherEnd_u]
            · have hv_eq : G'.v (mkIntY ⟨e, he_int⟩) = inY ⟨a, ha⟩ := by rw [hv']; congr 1; exact Subtype.ext h
              rw [← hv_eq, otherEnd_v, hu']; congr 1; apply Subtype.ext; dsimp only; rw [← h, otherEnd_v]
        exact reachable_trans hstep (ih hothY hrest)
  -- Core porting lemma: Given `dropX, dropY ⊆ Fin m` and `dropG'` such that
  -- (i) `portPartition G X pnX dropX = portPartition G Y pnY dropY`,
  -- (ii) `mkExt e ∈ dropG' → e ∈ dropX`, `mkPort i ∈ dropG' → pnX.ports i ∈ dropX`, `mkIntY e ∈ dropG' → e ∈ dropY`,
  -- any walk in `G - dropX` between two exterior vertices `a, c ∈ outSet` lifts to a walk in `G' - dropG'`!
  have hport_ext : ∀ (dropX dropY : Finset (Fin m)) (dropG' : Finset (Fin (extE.card + b + intYE.card))),
      portPartition G X pnX dropX = portPartition G Y pnY dropY →
      (∀ e : {e : Fin m // e ∈ extE}, mkExt e ∈ dropG' → e.val ∈ dropX) →
      (∀ i : Fin b, mkPort i ∈ dropG' → pnX.ports i ∈ dropX) →
      (∀ e : {e : Fin m // e ∈ intYE}, mkIntY e ∈ dropG' → e.val ∈ dropY) →
      ∀ {a c : Fin n} (ha : a ∈ outSet) (hc : c ∈ outSet),
        G.Reachable dropX Finset.univ a c →
        G'.Reachable dropG' Finset.univ (inOut ⟨a, ha⟩) (inOut ⟨c, hc⟩) := by
    intro dropX dropY dropG' hpart hExtD hPortD hIntYD a c ha hc ⟨ws, hw⟩
    -- Strong induction on walk length `ws.length`!
    suffices ∀ (L : ℕ) (l : List (Fin m)) (x : Fin n) (hx : x ∈ outSet),
        l.length ≤ L → G.IsValidWalk dropX Finset.univ x c l →
        G'.Reachable dropG' Finset.univ (inOut ⟨x, hx⟩) (inOut ⟨c, hc⟩) by
      exact this ws.length ws a ha le_rfl hw
    intro L
    induction L with
    | zero =>
        intro l x hx hlen hwl
        have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hl0
        rcases hwl with ⟨rfl, _⟩
        exact reachable_refl (Finset.mem_univ _)
    | succ L ih =>
        intro l x hx hlen hwl
        cases l with
        | nil =>
            rcases hwl with ⟨rfl, _⟩
            exact reachable_refl (Finset.mem_univ _)
        | cons e es =>
            rcases hwl with ⟨_, hnd, hinc, hrest⟩
            let nxt := G.otherEnd e x
            by_cases hnxt_out : nxt ∈ outSet
            · -- Step stays in `outSet`: lift edge `e ∈ extE` directly!
              have he_ext : e ∈ extE := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hinc with h | h
                · exact ⟨h.symm ▸ hx, by simpa [nxt, ← h, otherEnd_u] using hnxt_out⟩
                · exact ⟨by simpa [nxt, ← h, otherEnd_v] using hnxt_out, h.symm ▸ hx⟩
              have ⟨hu', hv'⟩ := hExt_uv ⟨e, he_ext⟩
              have hstep : G'.Reachable dropG' Finset.univ (inOut ⟨x, hx⟩) (inOut ⟨nxt, hnxt_out⟩) := by
                refine ⟨[mkExt ⟨e, he_ext⟩], Finset.mem_univ _, fun hm => hnd (hExtD ⟨e, he_ext⟩ hm), ?_, ?_⟩
                · rcases hinc with h | h
                  · left; rw [hu']; congr 1; exact Subtype.ext h
                  · right; rw [hv']; congr 1; exact Subtype.ext h
                · refine ⟨?_, Finset.mem_univ _⟩
                  rcases hinc with h | h
                  · have hu_eq : G'.u (mkExt ⟨e, he_ext⟩) = inOut ⟨x, hx⟩ := by rw [hu']; congr 1; exact Subtype.ext h
                    rw [← hu_eq, otherEnd_u, hv']; congr 1; apply Subtype.ext; simp [nxt, ← h, otherEnd_u]
                  · have hv_eq : G'.v (mkExt ⟨e, he_ext⟩) = inOut ⟨x, hx⟩ := by rw [hv']; congr 1; exact Subtype.ext h
                    rw [← hv_eq, otherEnd_v, hu']; congr 1; apply Subtype.ext; simp [nxt, ← h, otherEnd_v]
              exact reachable_trans hstep (ih es nxt hnxt_out (by simp at hlen; omega) hrest)
            · -- Step enters `X` via port `i`! Find the FIRST exit from `X` in `es` (since `c ∈ outSet`).
              have hnxtX : nxt ∈ X := by
                by_contra hnot; exact hnxt_out (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
              have hx_nX : x ∉ X := (Finset.mem_sdiff.mp hx).2
              have hebd : e ∈ G.bd X := by
                simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hinc with h | h
                · right; exact ⟨by simpa [nxt, ← h, otherEnd_u] using hnxtX, h.symm ▸ hx_nX⟩
                · left; exact ⟨by simpa [nxt, ← h, otherEnd_v] using hnxtX, h.symm ▸ hx_nX⟩
              rw [← pnX.image_eq] at hebd
              rcases Finset.mem_image.mp hebd with ⟨i, _, hi_eq⟩
              have hout_i : pnX.outsideEnd i = x := by
                dsimp [PortNumbering.outsideEnd]
                rw [hi_eq]
                rcases hinc with h | h
                · have hu_nX : G.u e ∉ X := h.symm ▸ hx_nX
                  simp only [hu_nX, ↓reduceIte]; exact h
                · have huX : G.u e ∈ X := by simpa [nxt, ← h, otherEnd_v] using hnxtX
                  simp [huX, h]
              have hin_i : pnX.insideEnd i = nxt := by
                dsimp [PortNumbering.insideEnd]
                rw [hi_eq]
                rcases hinc with h | h
                · simp [h.symm ▸ hx_nX, nxt, ← h, otherEnd_u]
                · have huX : G.u e ∈ X := by simpa [nxt, ← h, otherEnd_v] using hnxtX
                  simp [huX, nxt, ← h, otherEnd_v]
              -- Extract the first exit from `X` along `es` (starting at `nxt ∈ X`, ending at `c ∉ X`).
              have hexit : ∀ (l' : List (Fin m)) (z : Fin n), z ∈ X →
                  G.IsValidWalk dropX Finset.univ z c l' →
                  ∃ (pre suf : List (Fin m)) (e_out : Fin m) (w_in w_out : Fin n),
                    l' = pre ++ e_out :: suf ∧
                    G.IsValidWalk dropX X z w_in pre ∧
                    e_out ∉ dropX ∧ G.joins e_out w_in w_out ∧
                    w_in ∈ X ∧ w_out ∈ outSet ∧
                    G.IsValidWalk dropX Finset.univ w_out c suf := by
                intro l'
                induction l' with
                | nil =>
                    intro z hz hwl'
                    rcases hwl' with ⟨rfl, _⟩
                    exact absurd hz (Finset.mem_sdiff.mp hc).2
                | cons f fs ihf =>
                    intro z hz hwl'
                    rcases hwl' with ⟨_, hfnd, hfinc, hfrest⟩
                    by_cases hothX : G.otherEnd f z ∈ X
                    · obtain ⟨pre, suf, eo, wi, wo, hcat, hpre, heond, hjo, hwi, hwo, hsuf⟩ :=
                        ihf (G.otherEnd f z) hothX hfrest
                      exact ⟨f :: pre, suf, eo, wi, wo, by simp [hcat],
                        ⟨hz, hfnd, hfinc, hpre⟩, heond, hjo, hwi, hwo, hsuf⟩
                    · exact ⟨[], fs, f, z, G.otherEnd f z, rfl, ⟨rfl, hz⟩, hfnd,
                        joins_iff_inc_other.mpr ⟨hfinc, rfl⟩, hz,
                        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hothX⟩, hfrest⟩
              obtain ⟨pre, suf, e_out, w_in, w_out, hcat, hpre, heond, hjo, hwi, hwo, hsuf⟩ :=
                hexit es nxt hnxtX hrest
              have heo_bd : e_out ∈ G.bd X := by
                simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
                have hwo_nX : w_out ∉ X := (Finset.mem_sdiff.mp hwo).2
                rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · exact Or.inl ⟨hu.symm ▸ hwi, hv.symm ▸ hwo_nX⟩
                · exact Or.inr ⟨hv.symm ▸ hwi, hu.symm ▸ hwo_nX⟩
              rw [← pnX.image_eq] at heo_bd
              rcases Finset.mem_image.mp heo_bd with ⟨j, _, hj_eq⟩
              have hin_j : pnX.insideEnd j = w_in := by
                dsimp [PortNumbering.insideEnd]
                rw [hj_eq]
                rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · have huX : G.u e_out ∈ X := hu.symm ▸ hwi
                  simp only [huX, ↓reduceIte]; exact hu
                · have hwo_nX : w_out ∉ X := (Finset.mem_sdiff.mp hwo).2
                  have hu_nX : G.u e_out ∉ X := hu.symm ▸ hwo_nX
                  simp only [hu_nX, ↓reduceIte]; exact hv
              have hout_j : pnX.outsideEnd j = w_out := by
                dsimp [PortNumbering.outsideEnd]
                rw [hj_eq]
                rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · have huX : G.u e_out ∈ X := hu.symm ▸ hwi
                  simp only [huX, ↓reduceIte]; exact hv
                · have hwo_nX : w_out ∉ X := (Finset.mem_sdiff.mp hwo).2
                  have hu_nX : G.u e_out ∉ X := hu.symm ▸ hwo_nX
                  simp only [hu_nX, ↓reduceIte]; exact hu
              -- Since `pnX.insideEnd i` reaches `pnX.insideEnd j` in `G[X] - dropX`,
              -- equal partitions give `G.Reachable dropY Y (pnY.insideEnd i) (pnY.insideEnd j)`!
              have hreachX : G.Reachable dropX X (pnX.insideEnd i) (pnX.insideEnd j) := by
                rw [hin_i, hin_j]; exact ⟨pre, hpre⟩
              have hpart_ij : portPartition G Y pnY dropY i = portPartition G Y pnY dropY j := by
                rw [← hpart]; exact (portPartition_eq_iff G X pnX dropX i j).mpr hreachX
              have hreachY : G.Reachable dropY Y (pnY.insideEnd i) (pnY.insideEnd j) :=
                (portPartition_eq_iff G Y pnY dropY i j).mp hpart_ij
              -- Stitch: `inOut x --(mkPort i)--> inY (insideEnd i) --(in Y)--> inY (insideEnd j) --(mkPort j)--> inOut w_out --(ih)--> inOut c`!
              have hstep1 : G'.Reachable dropG' Finset.univ (inOut ⟨x, hx⟩) (inY ⟨pnY.insideEnd i, pnY.insideEnd_mem i⟩) := by
                refine ⟨[mkPort i], Finset.mem_univ _, fun hm => hnd (hi_eq ▸ hPortD i hm), ?_, ?_⟩
                · left; rw [(hPort_uv i).1]; congr 1; exact Subtype.ext hout_i
                · refine ⟨?_, Finset.mem_univ _⟩
                  have hu_eq : G'.u (mkPort i) = inOut ⟨x, hx⟩ := by rw [(hPort_uv i).1]; congr 1; exact Subtype.ext hout_i
                  rw [← hu_eq, otherEnd_u, (hPort_uv i).2]
              have hmid := hliftY dropY dropG' hIntYD (pnY.insideEnd_mem i) (pnY.insideEnd_mem j) hreachY
              have hstep2 : G'.Reachable dropG' Finset.univ (inY ⟨pnY.insideEnd j, pnY.insideEnd_mem j⟩) (inOut ⟨w_out, hwo⟩) := by
                refine ⟨[mkPort j], Finset.mem_univ _, fun hm => heond (hj_eq ▸ hPortD j hm), ?_, ?_⟩
                · right; exact (hPort_uv j).2
                · refine ⟨?_, Finset.mem_univ _⟩
                  rw [← (hPort_uv j).2, otherEnd_v, (hPort_uv j).1]; congr 1; exact Subtype.ext hout_j
              have hsuf_len : suf.length ≤ L := by
                rw [hcat] at hlen; simp at hlen; omega
              have htail := ih suf w_out hwo hsuf_len hsuf
              exact reachable_trans hstep1 (reachable_trans hmid (reachable_trans hstep2 htail))
  -- Part 1b: `G'` is connected AND bridgeless (test `dropG' = ∅` and `dropG' = {e'}`)!
  have hG'_conn_drop : ∀ (dropG' : Finset (Fin (extE.card + b + intYE.card))),
      dropG'.card ≤ 1 → G'.IsConnectedDrop dropG' := by
    intro dropG' hcard
    -- There exists at least one exterior vertex `v₀ ∈ outSet` (since `X ≠ univ`).
    have hout_ne : outSet.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hXnu
      ext z; simp only [Finset.mem_univ, iff_true]
      by_contra hz
      have : z ∈ outSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
      rw [hempty] at this; exact Finset.notMem_empty z this
    obtain ⟨v₀, hv₀⟩ := hout_ne
    -- Split into `dropG'` hitting an internal edge of `Y` vs NOT hitting an internal edge of `Y`.
    by_cases hhitY : ∃ eY' : {e : Fin m // e ∈ intYE}, mkIntY eY' ∈ dropG'
    · obtain ⟨fY, hfY_mem⟩ := hhitY
      have hdrop_eq : dropG' = {mkIntY fY} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx => Finset.card_le_one.mp hcard x hx (mkIntY fY) hfY_mem, fun h => h ▸ hfY_mem⟩
      -- Since `𝒟_X = 𝒟_Y`, find `fX ∈ G.internalEdges X` with the SAME deletion partition!
      have hmemD : portPartition G Y pnY {fY.val} ∈ deletionPartitions G X pnX := by
        rw [hD_eq]
        exact Finset.mem_image.mpr ⟨fY.val, fY.property, rfl⟩
      rcases Finset.mem_image.mp hmemD with ⟨fX, hfX, hpart_eq⟩
      have hconn_fX : G.IsConnectedDrop {fX} := by
        intro p q; by_contra hnot
        exact hG.2.2 fX ⟨Finset.notMem_empty _, p, q, hG.2.1 p q, by simpa using hnot⟩
      -- Every vertex of `G'` reaches `inOut ⟨v₀, hv₀⟩` in `G' - dropG'`!
      have hto_v0 : ∀ w : Fin (outSet.card + Y.card),
          G'.Reachable dropG' Finset.univ w (inOut ⟨v₀, hv₀⟩) := by
        intro w
        by_cases hw : w.val < outSet.card
        · let vsub := eOut ⟨w.val, hw⟩
          have hw_eq : w = inOut vsub := Fin.ext (by simp [inOut, vsub])
          rw [hw_eq]
          refine hport_ext {fX} {fY.val} dropG' hpart_eq ?_ ?_ ?_ vsub.property hv₀ (hconn_fX vsub.val v₀)
          · intro e hm; rw [hdrop_eq] at hm
            have hval := congrArg Fin.val (Finset.mem_singleton.mp hm)
            dsimp [mkExt, mkIntY] at hval; omega
          · intro i hm; rw [hdrop_eq] at hm
            have hval := congrArg Fin.val (Finset.mem_singleton.mp hm)
            dsimp [mkPort, mkIntY] at hval; omega
          · intro e hm; rw [hdrop_eq] at hm
            have hval := congrArg Fin.val (Finset.mem_singleton.mp hm)
            dsimp [mkIntY] at hval
            have : e = fY := eIntY.symm.injective (Fin.ext (by omega))
            simp [this]
        · let ysub := eY ⟨w.val - outSet.card, by omega⟩
          have hw_eq : w = inY ysub := Fin.ext (by simp [inY, ysub]; omega)
          rw [hw_eq]
          -- No portless component in `G[Y] - {fY}`: reach some port `i`, step outside (port `i` not in `dropG'`!), then reach `v₀`!
          obtain ⟨i, hi_reach⟩ := no_portless_component hG.2.1 hG.2.2 hYnu pnY {fY.val} (by simp) ysub.property
          have h1 := hliftY {fY.val} dropG' (fun e hm => by
            rw [hdrop_eq] at hm
            have hval := congrArg Fin.val (Finset.mem_singleton.mp hm)
            dsimp [mkIntY] at hval
            have : e = fY := eIntY.symm.injective (Fin.ext (by omega))
            simp [this]) ysub.property (pnY.insideEnd_mem i) hi_reach
          have hpi_not : mkPort i ∉ dropG' := by
            rw [hdrop_eq]; intro hm
            have hval := congrArg Fin.val (Finset.mem_singleton.mp hm)
            dsimp [mkPort, mkIntY] at hval; omega
          let x_i : {v : Fin n // v ∈ outSet} :=
            ⟨pnX.outsideEnd i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, pnX.outsideEnd_not_mem i⟩⟩
          have h2 : G'.Reachable dropG' Finset.univ (inY ⟨pnY.insideEnd i, pnY.insideEnd_mem i⟩) (inOut x_i) := by
            refine ⟨[mkPort i], Finset.mem_univ _, hpi_not, Or.inr (hPort_uv i).2, ?_, Finset.mem_univ _⟩
            rw [← (hPort_uv i).2, otherEnd_v, (hPort_uv i).1]
          have h3 := hport_ext {fX} {fY.val} dropG' hpart_eq
            (fun e hm => by rw [hdrop_eq] at hm; have hval := congrArg Fin.val (Finset.mem_singleton.mp hm); dsimp [mkExt, mkIntY] at hval; omega)
            (fun j hm => by rw [hdrop_eq] at hm; have hval := congrArg Fin.val (Finset.mem_singleton.mp hm); dsimp [mkPort, mkIntY] at hval; omega)
            (fun e hm => by
              rw [hdrop_eq] at hm
              have hval := congrArg Fin.val (Finset.mem_singleton.mp hm); dsimp [mkIntY] at hval
              have : e = fY := eIntY.symm.injective (Fin.ext (by omega)); simp [this])
            x_i.property hv₀ (hconn_fX x_i.val v₀)
          exact reachable_trans h1 (reachable_trans h2 h3)
      intro a c
      exact reachable_trans (hto_v0 a) (reachable_symm (hto_v0 c))
    · -- `dropG'` hits NO internal edge of `Y` (so `dropY = ∅` and `dropX` has size `≤ 1` and misses `internalEdges X`!).
      push Not at hhitY
      -- Map `dropG'` to its corresponding `dropX ⊆ Fin m` (either `∅`, `{e_ext}`, or `{pnX.ports i}`).
      let mapDrop : Fin (extE.card + b + intYE.card) → Fin m := fun e' =>
        if h1 : e'.val < extE.card then (eExt ⟨e'.val, h1⟩).val
        else if h2 : e'.val < extE.card + b then pnX.ports ⟨e'.val - extE.card, by omega⟩
        else (eIntY ⟨e'.val - (extE.card + b), by omega⟩).val
      let dropX : Finset (Fin m) := dropG'.image mapDrop
      have hdropX_card : dropX.card ≤ 1 := Finset.card_image_le.trans hcard
      have hdropX_disj_intX : Disjoint dropX (G.internalEdges X) := by
        rw [Finset.disjoint_left]
        intro e heX heInt
        rcases Finset.mem_image.mp heX with ⟨e', he', rfl⟩
        rcases hedge_cases e' with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨a, rfl⟩
        · have hlt : (mkExt a).val < extE.card := (eExt.symm a).isLt
          simp only [mapDrop, dite_eq_left hlt, mkExt, Fin.eta, Equiv.apply_symm_apply] at heInt
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp a.property).2.1).2 (Finset.mem_filter.mp heInt).2.1
        · have h1 : ¬ (mkPort i).val < extE.card := by dsimp [mkPort]; omega
          have h2 : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
          have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
          simp only [mapDrop, dite_eq_right h1, dite_eq_left h2, hi] at heInt
          have ⟨huX, hvX⟩ := (Finset.mem_filter.mp heInt).2
          rcases (Finset.mem_filter.mp (pnX.port_mem_bd i)).2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
          · exact hnv hvX
          · exact hnu huX
        · exact hhitY a he'
      -- Because `dropX` contains NO internal edge of `X`, `portPartition G X pnX dropX = portPartition G X pnX ∅ = portPartition G Y pnY ∅`!
      have hpart_eq : portPartition G X pnX dropX = portPartition G Y pnY ∅ := by
        rw [← hPi_eq]
        funext i
        dsimp only [portPartition]
        have hreach_same : ∀ (a c : Fin n), G.Reachable dropX X a c ↔ G.Reachable ∅ X a c := by
          intro a c
          constructor
          · rintro ⟨ws, hw⟩; exact ⟨ws, isValidWalk_mono (Finset.empty_subset _) Finset.Subset.rfl hw⟩
          · rintro ⟨ws, hw⟩
            refine ⟨ws, ?_⟩
            have hupgrade : ∀ (l : List (Fin m)) (x : Fin n),
                G.IsValidWalk ∅ X x c l → G.IsValidWalk dropX X x c l := by
              intro l
              induction l with
              | nil => intro x hwl; exact hwl
              | cons f fs ihf =>
                  intro x ⟨hxX, _, hfinc, hrest⟩
                  have hothX : G.otherEnd f x ∈ X := isValidWalk_start_mem hrest
                  have hfint : f ∈ G.internalEdges X := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rcases hfinc with h | h
                    · exact ⟨h.symm ▸ hxX, by simpa [← h, otherEnd_u] using hothX⟩
                    · exact ⟨by simpa [← h, otherEnd_v] using hothX, h.symm ▸ hxX⟩
                  exact ⟨hxX, Finset.disjoint_right.mp hdropX_disj_intX hfint, hfinc,
                    ihf (G.otherEnd f x) hrest⟩
            exact hupgrade ws a hw
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachSet_iff, hreach_same]
      have hconn_dropX : G.IsConnectedDrop dropX := by
        by_cases h0 : dropX = ∅
        · rw [h0]; exact hG.2.1
        · have hpos : 0 < dropX.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (show dropX.card = 1 by omega)
          rw [hf]
          intro p q; by_contra hnot
          exact hG.2.2 f ⟨Finset.notMem_empty _, p, q, hG.2.1 p q, by simpa using hnot⟩
      have hExtD : ∀ e : {e : Fin m // e ∈ extE}, mkExt e ∈ dropG' → e.val ∈ dropX := fun e hm => by
        refine Finset.mem_image.mpr ⟨mkExt e, hm, ?_⟩
        have hlt : (mkExt e).val < extE.card := (eExt.symm e).isLt
        simp [mapDrop, dite_eq_left hlt, mkExt]
      have hPortD : ∀ i : Fin b, mkPort i ∈ dropG' → pnX.ports i ∈ dropX := fun i hm => by
        refine Finset.mem_image.mpr ⟨mkPort i, hm, ?_⟩
        have h1 : ¬ (mkPort i).val < extE.card := by dsimp [mkPort]; omega
        have h2 : (mkPort i).val < extE.card + b := by dsimp [mkPort]; omega
        have hi : (⟨(mkPort i).val - extE.card, by omega⟩ : Fin b) = i := Fin.ext (by dsimp [mkPort]; omega)
        simp [mapDrop, dite_eq_right h1, dite_eq_left h2, hi]
      have hIntYD : ∀ e : {e : Fin m // e ∈ intYE}, mkIntY e ∈ dropG' → e.val ∈ (∅ : Finset (Fin m)) :=
        fun e hm => absurd hm (hhitY e)
      -- Every vertex of `G'` reaches `inOut ⟨v₀, hv₀⟩` in `G' - dropG'`!
      have hto_v0 : ∀ w : Fin (outSet.card + Y.card),
          G'.Reachable dropG' Finset.univ w (inOut ⟨v₀, hv₀⟩) := by
        intro w
        by_cases hw : w.val < outSet.card
        · let vsub := eOut ⟨w.val, hw⟩
          have hw_eq : w = inOut vsub := Fin.ext (by simp [inOut, vsub])
          rw [hw_eq]
          exact hport_ext dropX ∅ dropG' hpart_eq hExtD hPortD hIntYD vsub.property hv₀ (hconn_dropX vsub.val v₀)
        · let ysub := eY ⟨w.val - outSet.card, by omega⟩
          have hw_eq : w = inY ysub := Fin.ext (by simp [inY, ysub]; omega)
          rw [hw_eq]
          -- Every component of `G[Y]` hits AT LEAST TWO distinct ports `i ≠ j`, so at least one avoids `dropG'` (`|dropG'| ≤ 1`)!
          obtain ⟨i, j, hij, hi, hj⟩ := component_hits_two_ports hG.2.1 hG.2.2 hYnu pnY ysub.property
          have hpick : ∃ k : Fin b, mkPort k ∉ dropG' ∧ G.Reachable ∅ Y ysub.val (pnY.insideEnd k) := by
            by_cases hmi : mkPort i ∈ dropG'
            · refine ⟨j, fun hmj => ?_, hj⟩
              have heq := Finset.card_le_one.mp hcard (mkPort i) hmi (mkPort j) hmj
              have hval := congrArg Fin.val heq; dsimp [mkPort] at hval
              exact hij (Fin.ext (by omega))
            · exact ⟨i, hmi, hi⟩
          obtain ⟨k, hkm, hk_reach⟩ := hpick
          have h1 := hliftY ∅ dropG' hIntYD ysub.property (pnY.insideEnd_mem k) hk_reach
          let x_k : {v : Fin n // v ∈ outSet} :=
            ⟨pnX.outsideEnd k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, pnX.outsideEnd_not_mem k⟩⟩
          have h2 : G'.Reachable dropG' Finset.univ (inY ⟨pnY.insideEnd k, pnY.insideEnd_mem k⟩) (inOut x_k) := by
            refine ⟨[mkPort k], Finset.mem_univ _, hkm, Or.inr (hPort_uv k).2, ?_, Finset.mem_univ _⟩
            rw [← (hPort_uv k).2, otherEnd_v, (hPort_uv k).1]
          have h3 := hport_ext dropX ∅ dropG' hpart_eq hExtD hPortD hIntYD x_k.property hv₀ (hconn_dropX x_k.val v₀)
          exact reachable_trans h1 (reachable_trans h2 h3)
      intro a c
      exact reachable_trans (hto_v0 a) (reachable_symm (hto_v0 c))
  have hG'_pet : G'.IsPetersenClass := by
    refine ⟨hG'_cubic, hG'_conn_drop ∅ (by simp), fun e ⟨_, a, c, _, hnot⟩ => ?_⟩
    have := hG'_conn_drop {e} (by simp) a c
    have hset : insert e (∅ : Finset (Fin (extE.card + b + intYE.card))) = {e} := by simp
    rw [hset] at hnot
    exact hnot this
  -- Part 2: Vertex count decreases strictly when `Y.card < X.card`.
  have hcard_lt : Y.card < X.card → outSet.card + Y.card < n := fun hlt => by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [outSet]
    omega
  -- Part 3: Matching lifting via `usablePortSets G X pnX = usablePortSets G Y pnY`,
  -- preserving all exterior edge labels and selected ports!
  have hlift_pm : ∀ M', G'.IsPerfectMatching M' →
      ∃ M, G.IsPerfectMatching M ∧
        (∀ (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}),
          e.val ∈ M ↔ substExtEdge G X Y b e ∈ M') ∧
        (∀ i : Fin b, pnX.ports i ∈ M ↔ substPortEdge G X Y i ∈ M') := by
    intro M' hM'
    let P : Finset (Fin b) := Finset.univ.filter fun i : Fin b => mkPort i ∈ M'
    -- Show `P ∈ usablePortSets G Y pnY`!
    have hP_inj : Set.InjOn pnY.insideEnd (P : Set (Fin b)) := by
      intro i hi j hj heq
      have hmi : mkPort i ∈ M' := (Finset.mem_filter.mp hi).2
      have hmj : mkPort j ∈ M' := (Finset.mem_filter.mp hj).2
      let w := inY ⟨pnY.insideEnd j, pnY.insideEnd_mem j⟩
      have h1 : mkPort i ∈ M'.filter (fun e => G'.incVertex e w) := by
        refine Finset.mem_filter.mpr ⟨hmi, Or.inr ?_⟩
        rw [(hPort_uv i).2]; congr 1; exact Subtype.ext heq
      have h2 : mkPort j ∈ M'.filter (fun e => G'.incVertex e w) :=
        Finset.mem_filter.mpr ⟨hmj, Or.inr (hPort_uv j).2⟩
      have heq_p := Finset.card_le_one.mp (hM' w).le (mkPort i) h1 (mkPort j) h2
      have hval := congrArg Fin.val heq_p; dsimp [mkPort] at hval
      exact Fin.ext (by omega)
    have hP_card : (P.image pnY.insideEnd).card = P.card := Finset.card_image_of_injOn hP_inj
    -- Restrict `M'` to internal edges of `Y`: gives a perfect matching on `Y \ P.image pnY.insideEnd`!
    let M_Y : Finset (Fin m) := (intYE.attach.filter fun e => mkIntY e ∈ M').image Subtype.val
    have hMY_pm : G.IsPerfectMatchingOn (Y \ P.image pnY.insideEnd) M_Y := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have heM' : mkIntY e' ∈ M' := (Finset.mem_filter.mp he').2
        have ⟨huY, hvY⟩ := (Finset.mem_filter.mp e'.property).2
        have hnot_hit : ∀ y ∈ Y, G.incVertex e'.val y → y ∉ P.image pnY.insideEnd := by
          intro y hyY hinc hyP
          rcases Finset.mem_image.mp hyP with ⟨i, hiP, hyi⟩
          have hmi : mkPort i ∈ M' := (Finset.mem_filter.mp hiP).2
          let w := inY ⟨y, hyY⟩
          have h1 : mkIntY e' ∈ M'.filter (fun f => G'.incVertex f w) := by
            refine Finset.mem_filter.mpr ⟨heM', ?_⟩
            have ⟨hu', hv'⟩ := hIntY_uv e'
            rcases hinc with h | h
            · left; rw [hu']; congr 1; exact Subtype.ext h
            · right; rw [hv']; congr 1; exact Subtype.ext h
          have h2 : mkPort i ∈ M'.filter (fun f => G'.incVertex f w) := by
            refine Finset.mem_filter.mpr ⟨hmi, Or.inr ?_⟩
            rw [(hPort_uv i).2]; congr 1; exact Subtype.ext hyi
          have heq_f := Finset.card_le_one.mp (hM' w).le (mkIntY e') h1 (mkPort i) h2
          have hval := congrArg Fin.val heq_f; dsimp [mkIntY, mkPort] at hval; omega
        exact ⟨Finset.mem_sdiff.mpr ⟨huY, hnot_hit _ huY (incVertex_u G _)⟩,
          Finset.mem_sdiff.mpr ⟨hvY, hnot_hit _ hvY (incVertex_v G _)⟩⟩
      · intro y hy
        have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy).1
        have hy_nP : y ∉ P.image pnY.insideEnd := (Finset.mem_sdiff.mp hy).2
        let w := inY ⟨y, hyY⟩
        obtain ⟨e', he'⟩ := Finset.card_eq_one.mp (hM' w)
        have he'_mem : e' ∈ M'.filter (fun f => G'.incVertex f w) := by rw [he']; simp
        have he'M' : e' ∈ M' := (Finset.mem_filter.mp he'_mem).1
        have he'inc : G'.incVertex e' w := (Finset.mem_filter.mp he'_mem).2
        -- `e'` MUST be `mkIntY a` (cannot be `mkExt`, and cannot be `mkPort i` since `y ∉ P.image pnY.insideEnd`).
        have he'_int : ∃ a : {e : Fin m // e ∈ intYE}, e' = mkIntY a := by
          rcases hedge_cases e' with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨a, rfl⟩
          · exfalso; have ⟨hu', hv'⟩ := hExt_uv a
            rcases he'inc with h | h
            · exact hinOut_ne_inY _ _ (hu'.symm.trans h)
            · exact hinOut_ne_inY _ _ (hv'.symm.trans h)
          · exfalso; have ⟨hu', hv'⟩ := hPort_uv i
            rcases he'inc with h | h
            · exact hinOut_ne_inY _ _ (hu'.symm.trans h)
            · have hy_eq : pnY.insideEnd i = y := congrArg Subtype.val (hinY_inj (hv'.symm.trans h))
              exact hy_nP (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'M'⟩, hy_eq⟩)
          · exact ⟨a, rfl⟩
        obtain ⟨a, rfl⟩ := he'_int
        have ha_inc : G.incVertex a.val y := by
          have ⟨hu', hv'⟩ := hIntY_uv a
          rcases he'inc with h | h
          · left; exact congrArg Subtype.val (hinY_inj (hu'.symm.trans h))
          · right; exact congrArg Subtype.val (hinY_inj (hv'.symm.trans h))
        have hfilt : M_Y.filter (fun e => G.incVertex e y) = {a.val} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, M_Y, Finset.mem_image]
          constructor
          · rintro ⟨⟨b', hb', rfl⟩, hinc⟩
            have hb'M' : mkIntY b' ∈ M' := hb'.2
            have hb'inc : G'.incVertex (mkIntY b') w := by
              have ⟨hu', hv'⟩ := hIntY_uv b'
              rcases hinc with h | h
              · left; rw [hu']; congr 1; exact Subtype.ext h
              · right; rw [hv']; congr 1; exact Subtype.ext h
            have hb'mem : mkIntY b' ∈ M'.filter (fun f => G'.incVertex f w) :=
              Finset.mem_filter.mpr ⟨hb'M', hb'inc⟩
            rw [he'] at hb'mem
            have hval := congrArg Fin.val (Finset.mem_singleton.mp hb'mem); dsimp [mkIntY] at hval
            exact congrArg Subtype.val (eIntY.symm.injective (Fin.ext (by omega)))
          · rintro rfl
            exact ⟨⟨a, ⟨Finset.mem_attach _ _, he'M'⟩, rfl⟩, ha_inc⟩
        rw [hfilt, Finset.card_singleton]
    have hP_in_X : P ∈ usablePortSets G X pnX := by
      rw [hM_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP_card, M_Y, hMY_pm⟩
    have ⟨hPX_card, M_X, hMX_pm⟩ := (Finset.mem_filter.mp hP_in_X).2
    have hPX_inj : Set.InjOn pnX.insideEnd (P : Set (Fin b)) :=
      Finset.injOn_of_card_image_eq hPX_card
    -- Assemble lifted matching `M = M_ext ∪ P.image pnX.ports ∪ M_X` in `G`!
    let M_ext : Finset (Fin m) := (extE.attach.filter fun e => mkExt e ∈ M').image Subtype.val
    let M_ports : Finset (Fin m) := P.image pnX.ports
    let M : Finset (Fin m) := M_ext ∪ M_ports ∪ M_X
    have hpres_ext : ∀ (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}),
        e.val ∈ M ↔ substExtEdge G X Y b e ∈ M' := by
      intro e
      have ⟨hu_out, hv_out⟩ := (Finset.mem_filter.mp e.property).2
      have hu_nX : G.u e.val ∉ X := (Finset.mem_sdiff.mp hu_out).2
      have hv_nX : G.v e.val ∉ X := (Finset.mem_sdiff.mp hv_out).2
      simp only [M, Finset.mem_union]
      constructor
      · rintro ((he_ext | he_p) | he_x)
        · rcases Finset.mem_image.mp he_ext with ⟨a, ha, hae⟩
          have ha_eq : a = e := Subtype.ext hae
          exact ha_eq ▸ (Finset.mem_filter.mp ha).2
        · rcases Finset.mem_image.mp he_p with ⟨i, _, hi⟩
          have hbd := (Finset.mem_filter.mp (hi ▸ pnX.port_mem_bd i)).2
          rcases hbd with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hu_nX
          · exact absurd h1 hv_nX
        · exact absurd (Finset.mem_sdiff.mp (hMX_pm.1 e.val he_x).1).1 hu_nX
      · intro heM'
        exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heM'⟩, rfl⟩))
    have hpres_port : ∀ i : Fin b, pnX.ports i ∈ M ↔ substPortEdge G X Y i ∈ M' := by
      intro i
      have hbd := (Finset.mem_filter.mp (pnX.port_mem_bd i)).2
      simp only [M, Finset.mem_union]
      constructor
      · rintro ((he_ext | he_p) | he_x)
        · rcases Finset.mem_image.mp he_ext with ⟨a, _, ha⟩
          have ⟨hu_out, hv_out⟩ := (Finset.mem_filter.mp a.property).2
          rw [ha] at hu_out hv_out
          rcases hbd with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 (Finset.mem_sdiff.mp hu_out).2
          · exact absurd h1 (Finset.mem_sdiff.mp hv_out).2
        · rcases Finset.mem_image.mp he_p with ⟨j, hjP, hj⟩
          have hji : j = i := pnX.inj hj
          exact hji ▸ (Finset.mem_filter.mp hjP).2
        · have ⟨huX, hvX⟩ := hMX_pm.1 (pnX.ports i) he_x
          rcases hbd with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd (Finset.mem_sdiff.mp hvX).1 h2
          · exact absurd (Finset.mem_sdiff.mp huX).1 h2
      · intro hiM'
        exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiM'⟩, rfl⟩))
    refine ⟨M, ?_, hpres_ext, hpres_port⟩
    intro x
    by_cases hxX : x ∈ X
    · -- Inside `X`: no edge of `M_ext` touches `x`. Either `x = pnX.insideEnd i` for a unique `i ∈ P`
      -- (covered ONLY by `pnX.ports i`), or `x ∈ X \ P.image pnX.insideEnd` (covered ONLY by `M_X`)!
      have hno_ext : ∀ e ∈ M_ext, ¬ G.incVertex e x := by
        intro e he hinc
        rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
        have ⟨hu, hv⟩ := (Finset.mem_filter.mp a.property).2
        rcases hinc with rfl | rfl
        · exact (Finset.mem_sdiff.mp hu).2 hxX
        · exact (Finset.mem_sdiff.mp hv).2 hxX
      by_cases hxP : x ∈ P.image pnX.insideEnd
      · rcases Finset.mem_image.mp hxP with ⟨i, hiP, rfl⟩
        have hno_MX : ∀ e ∈ M_X, ¬ G.incVertex e (pnX.insideEnd i) := by
          intro e he hinc
          have ⟨hu, hv⟩ := hMX_pm.1 e he
          rcases hinc with h | h
          · exact (Finset.mem_sdiff.mp hu).2 (h ▸ hxP)
          · exact (Finset.mem_sdiff.mp hv).2 (h ▸ hxP)
        have hfilt : M.filter (fun e => G.incVertex e (pnX.insideEnd i)) = {pnX.ports i} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_union]
          constructor
          · rintro ⟨(he_ext | he_p) | he_x, hinc⟩
            · exact absurd hinc (hno_ext e he_ext)
            · rcases Finset.mem_image.mp he_p with ⟨j, hjP, rfl⟩
              have hj_eq : pnX.insideEnd j = pnX.insideEnd i := by
                have hjo := pnX.port_joins j
                rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h
                · exact hu.symm.trans h
                · exact absurd (hv.symm.trans h ▸ hxX) (pnX.outsideEnd_not_mem j)
                · exact absurd (hu.symm.trans h ▸ hxX) (pnX.outsideEnd_not_mem j)
                · exact hv.symm.trans h
              rw [hPX_inj hjP hiP hj_eq]
            · exact absurd hinc (hno_MX e he_x)
          · rintro rfl
            exact ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨i, hiP, rfl⟩)),
              (joins_iff_inc_other.mp (pnX.port_joins i)).1⟩
        rw [hfilt, Finset.card_singleton]
      · have hx_rem : x ∈ X \ P.image pnX.insideEnd := Finset.mem_sdiff.mpr ⟨hxX, hxP⟩
        have hno_ports : ∀ e ∈ M_ports, ¬ G.incVertex e x := by
          intro e he hinc
          rcases Finset.mem_image.mp he with ⟨i, hiP, rfl⟩
          have hjo := pnX.port_joins i
          rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h
          · exact hxP (Finset.mem_image.mpr ⟨i, hiP, hu.symm.trans h⟩)
          · exact pnX.outsideEnd_not_mem i (hv.symm.trans h ▸ hxX)
          · exact pnX.outsideEnd_not_mem i (hu.symm.trans h ▸ hxX)
          · exact hxP (Finset.mem_image.mpr ⟨i, hiP, hv.symm.trans h⟩)
        have hfilt : M.filter (fun e => G.incVertex e x) = M_X.filter (fun e => G.incVertex e x) := by
          ext e
          simp only [Finset.mem_filter, M, Finset.mem_union]
          constructor
          · rintro ⟨(he_ext | he_p) | he_x, hinc⟩
            · exact absurd hinc (hno_ext e he_ext)
            · exact absurd hinc (hno_ports e he_p)
            · exact ⟨he_x, hinc⟩
          · rintro ⟨he_x, hinc⟩; exact ⟨Or.inr he_x, hinc⟩
        rw [hfilt]
        exact hMX_pm.2 x hx_rem
    · -- Outside `X` (`x ∈ outSet`): `M_X` never touches `x`; unique edge of `M'` at `inOut x` maps to unique edge of `M_ext ∪ M_ports` at `x`!
      have hxOut : x ∈ outSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxX⟩
      have hno_MX : ∀ e ∈ M_X, ¬ G.incVertex e x := by
        intro e he hinc
        have ⟨hu, hv⟩ := hMX_pm.1 e he
        rcases hinc with rfl | rfl
        · exact hxX (Finset.mem_sdiff.mp hu).1
        · exact hxX (Finset.mem_sdiff.mp hv).1
      let w := inOut ⟨x, hxOut⟩
      obtain ⟨e', he'⟩ := Finset.card_eq_one.mp (hM' w)
      have he'_mem : e' ∈ M'.filter (fun f => G'.incVertex f w) := by rw [he']; simp
      have he'M' : e' ∈ M' := (Finset.mem_filter.mp he'_mem).1
      have he'inc : G'.incVertex e' w := (Finset.mem_filter.mp he'_mem).2
      rcases hedge_cases e' with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨a, rfl⟩
      · have ha_inc : G.incVertex a.val x := by
          have ⟨hu', hv'⟩ := hExt_uv a
          rcases he'inc with h | h
          · left; exact congrArg Subtype.val (hinOut_inj (hu'.symm.trans h))
          · right; exact congrArg Subtype.val (hinOut_inj (hv'.symm.trans h))
        have hfilt : M.filter (fun e => G.incVertex e x) = {a.val} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_union]
          constructor
          · rintro ⟨(he_ext | he_p) | he_x, hinc⟩
            · rcases Finset.mem_image.mp he_ext with ⟨b', hb', rfl⟩
              have hb'inc : G'.incVertex (mkExt b') w := by
                have ⟨hu', hv'⟩ := hExt_uv b'
                rcases hinc with h | h
                · left; rw [hu']; congr 1; exact Subtype.ext h
                · right; rw [hv']; congr 1; exact Subtype.ext h
              have hb'mem : mkExt b' ∈ M'.filter (fun f => G'.incVertex f w) :=
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb').2, hb'inc⟩
              rw [he'] at hb'mem
              have hval := congrArg Fin.val (Finset.mem_singleton.mp hb'mem); dsimp [mkExt] at hval
              exact congrArg Subtype.val (eExt.symm.injective (Fin.ext hval))
            · rcases Finset.mem_image.mp he_p with ⟨j, hjP, rfl⟩
              have hj_out : pnX.outsideEnd j = x := by
                have hjo := pnX.port_joins j
                rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h
                · exact absurd (hu.symm.trans h ▸ pnX.insideEnd_mem j) hxX
                · exact hv.symm.trans h
                · exact hu.symm.trans h
                · exact absurd (hv.symm.trans h ▸ pnX.insideEnd_mem j) hxX
              have hj_inc : G'.incVertex (mkPort j) w := by
                left; rw [(hPort_uv j).1]; congr 1; exact Subtype.ext hj_out
              have hj_mem : mkPort j ∈ M'.filter (fun f => G'.incVertex f w) :=
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjP).2, hj_inc⟩
              rw [he'] at hj_mem
              have hval := congrArg Fin.val (Finset.mem_singleton.mp hj_mem)
              dsimp [mkPort, mkExt] at hval; omega
            · exact absurd hinc (hno_MX e he_x)
          · rintro rfl
            exact ⟨Or.inl (Or.inl (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'M'⟩, rfl⟩)), ha_inc⟩
        rw [hfilt, Finset.card_singleton]
      · have hi_out : pnX.outsideEnd i = x := by
          have ⟨hu', hv'⟩ := hPort_uv i
          rcases he'inc with h | h
          · exact congrArg Subtype.val (hinOut_inj (hu'.symm.trans h))
          · exact absurd (hv'.symm.trans h).symm (hinOut_ne_inY _ _)
        have hi_inc : G.incVertex (pnX.ports i) x :=
          hi_out ▸ (joins_iff_inc_other.mp (joins_symm.mp (pnX.port_joins i))).1
        have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'M'⟩
        have hfilt : M.filter (fun e => G.incVertex e x) = {pnX.ports i} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_union]
          constructor
          · rintro ⟨(he_ext | he_p) | he_x, hinc⟩
            · rcases Finset.mem_image.mp he_ext with ⟨b', hb', rfl⟩
              have hb'inc : G'.incVertex (mkExt b') w := by
                have ⟨hu', hv'⟩ := hExt_uv b'
                rcases hinc with h | h
                · left; rw [hu']; congr 1; exact Subtype.ext h
                · right; rw [hv']; congr 1; exact Subtype.ext h
              have hb'mem : mkExt b' ∈ M'.filter (fun f => G'.incVertex f w) :=
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb').2, hb'inc⟩
              rw [he'] at hb'mem
              have hval := congrArg Fin.val (Finset.mem_singleton.mp hb'mem)
              dsimp [mkExt, mkPort] at hval; omega
            · rcases Finset.mem_image.mp he_p with ⟨j, hjP, rfl⟩
              have hj_out : pnX.outsideEnd j = x := by
                have hjo := pnX.port_joins j
                rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h
                · exact absurd (hu.symm.trans h ▸ pnX.insideEnd_mem j) hxX
                · exact hv.symm.trans h
                · exact hu.symm.trans h
                · exact absurd (hv.symm.trans h ▸ pnX.insideEnd_mem j) hxX
              have hj_inc : G'.incVertex (mkPort j) w := by
                left; rw [(hPort_uv j).1]; congr 1; exact Subtype.ext hj_out
              have hj_mem : mkPort j ∈ M'.filter (fun f => G'.incVertex f w) :=
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjP).2, hj_inc⟩
              rw [he'] at hj_mem
              have hval := congrArg Fin.val (Finset.mem_singleton.mp hj_mem)
              dsimp [mkPort] at hval
              have : j = i := Fin.ext (by omega)
              rw [this]
            · exact absurd hinc (hno_MX e he_x)
          · rintro rfl
            exact ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨i, hiP, rfl⟩)), hi_inc⟩
        rw [hfilt, Finset.card_singleton]
      · exfalso
        have ⟨hu', hv'⟩ := hIntY_uv a
        rcases he'inc with h | h
        · exact hinOut_ne_inY _ _ (hu'.symm.trans h).symm
        · exact hinOut_ne_inY _ _ (hv'.symm.trans h).symm
  exact ⟨hG'_pet, hcard_lt, hlift_pm⟩

end ShoreSubstitution

/-! ### Computable Shore Signature & Concrete Figure 1 Ladder Witness -/

section ConcreteSignatureWitness

/-- Computable shore signature `(usableMasks, π_X, 𝒟_X)` for small finite instances
(using computable backtracking perfect-matching search on `G[W]`, matching `verify.py`!). -/
def hasPerfectMatchingOnComp {n m : ℕ} (G : Multigraph n m) (fuel : ℕ) (W : Finset (Fin n)) : Bool :=
  match fuel with
  | 0 => decide (W = ∅)
  | fuel' + 1 =>
      match (List.finRange n).filter (fun x => decide (x ∈ W)) with
      | [] => true
      | a :: _ =>
          ((List.finRange m).filter (fun e => decide (e ∈ G.incEdges a))).any fun e =>
            let b := G.otherEnd e a
            decide (b ∈ W) && hasPerfectMatchingOnComp G fuel' ((W.erase a).erase b)

/-- Computable `b`-port signature on small graphs returning `(usableBitmasks, π_X, 𝒟_X)`. -/
def shoreSignatureComp {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : PortNumbering G X b) :
    List ℕ × List ℕ × List (List ℕ) :=
  let masks := (List.range (2 ^ b)).filter fun mask =>
    let portsOn := (List.finRange b).filter (fun i => (mask >>> i.val) % 2 == 1)
    let holes := (portsOn.map pn.insideEnd).toFinset
    decide (holes.card == portsOn.length) &&
    hasPerfectMatchingOnComp G X.card (X \ holes)
  let pi0 := (List.finRange b).map fun i => (portPartition G X pn ∅ i).val
  let delList := (((List.finRange m).filter (fun f => decide (f ∈ G.internalEdges X))).map fun f =>
    (List.finRange b).map fun i => (portPartition G X pn {f} i).val).eraseDups
  (masks, pi0, delList)

/-- Concrete `prism(6)` graph (`12` vertices, `18` edges): top ring `0..5`, bottom ring `6..11`,
rungs `i-(i+6)`. Models Figure 1's two 4-port ladders (`w = 2` vs `w = 4` rungs). -/
def prism6Edges (e : Fin 18) : Fin 12 × Fin 12 :=
  match e.val with
  | 0 => (0, 1)  | 1 => (1, 2)  | 2 => (2, 3)
  | 3 => (3, 4)  | 4 => (4, 5)  | 5 => (5, 0)
  | 6 => (6, 7)  | 7 => (7, 8)  | 8 => (8, 9)
  | 9 => (9, 10) | 10 => (10, 11) | 11 => (11, 6)
  | 12 => (0, 6) | 13 => (1, 7) | 14 => (2, 8)
  | 15 => (3, 9) | 16 => (4, 10) | _ => (5, 11)

def prism6Graph : Multigraph 12 18 where
  u e := (prism6Edges e).1
  v e := (prism6Edges e).2
  loopless := by decide

/-- 2-rung ladder shore `Y = {0,1,6,7}` and 4-rung ladder shore `X = {0,1,2,3,6,7,8,9}` in `prism(6)`
(exact Figure 1 ladder pair, saving 4 vertices!). -/
def ladder2Shore : Finset (Fin 12) := {0, 1, 6, 7}
def ladder4Shore : Finset (Fin 12) := {0, 1, 2, 3, 6, 7, 8, 9}

def ladder2Ports : PortNumbering prism6Graph ladder2Shore 4 where
  ports i := match i.val with | 0 => 5 | 1 => 1 | 2 => 11 | _ => 7
  inj := by decide
  image_eq := by decide

def ladder4Ports : PortNumbering prism6Graph ladder4Shore 4 where
  ports i := match i.val with | 0 => 5 | 1 => 3 | 2 => 11 | _ => 9
  inj := by decide
  image_eq := by decide

/-- Fast Hamiltonian-cycle 2-edge-connectivity helper for concrete small cubic graphs:
if `prism6Graph` has a spanning cycle `[0, 1, 2, 3, 4, 17, 10, 9, 8, 7, 6, 12]` visiting all 12 vertices,
then deleting ANY single edge leaves a spanning walk, hence `prism6Graph` is connected and bridgeless! -/
private lemma prism6_isPetersenClass : prism6Graph.IsPetersenClass := by
  have hcubic : prism6Graph.IsCubic := by decide
  -- Explicit Hamiltonian cycle order `0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 11 -> 10 -> 9 -> 8 -> 7 -> 6 -> 0`
  -- with edges `0, 1, 2, 3, 4, 17, 10, 9, 8, 7, 6, 12`:
  let cycV : Fin 12 → Fin 12 := fun k => match k.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
    | 6 => 11 | 7 => 10 | 8 => 9 | 9 => 8 | 10 => 7 | _ => 6
  let cycE : Fin 12 → Fin 18 := fun k => match k.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 17
    | 6 => 10 | 7 => 9 | 8 => 8 | 9 => 7 | 10 => 6 | _ => 12
  have hstep : ∀ k : Fin 12,
      prism6Graph.joins (cycE k) (cycV k) (cycV ⟨(k.val + 1) % 12, Nat.mod_lt _ (by omega)⟩) := by
    decide
  have hcycE_inj : Function.Injective cycE := by decide
  have hcycV_surj : ∀ x : Fin 12, ∃ k : Fin 12, cycV k = x := by decide
  have hconn_drop : ∀ (drop : Finset (Fin 18)), drop.card ≤ 1 → prism6Graph.IsConnectedDrop drop := by
    intro drop hcard
    -- Since `cycE` takes 12 distinct values and `|drop| ≤ 1`, there is some `k0` with `cycE k0 ∉ drop`
    -- wait: we want the SINGLE bad edge (if any) to be the gap! Pick `k0` such that ALL OTHER 11 cycle edges avoid `drop`!
    have hgap : ∃ k0 : Fin 12, ∀ j : Fin 12, j ≠ k0 → cycE j ∉ drop := by
      by_cases hex : ∃ k0 : Fin 12, cycE k0 ∈ drop
      · obtain ⟨k0, hk0⟩ := hex
        refine ⟨k0, fun j hne hj => hne (hcycE_inj (Finset.card_le_one.mp hcard (cycE j) hj (cycE k0) hk0))⟩
      · push Not at hex
        exact ⟨0, fun j _ => hex j⟩
    obtain ⟨k0, hk0⟩ := hgap
    -- Walking forward from `k0 + 1` along the 11 remaining cycle edges reaches EVERY `cycV ((k0 + 1 + t) % 12)` for `t ≤ 11`!
    let base : Fin 12 := ⟨(k0.val + 1) % 12, Nat.mod_lt _ (by omega)⟩
    have hreach_from_base : ∀ t : ℕ, t ≤ 11 →
        prism6Graph.Reachable drop Finset.univ (cycV base)
          (cycV ⟨(k0.val + 1 + t) % 12, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      induction t with
      | zero => intro _; exact reachable_refl (Finset.mem_univ _)
      | succ t ih =>
          intro hlt
          have hprev := ih (by omega)
          let idx : Fin 12 := ⟨(k0.val + 1 + t) % 12, Nat.mod_lt _ (by omega)⟩
          have hne : idx ≠ k0 := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only [idx] at hval
            omega
          have hnd : cycE idx ∉ drop := hk0 idx hne
          have hjo := hstep idx
          have hnext_idx : (⟨(idx.val + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
              ⟨(k0.val + 1 + (t + 1)) % 12, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [idx]; omega
          rw [hnext_idx] at hjo
          have h1 : prism6Graph.Reachable drop Finset.univ (cycV idx)
              (cycV ⟨(k0.val + 1 + (t + 1)) % 12, Nat.mod_lt _ (by omega)⟩) := by
            obtain ⟨hinc, hoth⟩ := joins_iff_inc_other.mp hjo
            exact ⟨[cycE idx], Finset.mem_univ _, hnd, hinc, hoth, Finset.mem_univ _⟩
          exact reachable_trans hprev h1
    have hreach_all : ∀ x : Fin 12, prism6Graph.Reachable drop Finset.univ (cycV base) x := by
      intro x
      obtain ⟨k, rfl⟩ := hcycV_surj x
      let t := (k.val + 12 - (k0.val + 1) % 12) % 12
      have ht_le : t ≤ 11 := by omega
      have hk_eq : (⟨(k0.val + 1 + t) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = k := by
        apply Fin.ext; dsimp only [t]; omega
      simpa [hk_eq] using hreach_from_base t ht_le
    intro a b
    exact reachable_trans (reachable_symm (hreach_all a)) (hreach_all b)
  refine ⟨hcubic, hconn_drop ∅ (by simp), fun e ⟨_, a, b, _, hnot⟩ => ?_⟩
  have h1 := hconn_drop {e} (by simp) a b
  have hset : insert e (∅ : Finset (Fin 18)) = {e} := by simp
  rw [hset] at hnot
  exact hnot h1

/-- Figure 1 concrete witness: `prism(6)` is in `IsPetersenClass`, BOTH 2-rung and 4-rung
ladders have the EXACT same computable boundary signature `(usableMasks = [0, 3, 5, 10, 12, 15],
π = [0, 0, 0, 0], 𝒟 = [[0, 0, 0, 0]])`, and substituting `Y` for `X` saves 4 vertices! -/
theorem figure1_ladder_same_signature :
    prism6Graph.IsPetersenClass ∧
    ladder2Shore.card = 4 ∧ ladder4Shore.card = 8 ∧
    shoreSignatureComp prism6Graph ladder2Shore ladder2Ports =
      ([0, 3, 5, 10, 12, 15], [0, 0, 0, 0], [[0, 0, 0, 0]]) ∧
    shoreSignatureComp prism6Graph ladder4Shore ladder4Ports =
      ([0, 3, 5, 10, 12, 15], [0, 0, 0, 0], [[0, 0, 0, 0]]) := by
  refine ⟨prism6_isPetersenClass, by decide, by decide, by decide, by decide⟩

end ConcreteSignatureWitness

end PetersenNC
