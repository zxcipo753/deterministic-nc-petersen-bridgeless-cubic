module

public import PetersenNC.Basic

@[expose] public section

/-!
# PetersenNC.CertifiedCycle

Section 1.3, Section 1.4, and Introduction (Petersen 8-cycle counterexample):
- Fault-tolerant walk certificates `CycleCert G F R` (main walk `W_e` in `G - F` plus
  backup walk `W_{e,j}` in `G - F - f` for every step `j` of `W_e`),
- Computable certificate verifier `verifyCycleCertComp` + soundness theorem,
- Disjoint-footprint batch lemma: disjoint closed-neighborhood footprints guarantee every
  walk avoids all deleted halves `⋃ F_α`,
- Simultaneous certified deletion preserves connectivity and bridgelessness
  (`simultaneous_cert_deletion_bridgeless`),
- Degree-2 odd-chain / even-cycle suppression theorem & exact parity matching lifting
  with protected-edge preservation (`suppression_petersen_and_lift`),
- Concrete 10-vertex Petersen graph and 8-cycle `2,3,4,9,6,8,5,7,2` counterexample proving
  that BOTH alternating halves turn edge `0-1` into a bridge.
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

section CertifiedDeletion

variable {n m : ℕ}

/-- Fault-tolerant walk certificate for deleting an edge set `F` from `G` with length
bound `R` (Section 1.3). -/
structure CycleCert (G : Multigraph n m) (F : Finset (Fin m)) (R : ℕ) where
  mainWalk : Fin m → List (Fin m)
  backupWalk : Fin m → ℕ → List (Fin m)
  main_valid : ∀ e ∈ F,
    G.IsValidWalk F Finset.univ (G.u e) (G.v e) (mainWalk e) ∧ (mainWalk e).length ≤ R
  backup_valid : ∀ e ∈ F, ∀ (j : ℕ) (hj : j < (mainWalk e).length),
    G.IsValidWalk (insert ((mainWalk e).get ⟨j, hj⟩) F) Finset.univ (G.u e) (G.v e)
      (backupWalk e j) ∧ (backupWalk e j).length ≤ R

/-- Computable verifier checking a raw certificate table `(mainWalk, backupWalk)` for
an edge set `F` with walk-length bound `R`. -/
def verifyCycleCertComp (G : Multigraph n m) (F : Finset (Fin m)) (R : ℕ)
    (mainWalk : Fin m → List (Fin m)) (backupWalk : Fin m → ℕ → List (Fin m)) : Bool :=
  ((List.finRange m).filter (fun e => decide (e ∈ F))).all fun e =>
    let w := mainWalk e
    decide (G.IsValidWalk F Finset.univ (G.u e) (G.v e) w) &&
    decide (w.length ≤ R) &&
    (List.range w.length).all fun j =>
      match w[j]? with
      | none => false
      | some f =>
          let bw := backupWalk e j
          decide (G.IsValidWalk (insert f F) Finset.univ (G.u e) (G.v e) bw) &&
          decide (bw.length ≤ R)

/-- Vertices touched by an edge list. -/
def edgeListVertices (G : Multigraph n m) (ws : List (Fin m)) : Finset (Fin n) :=
  ws.foldr (fun e acc => insert (G.u e) (insert (G.v e) acc)) ∅

lemma mem_edgeListVertices_of_mem {G : Multigraph n m} {ws : List (Fin m)} {e : Fin m}
    (he : e ∈ ws) : G.u e ∈ edgeListVertices G ws ∧ G.v e ∈ edgeListVertices G ws := by
  induction ws with
  | nil => simp at he
  | cons a as ih =>
      simp only [edgeListVertices, List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · have ⟨hu, hv⟩ := ih hmem
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)⟩

/-- Support of a cycle certificate: cycle vertices together with all endpoints of edges
used on its main and backup walks (Section 1.4). -/
def certSupport (G : Multigraph n m) (C_vs : Finset (Fin n)) (F : Finset (Fin m))
    {R : ℕ} (cert : CycleCert G F R) : Finset (Fin n) :=
  C_vs ∪ F.biUnion fun e =>
    edgeListVertices G (cert.mainWalk e) ∪
    (Finset.range (cert.mainWalk e).length).biUnion fun j =>
      edgeListVertices G (cert.backupWalk e j)

/-- Footprint of a cycle reduction: closed neighborhood `N_G[support]` (Section 1.4). -/
def certFootprint (G : Multigraph n m) (C_vs : Finset (Fin n)) (F : Finset (Fin m))
    {R : ℕ} (cert : CycleCert G F R) : Finset (Fin n) :=
  G.closedNbhd (certSupport G C_vs F cert)

lemma subset_closedNbhd (G : Multigraph n m) (S : Finset (Fin n)) :
    S ⊆ G.closedNbhd S := fun x hx =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl hx⟩

/-- Disjoint footprints guarantee that every edge used in any main or backup walk of
certificate `cert₁` is disjoint from the deleted half `F₂` of any other cycle `C₂`
(provided all edges of `F₂` have endpoints in `C₂`). -/
theorem disjoint_footprints_avoid_deleted {G : Multigraph n m}
    {C₁ C₂ : Finset (Fin n)} {F₁ F₂ : Finset (Fin m)} {R : ℕ}
    (cert₁ : CycleCert G F₁ R) (cert₂ : CycleCert G F₂ R)
    (hF₂ : ∀ e ∈ F₂, G.u e ∈ C₂ ∧ G.v e ∈ C₂)
    (hdisj : Disjoint (certFootprint G C₁ F₁ cert₁) (certFootprint G C₂ F₂ cert₂)) :
    ∀ e ∈ F₁,
      (∀ f ∈ cert₁.mainWalk e, f ∉ F₂) ∧
      (∀ (j : ℕ), j < (cert₁.mainWalk e).length → ∀ f ∈ cert₁.backupWalk e j, f ∉ F₂) := by
  have hsub1 : certSupport G C₁ F₁ cert₁ ⊆ certFootprint G C₁ F₁ cert₁ :=
    subset_closedNbhd G _
  have hsub2 : C₂ ⊆ certFootprint G C₂ F₂ cert₂ :=
    Finset.subset_union_left.trans (subset_closedNbhd G _)
  intro e he
  refine ⟨fun f hf hfF2 => ?_, fun j hj f hf hfF2 => ?_⟩
  · have hu1 : G.u f ∈ certSupport G C₁ F₁ cert₁ :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he,
        Finset.mem_union_left _ (mem_edgeListVertices_of_mem hf).1⟩)
    have hu2 : G.u f ∈ C₂ := (hF₂ f hfF2).1
    exact Finset.disjoint_left.mp hdisj (hsub1 hu1) (hsub2 hu2)
  · have hu1 : G.u f ∈ certSupport G C₁ F₁ cert₁ :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
          (mem_edgeListVertices_of_mem hf).1⟩)⟩)
    have hu2 : G.u f ∈ C₂ := (hF₂ f hfF2).1
    exact Finset.disjoint_left.mp hdisj (hsub1 hu1) (hsub2 hu2)

/-- Helper: if a walk `ws` avoids `drop` and contains no edge in `extra`, it avoids `drop ∪ extra`. -/
lemma isValidWalk_avoid_extra {G : Multigraph n m} {drop extra : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b : Fin n} {ws : List (Fin m)}
    (hw : G.IsValidWalk drop allow a b ws) (havoid : ∀ f ∈ ws, f ∉ extra) :
    G.IsValidWalk (drop ∪ extra) allow a b ws := by
  induction ws generalizing a with
  | nil => exact hw
  | cons e es ih =>
      rcases hw with ⟨ha, hnd, hinc, hrest⟩
      refine ⟨ha, ?_, hinc, ih hrest (fun f hf => havoid f (List.mem_cons_of_mem e hf))⟩
      simp only [Finset.mem_union, not_or]
      exact ⟨hnd, havoid e List.mem_cons_self⟩

/-- Core rerouting lemma: if every edge `e ∈ F_tot` has a main walk in `G - F_tot` and
for every step `j` of that walk a backup walk in `G - F_tot - W[j]`, then deleting `F_tot`
preserves reachability BOTH without any additional failure AND after any single surviving
edge failure `f ∉ F_tot`! -/
theorem reroute_under_single_failure {G : Multigraph n m} {F_tot : Finset (Fin m)} {R : ℕ}
    (cert : CycleCert G F_tot R)
    (extra : Finset (Fin m)) (hextra : extra.card ≤ 1)
    {a b : Fin n} (hreach : G.Reachable extra Finset.univ a b) :
    G.Reachable (extra ∪ F_tot) Finset.univ a b := by
  -- Step 1: Every `e ∈ F_tot` has its endpoints reachable in `G - (extra ∪ F_tot)`.
  have hbypass : ∀ e ∈ F_tot, G.Reachable (extra ∪ F_tot) Finset.univ (G.u e) (G.v e) := by
    intro e he
    have hmain := (cert.main_valid e he).1
    by_cases hhit : ∃ f ∈ cert.mainWalk e, f ∈ extra
    · obtain ⟨f, hf_mem, hf_ex⟩ := hhit
      -- Since `extra.card ≤ 1` and `f ∈ extra`, we have `extra = {f}`!
      have hex_eq : extra = {f} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => Finset.card_le_one.mp hextra x hx f hf_ex, fun h => h ▸ hf_ex⟩
      obtain ⟨j, hget⟩ := List.mem_iff_get.mp hf_mem
      have hbak := (cert.backup_valid e he j.val j.isLt).1
      rw [hex_eq]
      refine ⟨cert.backupWalk e j.val, ?_⟩
      have heq_set : ({f} : Finset (Fin m)) ∪ F_tot = insert ((cert.mainWalk e).get ⟨j.val, j.isLt⟩) F_tot := by
        rw [hget]; ext x; simp
      rw [heq_set]
      exact hbak
    · push Not at hhit
      refine ⟨cert.mainWalk e, ?_⟩
      rw [Finset.union_comm]
      exact isValidWalk_avoid_extra hmain hhit
  -- Step 2: Induct over any valid walk in `G - extra`, splicing bypasses for every step in `F_tot`.
  rcases hreach with ⟨ws, hw⟩
  induction ws generalizing a with
  | nil =>
      rcases hw with ⟨rfl, _⟩
      exact reachable_refl (Finset.mem_univ a)
  | cons e es ih =>
      rcases hw with ⟨_, hnd, hinc, hrest⟩
      have htail := ih hrest
      have hstep : G.Reachable (extra ∪ F_tot) Finset.univ a (G.otherEnd e a) := by
        by_cases heF : e ∈ F_tot
        · have huv := hbypass e heF
          rcases hinc with rfl | rfl
          · rw [otherEnd_u]; exact huv
          · rw [otherEnd_v]; exact reachable_symm huv
        · refine ⟨[e], Finset.mem_univ a, ?_, hinc, rfl, Finset.mem_univ _⟩
          simp only [Finset.mem_union, not_or]
          exact ⟨hnd, heF⟩
      exact reachable_trans hstep htail

/-- Single certified deletion preserves connectivity and bridgelessness (Section 1.3). -/
theorem single_cert_deletion_bridgeless {G : Multigraph n m}
    (hconn : G.IsConnected) (hnb : G.IsBridgeless)
    {F : Finset (Fin m)} {R : ℕ} (cert : CycleCert G F R) :
    G.IsConnectedDrop F ∧ G.IsBridgelessDrop F := by
  refine ⟨fun a b => ?_, fun f ⟨hf_notF, a, b, _, hnot⟩ => ?_⟩
  · have h := reroute_under_single_failure cert ∅ (by simp) (hconn a b)
    simpa using h
  · have hconn_f : G.Reachable {f} Finset.univ a b := by
      by_contra hnf
      exact hnb f ⟨Finset.notMem_empty f, a, b, hconn a b, by simpa using hnf⟩
    have h := reroute_under_single_failure cert {f} (by simp) hconn_f
    have hset : ({f} : Finset (Fin m)) ∪ F = insert f F := by ext x; simp
    rw [hset] at h
    exact hnot h

/-- Simultaneous certified deletion of any family of cycles with pairwise disjoint
footprints preserves connectivity and bridgelessness (Section 1.4)! -/
theorem simultaneous_cert_deletion_bridgeless {G : Multigraph n m}
    (hconn : G.IsConnected) (hnb : G.IsBridgeless)
    {r R : ℕ} (C_vs : Fin r → Finset (Fin n)) (F : Fin r → Finset (Fin m))
    (certs : ∀ i : Fin r, CycleCert G (F i) R)
    (hF_in_C : ∀ i : Fin r, ∀ e ∈ F i, G.u e ∈ C_vs i ∧ G.v e ∈ C_vs i)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      Disjoint (certFootprint G (C_vs i) (F i) (certs i))
               (certFootprint G (C_vs j) (F j) (certs j))) :
    let F_tot := Finset.univ.biUnion F
    G.IsConnectedDrop F_tot ∧ G.IsBridgelessDrop F_tot := by
  classical
  intro F_tot
  -- Build a combined `CycleCert G F_tot R` from the disjoint-footprint certificates!
  have hex_i : ∀ e, e ∈ F_tot → ∃ i : Fin r, e ∈ F i := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  let owner : Fin m → Option (Fin r) := fun e =>
    if h : e ∈ F_tot then some (hex_i e h).choose else none
  have howner : ∀ e (he : e ∈ F_tot), ∃ i : Fin r, owner e = some i ∧ e ∈ F i := by
    intro e he
    refine ⟨(hex_i e he).choose, ?_, (hex_i e he).choose_spec⟩
    simp [owner, he]
  let combCert : CycleCert G F_tot R :=
    { mainWalk := fun e => match owner e with
        | some i => (certs i).mainWalk e
        | none => []
      backupWalk := fun e j => match owner e with
        | some i => (certs i).backupWalk e j
        | none => []
      main_valid := fun e he => by
        obtain ⟨i, hown, hei⟩ := howner e he
        simp only [hown]
        have ⟨hvalid, hlen⟩ := (certs i).main_valid e hei
        refine ⟨?_, hlen⟩
        have heq : F_tot = F i ∪ (Finset.univ.erase i).biUnion F := by
          ext x; simp only [F_tot, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨j, hj⟩
            by_cases hji : j = i
            · left; exact hji ▸ hj
            · right; exact ⟨j, ⟨hji, trivial⟩, hj⟩
          · rintro (hi | ⟨j, _, hj⟩)
            · exact ⟨i, hi⟩
            · exact ⟨j, hj⟩
        rw [heq]
        refine isValidWalk_avoid_extra hvalid fun f hf hf_other => ?_
        rcases Finset.mem_biUnion.mp hf_other with ⟨j, hjne, hfj⟩
        have hij : i ≠ j := (Finset.mem_erase.mp hjne).1.symm
        exact (disjoint_footprints_avoid_deleted (certs i) (certs j) (hF_in_C j) (hdisj i j hij)
          e hei).1 f hf hfj
      backup_valid := fun e he j hj => by
        obtain ⟨i, hown, hei⟩ := howner e he
        have hj' : j < ((certs i).mainWalk e).length := by simpa [hown] using hj
        have hget_eq : (match owner e with | some i => (certs i).mainWalk e | none => []).get ⟨j, hj⟩ =
            ((certs i).mainWalk e).get ⟨j, hj'⟩ := by simp [hown]
        simp only [hown]
        rw [hget_eq]
        have ⟨hvalid, hlen⟩ := (certs i).backup_valid e hei j hj'
        refine ⟨?_, hlen⟩
        have heq : insert (((certs i).mainWalk e).get ⟨j, hj'⟩) F_tot =
            insert (((certs i).mainWalk e).get ⟨j, hj'⟩) (F i) ∪ (Finset.univ.erase i).biUnion F := by
          ext x; simp only [F_tot, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
            true_and, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨k, hk⟩)
            · left; left; rfl
            · by_cases hki : k = i
              · left; right; exact hki ▸ hk
              · right; exact ⟨k, ⟨hki, trivial⟩, hk⟩
          · rintro ((rfl | hi) | ⟨k, _, hk⟩)
            · left; rfl
            · right; exact ⟨i, hi⟩
            · right; exact ⟨k, hk⟩
        rw [heq]
        refine isValidWalk_avoid_extra hvalid fun f hf hf_other => ?_
        rcases Finset.mem_biUnion.mp hf_other with ⟨k, hkne, hfk⟩
        have hik : i ≠ k := (Finset.mem_erase.mp hkne).1.symm
        exact (disjoint_footprints_avoid_deleted (certs i) (certs k) (hF_in_C k) (hdisj i k hik)
          e hei).2 j hj' f hf hfk }
  exact single_cert_deletion_bridgeless hconn hnb combCert

end CertifiedDeletion

/-! ### Degree-2 Suppression, Odd-Chain Parity, & Exact Matching Lifting (Section 1.3–1.4) -/

section SuppressionAndLifting

variable {n m : ℕ}

/-- A maximal degree-2 chain between surviving cubic vertices: a simple path of edges
`edges` visiting internal degree-2 vertices `internals` (distinct, all in `V_red`)
connecting terminals `startV, endV ∈ V_surv`. -/
structure DegreeTwoChain (G : Multigraph n m) (F_tot : Finset (Fin m))
    (V_surv : Finset (Fin n)) where
  startV : Fin n
  endV : Fin n
  edges : List (Fin m)
  internals : List (Fin n)
  start_surv : startV ∈ V_surv
  end_surv : endV ∈ V_surv
  nonempty : 0 < edges.length
  len_eq : edges.length = internals.length + 1
  internals_nodup : internals.Nodup
  internals_red : ∀ v ∈ internals, v ∉ V_surv
  edges_nodup : edges.Nodup
  edges_surv : ∀ e ∈ edges, e ∉ F_tot
  step_joins : ∀ (i : ℕ) (hi : i < edges.length),
    let a := if h0 : i = 0 then startV else internals.get ⟨i - 1, by omega⟩
    let b := if hlast : i + 1 = edges.length then endV else internals.get ⟨i, by omega⟩
    G.joins (edges.get ⟨i, hi⟩) a b

/-- Key parity lemma (Section 1.3): when the retained half `R_tot` forms a perfect
matching on `V_red = univ \ V_surv` and every vertex of `V_red` has degree 2 in
`G - F_tot`, every degree-2 chain alternates strictly between `E_surv \ R_tot` and
`R_tot` and therefore has ODD edge length (even number of internal vertices)! -/
theorem chain_alternates_and_odd_length {G : Multigraph n m} {F_tot R_tot : Finset (Fin m)}
    {V_surv : Finset (Fin n)}
    (hR_disj : Disjoint R_tot F_tot)
    (hR_pm : G.IsPerfectMatchingOn (Finset.univ \ V_surv) R_tot)
    (hdeg2 : ∀ v, v ∉ V_surv → ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 2)
    (ch : DegreeTwoChain G F_tot V_surv) :
    (∀ (i : ℕ) (hi : i < ch.edges.length), (ch.edges.get ⟨i, hi⟩ ∈ R_tot) ↔ Odd i) ∧
    Odd ch.edges.length ∧ Even ch.internals.length := by
  have halt : ∀ (i : ℕ) (hi : i < ch.edges.length), (ch.edges.get ⟨i, hi⟩ ∈ R_tot) ↔ Odd i := by
    intro i
    induction i with
    | zero =>
        intro hi
        simp only [Nat.not_odd_zero, iff_false]
        intro hmem
        have hj := ch.step_joins 0 hi
        simp only [↓reduceDIte] at hj
        have hstart_inc : G.incVertex (ch.edges.get ⟨0, hi⟩) ch.startV :=
          (joins_iff_inc_other.mp hj).1
        have ⟨hu, hv⟩ := hR_pm.1 _ hmem
        rcases hstart_inc with h | h
        · exact (Finset.mem_sdiff.mp (h ▸ hu)).2 ch.start_surv
        · exact (Finset.mem_sdiff.mp (h ▸ hv)).2 ch.start_surv
    | succ i ih =>
        intro hi
        have hi' : i < ch.edges.length := by omega
        have hprev := ih hi'
        -- The vertex `v = ch.internals[i]` is in `V_red` and incident to both `e_i` and `e_{i+1}` (distinct!).
        have hi_int : i < ch.internals.length := by have := ch.len_eq; omega
        let v := ch.internals.get ⟨i, hi_int⟩
        have hv_red : v ∉ V_surv := ch.internals_red v (List.get_mem _ _)
        have hv_mem : v ∈ Finset.univ \ V_surv := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_red⟩
        let e1 := ch.edges.get ⟨i, hi'⟩
        let e2 := ch.edges.get ⟨i + 1, hi⟩
        have he12_ne : e1 ≠ e2 := fun heq => by
          have hval : i = i + 1 := congrArg Fin.val ((List.nodup_iff_injective_get.mp ch.edges_nodup) heq)
          omega
        have hj1 := ch.step_joins i hi'
        have hnot_last : ¬ (i + 1 = ch.edges.length) := by omega
        simp only [dite_eq_right hnot_last] at hj1
        have he1_inc : G.incVertex e1 v := (joins_iff_inc_other.mp (joins_symm.mp hj1)).1
        have hj2 := ch.step_joins (i + 1) hi
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at hj2
        have he2_inc : G.incVertex e2 v := (joins_iff_inc_other.mp hj2).1
        have he1_surv : e1 ∈ (Finset.univ \ F_tot).filter (fun e => G.incVertex e v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ch.edges_surv e1 (List.get_mem _ _)⟩, he1_inc⟩
        have he2_surv : e2 ∈ (Finset.univ \ F_tot).filter (fun e => G.incVertex e v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ch.edges_surv e2 (List.get_mem _ _)⟩, he2_inc⟩
        have hpair : (Finset.univ \ F_tot).filter (fun e => G.incVertex e v) = {e1, e2} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | h2
            · exact he1_surv
            · rw [Finset.mem_singleton.mp h2]; exact he2_surv
          · rw [Finset.card_pair he12_ne, hdeg2 v hv_red]
        -- Exactly ONE of `{e1, e2}` belongs to `R_tot` (since `R_tot` has degree 1 at `v` and `R_tot ⊆ univ \ F_tot`).
        have hR_deg1 := hR_pm.2 v hv_mem
        obtain ⟨er, her⟩ := Finset.card_eq_one.mp hR_deg1
        have her_mem : er ∈ R_tot.filter (fun e => G.incVertex e v) := by rw [her]; simp
        have her_R : er ∈ R_tot := (Finset.mem_filter.mp her_mem).1
        have her_inc : G.incVertex er v := (Finset.mem_filter.mp her_mem).2
        have her_surv : er ∈ (Finset.univ \ F_tot).filter (fun e => G.incVertex e v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            Finset.disjoint_left.mp hR_disj her_R⟩, her_inc⟩
        rw [hpair] at her_surv
        have he1_iff : e1 ∈ R_tot ↔ e1 = er := by
          constructor
          · intro h1
            have : e1 ∈ R_tot.filter (fun e => G.incVertex e v) := Finset.mem_filter.mpr ⟨h1, he1_inc⟩
            rw [her] at this; exact Finset.mem_singleton.mp this
          · rintro rfl; exact her_R
        have he2_iff : e2 ∈ R_tot ↔ e2 = er := by
          constructor
          · intro h2
            have : e2 ∈ R_tot.filter (fun e => G.incVertex e v) := Finset.mem_filter.mpr ⟨h2, he2_inc⟩
            rw [her] at this; exact Finset.mem_singleton.mp this
          · rintro rfl; exact her_R
        have hxor : e2 ∈ R_tot ↔ e1 ∉ R_tot := by
          rw [he1_iff, he2_iff]
          rcases Finset.mem_insert.mp her_surv with rfl | h2
          · simp [he12_ne.symm]
          · rw [Finset.mem_singleton.mp h2]; simp [he12_ne]
        rw [hxor, hprev]
        exact ⟨fun hn => Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hn; omega),
          fun ho h1 => by rw [Nat.odd_iff] at ho h1; omega⟩
  -- The last edge `e_{t-1}` meets `endV ∈ V_surv`, so `e_{t-1} ∉ R_tot`, hence `t - 1` is even and `t` is odd!
  have hlast_notR : ch.edges.get ⟨ch.edges.length - 1, by have := ch.nonempty; omega⟩ ∉ R_tot := by
    intro hmem
    have hj := ch.step_joins (ch.edges.length - 1) (by have := ch.nonempty; omega)
    have hlast_eq : ch.edges.length - 1 + 1 = ch.edges.length := by have := ch.nonempty; omega
    simp only [dite_eq_left hlast_eq] at hj
    have hend_inc : G.incVertex (ch.edges.get ⟨ch.edges.length - 1, by have := ch.nonempty; omega⟩) ch.endV :=
      (joins_iff_inc_other.mp (joins_symm.mp hj)).1
    have ⟨hu, hv⟩ := hR_pm.1 _ hmem
    rcases hend_inc with h | h
    · exact (Finset.mem_sdiff.mp (h ▸ hu)).2 ch.end_surv
    · exact (Finset.mem_sdiff.mp (h ▸ hv)).2 ch.end_surv
  have hnot_odd : ¬ Odd (ch.edges.length - 1) := by
    rw [← halt (ch.edges.length - 1) (by have := ch.nonempty; omega)]
    exact hlast_notR
  have hodd_len : Odd ch.edges.length := by
    rw [Nat.not_odd_iff_even] at hnot_odd
    rcases hnot_odd with ⟨k, hk⟩
    exact ⟨k, by have := ch.nonempty; omega⟩
  have heven_int : Even ch.internals.length := by
    rcases hodd_len with ⟨k, hk⟩
    exact ⟨k, by have := ch.len_eq; omega⟩
  exact ⟨halt, hodd_len, heven_int⟩

/-- No degree-2 chain can form a loop (`startV = endV`) when `G - F_tot` is bridgeless
and surviving vertices have degree 3! (Section 1.3: a loop at a surviving cubic vertex
would force its third edge to be a bridge.) -/
theorem chain_no_loop_of_bridgeless {G : Multigraph n m} {F_tot : Finset (Fin m)}
    {V_surv : Finset (Fin n)}
    (hconn : G.IsConnectedDrop F_tot) (hnb : G.IsBridgelessDrop F_tot)
    (hdeg3 : ∀ v ∈ V_surv, ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 3)
    (hdeg2 : ∀ v, v ∉ V_surv → ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 2)
    (ch : DegreeTwoChain G F_tot V_surv) :
    ch.startV ≠ ch.endV := by
  intro heq
  -- Consider the vertex set `S = insert ch.startV ch.internals.toFinset`.
  let S : Finset (Fin n) := insert ch.startV ch.internals.toFinset
  have hSne : S.Nonempty := ⟨ch.startV, Finset.mem_insert_self _ _⟩
  -- Every edge of `ch.edges` has both endpoints in `S` (since `endV = startV`).
  have hchain_in_S : ∀ e ∈ ch.edges, G.u e ∈ S ∧ G.v e ∈ S := by
    intro e he
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp he
    have hj := ch.step_joins idx.val idx.isLt
    have haS : (if h0 : idx.val = 0 then ch.startV else ch.internals.get ⟨idx.val - 1, by have := ch.len_eq; omega⟩) ∈ S := by
      split_ifs with h0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.get_mem _ _))
    have hbS : (if hlast : idx.val + 1 = ch.edges.length then ch.endV else ch.internals.get ⟨idx.val, by have := ch.len_eq; omega⟩) ∈ S := by
      split_ifs with hlast
      · rw [← heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.get_mem _ _))
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ haS, h2 ▸ hbS⟩
    · exact ⟨h1 ▸ hbS, h2 ▸ haS⟩
  -- Since `ch.edges` is nonempty and `ch.edges.length ≥ 2` (since `ch.edges[0]` is loopless so `startV ≠ endV` if length 1!).
  have hlen_ge2 : 2 ≤ ch.edges.length := by
    by_contra hlt
    have hlen1 : ch.edges.length = 1 := by have := ch.nonempty; omega
    have hj := ch.step_joins 0 (by omega)
    simp only [↓reduceDIte, hlen1] at hj
    rw [← heq] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless _ (h1.trans h2.symm)
    · exact G.loopless _ (h1.trans h2.symm)
  -- At every internal vertex `v ∈ ch.internals`, BOTH its surviving edges belong to `ch.edges`,
  -- hence lie inside `S` (zero cut edges of `G - F_tot` leave `S` from any internal vertex!).
  have hno_out_int : ∀ v ∈ ch.internals, ∀ e ∈ Finset.univ \ F_tot, G.incVertex e v → e ∈ ch.edges := by
    intro v hv e he_surv hinc
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hv
    have hi1 : idx.val < ch.edges.length := by have := ch.len_eq; omega
    have hi2 : idx.val + 1 < ch.edges.length := by have := ch.len_eq; omega
    let e1 := ch.edges.get ⟨idx.val, hi1⟩
    let e2 := ch.edges.get ⟨idx.val + 1, hi2⟩
    have hne : e1 ≠ e2 := fun h => by
      have hval : idx.val = idx.val + 1 := congrArg Fin.val ((List.nodup_iff_injective_get.mp ch.edges_nodup) h)
      omega
    have hj1 := ch.step_joins idx.val hi1
    have hnl : ¬ (idx.val + 1 = ch.edges.length) := by omega
    simp only [dite_eq_right hnl] at hj1
    have hinc1 : G.incVertex e1 (ch.internals.get idx) := (joins_iff_inc_other.mp (joins_symm.mp hj1)).1
    have hj2 := ch.step_joins (idx.val + 1) hi2
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hj2
    have hinc2 : G.incVertex e2 (ch.internals.get idx) := (joins_iff_inc_other.mp hj2).1
    have hpair : (Finset.univ \ F_tot).filter (fun f => G.incVertex f (ch.internals.get idx)) = {e1, e2} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ch.edges_surv _ (List.get_mem _ _)⟩, hinc1⟩
        · rw [Finset.mem_singleton.mp hf2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ch.edges_surv _ (List.get_mem _ _)⟩, hinc2⟩
      · rw [Finset.card_pair hne, hdeg2 _ (ch.internals_red _ (List.get_mem _ _))]
    have hmem : e ∈ ({e1, e2} : Finset (Fin m)) := by
      rw [← hpair]; exact Finset.mem_filter.mpr ⟨he_surv, hinc⟩
    rcases Finset.mem_insert.mp hmem with rfl | h2
    · exact List.get_mem _ _
    · rw [Finset.mem_singleton.mp h2]; exact List.get_mem _ _
  -- At `ch.startV`, BOTH `e_first = ch.edges[0]` and `e_last = ch.edges[last]` are distinct surviving edges in `S`,
  -- leaving AT MOST ONE surviving edge at `ch.startV` outside `ch.edges`!
  let e_first := ch.edges.get ⟨0, ch.nonempty⟩
  let e_last := ch.edges.get ⟨ch.edges.length - 1, by omega⟩
  have hfl_ne : e_first ≠ e_last := fun h => by
    have hval : 0 = ch.edges.length - 1 := congrArg Fin.val ((List.nodup_iff_injective_get.mp ch.edges_nodup) h)
    omega
  have hinc_first : G.incVertex e_first ch.startV := by
    have hj := ch.step_joins 0 ch.nonempty; simp only [↓reduceDIte] at hj
    exact (joins_iff_inc_other.mp hj).1
  have hinc_last : G.incVertex e_last ch.startV := by
    have hj := ch.step_joins (ch.edges.length - 1) (by omega)
    have hl : ch.edges.length - 1 + 1 = ch.edges.length := by omega
    simp only [dite_eq_left hl, ← heq] at hj
    exact (joins_iff_inc_other.mp (joins_symm.mp hj)).1
  -- Therefore `ch.startV` has a unique 3rd surviving edge `e_third`, which MUST leave `S`
  -- (since every internal vertex of `S` has both surviving edges in `ch.edges`!).
  let inc3 := (Finset.univ \ F_tot).filter (fun e => G.incVertex e ch.startV)
  have hsub_fl : ({e_first, e_last} : Finset (Fin m)) ⊆ inc3 := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ch.edges_surv _ (List.get_mem _ _)⟩, hinc_first⟩
    · rw [Finset.mem_singleton.mp h2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ch.edges_surv _ (List.get_mem _ _)⟩, hinc_last⟩
  have hrem_card : (inc3 \ {e_first, e_last}).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub_fl
    rw [Finset.card_pair hfl_ne, hdeg3 ch.startV ch.start_surv] at h1
    omega
  obtain ⟨e_third, he3_eq⟩ := Finset.card_eq_one.mp hrem_card
  have he3_mem : e_third ∈ inc3 \ {e_first, e_last} := by rw [he3_eq]; simp
  have he3_surv : e_third ∉ F_tot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he3_mem).1).1).2
  have he3_inc : G.incVertex e_third ch.startV := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he3_mem).1).2
  have he3_not_fl : e_third ≠ e_first ∧ e_third ≠ e_last := by
    have h := (Finset.mem_sdiff.mp he3_mem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h
  -- The other endpoint `w = G.otherEnd e_third ch.startV` cannot be in `S`!
  have hw_not_S : G.otherEnd e_third ch.startV ∉ S := by
    intro hwS
    rcases Finset.mem_insert.mp hwS with hw_st | hw_int
    · exact otherEnd_ne he3_inc hw_st
    · have he3_in_ch : e_third ∈ ch.edges :=
        hno_out_int _ (List.mem_toFinset.mp hw_int) e_third
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he3_surv⟩) (incVertex_otherEnd he3_inc)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp he3_in_ch
      have hj := ch.step_joins idx.val idx.isLt
      rw [hidx] at hj
      -- `e_third` is incident to `ch.startV`, which is NOT in `ch.internals`, forcing `idx = 0` or `idx = last`!
      have hst_not_int : ch.startV ∉ ch.internals := fun hm =>
        ch.internals_red ch.startV hm ch.start_surv
      have hidx_cases : idx.val = 0 ∨ idx.val + 1 = ch.edges.length := by
        by_contra hneither
        push Not at hneither
        simp only [dite_eq_right hneither.1, dite_eq_right hneither.2] at hj
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he3_inc with h | h
        · exact hst_not_int ((h1.symm.trans h) ▸ List.get_mem _ _)
        · exact hst_not_int ((h2.symm.trans h) ▸ List.get_mem _ _)
        · exact hst_not_int ((h1.symm.trans h) ▸ List.get_mem _ _)
        · exact hst_not_int ((h2.symm.trans h) ▸ List.get_mem _ _)
      rcases hidx_cases with h0 | hlast
      · exact he3_not_fl.1 (by rw [← hidx]; congr 1; exact Fin.ext h0)
      · exact he3_not_fl.2 (by rw [← hidx]; congr 1; exact Fin.ext (by dsimp only; omega))
  -- Therefore `S ≠ univ` AND `δ(S) \ F_tot = {e_third}`, making `e_third` a bridge of `G - F_tot`!
  have hSnu : S ≠ Finset.univ := fun h => hw_not_S (h ▸ Finset.mem_univ _)
  have hbd_eq : G.bd S \ F_tot = {e_third} := by
    ext e
    simp only [Finset.mem_sdiff, Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hcross, hnd⟩
      -- The endpoint of `e` in `S` cannot be in `ch.internals` (otherwise `e ∈ ch.edges` so both endpoints in `S`).
      have he_inc_st : G.incVertex e ch.startV := by
        rcases hcross with ⟨huS, hv_nS⟩ | ⟨hvS, hu_nS⟩
        · rcases Finset.mem_insert.mp huS with h | hu_int
          · exact h ▸ incVertex_u G e
          · exfalso
            have hin := hno_out_int _ (List.mem_toFinset.mp hu_int) e
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnd⟩) (incVertex_u G e)
            exact hv_nS (hchain_in_S e hin).2
        · rcases Finset.mem_insert.mp hvS with h | hv_int
          · exact h ▸ incVertex_v G e
          · exfalso
            have hin := hno_out_int _ (List.mem_toFinset.mp hv_int) e
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnd⟩) (incVertex_v G e)
            exact hu_nS (hchain_in_S e hin).1
      -- And `e` cannot be `e_first` or `e_last` (both have both endpoints in `S`).
      have he_not_fl : e ∉ ({e_first, e_last} : Finset (Fin m)) := by
        intro hmem
        have hin : e ∈ ch.edges := by
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact List.get_mem _ _
          · rw [Finset.mem_singleton.mp h2]; exact List.get_mem _ _
        have ⟨huS, hvS⟩ := hchain_in_S e hin
        rcases hcross with ⟨_, hnv⟩ | ⟨_, hnu⟩
        · exact hnv hvS
        · exact hnu huS
      have : e ∈ inc3 \ {e_first, e_last} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnd⟩, he_inc_st⟩, he_not_fl⟩
      rw [he3_eq] at this
      exact Finset.mem_singleton.mp this
    · rintro rfl
      refine ⟨?_, he3_surv⟩
      rcases he3_inc with h | h
      · left; exact ⟨h ▸ Finset.mem_insert_self _ _, by simpa [← h, otherEnd_u] using hw_not_S⟩
      · right; exact ⟨h ▸ Finset.mem_insert_self _ _, by simpa [← h, otherEnd_v] using hw_not_S⟩
  -- Deleting `e_third` leaves `δ(S) \ insert e_third F_tot = ∅`, contradicting `hnb`.
  have hnotconn : ¬ G.IsConnectedDrop (insert e_third F_tot) := by
    rw [isConnectedDrop_iff_cut]
    push Not
    refine ⟨S, hSne, hSnu, ?_⟩
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.notMem_empty, iff_false]
    rintro ⟨hbd, hne, hnd⟩
    have : e ∈ G.bd S \ F_tot := Finset.mem_sdiff.mpr ⟨hbd, hnd⟩
    rw [hbd_eq] at this
    exact hne (Finset.mem_singleton.mp this)
  simp only [Multigraph.IsConnectedDrop, not_forall] at hnotconn
  obtain ⟨a, b, hnot⟩ := hnotconn
  exact hnb e_third ⟨he3_surv, a, b, hconn a b, hnot⟩

/-- Lifting a matching along a single odd-length chain `P = [e_0, ..., e_{2k}]`:
take even indices if `used = true`, odd indices if `used = false`. -/
def liftChainEdges {m : ℕ} (edges : List (Fin m)) (used : Bool) : Finset (Fin m) :=
  (edges.zipIdx.filter (fun p => (p.2 % 2 == 0) == used)).map Prod.fst |>.toFinset

/-- Exact vertex coverage of `liftChainEdges` on any odd-length chain `ch`:
- Every internal vertex of `ch` has degree EXACTLY `1` in `liftChainEdges ch.edges used`.
- `startV` and `endV` each have degree `1` if `used = true`, and `0` if `used = false`! -/
theorem liftChainEdges_coverage {G : Multigraph n m} {F_tot : Finset (Fin m)}
    {V_surv : Finset (Fin n)} (ch : DegreeTwoChain G F_tot V_surv)
    (hodd : Odd ch.edges.length) (hne : ch.startV ≠ ch.endV) (used : Bool) :
    (∀ e ∈ liftChainEdges ch.edges used, e ∈ ch.edges) ∧
    (∀ v ∈ ch.internals,
      ((liftChainEdges ch.edges used).filter (fun e => G.incVertex e v)).card = 1) ∧
    ((liftChainEdges ch.edges used).filter (fun e => G.incVertex e ch.startV)).card =
      (if used then 1 else 0) ∧
    ((liftChainEdges ch.edges used).filter (fun e => G.incVertex e ch.endV)).card =
      (if used then 1 else 0) ∧
    (∀ v, v ∉ ch.internals → v ≠ ch.startV → v ≠ ch.endV →
      ((liftChainEdges ch.edges used).filter (fun e => G.incVertex e v)).card = 0) := by
  have hmem_lift : ∀ e, e ∈ liftChainEdges ch.edges used ↔
      ∃ (i : ℕ) (hi : i < ch.edges.length), ch.edges.get ⟨i, hi⟩ = e ∧ ((i % 2 == 0) == used) = true := by
    intro e
    simp only [liftChainEdges, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨e', i⟩, ⟨he', hpar⟩, rfl⟩
      have hi' : i < ch.edges.length := by
        by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he'
      refine ⟨i, hi', ?_, hpar⟩
      have hget : ch.edges[i]? = some (ch.edges.get ⟨i, hi'⟩) := List.getElem?_eq_getElem hi'
      rw [hget] at he'
      exact Option.some.inj he'
    · rintro ⟨i, hi, rfl, hpar⟩
      refine ⟨(ch.edges.get ⟨i, hi⟩, i), ⟨?_, hpar⟩, rfl⟩
      exact List.getElem?_eq_getElem hi
  have hsub : ∀ e ∈ liftChainEdges ch.edges used, e ∈ ch.edges := fun e he => by
    obtain ⟨i, hi, rfl, _⟩ := (hmem_lift e).mp he
    exact List.get_mem _ _
  -- Helper: characterize which indices `i` of `ch.edges` are incident to a vertex `x`.
  have hinc_idx : ∀ (i : ℕ) (hi : i < ch.edges.length) (x : Fin n),
      G.incVertex (ch.edges.get ⟨i, hi⟩) x ↔
      (x = if h0 : i = 0 then ch.startV else ch.internals.get ⟨i - 1, by have := ch.len_eq; omega⟩) ∨
      (x = if hlast : i + 1 = ch.edges.length then ch.endV else ch.internals.get ⟨i, by have := ch.len_eq; omega⟩) := by
    intro i hi x
    have hj := ch.step_joins i hi
    rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [Multigraph.incVertex, hu, hv, eq_comm]
    · simp only [Multigraph.incVertex, hu, hv, eq_comm]; exact or_comm
  have hst_not_int : ch.startV ∉ ch.internals := fun hm => ch.internals_red _ hm ch.start_surv
  have hend_not_int : ch.endV ∉ ch.internals := fun hm => ch.internals_red _ hm ch.end_surv
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · -- Internal vertex `v = ch.internals[k]` is incident to strictly indices `k` and `k + 1` (opposite parity!).
    intro v hv
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hv
    have hk1 : k.val < ch.edges.length := by have := ch.len_eq; omega
    have hk2 : k.val + 1 < ch.edges.length := by have := ch.len_eq; omega
    let pickIdx : Fin ch.edges.length :=
      if ((k.val % 2 == 0) == used) then ⟨k.val, hk1⟩ else ⟨k.val + 1, hk2⟩
    have hfilt : (liftChainEdges ch.edges used).filter (fun e => G.incVertex e (ch.internals.get k)) =
        {ch.edges.get pickIdx} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, hmem_lift]
      constructor
      · rintro ⟨⟨i, hi, rfl, hpar⟩, hinc⟩
        have hor := (hinc_idx i hi _).mp hinc
        have hi_eq : i = k.val ∨ i = k.val + 1 := by
          rcases hor with h1 | h2
          · by_cases h0 : i = 0
            · simp only [dite_eq_left h0] at h1; exact absurd (h1 ▸ List.get_mem _ _) hst_not_int
            · simp only [dite_eq_right h0] at h1
              have hval : k.val = i - 1 := congrArg Fin.val ((List.nodup_iff_injective_get.mp ch.internals_nodup) h1)
              right; omega
          · by_cases hlast : i + 1 = ch.edges.length
            · simp only [dite_eq_left hlast] at h2; exact absurd (h2 ▸ List.get_mem _ _) hend_not_int
            · simp only [dite_eq_right hlast] at h2
              have hval : k.val = i := congrArg Fin.val ((List.nodup_iff_injective_get.mp ch.internals_nodup) h2)
              left; omega
        dsimp only [pickIdx]
        rcases hi_eq with rfl | rfl
        · simp [hpar]
        · have hnotk : ¬ (((k.val % 2 == 0) == used) = true) := by
            cases used <;> simp at hpar ⊢ <;> omega
          simp [hnotk]
      · rintro rfl
        dsimp only [pickIdx]
        split_ifs with hpar
        · refine ⟨⟨k.val, hk1, rfl, hpar⟩, (hinc_idx k.val hk1 _).mpr (Or.inr ?_)⟩
          have hnl : ¬ (k.val + 1 = ch.edges.length) := by omega
          simp [dite_eq_right hnl]
        · have hpar2 : (((k.val + 1) % 2 == 0) == used) = true := by
            cases used <;> simp at hpar ⊢ <;> omega
          refine ⟨⟨k.val + 1, hk2, rfl, hpar2⟩, (hinc_idx (k.val + 1) hk2 _).mpr (Or.inl ?_)⟩
          simp
    rw [hfilt, Finset.card_singleton]
  · -- `startV` is incident ONLY to index `0` (`0 % 2 = 0`).
    cases used
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hinc
      obtain ⟨i, hi, rfl, hpar⟩ := (hmem_lift e).mp he
      have hor := (hinc_idx i hi _).mp hinc
      rcases hor with h1 | h2
      · by_cases h0 : i = 0
        · subst h0; simp at hpar
        · simp only [dite_eq_right h0] at h1; exact hst_not_int (h1 ▸ List.get_mem _ _)
      · by_cases hlast : i + 1 = ch.edges.length
        · simp only [dite_eq_left hlast] at h2; exact hne h2
        · simp only [dite_eq_right hlast] at h2; exact hst_not_int (h2 ▸ List.get_mem _ _)
    · have hfilt : (liftChainEdges ch.edges true).filter (fun e => G.incVertex e ch.startV) =
          {ch.edges.get ⟨0, ch.nonempty⟩} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton, hmem_lift]
        constructor
        · rintro ⟨⟨i, hi, rfl, _⟩, hinc⟩
          have hor := (hinc_idx i hi _).mp hinc
          rcases hor with h1 | h2
          · by_cases h0 : i = 0
            · congr 1; exact Fin.ext h0
            · simp only [dite_eq_right h0] at h1; exact absurd (h1 ▸ List.get_mem _ _) hst_not_int
          · by_cases hlast : i + 1 = ch.edges.length
            · simp only [dite_eq_left hlast] at h2; exact absurd h2 hne
            · simp only [dite_eq_right hlast] at h2; exact absurd (h2 ▸ List.get_mem _ _) hst_not_int
        · rintro rfl
          exact ⟨⟨0, ch.nonempty, rfl, by simp⟩, (hinc_idx 0 ch.nonempty _).mpr (Or.inl (by simp))⟩
      rw [hfilt, Finset.card_singleton]; rfl
  · -- `endV` is incident ONLY to index `ch.edges.length - 1` (which is EVEN because `ch.edges.length` is odd!).
    have hlast_even : (ch.edges.length - 1) % 2 = 0 := by
      rcases hodd with ⟨k, hk⟩; omega
    cases used
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hinc
      obtain ⟨i, hi, rfl, hpar⟩ := (hmem_lift e).mp he
      have hor := (hinc_idx i hi _).mp hinc
      rcases hor with h1 | h2
      · by_cases h0 : i = 0
        · simp only [dite_eq_left h0] at h1; exact hne h1.symm
        · simp only [dite_eq_right h0] at h1; exact hend_not_int (h1 ▸ List.get_mem _ _)
      · by_cases hlast : i + 1 = ch.edges.length
        · have hi_eq : i = ch.edges.length - 1 := by omega
          rw [hi_eq, hlast_even] at hpar; simp at hpar
        · simp only [dite_eq_right hlast] at h2; exact hend_not_int (h2 ▸ List.get_mem _ _)
    · have hfilt : (liftChainEdges ch.edges true).filter (fun e => G.incVertex e ch.endV) =
          {ch.edges.get ⟨ch.edges.length - 1, by have := ch.nonempty; omega⟩} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton, hmem_lift]
        constructor
        · rintro ⟨⟨i, hi, rfl, _⟩, hinc⟩
          have hor := (hinc_idx i hi _).mp hinc
          rcases hor with h1 | h2
          · by_cases h0 : i = 0
            · simp only [dite_eq_left h0] at h1; exact absurd h1.symm hne
            · simp only [dite_eq_right h0] at h1; exact absurd (h1 ▸ List.get_mem _ _) hend_not_int
          · by_cases hlast : i + 1 = ch.edges.length
            · congr 1; apply Fin.ext; dsimp only; omega
            · simp only [dite_eq_right hlast] at h2; exact absurd (h2 ▸ List.get_mem _ _) hend_not_int
        · rintro rfl
          refine ⟨⟨ch.edges.length - 1, by have := ch.nonempty; omega, rfl, by simp [hlast_even]⟩,
            (hinc_idx (ch.edges.length - 1) _ _).mpr (Or.inr ?_)⟩
          have hl : ch.edges.length - 1 + 1 = ch.edges.length := by have := ch.nonempty; omega
          simp [dite_eq_left hl]
      rw [hfilt, Finset.card_singleton]; rfl
  · -- Any other vertex `v` has degree `0` in `liftChainEdges`.
    intro v hv_nint hv_nst hv_nend
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc
    obtain ⟨i, hi, rfl, _⟩ := (hmem_lift e).mp he
    rcases (hinc_idx i hi v).mp hinc with h1 | h2
    · by_cases h0 : i = 0
      · simp only [dite_eq_left h0] at h1; exact hv_nst h1
      · simp only [dite_eq_right h0] at h1; exact hv_nint (h1 ▸ List.get_mem _ _)
    · by_cases hlast : i + 1 = ch.edges.length
      · simp only [dite_eq_left hlast] at h2; exact hv_nend h2
      · simp only [dite_eq_right hlast] at h2; exact hv_nint (h2 ▸ List.get_mem _ _)

/-- End-to-end degree-2 suppression & matching lifting theorem (Section 1.3–1.4):
Given a suppressed multigraph `H` on surviving vertices `V_surv` (`vMap : Fin n' ≃ {v // v ∈ V_surv}`)
whose edges `j : Fin m'` correspond to pairwise edge-disjoint and internally vertex-disjoint
odd-length chains `chains j` covering `V_red \ V_cyc` (with `R_cyc` matching the all-degree-2
cycle components `V_cyc`), every perfect matching `M_H` of `H` lifts to a perfect matching
`M_G` of `G` avoiding `F_tot`, and preserves any length-1 protected edge `e_prot`! -/
theorem suppression_matching_lift {n m n' m' : ℕ}
    (G : Multigraph n m) (H : Multigraph n' m')
    (F_tot : Finset (Fin m)) (V_surv V_cyc : Finset (Fin n)) (R_cyc : Finset (Fin m))
    (vMap : Fin n' ≃ {v : Fin n // v ∈ V_surv})
    (chains : Fin m' → DegreeTwoChain G F_tot V_surv)
    (hchain_ends : ∀ j : Fin m',
      (chains j).startV = (vMap (H.u j)).val ∧ (chains j).endV = (vMap (H.v j)).val)
    (hchain_odd : ∀ j : Fin m', Odd (chains j).edges.length)
    (hchain_edisj : ∀ j₁ j₂ : Fin m', j₁ ≠ j₂ →
      Disjoint (chains j₁).edges.toFinset (chains j₂).edges.toFinset)
    (hchain_int_disj : ∀ j₁ j₂ : Fin m', j₁ ≠ j₂ →
      Disjoint (chains j₁).internals.toFinset (chains j₂).internals.toFinset)
    (hcyc_disj_surv : Disjoint V_cyc V_surv)
    (hcyc_disj_int : ∀ j : Fin m', Disjoint V_cyc (chains j).internals.toFinset)
    (hcover_red : ∀ v : Fin n, v ∉ V_surv → v ∈ V_cyc ∨ ∃ j : Fin m', v ∈ (chains j).internals)
    (hRcyc_pm : G.IsPerfectMatchingOn V_cyc R_cyc)
    (hRcyc_surv : Disjoint R_cyc F_tot)
    (hRcyc_edisj : ∀ j : Fin m', Disjoint R_cyc (chains j).edges.toFinset)
    (M_H : Finset (Fin m')) (hMH : H.IsPerfectMatching M_H) :
    let M_G := R_cyc ∪ Finset.univ.biUnion fun j : Fin m' =>
      liftChainEdges (chains j).edges (decide (j ∈ M_H))
    G.IsPerfectMatching M_G ∧ Disjoint M_G F_tot ∧
    ∀ (j_prot : Fin m') (e_prot : Fin m), (chains j_prot).edges = [e_prot] →
      (e_prot ∈ M_G ↔ j_prot ∈ M_H) := by
  intro M_G
  have hchain_ne : ∀ j : Fin m', (chains j).startV ≠ (chains j).endV := fun j heq => by
    have ⟨h1, h2⟩ := hchain_ends j
    rw [h1, h2] at heq
    exact H.loopless j (vMap.injective (Subtype.ext heq))
  -- Disjointness of lifted edge blocks across chains and `R_cyc`.
  have hlift_sub : ∀ j, liftChainEdges (chains j).edges (decide (j ∈ M_H)) ⊆ (chains j).edges.toFinset :=
    fun j e he => List.mem_toFinset.mpr ((liftChainEdges_coverage (chains j) (hchain_odd j) (hchain_ne j) _).1 e he)
  have hblocks_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m')) : Set (Fin m'))
      (fun j => liftChainEdges (chains j).edges (decide (j ∈ M_H))) := by
    intro j₁ _ j₂ _ hne
    exact (hchain_edisj j₁ j₂ hne).mono (hlift_sub j₁) (hlift_sub j₂)
  have hR_blocks_disj : Disjoint R_cyc
      (Finset.univ.biUnion fun j : Fin m' => liftChainEdges (chains j).edges (decide (j ∈ M_H))) := by
    rw [Finset.disjoint_biUnion_right]
    intro j _
    exact (hRcyc_edisj j).mono_right (hlift_sub j)
  -- Helper: degree in `M_G` splits as degree in `R_cyc` plus sum of degrees over `j : Fin m'`.
  have hdeg_split : ∀ x : Fin n,
      (M_G.filter (fun e => G.incVertex e x)).card =
        (R_cyc.filter (fun e => G.incVertex e x)).card +
        ∑ j : Fin m', ((liftChainEdges (chains j).edges (decide (j ∈ M_H))).filter
          (fun e => G.incVertex e x)).card := by
    intro x
    dsimp only [M_G]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hR_blocks_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    exact (hblocks_disj (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hRcyc_zero_outside : ∀ x, x ∉ V_cyc → (R_cyc.filter (fun e => G.incVertex e x)).card = 0 := by
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc
    have ⟨hu, hv⟩ := hRcyc_pm.1 e he
    rcases hinc with rfl | rfl
    · exact hx hu
    · exact hx hv
  refine ⟨fun x => ?_, ?_, ?_⟩
  · -- Prove `(M_G.filter (G.incVertex · x)).card = 1` for every `x : Fin n`.
    rw [hdeg_split x]
    by_cases hxS : x ∈ V_surv
    · have hx_ncyc : x ∉ V_cyc := Finset.disjoint_right.mp hcyc_disj_surv hxS
      rw [hRcyc_zero_outside x hx_ncyc, zero_add]
      let x' := vMap.symm ⟨x, hxS⟩
      have hx'_val : (vMap x').val = x := by simp [x']
      have hterm : ∀ j : Fin m',
          ((liftChainEdges (chains j).edges (decide (j ∈ M_H))).filter (fun e => G.incVertex e x)).card =
            if j ∈ M_H ∧ H.incVertex j x' then 1 else 0 := by
        intro j
        have hcov := liftChainEdges_coverage (chains j) (hchain_odd j) (hchain_ne j) (decide (j ∈ M_H))
        have hx_nint : x ∉ (chains j).internals := fun hm => (chains j).internals_red x hm hxS
        have ⟨hs, he⟩ := hchain_ends j
        by_cases hxu : x = (chains j).startV
        · rw [hxu, hcov.2.2.1]
          have hjx' : H.incVertex j x' := Or.inl (vMap.injective (Subtype.ext (hs.symm.trans (hxu.symm.trans hx'_val.symm))))
          by_cases hjM : j ∈ M_H <;> simp [hjM, hjx']
        · by_cases hxv : x = (chains j).endV
          · rw [hxv, hcov.2.2.2.1]
            have hjx' : H.incVertex j x' := Or.inr (vMap.injective (Subtype.ext (he.symm.trans (hxv.symm.trans hx'_val.symm))))
            by_cases hjM : j ∈ M_H <;> simp [hjM, hjx']
          · rw [hcov.2.2.2.2 x hx_nint hxu hxv]
            have hnot_inc : ¬ H.incVertex j x' := by
              rintro (h1 | h1)
              · exact hxu (hx'_val.symm.trans ((congrArg (fun z => (vMap z).val) h1).symm.trans hs.symm))
              · exact hxv (hx'_val.symm.trans ((congrArg (fun z => (vMap z).val) h1).symm.trans he.symm))
            simp [hnot_inc]
      calc ∑ j : Fin m', ((liftChainEdges (chains j).edges (decide (j ∈ M_H))).filter
              (fun e => G.incVertex e x)).card
          = ∑ j : Fin m', if j ∈ M_H ∧ H.incVertex j x' then 1 else 0 :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = ∑ j ∈ M_H, (if H.incVertex j x' then 1 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ M_H)
              (f := fun j => if j ∈ M_H ∧ H.incVertex j x' then 1 else 0)]
            · exact Finset.sum_congr rfl fun j hj => by simp [hj]
            · intro j _ hjM; simp [hjM]
        _ = (M_H.filter (fun j => H.incVertex j x')).card := (Finset.card_filter _ _).symm
        _ = 1 := hMH x'
    · rcases hcover_red x hxS with hxC | ⟨j₀, hxj₀⟩
      · rw [hRcyc_pm.2 x hxC]
        have hsum0 : ∑ j : Fin m', ((liftChainEdges (chains j).edges (decide (j ∈ M_H))).filter
            (fun e => G.incVertex e x)).card = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hcov := liftChainEdges_coverage (chains j) (hchain_odd j) (hchain_ne j) (decide (j ∈ M_H))
          have h1 : x ∉ (chains j).internals := fun hm =>
            Finset.disjoint_left.mp (hcyc_disj_int j) hxC (List.mem_toFinset.mpr hm)
          have h2 : x ≠ (chains j).startV := fun h => hxS (h ▸ (chains j).start_surv)
          have h3 : x ≠ (chains j).endV := fun h => hxS (h ▸ (chains j).end_surv)
          exact hcov.2.2.2.2 x h1 h2 h3
        omega
      · have hx_ncyc : x ∉ V_cyc := fun hm =>
          Finset.disjoint_left.mp (hcyc_disj_int j₀) hm (List.mem_toFinset.mpr hxj₀)
        rw [hRcyc_zero_outside x hx_ncyc, zero_add]
        rw [Finset.sum_eq_single j₀]
        · exact (liftChainEdges_coverage (chains j₀) (hchain_odd j₀) (hchain_ne j₀) (decide (j₀ ∈ M_H))).2.1 x hxj₀
        · intro j _ hne
          have hcov := liftChainEdges_coverage (chains j) (hchain_odd j) (hchain_ne j) (decide (j ∈ M_H))
          have h1 : x ∉ (chains j).internals := fun hm =>
            Finset.disjoint_left.mp (hchain_int_disj j j₀ hne)
              (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hxj₀)
          have h2 : x ≠ (chains j).startV := fun h => hxS (h ▸ (chains j).start_surv)
          have h3 : x ≠ (chains j).endV := fun h => hxS (h ▸ (chains j).end_surv)
          exact hcov.2.2.2.2 x h1 h2 h3
        · intro h; exact absurd (Finset.mem_univ j₀) h
  · -- `Disjoint M_G F_tot`.
    rw [Finset.disjoint_union_left]
    refine ⟨hRcyc_surv, ?_⟩
    rw [Finset.disjoint_biUnion_left]
    intro j _
    rw [Finset.disjoint_left]
    intro e he
    exact (chains j).edges_surv e ((liftChainEdges_coverage (chains j) (hchain_odd j) (hchain_ne j) _).1 e he)
  · -- Protected length-1 chain `[e_prot]` is in `M_G` iff `j_prot ∈ M_H`.
    intro j_prot e_prot hlen1
    have he_in_ch : e_prot ∈ (chains j_prot).edges.toFinset := by rw [hlen1]; simp
    constructor
    · intro heM
      rcases Finset.mem_union.mp heM with heR | heB
      · exact absurd he_in_ch (Finset.disjoint_left.mp (hRcyc_edisj j_prot) heR)
      · rcases Finset.mem_biUnion.mp heB with ⟨j, _, hej⟩
        have hjj : j = j_prot := by
          by_contra hne
          exact Finset.disjoint_left.mp (hchain_edisj j j_prot hne) (hlift_sub j hej) he_in_ch
        subst hjj
        rw [hlen1] at hej
        by_cases hm : j ∈ M_H
        · exact hm
        · simp [hm, liftChainEdges] at hej
    · intro hjM
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j_prot, Finset.mem_univ _, ?_⟩)
      rw [hlen1]
      simp [hjM, liftChainEdges]

end SuppressionAndLifting

/-! ### Concrete Petersen Graph 8-Cycle Counterexample (Introduction, lines 151–161) -/

section PetersenCounterexample

/-- Concrete 10-vertex, 15-edge Petersen graph numbered as in the Introduction:
outer pentagon `0-1-2-3-4-0` (edges 0..4), spokes `i-(i+5)` (edges 5..9),
inner pentagon step 2 `5-7-9-6-8-5` (edges 10..14). -/
def petersenEdges : Fin 15 → Fin 10 × Fin 10
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 3)
  | ⟨3, _⟩ => (3, 4)
  | ⟨4, _⟩ => (4, 0)
  | ⟨5, _⟩ => (0, 5)
  | ⟨6, _⟩ => (1, 6)
  | ⟨7, _⟩ => (2, 7)
  | ⟨8, _⟩ => (3, 8)
  | ⟨9, _⟩ => (4, 9)
  | ⟨10, _⟩ => (5, 7)
  | ⟨11, _⟩ => (7, 9)
  | ⟨12, _⟩ => (9, 6)
  | ⟨13, _⟩ => (6, 8)
  | ⟨14, _⟩ => (8, 5)

def petersenGraph : Multigraph 10 15 where
  u e := (petersenEdges e).1
  v e := (petersenEdges e).2
  loopless := by decide

/-- The 8-cycle `2,3,4,9,6,8,5,7,2` from the Introduction. -/
def petersenCycle8Verts : List (Fin 10) := [2, 3, 4, 9, 6, 8, 5, 7]
def petersenCycle8Edges : List (Fin 15) := [2, 3, 9, 12, 13, 14, 10, 7]

/-- The two alternating halves of the 8-cycle `2,3,4,9,6,8,5,7,2`. -/
def petersenHalf0 : Finset (Fin 15) := {2, 9, 13, 10}
def petersenHalf1 : Finset (Fin 15) := {3, 12, 14, 7}

/-- The two witness shores `{0,3,4,5,8}` and `{0,4,5,7,9}` from the Introduction. -/
def petersenWitness0 : Finset (Fin 10) := {0, 3, 4, 5, 8}
def petersenWitness1 : Finset (Fin 10) := {0, 4, 5, 7, 9}

/-- Introduction witness: `petersenGraph` is in `IsPetersenClass`, the 8-cycle is a
valid simple even cycle, and BOTH alternating deletions `F₀` and `F₁` leave edge `0-1`
(label `0`) as a bridge, witnessed by `{0,3,4,5,8}` and `{0,4,5,7,9}`! -/
theorem petersen_eight_cycle_both_halves_bridge :
    petersenGraph.IsPetersenClass ∧
    petersenGraph.IsSimpleEvenCycle petersenCycle8Verts petersenCycle8Edges ∧
    petersenGraph.bd petersenWitness0 \ petersenHalf0 = {0} ∧
    petersenGraph.bd petersenWitness1 \ petersenHalf1 = {0} ∧
    petersenGraph.IsBridgeDrop petersenHalf0 0 ∧
    petersenGraph.IsBridgeDrop petersenHalf1 0 := by
  have hpet : petersenGraph.IsPetersenClass :=
    (isPetersenClassComp_eq_true_iff petersenGraph).mp (by decide)
  have hcyc : petersenGraph.IsSimpleEvenCycle petersenCycle8Verts petersenCycle8Edges := by
    refine ⟨⟨by decide, rfl, by decide, by decide, ?_⟩, by decide, ⟨4, rfl⟩⟩
    have hstep : ∀ idx : Fin petersenCycle8Verts.length,
        petersenGraph.joins (petersenCycle8Edges.get ⟨idx.val, idx.isLt⟩)
          (petersenCycle8Verts.get idx)
          (petersenCycle8Verts.get ⟨(idx.val + 1) % petersenCycle8Verts.length,
            Nat.mod_lt _ (by decide)⟩) := by decide
    intro i hi hie
    exact hstep ⟨i, hi⟩
  have hcut0 : petersenGraph.bd petersenWitness0 \ petersenHalf0 = {0} := by decide
  have hcut1 : petersenGraph.bd petersenWitness1 \ petersenHalf1 = {0} := by decide
  have hbr : ∀ (F : Finset (Fin 15)) (S : Finset (Fin 10)),
      (0 : Fin 15) ∉ F →
      (0 : Fin 10) ∈ S → (1 : Fin 10) ∉ S →
      petersenGraph.bd S \ F = {0} →
      petersenGraph.IsBridgeDrop F 0 := by
    intro F S h0F h0S h1nS hcut
    refine ⟨h0F, 0, 1, ?_, ?_⟩
    · refine ⟨[0], Finset.mem_univ _, h0F, incVertex_u petersenGraph 0, ?_⟩
      exact ⟨rfl, Finset.mem_univ _⟩
    · rintro ⟨ws, hw⟩
      obtain ⟨e, _, hnd, hbd⟩ := walk_crosses_cut hw h0S h1nS
      have he_not0 : e ≠ 0 := fun h => hnd (h ▸ Finset.mem_insert_self 0 F)
      have he_notF : e ∉ F := fun h => hnd (Finset.mem_insert_of_mem h)
      have : e ∈ petersenGraph.bd S \ F := Finset.mem_sdiff.mpr ⟨hbd, he_notF⟩
      rw [hcut] at this
      exact he_not0 (Finset.mem_singleton.mp this)
  exact ⟨hpet, hcyc, hcut0, hcut1,
    hbr petersenHalf0 petersenWitness0 (by decide) (by decide) (by decide) hcut0,
    hbr petersenHalf1 petersenWitness1 (by decide) (by decide) (by decide) hcut1⟩

end PetersenCounterexample

end PetersenNC
