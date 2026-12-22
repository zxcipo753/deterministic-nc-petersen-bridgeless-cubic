module

public import PetersenNC.Defs
public import PetersenNC.SpecDefs
public import PetersenNC.SpecGate
public import PetersenNC.Basic
public import PetersenNC.SmallSolver
public import PetersenNC.ShoreSignature
public import PetersenNC.CertifiedCycle
public import PetersenNC.ProgressWitness
public import PetersenNC.ShortestCycleAttach
public import PetersenNC.MarkForcing
public import PetersenNC.Derandomizer
public import PetersenNC.ParallelPacking
public import PetersenNC.DeterministicMIS
public import PetersenNC.LaminarWSPM

@[expose] public section

/-!
# PetersenNC.MainTheorem

Main theorem bridge, exact native `rfl` Spec-Gate readbacks (`*_rfl`), and master
`verified_bundle` for *Deterministic NC Perfect Matching and Well-Spread Perfect
Matchings in Bridgeless Cubic Multigraphs* (`deterministic-nc-petersen-bridgeless-cubic`).
-/

namespace PetersenNC.MainTheorem

open scoped BigOperators
open PetersenNC PetersenNC.SpecDefs PetersenNC.SpecGate Multigraph

/-! ### Private Bridges Between Pure `SpecDefs` and Proof-Module Structures -/

private lemma multigraph_eq {n m : ℕ} {G₁ G₂ : Multigraph n m}
    (hu : G₁.u = G₂.u) (hv : G₁.v = G₂.v) : G₁ = G₂ := by
  cases G₁; cases G₂; cases hu; cases hv; rfl

private lemma specPetersenGraph_eq : specPetersenGraph = petersenGraph :=
  multigraph_eq (funext fun e => by fin_cases e <;> rfl) (funext fun e => by fin_cases e <;> rfl)

private lemma specPrism6Graph_eq : specPrism6Graph = prism6Graph :=
  multigraph_eq (funext fun e => by fin_cases e <;> rfl) (funext fun e => by fin_cases e <;> rfl)

private lemma specK4Graph_eq : specK4Graph = k4Graph :=
  multigraph_eq (funext fun e => by fin_cases e <;> rfl) (funext fun e => by fin_cases e <;> rfl)

private lemma specCrossingMultigraph_eq : specCrossingMultigraph = crossingMultigraph :=
  multigraph_eq (funext fun e => by fin_cases e <;> rfl) (funext fun e => by fin_cases e <;> rfl)

private def toPortNumbering {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : SpecPortNumbering G X b) : PortNumbering G X b :=
  ⟨pn.ports, pn.inj, pn.image_eq⟩

private def ofPortNumbering {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : PortNumbering G X b) : SpecPortNumbering G X b :=
  ⟨pn.ports, pn.inj, pn.image_eq⟩

private lemma specPortPartition_eq {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : SpecPortNumbering G X b) (drop : Finset (Fin m)) :
    specPortPartition G X pn drop = portPartition G X (toPortNumbering pn) drop := by
  classical
  funext i
  have hmem_i : (toPortNumbering pn).insideEnd i ∈ X := (toPortNumbering pn).insideEnd_mem i
  have hS_eq :
      Finset.univ.filter (fun j : Fin b => G.Reachable drop X (pn.insideEnd i) (pn.insideEnd j)) =
      Finset.univ.filter (fun j : Fin b =>
        (toPortNumbering pn).insideEnd j ∈ G.reachSet drop X ((toPortNumbering pn).insideEnd i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachSet_iff]
    rfl
  have hne : (Finset.univ.filter (fun j : Fin b =>
      G.Reachable drop X (pn.insideEnd i) (pn.insideEnd j))).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, reachable_refl hmem_i⟩⟩
  dsimp only [specPortPartition, portPartition]
  simp only [hne, ↓reduceDIte]
  congr 1

private lemma specShoreSignature_eq {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : SpecPortNumbering G X b) :
    specShoreSignature G X pn = shoreSignature G X (toPortNumbering pn) := by
  classical
  dsimp only [specShoreSignature, shoreSignature]
  refine Prod.ext ?_ (Prod.ext (specPortPartition_eq G X pn ∅) ?_)
  · ext P
    simp only [specUsablePortSets, usablePortSets, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · dsimp only [specDeletionPartitions, deletionPartitions]
    refine Finset.image_congr fun f _ => specPortPartition_eq G X pn {f}

private def toCycleCert {n m R : ℕ} {G : Multigraph n m} {F : Finset (Fin m)}
    (c : SpecCycleCert G F R) : CycleCert G F R :=
  ⟨c.mainWalk, c.backupWalk, c.main_valid, c.backup_valid⟩

private def toDegreeTwoChain {n m : ℕ} {G : Multigraph n m} {F_tot : Finset (Fin m)}
    {V_surv : Finset (Fin n)} (ch : SpecDegreeTwoChain G F_tot V_surv) :
    DegreeTwoChain G F_tot V_surv :=
  ⟨ch.startV, ch.endV, ch.edges, ch.internals, ch.start_surv, ch.end_surv, ch.nonempty,
    ch.len_eq, ch.internals_nodup, ch.internals_red, ch.edges_nodup, ch.edges_surv, ch.step_joins⟩

private def toShortExtPath {n m : ℕ} {G : Multigraph n m} {W : Finset (Fin n)}
    {vs : List (Fin n)} {es : List (Fin m)} (P : SpecShortExtPath G W vs es) :
    ShortExtPath G W vs es :=
  ⟨P.ia, P.ib, P.hne, P.extVert, P.edges, P.hspec⟩

private def toQuadForm {r : ℕ} (Q : SpecQuadForm r) : QuadForm r :=
  ⟨Q.c0, Q.lin, Q.quad⟩

private def toMISGraph {n : ℕ} (G : SpecMISGraph n) : MISGraph n :=
  ⟨G.adj, G.loopless, G.symm⟩

/-! ### Part 1: Foundations (`Basic`) -/

theorem cubicCutParity : PetersenNC.SpecGate.cubicCutParityStmt := fun _ hcub =>
  ⟨cubic_edge_count hcub, fun S => ⟨cubic_handshaking_set hcub S, cubic_cut_parity hcub S⟩⟩

theorem cutSubmodularPosimodular : PetersenNC.SpecGate.cutSubmodularPosimodularStmt := fun G X Y =>
  ⟨cut_submodular G X Y, cut_posimodular G X Y⟩

theorem petersenClassCutGeTwo : PetersenNC.SpecGate.petersenClassCutGeTwoStmt := fun G =>
  ⟨petersenClass_iff_cut_ge_two G, fun hG _ hodd => petersenClass_odd_cut_ge_three hG hodd⟩

theorem isPetersenClassCompSound : PetersenNC.SpecGate.isPetersenClassCompSoundStmt := fun G =>
  isPetersenClassComp_eq_true_iff G

theorem perfectMatchingTwoThreeCut : PetersenNC.SpecGate.perfectMatchingTwoThreeCutStmt := fun _ hcub _ hM =>
  ⟨fun _ h2 => perfectMatching_two_cut hcub hM h2,
   fun _ h3 => perfectMatching_three_cut hcub hM h3⟩

/-! ### Part 2: Tutte–Berge, Petersen's Theorem & Small Solver (`SmallSolver`) -/

theorem tutteBergeMultigraph : PetersenNC.SpecGate.tutteBergeMultigraphStmt := fun G M hM S =>
  tutte_berge_multigraph G M hM S

theorem tutteSufficiencyMultigraph : PetersenNC.SpecGate.tutteSufficiencyMultigraphStmt := fun G ht =>
  tutte_sufficiency_multigraph G ht

theorem petersenPrescribedEdge : PetersenNC.SpecGate.petersenPrescribedEdgeStmt := fun _ hG e₀ =>
  petersen_prescribed_edge hG e₀

theorem petersenForbiddenEdge : PetersenNC.SpecGate.petersenForbiddenEdgeStmt := fun _ hG e₀ =>
  petersen_forbidden_edge hG e₀

theorem threePortTutteAndLift : PetersenNC.SpecGate.threePortTutteAndLiftStmt := fun _ hG X h3 p hp u huX hinc =>
  three_port_tutte_and_lift hG X h3 p hp u huX hinc

theorem twoPortBothPatternsExist : PetersenNC.SpecGate.twoPortBothPatternsExistStmt := fun _ hG X hne hnu h2 =>
  two_port_both_patterns_exist hG X hne hnu h2

/-! ### Part 3: Shore Signatures, Substitution & Figure 1 Witness (`ShoreSignature`) -/

theorem signatureCardEq : PetersenNC.SpecGate.signatureCardEqStmt :=
  ⟨signature_card_eq, signature_sum_card_eq⟩

theorem noPortlessComponent : PetersenNC.SpecGate.noPortlessComponentStmt :=
  fun _ hconn hnb _ hXnu pn drop hdrop _ hx =>
    no_portless_component hconn hnb hXnu (toPortNumbering pn) drop hdrop hx

theorem componentHitsTwoPorts : PetersenNC.SpecGate.componentHitsTwoPortsStmt :=
  fun _ hconn hnb _ hXnu pn _ hx =>
    component_hits_two_ports hconn hnb hXnu (toPortNumbering pn) hx

theorem shoreSubstitutionPetersenAndLift : PetersenNC.SpecGate.shoreSubstitutionPetersenAndLiftStmt :=
  fun G hG X hXne hXnu pnX Y hYne hYnu pnY hsig => by
    rw [specShoreSignature_eq, specShoreSignature_eq] at hsig
    exact shore_substitution_petersen_and_lift hG X hXne hXnu (toPortNumbering pnX)
      Y hYne hYnu (toPortNumbering pnY) hsig

private lemma portPartition_const_zero_of_cycle {n m b k : ℕ} (hk : 0 < k)
    (G : Multigraph n m) (X : Finset (Fin n)) (pn : PortNumbering G X b) (hb : 0 < b)
    (cycV : Fin k → Fin n) (cycE : Fin k → Fin m)
    (hV_mem : ∀ j : Fin k, cycV j ∈ X)
    (hE_inj : Function.Injective cycE)
    (hstep : ∀ j : Fin k, G.joins (cycE j) (cycV j) (cycV ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩))
    (hports : ∀ i : Fin b, ∃ j : Fin k, cycV j = pn.insideEnd i)
    (drop : Finset (Fin m)) (hdrop : drop.card ≤ 1) :
    portPartition G X pn drop = fun _ => ⟨0, hb⟩ := by
  have hgap : ∃ k0 : Fin k, ∀ j : Fin k, j ≠ k0 → cycE j ∉ drop := by
    by_cases hex : ∃ k0 : Fin k, cycE k0 ∈ drop
    · obtain ⟨k0, hk0⟩ := hex
      exact ⟨k0, fun j hne hj => hne (hE_inj (Finset.card_le_one.mp hdrop (cycE j) hj (cycE k0) hk0))⟩
    · push Not at hex
      exact ⟨⟨0, hk⟩, fun j _ => hex j⟩
  obtain ⟨k0, hk0⟩ := hgap
  let base : Fin k := ⟨(k0.val + 1) % k, Nat.mod_lt _ hk⟩
  have hreach_from_base : ∀ t : ℕ, t ≤ k - 1 →
      G.Reachable drop X (cycV base)
        (cycV ⟨(k0.val + 1 + t) % k, Nat.mod_lt _ hk⟩) := by
    intro t
    induction t with
    | zero => intro _; exact reachable_refl (hV_mem base)
    | succ t ih =>
        intro hlt
        have hprev := ih (by omega)
        let idx : Fin k := ⟨(k0.val + 1 + t) % k, Nat.mod_lt _ hk⟩
        have hne : idx ≠ k0 := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [idx] at hv
          have hk0_lt := k0.isLt
          have h1 : (k0.val + (1 + t)) % k = k0.val := by
            simpa [add_assoc] using hv
          by_cases hwrap : k0.val + (1 + t) < k
          · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
          · have hsub : (k0.val + (1 + t)) % k = k0.val + (1 + t) - k := by
              rw [Nat.mod_eq_sub_mod (by omega : k ≤ k0.val + (1 + t)), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h1; omega
        have hnd : cycE idx ∉ drop := hk0 idx hne
        have hjo := hstep idx
        have hnext_idx : (⟨(idx.val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(k0.val + 1 + (t + 1)) % k, Nat.mod_lt _ hk⟩ := by
          apply Fin.ext; dsimp only [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [hnext_idx] at hjo
        obtain ⟨hinc, hoth⟩ := joins_iff_inc_other.mp hjo
        exact reachable_trans hprev
          ⟨[cycE idx], hV_mem idx, hnd, hinc, hoth, hoth.symm ▸ hV_mem _⟩
  have hreach_all : ∀ j : Fin k, G.Reachable drop X (cycV base) (cycV j) := by
    intro j
    let t := (j.val + k - (k0.val + 1) % k) % k
    have ht_le : t ≤ k - 1 := by have := Nat.mod_lt (j.val + k - (k0.val + 1) % k) hk; omega
    have hj_eq : (⟨(k0.val + 1 + t) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := by
      apply Fin.ext; dsimp only [t]
      have hlt1 := Nat.mod_lt (k0.val + 1) hk
      have hlt2 := j.isLt
      have hstep1 : (k0.val + 1 + (j.val + k - (k0.val + 1) % k) % k) % k =
          ((k0.val + 1) % k + (j.val + k - (k0.val + 1) % k)) % k := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hstep1, show (k0.val + 1) % k + (j.val + k - (k0.val + 1) % k) = j.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    simpa [hj_eq] using hreach_from_base t ht_le
  have hreach_ports : ∀ i₁ i₂ : Fin b, G.Reachable drop X (pn.insideEnd i₁) (pn.insideEnd i₂) := by
    intro i₁ i₂
    obtain ⟨j₁, hj₁⟩ := hports i₁
    obtain ⟨j₂, hj₂⟩ := hports i₂
    rw [← hj₁, ← hj₂]
    exact reachable_trans (reachable_symm (hreach_all j₁)) (hreach_all j₂)
  funext i
  have h0 : portPartition G X pn drop i = portPartition G X pn drop ⟨0, hb⟩ :=
    (portPartition_eq_iff G X pn drop i ⟨0, hb⟩).mpr (hreach_ports i ⟨0, hb⟩)
  have hmin0 : portPartition G X pn drop ⟨0, hb⟩ = ⟨0, hb⟩ := by
    apply Fin.ext
    have hle : portPartition G X pn drop ⟨0, hb⟩ ≤ (⟨0, hb⟩ : Fin b) := by
      dsimp only [portPartition]
      exact Finset.min'_le
        (Finset.univ.filter (fun j : Fin b => pn.insideEnd j ∈ G.reachSet drop X (pn.insideEnd ⟨0, hb⟩)))
        (⟨0, hb⟩ : Fin b)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_reachSet_iff G drop X _ _).mpr (reachable_refl (pn.insideEnd_mem ⟨0, hb⟩))⟩)
    exact Nat.eq_zero_of_le_zero hle
  exact h0.trans hmin0

private def prism6Col (v : Fin 12) : Bool := ((v.val % 6 + v.val / 6) % 2 == 0)

private def figure1Target : Finset (Finset (Fin 4)) :=
  {∅, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {0, 1, 2, 3}}

private lemma figure1_pm_bal (W : Finset (Fin 12)) (M : Finset (Fin 18))
    (hM : prism6Graph.IsPerfectMatchingOn W M) :
    (W.filter (fun v => prism6Col v = true)).card =
    (W.filter (fun v => prism6Col v = false)).card := by
  have hbipart : ∀ e : Fin 18, prism6Col (prism6Graph.u e) ≠ prism6Col (prism6Graph.v e) := by decide
  have hsum : ∀ b : Bool, (W.filter (fun v => prism6Col v = b)).card = M.card := fun b => by
    have hstep : ∀ e ∈ M,
        ((W.filter (fun v => prism6Col v = b)).filter (fun v => prism6Graph.incVertex e v)).card = 1 := by
      intro e he
      have ⟨huW, hvW⟩ := hM.1 e he
      have hne := hbipart e
      cases hcu : prism6Col (prism6Graph.u e) <;> cases hcv : prism6Col (prism6Graph.v e) <;> cases b
      · exact absurd (hcu.trans hcv.symm) hne
      · exact absurd (hcu.trans hcv.symm) hne
      · have hfilt : (W.filter (fun v => prism6Col v = false)).filter (fun v => prism6Graph.incVertex e v) =
            {prism6Graph.u e} := Finset.ext fun v => by
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hvcol⟩, hinc⟩
            rcases hinc with rfl | rfl
            · rfl
            · exact absurd (hcv.symm.trans hvcol) (by decide)
          · rintro rfl; exact ⟨⟨huW, hcu⟩, Or.inl rfl⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (W.filter (fun v => prism6Col v = true)).filter (fun v => prism6Graph.incVertex e v) =
            {prism6Graph.v e} := Finset.ext fun v => by
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hvcol⟩, hinc⟩
            rcases hinc with rfl | rfl
            · exact absurd (hcu.symm.trans hvcol) (by decide)
            · rfl
          · rintro rfl; exact ⟨⟨hvW, hcv⟩, Or.inr rfl⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (W.filter (fun v => prism6Col v = false)).filter (fun v => prism6Graph.incVertex e v) =
            {prism6Graph.v e} := Finset.ext fun v => by
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hvcol⟩, hinc⟩
            rcases hinc with rfl | rfl
            · exact absurd (hcu.symm.trans hvcol) (by decide)
            · rfl
          · rintro rfl; exact ⟨⟨hvW, hcv⟩, Or.inr rfl⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (W.filter (fun v => prism6Col v = true)).filter (fun v => prism6Graph.incVertex e v) =
            {prism6Graph.u e} := Finset.ext fun v => by
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hvcol⟩, hinc⟩
            rcases hinc with rfl | rfl
            · rfl
            · exact absurd (hcv.symm.trans hvcol) (by decide)
          · rintro rfl; exact ⟨⟨huW, hcu⟩, Or.inl rfl⟩
        rw [hfilt, Finset.card_singleton]
      · exact absurd (hcu.trans hcv.symm) hne
      · exact absurd (hcu.trans hcv.symm) hne
    calc (W.filter (fun v => prism6Col v = b)).card
        = ∑ v ∈ W.filter (fun v => prism6Col v = b), (M.filter (fun e => prism6Graph.incVertex e v)).card := by
            rw [Finset.sum_congr rfl fun v hv => hM.2 v (Finset.mem_filter.mp hv).1]; simp
      _ = ∑ v ∈ W.filter (fun v => prism6Col v = b), ∑ e ∈ M, if prism6Graph.incVertex e v then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ e ∈ M, ∑ v ∈ W.filter (fun v => prism6Col v = b), if prism6Graph.incVertex e v then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ e ∈ M, ((W.filter (fun v => prism6Col v = b)).filter (fun v => prism6Graph.incVertex e v)).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      _ = ∑ _e ∈ M, 1 := Finset.sum_congr rfl hstep
      _ = M.card := by simp
  exact (hsum true).trans (hsum false).symm

private lemma figure1_bal_of_shore (X : Finset (Fin 12)) (pn : PortNumbering prism6Graph X 4)
    (hXbal : (X.filter (fun v => prism6Col v = true)).card = (X.filter (fun v => prism6Col v = false)).card)
    (hinj : Function.Injective pn.insideEnd)
    (hct : ∀ i : Fin 4, prism6Col (pn.insideEnd i) = true ↔ i ∈ ({0, 3} : Finset (Fin 4)))
    (hcf : ∀ i : Fin 4, prism6Col (pn.insideEnd i) = false ↔ i ∈ ({1, 2} : Finset (Fin 4)))
    (P : Finset (Fin 4))
    (hbal : ((X \ P.image pn.insideEnd).filter (fun v => prism6Col v = true)).card =
      ((X \ P.image pn.insideEnd).filter (fun v => prism6Col v = false)).card) :
    P ∈ figure1Target := by
  have hsub : P.image pn.insideEnd ⊆ X := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact pn.insideEnd_mem i
  have hsplit : ∀ b : Bool,
      ((X \ P.image pn.insideEnd).filter (fun v => prism6Col v = b)).card +
      ((P.image pn.insideEnd).filter (fun v => prism6Col v = b)).card =
      (X.filter (fun v => prism6Col v = b)).card := fun b => by
    have h1 : (X \ P.image pn.insideEnd).filter (fun v => prism6Col v = b) =
        X.filter (fun v => prism6Col v = b) \ (P.image pn.insideEnd).filter (fun v => prism6Col v = b) :=
      Finset.ext fun v => by
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, fun ⟨h4, _⟩ => h2 h4⟩,
          fun ⟨⟨h1, h3⟩, h4⟩ => ⟨⟨h1, fun h2 => h4 ⟨h2, h3⟩⟩, h3⟩⟩
    rw [h1]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hsub)
  have himg_eq : ((P.image pn.insideEnd).filter (fun v => prism6Col v = true)).card =
      ((P.image pn.insideEnd).filter (fun v => prism6Col v = false)).card := by
    have h1 := hsplit true; have h2 := hsplit false; omega
  have hfilt_t : ((P.image pn.insideEnd).filter (fun v => prism6Col v = true)).card =
      (P ∩ ({0, 3} : Finset (Fin 4))).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1; exact Finset.ext fun i => by rw [Finset.mem_filter, Finset.mem_inter, hct]
  have hfilt_f : ((P.image pn.insideEnd).filter (fun v => prism6Col v = false)).card =
      (P ∩ ({1, 2} : Finset (Fin 4))).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1; exact Finset.ext fun i => by rw [Finset.mem_filter, Finset.mem_inter, hcf]
  have heq : (P ∩ ({0, 3} : Finset (Fin 4))).card = (P ∩ ({1, 2} : Finset (Fin 4))).card :=
    hfilt_t.symm.trans (himg_eq.trans hfilt_f)
  have hcases : P = (if (0 : Fin 4) ∈ P then {0} else ∅) ∪
      (if (1 : Fin 4) ∈ P then {1} else ∅) ∪
      (if (2 : Fin 4) ∈ P then {2} else ∅) ∪
      (if (3 : Fin 4) ∈ P then {3} else ∅) := by
    ext i; fin_cases i <;> simp only [Finset.mem_union] <;> split_ifs <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ P <;> by_cases h1 : (1 : Fin 4) ∈ P <;>
  by_cases h2 : (2 : Fin 4) ∈ P <;> by_cases h3 : (3 : Fin 4) ∈ P
  all_goals
    simp only [h0, h1, h2, h3, ↓reduceIte, Finset.union_empty, Finset.empty_union] at hcases
    rw [hcases] at heq ⊢
    first | (exfalso; revert heq; decide) | decide

private lemma figure1_usable2 :
    usablePortSets prism6Graph ladder2Shore ladder2Ports = figure1Target := by
  have hinj2 : Function.Injective ladder2Ports.insideEnd := by decide
  ext P
  simp only [usablePortSets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, M, hM⟩
    exact figure1_bal_of_shore ladder2Shore ladder2Ports (by decide) hinj2 (by decide) (by decide)
      P (figure1_pm_bal _ M hM)
  · intro hP
    refine ⟨Finset.card_image_of_injective P hinj2, ?_⟩
    have hP_cases : P = ∅ ∨ P = {0, 1} ∨ P = {0, 2} ∨ P = {1, 3} ∨ P = {2, 3} ∨ P = {0, 1, 2, 3} := by
      simpa [figure1Target] using hP
    rcases hP_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0, 6}, by decide⟩
    · exact ⟨{6}, by decide⟩
    · exact ⟨{13}, by decide⟩
    · exact ⟨{12}, by decide⟩
    · exact ⟨{0}, by decide⟩
    · exact ⟨∅, by decide⟩

private lemma figure1_usable4 :
    usablePortSets prism6Graph ladder4Shore ladder4Ports = figure1Target := by
  have hinj4 : Function.Injective ladder4Ports.insideEnd := by decide
  ext P
  simp only [usablePortSets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, M, hM⟩
    exact figure1_bal_of_shore ladder4Shore ladder4Ports (by decide) hinj4 (by decide) (by decide)
      P (figure1_pm_bal _ M hM)
  · intro hP
    refine ⟨Finset.card_image_of_injective P hinj4, ?_⟩
    have hP_cases : P = ∅ ∨ P = {0, 1} ∨ P = {0, 2} ∨ P = {1, 3} ∨ P = {2, 3} ∨ P = {0, 1, 2, 3} := by
      simpa [figure1Target] using hP
    rcases hP_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hW : ladder4Shore \ (∅ : Finset (Fin 4)).image ladder4Ports.insideEnd = {0, 1, 2, 3, 6, 7, 8, 9} := by decide
      rw [hW]; exact ⟨{0, 2, 6, 8}, by decide⟩
    · have hW : ladder4Shore \ ({0, 1} : Finset (Fin 4)).image ladder4Ports.insideEnd = {1, 2, 6, 7, 8, 9} := by decide
      rw [hW]; exact ⟨{1, 6, 8}, by decide⟩
    · have hW : ladder4Shore \ ({0, 2} : Finset (Fin 4)).image ladder4Ports.insideEnd = {1, 2, 3, 7, 8, 9} := by decide
      rw [hW]; exact ⟨{13, 2, 8}, by decide⟩
    · have hW : ladder4Shore \ ({1, 3} : Finset (Fin 4)).image ladder4Ports.insideEnd = {0, 1, 2, 6, 7, 8} := by decide
      rw [hW]; exact ⟨{12, 1, 7}, by decide⟩
    · have hW : ladder4Shore \ ({2, 3} : Finset (Fin 4)).image ladder4Ports.insideEnd = {0, 1, 2, 3, 7, 8} := by decide
      rw [hW]; exact ⟨{0, 2, 7}, by decide⟩
    · have hW : ladder4Shore \ ({0, 1, 2, 3} : Finset (Fin 4)).image ladder4Ports.insideEnd = {1, 2, 7, 8} := by decide
      rw [hW]; exact ⟨{1, 7}, by decide⟩

private lemma toPortNumbering_ofPortNumbering {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : PortNumbering G X b) :
    toPortNumbering (ofPortNumbering pn) = pn := by
  cases pn; rfl

private lemma figure1_pi2_D2 :
    portPartition prism6Graph ladder2Shore ladder2Ports ∅ = (fun _ => 0) ∧
    deletionPartitions prism6Graph ladder2Shore ladder2Ports = {fun _ => 0} := by
  let cyc2V : Fin 4 → Fin 12 := fun k => match k.val with | 0 => 0 | 1 => 1 | 2 => 7 | _ => 6
  let cyc2E : Fin 4 → Fin 18 := fun k => match k.val with | 0 => 0 | 1 => 13 | 2 => 6 | _ => 12
  let inv2E : Fin 18 → Fin 4 := fun e => match e.val with | 0 => 0 | 13 => 1 | 6 => 2 | _ => 3
  have hinv2 : Function.LeftInverse inv2E cyc2E := fun j => by fin_cases j <;> rfl
  have hV2 : ∀ j : Fin 4, cyc2V j ∈ ladder2Shore := fun j => by
    fin_cases j <;> simp [cyc2V, ladder2Shore]
  have hstep2 : ∀ j : Fin 4,
      prism6Graph.joins (cyc2E j) (cyc2V j) (cyc2V ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := fun j => by
    fin_cases j
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hports2 : ∀ i : Fin 4, ∃ j : Fin 4, cyc2V j = ladder2Ports.insideEnd i := fun i => by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  have hpi2_any : ∀ drop : Finset (Fin 18), drop.card ≤ 1 →
      portPartition prism6Graph ladder2Shore ladder2Ports drop = fun _ => 0 :=
    portPartition_const_zero_of_cycle (by omega) prism6Graph ladder2Shore ladder2Ports (by omega)
      cyc2V cyc2E hV2 hinv2.injective hstep2 hports2
  refine ⟨hpi2_any ∅ (by simp), ?_⟩
  ext g
  simp only [deletionPartitions, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨f, _, rfl⟩; exact hpi2_any {f} (by simp)
  · rintro rfl
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [prism6Graph, prism6Edges, ladder2Shore],
      by simp [prism6Graph, prism6Edges, ladder2Shore]⟩, hpi2_any {0} (by simp)⟩

private lemma figure1_pi4_D4 :
    portPartition prism6Graph ladder4Shore ladder4Ports ∅ = (fun _ => 0) ∧
    deletionPartitions prism6Graph ladder4Shore ladder4Ports = {fun _ => 0} := by
  let cyc4V : Fin 8 → Fin 12 := fun k => match k.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 9 | 5 => 8 | 6 => 7 | _ => 6
  let cyc4E : Fin 8 → Fin 18 := fun k => match k.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 15 | 4 => 8 | 5 => 7 | 6 => 6 | _ => 12
  let inv4E : Fin 18 → Fin 8 := fun e => match e.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 15 => 3 | 8 => 4 | 7 => 5 | 6 => 6 | _ => 7
  have hinv4 : Function.LeftInverse inv4E cyc4E := fun j => by fin_cases j <;> rfl
  have hV4 : ∀ j : Fin 8, cyc4V j ∈ ladder4Shore := fun j => by
    fin_cases j <;> simp [cyc4V, ladder4Shore]
  have hstep4 : ∀ j : Fin 8,
      prism6Graph.joins (cyc4E j) (cyc4V j) (cyc4V ⟨(j.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) := fun j => by
    fin_cases j
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hports4 : ∀ i : Fin 4, ∃ j : Fin 8, cyc4V j = ladder4Ports.insideEnd i := fun i => by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨4, by decide⟩
  have hpi4_any : ∀ drop : Finset (Fin 18), drop.card ≤ 1 →
      portPartition prism6Graph ladder4Shore ladder4Ports drop = fun _ => 0 :=
    portPartition_const_zero_of_cycle (by omega) prism6Graph ladder4Shore ladder4Ports (by omega)
      cyc4V cyc4E hV4 hinv4.injective hstep4 hports4
  refine ⟨hpi4_any ∅ (by simp), ?_⟩
  ext g
  simp only [deletionPartitions, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨f, _, rfl⟩; exact hpi4_any {f} (by simp)
  · rintro rfl
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [prism6Graph, prism6Edges, ladder4Shore],
      by simp [prism6Graph, prism6Edges, ladder4Shore]⟩, hpi4_any {0} (by simp)⟩

theorem figure1LadderSameSignature : PetersenNC.SpecGate.figure1LadderSameSignatureStmt := by
  dsimp only [figure1LadderSameSignatureStmt]
  rw [specPrism6Graph_eq]
  change prism6Graph.IsPetersenClass ∧
    ladder2Shore.card = 4 ∧ ladder4Shore.card = 8 ∧
    ∃ (pn2 : SpecPortNumbering prism6Graph ladder2Shore 4)
      (pn4 : SpecPortNumbering prism6Graph ladder4Shore 4),
      specShoreSignature prism6Graph ladder2Shore pn2 =
      specShoreSignature prism6Graph ladder4Shore pn4
  have hfig := figure1_ladder_same_signature
  refine ⟨hfig.1, hfig.2.1, hfig.2.2.1, ofPortNumbering ladder2Ports, ofPortNumbering ladder4Ports, ?_⟩
  rw [specShoreSignature_eq, specShoreSignature_eq,
      toPortNumbering_ofPortNumbering, toPortNumbering_ofPortNumbering]
  dsimp only [shoreSignature]
  rw [figure1_usable2, figure1_usable4,
      figure1_pi2_D2.1, figure1_pi4_D4.1,
      figure1_pi2_D2.2, figure1_pi4_D4.2]

/-! ### Part 4: Certified Even-Cycle Deletion, Suppression & Petersen Counterexample (`CertifiedCycle`) -/

theorem disjointFootprintsAvoidDeleted : PetersenNC.SpecGate.disjointFootprintsAvoidDeletedStmt :=
  fun _ _ _ _ _ cert₁ cert₂ hF₂ hdisj =>
    disjoint_footprints_avoid_deleted (toCycleCert cert₁) (toCycleCert cert₂) hF₂ hdisj

theorem singleCertDeletionBridgeless : PetersenNC.SpecGate.singleCertDeletionBridgelessStmt :=
  fun _ hconn hnb _ cert =>
    single_cert_deletion_bridgeless hconn hnb (toCycleCert cert)

theorem simultaneousCertDeletionBridgeless : PetersenNC.SpecGate.simultaneousCertDeletionBridgelessStmt :=
  fun _ hconn hnb C_vs F certs hF_in_C hdisj =>
    simultaneous_cert_deletion_bridgeless hconn hnb C_vs F (fun i => toCycleCert (certs i)) hF_in_C hdisj

theorem chainAlternatesAndOddLength : PetersenNC.SpecGate.chainAlternatesAndOddLengthStmt :=
  fun _ _ _ _ hR_disj hR_pm hdeg2 ch =>
    chain_alternates_and_odd_length hR_disj hR_pm hdeg2 (toDegreeTwoChain ch)

theorem chainNoLoopAndLiftCoverage : PetersenNC.SpecGate.chainNoLoopAndLiftCoverageStmt :=
  fun _ _ _ hconn hnb hdeg3 hdeg2 ch =>
    let hne := chain_no_loop_of_bridgeless hconn hnb hdeg3 hdeg2 (toDegreeTwoChain ch)
    ⟨hne, fun hodd used =>
      let hcov := liftChainEdges_coverage (toDegreeTwoChain ch) hodd hne used
      ⟨hcov.1, hcov.2.1, hcov.2.2.1, hcov.2.2.2.1⟩⟩

theorem suppressionMatchingLift : PetersenNC.SpecGate.suppressionMatchingLiftStmt :=
  fun G H F_tot V_surv V_cyc R_cyc vMap chains h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 M_H hMH =>
    suppression_matching_lift G H F_tot V_surv V_cyc R_cyc vMap
      (fun j => toDegreeTwoChain (chains j)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 M_H hMH

theorem petersenEightCycleBothHalvesBridge : PetersenNC.SpecGate.petersenEightCycleBothHalvesBridgeStmt := by
  dsimp only [petersenEightCycleBothHalvesBridgeStmt]
  rw [specPetersenGraph_eq]
  exact petersen_eight_cycle_both_halves_bridge

/-! ### Part 5: Section 2.1–2.2 Expander Decomposition, Girth Density & Lemma 2 (`ProgressWitness`) -/

theorem expanderDecompositionExists : PetersenNC.SpecGate.expanderDecompositionExistsStmt :=
  fun G k hk s t W hWs hWt => expander_decomposition_exists G k hk s t W hWs hWt

theorem marksCountBound : PetersenNC.SpecGate.marksCountBoundStmt :=
  fun _ hcub Z P hdisj hunion => marks_count_bound hcub Z P hdisj hunion

theorem noShortEvenCycleDensity : PetersenNC.SpecGate.noShortEvenCycleDensityStmt :=
  fun _ h hh V hV hsub3 hsimp hshort =>
    no_short_even_cycle_density h hh V.card V le_rfl hV hsub3 hsimp hshort

theorem countingReduction : PetersenNC.SpecGate.countingReductionStmt :=
  fun _ hcub U hU zCard dCard L a hrem => counting_reduction hcub U hU zCard dCard L a hrem

theorem absorptionProgress : PetersenNC.SpecGate.absorptionProgressStmt :=
  fun n zCard bCard dCard L a Q h k hk hcount hmarks hcycles =>
    absorption_progress n zCard bCard dCard L a Q h k hk hcount hmarks hcycles

theorem expanderFaultTolerantDiameter : PetersenNC.SpecGate.expanderFaultTolerantDiameterStmt :=
  fun _ _ hsub3 k h hk hh hexp hH_pow drop q hq _ hx _ hy hreach =>
    expander_fault_tolerant_diameter hsub3 k h hk hh hexp hH_pow drop q hq hx hy hreach

theorem witnessOrCycleCertificate : PetersenNC.SpecGate.witnessOrCycleCertificateStmt :=
  fun _ _ hsub3 k h L hk hh hexp hH_pow F hFH hF_le =>
    witness_or_cycle_certificate hsub3 k h L hk hh hexp hH_pow F hFH hF_le

theorem lemNestDifferentCycles : PetersenNC.SpecGate.lemNestDifferentCyclesStmt :=
  fun _ _ _ hexp hK _ _ _ _ hViH hVjH hFi hFj hFi_le hFj_le hdisj _ _ hX hY hVjW hViW =>
    lem_nest_different_cycles hexp hK hViH hVjH hFi hFj hFi_le hFj_le hdisj hX hY hVjW hViW

/-! ### Part 6: Section 2.3 Shortest-Cycle Attachments & Lemma 3 (`ShortestCycleAttach`) -/

theorem attachmentDensityBound : PetersenNC.SpecGate.attachmentDensityBoundStmt :=
  fun _ hcub U V_C hdisj hdens => attachment_density_bound hcub U V_C hdisj hdens

theorem attachmentEndsDistinct : PetersenNC.SpecGate.attachmentEndsDistinctStmt :=
  fun _ hcub _ _ hcyc U hdisj => attachment_ends_distinct hcub hcyc U hdisj

theorem threeCloseAttachmentsImpossible : PetersenNC.SpecGate.threeCloseAttachmentsImpossibleStmt :=
  fun _ _ _ _ _ hcyc hvsW hUW hdisj hshort r hr a e pos depth hpi hei hjo hpath =>
    three_close_attachments_impossible hcyc hvsW hUW hdisj hshort r hr a e pos depth hpi hei hjo hpath

theorem cyclicGapAveragingAndEqGaps : PetersenNC.SpecGate.cyclicGapAveragingAndEqGapsStmt :=
  ⟨cyclic_gap_averaging, eq_gaps_arithmetic⟩

theorem largeCycleAtMostTwoAttachments : PetersenNC.SpecGate.largeCycleAtMostTwoAttachmentsStmt :=
  fun _ hcub _ _ _ _ hcyc hL32 hvsW hUW hdisj hshort hne hconn hdens hb =>
    large_cycle_at_most_two_attachments hcub hcyc hL32 hvsW hUW hdisj hshort hne hconn hdens hb

theorem shortExtPathAndAtMostOne : PetersenNC.SpecGate.shortExtPathAndAtMostOneStmt :=
  ⟨fun _ _ _ _ hcyc hL8 hvsW hsimp hshort P =>
      shortExtPath_parity_and_arcs hcyc hL8 hvsW hsimp hshort (toShortExtPath P),
   fun _ hcub _ _ _ hcyc hL10 hvsW hsimp hshort P₁ P₂ hdiff =>
      at_most_one_shortExtPath hcub hcyc hL10 hvsW hsimp hshort (toShortExtPath P₁) (toShortExtPath P₂) hdiff⟩

theorem lemOneExteriorEdge : PetersenNC.SpecGate.lemOneExteriorEdgeStmt :=
  fun _ hcub _ _ _ _ hcyc hL10 hvsW hUW hdisj hsimp hshort hne hconn hdens hno64 hb hcut3 =>
    lem_one_exterior_edge hcub hcyc hL10 hvsW hUW hdisj hsimp hshort hne hconn hdens hno64 hb hcut3

/-! ### Part 7: Sections 2.4–2.5 Mark Forcing, Interfaces, Full Lemma 1 & NC Envelopes (`MarkForcing`) -/

theorem simpleCycleCutEven : PetersenNC.SpecGate.simpleCycleCutEvenStmt :=
  fun _ _ _ hcyc X => simpleCycle_cut_even hcyc X

theorem cleanWitnessTGeF : PetersenNC.SpecGate.cleanWitnessTGeFStmt :=
  fun _ hcub _ _ hcyc parity _ hcost hirred => clean_witness_T_ge_f hcub hcyc parity hcost hirred

theorem markForcingLen4And6 : PetersenNC.SpecGate.markForcingLen4And6Stmt :=
  ⟨fun _ hcub _ _ hcyc hL4 parity _ hcost hirred =>
      mark_forcing_len4 hcub hcyc hL4 parity hcost hirred,
   fun _ hcub _ _ _ _ hcyc hL6 parity hvsW hXW hXne hsimp hshort hcost hbd3 hcut3 =>
      mark_forcing_len6 hcub hcyc hL6 parity hvsW hXW hXne hsimp hshort hcost hbd3 hcut3⟩

theorem markForcingLen8 : PetersenNC.SpecGate.markForcingLen8Stmt :=
  fun _ hcub _ _ _ _ hcyc hL8 parity hvsW hXW hXne hsimp hshort hcost hbd3 hcut3 hdens hno10 =>
    mark_forcing_len8 hcub hcyc hL8 parity hvsW hXW hXne hsimp hshort hcost hbd3 hcut3 hdens hno10

theorem markForcingLenGe10 : PetersenNC.SpecGate.markForcingLenGe10Stmt :=
  fun _ hcub _ _ _ _ hcyc hL10 parity hvsW hXW hXne hsimp hshort hcost hcut3 hdens hno64 =>
    mark_forcing_len_ge10 hcub hcyc hL10 parity hvsW hXW hXne hsimp hshort hcost hcut3 hdens hno64

theorem everyMinimalCleanWitnessHasMark : PetersenNC.SpecGate.everyMinimalCleanWitnessHasMarkStmt :=
  fun _ hcub _ _ _ _ _ hcyc parity hvsW hXW hXne hsimp hshort hcost hbd3 hcut3 hdens hno64 =>
    every_minimal_clean_witness_has_mark hcub hcyc parity hvsW hXW hXne hsimp hshort hcost hbd3 hcut3 hdens hno64

theorem laminarNonemptyCardLe : PetersenNC.SpecGate.laminarNonemptyCardLeStmt :=
  fun D ℱ hsub hne hlam => laminar_nonempty_card_le D ℱ hsub hne hlam

theorem witnessMarkUnionsLaminarAndSame : PetersenNC.SpecGate.witnessMarkUnionsLaminarAndSameStmt :=
  fun D X0 X1 hA0 hA1 hnest => witness_mark_unions_laminar_and_same D X0 X1 hA0 hA1 hnest

theorem boundedInterfaceLe19 : PetersenNC.SpecGate.boundedInterfaceLe19Stmt :=
  fun _ hcub _ _ _ _ _ _ hcyc hX0 hX1 hvsW hWsym hsimp hshort hc0 hc1 hclean hbd3 hdens =>
    bounded_interface_le_19 hcub hcyc hX0 hX1 hvsW hWsym hsimp hshort hc0 hc1 hclean hbd3 hdens

theorem layerPigeonholeAndLemProgress : PetersenNC.SpecGate.layerPigeonholeAndLemProgressStmt :=
  ⟨fun G Z hstrict hbd hno_subst =>
      layer_chain_signature_pigeonhole Z hstrict hbd fun i j b pnI pnJ hb1 hbb0 hlt heq =>
        hno_subst i j b (ofPortNumbering pnI) (ofPortNumbering pnJ) hb1 hbb0 hlt
          (by rw [specShoreSignature_eq, specShoreSignature_eq]; exact heq),
   fun D A hlam hsub hne hchain => layer_count_bound_per_piece D A hlam hsub hne hchain,
   fun _ hcub Z U P hdisj hunion hU h k L a bCard hk hcross hZ hrem hlayers hdom =>
      lem_progress_complete hcub Z U P hdisj hunion hU h k L a bCard hk hcross hZ hrem hlayers hdom⟩

theorem parallelNCRoundAndTreeDepth : PetersenNC.SpecGate.parallelNCRoundAndTreeDepthStmt :=
  ⟨outer_round_contraction_envelope, laminar_tree_contraction_depth⟩

/-! ### Part 8: Section 3 Continuous Pairwise-Independent Residue Derandomizer (`Derandomizer`) -/

theorem continuousResidueMarginalsAndPairwise : PetersenNC.SpecGate.continuousResidueMarginalsAndPairwiseStmt :=
  ⟨continuous_residue_marginals, fun _ _ h10 h11 h20 h21 _ _ hij =>
      continuous_residue_pairwise_indep h10 h11 h20 h21 hij⟩

theorem continuousQuadraticExpectation : PetersenNC.SpecGate.continuousQuadraticExpectationStmt :=
  fun Q q hq => continuous_quadratic_expectation_eq (toQuadForm Q) q hq

theorem divisionFreeResidueTest : PetersenNC.SpecGate.divisionFreeResidueTestStmt :=
  fun i _ _ _ hx0 hx1 hy0 hy1 hq0 hq1 => division_free_residue_test i hx0 hx1 hy0 hy1 hq0 hq1

theorem commonDenomClearing : PetersenNC.SpecGate.commonDenomClearingStmt :=
  fun D hD a b => common_denom_clearing D hD a b

theorem residueBitConstantOnSegment : PetersenNC.SpecGate.residueBitConstantOnSegmentStmt :=
  fun q hq _ _ _ _ hx1 hy1 hx2 hy2 hfree =>
    residueBit_constant_on_line_free_segment q hq hx1 hy1 hx2 hy2 hfree

theorem existsSampleAttainingExpectation : PetersenNC.SpecGate.existsSampleAttainingExpectationStmt := by
  intro r Q q hq C _ cells area mid hpos hsum havg
  exact exists_sample_attaining_expectation (toQuadForm Q) q hq cells area mid hpos hsum havg

/-! ### Part 9: Section 3 Prefix-Count Packing (`lem:pack`) & Weighted Walk DP (`ParallelPacking`) -/

theorem exclusionIncidenceIdentities : PetersenNC.SpecGate.exclusionIncidenceIdentitiesStmt :=
  fun desc fp B pref i v => exclusion_incidence_identities desc fp B pref i v

theorem packingLoadBound : PetersenNC.SpecGate.packingLoadBoundStmt :=
  fun desc fp B b d0 hd0 hfp hmax I hI v => packing_load_bound desc fp B b d0 hd0 hfp hmax I hI v

theorem thinningSurvivalAndExpectedScore : PetersenNC.SpecGate.thinningSurvivalAndExpectedScoreStmt :=
  ⟨thinning_survival_bound, packing_expected_score_bound⟩

theorem bitFixingNonzeroBranch : PetersenNC.SpecGate.bitFixingNonzeroBranchStmt :=
  fun desc fp B s i hlen hpos bit h0 h1 =>
    bit_fixing_nonzero_branch desc fp B s i hlen hpos bit h0 h1

private lemma specWeightedWalkDP_eq {n m : ℕ} (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (wgt : ℕ → Fin m → ℕ) (start : Fin n) (len : ℕ) (w : Fin n) :
    specWeightedWalkDP G allowStep wgt start len w = weightedWalkDP G allowStep wgt start len w := by
  induction len generalizing w with
  | zero => rfl
  | succ j ih =>
      dsimp only [specWeightedWalkDP, weightedWalkDP]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [ih]

private lemma specAllowedWalksList_eq {n m : ℕ} (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (start : Fin n) (len : ℕ) (w : Fin n) :
    specAllowedWalksList G allowStep start len w = allowedWalksList G allowStep start len w := by
  induction len generalizing w with
  | zero => rfl
  | succ j ih =>
      dsimp only [specAllowedWalksList, allowedWalksList]
      congr 1; funext e
      split_ifs <;> simp [ih]

private lemma specWalkWeightSnoc_eq {m : ℕ} (wgt : ℕ → Fin m → ℕ) (len : ℕ) (es : List (Fin m)) :
    specWalkWeightSnoc wgt len es = walkWeightSnoc wgt len es := by
  induction len generalizing es with
  | zero => cases es <;> rfl
  | succ j ih =>
      cases es with
      | nil => rfl
      | cons a as =>
          dsimp only [specWalkWeightSnoc, walkWeightSnoc]
          cases (a :: as).reverse with
          | nil => rfl
          | cons e revInit => dsimp only; rw [ih]

theorem weightedWalkDPAndK4Witness : PetersenNC.SpecGate.weightedWalkDPAndK4WitnessStmt :=
  ⟨fun G allowStep wgt start len w => by
      rw [specWeightedWalkDP_eq, specAllowedWalksList_eq]
      have hfn : specWalkWeightSnoc wgt len = walkWeightSnoc wgt len :=
        funext (specWalkWeightSnoc_eq wgt len)
      rw [hfn]
      exact weightedWalkDP_eq_sum_allowedWalks G allowStep wgt start len w,
   by
    have hK4 := k4_walk_dp_exact_witness
    have hcount : ∀ R, specK4JointCertCount R = k4JointCertCountComp R := fun R => by
      dsimp only [specK4JointCertCount, k4JointCertCountComp]
      rw [specK4Graph_eq]
      simp_rw [specWeightedWalkDP_eq]
    rw [specK4Graph_eq, hcount 2, hcount 4]
    exact hK4⟩

/-! ### Part 10: Section 3 Deterministic MIS (`DeterministicMIS`) -/

theorem misGoodDegreeSum : PetersenNC.SpecGate.misGoodDegreeSumStmt :=
  fun G V hpos => MISGraph.mis_good_degree_sum (toMISGraph G) V hpos

theorem misPrefixWeightWindow : PetersenNC.SpecGate.misPrefixWeightWindowStmt :=
  fun ws hle hsum => MISGraph.mis_prefix_weight_window ws hle hsum

theorem misEstimatorLeIndicator : PetersenNC.SpecGate.misEstimatorLeIndicatorStmt :=
  fun G V A Z hZ => MISGraph.mis_estimator_le_indicator (toMISGraph G) V A Z hZ

theorem misExpectedProgress : PetersenNC.SpecGate.misExpectedProgressStmt :=
  fun G V hno A hsub hwin hpos => MISGraph.mis_expected_progress (toMISGraph G) V hno A hsub hwin hpos

theorem misRoundIndependenceAndDecay : PetersenNC.SpecGate.misRoundIndependenceAndDecayStmt :=
  ⟨fun G V A hA Z hZ hscore => MISGraph.mis_round_independence_and_reduction (toMISGraph G) V A hA Z hZ hscore,
   MISGraph.mis_geometric_decay_base⟩

/-! ### Part 11: Section 3.1 Laminar 3-Edge-Cut Uncrossing & Theorem 1 WSPM (`LaminarWSPM`) -/

theorem threeCutUncrossingExact : PetersenNC.SpecGate.threeCutUncrossingExactStmt :=
  fun _ hG _ _ _ huS huT hS3 hT3 hcross =>
    three_cut_uncrossing_exact hG huS huT hS3 hT3 hcross

theorem uncrossingReducesCrossings : PetersenNC.SpecGate.uncrossingReducesCrossingsStmt :=
  fun _ hL _ _ hTL hcross => uncrossing_reduces_crossings hL hTL hcross

theorem laminarCutEquationSpan : PetersenNC.SpecGate.laminarCutEquationSpanStmt :=
  fun _ hG u L hlam h3 hmax x hxL => laminar_cut_equation_span hG u L hlam h3 hmax x hxL

theorem blockQuotientAndLaminarLift : PetersenNC.SpecGate.blockQuotientAndLaminarLiftStmt :=
  ⟨fun _ hG blocks hpart hne hcut3 e_req hcross =>
      blockQuotient_petersen_and_lift hG blocks hpart hne hcut3 e_req hcross,
   fun _ hG T_fam hlam hsing hprop X hX hXnu p hp =>
      laminar_tree_proper_node_lift hG T_fam hlam hsing hprop X.card X hX hXnu rfl p hp⟩

theorem theorem1UnconditionalWSPMPrescribedAndForbidden :
    PetersenNC.SpecGate.theorem1UnconditionalWSPMPrescribedAndForbiddenStmt :=
  fun _ hG e₀ =>
    ⟨theorem1_unconditional_wspm_prescribed hG e₀, theorem1_unconditional_wspm_forbidden hG e₀⟩

theorem crossingMultigraphWSPMWitness : PetersenNC.SpecGate.crossingMultigraphWSPMWitnessStmt := by
  dsimp only [crossingMultigraphWSPMWitnessStmt]
  rw [specCrossingMultigraph_eq]
  exact crossing_multigraph_wspm_witness

/-! ### Exact Character-for-Character Native `rfl` Spec-Gate Readbacks -/

theorem cubicCutParity_rfl :
    PetersenNC.SpecGate.cubicCutParityStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    (3 * n = 2 * m ∧ Even n) ∧
    ∀ S : Finset (Fin n), 3 * S.card = 2 * (G.internalEdges S).card + (G.bd S).card ∧
      (G.bd S).card % 2 = S.card % 2) := rfl

theorem cutSubmodularPosimodular_rfl :
    PetersenNC.SpecGate.cutSubmodularPosimodularStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (X Y : Finset (Fin n)),
    (G.bd (X ∩ Y)).card + (G.bd (X ∪ Y)).card ≤ (G.bd X).card + (G.bd Y).card ∧
    (G.bd (X \ Y)).card + (G.bd (Y \ X)).card ≤ (G.bd X).card + (G.bd Y).card) := rfl

theorem petersenClassCutGeTwo_rfl :
    PetersenNC.SpecGate.petersenClassCutGeTwoStmt =
    (∀ {n m : ℕ} (G : Multigraph n m),
    (G.IsPetersenClass ↔
      G.IsCubic ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.bd S).card) ∧
    (G.IsPetersenClass → ∀ S : Finset (Fin n), Odd S.card → 3 ≤ (G.bd S).card)) := rfl

theorem isPetersenClassCompSound_rfl :
    PetersenNC.SpecGate.isPetersenClassCompSoundStmt =
    (∀ {n m : ℕ} (G : Multigraph n m),
    G.isPetersenClassComp = true ↔ G.IsPetersenClass) := rfl

theorem perfectMatchingTwoThreeCut_rfl :
    PetersenNC.SpecGate.perfectMatchingTwoThreeCutStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ M : Finset (Fin m), G.IsPerfectMatching M →
      (∀ S : Finset (Fin n), (G.bd S).card = 2 → (M ∩ G.bd S).card = 0 ∨ (M ∩ G.bd S).card = 2) ∧
      (∀ S : Finset (Fin n), (G.bd S).card = 3 → (M ∩ G.bd S).card = 1 ∨ (M ∩ G.bd S).card = 3)) := rfl

theorem tutteBergeMultigraph_rfl :
    PetersenNC.SpecGate.tutteBergeMultigraphStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (M : Finset (Fin m)), G.IsMatching M →
    ∀ S : Finset (Fin n), G.oddCompCount S + 2 * M.card ≤ n + S.card) := rfl

theorem tutteSufficiencyMultigraph_rfl :
    PetersenNC.SpecGate.tutteSufficiencyMultigraphStmt =
    (∀ {n m : ℕ} (G : Multigraph n m),
    (∀ S : Finset (Fin n), G.oddCompCount S ≤ S.card) →
    ∃ M : Finset (Fin m), G.IsPerfectMatching M) := rfl

theorem petersenPrescribedEdge_rfl :
    PetersenNC.SpecGate.petersenPrescribedEdgeStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ e₀ : Fin m, ∃ M : Finset (Fin m), G.IsPerfectMatching M ∧ e₀ ∈ M) := rfl

theorem petersenForbiddenEdge_rfl :
    PetersenNC.SpecGate.petersenForbiddenEdgeStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ e₀ : Fin m, ∃ M : Finset (Fin m), G.IsPerfectMatching M ∧ e₀ ∉ M) := rfl

theorem threePortTutteAndLift_rfl :
    PetersenNC.SpecGate.threePortTutteAndLiftStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (X : Finset (Fin n)), (G.bd X).card = 3 →
      ∀ (p : Fin m), p ∈ G.bd X → ∀ (u : Fin n), u ∈ X → G.incVertex p u →
        (∀ S : Finset (Fin n), S ⊆ X.erase u →
          3 * ((G.components ∅ ((X.erase u) \ S)).filter (fun C => Odd C.card)).card ≤
            3 * S.card + 4) ∧
        ∃ M : Finset (Fin m), G.IsPerfectMatchingOn (X.erase u) M) := rfl

theorem twoPortBothPatternsExist_rfl :
    PetersenNC.SpecGate.twoPortBothPatternsExistStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (X : Finset (Fin n)), X.Nonempty → X ≠ Finset.univ → (G.bd X).card = 2 →
      (∃ M₀ : Finset (Fin m), G.IsPerfectMatchingOn X M₀) ∧
      (∃ p₁ p₂ : Fin m, p₁ ≠ p₂ ∧ G.bd X = {p₁, p₂} ∧
        ∃ u₁ u₂ : Fin n, u₁ ∈ X ∧ u₂ ∈ X ∧ u₁ ≠ u₂ ∧
          G.incVertex p₁ u₁ ∧ G.incVertex p₂ u₂ ∧
          ∃ M₂ : Finset (Fin m), G.IsPerfectMatchingOn (X \ {u₁, u₂}) M₂)) := rfl

theorem signatureCardEq_rfl :
    PetersenNC.SpecGate.signatureCardEqStmt =
    ((∀ b : ℕ, Fintype.card (SpecShoreSignature b) = 2 ^ (2 ^ b) * b ^ b * 2 ^ (b ^ b)) ∧
  (∀ b0 : ℕ, ∑ b ∈ Finset.Icc 1 b0, Fintype.card (SpecShoreSignature b) = Q_bound b0)) := rfl

theorem noPortlessComponent_rfl :
    PetersenNC.SpecGate.noPortlessComponentStmt =
    (∀ {n m b : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (X : Finset (Fin n)), X ≠ Finset.univ →
      ∀ (pn : SpecPortNumbering G X b) (drop : Finset (Fin m)), drop.card ≤ 1 →
        ∀ x ∈ X, ∃ i : Fin b, G.Reachable drop X x (pn.insideEnd i)) := rfl

theorem componentHitsTwoPorts_rfl :
    PetersenNC.SpecGate.componentHitsTwoPortsStmt =
    (∀ {n m b : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (X : Finset (Fin n)), X ≠ Finset.univ →
      ∀ (pn : SpecPortNumbering G X b),
        ∀ x ∈ X, ∃ i j : Fin b, i ≠ j ∧
          G.Reachable ∅ X x (pn.insideEnd i) ∧ G.Reachable ∅ X x (pn.insideEnd j)) := rfl

theorem shoreSubstitutionPetersenAndLift_rfl :
    PetersenNC.SpecGate.shoreSubstitutionPetersenAndLiftStmt =
    (∀ {n m b : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (X : Finset (Fin n)), X.Nonempty → X ≠ Finset.univ → ∀ (pnX : SpecPortNumbering G X b),
    ∀ (Y : Finset (Fin n)), Y.Nonempty → Y ≠ Finset.univ → ∀ (pnY : SpecPortNumbering G Y b),
      specShoreSignature G X pnX = specShoreSignature G Y pnY →
      let G' := specSubstituteShore G X pnX Y pnY
      G'.IsPetersenClass ∧
      (Y.card < X.card → (Finset.univ \ X).card + Y.card < n) ∧
      (∀ M', G'.IsPerfectMatching M' →
        ∃ M, G.IsPerfectMatching M ∧
          (∀ (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}),
            e.val ∈ M ↔ specSubstExtEdge G X Y b e ∈ M') ∧
          (∀ i : Fin b, pnX.ports i ∈ M ↔ specSubstPortEdge G X Y i ∈ M'))) := rfl

theorem figure1LadderSameSignature_rfl :
    PetersenNC.SpecGate.figure1LadderSameSignatureStmt =
    (let Y : Finset (Fin 12) := {0, 1, 6, 7}
  let X : Finset (Fin 12) := {0, 1, 2, 3, 6, 7, 8, 9}
  specPrism6Graph.IsPetersenClass ∧
  Y.card = 4 ∧ X.card = 8 ∧
  ∃ (pnY : SpecPortNumbering specPrism6Graph Y 4) (pnX : SpecPortNumbering specPrism6Graph X 4),
    specShoreSignature specPrism6Graph Y pnY = specShoreSignature specPrism6Graph X pnX) := rfl

theorem disjointFootprintsAvoidDeleted_rfl :
    PetersenNC.SpecGate.disjointFootprintsAvoidDeletedStmt =
    (∀ {n m R : ℕ} (G : Multigraph n m) (C₁ C₂ : Finset (Fin n)) (F₁ F₂ : Finset (Fin m))
    (cert₁ : SpecCycleCert G F₁ R) (cert₂ : SpecCycleCert G F₂ R),
    (∀ e ∈ F₂, G.u e ∈ C₂ ∧ G.v e ∈ C₂) →
    Disjoint (specCertFootprint G C₁ F₁ cert₁) (specCertFootprint G C₂ F₂ cert₂) →
    ∀ e ∈ F₁,
      (∀ f ∈ cert₁.mainWalk e, f ∉ F₂) ∧
      (∀ (j : ℕ), j < (cert₁.mainWalk e).length → ∀ f ∈ cert₁.backupWalk e j, f ∉ F₂)) := rfl

theorem singleCertDeletionBridgeless_rfl :
    PetersenNC.SpecGate.singleCertDeletionBridgelessStmt =
    (∀ {n m R : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (F : Finset (Fin m)), SpecCycleCert G F R →
      G.IsConnectedDrop F ∧ G.IsBridgelessDrop F) := rfl

theorem simultaneousCertDeletionBridgeless_rfl :
    PetersenNC.SpecGate.simultaneousCertDeletionBridgelessStmt =
    (∀ {n m r R : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (C_vs : Fin r → Finset (Fin n)) (F : Fin r → Finset (Fin m))
      (certs : ∀ i : Fin r, SpecCycleCert G (F i) R),
      (∀ i : Fin r, ∀ e ∈ F i, G.u e ∈ C_vs i ∧ G.v e ∈ C_vs i) →
      (∀ i j : Fin r, i ≠ j →
        Disjoint (specCertFootprint G (C_vs i) (F i) (certs i))
                 (specCertFootprint G (C_vs j) (F j) (certs j))) →
      G.IsConnectedDrop (Finset.univ.biUnion F) ∧ G.IsBridgelessDrop (Finset.univ.biUnion F)) := rfl

theorem chainAlternatesAndOddLength_rfl :
    PetersenNC.SpecGate.chainAlternatesAndOddLengthStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (F_tot R_tot : Finset (Fin m)) (V_surv : Finset (Fin n)),
    Disjoint R_tot F_tot →
    G.IsPerfectMatchingOn (Finset.univ \ V_surv) R_tot →
    (∀ v, v ∉ V_surv → ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 2) →
    ∀ ch : SpecDegreeTwoChain G F_tot V_surv,
      (∀ (i : ℕ) (hi : i < ch.edges.length), (ch.edges.get ⟨i, hi⟩ ∈ R_tot) ↔ Odd i) ∧
      Odd ch.edges.length ∧ Even ch.internals.length) := rfl

theorem chainNoLoopAndLiftCoverage_rfl :
    PetersenNC.SpecGate.chainNoLoopAndLiftCoverageStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (F_tot : Finset (Fin m)) (V_surv : Finset (Fin n)),
    G.IsConnectedDrop F_tot → G.IsBridgelessDrop F_tot →
    (∀ v ∈ V_surv, ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 3) →
    (∀ v, v ∉ V_surv → ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 2) →
    ∀ ch : SpecDegreeTwoChain G F_tot V_surv,
      ch.startV ≠ ch.endV ∧
      (Odd ch.edges.length → ∀ used : Bool,
        (∀ e ∈ specLiftChainEdges ch.edges used, e ∈ ch.edges) ∧
        (∀ v ∈ ch.internals,
          ((specLiftChainEdges ch.edges used).filter (fun e => G.incVertex e v)).card = 1) ∧
        ((specLiftChainEdges ch.edges used).filter (fun e => G.incVertex e ch.startV)).card =
          (if used then 1 else 0) ∧
        ((specLiftChainEdges ch.edges used).filter (fun e => G.incVertex e ch.endV)).card =
          (if used then 1 else 0))) := rfl

theorem suppressionMatchingLift_rfl :
    PetersenNC.SpecGate.suppressionMatchingLiftStmt =
    (∀ {n m n' m' : ℕ} (G : Multigraph n m) (H : Multigraph n' m')
    (F_tot : Finset (Fin m)) (V_surv V_cyc : Finset (Fin n)) (R_cyc : Finset (Fin m))
    (vMap : Fin n' ≃ {v : Fin n // v ∈ V_surv})
    (chains : Fin m' → SpecDegreeTwoChain G F_tot V_surv),
    (∀ j : Fin m', (chains j).startV = (vMap (H.u j)).val ∧ (chains j).endV = (vMap (H.v j)).val) →
    (∀ j : Fin m', Odd (chains j).edges.length) →
    (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ → Disjoint (chains j₁).edges.toFinset (chains j₂).edges.toFinset) →
    (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ → Disjoint (chains j₁).internals.toFinset (chains j₂).internals.toFinset) →
    Disjoint V_cyc V_surv →
    (∀ j : Fin m', Disjoint V_cyc (chains j).internals.toFinset) →
    (∀ v : Fin n, v ∉ V_surv → v ∈ V_cyc ∨ ∃ j : Fin m', v ∈ (chains j).internals) →
    G.IsPerfectMatchingOn V_cyc R_cyc →
    Disjoint R_cyc F_tot →
    (∀ j : Fin m', Disjoint R_cyc (chains j).edges.toFinset) →
    ∀ M_H : Finset (Fin m'), H.IsPerfectMatching M_H →
      let M_G := R_cyc ∪ Finset.univ.biUnion fun j : Fin m' =>
        specLiftChainEdges (chains j).edges (decide (j ∈ M_H))
      G.IsPerfectMatching M_G ∧ Disjoint M_G F_tot ∧
      ∀ (j_prot : Fin m') (e_prot : Fin m), (chains j_prot).edges = [e_prot] →
        (e_prot ∈ M_G ↔ j_prot ∈ M_H)) := rfl

theorem petersenEightCycleBothHalvesBridge_rfl :
    PetersenNC.SpecGate.petersenEightCycleBothHalvesBridgeStmt =
    (let vs : List (Fin 10) := [2, 3, 4, 9, 6, 8, 5, 7]
  let es : List (Fin 15) := [2, 3, 9, 12, 13, 14, 10, 7]
  let F0 : Finset (Fin 15) := {2, 9, 13, 10}
  let F1 : Finset (Fin 15) := {3, 12, 14, 7}
  let W0 : Finset (Fin 10) := {0, 3, 4, 5, 8}
  let W1 : Finset (Fin 10) := {0, 4, 5, 7, 9}
  specPetersenGraph.IsPetersenClass ∧
  specPetersenGraph.IsSimpleEvenCycle vs es ∧
  specPetersenGraph.bd W0 \ F0 = {0} ∧
  specPetersenGraph.bd W1 \ F1 = {0} ∧
  specPetersenGraph.IsBridgeDrop F0 0 ∧
  specPetersenGraph.IsBridgeDrop F1 0) := rfl

theorem expanderDecompositionExists_rfl :
    PetersenNC.SpecGate.expanderDecompositionExistsStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (k : ℕ), 1 ≤ k →
    ∀ (s t : ℕ) (W : Finset (Fin n)), W.card ≤ s → W.card ≤ 2 ^ t →
      ∃ P : Finset (Finset (Fin n)),
        (∀ H ∈ P, H.Nonempty) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        P.biUnion id = W ∧
        (∀ H ∈ P, SpecIsExpanderPiece G k H) ∧
        k * (G.internalEdges W \ P.biUnion G.internalEdges).card ≤ W.card * t) := rfl

theorem marksCountBound_rfl :
    PetersenNC.SpecGate.marksCountBoundStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (Z : Finset (Fin n)) (P : Finset (Finset (Fin n))),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.biUnion id = Finset.univ \ Z →
      ((Finset.univ \ Z).filter
        (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card ≤
      3 * Z.card + 2 * (G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges).card) := rfl

theorem noShortEvenCycleDensity_rfl :
    PetersenNC.SpecGate.noShortEvenCycleDensityStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (h : ℕ), 1 ≤ h →
    ∀ (V : Finset (Fin n)), V.card ≤ 2 ^ h →
      (∀ v ∈ V, (G.incEdges v ∩ G.internalEdges V).card ≤ 3) →
      SpecIsSimpleTriangleFreeOn G V →
      SpecHasNoShortEvenCycleOn G V (256 * h) →
      4 * (G.internalEdges V).card ≤ 5 * V.card) := rfl

theorem countingReduction_rfl :
    PetersenNC.SpecGate.countingReductionStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (U : Finset (Fin n)), 4 * (G.internalEdges U).card ≤ 5 * U.card →
      ∀ (zCard dCard L a : ℕ), n - U.card ≤ zCard + dCard + L * a →
        n ≤ 7 * (zCard + dCard + L * a)) := rfl

theorem absorptionProgress_rfl :
    PetersenNC.SpecGate.absorptionProgressStmt =
    (∀ (n zCard bCard dCard L a Q h k : ℕ), 1 ≤ k →
    n ≤ 7 * (zCard + dCard + L * a) →
    k * dCard ≤ 3 * k * zCard + 2 * n * h →
    a ≤ 2 * (Q + 2) * dCard →
    let A := 1 + 2 * L * (Q + 2)
    k * n ≤ 7 * (1 + 3 * A) * k * zCard + 14 * A * n * h ∧
    (28 * A * h ≤ k → n ≤ 14 * (1 + 3 * A) * zCard) ∧
    (28 * A * h ≤ k → zCard ≤ 4 * bCard → n ≤ 56 * (1 + 3 * A) * bCard)) := rfl

theorem expanderFaultTolerantDiameter_rfl :
    PetersenNC.SpecGate.expanderFaultTolerantDiameterStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (H : Finset (Fin n)),
    (∀ v ∈ H, (G.incEdges v ∩ G.internalEdges H).card ≤ 3) →
    ∀ (k h : ℕ), 1 ≤ k → 1 ≤ h →
      SpecIsExpanderPiece G k H → H.card ≤ 2 ^ h →
      ∀ (drop : Finset (Fin m)) (q : ℕ), drop.card ≤ q →
        ∀ x ∈ H, ∀ y ∈ H, G.Reachable drop H x y →
          ∃ ws : List (Fin m), G.IsValidWalk drop H x y ws ∧
            ws.length ≤ 2 * (2 * k * q + 12 * k * h + 2)) := rfl

theorem witnessOrCycleCertificate_rfl :
    PetersenNC.SpecGate.witnessOrCycleCertificateStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (H : Finset (Fin n)),
    (∀ v ∈ H, (G.incEdges v ∩ G.internalEdges H).card ≤ 3) →
    ∀ (k h L : ℕ), 1 ≤ k → 1 ≤ h →
      SpecIsExpanderPiece G k H → H.card ≤ 2 ^ h →
      ∀ (F : Finset (Fin m)), F ⊆ G.internalEdges H → F.card ≤ L →
        (∃ X ⊆ H, (specInducedCut G H X ∩ F).Nonempty ∧ (specInducedCut G H X \ F).card ≤ 1) ∨
        (∀ e ∈ F,
          (∃ ws : List (Fin m), G.IsValidWalk F H (G.u e) (G.v e) ws ∧
            ws.length ≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2)) ∧
          (∀ f ∈ G.internalEdges H,
            ∃ ws : List (Fin m), G.IsValidWalk (insert f F) H (G.u e) (G.v e) ws ∧
              ws.length ≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2)))) := rfl

theorem lemNestDifferentCycles_rfl :
    PetersenNC.SpecGate.lemNestDifferentCyclesStmt =
    (∀ {n m L_bound k K : ℕ} (G : Multigraph n m) (H : Finset (Fin n)) (root : Fin n),
    SpecIsExpanderPiece G k H →
    (∀ F : Finset (Fin m), F.card ≤ L_bound / 2 → k * (F.card + 1) ≤ K) →
    ∀ (Vi Vj : Finset (Fin n)) (Fi Fj : Finset (Fin m)),
      Vi ⊆ H → Vj ⊆ H →
      Fi ⊆ G.internalEdges Vi → Fj ⊆ G.internalEdges Vj →
      Fi.card ≤ L_bound / 2 → Fj.card ≤ L_bound / 2 →
      Disjoint Vi Vj →
      ∀ (X Y : Finset (Fin n)),
        SpecIsChosenWitness G H K root Fi X →
        SpecIsChosenWitness G H K root Fj Y →
        (Vj ⊆ X ∨ Disjoint Vj X) →
        (Vi ⊆ Y ∨ Disjoint Vi Y) →
        (Vj ⊆ X → Y ⊂ X) ∧ (¬ Vj ⊆ X → ¬ Vi ⊆ Y → Disjoint X Y)) := rfl

theorem attachmentDensityBound_rfl :
    PetersenNC.SpecGate.attachmentDensityBoundStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (U V_C : Finset (Fin n)), Disjoint U V_C →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      3 * U.card = 2 * (G.internalEdges U).card + (G.edgesBetween U V_C).card +
        (G.bd U \ G.edgesBetween U V_C).card ∧
      U.card ≤ 2 * ((G.edgesBetween U V_C).card + (G.bd U \ G.edgesBetween U V_C).card)) := rfl

theorem attachmentEndsDistinct_rfl :
    PetersenNC.SpecGate.attachmentEndsDistinctStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (vs : List (Fin n)) (es : List (Fin m)), G.IsSimpleCycle vs es →
      ∀ (U : Finset (Fin n)), Disjoint U vs.toFinset →
        (∀ e₁ ∈ G.edgesBetween U vs.toFinset, ∀ e₂ ∈ G.edgesBetween U vs.toFinset,
          ∀ c ∈ vs.toFinset, G.incVertex e₁ c → G.incVertex e₂ c → e₁ = e₂) ∧
        (G.edgesBetween U vs.toFinset).card ≤ es.length) := rfl

theorem threeCloseAttachmentsImpossible_rfl :
    PetersenNC.SpecGate.threeCloseAttachmentsImpossibleStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (W U : Finset (Fin n))
    (vs : List (Fin n)) (es : List (Fin m)),
    G.IsSimpleEvenCycle vs es →
    (∀ v ∈ vs, v ∈ W) → U ⊆ W → Disjoint U vs.toFinset →
    SpecHasNoShortEvenCycleOn G W (es.length - 1) →
    ∀ r : ℕ, 2 * r + 4 < es.length →
      ∀ (a : Fin 3 → Fin n) (e : Fin 3 → Fin m) (pos : Fin 3 → Fin vs.length) (depth : Fin 3 → ℕ),
        Function.Injective pos → Function.Injective e →
        (∀ k : Fin 3, G.joins (e k) (vs.get (pos k)) (a k)) →
        (∀ p q : Fin 3, p ≠ q →
          ∃ (pv : List (Fin n)) (pe : List (Fin m)) (_hlen : pv.length = pe.length + 1),
            pv.Nodup ∧ pe.Nodup ∧ (∀ v ∈ pv, v ∈ U) ∧
            pv.get ⟨0, by omega⟩ = a p ∧ pv.get ⟨pe.length, by omega⟩ = a q ∧
            (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) ∧
            pe.length ≤ r ∧ Even (pe.length + depth p + depth q)) →
        False) := rfl

theorem cyclicGapAveragingAndEqGaps_rfl :
    PetersenNC.SpecGate.cyclicGapAveragingAndEqGapsStmt =
    ((∀ (t S : ℕ) (ht : 3 ≤ t) (g : Fin t → ℕ), (∑ k : Fin t, g k) ≤ S →
    ∃ k : Fin t, g k + g ⟨(k.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ≤ 2 * S / t) ∧
  (∀ (p t b : ℕ), b ≤ 2 → 3 ≤ t → p ≤ 2 * (t + b) → 4 * (p - 1) / t ≤ 12)) := rfl

theorem largeCycleAtMostTwoAttachments_rfl :
    PetersenNC.SpecGate.largeCycleAtMostTwoAttachmentsStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W U : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 32 ≤ es.length →
      (∀ v ∈ vs, v ∈ W) → U ⊆ W → Disjoint U vs.toFinset →
      SpecHasNoShortEvenCycleOn G W (es.length - 1) →
      U.Nonempty → (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 2 →
      (G.edgesBetween U vs.toFinset).card ≤ 2) := rfl

theorem shortExtPathAndAtMostOne_rfl :
    PetersenNC.SpecGate.shortExtPathAndAtMostOneStmt =
    ((∀ {n m : ℕ} (G : Multigraph n m) (W : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
    G.IsSimpleEvenCycle vs es → 8 ≤ es.length →
    (∀ v ∈ vs, v ∈ W) → SpecIsSimpleTriangleFreeOn G W →
    SpecHasNoShortEvenCycleOn G W (es.length - 1) →
    ∀ P : SpecShortExtPath G W vs es,
      Odd (P.edges.length + P.ia.val + P.ib.val) ∧
      P.edges.length < (P.ib.val + es.length - P.ia.val) % es.length ∧
      P.edges.length < (P.ia.val + es.length - P.ib.val) % es.length) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 10 ≤ es.length →
      (∀ v ∈ vs, v ∈ W) → SpecIsSimpleTriangleFreeOn G W →
      SpecHasNoShortEvenCycleOn G W (es.length - 1) →
      ∀ P₁ P₂ : SpecShortExtPath G W vs es, P₁.edges.toFinset ≠ P₂.edges.toFinset → False)) := rfl

theorem lemOneExteriorEdge_rfl :
    PetersenNC.SpecGate.lemOneExteriorEdgeStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W U : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 10 ≤ es.length →
      (∀ v ∈ vs, v ∈ W) → U ⊆ W → Disjoint U vs.toFinset →
      SpecIsSimpleTriangleFreeOn G W →
      SpecHasNoShortEvenCycleOn G W (es.length - 1) →
      U.Nonempty → (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      SpecHasNoShortEvenCycleOn G U 64 →
      (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 1 →
      ((G.bd U).card ≤ 3 → U.card = 1) →
      U.card = 1 ∧ (G.edgesBetween U vs.toFinset).card = 2 ∧
      (G.bd U \ G.edgesBetween U vs.toFinset).card = 1) := rfl

theorem simpleCycleCutEven_rfl :
    PetersenNC.SpecGate.simpleCycleCutEvenStmt =
    (∀ {n m : ℕ} (G : Multigraph n m) (vs : List (Fin n)) (es : List (Fin m)),
    G.IsSimpleCycle vs es → ∀ X : Finset (Fin n), Even (es.toFinset ∩ G.bd X).card) := rfl

theorem cleanWitnessTGeF_rfl :
    PetersenNC.SpecGate.cleanWitnessTGeFStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (vs : List (Fin n)) (es : List (Fin m)), G.IsSimpleEvenCycle vs es →
      ∀ (parity : Bool) (X : Finset (Fin n)),
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        ((G.bd X).card ≤ 3 → X.card = 1) →
        4 ≤ (G.bd X).card ∧
        3 ≤ (G.bd X ∩ Multigraph.altHalf es parity).card ∧
        (G.bd X ∩ Multigraph.altHalf es parity).card ≤ (X ∩ vs.toFinset).card ∧
        (G.bd X ∩ Multigraph.altHalf es parity).card ≤ es.length / 2) := rfl

theorem markForcingLen4And6_rfl :
    PetersenNC.SpecGate.markForcingLen4And6Stmt =
    ((∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (vs : List (Fin n)) (es : List (Fin m)), G.IsSimpleEvenCycle vs es → es.length = 4 →
      ∀ (parity : Bool) (X : Finset (Fin n)),
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        ((G.bd X).card ≤ 3 → X.card = 1) → False) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → es.length = 6 → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W 5 →
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        (∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card) →
        (∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) → False)) := rfl

theorem markForcingLen8_rfl :
    PetersenNC.SpecGate.markForcingLen8Stmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → es.length = 8 → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W 7 →
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        (∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card) →
        (∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), SpecHasNoShortEvenCycleOn G U 10) → False) := rfl

theorem markForcingLenGe10_rfl :
    PetersenNC.SpecGate.markForcingLenGe10Stmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 10 ≤ es.length → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W (es.length - 1) →
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        (∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), SpecHasNoShortEvenCycleOn G U 64) → False) := rfl

theorem everyMinimalCleanWitnessHasMark_rfl :
    PetersenNC.SpecGate.everyMinimalCleanWitnessHasMarkStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X D : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W (es.length - 1) →
        (Disjoint X D → (G.bd X \ Multigraph.altHalf es parity).card ≤ 1) →
        (Disjoint X D → ∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card) →
        (Disjoint X D → ∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) →
        (Disjoint X D → ∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
        (Disjoint X D → ∀ U ∈ G.components ∅ (X \ vs.toFinset), SpecHasNoShortEvenCycleOn G U 64) →
        (X ∩ D).Nonempty) := rfl

theorem laminarNonemptyCardLe_rfl :
    PetersenNC.SpecGate.laminarNonemptyCardLeStmt =
    (∀ {α : Type} [DecidableEq α] (D : Finset α) (ℱ : Finset (Finset α)),
    (∀ S ∈ ℱ, S ⊆ D) → (∀ S ∈ ℱ, S.Nonempty) → IsLaminar ℱ → ℱ.card ≤ 2 * D.card) := rfl

theorem witnessMarkUnionsLaminarAndSame_rfl :
    PetersenNC.SpecGate.witnessMarkUnionsLaminarAndSameStmt =
    (∀ {n a : ℕ} (D : Finset (Fin n)) (X0 X1 : Fin a → Finset (Fin n)),
    (∀ i, (X0 i ∩ D).Nonempty) →
    (∀ i, (X1 i ∩ D).Nonempty) →
    (∀ i j : Fin a, i ≠ j → ((X0 i ∪ X1 i) ∩ (X0 j ∪ X1 j)).Nonempty →
      ((∀ s : Bool, let Xs := if s then X1 i else X0 i; (X0 j ∪ X1 j ⊂ Xs) ∨ Disjoint (X0 j ∪ X1 j) Xs) ∧
       ((X0 j ∪ X1 j ⊂ X0 i) ∨ (X0 j ∪ X1 j ⊂ X1 i))) ∨
      ((∀ s : Bool, let Xs := if s then X1 j else X0 j; (X0 i ∪ X1 i ⊂ Xs) ∨ Disjoint (X0 i ∪ X1 i) Xs) ∧
       ((X0 i ∪ X1 i ⊂ X0 j) ∨ (X0 i ∪ X1 i ⊂ X1 j)))) →
    let A (i : Fin a) := (X0 i ∩ D) ∪ (X1 i ∩ D)
    let ℱ : Finset (Finset (Fin n)) := Finset.univ.image A
    IsLaminar ℱ ∧ ℱ.card ≤ 2 * D.card ∧
    (∀ S ∈ ℱ,
      let grp := Finset.univ.filter (fun i : Fin a => A i = S)
      (∀ i ∈ grp, ∀ j ∈ grp, i ≠ j →
        ((X0 i ∪ X1 i ⊂ X0 j) ∧ (X0 i ∪ X1 i ⊂ X1 j)) ∨
        ((X0 j ∪ X1 j ⊂ X0 i) ∧ (X0 j ∪ X1 j ⊂ X1 i))) ∧
      (∀ i ∈ grp, ∀ j ∈ grp, (X0 j ∪ X1 j).card < (X0 i ∪ X1 i).card →
        X0 i ∩ D = S ∧ X1 i ∩ D = S ∧ X0 j ⊂ X0 i))) := rfl

theorem boundedInterfaceLe19_rfl :
    PetersenNC.SpecGate.boundedInterfaceLe19Stmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (H W_avail X0 X1 : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → X0 ⊆ H → X1 ⊆ H →
      (∀ v ∈ vs, v ∈ W_avail) → symmDiff X0 X1 ⊆ W_avail →
      SpecIsSimpleTriangleFreeOn G W_avail →
      SpecHasNoShortEvenCycleOn G W_avail (es.length - 1) →
      (specInducedCut G H X0 \ Multigraph.altHalf es false).card ≤ 1 →
      (specInducedCut G H X1 \ Multigraph.altHalf es true).card ≤ 1 →
      specInducedCut G H (symmDiff X0 X1) = G.bd (symmDiff X0 X1) →
      (∀ U ∈ G.components ∅ (symmDiff X0 X1 \ vs.toFinset), 3 ≤ (G.bd U).card) →
      (∀ U ∈ G.components ∅ (symmDiff X0 X1 \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
      (specInducedCut G H X0).card ≤ 19 ∧ (specInducedCut G H X1).card ≤ 19) := rfl

theorem layerPigeonholeAndLemProgress_rfl :
    PetersenNC.SpecGate.layerPigeonholeAndLemProgressStmt =
    ((∀ {n m r b0 : ℕ} (G : Multigraph n m) (Z : Fin r → Finset (Fin n)),
    (∀ i j : Fin r, i.val < j.val → (Z i).card < (Z j).card) →
    (∀ i : Fin r, 1 ≤ (G.bd (Z i)).card ∧ (G.bd (Z i)).card ≤ b0) →
    (∀ (i j : Fin r) (b : ℕ) (pnI : SpecPortNumbering G (Z i) b) (pnJ : SpecPortNumbering G (Z j) b),
      1 ≤ b → b ≤ b0 → (Z i).card < (Z j).card →
      specShoreSignature G (Z i) pnI ≠ specShoreSignature G (Z j) pnJ) →
    r ≤ Q_bound b0) ∧
  (∀ {n a b0 : ℕ} (D : Finset (Fin n)) (A : Fin a → Finset (Fin n)),
    IsLaminar (Finset.univ.image A) → (∀ i, A i ⊆ D) → (∀ i, (A i).Nonempty) →
    (∀ S ∈ Finset.univ.image A, (Finset.univ.filter (fun i : Fin a => A i = S)).card ≤ Q_bound b0 + 2) →
    a ≤ 2 * (Q_bound b0 + 2) * D.card) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (Z U : Finset (Fin n)) (P : Finset (Finset (Fin n))),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.biUnion id = Finset.univ \ Z →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      ∀ (h k L a bCard : ℕ), 1 ≤ k →
        k * (G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges).card ≤ n * h →
        Z.card ≤ 4 * bCard →
        n - U.card ≤ Z.card +
          ((Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card + L * a →
        a ≤ 2 * (Q_bound b0_param + 2) *
          ((Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card →
        28 * (1 + 2 * L * (Q_bound b0_param + 2)) * h ≤ k →
        n ≤ 56 * (1 + 3 * (1 + 2 * L * (Q_bound b0_param + 2))) * bCard)) := rfl

theorem parallelNCRoundAndTreeDepth_rfl :
    PetersenNC.SpecGate.parallelNCRoundAndTreeDepthStmt =
    ((∀ (D : ℕ), 1 ≤ D → ∀ (M : ℕ → ℕ), (∀ t, D * M (t + 1) ≤ (D - 1) * M t) →
    M (D * (Nat.log 2 (M 0) + 1)) = 0) ∧
  (∀ (N : ℕ → ℕ), (∀ t, 5 * N (t + 1) ≤ 4 * N t) →
    N (5 * (Nat.log 2 (N 0) + 1)) = 0)) := rfl

theorem continuousResidueMarginalsAndPairwise_rfl :
    PetersenNC.SpecGate.continuousResidueMarginalsAndPairwiseStmt =
    ((∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ i : ℕ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, specResidueBitR q i x y = q) ∧
  (∀ (q₁ q₂ : ℝ), 0 ≤ q₁ → q₁ ≤ 1 → 0 ≤ q₂ → q₂ ≤ 1 → ∀ {i j : ℕ}, i ≠ j →
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      specResidueBitR q₁ i x y * specResidueBitR q₂ j x y = q₁ * q₂)) := rfl

theorem continuousQuadraticExpectation_rfl :
    PetersenNC.SpecGate.continuousQuadraticExpectationStmt =
    (∀ {r : ℕ} (Q : SpecQuadForm r) (q : Fin r → ℝ),
    (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Q.eval (fun i => specResidueBitR (q i) i.val x y) = Q.eval q) := rfl

theorem divisionFreeResidueTest_rfl :
    PetersenNC.SpecGate.divisionFreeResidueTestStmt =
    (∀ {r : ℕ} (i : Fin r) (x y q : ℝ),
    0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 ≤ q → q ≤ 1 →
    (Int.fract (y + ((i.val + 1 : ℕ) : ℝ) * x) < q ↔
      ∃ k : ℕ, k ≤ r + 1 ∧
        (k : ℝ) ≤ y + ((i.val + 1 : ℕ) : ℝ) * x ∧
        y + ((i.val + 1 : ℕ) : ℝ) * x < (k : ℝ) + q)) := rfl

theorem commonDenomClearing_rfl :
    PetersenNC.SpecGate.commonDenomClearingStmt =
    (∀ {r : ℕ} (D : Fin r → ℚ), (∀ i, D i ≠ 0) →
    ∀ (a : Fin r → ℚ) (b : Fin r → Fin r → ℚ),
      let prodD : ℚ := ∏ k : Fin r, D k
      let Delta : ℚ := ∏ k : Fin r, (D k) ^ 2
      let P : Fin r → ℚ := fun i => ∏ j ∈ Finset.univ.erase i, D j
      Delta * ((∑ i : Fin r, a i / D i) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          b i j / (D i * D j)) =
      (∑ i : Fin r, a i * (P i * prodD)) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          b i j * (P i * P j)) := rfl

theorem residueBitConstantOnSegment_rfl :
    PetersenNC.SpecGate.residueBitConstantOnSegmentStmt =
    (∀ {r : ℕ} (q : Fin r → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∀ (x₁ y₁ x₂ y₂ : ℝ),
      (0 < x₁ ∧ x₁ < 1) → (0 < y₁ ∧ y₁ < 1) →
      (0 < x₂ ∧ x₂ < 1) → (0 < y₂ ∧ y₂ < 1) →
      (∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        let xt := (1 - t) * x₁ + t * x₂
        let yt := (1 - t) * y₁ + t * y₂
        ∀ (i : Fin r) (j : ℕ), j ≤ r + 1 →
          yt + ((i.val + 1 : ℕ) : ℝ) * xt ≠ (j : ℝ) ∧
          yt + ((i.val + 1 : ℕ) : ℝ) * xt ≠ (j : ℝ) + q i) →
      ∀ i : Fin r, specResidueBitR (q i) i.val x₁ y₁ = specResidueBitR (q i) i.val x₂ y₂) := rfl

theorem existsSampleAttainingExpectation_rfl :
    PetersenNC.SpecGate.existsSampleAttainingExpectationStmt =
    (∀ {r : ℕ} (Q : SpecQuadForm r) (q : Fin r → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∀ {C : Type} [DecidableEq C] (cells : Finset C) (area : C → ℝ) (mid : C → ℝ × ℝ),
      (∀ c ∈ cells, 0 < area c) →
      (∑ c ∈ cells, area c = 1) →
      (∑ c ∈ cells, area c * Q.eval (fun i => specResidueBitR (q i) i.val (mid c).1 (mid c).2) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Q.eval (fun i => specResidueBitR (q i) i.val x y)) →
      ∃ c ∈ cells, Q.eval q ≤ Q.eval (fun i => specResidueBitR (q i) i.val (mid c).1 (mid c).2)) := rfl

theorem exclusionIncidenceIdentities_rfl :
    PetersenNC.SpecGate.exclusionIncidenceIdentitiesStmt =
    (∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (i v : Fin u),
    specCountInc desc fp B pref i + specCountAvoid desc fp B pref {i} =
      specCountAvoid desc fp B pref ∅ ∧
    specCountIncPair desc fp B pref i v + specCountAvoid desc fp B pref {i} +
      specCountAvoid desc fp B pref {v} =
      specCountAvoid desc fp B pref ∅ + specCountAvoid desc fp B pref {i, v}) := rfl

theorem packingLoadBound_rfl :
    PetersenNC.SpecGate.packingLoadBoundStmt =
    (∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (b d0 : ℕ), 0 < d0 →
    (∀ s ∈ desc, (fp s).card ≤ b) →
    (∀ v : Fin u, specCountInc desc fp B [] v ≤ d0) →
    ∀ I : Finset (Fin u), (∀ i ∈ I, d0 ≤ 2 * specCountInc desc fp B [] i) →
      ∀ v : Fin u,
        ∑ i ∈ I, (specCountIncPair desc fp B [] i v : ℚ) / (specCountInc desc fp B [] i : ℚ) ≤
          2 * (b : ℚ)) := rfl

theorem thinningSurvivalAndExpectedScore_rfl :
    PetersenNC.SpecGate.thinningSurvivalAndExpectedScoreStmt =
    ((∀ {u : ℕ} (I : Finset (Fin u)) (U : Fin u → Finset (Fin u)),
    let Active := I.filter (fun i => (U i).Nonempty)
    let Keep := Active.filter (fun i => ∀ j ∈ I, j ≠ i → Disjoint (U i) (U j))
    let overlap : ℕ :=
      ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val), (U i ∩ U j).card
    (Active.card : ℤ) - 2 * (overlap : ℤ) ≤ (Keep.card : ℤ)) ∧
  (∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (b d0 : ℕ), 1 ≤ b → 0 < d0 →
    (∀ s ∈ desc, (fp s).card ≤ b) →
    (∀ v : Fin u, specCountInc desc fp B [] v ≤ d0) →
    ∀ I : Finset (Fin u), (∀ i ∈ I, d0 ≤ 2 * specCountInc desc fp B [] i) →
      let rho : ℚ := 1 / (4 * (b : ℚ) ^ 2)
      let p_mem : Fin u → Fin u → ℚ := fun i v =>
        (specCountIncPair desc fp B [] i v : ℚ) / (specCountInc desc fp B [] i : ℚ)
      let expS : ℚ :=
        (∑ _i ∈ I, rho) -
        2 * (∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val),
          rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v))
      (I.card : ℚ) / (8 * (b : ℚ) ^ 2) ≤ expS)) := rfl

theorem bitFixingNonzeroBranch_rfl :
    PetersenNC.SpecGate.bitFixingNonzeroBranchStmt =
    (∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (s : List Bool) (i : Fin u),
    (∀ t ∈ desc, s.length < t.length) →
    0 < specCountInc desc fp B s i →
    ∀ bit : Bool,
      (specCountInc desc fp B (s ++ [true]) i = 0 → bit = false) →
      (specCountInc desc fp B (s ++ [true]) i = specCountInc desc fp B s i → bit = true) →
      0 < specCountInc desc fp B (s ++ [bit]) i) := rfl

theorem weightedWalkDPAndK4Witness_rfl :
    PetersenNC.SpecGate.weightedWalkDPAndK4WitnessStmt =
    ((∀ {n m : ℕ} (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool) (wgt : ℕ → Fin m → ℕ)
    (start : Fin n) (len : ℕ) (w : Fin n),
    specWeightedWalkDP G allowStep wgt start len w =
      ((specAllowedWalksList G allowStep start len w).map (specWalkWeightSnoc wgt len)).sum) ∧
  (specK4Graph.IsPetersenClass ∧ specK4JointCertCount 2 = 2 ∧ specK4JointCertCount 4 = 2080)) := rfl

theorem misGoodDegreeSum_rfl :
    PetersenNC.SpecGate.misGoodDegreeSumStmt =
    (∀ {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)), 0 < G.activeEdgeSum V →
    let M := G.activeEdgeSum V / 2
    2 * M = G.activeEdgeSum V ∧
    2 * (∑ v ∈ V.filter (fun v => ¬ G.isGood V v), G.curDeg V v) < 3 * M ∧
    M < 2 * (∑ v ∈ V.filter (fun v => G.isGood V v), G.curDeg V v)) := rfl

theorem misPrefixWeightWindow_rfl :
    PetersenNC.SpecGate.misPrefixWeightWindowStmt =
    (∀ ws : List ℚ, (∀ w ∈ ws, w ≤ 1 / 8) → (1 : ℚ) / 24 ≤ ws.sum →
    ∃ k ≤ ws.length, (1 : ℚ) / 24 ≤ (ws.take k).sum ∧ (ws.take k).sum ≤ 1 / 6) := rfl

theorem misEstimatorLeIndicator_rfl :
    PetersenNC.SpecGate.misEstimatorLeIndicatorStmt =
    (∀ {n : ℕ} (G : SpecMISGraph n) (V A : Finset (Fin n)) (Z : Fin n → ℕ),
    (∀ u, Z u = 0 ∨ Z u = 1) →
    let survives : Fin n → Prop := fun u => Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0
    let pairSum : ℤ :=
      ∑ u ∈ A, ∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)
    let conflictSum : ℤ :=
      ∑ u ∈ A, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ)
    (∑ u ∈ A, (Z u : ℤ)) - pairSum - conflictSum ≤ if ∃ u ∈ A, survives u then 1 else 0) := rfl

theorem misExpectedProgress_rfl :
    PetersenNC.SpecGate.misExpectedProgressStmt =
    (∀ {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)),
    (∀ v ∈ V, 0 < G.curDeg V v) →
    ∀ A : Fin n → Finset (Fin n),
      (∀ v ∈ V, A v ⊆ V) →
      (∀ v ∈ V, G.isGood V v →
        let p : Fin n → ℝ := fun u => 1 / (8 * (G.curDeg V u : ℝ))
        (1 : ℝ) / 24 ≤ (∑ u ∈ A v, p u) ∧ (∑ u ∈ A v, p u) ≤ 1 / 6) →
      0 < G.activeEdgeSum V →
      let p : Fin n → ℝ := fun u => 1 / (8 * (G.curDeg V u : ℝ))
      let expH : Fin n → ℝ := fun v =>
        (∑ u ∈ A v, p u) -
        (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) -
        (∑ u ∈ A v, ∑ w ∈ G.higher V u, p u * p w)
      (∀ v ∈ V, G.isGood V v → (1 : ℝ) / 32 ≤ expH v) ∧
      ((G.activeEdgeSum V / 2 : ℕ) : ℝ) / 64 ≤
        ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ) * expH v) := rfl

theorem misRoundIndependenceAndDecay_rfl :
    PetersenNC.SpecGate.misRoundIndependenceAndDecayStmt =
    ((∀ {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (A : Fin n → Finset (Fin n)),
    (∀ v ∈ V, A v ⊆ G.nbhd V v) →
    ∀ Z : Fin n → ℕ, (∀ u, Z u = 0 ∨ Z u = 1) →
      (let H : Fin n → ℤ := fun v =>
        (∑ u ∈ A v, (Z u : ℤ)) -
        (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) -
        (∑ u ∈ A v, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ))
       ((G.activeEdgeSum V / 2 : ℕ) : ℤ) ≤
        64 * ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℤ) * H v) →
      let S := V.filter (fun u => Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0)
      let rem := V.filter (fun v => v ∈ S ∨ ∃ u ∈ S, u ∈ G.adj v)
      let V' := V \ rem
      (∀ u ∈ S, ∀ w ∈ S, w ∉ G.adj u) ∧
      128 * (G.activeEdgeSum V' / 2) ≤ 127 * (G.activeEdgeSum V / 2)) ∧
  (2 * (127 : ℕ) ^ 128 < 128 ^ 128)) := rfl

theorem threeCutUncrossingExact_rfl :
    PetersenNC.SpecGate.threeCutUncrossingExactStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ {u : Fin n} {S T : Finset (Fin n)},
      u ∉ S → u ∉ T → (G.bd S).card = 3 → (G.bd T).card = 3 → Crosses S T →
      let (U, W) := specUncrossPair S T
      u ∉ U ∧ u ∉ W ∧ (G.bd U).card = 3 ∧ (G.bd W).card = 3 ∧
      (∀ e : Fin m,
        (if e ∈ G.bd S then (1 : ℤ) else 0) + (if e ∈ G.bd T then 1 else 0) =
        (if e ∈ G.bd U then 1 else 0) + (if e ∈ G.bd W then 1 else 0)) ∧
      (∀ x : Fin m → ℤ, G.cutSumZ S x + G.cutSumZ T x = G.cutSumZ U x + G.cutSumZ W x)) := rfl

theorem uncrossingReducesCrossings_rfl :
    PetersenNC.SpecGate.uncrossingReducesCrossingsStmt =
    (∀ {α : Type} [DecidableEq α] (L : Finset (Finset α)), IsLaminar L →
    ∀ (S T : Finset α), T ∈ L → Crosses S T →
      let U := if Odd (S ∩ T).card then S ∩ T else S \ T
      let W := if Odd (S ∩ T).card then S ∪ T else T \ S
      (L.filter (Crosses U)).card < (L.filter (Crosses S)).card ∧
      (L.filter (Crosses W)).card < (L.filter (Crosses S)).card) := rfl

theorem laminarCutEquationSpan_rfl :
    PetersenNC.SpecGate.laminarCutEquationSpanStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (u : Fin n) (L : Finset (Finset (Fin n))),
      IsLaminar L →
      (∀ T ∈ L, u ∉ T ∧ (G.bd T).card = 3) →
      (∀ S : Finset (Fin n), u ∉ S → (G.bd S).card = 3 → (∀ T ∈ L, Compatible S T) → S ∈ L) →
      ∀ (x : Fin m → ℤ), (∀ T ∈ L, G.cutSumZ T x = 1) →
        ∀ S : Finset (Fin n), (G.bd S).card = 3 → G.cutSumZ S x = 1) := rfl

theorem blockQuotientAndLaminarLift_rfl :
    PetersenNC.SpecGate.blockQuotientAndLaminarLiftStmt =
    ((∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (blocks : Finset (Finset (Fin n))),
      (∀ x : Fin n, ∃! B ∈ blocks, x ∈ B) →
      (∀ B ∈ blocks, B.Nonempty) →
      (∀ B ∈ blocks, (G.bd B).card = 3) →
      ∀ e_req : Fin m, (∀ B ∈ blocks, ¬ (G.u e_req ∈ B ∧ G.v e_req ∈ B)) →
        ∃ M_cross : Finset (Fin m),
          (∀ e ∈ M_cross, ∀ B ∈ blocks, ¬ (G.u e ∈ B ∧ G.v e ∈ B)) ∧
          e_req ∈ M_cross ∧ ∀ B ∈ blocks, (M_cross ∩ G.bd B).card = 1) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (T_fam : Finset (Finset (Fin n))),
      IsLaminar T_fam →
      (∀ x : Fin n, ({x} : Finset (Fin n)) ∈ T_fam) →
      (∀ X ∈ T_fam, X ≠ Finset.univ → X.Nonempty ∧ (G.bd X).card = 3) →
      ∀ (X : Finset (Fin n)), X ∈ T_fam → X ≠ Finset.univ →
        ∀ (p : Fin m), p ∈ G.bd X →
          ∃ M_X : Finset (Fin m),
            M_X ⊆ G.internalEdges X ∧
            (∀ x ∈ X, ((insert p M_X).filter (fun e => G.incVertex e x)).card = 1) ∧
            (∀ T ∈ T_fam, T ⊆ X → ((insert p M_X) ∩ G.bd T).card = 1))) := rfl

theorem theorem1UnconditionalWSPMPrescribedAndForbidden_rfl :
    PetersenNC.SpecGate.theorem1UnconditionalWSPMPrescribedAndForbiddenStmt =
    (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ e₀ : Fin m,
      (∃ M : Finset (Fin m), G.IsWSPM M ∧ e₀ ∈ M) ∧
      (∃ M : Finset (Fin m), G.IsWSPM M ∧ e₀ ∉ M)) := rfl

theorem crossingMultigraphWSPMWitness_rfl :
    PetersenNC.SpecGate.crossingMultigraphWSPMWitnessStmt =
    (let S : Finset (Fin 10) := {1, 2, 3}
  let T : Finset (Fin 10) := {1, 4, 5}
  let M : Finset (Fin 15) := {2, 3, 4, 9, 13}
  specCrossingMultigraph.IsPetersenClass ∧
  (specCrossingMultigraph.bd S).card = 3 ∧
  (specCrossingMultigraph.bd T).card = 3 ∧
  Crosses S T ∧
  specCrossingMultigraph.IsWSPM M) := rfl

/-! ### Master Conjunction Bundle (`verified_bundle`) -/

theorem verified_bundle :
    PetersenNC.SpecGate.cubicCutParityStmt ∧
    PetersenNC.SpecGate.cutSubmodularPosimodularStmt ∧
    PetersenNC.SpecGate.petersenClassCutGeTwoStmt ∧
    PetersenNC.SpecGate.isPetersenClassCompSoundStmt ∧
    PetersenNC.SpecGate.perfectMatchingTwoThreeCutStmt ∧
    PetersenNC.SpecGate.tutteBergeMultigraphStmt ∧
    PetersenNC.SpecGate.tutteSufficiencyMultigraphStmt ∧
    PetersenNC.SpecGate.petersenPrescribedEdgeStmt ∧
    PetersenNC.SpecGate.petersenForbiddenEdgeStmt ∧
    PetersenNC.SpecGate.threePortTutteAndLiftStmt ∧
    PetersenNC.SpecGate.twoPortBothPatternsExistStmt ∧
    PetersenNC.SpecGate.signatureCardEqStmt ∧
    PetersenNC.SpecGate.noPortlessComponentStmt ∧
    PetersenNC.SpecGate.componentHitsTwoPortsStmt ∧
    PetersenNC.SpecGate.shoreSubstitutionPetersenAndLiftStmt ∧
    PetersenNC.SpecGate.figure1LadderSameSignatureStmt ∧
    PetersenNC.SpecGate.disjointFootprintsAvoidDeletedStmt ∧
    PetersenNC.SpecGate.singleCertDeletionBridgelessStmt ∧
    PetersenNC.SpecGate.simultaneousCertDeletionBridgelessStmt ∧
    PetersenNC.SpecGate.chainAlternatesAndOddLengthStmt ∧
    PetersenNC.SpecGate.chainNoLoopAndLiftCoverageStmt ∧
    PetersenNC.SpecGate.suppressionMatchingLiftStmt ∧
    PetersenNC.SpecGate.petersenEightCycleBothHalvesBridgeStmt ∧
    PetersenNC.SpecGate.expanderDecompositionExistsStmt ∧
    PetersenNC.SpecGate.marksCountBoundStmt ∧
    PetersenNC.SpecGate.noShortEvenCycleDensityStmt ∧
    PetersenNC.SpecGate.countingReductionStmt ∧
    PetersenNC.SpecGate.absorptionProgressStmt ∧
    PetersenNC.SpecGate.expanderFaultTolerantDiameterStmt ∧
    PetersenNC.SpecGate.witnessOrCycleCertificateStmt ∧
    PetersenNC.SpecGate.lemNestDifferentCyclesStmt ∧
    PetersenNC.SpecGate.attachmentDensityBoundStmt ∧
    PetersenNC.SpecGate.attachmentEndsDistinctStmt ∧
    PetersenNC.SpecGate.threeCloseAttachmentsImpossibleStmt ∧
    PetersenNC.SpecGate.cyclicGapAveragingAndEqGapsStmt ∧
    PetersenNC.SpecGate.largeCycleAtMostTwoAttachmentsStmt ∧
    PetersenNC.SpecGate.shortExtPathAndAtMostOneStmt ∧
    PetersenNC.SpecGate.lemOneExteriorEdgeStmt ∧
    PetersenNC.SpecGate.simpleCycleCutEvenStmt ∧
    PetersenNC.SpecGate.cleanWitnessTGeFStmt ∧
    PetersenNC.SpecGate.markForcingLen4And6Stmt ∧
    PetersenNC.SpecGate.markForcingLen8Stmt ∧
    PetersenNC.SpecGate.markForcingLenGe10Stmt ∧
    PetersenNC.SpecGate.everyMinimalCleanWitnessHasMarkStmt ∧
    PetersenNC.SpecGate.laminarNonemptyCardLeStmt ∧
    PetersenNC.SpecGate.witnessMarkUnionsLaminarAndSameStmt ∧
    PetersenNC.SpecGate.boundedInterfaceLe19Stmt ∧
    PetersenNC.SpecGate.layerPigeonholeAndLemProgressStmt ∧
    PetersenNC.SpecGate.parallelNCRoundAndTreeDepthStmt ∧
    PetersenNC.SpecGate.continuousResidueMarginalsAndPairwiseStmt ∧
    PetersenNC.SpecGate.continuousQuadraticExpectationStmt ∧
    PetersenNC.SpecGate.divisionFreeResidueTestStmt ∧
    PetersenNC.SpecGate.commonDenomClearingStmt ∧
    PetersenNC.SpecGate.residueBitConstantOnSegmentStmt ∧
    PetersenNC.SpecGate.existsSampleAttainingExpectationStmt ∧
    PetersenNC.SpecGate.exclusionIncidenceIdentitiesStmt ∧
    PetersenNC.SpecGate.packingLoadBoundStmt ∧
    PetersenNC.SpecGate.thinningSurvivalAndExpectedScoreStmt ∧
    PetersenNC.SpecGate.bitFixingNonzeroBranchStmt ∧
    PetersenNC.SpecGate.weightedWalkDPAndK4WitnessStmt ∧
    PetersenNC.SpecGate.misGoodDegreeSumStmt ∧
    PetersenNC.SpecGate.misPrefixWeightWindowStmt ∧
    PetersenNC.SpecGate.misEstimatorLeIndicatorStmt ∧
    PetersenNC.SpecGate.misExpectedProgressStmt ∧
    PetersenNC.SpecGate.misRoundIndependenceAndDecayStmt ∧
    PetersenNC.SpecGate.threeCutUncrossingExactStmt ∧
    PetersenNC.SpecGate.uncrossingReducesCrossingsStmt ∧
    PetersenNC.SpecGate.laminarCutEquationSpanStmt ∧
    PetersenNC.SpecGate.blockQuotientAndLaminarLiftStmt ∧
    PetersenNC.SpecGate.theorem1UnconditionalWSPMPrescribedAndForbiddenStmt ∧
    PetersenNC.SpecGate.crossingMultigraphWSPMWitnessStmt :=
  ⟨cubicCutParity,
    cutSubmodularPosimodular,
    petersenClassCutGeTwo,
    isPetersenClassCompSound,
    perfectMatchingTwoThreeCut,
    tutteBergeMultigraph,
    tutteSufficiencyMultigraph,
    petersenPrescribedEdge,
    petersenForbiddenEdge,
    threePortTutteAndLift,
    twoPortBothPatternsExist,
    signatureCardEq,
    noPortlessComponent,
    componentHitsTwoPorts,
    shoreSubstitutionPetersenAndLift,
    figure1LadderSameSignature,
    disjointFootprintsAvoidDeleted,
    singleCertDeletionBridgeless,
    simultaneousCertDeletionBridgeless,
    chainAlternatesAndOddLength,
    chainNoLoopAndLiftCoverage,
    suppressionMatchingLift,
    petersenEightCycleBothHalvesBridge,
    expanderDecompositionExists,
    marksCountBound,
    noShortEvenCycleDensity,
    countingReduction,
    absorptionProgress,
    expanderFaultTolerantDiameter,
    witnessOrCycleCertificate,
    lemNestDifferentCycles,
    attachmentDensityBound,
    attachmentEndsDistinct,
    threeCloseAttachmentsImpossible,
    cyclicGapAveragingAndEqGaps,
    largeCycleAtMostTwoAttachments,
    shortExtPathAndAtMostOne,
    lemOneExteriorEdge,
    simpleCycleCutEven,
    cleanWitnessTGeF,
    markForcingLen4And6,
    markForcingLen8,
    markForcingLenGe10,
    everyMinimalCleanWitnessHasMark,
    laminarNonemptyCardLe,
    witnessMarkUnionsLaminarAndSame,
    boundedInterfaceLe19,
    layerPigeonholeAndLemProgress,
    parallelNCRoundAndTreeDepth,
    continuousResidueMarginalsAndPairwise,
    continuousQuadraticExpectation,
    divisionFreeResidueTest,
    commonDenomClearing,
    residueBitConstantOnSegment,
    existsSampleAttainingExpectation,
    exclusionIncidenceIdentities,
    packingLoadBound,
    thinningSurvivalAndExpectedScore,
    bitFixingNonzeroBranch,
    weightedWalkDPAndK4Witness,
    misGoodDegreeSum,
    misPrefixWeightWindow,
    misEstimatorLeIndicator,
    misExpectedProgress,
    misRoundIndependenceAndDecay,
    threeCutUncrossingExact,
    uncrossingReducesCrossings,
    laminarCutEquationSpan,
    blockQuotientAndLaminarLift,
    theorem1UnconditionalWSPMPrescribedAndForbidden,
    crossingMultigraphWSPMWitness⟩

end PetersenNC.MainTheorem
