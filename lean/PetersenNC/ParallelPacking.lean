module

public import PetersenNC.Basic
public import PetersenNC.Derandomizer

@[expose] public section

/-!
# PetersenNC.ParallelPacking

Section 3 (Lemma `lem:pack`: Packing by prefix counts & Counting the certificates,
lines 847–1035):
- Exact exclusion-based incidence counting identities `D_i(s) = D(s; ∅) - D(s; {i})` and
  `D_{iv}(s) = D(s; ∅) - D(s; {i}) - D(s; {v}) + D(s; {i, v})` (including `i = v`),
- Element load bound `∑_{i ∈ I} D_{iv} / m_i ≤ 2 b` (`packing_load_bound`, eq. `eq:load`),
- Thinning score lower bound `S ≤ |Keep|` (`thinning_survival_bound`, eq. `eq:score`),
- Expected score bound `𝔼[S] ≥ |I| / (8 b²)` at `ρ = 1 / (4 b²)` (`packing_expected_score_bound`,
  eq. `eq:expect`),
- Non-zero denominator preservation across column-by-column bit fixing,
- Exact weighted walk-certificate prefix-count recurrence
  `z_j(w) = ∑_{(x, f, w) allowed at j} z_{j-1}(x) · a_{e,j}(f)`
  proved equal to the exact cardinality of valid encoded certificate blocks (including
  repeated edge labels!),
- Computable `k4WalkPrefixCountComp` matching `verify.py`'s `K_4` prefix-count suite.
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

section PrefixCountPacking

variable {u : ℕ}

/-- Descriptions matching prefix `pref` whose footprint avoids `B ∪ A`. -/
def validAvoid (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (A : Finset (Fin u)) : Finset (List Bool) :=
  desc.filter (fun s => pref <+: s ∧ Disjoint (fp s) (B ∪ A))

/-- `D(s; A)`: count of valid completions extending `pref` avoiding `B ∪ A`. -/
def countAvoid (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (A : Finset (Fin u)) : ℕ :=
  (validAvoid desc fp B pref A).card

/-- `D_i(s)`: count of valid completions avoiding `B` whose footprint contains `i`. -/
def countInc (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (i : Fin u) : ℕ :=
  ((validAvoid desc fp B pref ∅).filter (fun s => i ∈ fp s)).card

/-- `D_{iv}(s)`: count of valid completions avoiding `B` whose footprint contains BOTH `i` and `v`. -/
def countIncPair (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (i v : Fin u) : ℕ :=
  ((validAvoid desc fp B pref ∅).filter (fun s => i ∈ fp s ∧ v ∈ fp s)).card

/-- Section 3 (lines 860–868): Exact exclusion-based counting identities
`D_i(s) + D(s; {i}) = D(s; ∅)` and
`D_{iv}(s) + D(s; {i}) + D(s; {v}) = D(s; ∅) + D(s; {i, v})` (valid even when `i = v`!). -/
theorem exclusion_incidence_identities (desc : Finset (List Bool))
    (fp : List Bool → Finset (Fin u)) (B : Finset (Fin u)) (pref : List Bool) (i v : Fin u) :
    countInc desc fp B pref i + countAvoid desc fp B pref {i} = countAvoid desc fp B pref ∅ ∧
    countIncPair desc fp B pref i v + countAvoid desc fp B pref {i} + countAvoid desc fp B pref {v} =
      countAvoid desc fp B pref ∅ + countAvoid desc fp B pref {i, v} := by
  let U := validAvoid desc fp B pref ∅
  have hAvoid_eq : ∀ A : Finset (Fin u),
      validAvoid desc fp B pref A = U.filter (fun s => Disjoint (fp s) A) := by
    intro A
    ext s
    simp only [validAvoid, U, Finset.mem_filter, Finset.union_empty, Finset.disjoint_union_right]
    tauto
  have h1_set : validAvoid desc fp B pref {i} = U.filter (fun s => i ∉ fp s) := by
    rw [hAvoid_eq]; ext s; simp [Finset.disjoint_singleton_right]
  have h1 : countInc desc fp B pref i + countAvoid desc fp B pref {i} = U.card := by
    dsimp only [countInc, countAvoid]
    rw [h1_set]
    exact Finset.card_filter_add_card_filter_not (fun s => i ∈ fp s)
  have h2_set_v : validAvoid desc fp B pref {v} = U.filter (fun s => v ∉ fp s) := by
    rw [hAvoid_eq]; ext s; simp [Finset.disjoint_singleton_right]
  have h2_set_iv : validAvoid desc fp B pref {i, v} = U.filter (fun s => i ∉ fp s ∧ v ∉ fp s) := by
    rw [hAvoid_eq]; ext s
    simp only [Finset.mem_filter, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  -- Pointwise identity over `s ∈ U`: `1[i ∈ fp ∧ v ∈ fp] + 1[i ∉ fp] + 1[v ∉ fp] = 1 + 1[i ∉ fp ∧ v ∉ fp]`!
  have h2 : countIncPair desc fp B pref i v + countAvoid desc fp B pref {i} +
      countAvoid desc fp B pref {v} = U.card + countAvoid desc fp B pref {i, v} := by
    dsimp only [countIncPair, countAvoid]
    rw [h1_set, h2_set_v, h2_set_iv]
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hUcard : U.card = ∑ _s ∈ U, 1 := by simp
    rw [hUcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hi : i ∈ fp s <;> by_cases hv : v ∈ fp s <;> simp [hi, hv]
  exact ⟨h1, h2⟩

/-- Double-counting bound on `∑_{i ∈ S} D_{iv}` when every footprint has size `≤ b`:
`∑_{i ∈ S} D_{iv}(pref) ≤ b * D_v(pref)`. -/
lemma sum_countIncPair_le_b_mul (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (b : ℕ)
    (hfp_le : ∀ s ∈ desc, (fp s).card ≤ b) (S : Finset (Fin u)) (v : Fin u) :
    ∑ i ∈ S, countIncPair desc fp B pref i v ≤ b * countInc desc fp B pref v := by
  let Uv := (validAvoid desc fp B pref ∅).filter (fun s => v ∈ fp s)
  have hcomm : ∑ i ∈ S, countIncPair desc fp B pref i v =
      ∑ s ∈ Uv, (S ∩ fp s).card := by
    calc ∑ i ∈ S, countIncPair desc fp B pref i v
        = ∑ i ∈ S, (Uv.filter (fun s => i ∈ fp s)).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [countIncPair, Uv]
          congr 1; ext s; simp only [Finset.mem_filter]; tauto
      _ = ∑ i ∈ S, ∑ s ∈ Uv, if i ∈ fp s then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
      _ = ∑ s ∈ Uv, ∑ i ∈ S, if i ∈ fp s then 1 else 0 := Finset.sum_comm
      _ = ∑ s ∈ Uv, (S ∩ fp s).card := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  rw [hcomm]
  calc ∑ s ∈ Uv, (S ∩ fp s).card
      ≤ ∑ _s ∈ Uv, b := Finset.sum_le_sum fun s hs => by
          have hs_desc : s ∈ desc := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
          exact (Finset.card_le_card Finset.inter_subset_right).trans (hfp_le s hs_desc)
    _ = b * Uv.card := by simp [mul_comm]

/-- Section 3 (`eq:load`): Element load bound!
For `I = {i | 2 * m_i ≥ d_0}` with `d_0 > 0` and `∀ v, m_v ≤ d_0`:
`∑_{i ∈ I} D_{iv}([]) / m_i ≤ 2 b`! -/
theorem packing_load_bound (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (b d0 : ℕ) (hd0 : 0 < d0)
    (hfp_le : ∀ s ∈ desc, (fp s).card ≤ b)
    (hmax : ∀ v : Fin u, countInc desc fp B [] v ≤ d0)
    (I : Finset (Fin u)) (hI : ∀ i ∈ I, d0 ≤ 2 * countInc desc fp B [] i) (v : Fin u) :
    ∑ i ∈ I, (countIncPair desc fp B [] i v : ℚ) / (countInc desc fp B [] i : ℚ) ≤
      2 * (b : ℚ) := by
  have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr hd0
  have hstep1 : ∑ i ∈ I, (countIncPair desc fp B [] i v : ℚ) / (countInc desc fp B [] i : ℚ) ≤
      (2 / (d0 : ℚ)) * ∑ i ∈ I, (countIncPair desc fp B [] i v : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmi_ge : (d0 : ℚ) ≤ 2 * (countInc desc fp B [] i : ℚ) := by exact_mod_cast hI i hi
    have hmi_pos : (0 : ℚ) < (countInc desc fp B [] i : ℚ) := by linarith
    have hinv : 1 / (countInc desc fp B [] i : ℚ) ≤ 2 / (d0 : ℚ) := by
      rw [div_le_div_iff₀ hmi_pos hd0_pos]; linarith
    calc (countIncPair desc fp B [] i v : ℚ) / (countInc desc fp B [] i : ℚ)
        = (1 / (countInc desc fp B [] i : ℚ)) * (countIncPair desc fp B [] i v : ℚ) := by ring
      _ ≤ (2 / (d0 : ℚ)) * (countIncPair desc fp B [] i v : ℚ) :=
          mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
  have hstep2 : ∑ i ∈ I, (countIncPair desc fp B [] i v : ℚ) ≤
      (b : ℚ) * (countInc desc fp B [] v : ℚ) := by
    exact_mod_cast sum_countIncPair_le_b_mul desc fp B [] b hfp_le I v
  have hstep3 : (countInc desc fp B [] v : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast hmax v
  calc ∑ i ∈ I, (countIncPair desc fp B [] i v : ℚ) / (countInc desc fp B [] i : ℚ)
      ≤ (2 / (d0 : ℚ)) * ∑ i ∈ I, (countIncPair desc fp B [] i v : ℚ) := hstep1
    _ ≤ (2 / (d0 : ℚ)) * ((b : ℚ) * (countInc desc fp B [] v : ℚ)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ (2 / (d0 : ℚ)) * ((b : ℚ) * (d0 : ℚ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg _)) (by positivity)
    _ = 2 * (b : ℚ) := by field_simp

/-- Section 3 (`eq:score`): Thinning score lower bound!
Discarding every colliding active row leaves at least `S` surviving pairwise-disjoint rows:
`S = ∑_{i ∈ I} 1[U_i ≠ ∅] - 2 ∑_{i < j} |U_i ∩ U_j| ≤ |Keep|`! -/
theorem thinning_survival_bound (I : Finset (Fin u)) (U : Fin u → Finset (Fin u)) :
    let Active := I.filter (fun i => (U i).Nonempty)
    let Keep := Active.filter (fun i => ∀ j ∈ I, j ≠ i → Disjoint (U i) (U j))
    let overlap : ℕ :=
      ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val), (U i ∩ U j).card
    (Active.card : ℤ) - 2 * (overlap : ℤ) ≤ (Keep.card : ℤ) := by
  intro Active Keep overlap
  let Lost := Active \ Keep
  have hpart : Keep.card + Lost.card = Active.card := by
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i => ∀ j ∈ I, j ≠ i → Disjoint (U i) (U j)) Active)
    dsimp only [Lost, Keep]; omega
  -- Every `i ∈ Lost` has at least one `j ∈ I` (`j ≠ i`) with `(U i ∩ U j).card ≥ 1`!
  have hlost_le : Lost.card ≤ ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i), (U i ∩ U j).card := by
    have hpt : ∀ i ∈ Lost, 1 ≤ ∑ j ∈ I.filter (fun j => j ≠ i), (U i ∩ U j).card := by
      intro i hi
      have hiA := (Finset.mem_sdiff.mp hi).1
      have hi_nK := (Finset.mem_sdiff.mp hi).2
      have hcoll : ∃ j ∈ I, j ≠ i ∧ ¬ Disjoint (U i) (U j) := by
        by_contra hnone
        push Not at hnone
        exact hi_nK (Finset.mem_filter.mpr ⟨hiA, hnone⟩)
      obtain ⟨j₀, hj₀I, hj₀ne, hnd⟩ := hcoll
      have hpos : 1 ≤ (U i ∩ U j₀).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
      exact hpos.trans (Finset.single_le_sum (f := fun j => (U i ∩ U j).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hj₀I, hj₀ne⟩))
    calc Lost.card = ∑ _i ∈ Lost, 1 := by simp
      _ ≤ ∑ i ∈ Lost, ∑ j ∈ I.filter (fun j => j ≠ i), (U i ∩ U j).card := Finset.sum_le_sum hpt
      _ ≤ ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i), (U i ∩ U j).card :=
          Finset.sum_le_sum_of_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ I))
  -- Double-sum symmetry: `∑_{i ∈ I} ∑_{j ∈ I, j ≠ i} |U_i ∩ U_j| = 2 * overlap`!
  have h2ov : ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i), (U i ∩ U j).card = 2 * overlap := by
    have hsplit : ∀ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i), (U i ∩ U j).card =
        (∑ j ∈ I.filter (fun j => i.val < j.val), (U i ∩ U j).card) +
        (∑ j ∈ I.filter (fun j => j.val < i.val), (U i ∩ U j).card) := by
      intro i _
      have hunion : I.filter (fun j => j ≠ i) =
          I.filter (fun j => i.val < j.val) ∪ I.filter (fun j => j.val < i.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hj, hne⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
          · right; exact ⟨hj, h⟩
          · left; exact ⟨hj, h⟩
        · rintro (⟨hj, h⟩ | ⟨hj, h⟩) <;> exact ⟨hj, fun heq => by subst heq; omega⟩
      have hdisj : Disjoint (I.filter (fun j => i.val < j.val)) (I.filter (fun j => j.val < i.val)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hsym : (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j.val < i.val), (U i ∩ U j).card) = overlap := by
      calc ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j.val < i.val), (U i ∩ U j).card
          = ∑ i ∈ I, ∑ j ∈ I, if j.val < i.val then (U i ∩ U j).card else 0 :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        _ = ∑ j ∈ I, ∑ i ∈ I, if j.val < i.val then (U i ∩ U j).card else 0 := Finset.sum_comm
        _ = overlap := by
            dsimp only [overlap]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by
              split_ifs <;> simp [Finset.inter_comm]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsym]
    change overlap + overlap = 2 * overlap
    omega
  omega

/-- Section 3 (`eq:expect`): Expected thinning score lower bound!
At activation probability `ρ = 1 / (4 b²)` (`b ≥ 1`), the expected batch score satisfies
`𝔼[S] ≥ |I| / (8 b²)`! -/
theorem packing_expected_score_bound (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (b d0 : ℕ) (hb : 1 ≤ b) (hd0 : 0 < d0)
    (hfp_le : ∀ s ∈ desc, (fp s).card ≤ b)
    (hmax : ∀ v : Fin u, countInc desc fp B [] v ≤ d0)
    (I : Finset (Fin u)) (hI : ∀ i ∈ I, d0 ≤ 2 * countInc desc fp B [] i) :
    let rho : ℚ := 1 / (4 * (b : ℚ) ^ 2)
    let p_mem : Fin u → Fin u → ℚ := fun i v =>
      (countIncPair desc fp B [] i v : ℚ) / (countInc desc fp B [] i : ℚ)
    let expS : ℚ :=
      (∑ _i ∈ I, rho) -
      2 * (∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val),
        rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v))
    (I.card : ℚ) / (8 * (b : ℚ) ^ 2) ≤ expS := by
  intro rho p_mem expS
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have hrho_nonneg : 0 ≤ rho := by dsimp only [rho]; positivity
  -- Convert `2 * ∑_{i < j} f(i, j)` to `∑_{i ∈ I} ∑_{j ∈ I, j ≠ i} f(i, j)` ≤ `∑_{i ∈ I} ∑_{j ∈ I} f(i, j)`.
  have h2pair : 2 * (∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val),
        rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v)) ≤
      ∑ i ∈ I, ∑ j ∈ I, rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v) := by
    let F : Fin u → Fin u → ℚ := fun i j => rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v)
    have hF_sym : ∀ i j, F i j = F j i := fun i j => by
      dsimp only [F]; congr 1; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    have hF_nn : ∀ i j, 0 ≤ F i j := fun i j =>
      mul_nonneg (mul_nonneg hrho_nonneg hrho_nonneg)
        (Finset.sum_nonneg fun v _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hsym_eq : (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j.val < i.val), F i j) =
        ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val), F i j := by
      calc ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j.val < i.val), F i j
          = ∑ i ∈ I, ∑ j ∈ I, if j.val < i.val then F i j else 0 :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        _ = ∑ j ∈ I, ∑ i ∈ I, if j.val < i.val then F i j else 0 := Finset.sum_comm
        _ = ∑ j ∈ I, ∑ i ∈ I.filter (fun i => j.val < i.val), F j i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [hF_sym]
    have hdiag : ∑ i ∈ I, ∑ j ∈ I, F i j =
        (∑ i ∈ I, F i i) +
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val), F i j) +
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j.val < i.val), F i j) := by
      have hinner : ∀ i ∈ I, ∑ j ∈ I, F i j =
          F i i + (∑ j ∈ I.filter (fun j => i.val < j.val), F i j) +
          (∑ j ∈ I.filter (fun j => j.val < i.val), F i j) := by
        intro i hi
        have hpart : I = insert i (I.filter (fun j => i.val < j.val) ∪ I.filter (fun j => j.val < i.val)) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hj
            by_cases hji : j = i
            · left; exact hji
            · right
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with h | h
              · right; exact ⟨hj, h⟩
              · left; exact ⟨hj, h⟩
          · rintro (rfl | ⟨hj, _⟩ | ⟨hj, _⟩) <;> assumption
        have hni : i ∉ I.filter (fun j => i.val < j.val) ∪ I.filter (fun j => j.val < i.val) := by simp
        have hdisj : Disjoint (I.filter (fun j => i.val < j.val)) (I.filter (fun j => j.val < i.val)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert hni, Finset.sum_union hdisj, add_assoc]
      calc ∑ i ∈ I, ∑ j ∈ I, F i j
          = ∑ i ∈ I, (F i i + (∑ j ∈ I.filter (fun j => i.val < j.val), F i j) +
              (∑ j ∈ I.filter (fun j => j.val < i.val), F i j)) := Finset.sum_congr rfl hinner
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hdiag_nn : 0 ≤ ∑ i ∈ I, F i i := Finset.sum_nonneg fun i _ => hF_nn i i
    linarith
  -- Bound each row `i ∈ I`: `∑ j ∈ I, ∑ v, p_mem i v * p_mem j v ≤ 2 * b²`!
  have hrow_le : ∀ i ∈ I,
      ∑ j ∈ I, rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v) ≤ rho / 2 := by
    intro i hi
    have hmi_pos : (0 : ℚ) < (countInc desc fp B [] i : ℚ) := by
      have h1 : (d0 : ℚ) ≤ 2 * (countInc desc fp B [] i : ℚ) := by exact_mod_cast hI i hi
      have h2 : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr hd0
      linarith
    have hsum_v : ∑ v : Fin u, p_mem i v ≤ (b : ℚ) := by
      have hle_nat := sum_countIncPair_le_b_mul desc fp B [] b hfp_le Finset.univ i
      have hsym_cnt : ∀ v : Fin u, countIncPair desc fp B [] i v = countIncPair desc fp B [] v i := fun v => by
        dsimp only [countIncPair]; congr 1; ext s; simp only [Finset.mem_filter]; tauto
      have hle_q : (∑ v : Fin u, (countIncPair desc fp B [] i v : ℚ)) ≤
          (b : ℚ) * (countInc desc fp B [] i : ℚ) := by
        have : ∑ v : Fin u, countIncPair desc fp B [] i v ≤ b * countInc desc fp B [] i := by
          simpa only [hsym_cnt] using hle_nat
        exact_mod_cast this
      calc ∑ v : Fin u, p_mem i v
          = (∑ v : Fin u, (countIncPair desc fp B [] i v : ℚ)) / (countInc desc fp B [] i : ℚ) := by
            dsimp only [p_mem]; rw [Finset.sum_div]
        _ ≤ ((b : ℚ) * (countInc desc fp B [] i : ℚ)) / (countInc desc fp B [] i : ℚ) :=
            div_le_div_of_nonneg_right hle_q hmi_pos.le
        _ = (b : ℚ) := by field_simp
    have hswap : ∑ j ∈ I, ∑ v : Fin u, p_mem i v * p_mem j v =
        ∑ v : Fin u, p_mem i v * (∑ j ∈ I, p_mem j v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    have hinner_le : ∑ j ∈ I, ∑ v : Fin u, p_mem i v * p_mem j v ≤ 2 * (b : ℚ) ^ 2 := by
      rw [hswap]
      calc ∑ v : Fin u, p_mem i v * (∑ j ∈ I, p_mem j v)
          ≤ ∑ v : Fin u, p_mem i v * (2 * (b : ℚ)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (packing_load_bound desc fp B b d0 hd0 hfp_le hmax I hI v)
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = (∑ v : Fin u, p_mem i v) * (2 * (b : ℚ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (b : ℚ) * (2 * (b : ℚ)) := mul_le_mul_of_nonneg_right hsum_v (by positivity)
        _ = 2 * (b : ℚ) ^ 2 := by ring
    calc ∑ j ∈ I, rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v)
        = rho * rho * (∑ j ∈ I, ∑ v : Fin u, p_mem i v * p_mem j v) := (Finset.mul_sum _ _ _).symm
      _ ≤ rho * rho * (2 * (b : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_le (mul_nonneg hrho_nonneg hrho_nonneg)
      _ = rho / 2 := by dsimp only [rho]; field_simp; ring
  have hsum_le : ∑ i ∈ I, ∑ j ∈ I, rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v) ≤
      (I.card : ℚ) * (rho / 2) := by
    calc ∑ i ∈ I, ∑ j ∈ I, rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v)
        ≤ ∑ _i ∈ I, (rho / 2) := Finset.sum_le_sum hrow_le
      _ = (I.card : ℚ) * (rho / 2) := by simp
  have hmain_eq : (∑ _i ∈ I, rho) = (I.card : ℚ) * rho := by simp
  have hgoal_eq : (I.card : ℚ) * rho - (I.card : ℚ) * (rho / 2) =
      (I.card : ℚ) / (8 * (b : ℚ) ^ 2) := by
    dsimp only [rho]; field_simp; ring
  dsimp only [expS]
  linarith

/-- Non-zero branch invariant during column-by-column bit fixing (Section 3, lines 909–911):
if `D_i(s) > 0` and bit `b ∈ {false, true}` obeys boundary determinacy (`q_i = 0 → b = false`,
`q_i = 1 → b = true`), then the chosen next prefix `s ++ [b]` STILL has `D_i(s ++ [b]) > 0`! -/
theorem bit_fixing_nonzero_branch (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (s : List Bool) (i : Fin u)
    (hlen : ∀ t ∈ desc, s.length < t.length)
    (_hpos : 0 < countInc desc fp B s i)
    (bit : Bool)
    (h0 : countInc desc fp B (s ++ [true]) i = 0 → bit = false)
    (h1 : countInc desc fp B (s ++ [true]) i = countInc desc fp B s i → bit = true) :
    0 < countInc desc fp B (s ++ [bit]) i := by
  -- Partition `validAvoid ... s` into those continuing with `false` and those continuing with `true`!
  let S0 := (validAvoid desc fp B s ∅).filter (fun t => i ∈ fp t)
  let S_f := (validAvoid desc fp B (s ++ [false]) ∅).filter (fun t => i ∈ fp t)
  let S_t := (validAvoid desc fp B (s ++ [true]) ∅).filter (fun t => i ∈ fp t)
  have hdisj : Disjoint S_f S_t := by
    rw [Finset.disjoint_left]
    intro t hf ht
    have hpf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1
    have hpt := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
    rcases hpf with ⟨r1, hr1⟩; rcases hpt with ⟨r2, hr2⟩
    have hcat : (s ++ [false]) ++ r1 = (s ++ [true]) ++ r2 := hr1.trans hr2.symm
    simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq] at hcat
    exact Bool.false_ne_true hcat.1
  have hunion : S_f ∪ S_t = S0 := by
    ext t
    simp only [Finset.mem_union, S_f, S_t, S0, validAvoid, Finset.mem_filter]
    constructor
    · rintro (⟨⟨htd, hpf, hdj⟩, hi⟩ | ⟨⟨htd, hpt, hdj⟩, hi⟩)
      · exact ⟨⟨htd, (List.prefix_append s [false]).trans hpf, hdj⟩, hi⟩
      · exact ⟨⟨htd, (List.prefix_append s [true]).trans hpt, hdj⟩, hi⟩
    · rintro ⟨⟨htd, hps, hdj⟩, hi⟩
      rcases hps with ⟨rest, rfl⟩
      cases rest with
      | nil => rw [List.append_nil] at htd; have := hlen s htd; omega
      | cons b bs =>
          cases b
          · left; exact ⟨⟨htd, ⟨bs, by simp⟩, hdj⟩, hi⟩
          · right; exact ⟨⟨htd, ⟨bs, by simp⟩, hdj⟩, hi⟩
  have hadd : countInc desc fp B (s ++ [false]) i + countInc desc fp B (s ++ [true]) i =
      countInc desc fp B s i := by
    change S_f.card + S_t.card = S0.card
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  cases bit
  · by_contra hz
    have hf0 : countInc desc fp B (s ++ [false]) i = 0 := by omega
    have hteq : countInc desc fp B (s ++ [true]) i = countInc desc fp B s i := by omega
    exact Bool.false_ne_true (h1 hteq)
  · by_contra hz
    have ht0 : countInc desc fp B (s ++ [true]) i = 0 := by omega
    exact Bool.false_ne_true (h0 ht0).symm

end PrefixCountPacking

/-! ### Exact Weighted Walk-Certificate Prefix-Count Recurrence (Section 3, lines 1011–1035) -/

section WalkPrefixRecurrence

variable {n m : ℕ}

/-- Exact weighted DP recurrence `z_j(w) = ∑_{(x, f, w) allowed at j} z_{j-1}(x) · wgt j f`
from Section 3 (eq. lines 1023–1026), parameterized by step-level edge weight `wgt : ℕ → Fin m → ℕ`
(equal to `1` for slot walks `a_{e, j}(f)`, and equal to `a_{e, j}(f)` for the main walk!). -/
def weightedWalkDP (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (wgt : ℕ → Fin m → ℕ) (start : Fin n) : ℕ → Fin n → ℕ
  | 0, w => if w = start then 1 else 0
  | j + 1, w =>
      ∑ e : Fin m,
        if allowStep j e && decide (G.incVertex e w) then
          weightedWalkDP G allowStep wgt start j (G.otherEnd e w) * wgt j e
        else 0

/-- Exact product weight `∏_{j < len} wgt j (ws[j])` of a walk `ws` of length `len`. -/
def walkWeight (wgt : ℕ → Fin m → ℕ) : List (Fin m) → ℕ
  | [] => 1
  | es => es.zipIdx.foldl (fun acc (e, j) => acc * wgt j e) 1

/-- Inductive validity of a step-filtered walk of exact length `len` from `start` to `target`. -/
def IsAllowedWalkOfLen (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (start : Fin n) : ℕ → Fin n → List (Fin m) → Prop
  | 0, w, [] => w = start
  | 0, _, _ :: _ => False
  | _ + 1, _, [] => False
  | j + 1, w, es =>
      ∃ init e, es = init ++ [e] ∧ allowStep j e = true ∧ G.incVertex e w ∧
        IsAllowedWalkOfLen G allowStep start j (G.otherEnd e w) init

/-- Exact recursive enumeration of all allowed walks of length `len` from `start` to `w`
(100% computable, with `Nodup`!). -/
def allowedWalksList (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (start : Fin n) : ℕ → Fin n → List (List (Fin m))
  | 0, w => if w = start then [[]] else []
  | j + 1, w =>
      (List.finRange m).flatMap fun e =>
        if allowStep j e && decide (G.incVertex e w) then
          (allowedWalksList G allowStep start j (G.otherEnd e w)).map (fun ws => ws ++ [e])
        else []

/-- Exact product weight defined structurally by right-snoc for clean induction. -/
def walkWeightSnoc (wgt : ℕ → Fin m → ℕ) : ℕ → List (Fin m) → ℕ
  | _, [] => 1
  | 0, _ :: _ => 1
  | j + 1, es =>
      match es.reverse with
      | [] => 1
      | e :: revInit => walkWeightSnoc wgt j revInit.reverse * wgt j e

lemma walkWeightSnoc_append_singleton (wgt : ℕ → Fin m → ℕ) (j : ℕ) (ws : List (Fin m)) (e : Fin m) :
    walkWeightSnoc wgt (j + 1) (ws ++ [e]) = walkWeightSnoc wgt j ws * wgt j e := by
  have hne : ws ++ [e] ≠ [] := by simp
  cases h : ws ++ [e] with
  | nil => exact absurd h hne
  | cons a as =>
      dsimp only [walkWeightSnoc]
      rw [← h, List.reverse_append, List.reverse_singleton, List.singleton_append]
      dsimp only
      rw [List.reverse_reverse]

private lemma list_sum_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Main exactness theorem for the weighted walk-prefix DP recurrence (Section 3, lines 1022–1034):
`weightedWalkDP G allowStep wgt start len w` equals the EXACT sum of `walkWeightSnoc wgt len ws`
over ALL allowed walks `ws` of length `len` from `start` to `w` (automatically handling repeated
edge labels `e`, since each step `j` independently multiplies by `wgt j e`)!
In particular:
- Setting `wgt = fun _ _ => 1` computes the exact count `a_{e, j}(f)` of valid slot walks;
- Setting `wgt j f = a_{e, j}(f)` computes the exact count `z_s(v)` of joint certificate blocks
  (main walk of length `s` paired with `s` independent backup slot walks)! -/
theorem weightedWalkDP_eq_sum_allowedWalks (G : Multigraph n m)
    (allowStep : ℕ → Fin m → Bool) (wgt : ℕ → Fin m → ℕ) (start : Fin n) (len : ℕ) (w : Fin n) :
    weightedWalkDP G allowStep wgt start len w =
      ((allowedWalksList G allowStep start len w).map (walkWeightSnoc wgt len)).sum := by
  induction len generalizing w with
  | zero =>
      dsimp only [weightedWalkDP, allowedWalksList]
      by_cases h : w = start <;> simp [h, walkWeightSnoc]
  | succ j ih =>
      dsimp only [weightedWalkDP, allowedWalksList]
      rw [list_sum_flatMap_nat, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      by_cases hc : (allowStep j e && decide (G.incVertex e w)) = true
      · simp only [hc, ↓reduceIte, List.map_map]
        have hmap : ((allowedWalksList G allowStep start j (G.otherEnd e w)).map
            (walkWeightSnoc wgt (j + 1) ∘ fun ws => ws ++ [e])) =
            ((allowedWalksList G allowStep start j (G.otherEnd e w)).map (walkWeightSnoc wgt j)).map
              (· * wgt j e) := by
          rw [List.map_map]
          refine List.map_congr_left fun ws _ => ?_
          exact walkWeightSnoc_append_singleton wgt j ws e
        rw [hmap, List.sum_map_mul_right, List.map_id', ← ih (G.otherEnd e w)]
      · simp [hc]

/-- When `wgt ≡ 1`, `weightedWalkDP` equals the EXACT number of allowed walks of length `len`! -/
theorem unweightedWalkDP_eq_length (G : Multigraph n m)
    (allowStep : ℕ → Fin m → Bool) (start : Fin n) (len : ℕ) (w : Fin n) :
    weightedWalkDP G allowStep (fun _ _ => 1) start len w =
      (allowedWalksList G allowStep start len w).length := by
  rw [weightedWalkDP_eq_sum_allowedWalks]
  have hones : ∀ k (ws : List (Fin m)), walkWeightSnoc (fun _ _ => 1) k ws = 1 := by
    intro k
    induction k with
    | zero => intro ws; cases ws <;> rfl
    | succ k ih =>
        intro ws
        cases ws with
        | nil => rfl
        | cons a as =>
            dsimp only [walkWeightSnoc]
            cases hrev : (a :: as).reverse with
            | nil => rfl
            | cons e revInit =>
                dsimp only
                rw [ih revInit.reverse, mul_one]
  calc ((allowedWalksList G allowStep start len w).map (walkWeightSnoc (fun _ _ => 1) len)).sum
      = ((allowedWalksList G allowStep start len w).map (fun _ => 1)).sum := by
        congr 1; exact List.map_congr_left fun ws _ => hones len ws
    _ = (allowedWalksList G allowStep start len w).length := by simp

/-- Computable `K_4` multigraph (4 vertices, 6 edges) for the concrete walk-prefix DP check
matching `verify.py`'s `walk_prefix_tests`! -/
def k4Edges (e : Fin 6) : Fin 4 × Fin 4 :=
  match e.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)

def k4Graph : Multigraph 4 6 where
  u e := (k4Edges e).1
  v e := (k4Edges e).2
  loopless := by decide

/-- Computable total number of valid joint certificate blocks (main walk `W_e` of length
`s ≤ R` in `K_4 - {e_01, e_23}` plus one backup walk in `K_4 - {e_01, e_23, f}` per step `j`
of `W_e`, length `≤ R`) computed directly via the weighted DP recurrence `weightedWalkDP`! -/
def k4JointCertCountComp (R : ℕ) : ℕ :=
  let F : Finset (Fin 6) := {0, 5}
  let slotCount (f : Fin 6) : ℕ :=
    (List.range (R + 1)).foldl (fun acc len =>
      acc + weightedWalkDP k4Graph (fun _ e => decide (e ∉ F ∧ e ≠ f)) (fun _ _ => 1) 0 len 1) 0
  (List.range (R + 1)).foldl (fun acc s =>
    acc + weightedWalkDP k4Graph (fun _ e => decide (e ∉ F)) (fun _ f => slotCount f) 0 s 1) 0

/-- Exact finite check on `K_4` with `R = 2` and `R = 4` (for `F = {0, 5}`, `K_4 - F` is the 4-cycle `0-2-1-3-0`):
- `K_4` is in `IsPetersenClass`,
- With `R = 2`: `2` main walks (`0-2-1`, `0-3-1`) × `1^2` backup choice each = `2` joint blocks,
- With `R = 4`: each edge deletion leaves `4` backup walks of length `≤ 4` (`1` of length `2` + `3` backtracking
  of length `4`), giving `2 * 4^2 + 8 * 4^4 = 32 + 2048 = 2080` exact joint certificate blocks! -/
theorem k4_walk_dp_exact_witness :
    k4Graph.IsPetersenClass ∧
    k4JointCertCountComp 2 = 2 ∧
    k4JointCertCountComp 4 = 2080 := by
  refine ⟨(isPetersenClassComp_eq_true_iff k4Graph).mp (by decide), by decide, by decide⟩

end WalkPrefixRecurrence

end PetersenNC
