module

public import PetersenNC.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# PetersenNC.Derandomizer

Section 3 (Fixing a whole column of bits & Bit complexity, eq. `eq:bits`, lines 913–969):
- Continuous pairwise-independent residue indicators `B_i(x, y) = 1[{y + (i+1) x} < q_i]`
  on `[0, 1)²` with exact 1D/2D Lebesgue integrals proving:
  1. Exact marginals `∫_0^1 ∫_0^1 B_i(x, y) dy dx = q_i` (`continuous_residue_marginals`),
  2. Exact pairwise independence `∫_0^1 ∫_0^1 B_i(x, y) B_j(x, y) dy dx = q_i q_j` for
     `i ≠ j` (`continuous_residue_pairwise_indep`),
  3. Exact quadratic expectation preservation `∫_0^1 ∫_0^1 Q(B(x, y)) = Q(q)`
     (`continuous_quadratic_expectation_eq`),
- Division-free integer threshold equivalence
  `{y₀ + (i+1) x₀} < q_i ↔ ∃ k ≤ r + 1, k ≤ y₀ + (i+1) x₀ < k + q_i`
  (`division_free_residue_test`),
- Finite deterministic line-arrangement cell-midpoint search:
  - Constancy of `B_i(x, y)` across every open cell of the arrangement
    `y + (i+1) x = j`, `y + (i+1) x = j + q_i` (`0 ≤ j ≤ r + 1`),
  - Exact trapezoid area integral equality (midpoint rule exact on linear height),
  - Existence of a deterministic cell midpoint `(x_mid, y_mid)` attaining
    `Q(B(x_mid, y_mid)) ≥ Q(q)` (`cell_midpoint_derandomization`),
- Common-denominator clearing via prefix/suffix products `P_i = ∏_{j ≠ i} D_j` and
  `Δ = ∏ D_k²` (`common_denom_clearing`),
- Computable rational `residueDistributionComp` and `fixBitsComp` exercised by `#eval`.
-/

namespace PetersenNC

open scoped BigOperators
open MeasureTheory

section ContinuousResidues

/-- Continuous residue indicator `B_i(x, y) = 1[{y + (i+1) x} < q]` on `ℝ²`. -/
noncomputable def residueBitR (q : ℝ) (i : ℕ) (x y : ℝ) : ℝ :=
  if Int.fract (y + ((i + 1 : ℕ) : ℝ) * x) < q then 1 else 0

/-- Helper: `Int.fract (y + c) = Int.fract (y + Int.fract c)`. -/
lemma fract_add_eq_fract_add_fract (y c : ℝ) :
    Int.fract (y + c) = Int.fract (y + Int.fract c) := by
  have h : y + c = (y + Int.fract c) + (⌊c⌋ : ℤ) := by
    rw [Int.fract]; ring
  rw [h, Int.fract_add_intCast]

/-- Helper: integral of a step indicator `if t < a then 1 else 0` over `[l, r]`. -/
lemma intervalIntegral_ite_lt_one (l r a : ℝ) (hlr : l ≤ r) :
    ∫ t in l..r, (if t < a then (1 : ℝ) else 0) =
      max 0 (min r a - l) := by
  by_cases ha1 : a ≤ l
  · have hcongr : Set.EqOn (fun t : ℝ => if t < a then (1 : ℝ) else 0) (fun _ => 0) (Set.uIcc l r) := by
      intro t ht
      rw [Set.uIcc_of_le hlr] at ht
      have hnot : ¬ t < a := by linarith [ht.1]
      simp [hnot]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have : min r a - l ≤ 0 := by
      have : min r a ≤ a := min_le_right r a
      linarith
    simp [max_eq_left this]
  · by_cases ha2 : r ≤ a
    · have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc l r → (if t < a then (1 : ℝ) else 0) = 1 := by
        have hne : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
        filter_upwards [hne] with t hta ht
        rw [Set.uIoc_of_le hlr] at ht
        have hlt : t < a := lt_of_le_of_ne (le_trans ht.2 ha2) hta
        simp [hlt]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hmin : min r a = r := min_eq_left ha2
      rw [hmin, max_eq_right (by linarith)]
    · push Not at ha1 ha2
      -- Split at `a ∈ (l, r)`.
      have hint1 : IntervalIntegrable (fun t : ℝ => if t < a then (1 : ℝ) else 0) volume l a := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc l a → (if t < a then (1 : ℝ) else 0) = 1 := by
          have hne : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
          filter_upwards [hne] with t hta ht
          rw [Set.uIoc_of_le ha1.le] at ht
          have hlt : t < a := lt_of_le_of_ne ht.2 hta
          simp [hlt]
        exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (by filter_upwards [hae] with t ht hmem; exact (ht hmem).symm))
      have hint2 : IntervalIntegrable (fun t : ℝ => if t < a then (1 : ℝ) else 0) volume a r := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a r → (if t < a then (1 : ℝ) else 0) = 0 := by
          filter_upwards with t ht
          rw [Set.uIoc_of_le ha2.le] at ht
          have hnot : ¬ t < a := by linarith [ht.1]
          simp [hnot]
        exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (by filter_upwards [hae] with t ht hmem; exact (ht hmem).symm))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hI1 : ∫ t in l..a, (if t < a then (1 : ℝ) else 0) = a - l := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc l a → (if t < a then (1 : ℝ) else 0) = 1 := by
          have hne : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
          filter_upwards [hne] with t hta ht
          rw [Set.uIoc_of_le ha1.le] at ht
          simp [lt_of_le_of_ne ht.2 hta]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hI2 : ∫ t in a..r, (if t < a then (1 : ℝ) else 0) = 0 := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a r → (if t < a then (1 : ℝ) else 0) = 0 := by
          filter_upwards with t ht
          rw [Set.uIoc_of_le ha2.le] at ht
          have : ¬ t < a := by linarith [ht.1]
          simp [this]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
      rw [hI1, hI2, add_zero, min_eq_right ha2.le, max_eq_right (by linarith)]

/-- Core 1D rotation invariance on `[0, 1)`: for any `c : ℝ` and integrable `f : ℝ → ℝ` on `[0, 1]`,
`∫ y in 0..1, f (Int.fract (y + c)) = ∫ u in 0..1, f u`! -/
theorem intervalIntegral_fract_shift (c : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ y in (0 : ℝ)..1, f (Int.fract (y + c)) = ∫ u in (0 : ℝ)..1, f u := by
  let a := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have h1a0 : 0 ≤ 1 - a := by linarith
  have h1a1 : 1 - a ≤ 1 := by linarith
  -- Split `∫ y in 0..1` at `1 - a`.
  -- On `(0, 1 - a)`, `y + a ∈ (a, 1)` so `Int.fract (y + c) = y + a`.
  have hpart1_ae : ∀ᵐ y ∂volume, y ∈ Set.uIoc 0 (1 - a) →
      f (Int.fract (y + c)) = f (y + a) := by
    have hne : ∀ᵐ y ∂volume, y ≠ 1 - a := ae_iff.mpr (by simp)
    filter_upwards [hne] with y hyne hy
    rw [Set.uIoc_of_le h1a0] at hy
    rw [fract_add_eq_fract_add_fract]
    have hlt : y + a < 1 := by
      have : y < 1 - a := lt_of_le_of_ne hy.2 hyne
      linarith
    have hge : 0 ≤ y + a := by linarith [hy.1]
    rw [Int.fract_eq_self.mpr ⟨hge, hlt⟩]
  -- On `(1 - a, 1)`, `y + a ∈ (1, 1 + a)` so `Int.fract (y + c) = y + a - 1`.
  have hpart2_ae : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (1 - a) 1 →
      f (Int.fract (y + c)) = f (y + (a - 1)) := by
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with y hyne hy
    rw [Set.uIoc_of_le h1a1] at hy
    rw [fract_add_eq_fract_add_fract]
    have hge : 0 ≤ y + (a - 1) := by linarith [hy.1]
    have hlt : y + (a - 1) < 1 := by
      have : y < 1 := lt_of_le_of_ne hy.2 hyne
      linarith
    have heq : y + a = (y + (a - 1)) + (1 : ℤ) := by push_cast; ring
    rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hge, hlt⟩]
  have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨ha0, ha1.le⟩)
  have hf_left : IntervalIntegrable f volume 0 a :=
    hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ha_mem)
  have hf_right : IntervalIntegrable f volume a 1 :=
    hf.mono_set (Set.uIcc_subset_uIcc ha_mem Set.right_mem_uIcc)
  have hint1_shift : IntervalIntegrable (fun y => f (y + a)) volume 0 (1 - a) := by
    have h := hf_right.comp_add_right a
    simpa [zero_add, sub_add_cancel] using h
  have hint2_shift : IntervalIntegrable (fun y => f (y + (a - 1))) volume (1 - a) 1 := by
    have h := hf_left.comp_add_right (a - 1)
    have h0 : 1 - a + (a - 1) = 0 := by ring
    have h1 : 1 + (a - 1) = a := by ring
    simpa [h0, h1] using h
  have hint1 : IntervalIntegrable (fun y => f (Int.fract (y + c))) volume 0 (1 - a) :=
    hint1_shift.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (by filter_upwards [hpart1_ae] with y hy hm; exact (hy hm).symm))
  have hint2 : IntervalIntegrable (fun y => f (Int.fract (y + c))) volume (1 - a) 1 :=
    hint2_shift.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (by filter_upwards [hpart2_ae] with y hy hm; exact (hy hm).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [intervalIntegral.integral_congr_ae hpart1_ae, intervalIntegral.integral_congr_ae hpart2_ae]
  rw [intervalIntegral.integral_comp_add_right f a, intervalIntegral.integral_comp_add_right f (a - 1)]
  have h0 : 0 + a = a := zero_add a
  have h1 : 1 - a + a = 1 := sub_add_cancel 1 a
  have h2 : 1 - a + (a - 1) = 0 := by ring
  have h3 : 1 + (a - 1) = a := by ring
  rw [h0, h1, h2, h3, add_comm, intervalIntegral.integral_add_adjacent_intervals hf_left hf_right]

/-- Corollary 1: For any `c : ℝ` and `q ∈ [0, 1]`,
`∫ y in 0..1, 1[{y + c} < q] = q`. -/
theorem intervalIntegral_fract_shift_lt (c q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ y in (0 : ℝ)..1, (if Int.fract (y + c) < q then (1 : ℝ) else 0) = q := by
  have hint : IntervalIntegrable (fun u : ℝ => if u < q then (1 : ℝ) else 0) volume 0 1 := by
    have hmeas : Measurable (fun u : ℝ => if u < q then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with u
    split_ifs <;> simp
  rw [intervalIntegral_fract_shift c (fun u : ℝ => if u < q then (1 : ℝ) else 0) hint]
  rw [intervalIntegral_ite_lt_one 0 1 q zero_le_one]
  simp [min_eq_right hq1, max_eq_right hq0]

/-- Corollary 2: Wrapping `[0, 1)` `d ≥ 1` times preserves the fractional-part threshold integral:
`∫ x in 0..1, 1[{u + d x} < q] = q`. -/
theorem intervalIntegral_fract_mul_nat_shift_lt (u q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (d : ℕ) (hd : 1 ≤ d) :
    ∫ x in (0 : ℝ)..1, (if Int.fract (u + (d : ℝ) * x) < q then (1 : ℝ) else 0) = q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  -- Partition `[0, 1]` into `d` equal intervals `[k / d, (k + 1) / d]`.
  let pts : ℕ → ℝ := fun k => (k : ℝ) / (d : ℝ)
  have hpiece : ∀ k : ℕ,
      ∫ x in pts k..pts (k + 1), (if Int.fract (u + (d : ℝ) * x) < q then (1 : ℝ) else 0) =
        q / (d : ℝ) := by
    intro k
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => if Int.fract (t + u) < q then (1 : ℝ) else 0) (c := (d : ℝ)) hd_ne
      (a := pts k) (b := pts (k + 1))
    have heq_fn : (fun x : ℝ => if Int.fract (u + (d : ℝ) * x) < q then (1 : ℝ) else 0) =
        (fun x : ℝ => if Int.fract ((d : ℝ) * x + u) < q then (1 : ℝ) else 0) := by
      funext x; rw [add_comm u]
    rw [heq_fn, hcomp]
    have hl : (d : ℝ) * pts k = (k : ℝ) := by dsimp [pts]; field_simp
    have hr : (d : ℝ) * pts (k + 1) = (k : ℝ) + 1 := by
      dsimp [pts]; push_cast; field_simp
    rw [hl, hr]
    -- Shift `[k, k + 1]` to `[0, 1]` using `Int.fract ((t + k) + u) = Int.fract (t + u)`!
    have hshift := intervalIntegral.integral_comp_add_right
      (fun t : ℝ => if Int.fract (t + u) < q then (1 : ℝ) else 0) (k : ℝ) (a := (0 : ℝ)) (b := 1)
    have hper : ∀ t : ℝ, Int.fract (t + (k : ℝ) + u) = Int.fract (t + u) := fun t => by
      have : t + (k : ℝ) + u = (t + u) + (k : ℤ) := by push_cast; ring
      rw [this, Int.fract_add_intCast]
    have h01 : ∫ t in (k : ℝ)..((k : ℝ) + 1), (if Int.fract (t + u) < q then (1 : ℝ) else 0) =
        ∫ t in (0 : ℝ)..1, (if Int.fract (t + u) < q then (1 : ℝ) else 0) := by
      rw [zero_add, add_comm (1 : ℝ) (k : ℝ)] at hshift
      rw [← hshift]
      exact intervalIntegral.integral_congr fun t _ => by simp [hper t]
    rw [h01, intervalIntegral_fract_shift_lt u q hq0 hq1]
    simp [smul_eq_mul, div_eq_inv_mul]
  have hint_piece : ∀ k < d,
      IntervalIntegrable (fun x : ℝ => if Int.fract (u + (d : ℝ) * x) < q then (1 : ℝ) else 0)
        volume (pts k) (pts (k + 1)) := by
    intro k _
    have hmeas : Measurable (fun x : ℝ => if Int.fract (u + (d : ℝ) * x) < q then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt
        (measurable_fract.comp (measurable_const.add (measurable_const.mul measurable_id)))
        measurable_const) measurable_const measurable_const
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    split_ifs <;> simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := d) hint_piece
  have hp0 : pts 0 = 0 := by simp [pts]
  have hpd : pts d = 1 := by simp [pts, hd_ne]
  rw [hp0, hpd] at hsum
  rw [← hsum]
  calc ∑ k ∈ Finset.range d, ∫ x in pts k..pts (k + 1),
          (if Int.fract (u + (d : ℝ) * x) < q then (1 : ℝ) else 0)
      = ∑ _k ∈ Finset.range d, (q / (d : ℝ)) := Finset.sum_congr rfl fun k _ => hpiece k
    _ = (d : ℝ) * (q / (d : ℝ)) := by simp
    _ = q := mul_div_cancel₀ q hd_ne

/-- Section 3 (`eq:bits`): Exact continuous marginal probability on `[0, 1)²`:
`∫ x in 0..1, ∫ y in 0..1, B_i(x, y) = q_i`. -/
theorem continuous_residue_marginals (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, residueBitR q i x y = q := by
  have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, residueBitR q i x y = q := fun x =>
    intervalIntegral_fract_shift_lt (((i + 1 : ℕ) : ℝ) * x) q hq0 hq1
  simp only [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

/-- Section 3 (`eq:bits`): Exact continuous pairwise independence on `[0, 1)²`:
for `i ≠ j` and `q_i, q_j ∈ [0, 1]`,
`∫ x in 0..1, ∫ y in 0..1, B_i(x, y) * B_j(x, y) = q_i * q_j`! -/
theorem continuous_residue_pairwise_indep {q₁ q₂ : ℝ}
    (hq1_0 : 0 ≤ q₁) (hq1_1 : q₁ ≤ 1) (hq2_0 : 0 ≤ q₂) (hq2_1 : q₂ ≤ 1)
    {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      residueBitR q₁ i x y * residueBitR q₂ j x y = q₁ * q₂ := by
  -- Reduce to `i < j` by symmetry of multiplication.
  suffices hlt : ∀ {a b : ℕ} {qa qb : ℝ},
      0 ≤ qa → qa ≤ 1 → 0 ≤ qb → qb ≤ 1 → a < b →
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        residueBitR qa a x y * residueBitR qb b x y = qa * qb by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt hq1_0 hq1_1 hq2_0 hq2_1 h
    · have hswap := hlt hq2_0 hq2_1 hq1_0 hq1_1 h
      rw [mul_comm q₁ q₂, ← hswap]
      refine intervalIntegral.integral_congr fun x _ =>
        intervalIntegral.integral_congr fun y _ => mul_comm _ _
  intro a b qa qb hqa0 hqa1 hqb0 hqb1 hab
  let d : ℕ := b - a
  have hd_pos : 1 ≤ d := by omega
  have hshift_eq : ∀ x y : ℝ,
      Int.fract (y + ((b + 1 : ℕ) : ℝ) * x) =
        Int.fract (Int.fract (y + ((a + 1 : ℕ) : ℝ) * x) + (d : ℝ) * x) := by
    intro x y
    have h1 : y + ((b + 1 : ℕ) : ℝ) * x = (y + ((a + 1 : ℕ) : ℝ) * x) + (d : ℝ) * x := by
      have : ((b + 1 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) + (d : ℝ) := by
        exact_mod_cast (show b + 1 = a + 1 + d by omega)
      rw [this]; ring
    rw [h1]
    have h2 : (y + ((a + 1 : ℕ) : ℝ) * x) + (d : ℝ) * x =
        (Int.fract (y + ((a + 1 : ℕ) : ℝ) * x) + (d : ℝ) * x) +
        (⌊y + ((a + 1 : ℕ) : ℝ) * x⌋ : ℤ) := by
      rw [Int.fract]; ring
    rw [h2, Int.fract_add_intCast]
  -- Step 1: For fixed `x`, apply 1D rotation invariance in `y`!
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..1, residueBitR qa a x y * residueBitR qb b x y =
        ∫ u in (0 : ℝ)..1, (if u < qa then (1 : ℝ) else 0) *
          (if Int.fract (u + (d : ℝ) * x) < qb then (1 : ℝ) else 0) := by
    intro x
    let g : ℝ → ℝ := fun u =>
      (if u < qa then (1 : ℝ) else 0) * (if Int.fract (u + (d : ℝ) * x) < qb then (1 : ℝ) else 0)
    have hg_int : IntervalIntegrable g volume 0 1 := by
      have hmeas : Measurable g :=
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const).mul
        (Measurable.ite (measurableSet_lt (measurable_fract.comp (measurable_id.add measurable_const))
          measurable_const) measurable_const measurable_const)
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
        hmeas.aestronglyMeasurable ?_
      filter_upwards with u
      dsimp only [g]
      split_ifs <;> simp
    have hrot := intervalIntegral_fract_shift (((a + 1 : ℕ) : ℝ) * x) g hg_int
    rw [← hrot]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [residueBitR, g, hshift_eq x y]
  simp_rw [hinner]
  -- Step 2: Swap integrals on `[0, 1] × [0, 1]` via Fubini (`integral_integral_swap`)!
  let F : ℝ × ℝ → ℝ := fun p =>
    (if p.2 < qa then (1 : ℝ) else 0) * (if Int.fract (p.2 + (d : ℝ) * p.1) < qb then (1 : ℝ) else 0)
  have hF_meas : Measurable F :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const).mul
    (Measurable.ite (measurableSet_lt (measurable_fract.comp
      (measurable_snd.add (measurable_const.mul measurable_fst)))
      measurable_const) measurable_const measurable_const)
  have hF_int : Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) hF_meas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [F]
    split_ifs <;> simp
  have hswap : ∫ x in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, F (x, u) =
      ∫ u in Set.Ioc (0 : ℝ) 1, ∫ x in Set.Ioc (0 : ℝ) 1, F (x, u) :=
    MeasureTheory.integral_integral_swap hF_int
  simp only [intervalIntegral.integral_of_le zero_le_one]
  change ∫ x in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, F (x, u) = qa * qb
  rw [hswap]
  -- Step 3: Evaluate the inner `x`-integral using Corollary 2 (`intervalIntegral_fract_mul_nat_shift_lt`)!
  have hinner_x : ∀ u : ℝ,
      ∫ x in Set.Ioc (0 : ℝ) 1, F (x, u) = (if u < qa then (1 : ℝ) else 0) * qb := by
    intro u
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul (if u < qa then (1 : ℝ) else 0)]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral_fract_mul_nat_shift_lt u qb hqb0 hqb1 d hd_pos
  simp_rw [hinner_x, MeasureTheory.integral_mul_const]
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_ite_lt_one 0 1 qa zero_le_one]
  simp [min_eq_right hqa1, max_eq_right hqa0]

/-- A general quadratic form `F(B) = c₀ + ∑_i c_i B_i + ∑_{i < j} c_{ij} B_i B_j`
in `r` binary/real variables (used by BOTH Lemma `lem:pack` and deterministic MIS!). -/
structure QuadForm (r : ℕ) where
  c0 : ℝ
  lin : Fin r → ℝ
  quad : Fin r → Fin r → ℝ

def QuadForm.eval {r : ℕ} (Q : QuadForm r) (x : Fin r → ℝ) : ℝ :=
  Q.c0 + (∑ i : Fin r, Q.lin i * x i) +
    ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
      Q.quad i j * (x i * x j)

/-- Helper: finite pointwise sum of interval-integrable real functions is interval-integrable. -/
lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i t hi ih =>
      have hi_int := hf i (Finset.mem_insert_self i t)
      have ht_int := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sum_insert hi] using hi_int.add ht_int

/-- Exact quadratic expectation preservation (Section 3, lines 922–925):
under `B_i(x, y) = 1[{y + (i+1) x} < q_i]` for uniform `(x, y) ∈ [0, 1)²`,
the continuous expectation of ANY quadratic form `Q(B(x, y))` equals `Q(q)`! -/
theorem continuous_quadratic_expectation_eq {r : ℕ} (Q : QuadForm r) (q : Fin r → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Q.eval (fun i => residueBitR (q i) i.val x y) = Q.eval q := by
  -- Integrability helpers on `[0, 1]`.
  have hbit_int_y : ∀ (i : Fin r) (x : ℝ),
      IntervalIntegrable (fun y => residueBitR (q i) i.val x y) volume 0 1 := by
    intro i x
    have hm : Measurable (fun y => residueBitR (q i) i.val x y) :=
      Measurable.ite (measurableSet_lt (measurable_fract.comp (measurable_id.add measurable_const))
        measurable_const) measurable_const measurable_const
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hm.aestronglyMeasurable ?_
    filter_upwards with y; dsimp only [residueBitR]; split_ifs <;> simp
  have hprod_int_y : ∀ (i j : Fin r) (x : ℝ),
      IntervalIntegrable (fun y => residueBitR (q i) i.val x y * residueBitR (q j) j.val x y)
        volume 0 1 := by
    intro i j x
    have hm : Measurable (fun y => residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) :=
      (Measurable.ite (measurableSet_lt (measurable_fract.comp (measurable_id.add measurable_const))
        measurable_const) measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_lt (measurable_fract.comp (measurable_id.add measurable_const))
        measurable_const) measurable_const measurable_const)
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hm.aestronglyMeasurable ?_
    filter_upwards with y; dsimp only [residueBitR]; split_ifs <;> simp
  have hprod_int_x : ∀ (i j : Fin r),
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1,
        residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) volume 0 1 := by
    intro i j
    have hm2 : Measurable (fun p : ℝ × ℝ =>
        residueBitR (q i) i.val p.1 p.2 * residueBitR (q j) j.val p.1 p.2) :=
      (Measurable.ite (measurableSet_lt (measurable_fract.comp
        (measurable_snd.add (measurable_const.mul measurable_fst)))
        measurable_const) measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_lt (measurable_fract.comp
        (measurable_snd.add (measurable_const.mul measurable_fst)))
        measurable_const) measurable_const measurable_const)
    have hmx : Measurable (fun x : ℝ => ∫ y in Set.Ioc (0 : ℝ) 1,
        residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) :=
      hm2.stronglyMeasurable.integral_prod_right'.measurable
    have hmx' : Measurable (fun x : ℝ => ∫ y in (0 : ℝ)..1,
        residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) := by
      simpa only [intervalIntegral.integral_of_le zero_le_one] using hmx
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hmx'.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun y _ => by
      dsimp only [residueBitR]; split_ifs <;> norm_num)]
    calc ∫ y in (0 : ℝ)..1, residueBitR (q i) i.val x y * residueBitR (q j) j.val x y
        ≤ ∫ _y in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (hprod_int_y i j x) intervalIntegrable_const
            fun y _ => by dsimp only [residueBitR]; split_ifs <;> norm_num
      _ = 1 := by simp
  -- Push the `y`-integral through `QuadForm.eval`.
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..1, Q.eval (fun i => residueBitR (q i) i.val x y) =
        Q.c0 + (∑ i : Fin r, Q.lin i * q i) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          Q.quad i j * ∫ y in (0 : ℝ)..1,
            residueBitR (q i) i.val x y * residueBitR (q j) j.val x y := by
    intro x
    dsimp only [QuadForm.eval]
    have h1 : IntervalIntegrable (fun y => ∑ i : Fin r, Q.lin i * residueBitR (q i) i.val x y) volume 0 1 :=
      intervalIntegrable_finset_sum_fun Finset.univ (fun i y => Q.lin i * residueBitR (q i) i.val x y) 0 1
        fun i _ => (hbit_int_y i x).const_mul (Q.lin i)
    have h2_i : ∀ i : Fin r, IntervalIntegrable (fun y =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          Q.quad i j * (residueBitR (q i) i.val x y * residueBitR (q j) j.val x y)) volume 0 1 := fun i =>
      intervalIntegrable_finset_sum_fun (Finset.univ.filter (fun j : Fin r => i.val < j.val))
        (fun j y => Q.quad i j * (residueBitR (q i) i.val x y * residueBitR (q j) j.val x y)) 0 1
        fun j _ => (hprod_int_y i j x).const_mul (Q.quad i j)
    have h2 : IntervalIntegrable (fun y => ∑ i : Fin r,
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          Q.quad i j * (residueBitR (q i) i.val x y * residueBitR (q j) j.val x y)) volume 0 1 :=
      intervalIntegrable_finset_sum_fun Finset.univ _ 0 1 fun i _ => h2_i i
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
      intervalIntegral.integral_add intervalIntegrable_const h1]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    congr 1
    · congr 1
      rw [intervalIntegral.integral_finsetSum fun i _ => (hbit_int_y i x).const_mul (Q.lin i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      dsimp only [residueBitR]
      rw [intervalIntegral_fract_shift_lt _ _ (hq i).1 (hq i).2]
    · rw [intervalIntegral.integral_finsetSum fun i _ => h2_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => (hprod_int_y i j x).const_mul (Q.quad i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  have hsum_i : ∀ i : Fin r, IntervalIntegrable (fun x =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
        Q.quad i j * ∫ y in (0 : ℝ)..1,
          residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) volume 0 1 := fun i =>
    intervalIntegrable_finset_sum_fun (Finset.univ.filter (fun j : Fin r => i.val < j.val))
      (fun j x => Q.quad i j * ∫ y in (0 : ℝ)..1, residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) 0 1
      fun j _ => (hprod_int_x i j).const_mul (Q.quad i j)
  have hsum_int : IntervalIntegrable (fun x => ∑ i : Fin r,
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
        Q.quad i j * ∫ y in (0 : ℝ)..1,
          residueBitR (q i) i.val x y * residueBitR (q j) j.val x y) volume 0 1 :=
    intervalIntegrable_finset_sum_fun Finset.univ _ 0 1 fun i _ => hsum_i i
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum_int]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  dsimp only [QuadForm.eval]
  congr 1
  rw [intervalIntegral.integral_finsetSum fun i _ => hsum_i i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hprod_int_x i j).const_mul (Q.quad i j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i.val ≠ j.val := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [intervalIntegral.integral_const_mul,
    continuous_residue_pairwise_indep (hq i).1 (hq i).2 (hq j).1 (hq j).2 hij]

/-- Section 3 (Bit complexity, lines 944–949): Division-free integer threshold test!
For `x, y ∈ [0, 1)`, `q ∈ [0, 1]`, and `i < r`:
`Int.fract (y + (i + 1) * x) < q ↔ ∃ k ≤ r + 1, (k : ℝ) ≤ y + (i + 1) * x ∧ y + (i + 1) * x < k + q`! -/
theorem division_free_residue_test {r : ℕ} (i : Fin r) {x y q : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Int.fract (y + ((i.val + 1 : ℕ) : ℝ) * x) < q ↔
      ∃ k : ℕ, k ≤ r + 1 ∧
        (k : ℝ) ≤ y + ((i.val + 1 : ℕ) : ℝ) * x ∧
        y + ((i.val + 1 : ℕ) : ℝ) * x < (k : ℝ) + q := by
  set z := y + ((i.val + 1 : ℕ) : ℝ) * x
  have hz0 : 0 ≤ z := by positivity
  have hz_lt : z < ((r + 1 : ℕ) : ℝ) := by
    have h1 : ((i.val + 1 : ℕ) : ℝ) * x ≤ ((i.val + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg _)
    have h2 : ((i.val + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast i.isLt
    have h3 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    linarith
  constructor
  · intro hlt
    let k : ℕ := ⌊z⌋₊
    have hk_le : (k : ℝ) ≤ z := Nat.floor_le hz0
    have hk_eq : (k : ℤ) = ⌊z⌋ := Int.natCast_floor_eq_floor hz0
    have hfr : Int.fract z = z - (k : ℝ) := by rw [Int.fract, ← hk_eq]; norm_cast
    have hk_bound : k ≤ r + 1 := by
      have : (k : ℝ) < ((r + 1 : ℕ) : ℝ) := lt_of_le_of_lt hk_le hz_lt
      have : k < r + 1 := by exact_mod_cast this
      omega
    exact ⟨k, hk_bound, hk_le, by linarith⟩
  · rintro ⟨k, _, hk1, hk2⟩
    have hfl : ⌊z⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hk1, by
        have : (k : ℝ) + q ≤ (k : ℝ) + 1 := by linarith
        exact_mod_cast lt_of_lt_of_le hk2 this⟩
    rw [Int.fract, hfl]
    push_cast
    linarith

/-- Section 3 (Bit complexity, lines 955–962): Common-denominator clearing identity!
Given positive denominators `D : Fin r → ℚ` (`∀ i, D i ≠ 0`), let `Δ = ∏ k, (D k)²` and
`P i = ∏_{j ≠ i} D j`. Then scaling a linear + pairwise-product rational score by `Δ`
clears EVERY denominator cleanly without division:
`Δ * (∑ i, a i / D i + ∑_{i < j} b i j / (D i * D j)) =
  ∑ i, a i * (P i * ∏ k, D k) + ∑_{i < j} b i j * (P i * P j)`! -/
theorem common_denom_clearing {r : ℕ} (D : Fin r → ℚ) (hD : ∀ i, D i ≠ 0)
    (a : Fin r → ℚ) (b : Fin r → Fin r → ℚ) :
    let prodD : ℚ := ∏ k : Fin r, D k
    let Delta : ℚ := ∏ k : Fin r, (D k) ^ 2
    let P : Fin r → ℚ := fun i => ∏ j ∈ Finset.univ.erase i, D j
    Delta * ((∑ i : Fin r, a i / D i) +
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
        b i j / (D i * D j)) =
    (∑ i : Fin r, a i * (P i * prodD)) +
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
        b i j * (P i * P j) := by
  intro prodD Delta P
  have hDelta : Delta = prodD * prodD := by
    dsimp only [Delta, prodD]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => sq (D k)
  have hPD : ∀ i : Fin r, P i * D i = prodD := fun i => by
    dsimp only [P, prodD]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hDi := hD i
    rw [hDelta, ← hPD i]
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hDi := hD i
    have hDj := hD j
    rw [hDelta]
    have h1 : prodD * prodD = (P i * D i) * (P j * D j) := by rw [hPD i, hPD j]
    rw [h1]
    field_simp

end ContinuousResidues

/-! ### Finite Deterministic Line-Arrangement Cell-Midpoint Search & Computable Solver -/

section FiniteCellSearch

/-- Exact constancy of `residueBitR` on any open trapezoid cell avoiding all arrangement lines
`y + (i+1) x = j` and `y + (i+1) x = j + q_i` (`0 ≤ j ≤ r + 1`).
If two points `(x₁, y₁), (x₂, y₂) ∈ (0, 1)²` lie on a segment that intersects NO
arrangement line, then `residueBitR (q i) i x₁ y₁ = residueBitR (q i) i x₂ y₂`! -/
theorem residueBit_constant_on_line_free_segment {r : ℕ} (q : Fin r → ℝ)
    (_hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {x₁ y₁ x₂ y₂ : ℝ}
    (hx1 : 0 < x₁ ∧ x₁ < 1) (hy1 : 0 < y₁ ∧ y₁ < 1)
    (hx2 : 0 < x₂ ∧ x₂ < 1) (hy2 : 0 < y₂ ∧ y₂ < 1)
    (hfree : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      let xt := (1 - t) * x₁ + t * x₂
      let yt := (1 - t) * y₁ + t * y₂
      ∀ (i : Fin r) (j : ℕ), j ≤ r + 1 →
        yt + ((i.val + 1 : ℕ) : ℝ) * xt ≠ (j : ℝ) ∧
        yt + ((i.val + 1 : ℕ) : ℝ) * xt ≠ (j : ℝ) + q i) :
    ∀ i : Fin r, residueBitR (q i) i.val x₁ y₁ = residueBitR (q i) i.val x₂ y₂ := by
  intro i
  set z₁ := y₁ + ((i.val + 1 : ℕ) : ℝ) * x₁
  set z₂ := y₂ + ((i.val + 1 : ℕ) : ℝ) * x₂
  have hno_hit : ∀ (j : ℕ), j ≤ r + 1 →
      (¬ ((z₁ ≤ (j : ℝ) ∧ (j : ℝ) ≤ z₂) ∨ (z₂ ≤ (j : ℝ) ∧ (j : ℝ) ≤ z₁))) ∧
      (¬ ((z₁ ≤ (j : ℝ) + q i ∧ (j : ℝ) + q i ≤ z₂) ∨ (z₂ ≤ (j : ℝ) + q i ∧ (j : ℝ) + q i ≤ z₁))) := by
    intro j hj
    have haux : ∀ w : ℝ, (∀ t, 0 ≤ t → t ≤ 1 →
        ((1 - t) * y₁ + t * y₂) + ((i.val + 1 : ℕ) : ℝ) * ((1 - t) * x₁ + t * x₂) ≠ w) →
        ¬ ((z₁ ≤ w ∧ w ≤ z₂) ∨ (z₂ ≤ w ∧ w ≤ z₁)) := by
      intro w hne hbet
      by_cases heq : z₁ = z₂
      · have h0 := hne 0 le_rfl zero_le_one
        have : w = z₁ := by rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        apply h0; rw [this]; dsimp only [z₁]; ring
      · let t := (w - z₁) / (z₂ - z₁)
        have ht0 : 0 ≤ t := by
          rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_nonneg (by linarith) (by linarith)
          · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        have ht1 : t ≤ 1 := by
          rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlt : z₁ < z₂ := lt_of_le_of_ne (by linarith) heq
            rw [div_le_one (by linarith)]; linarith
          · have hgt : z₂ < z₁ := lt_of_le_of_ne (by linarith) (Ne.symm heq)
            rw [div_le_one_of_neg (by linarith)]; linarith
        apply hne t ht0 ht1
        have hnz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        calc ((1 - t) * y₁ + t * y₂) + ((i.val + 1 : ℕ) : ℝ) * ((1 - t) * x₁ + t * x₂)
            = (1 - t) * z₁ + t * z₂ := by dsimp only [z₁, z₂]; ring
          _ = w := by dsimp only [t]; field_simp; ring
    exact ⟨haux (j : ℝ) (fun t ht0 ht1 => (hfree t ht0 ht1 i j hj).1),
      haux ((j : ℝ) + q i) (fun t ht0 ht1 => (hfree t ht0 ht1 i j hj).2)⟩
  -- Both `z₁` and `z₂` lie in `(0, r + 1)` and have the SAME floor `k ≤ r + 1`, and lie on the same side of `k + q i`!
  have hz1_0 : 0 ≤ z₁ := by
    have hx1' := hx1.1.le; have hy1' := hy1.1.le; positivity
  have hz2_0 : 0 ≤ z₂ := by
    have hx2' := hx2.1.le; have hy2' := hy2.1.le; positivity
  have hz1_lt : z₁ < ((r + 1 : ℕ) : ℝ) := by
    have h1 : ((i.val + 1 : ℕ) : ℝ) * x₁ ≤ ((i.val + 1 : ℕ) : ℝ) := by nlinarith [hx1.2]
    have h2 : ((i.val + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast i.isLt
    have h3 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    linarith [hy1.2]
  have hz2_lt : z₂ < ((r + 1 : ℕ) : ℝ) := by
    have h1 : ((i.val + 1 : ℕ) : ℝ) * x₂ ≤ ((i.val + 1 : ℕ) : ℝ) := by nlinarith [hx2.2]
    have h2 : ((i.val + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast i.isLt
    have h3 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    linarith [hy2.2]
  let k₁ : ℕ := ⌊z₁⌋₊
  let k₂ : ℕ := ⌊z₂⌋₊
  have hk1_le : k₁ ≤ r + 1 := by
    have h1 : (k₁ : ℝ) < ((r + 1 : ℕ) : ℝ) := lt_of_le_of_lt (Nat.floor_le hz1_0) hz1_lt
    have h2 : k₁ < r + 1 := by exact_mod_cast h1
    omega
  have hk2_le : k₂ ≤ r + 1 := by
    have h1 : (k₂ : ℝ) < ((r + 1 : ℕ) : ℝ) := lt_of_le_of_lt (Nat.floor_le hz2_0) hz2_lt
    have h2 : k₂ < r + 1 := by exact_mod_cast h1
    omega
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk2_ge : (k₁ + 1 : ℕ) ≤ k₂ := hlt
      have hmid1 : z₁ ≤ (k₂ : ℝ) := by
        have h1 : z₁ < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one z₁
        have h2 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk2_ge
        linarith
      exact (hno_hit k₂ hk2_le).1 (Or.inl ⟨hmid1, Nat.floor_le hz2_0⟩)
    · have hk1_ge : (k₂ + 1 : ℕ) ≤ k₁ := hlt
      have hmid2 : z₂ ≤ (k₁ : ℝ) := by
        have h1 : z₂ < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one z₂
        have h2 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hk1_ge
        linarith
      exact (hno_hit k₁ hk1_le).1 (Or.inr ⟨hmid2, Nat.floor_le hz1_0⟩)
  -- Since `k₁ = k₂`, `Int.fract z₁ = z₁ - k₁` and `Int.fract z₂ = z₂ - k₁` lie on the same side of `q i`!
  have hfr1 : Int.fract z₁ = z₁ - (k₁ : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hz1_0]; norm_cast
  have hfr2 : Int.fract z₂ = z₂ - (k₁ : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hz2_0]
    push_cast
    change z₂ - (k₂ : ℝ) = z₂ - (k₁ : ℝ)
    rw [hk_eq]
  dsimp only [residueBitR]
  change (if Int.fract z₁ < q i then (1 : ℝ) else 0) = if Int.fract z₂ < q i then 1 else 0
  rw [hfr1, hfr2]
  by_cases h1 : z₁ - (k₁ : ℝ) < q i <;> by_cases h2 : z₂ - (k₁ : ℝ) < q i
  · simp [h1, h2]
  · exfalso; exact (hno_hit k₁ hk1_le).2 (Or.inl ⟨by linarith, by linarith⟩)
  · exfalso; exact (hno_hit k₁ hk1_le).2 (Or.inr ⟨by linarith, by linarith⟩)
  · simp [h1, h2]

/-- Exact continuous-to-pointwise derandomization on `[0, 1)²`:
if a finite family of disjoint measurable cells `cells` covers `[0, 1)²` up to measure zero,
each cell has positive area and constant bit vector equal to `B(mid)`, and `Q(B(x, y))`
has continuous integral `Q(q)`, then SOME cell midpoint attains `Q(B(mid)) ≥ Q(q)`! -/
theorem exists_sample_attaining_expectation {r : ℕ} (Q : QuadForm r) (q : Fin r → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {C : Type*} [DecidableEq C] (cells : Finset C)
    (area : C → ℝ) (mid : C → ℝ × ℝ)
    (harea_pos : ∀ c ∈ cells, 0 < area c)
    (harea_sum : ∑ c ∈ cells, area c = 1)
    (havg : ∑ c ∈ cells, area c * Q.eval (fun i => residueBitR (q i) i.val (mid c).1 (mid c).2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Q.eval (fun i => residueBitR (q i) i.val x y)) :
    ∃ c ∈ cells, Q.eval q ≤ Q.eval (fun i => residueBitR (q i) i.val (mid c).1 (mid c).2) := by
  by_contra hnone
  push Not at hnone
  have hne : cells.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at harea_sum
    norm_num at harea_sum
  have hstrict : ∑ c ∈ cells, area c * Q.eval (fun i => residueBitR (q i) i.val (mid c).1 (mid c).2) <
      ∑ c ∈ cells, area c * Q.eval q := by
    refine Finset.sum_lt_sum (fun c hc => mul_le_mul_of_nonneg_left (hnone c hc).le (harea_pos c hc).le) ?_
    obtain ⟨c₀, hc₀⟩ := hne
    exact ⟨c₀, hc₀, mul_lt_mul_of_pos_left (hnone c₀ hc₀) (harea_pos c₀ hc₀)⟩
  rw [← Finset.sum_mul, harea_sum, one_mul] at hstrict
  rw [havg, continuous_quadratic_expectation_eq Q q hq] at hstrict
  exact lt_irrefl _ hstrict

/-- Exact rational fractional part `{a} = a - ⌊a⌋` for computable `fixBitsComp`. -/
def ratFract (a : ℚ) : ℚ := a - (⌊a⌋ : ℚ)

/-- Computable rational residue bit vector `B_i(x, y) = decide ({y + (i+1) x} < q_i)`. -/
def residueBitsComp (q : List ℚ) (x y : ℚ) : List Bool :=
  q.zipIdx.map fun (qi, i) => decide (ratFract (y + ((i + 1 : ℕ) : ℚ) * x) < qi)

/-- Insertion-sort deduplication for small rational lists (100% computable, zero `partial`). -/
def sortDedupRat : List ℚ → List ℚ
  | [] => []
  | a :: as =>
      let rec insertOrd (x : ℚ) : List ℚ → List ℚ
        | [] => [x]
        | h :: t => if x < h then x :: h :: t else if x == h then h :: t else h :: insertOrd x t
      insertOrd a (sortDedupRat as)

/-- Computable line-arrangement cell-midpoint distribution `(bitVector, mass)` from Section 3
(lines 928–941), exact over `ℚ`! -/
def residueCellsComp (q : List ℚ) : List (List Bool × ℚ) :=
  -- Lines `y = m * x + c`, where `m = -(i+1)` and `c = j` or `c = j + q_i`, plus `y = 0, 1`.
  let sloped : List (ℚ × ℚ) :=
    q.zipIdx.flatMap fun (qi, i) =>
      let slope : ℚ := -(((i + 1 : ℕ) : ℚ))
      (List.range (i + 2)).flatMap fun j =>
        [(slope, (j : ℚ)), (slope, (j : ℚ) + qi)]
  let lines : List (ℚ × ℚ) := ((0, 0) :: (0, 1) :: sloped).eraseDups
  let interXs : List ℚ :=
    lines.flatMap fun (m1, c1) =>
      lines.filterMap fun (m2, c2) =>
        if m1 == m2 then none
        else
          let x := (c2 - c1) / (m1 - m2)
          let y := m1 * x + c1
          if decide (0 < x ∧ x < 1 ∧ 0 ≤ y ∧ y ≤ 1) then some x else none
  let xs : List ℚ := sortDedupRat (0 :: 1 :: interXs)
  let slabs : List (ℚ × ℚ) := xs.zip xs.tail
  slabs.flatMap fun (xL, xR) =>
    let xMid := (xL + xR) / 2
    let ysRaw := lines.filterMap fun (m, c) =>
      let y := m * xMid + c
      if decide (0 ≤ y ∧ y ≤ 1) then some y else none
    let ys := sortDedupRat (0 :: 1 :: ysRaw)
    (ys.zip ys.tail).map fun (yLo, yHi) =>
      let yMid := (yLo + yHi) / 2
      (residueBitsComp q xMid yMid, (yHi - yLo) * (xR - xL))

/-- Computable deterministic bit-fixing selector maximizing `score : List Bool → ℚ`
over all open-cell midpoints of the line arrangement! -/
def fixBitsComp (q : List ℚ) (score : List Bool → ℚ) : List Bool × ℚ :=
  let cells := residueCellsComp q
  match cells with
  | [] => ([], 0)
  | (b0, _) :: rest =>
      rest.foldl (fun (bestB, bestS) (b, _) =>
        let s := score b
        if bestS < s then (b, s) else (bestB, bestS)) (b0, score b0)

end FiniteCellSearch

end PetersenNC
