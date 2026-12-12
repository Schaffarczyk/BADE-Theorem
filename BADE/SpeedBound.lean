/-
  BADE – the speed bound (L2): what would be enough
  =================================================

  The open statement L2 (`OpenLipschitz` in `Reduction.lean`) asks for a bound `M`
  of the speed on the sheet and near the edge (`SpeedBound F M δ`).  This file does
  not prove such a bound.  It reduces it to weaker inputs.  No `sorry`.

  Part A, product bound.  On the sheet `|v⁺|² - |v⁻|² = 8/9` (Bernoulli, proved in
  `Topology.lean` from the position of the two sides).  Hence a bound `P` of the
  product `|v⁺| |v⁻|` already bounds both factors by `√(P + 8/9)`.
    * `speeds_le_of_product_jump`, `speeds_le_of_product`   the algebra
    * `IsBetzFlow.sheet_speed_of_product`                   product bound ⇒ speed bound
    * `product_le_of_sheet_speed`                           the converse, `P = M²`
  A bound of the product of the two one-sided gradients is what a monotonicity
  formula of Alt–Caffarelli–Friedman type gives for the two phases `(ψ - ψe)^±`.
  That formula is NOT proved here.

  Part B, pressure bound.  The head is `1/2` in the fluid connected to upstream
  infinity and `1/2 - 4/9 = 1/18` behind the disc, so the speed is a function of
  the pressure: `|v|² = 1 - 2p` and `|v|² = 1/9 - 2p`.
    * `IsBetzFlow.sheet_speed_sq_plus`, `IsBetzFlow.sheet_speed_sq_minus`,
      `IsBetzFlow.sheet_speed_of_pressure`                                on the sheet
    * `IsBetzFlow.speed_of_pressure`                                      in the fluid
    * `IsBetzFlow.speedBound_of_pressure`      a lower pressure bound gives `SpeedBound`
    * `IsBetzFlow.pressure_ge_of_speed`, `IsBetzFlow.pSheet_ge_of_speed`   the converse
    * `IsBetzFlow.exists_speedBound_iff_pressure`   both together: L2 for `F` says
      exactly that there is no infinite suction on the sheet and near the edge
  A lower bound of the pressure is NOT proved here.  L2 remains open.
-/
import Mathlib
import BADE.Reduction

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### Part A: the product of the two one-sided speeds -/

/-- If `a² - b² = J ≥ 0` and `a b ≤ P` then `b ≤ √P` and `a ≤ √(P + J)`. -/
theorem speeds_le_of_product_jump {a b P J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hjump : a ^ 2 - b ^ 2 = J) (hP : a * b ≤ P) :
    b ≤ Real.sqrt P ∧ a ≤ Real.sqrt (P + J) := by
  have hba : b ≤ a := (sq_le_sq₀ hb ha).mp (by linarith)
  have hb2 : b ^ 2 ≤ P := by nlinarith [mul_le_mul_of_nonneg_right hba hb]
  exact ⟨Real.le_sqrt_of_sq_le hb2, Real.le_sqrt_of_sq_le (by linarith)⟩

/-- The case of the Betz disc, `J = 8/9`. -/
theorem speeds_le_of_product {a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hjump : a ^ 2 - b ^ 2 = 8 / 9) (hP : a * b ≤ P) :
    b ≤ Real.sqrt P ∧ a ≤ Real.sqrt (P + 8 / 9) :=
  speeds_le_of_product_jump ha hb (by norm_num) hjump hP

/-- **Product bound ⇒ speed bound on the sheet.**  `P` bounds the product of the
speeds on the two sides of the sheet; then `√(P + 8/9)` bounds both speeds. -/
theorem IsBetzFlow.sheet_speed_of_product {F : Flow} (h : IsBetzFlow F) {P : ℝ}
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hP : ∀ s, 0 < s → eucl (F.velPlus s) * eucl (F.velMinus s) ≤ P) :
    ∀ s, 0 < s → eucl (F.velPlus s) ≤ Real.sqrt (P + 8 / 9) ∧
      eucl (F.velMinus s) ≤ Real.sqrt (P + 8 / 9) := by
  intro s hs
  obtain ⟨hm, hp⟩ := speeds_le_of_product (eucl_nonneg _) (eucl_nonneg _)
    (h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs)) (hP s hs)
  exact ⟨hp, hm.trans (Real.sqrt_le_sqrt (by linarith))⟩

/-- **Converse.**  A bound `M` of both speeds bounds the product by `M²`. -/
theorem product_le_of_sheet_speed {F : Flow} {M : ℝ}
    (hM : ∀ s, 0 < s → eucl (F.velPlus s) ≤ M ∧ eucl (F.velMinus s) ≤ M) :
    ∀ s, 0 < s → eucl (F.velPlus s) * eucl (F.velMinus s) ≤ M ^ 2 := by
  intro s hs
  obtain ⟨hp, hm⟩ := hM s hs
  rw [sq]
  exact mul_le_mul hp hm (eucl_nonneg _) ((eucl_nonneg _).trans hp)

/-! ### Part B: the pressure -/

/-- **Bernoulli on the outer side of the sheet:** `|v⁺|² = 1 - 2p`. -/
theorem IsBetzFlow.sheet_speed_sq_plus {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s)
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s)) :
    eucl (F.velPlus s) ^ 2 = 1 - 2 * F.pSheet s := by
  have e : F.pSheet s + eucl (F.velPlus s) ^ 2 / 2 = 1 / 2 :=
    tendsto_nhds_unique (h.head_sheet_plus hs)
      (tendsto_const_nhds.congr'
        (hplus.mono fun _ hε => (h.head_eq_half_of_reachesUpstream hε).symm))
  linarith

/-- **Bernoulli on the wake side of the sheet:** `|v⁻|² = 1/9 - 2p`. -/
theorem IsBetzFlow.sheet_speed_sq_minus {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s)
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)) :
    eucl (F.velMinus s) ^ 2 = 1 / 9 - 2 * F.pSheet s := by
  have e : F.pSheet s + eucl (F.velMinus s) ^ 2 / 2 = 1 / 2 - 4 / 9 :=
    tendsto_nhds_unique (h.head_sheet_minus hs)
      (tendsto_const_nhds.congr' (hminus.mono fun _ hε => (h.head_of_behindDisc hε).symm))
  linarith

/-- **Pressure bound ⇒ speed bound on the sheet.** -/
theorem IsBetzFlow.sheet_speed_of_pressure {F : Flow} (h : IsBetzFlow F) {pmin : ℝ}
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hp : ∀ s, 0 < s → pmin ≤ F.pSheet s) :
    ∀ s, 0 < s → eucl (F.velPlus s) ≤ Real.sqrt (1 - 2 * pmin) ∧
      eucl (F.velMinus s) ≤ Real.sqrt (1 / 9 - 2 * pmin) ∧
      eucl (F.velMinus s) ≤ Real.sqrt (1 - 2 * pmin) := by
  intro s hs
  have e1 := h.sheet_speed_sq_plus hs (outer_side s hs)
  have e2 := h.sheet_speed_sq_minus hs (wake_side s hs)
  have := hp s hs
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), Real.le_sqrt_of_sq_le (by linarith),
    Real.le_sqrt_of_sq_le (by linarith)⟩

/-- The head in terms of the speed. -/
theorem Flow.head_eq_eucl (F : Flow) (q : ℝ × ℝ) :
    F.head q = F.p q + eucl (F.vel q) ^ 2 / 2 := by
  rw [eucl_sq]; rfl

/-- In fluid of either kind `1/9 - 2p ≤ |v|² ≤ 1 - 2p`. -/
theorem IsBetzFlow.speed_sq_bounds {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ}
    (hq : ReachesUpstream F q ∨ BehindDisc F q) :
    1 / 9 - 2 * F.p q ≤ eucl (F.vel q) ^ 2 ∧ eucl (F.vel q) ^ 2 ≤ 1 - 2 * F.p q := by
  have e := F.head_eq_eucl q
  rcases hq with hq | hq
  · rw [h.head_eq_half_of_reachesUpstream hq] at e
    constructor <;> linarith
  · rw [h.head_of_behindDisc hq] at e
    constructor <;> linarith

/-- **Pressure bound ⇒ speed bound in the fluid.** -/
theorem IsBetzFlow.speed_of_pressure {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ} {pmin : ℝ}
    (hq : ReachesUpstream F q ∨ BehindDisc F q) (hp : pmin ≤ F.p q) :
    eucl (F.vel q) ≤ Real.sqrt (1 - 2 * pmin) :=
  Real.le_sqrt_of_sq_le (by linarith [(h.speed_sq_bounds hq).2])

/-- **A lower bound of the pressure gives `SpeedBound`.**  The pressure is at least
`pmin` on the sheet and in the fluid within distance `δ` of the edge, where every
fluid point is connected to upstream infinity or lies behind the disc.
(`pmin < 1/2` need not be assumed: `|v⁻|² = 1/9 - 2p ≥ 0` forces `pmin ≤ 1/18`.) -/
theorem IsBetzFlow.speedBound_of_pressure {F : Flow} (h : IsBetzFlow F) {pmin δ : ℝ}
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hδ : 0 < δ) (hsheet : ∀ s, 0 < s → pmin ≤ F.pSheet s)
    (hedge : ∀ q ∈ F.region, rho q < δ →
      (ReachesUpstream F q ∨ BehindDisc F q) ∧ pmin ≤ F.p q) :
    SpeedBound F (Real.sqrt (1 - 2 * pmin)) δ := by
  have hpmin : pmin ≤ 1 / 18 := by
    have e := h.sheet_speed_sq_minus one_pos (wake_side 1 one_pos)
    have := hsheet 1 one_pos
    nlinarith [sq_nonneg (eucl (F.velMinus 1))]
  refine ⟨Real.sqrt_pos.mpr (by linarith), hδ, fun s hs => ?_, fun q hq hρ => ?_⟩
  · obtain ⟨h1, -, h3⟩ := h.sheet_speed_of_pressure outer_side wake_side hsheet s hs
    exact ⟨h1, h3⟩
  · exact h.speed_of_pressure (hedge q hq hρ).1 (hedge q hq hρ).2

/-- **Converse in the fluid.**  Speed at most `M` gives `p ≥ 1/18 - M²/2`. -/
theorem IsBetzFlow.pressure_ge_of_speed {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ} {M : ℝ}
    (hq : ReachesUpstream F q ∨ BehindDisc F q) (hM : eucl (F.vel q) ≤ M) :
    1 / 18 - M ^ 2 / 2 ≤ F.p q := by
  have h1 := (h.speed_sq_bounds hq).1
  have h2 := pow_le_pow_left₀ (eucl_nonneg (F.vel q)) hM 2
  linarith

/-- **Converse on the sheet.**  Only the wake side is needed. -/
theorem IsBetzFlow.pSheet_ge_of_speed {F : Flow} (h : IsBetzFlow F) {s M : ℝ} (hs : 0 < s)
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hM : eucl (F.velMinus s) ≤ M) :
    1 / 18 - M ^ 2 / 2 ≤ F.pSheet s := by
  have h1 := h.sheet_speed_sq_minus hs hminus
  have h2 := pow_le_pow_left₀ (eucl_nonneg (F.velMinus s)) hM 2
  linarith

/-- **Speed bound ⇔ no infinite suction.**  If near the edge every fluid point is
connected to upstream infinity or lies behind the disc, then `F` has a speed bound
(the conclusion of L2) if and only if the pressure is bounded below on the sheet
and near the edge. -/
theorem IsBetzFlow.exists_speedBound_iff_pressure {F : Flow} (h : IsBetzFlow F) {δ₀ : ℝ}
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hδ₀ : 0 < δ₀)
    (hpos : ∀ q ∈ F.region, rho q < δ₀ → ReachesUpstream F q ∨ BehindDisc F q) :
    (∃ M δ : ℝ, SpeedBound F M δ) ↔
      ∃ pmin δ : ℝ, 0 < δ ∧ (∀ s, 0 < s → pmin ≤ F.pSheet s) ∧
        (∀ q ∈ F.region, rho q < δ → pmin ≤ F.p q) := by
  constructor
  · rintro ⟨M, δ, -, hδ, hsh, hed⟩
    refine ⟨1 / 18 - M ^ 2 / 2, min δ δ₀, lt_min hδ hδ₀, fun s hs => ?_, fun q hq hρ => ?_⟩
    · exact h.pSheet_ge_of_speed hs (wake_side s hs) (hsh s hs).2
    · exact h.pressure_ge_of_speed (hpos q hq (hρ.trans_le (min_le_right _ _)))
        (hed q hq (hρ.trans_le (min_le_left _ _)))
  · rintro ⟨pmin, δ, hδ, hsh, hed⟩
    exact ⟨_, min δ δ₀, h.speedBound_of_pressure outer_side wake_side (lt_min hδ hδ₀) hsh
      fun q hq hρ => ⟨hpos q hq (hρ.trans_le (min_le_right _ _)),
        hed q hq (hρ.trans_le (min_le_left _ _))⟩⟩

end

end BADE
