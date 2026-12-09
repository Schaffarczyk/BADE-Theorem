/-
BADE: the zero set of a blow-up limit contains a logarithmic spiral.

Nachtrag 16 (09.12.2026).  Third step of the global part of T6.

If the sheet of the global flow is a Schmidt–Sparenberg spiral at the edge (BADE 2,
`SchmidtSparenbergEdge`), then along a suitable subsequence every blow-up limit `Ψ₀` of the
rescaled stream function vanishes on a logarithmic spiral of pitch one through the origin,

    Ψ₀(r cos(α₀ - σ ln r), r sin(α₀ - σ ln r)) = 0   for all r > 0,

and `Ψ₀` is weakly harmonic on every open set that the rescaled sheets and disc eventually
avoid (from `BlowUpEquation.lean`).

Proved (no `sorry`):

* `blowUp_zero_of_approx`: `Ψ₀ = 0` at every point that is approximated by points of the
  rescaled sheets (the rescaled stream functions are uniformly Lipschitz and vanish there).
* `blowUp_zero_on_spiral`: the spiral statement, given the phase `σ ln ρₙ mod 2π → β`.
* `exists_phase_subseq`: such a subsequence always exists.
* `blowUp_spiral_exists`: existence, weak harmonicity and the spiral together.

Read correctly: BADE 2 is a hypothesis here, not a conclusion.  The statement links BADE 2
to the planar limit problem; it does not prove BADE 2.  Not proved: the jump condition
`8/9` for `Ψ₀` across the spiral, that `Ψ₀` vanishes only there, and harmonicity on the
whole complement of the spiral (the hypothesis on open sets avoided by the rescaled sheets
is not derived from BADE 2).
-/
import Mathlib
import BADE.BlowUpEquation

open Real Set Filter Topology

namespace BADE

noncomputable section

section Zero

variable {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}

/-- `rescPsi` vanishes at rescaled points of the sheet. -/
theorem rescPsi_eq_zero_of_sheet (hψ : IsStreamFunction F ψ ψe) {ρ : ℝ} {Y : ℝ × ℝ}
    (hY : rescPt ρ Y ∈ F.sheetSet) : rescPsi ψ ψe ρ Y = 0 := by
  obtain ⟨s, hs, hsY⟩ := hY
  simp [rescPsi, ← hsY, hψ.sheet s hs]

/-- Uniform Lipschitz bound for the rescaled stream functions near a bounded set. -/
theorem rescPsi_lipschitz (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe)
    (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) {X Y : ℝ × ℝ} (hX : rescPt ρ X ∈ edgeBox d)
    (hY : rescPt ρ Y ∈ edgeBox d) :
    |rescPsi ψ ψe ρ X - rescPsi ψ ψe ρ Y| ≤ (1 + d) * M * (|X.1 - Y.1| + |X.2 - Y.2|) := by
  have hL := psi_lipschitz_box h hψ hc hd hd1 hdδ hM hspeed hY hX
  have e1 : |(rescPt ρ X).1 - (rescPt ρ Y).1| = ρ * |X.1 - Y.1| := by
    simp [rescPt, ← mul_sub, abs_mul, abs_of_pos hρ]
  have e2 : |(rescPt ρ X).2 - (rescPt ρ Y).2| = ρ * |X.2 - Y.2| := by
    simp [rescPt, ← mul_sub, abs_mul, abs_of_pos hρ]
  rw [e1, e2] at hL
  have : rescPsi ψ ψe ρ X - rescPsi ψ ψe ρ Y = (ψ (rescPt ρ X) - ψ (rescPt ρ Y)) / ρ := by
    simp only [rescPsi]; field_simp; ring
  rw [this, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
  calc |ψ (rescPt ρ X) - ψ (rescPt ρ Y)| ≤ (1 + d) * M * (ρ * |X.1 - Y.1| + ρ * |X.2 - Y.2|) := hL
    _ = _ := by ring

theorem rescPt_mem_edgeBox {d ρ : ℝ} (hρ : 0 < ρ) {X : ℝ × ℝ} {R : ℝ}
    (hX1 : |X.1| ≤ R) (hX2 : |X.2| ≤ R) (hρR : ρ * R < d) : rescPt ρ X ∈ edgeBox d := by
  refine ⟨?_, ?_⟩
  · simp only [rescPt]; rw [abs_mul, abs_of_pos hρ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hX1 hρ.le) hρR
  · simp only [rescPt, add_sub_cancel_left]; rw [abs_mul, abs_of_pos hρ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hX2 hρ.le) hρR

/-- **`Ψ₀ = 0` where the rescaled sheets accumulate.**  If for every `η > 0`, for all large
`n`, some point within `ℓ¹`-distance `η` of `X` is mapped by `Y ↦ E + ρₙ Y` onto the sheet,
then `Ψ₀ X = 0`. -/
theorem blowUp_zero_of_approx (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe)
    (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0))
    {Ψ₀ : ℝ × ℝ → ℝ} (hconv : ∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ n) X) atTop (𝓝 (Ψ₀ X)))
    {X : ℝ × ℝ}
    (happrox : ∀ η > 0, ∀ᶠ n in atTop, ∃ Y : ℝ × ℝ, rescPt (ρ n) Y ∈ F.sheetSet ∧
      |Y.1 - X.1| + |Y.2 - X.2| ≤ η) :
    Ψ₀ X = 0 := by
  set K := (1 + d) * M with hK
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ η, 0 < η → η ≤ 1 → |Ψ₀ X| ≤ K * η := by
    intro η hη hη1
    set R := |X.1| + |X.2| + 1 with hR
    have hRpos : 0 < R := by positivity
    have hsmall : ∀ᶠ n in atTop, ρ n < d / R := hρ0.eventually (gt_mem_nhds (by positivity))
    have hev : ∀ᶠ n in atTop, |rescPsi ψ ψe (ρ n) X| ≤ K * η := by
      filter_upwards [happrox η hη, hsmall] with n ⟨Y, hYs, hYX⟩ hn
      have hρR : ρ n * R < d := by rwa [lt_div_iff₀ hRpos] at hn
      have hY1 : |Y.1| ≤ R := by
        have := abs_sub_abs_le_abs_sub Y.1 X.1
        have := abs_nonneg (Y.2 - X.2)
        linarith [abs_nonneg X.2]
      have hY2 : |Y.2| ≤ R := by
        have := abs_sub_abs_le_abs_sub Y.2 X.2
        have := abs_nonneg (Y.1 - X.1)
        linarith [abs_nonneg X.1]
      have hXb := rescPt_mem_edgeBox (hρ n) (X := X) (R := R) (by linarith [abs_nonneg X.2])
        (by linarith [abs_nonneg X.1]) hρR
      have hYb := rescPt_mem_edgeBox (hρ n) hY1 hY2 hρR
      have hL := rescPsi_lipschitz h hψ hc hd hd1 hdδ hM hspeed (hρ n) hXb hYb
      rw [rescPsi_eq_zero_of_sheet hψ hYs, sub_zero] at hL
      calc |rescPsi ψ ψe (ρ n) X| ≤ K * (|X.1 - Y.1| + |X.2 - Y.2|) := hL
        _ ≤ K * η := by
          gcongr
          rw [abs_sub_comm X.1, abs_sub_comm X.2]; exact hYX
    exact le_of_tendsto (hconv X).abs hev
  by_contra hne
  have hpos : 0 < |Ψ₀ X| := abs_pos.2 hne
  rcases eq_or_lt_of_le hK0 with hK0' | hKpos
  · have := key 1 one_pos le_rfl
    rw [← hK0'] at this; linarith
  · set η := min 1 (|Ψ₀ X| / (2 * K)) with hη
    have hηpos : 0 < η := lt_min one_pos (by positivity)
    have h1 := key η hηpos (min_le_left _ _)
    have h2 : K * η ≤ |Ψ₀ X| / 2 := by
      calc K * η ≤ K * (|Ψ₀ X| / (2 * K)) := by gcongr; exact min_le_right _ _
        _ = |Ψ₀ X| / 2 := by field_simp
    linarith

end Zero

/-! ### The spiral -/

theorem continuous_rho : Continuous rho := by
  unfold rho eucl; fun_prop

theorem rho_eq_zero_iff {q : ℝ × ℝ} : rho q = 0 ↔ q = edgePt := by
  constructor
  · intro hq
    unfold rho eucl at hq
    rw [Real.sqrt_eq_zero (by positivity)] at hq
    have h1 : (q - edgePt).1 = 0 := by nlinarith [sq_nonneg (q - edgePt).1, sq_nonneg (q - edgePt).2]
    have h2 : (q - edgePt).2 = 0 := by nlinarith [sq_nonneg (q - edgePt).1, sq_nonneg (q - edgePt).2]
    exact sub_eq_zero.1 (Prod.ext h1 h2)
  · rintro rfl; simp [rho, eucl]

theorem rho_nonneg (q : ℝ × ℝ) : 0 ≤ rho q := Real.sqrt_nonneg _

section Spiral

variable {F : Flow}

/-- Near the edge there are sheet points at positive distance from it. -/
theorem exists_rho_pos (h : IsBetzFlow F) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, 0 < rho (F.sheet t) := by
  have h1 : (0 : ℝ) < ε / 3 := by positivity
  have h2 : (0 : ℝ) < 2 * ε / 3 := by positivity
  have hne : F.sheet (ε / 3) ≠ F.sheet (2 * ε / 3) := fun heq => by
    have := h.sheet_injective h1 h2 heq; linarith
  by_cases ha : F.sheet (ε / 3) = edgePt
  · refine ⟨2 * ε / 3, ⟨h2, by linarith⟩, ?_⟩
    refine lt_of_le_of_ne (rho_nonneg _) (Ne.symm fun h0 => hne ?_)
    rw [ha, rho_eq_zero_iff.1 h0]
  · exact ⟨ε / 3, ⟨h1, by linarith⟩,
      lt_of_le_of_ne (rho_nonneg _) (Ne.symm fun h0 => ha (rho_eq_zero_iff.1 h0))⟩

theorem tendsto_rho_sheet (h : IsBetzFlow F) :
    Tendsto (fun s => rho (F.sheet s)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : rho edgePt = 0 := rho_eq_zero_iff.2 rfl
  have := (continuous_rho.tendsto edgePt).comp h.sheet_start
  rwa [h0] at this

/-- For every target distance `ρ r` below `rho (sheet t)` there is a sheet point at exactly
that distance with parameter in `(0, t]`. -/
theorem exists_sheet_at_distance (h : IsBetzFlow F) {t ℓ : ℝ} (ht : 0 < t) (hℓ : 0 < ℓ)
    (hℓt : ℓ < rho (F.sheet t)) : ∃ s ∈ Ioc 0 t, rho (F.sheet s) = ℓ := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), rho (F.sheet s) < ℓ ∧ s ∈ Ioo 0 t :=
    ((tendsto_rho_sheet h).eventually (gt_mem_nhds hℓ)).and (Ioo_mem_nhdsGT ht)
  obtain ⟨a, haℓ, ha⟩ := hev.exists
  have hcont : ContinuousOn (fun s => rho (F.sheet s)) (Icc a t) :=
    continuous_rho.comp_continuousOn
      (h.sheet_smooth.continuousOn.mono fun s hs => lt_of_lt_of_le ha.1 hs.1)
  obtain ⟨s, hs, hsℓ⟩ := intermediate_value_Icc ha.2.le hcont ⟨haℓ.le, hℓt.le⟩
  exact ⟨s, ⟨lt_of_lt_of_le ha.1 hs.1, hs.2⟩, hsℓ⟩

variable {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}

/-- **`Ψ₀` vanishes on a logarithmic spiral.**  Let the sheet be a Schmidt–Sparenberg spiral
at the edge with polar angle `θ`, `θ + σ ln ρ → c`, and let the phases converge,
`σ ln ρₙ - 2π kₙ → β`.  Then every blow-up limit along `ρₙ` vanishes at
`r (cos α(r), sin α(r))`, `α(r) = c - σ ln r - β`, for all `r > 0`. -/
theorem blowUp_zero_on_spiral (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe)
    (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0))
    {Ψ₀ : ℝ × ℝ → ℝ} (hconv : ∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ n) X) atTop (𝓝 (Ψ₀ X)))
    {θ : ℝ → ℝ} {σ c : ℝ}
    (hpolar : ∀ s, 0 < s → F.sheet s - edgePt =
      (rho (F.sheet s) * Real.cos (θ s), rho (F.sheet s) * Real.sin (θ s)))
    (hlim : Tendsto (fun s => θ s + σ * Real.log (rho (F.sheet s))) (𝓝[>] 0) (𝓝 c))
    {β : ℝ} {k : ℕ → ℤ}
    (hphase : Tendsto (fun n => σ * Real.log (ρ n) - 2 * π * k n) atTop (𝓝 β))
    {r : ℝ} (hr : 0 < r) :
    Ψ₀ (r * Real.cos (c - σ * Real.log r - β), r * Real.sin (c - σ * Real.log r - β)) = 0 := by
  set α := c - σ * Real.log r - β with hα
  refine blowUp_zero_of_approx h hψ hc hd hd1 hdδ hM hspeed hρ hρ0 hconv fun η hη => ?_
  set η' := η / (2 * r) with hη'
  have hη'pos : 0 < η' := by positivity
  -- the angle is close to its limit for small parameters
  have hθev : ∀ᶠ s in 𝓝[>] (0 : ℝ), |θ s + σ * Real.log (rho (F.sheet s)) - c| < η' / 2 := by
    have := (Metric.tendsto_nhds.1 hlim) (η' / 2) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hθev
  obtain ⟨t, ht, htpos⟩ := exists_rho_pos h hε
  -- eventually in `n`
  have hev1 : ∀ᶠ n in atTop, ρ n * r < rho (F.sheet t) := by
    have : Tendsto (fun n => ρ n * r) atTop (𝓝 0) := by simpa using hρ0.mul_const r
    exact this.eventually (gt_mem_nhds htpos)
  have hev2 : ∀ᶠ n in atTop, |σ * Real.log (ρ n) - 2 * π * k n - β| < η' / 2 := by
    filter_upwards [(Metric.tendsto_nhds.1 hphase) (η' / 2) (by positivity)] with n hn
    rwa [Real.dist_eq] at hn
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hρn := hρ n
  obtain ⟨s, hs, hsρ⟩ := exists_sheet_at_distance h ht.1 (by positivity) hn1
  have hs0 : 0 < s := hs.1
  have hsε : s ∈ Ioo 0 ε := ⟨hs0, lt_of_le_of_lt hs.2 ht.2⟩
  have he1 : |θ s + σ * Real.log (rho (F.sheet s)) - c| < η' / 2 := hεsub hsε
  set Y : ℝ × ℝ := ((ρ n)⁻¹ * (F.sheet s).1, (ρ n)⁻¹ * ((F.sheet s).2 - 1)) with hY
  have hYsheet : rescPt (ρ n) Y = F.sheet s := by
    simp only [rescPt, hY]
    ext
    · field_simp
    · field_simp; ring
  refine ⟨Y, ⟨s, hs0, hYsheet.symm⟩, ?_⟩
  -- polar form of `Y`
  have hp := hpolar s hs0
  have hp1 : (F.sheet s).1 = ρ n * r * Real.cos (θ s) := by
    have := congrArg Prod.fst hp; simp [edgePt] at this; rw [this, hsρ]
  have hp2 : (F.sheet s).2 - 1 = ρ n * r * Real.sin (θ s) := by
    have := congrArg Prod.snd hp; simp [edgePt] at this; rw [this, hsρ]
  have hY1 : Y.1 = r * Real.cos (θ s) := by
    simp only [hY, hp1]; field_simp
  have hY2 : Y.2 = r * Real.sin (θ s) := by
    simp only [hY, hp2]; field_simp
  -- the angle error
  have hlog : Real.log (rho (F.sheet s)) = Real.log (ρ n) + Real.log r := by
    rw [hsρ, Real.log_mul hρn.ne' hr.ne']
  have herr : |θ s + k n * (2 * π) - α| < η' := by
    have e : θ s + k n * (2 * π) - α = (θ s + σ * Real.log (rho (F.sheet s)) - c) -
        (σ * Real.log (ρ n) - 2 * π * k n - β) := by
      rw [hlog, hα]; ring
    rw [e]
    calc _ ≤ |θ s + σ * Real.log (rho (F.sheet s)) - c| +
          |σ * Real.log (ρ n) - 2 * π * k n - β| := abs_sub _ _
      _ < η' / 2 + η' / 2 := add_lt_add he1 hn2
      _ = η' := by ring
  have hcos : |Real.cos (θ s) - Real.cos α| ≤ |θ s + k n * (2 * π) - α| := by
    rw [← Real.cos_add_int_mul_two_pi (θ s) (k n)]
    exact Real.abs_cos_sub_cos_le _ _
  have hsin : |Real.sin (θ s) - Real.sin α| ≤ |θ s + k n * (2 * π) - α| := by
    rw [← Real.sin_add_int_mul_two_pi (θ s) (k n)]
    exact Real.abs_sin_sub_sin_le _ _
  rw [hY1, hY2, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hr]
  calc r * |Real.cos (θ s) - Real.cos α| + r * |Real.sin (θ s) - Real.sin α|
      ≤ r * η' + r * η' := by gcongr <;> linarith
    _ = η := by rw [hη']; field_simp; ring

/-- **A subsequence with convergent phase** `σ ln ρₙ mod 2π` always exists. -/
theorem exists_phase_subseq (ρ : ℕ → ℝ) (σ : ℝ) :
    ∃ (φ : ℕ → ℕ) (k : ℕ → ℤ) (β : ℝ), StrictMono φ ∧
      Tendsto (fun n => σ * Real.log (ρ (φ n)) - 2 * π * k n) atTop (𝓝 β) := by
  set x : ℕ → ℝ := fun n => Int.fract (σ * Real.log (ρ n) / (2 * π)) with hx
  have hxs : ∀ n, x n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨γ, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hxs
  refine ⟨φ, fun n => ⌊σ * Real.log (ρ (φ n)) / (2 * π)⌋, 2 * π * γ, hφ, ?_⟩
  have h2 : Tendsto (fun n => 2 * π * x (φ n)) atTop (𝓝 (2 * π * γ)) :=
    hlim.const_mul (2 * π)
  refine h2.congr fun n => ?_
  simp only [hx, Int.fract]
  field_simp

/-- **Existence, equation and spiral together.**  Under the hypotheses of
`global_blowUp_exists` and BADE 2 (`SchmidtSparenbergEdge`), every sequence `ρₙ → 0⁺` has a
subsequence along which the rescaled stream functions converge to a continuous `Ψ₀` with
`Ψ₀ 0 = 0` that
* is weakly harmonic on every open set the rescaled sheets and disc eventually avoid, and
* vanishes on a logarithmic spiral `r ↦ r (cos(α₀ - σ ln r), sin(α₀ - σ ln r))`, `σ = ±1`. -/
theorem blowUp_spiral_exists {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}
    (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    (hSS : SchmidtSparenbergEdge F)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (Ψ₀ : ℝ × ℝ → ℝ), StrictMono τ ∧ Continuous Ψ₀ ∧ Ψ₀ 0 = 0 ∧
      (∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ (τ n)) X) atTop (𝓝 (Ψ₀ X))) ∧
      (∀ (U : Set (ℝ × ℝ)), IsOpen U →
        (∀ᶠ n in atTop, MapsTo (rescPt (ρ (τ n))) U F.region) →
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          ∫ X, Ψ₀ X * lap φ X = 0) ∧
      ∃ α₀ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ r, 0 < r →
        Ψ₀ (r * Real.cos (α₀ - σ * Real.log r), r * Real.sin (α₀ - σ * Real.log r)) = 0 := by
  obtain ⟨θ, -, hpolar, σ, c, hσ, hlim⟩ := hSS
  obtain ⟨φ₁, k, β, hφ₁, hphase⟩ := exists_phase_subseq ρ σ
  have hρ1 : Tendsto (fun n => ρ (φ₁ n)) atTop (𝓝 0) := hρ0.comp hφ₁.tendsto_atTop
  obtain ⟨φ₂, Ψ₀, hφ₂, hcont, h0, hconv, hharm⟩ :=
    blowUp_exists_weakHarmonic h hψ hc hd hd1 hdδ hM hspeed (fun n => ρ (φ₁ n))
      (fun n => hρ _) hρ1
  refine ⟨φ₁ ∘ φ₂, Ψ₀, hφ₁.comp hφ₂, hcont, h0, hconv, hharm, c - β, σ, hσ, fun r hr => ?_⟩
  have hphase2 : Tendsto (fun n => σ * Real.log (ρ (φ₁ (φ₂ n))) - 2 * π * k (φ₂ n)) atTop
      (𝓝 β) := hphase.comp hφ₂.tendsto_atTop
  have hρ2 : Tendsto (fun n => ρ (φ₁ (φ₂ n))) atTop (𝓝 0) := hρ1.comp hφ₂.tendsto_atTop
  have := blowUp_zero_on_spiral (ρ := fun n => ρ (φ₁ (φ₂ n))) h hψ hc hd hd1 hdδ hM hspeed
    (fun n => hρ _) hρ2 hconv hpolar hlim hphase2 hr
  have e : c - σ * Real.log r - β = c - β - σ * Real.log r := by ring
  rwa [e] at this

end Spiral

end

end BADE
