/-
  BADE, part T7 – integral balances from the equations of motion
  ==============================================================

  `MomentumTheory.lean` assumes three balances of the stream tube (`hB`, `hM`,
  `hC`).  This file derives their local and rectangle forms from the equations
  in `IsBetzFlow`.  No `sorry`.

  1. Conservation form, pointwise in the fluid region:
       mass      `∂ₓ(r u) + ∂ᵣ(r v) = 0`                 (`div_mass`)
       momentum  `∂ₓ(r (u² + p)) + ∂ᵣ(r u v) = 0`        (`div_momentum`)
       energy    `∂ₓ(r u H) + ∂ᵣ(r v H) = 0`             (`div_energy`)
     (`r` is the weight of the axisymmetric volume element.)

  2. Balance over a rectangle `[a, b] = [x₁, x₂] × [r₁, r₂]` of the meridional
     plane that lies in the fluid region (a ring-shaped control volume):
     the net flux of mass, axial momentum and energy through its boundary
     vanishes (`mass_balance_box`, `momentum_balance_box`, `energy_balance_box`).

  Not proved (the rest of T7): the balances for the stream tube itself, i.e.
  control volumes that contain the disc and are bounded by the sheet, and the
  passage to the far wake.  That needs (i) the divergence theorem on domains
  bounded by the sheet, (ii) decay of the pressure and velocity perturbation
  far from the disc, and (iii) the wake becoming a parallel jet.  With these,
  `hM` and `hC` of `MomentumTheory.lean` would follow from 1.
-/
import Mathlib
import BADE.Bernoulli

open Filter Topology Set MeasureTheory

namespace BADE

noncomputable section

/-! ### A divergence-free pair of fluxes has zero net flux through a rectangle -/

/-- If `∂ₓ f + ∂ᵣ g = 0` on the closed rectangle `[a, b]`, the net flux of
`(f, g)` through its boundary vanishes. -/
theorem box_balance {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ × ℝ}
    (hle : a ≤ b) (hf : ∀ q ∈ Icc a b, HasFDerivAt f (f' q) q)
    (hg : ∀ q ∈ Icc a b, HasFDerivAt g (g' q) q)
    (hdiv : ∀ q ∈ Icc a b, f' q (1, 0) + g' q (0, 1) = 0) :
    (((∫ x in a.1..b.1, g (x, b.2)) - ∫ x in a.1..b.1, g (x, a.2)) +
        ∫ y in a.2..b.2, f (b.1, y)) - ∫ y in a.2..b.2, f (a.1, y) = 0 := by
  have hsub : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, x ∈ Icc a b := fun x hx =>
    ⟨⟨hx.1.1.le, hx.2.1.le⟩, ⟨hx.1.2.le, hx.2.2.le⟩⟩
  have hi : IntegrableOn (fun x => f' x (1, 0) + g' x (0, 1)) (Icc a b) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℝ)) (Icc a b)).congr_fun (fun x hx => (hdiv x hx).symm) measurableSet_Icc
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g' a b hle
    (fun q hq => (hf q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hg q hq).continuousAt.continuousWithinAt)
    (fun x hx => hf x (hsub x hx)) (fun x hx => hg x (hsub x hx)) hi
  rw [← key, setIntegral_congr_fun measurableSet_Icc hdiv]
  simp

/-! ### Conservation form of the equations -/

/-- The fluxes: mass `(r u, r v)`, axial momentum `(r (u² + p), r u v)`,
energy `(r u H, r v H)`. -/
def Flow.massX (F : Flow) (q : ℝ × ℝ) : ℝ := q.2 * F.u q
def Flow.massR (F : Flow) (q : ℝ × ℝ) : ℝ := q.2 * F.v q
def Flow.momX (F : Flow) (q : ℝ × ℝ) : ℝ := q.2 * (F.u q * F.u q + F.p q)
def Flow.momR (F : Flow) (q : ℝ × ℝ) : ℝ := q.2 * (F.u q * F.v q)
def Flow.enX (F : Flow) (q : ℝ × ℝ) : ℝ := q.2 * (F.u q * F.head q)
def Flow.enR (F : Flow) (q : ℝ × ℝ) : ℝ := q.2 * (F.v q * F.head q)

/-- Their derivatives. -/
def Flow.massX' (F : Flow) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q.2 • fderiv ℝ F.u q + F.u q • ContinuousLinearMap.snd ℝ ℝ ℝ
def Flow.massR' (F : Flow) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q.2 • fderiv ℝ F.v q + F.v q • ContinuousLinearMap.snd ℝ ℝ ℝ
def Flow.momX' (F : Flow) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q.2 • (F.u q • fderiv ℝ F.u q + F.u q • fderiv ℝ F.u q + fderiv ℝ F.p q)
    + (F.u q * F.u q + F.p q) • ContinuousLinearMap.snd ℝ ℝ ℝ
def Flow.momR' (F : Flow) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q.2 • (F.u q • fderiv ℝ F.v q + F.v q • fderiv ℝ F.u q)
    + (F.u q * F.v q) • ContinuousLinearMap.snd ℝ ℝ ℝ
def Flow.enX' (F : Flow) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q.2 • (F.u q • fderiv ℝ F.head q + F.head q • fderiv ℝ F.u q)
    + (F.u q * F.head q) • ContinuousLinearMap.snd ℝ ℝ ℝ
def Flow.enR' (F : Flow) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  q.2 • (F.v q • fderiv ℝ F.head q + F.head q • fderiv ℝ F.v q)
    + (F.v q * F.head q) • ContinuousLinearMap.snd ℝ ℝ ℝ

section pointwise

variable {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ} (hq : q ∈ F.region)
include h hq

theorem IsBetzFlow.hasFDerivAt_u : HasFDerivAt F.u (fderiv ℝ F.u q) q :=
  ((h.u_smooth.contDiffAt (h.region_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt

theorem IsBetzFlow.hasFDerivAt_v : HasFDerivAt F.v (fderiv ℝ F.v q) q :=
  ((h.v_smooth.contDiffAt (h.region_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt

theorem IsBetzFlow.hasFDerivAt_p : HasFDerivAt F.p (fderiv ℝ F.p q) q :=
  ((h.p_smooth.contDiffAt (h.region_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt

theorem IsBetzFlow.hasFDerivAt_head : HasFDerivAt F.head (fderiv ℝ F.head q) q :=
  (h.differentiableAt_head hq).hasFDerivAt

theorem IsBetzFlow.hasFDerivAt_massX : HasFDerivAt F.massX (F.massX' q) q :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul (h.hasFDerivAt_u hq)

theorem IsBetzFlow.hasFDerivAt_massR : HasFDerivAt F.massR (F.massR' q) q :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul (h.hasFDerivAt_v hq)

theorem IsBetzFlow.hasFDerivAt_momX : HasFDerivAt F.momX (F.momX' q) q :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul
    (((h.hasFDerivAt_u hq).mul (h.hasFDerivAt_u hq)).add (h.hasFDerivAt_p hq))

theorem IsBetzFlow.hasFDerivAt_momR : HasFDerivAt F.momR (F.momR' q) q :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul ((h.hasFDerivAt_u hq).mul (h.hasFDerivAt_v hq))

theorem IsBetzFlow.hasFDerivAt_enX : HasFDerivAt F.enX (F.enX' q) q :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul ((h.hasFDerivAt_u hq).mul (h.hasFDerivAt_head hq))

theorem IsBetzFlow.hasFDerivAt_enR : HasFDerivAt F.enR (F.enR' q) q :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul ((h.hasFDerivAt_v hq).mul (h.hasFDerivAt_head hq))

/-- Continuity multiplied by `r`: `r ∂ₓu + r ∂ᵣv + v = 0`. -/
theorem IsBetzFlow.continuity_r :
    q.2 * fderiv ℝ F.u q (1, 0) + q.2 * fderiv ℝ F.v q (0, 1) + F.v q = 0 := by
  have hr : (0 : ℝ) < q.2 := hq.1
  have hc := h.continuity q hq
  have : q.2 * (fderiv ℝ F.u q (1, 0) + fderiv ℝ F.v q (0, 1) + F.v q / q.2) = 0 := by
    rw [hc, mul_zero]
  have e : q.2 * (F.v q / q.2) = F.v q := by field_simp
  linarith [this, e]

/-- **Mass:** `∂ₓ(r u) + ∂ᵣ(r v) = 0`. -/
theorem IsBetzFlow.div_mass : F.massX' q (1, 0) + F.massR' q (0, 1) = 0 := by
  have hc := h.continuity_r hq
  simp only [Flow.massX', Flow.massR', add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_snd']
  linear_combination hc

/-- **Axial momentum:** `∂ₓ(r (u² + p)) + ∂ᵣ(r u v) = 0`. -/
theorem IsBetzFlow.div_momentum : F.momX' q (1, 0) + F.momR' q (0, 1) = 0 := by
  have hc := h.continuity_r hq
  have ex := h.euler_x q hq
  simp only [Flow.momX', Flow.momR', add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_snd']
  linear_combination F.u q * hc + q.2 * ex

/-- **Energy:** `∂ₓ(r u H) + ∂ᵣ(r v H) = 0`. -/
theorem IsBetzFlow.div_energy : F.enX' q (1, 0) + F.enR' q (0, 1) = 0 := by
  have hc := h.continuity_r hq
  have ht := h.head_transport hq
  simp only [Flow.enX', Flow.enR', add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_snd']
  linear_combination F.head q * hc + q.2 * ht

end pointwise

/-! ### Balances over a rectangle in the fluid region -/

/-- **Mass balance.**  For a rectangle `[a, b]` in the fluid region the net
mass flux through its four sides vanishes. -/
theorem IsBetzFlow.mass_balance_box {F : Flow} (h : IsBetzFlow F) {a b : ℝ × ℝ} (hle : a ≤ b)
    (hbox : Icc a b ⊆ F.region) :
    (((∫ x in a.1..b.1, b.2 * F.v (x, b.2)) - ∫ x in a.1..b.1, a.2 * F.v (x, a.2)) +
        ∫ y in a.2..b.2, y * F.u (b.1, y)) - ∫ y in a.2..b.2, y * F.u (a.1, y) = 0 :=
  box_balance (f := F.massX) (g := F.massR) hle
    (fun _ hq => h.hasFDerivAt_massX (hbox hq)) (fun _ hq => h.hasFDerivAt_massR (hbox hq))
    (fun _ hq => h.div_mass (hbox hq))

/-- **Axial momentum balance.**  For a rectangle in the fluid region the net
flux of axial momentum (including the pressure force on the two faces
`x = const`) vanishes. -/
theorem IsBetzFlow.momentum_balance_box {F : Flow} (h : IsBetzFlow F) {a b : ℝ × ℝ}
    (hle : a ≤ b) (hbox : Icc a b ⊆ F.region) :
    (((∫ x in a.1..b.1, b.2 * (F.u (x, b.2) * F.v (x, b.2)))
        - ∫ x in a.1..b.1, a.2 * (F.u (x, a.2) * F.v (x, a.2))) +
        ∫ y in a.2..b.2, y * (F.u (b.1, y) * F.u (b.1, y) + F.p (b.1, y)))
      - ∫ y in a.2..b.2, y * (F.u (a.1, y) * F.u (a.1, y) + F.p (a.1, y)) = 0 :=
  box_balance (f := F.momX) (g := F.momR) hle
    (fun _ hq => h.hasFDerivAt_momX (hbox hq)) (fun _ hq => h.hasFDerivAt_momR (hbox hq))
    (fun _ hq => h.div_momentum (hbox hq))

/-- **Energy balance.**  For a rectangle in the fluid region the net flux of
total head vanishes. -/
theorem IsBetzFlow.energy_balance_box {F : Flow} (h : IsBetzFlow F) {a b : ℝ × ℝ}
    (hle : a ≤ b) (hbox : Icc a b ⊆ F.region) :
    (((∫ x in a.1..b.1, b.2 * (F.v (x, b.2) * F.head (x, b.2)))
        - ∫ x in a.1..b.1, a.2 * (F.v (x, a.2) * F.head (x, a.2))) +
        ∫ y in a.2..b.2, y * (F.u (b.1, y) * F.head (b.1, y)))
      - ∫ y in a.2..b.2, y * (F.u (a.1, y) * F.head (a.1, y)) = 0 :=
  box_balance (f := F.enX) (g := F.enR) hle
    (fun _ hq => h.hasFDerivAt_enX (hbox hq)) (fun _ hq => h.hasFDerivAt_enR (hbox hq))
    (fun _ hq => h.div_energy (hbox hq))

end

end BADE
