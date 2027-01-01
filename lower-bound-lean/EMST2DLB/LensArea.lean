module

public import EMST2DLB.LensBase
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace EMST2DLB

open Finset BigOperators MeasureTheory Set Filter Topology
open scoped ENNReal Classical

def interiorSquare (R : ℝ) : Set (ℝ × ℝ) :=
  Icc (2 * R) (1 - 2 * R) ×ˢ Icc (2 * R) (1 - 2 * R)

def openLens (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | dist2 p w < dist2 p q ∧ dist2 q w < dist2 p q}

noncomputable def lensConstLo : ℝ := (1228369 : ℝ) / 1000000

lemma lensConstLo_pos : 0 < lensConstLo := by unfold lensConstLo; norm_num

lemma lensConstLo_le_exact : lensConstLo ≤ 2 * Real.pi / 3 - Real.sqrt 3 / 2 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hsq3 : Real.sqrt 3 ≤ 1.732051 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold lensConstLo
  linarith

lemma unitSquareMeasure_eq_restrict :
    unitSquareMeasure = (volume.prod volume).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  unfold unitSquareMeasure
  exact Measure.prod_restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

lemma unitSquareMeasure_le_volume : unitSquareMeasure ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [unitSquareMeasure_eq_restrict]
  exact Measure.restrict_le_self

lemma unitSquareMeasure_apply_of_subset {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hsub : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    unitSquareMeasure S = volume S := by
  rw [unitSquareMeasure_eq_restrict, Measure.restrict_apply hSm, inter_eq_left.mpr hsub]
  rfl

lemma measurableSet_interiorSquare (R : ℝ) : MeasurableSet (interiorSquare R) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma unitSquareMeasure_compl_interiorSquare_le {R : ℝ} (hR : 0 ≤ R) (hR4 : 4 * R ≤ 1) :
    unitSquareMeasure (interiorSquare R)ᶜ ≤ ENNReal.ofReal (8 * R) := by
  have hsub : interiorSquare R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hmin : unitSquareMeasure (interiorSquare R) = ENNReal.ofReal ((1 - 4 * R) * (1 - 4 * R)) := by
    rw [unitSquareMeasure_apply_of_subset (measurableSet_interiorSquare R) hsub]
    change (volume.prod volume) (Icc (2 * R) (1 - 2 * R) ×ˢ Icc (2 * R) (1 - 2 * R)) = _
    rw [Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  rw [measure_compl (measurableSet_interiorSquare R) (measure_ne_top _ _), measure_univ, hmin,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

lemma measurableSet_openLens (p q : ℝ × ℝ) : MeasurableSet (openLens p q) := by
  have hc1 : Continuous (fun w : ℝ × ℝ => dist2 p w) := by
    unfold dist2
    exact (((continuous_const.sub continuous_fst).pow 2).add
      ((continuous_const.sub continuous_snd).pow 2)).sqrt
  have hc2 : Continuous (fun w : ℝ × ℝ => dist2 q w) := by
    unfold dist2
    exact (((continuous_const.sub continuous_fst).pow 2).add
      ((continuous_const.sub continuous_snd).pow 2)).sqrt
  exact (measurableSet_lt hc1.measurable measurable_const).inter
    (measurableSet_lt hc2.measurable measurable_const)

lemma openLens_subset_unitSquare {p q : ℝ × ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hp : p ∈ interiorSquare R) (hd : dist2 p q ≤ R) :
    openLens p q ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro w hw
  have hdw : dist2 p w ≤ R := le_trans (le_of_lt hw.1) hd
  have hsq : (p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2 ≤ R ^ 2 := by
    unfold dist2 at hdw
    rwa [Real.sqrt_le_left hR] at hdw
  have hx : (p.1 - w.1) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p.2 - w.2)]
  have hy : (p.2 - w.2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p.1 - w.1)]
  have hxabs : -R ≤ p.1 - w.1 ∧ p.1 - w.1 ≤ R := abs_le.mp (abs_le_of_sq_le_sq hx hR)
  have hyabs : -R ≤ p.2 - w.2 ∧ p.2 - w.2 ≤ R := abs_le.mp (abs_le_of_sq_le_sq hy hR)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩


private lemma integral_cos_sq_on_interval (a b : ℝ) :
    ∫ φ in a..b, 2 * (Real.cos φ) ^ 2 = (b + Real.sin b * Real.cos b) - (a + Real.sin a * Real.cos a) := by
  have hderiv : ∀ φ ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => x + Real.sin x * Real.cos x) (2 * (Real.cos φ) ^ 2) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 φ := hasDerivAt_id φ
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x)
        (Real.cos φ * Real.cos φ + Real.sin φ * (-Real.sin φ)) φ :=
      (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)
    convert h1.add h2 using 1
    have hcs := Real.sin_sq_add_cos_sq φ
    nlinarith
  have hci : IntervalIntegrable (fun φ : ℝ => 2 * (Real.cos φ) ^ 2) volume a b :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable (μ := volume) a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci

private lemma lens_polar_angle_integral_ge (s : ℝ) (hs : 0 < s) :
    (2 * Real.pi / 3 - Real.sqrt 3 / 2) * s ^ 2 ≤
      ∫ φ in (-Real.pi)..Real.pi, (min s (max 0 (2 * s * Real.cos φ))) ^ 2 / 2 := by
  let g : ℝ → ℝ := fun φ => (min s (max 0 (2 * s * Real.cos φ))) ^ 2 / 2
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (((continuous_const.min (continuous_const.max (continuous_const.mul Real.continuous_cos))).pow 2).div_const 2)
  have hg_nn : ∀ φ : ℝ, 0 ≤ g φ := fun φ => by dsimp only [g]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : ∫ φ in (-Real.pi)..Real.pi, g φ =
      (∫ φ in (-Real.pi)..(-Real.pi / 2), g φ) + (∫ φ in (-Real.pi / 2)..Real.pi, g φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)).symm
  have h2 : ∫ φ in (-Real.pi / 2)..Real.pi, g φ =
      (∫ φ in (-Real.pi / 2)..(-Real.pi / 3), g φ) + (∫ φ in (-Real.pi / 3)..Real.pi, g φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)).symm
  have h3 : ∫ φ in (-Real.pi / 3)..Real.pi, g φ =
      (∫ φ in (-Real.pi / 3)..(Real.pi / 3), g φ) + (∫ φ in (Real.pi / 3)..Real.pi, g φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)).symm
  have h4 : ∫ φ in (Real.pi / 3)..Real.pi, g φ =
      (∫ φ in (Real.pi / 3)..(Real.pi / 2), g φ) + (∫ φ in (Real.pi / 2)..Real.pi, g φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)).symm
  have htail1 : 0 ≤ ∫ φ in (-Real.pi)..(-Real.pi / 2), g φ :=
    intervalIntegral.integral_nonneg (by linarith) fun φ _ => hg_nn φ
  have htail2 : 0 ≤ ∫ φ in (Real.pi / 2)..Real.pi, g φ :=
    intervalIntegral.integral_nonneg (by linarith) fun φ _ => hg_nn φ
  have hmid : ∫ φ in (-Real.pi / 3)..(Real.pi / 3), g φ = (Real.pi / 3) * s ^ 2 := by
    have heq : EqOn g (fun _ => s ^ 2 / 2) (uIcc (-Real.pi / 3) (Real.pi / 3)) := by
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith)] at hφ
      have hcos : 1 / 2 ≤ Real.cos φ := by
        rcases le_total 0 φ with h0 | h0
        · rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hφ.2
        · rw [← Real.cos_neg φ, ← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [hφ.1])
      have hmax : max (0 : ℝ) (2 * s * Real.cos φ) = 2 * s * Real.cos φ :=
        max_eq_right (by nlinarith)
      have hmin : min s (2 * s * Real.cos φ) = s := min_eq_left (by nlinarith)
      simp [g, hmax, hmin]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hright : ∫ φ in (Real.pi / 3)..(Real.pi / 2), g φ = (Real.pi / 6 - Real.sqrt 3 / 4) * s ^ 2 := by
    have heq : EqOn g (fun φ => s ^ 2 * (2 * (Real.cos φ) ^ 2)) (uIcc (Real.pi / 3) (Real.pi / 2)) := by
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith)] at hφ
      have hcos0 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
      have hcos1 : Real.cos φ ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hφ.2]) hφ.1
      have hmax : max (0 : ℝ) (2 * s * Real.cos φ) = 2 * s * Real.cos φ :=
        max_eq_right (by nlinarith)
      have hmin : min s (2 * s * Real.cos φ) = 2 * s * Real.cos φ := min_eq_right (by nlinarith)
      dsimp only [g]; rw [hmax, hmin]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_cos_sq_on_interval, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hleft : ∫ φ in (-Real.pi / 2)..(-Real.pi / 3), g φ = (Real.pi / 6 - Real.sqrt 3 / 4) * s ^ 2 := by
    have hsym : ∫ φ in (-Real.pi / 2)..(-Real.pi / 3), g φ = ∫ φ in (Real.pi / 3)..(Real.pi / 2), g (-φ) := by
      have h := intervalIntegral.integral_comp_neg (a := Real.pi / 3) (b := Real.pi / 2) (f := g)
      rw [← neg_div, ← neg_div] at h
      exact h.symm
    rw [hsym]
    have heven : (fun φ => g (-φ)) = g := by funext φ; simp [g, Real.cos_neg]
    rw [heven, hright]
  linarith

lemma volume_openLens_ge {p q : ℝ × ℝ} (hpos : 0 < dist2 p q) :
    ENNReal.ofReal ((2 * Real.pi / 3 - Real.sqrt 3 / 2) * (dist2 p q) ^ 2) ≤
      volume (openLens p q) := by
  set s := dist2 p q
  let v : ℝ × ℝ := (q.1 - p.1, q.2 - p.2)
  have htrans : volume (openLens p q) = volume (openLens (0, 0) v) := by
    have hpre : (fun w : ℝ × ℝ => w + p) ⁻¹' openLens p q = openLens (0, 0) v := by
      ext w
      simp only [Set.mem_preimage, openLens, Set.mem_ofPred_eq, dist2, v, Prod.fst_add, Prod.snd_add, zero_sub]
      have h1 : (p.1 - (w.1 + p.1)) ^ 2 + (p.2 - (w.2 + p.2)) ^ 2 = (-w.1) ^ 2 + (-w.2) ^ 2 := by ring
      have h2 : (q.1 - (w.1 + p.1)) ^ 2 + (q.2 - (w.2 + p.2)) ^ 2 =
          (q.1 - p.1 - w.1) ^ 2 + (q.2 - p.2 - w.2) ^ 2 := by ring
      have h3 : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (-(q.1 - p.1)) ^ 2 + (-(q.2 - p.2)) ^ 2 := by ring
      rw [h1, h2, h3]
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure (ℝ × ℝ)) p).measure_preimage
      (measurableSet_openLens p q).nullMeasurableSet).symm
  rw [htrans]
  have hs_v : dist2 (0, 0) v = s := by
    dsimp only [s, v, dist2]; congr 1; ring
  let z : ℂ := ⟨v.1, v.2⟩
  let α : ℝ := Complex.arg z
  have hznorm : ‖z‖ = s := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp only [s, v, z, dist2]; congr 1; ring
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hznorm; linarith
  have hv1 : v.1 = s * Real.cos α := by
    have hc := Complex.cos_arg hz_ne
    rw [hznorm] at hc
    dsimp only [z] at hc
    have hne : s ≠ 0 := ne_of_gt hpos
    field_simp [hne] at hc
    linarith
  have hv2 : v.2 = s * Real.sin α := by
    have hs' := Complex.sin_arg z
    rw [hznorm] at hs'
    dsimp only [z] at hs'
    have hne : s ≠ 0 := ne_of_gt hpos
    field_simp [hne] at hs'
    linarith
  have hvol_eq : volume (openLens (0, 0) v) =
      ∫⁻ x in polarCoord.target,
        ENNReal.ofReal x.1 * (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x) := by
    rw [← lintegral_indicator_one (measurableSet_openLens (0, 0) v), ← lintegral_comp_polarCoord_symm]
    rfl
  rw [hvol_eq]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  change _ ≤ ∫⁻ x, ENNReal.ofReal x.1 * (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x)
      ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi))
  rw [← Measure.prod_restrict]
  have hmeas_int : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal x.1 * (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    have hcomp : Measurable (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) := continuous_polarCoord_symm.measurable
    have h1 : (fun x : ℝ × ℝ => (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x)) =
        (polarCoord.symm ⁻¹' openLens (0, 0) v).indicator (fun _ => 1) := by
      funext x; simp [Set.indicator]
    rw [h1]
    exact measurable_const.indicator (hcomp (measurableSet_openLens (0, 0) v))
  rw [lintegral_prod_symm _ hmeas_int.aemeasurable]
  have hinner : ∀ θ : ℝ,
      ENNReal.ofReal ((min s (max 0 (2 * s * Real.cos (θ - α)))) ^ 2 / 2) ≤
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ)) := by
    intro θ
    let hθ := min s (max 0 (2 * s * Real.cos (θ - α)))
    have hh0 : 0 ≤ hθ := le_min (le_of_lt hpos) (le_max_left _ _)
    have hmem : ∀ r ∈ Ioo (0 : ℝ) hθ, polarCoord.symm (r, θ) ∈ openLens (0, 0) v := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hr_lt_s : r < s := lt_of_lt_of_le hr.2 (min_le_left _ _)
      have hr_lt_2c : r < 2 * s * Real.cos (θ - α) := by
        have hle : hθ ≤ max 0 (2 * s * Real.cos (θ - α)) := min_le_right _ _
        have hlt : r < max 0 (2 * s * Real.cos (θ - α)) := lt_of_lt_of_le hr.2 hle
        rcases lt_max_iff.mp hlt with h1 | h2
        · linarith
        · exact h2
      have hsymm : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
      rw [hsymm]
      refine ⟨?_, ?_⟩
      · rw [hs_v]; unfold dist2
        have hsq : (0 - r * Real.cos θ) ^ 2 + (0 - r * Real.sin θ) ^ 2 = r ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq θ
          nlinarith
        rw [hsq, Real.sqrt_sq (le_of_lt hr0)]
        exact hr_lt_s
      · rw [hs_v]; unfold dist2
        rw [Real.sqrt_lt' hpos]
        have hcs1 := Real.cos_sq_add_sin_sq θ
        have hcs2 := Real.cos_sq_add_sin_sq α
        have hsub := Real.cos_sub θ α
        have hexp : (v.1 - r * Real.cos θ) ^ 2 + (v.2 - r * Real.sin θ) ^ 2 =
            r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - α) := by
          rw [hv1, hv2, hsub]
          nlinarith
        rw [hexp]
        nlinarith
    have hpt : ∀ r : ℝ,
        (Ioo (0 : ℝ) hθ).indicator (fun r => ENNReal.ofReal r) r ≤
        (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r *
          (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))) r := by
      intro r
      by_cases hr : r ∈ Ioo (0 : ℝ) hθ
      · simp only [indicator_of_mem hr, indicator_of_mem (Ioo_subset_Ioi_self hr),
          indicator_of_mem (hmem r hr), Pi.one_apply, mul_one, le_rfl]
      · simp only [indicator_of_notMem hr]; exact bot_le
    calc ENNReal.ofReal (hθ ^ 2 / 2)
        = ENNReal.ofReal (∫ r in (0 : ℝ)..hθ, r) := by
          have hderiv : ∀ x ∈ uIcc (0 : ℝ) hθ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
            intro x _; convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (continuous_id.intervalIntegrable (μ := volume) 0 hθ)]
          congr 1; ring
      _ = ENNReal.ofReal (∫ r in Ioo (0 : ℝ) hθ, r) := by
          rw [intervalIntegral.integral_of_le hh0, integral_Ioc_eq_integral_Ioo]
      _ = ∫⁻ r in Ioo (0 : ℝ) hθ, ENNReal.ofReal r := by
          have hint_id : IntegrableOn (fun r : ℝ => r) (Ioo 0 hθ) :=
            continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          rw [ofReal_integral_eq_lintegral_ofReal hint_id
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => le_of_lt hr.1)]
      _ = ∫⁻ r, (Ioo (0 : ℝ) hθ).indicator (fun r => ENNReal.ofReal r) r :=
          (lintegral_indicator measurableSet_Ioo _).symm
      _ ≤ ∫⁻ r, (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r *
            (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))) r :=
          lintegral_mono hpt
      _ = ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal r * (openLens (0, 0) v).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ)) :=
          lintegral_indicator measurableSet_Ioi _
  refine (le_trans ?_ (lintegral_mono hinner))
  let fθ : ℝ → ℝ := fun θ => (min s (max 0 (2 * s * Real.cos (θ - α)))) ^ 2 / 2
  have hf_cont : Continuous fθ :=
    (((continuous_const.min (continuous_const.max
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const))))).pow 2).div_const 2)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun θ => by dsimp only [fθ]; positivity)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  apply ENNReal.ofReal_le_ofReal
  have hshift : ∫ θ in (-Real.pi)..Real.pi, fθ θ =
      ∫ φ in (-Real.pi)..Real.pi, (min s (max 0 (2 * s * Real.cos φ))) ^ 2 / 2 := by
    let g0 : ℝ → ℝ := fun φ => (min s (max 0 (2 * s * Real.cos φ))) ^ 2 / 2
    have hcomp := intervalIntegral.integral_comp_sub_right (a := -Real.pi) (b := Real.pi) (f := g0) α
    have hper : Function.Periodic g0 (2 * Real.pi) := fun φ => by
      dsimp only [g0]; rw [Real.cos_add_two_pi]
    have hpeq := hper.intervalIntegral_add_eq (-Real.pi - α) (-Real.pi)
    have h1 : -Real.pi - α + 2 * Real.pi = Real.pi - α := by ring
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h1, h2] at hpeq
    exact hcomp.trans hpeq
  rw [hshift]
  exact lens_polar_angle_integral_ge s hpos

lemma unitSquareMeasure_openLens_ge {p q : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ interiorSquare R) (hpos : 0 < dist2 p q) (hd : dist2 p q ≤ R) :
    ENNReal.ofReal (lensConstLo * (dist2 p q) ^ 2) ≤ unitSquareMeasure (openLens p q) := by
  rw [unitSquareMeasure_apply_of_subset (measurableSet_openLens p q)
    (openLens_subset_unitSquare (le_of_lt hR) hp hd)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (volume_openLens_ge hpos)
  exact mul_le_mul_of_nonneg_right lensConstLo_le_exact (sq_nonneg _)


private lemma integral_ball_indicator_le (p : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume {q : ℝ × ℝ | dist2 p q ≤ R} ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
  have htrans : volume {q : ℝ × ℝ | dist2 p q ≤ R} = volume {w : ℝ × ℝ | dist2 (0, 0) w ≤ R} := by
    have hpre : (fun w : ℝ × ℝ => w + p) ⁻¹' {q : ℝ × ℝ | dist2 p q ≤ R} =
        {w : ℝ × ℝ | dist2 (0, 0) w ≤ R} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist2, Prod.fst_add, Prod.snd_add, zero_sub]
      have hsq : (p.1 - (w.1 + p.1)) ^ 2 + (p.2 - (w.2 + p.2)) ^ 2 = (-w.1) ^ 2 + (-w.2) ^ 2 := by ring
      rw [hsq]
    have hmeas : MeasurableSet {q : ℝ × ℝ | dist2 p q ≤ R} := by
      have hc : Continuous (fun q : ℝ × ℝ => dist2 p q) := by
        unfold dist2
        exact (((continuous_const.sub continuous_fst).pow 2).add
          ((continuous_const.sub continuous_snd).pow 2)).sqrt
      exact measurableSet_le hc.measurable measurable_const
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure (ℝ × ℝ)) p).measure_preimage
      hmeas.nullMeasurableSet).symm
  rw [htrans]
  have hmeas0 : MeasurableSet {w : ℝ × ℝ | dist2 (0, 0) w ≤ R} := by
    have hc : Continuous (fun w : ℝ × ℝ => dist2 (0, 0) w) := by
      unfold dist2
      exact (((continuous_const.sub continuous_fst).pow 2).add
        ((continuous_const.sub continuous_snd).pow 2)).sqrt
    exact measurableSet_le hc.measurable measurable_const
  rw [← lintegral_indicator_one hmeas0, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  change ∫⁻ x, ENNReal.ofReal x.1 * ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x)
      ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) ≤ _
  rw [← Measure.prod_restrict]
  have hmeas_int : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal x.1 * ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    have h1 : (fun x : ℝ × ℝ => ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm x)) =
        (polarCoord.symm ⁻¹' {w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (fun _ => 1) := by
      funext x; simp [Set.indicator]
    rw [h1]
    exact measurable_const.indicator (continuous_polarCoord_symm.measurable hmeas0)
  rw [lintegral_prod_symm _ hmeas_int.aemeasurable]
  have hinner : ∀ θ : ℝ,
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ)) ≤
      ENNReal.ofReal (R ^ 2 / 2) := by
    intro θ
    have hpt : ∀ r : ℝ,
        (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r *
          ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))) r ≤
        (Ioc (0 : ℝ) R).indicator (fun r => ENNReal.ofReal r) r := by
      intro r
      by_cases hr0 : 0 < r
      · by_cases hrR : r ≤ R
        · simp only [indicator_of_mem (Set.mem_Ioi.mpr hr0), indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr0, hrR⟩)]
          by_cases hm : polarCoord.symm (r, θ) ∈ {w : ℝ × ℝ | dist2 (0, 0) w ≤ R}
          · simp only [indicator_of_mem hm, Pi.one_apply, mul_one, le_rfl]
          · simp only [indicator_of_notMem hm, mul_zero]; exact bot_le
        · have hnot : polarCoord.symm (r, θ) ∉ {w : ℝ × ℝ | dist2 (0, 0) w ≤ R} := by
            intro hm
            change dist2 (0, 0) (r * Real.cos θ, r * Real.sin θ) ≤ R at hm
            unfold dist2 at hm
            have hsq : (0 - r * Real.cos θ) ^ 2 + (0 - r * Real.sin θ) ^ 2 = r ^ 2 := by
              have hcs := Real.cos_sq_add_sin_sq θ; nlinarith
            rw [hsq, Real.sqrt_sq (le_of_lt hr0)] at hm
            exact hrR hm
          simp only [indicator_of_mem (Set.mem_Ioi.mpr hr0), indicator_of_notMem hnot, mul_zero]
          exact bot_le
      · simp only [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0)]
        exact bot_le
    calc ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))
        = ∫⁻ r, (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r *
            ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))) r :=
          (lintegral_indicator measurableSet_Ioi _).symm
      _ ≤ ∫⁻ r, (Ioc (0 : ℝ) R).indicator (fun r => ENNReal.ofReal r) r := lintegral_mono hpt
      _ = ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal r := lintegral_indicator measurableSet_Ioc _
      _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) R, r) := by
          have hint_id : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) :=
            continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          exact (ofReal_integral_eq_lintegral_ofReal hint_id
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => le_of_lt hr.1)).symm
      _ = ENNReal.ofReal (R ^ 2 / 2) := by
          rw [← intervalIntegral.integral_of_le hR]
          have hderiv : ∀ x ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
            intro x _; convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (continuous_id.intervalIntegrable (μ := volume) 0 R)]
          congr 1; ring
  calc ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * ({w : ℝ × ℝ | dist2 (0, 0) w ≤ R}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))
      ≤ ∫⁻ _θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (R ^ 2 / 2) := lintegral_mono hinner
    _ = ENNReal.ofReal (R ^ 2 / 2) * volume (Ioo (-Real.pi) Real.pi) := setLIntegral_const _ _
    _ = ENNReal.ofReal (Real.pi * R ^ 2) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma lintegral_radial_exp_eq (p : ℝ × ℝ) {R b : ℝ} (hR : 0 ≤ R) (hb : 0 < b) :
    ∫⁻ q, ENNReal.ofReal (max 0 (R - dist2 p q) * Real.exp (-b * (dist2 p q) ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / b) * ∫ s in (0 : ℝ)..R, (1 - Real.exp (-b * s ^ 2))) := by
  let F : ℝ → ℝ := fun s => max 0 (R - s) * Real.exp (-b * s ^ 2)
  have hF_nn : ∀ s : ℝ, 0 ≤ F s := fun s => by dsimp only [F]; positivity
  have hF_cont : Continuous F :=
    (continuous_const.max (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have htrans : ∫⁻ q, ENNReal.ofReal (F (dist2 p q)) ∂volume =
      ∫⁻ w, ENNReal.ofReal (F (dist2 (0, 0) w)) ∂volume := by
    have hmp := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) p
    have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (F (dist2 p q))) := by
      have hc : Continuous (fun q : ℝ × ℝ => dist2 p q) := by
        unfold dist2
        exact (((continuous_const.sub continuous_fst).pow 2).add
          ((continuous_const.sub continuous_snd).pow 2)).sqrt
      exact ENNReal.measurable_ofReal.comp (hF_cont.comp hc).measurable
    rw [← hmp.lintegral_comp hmeas]
    refine lintegral_congr fun w => ?_
    congr 2; unfold dist2; simp only [Prod.fst_add, Prod.snd_add, zero_sub]; congr 1; ring
  rw [htrans, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  change ∫⁻ x, ENNReal.ofReal x.1 * ENNReal.ofReal (F (dist2 (0, 0) (polarCoord.symm x)))
      ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) = _
  rw [← Measure.prod_restrict]
  have hmeas_int : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal x.1 * ENNReal.ofReal (F (dist2 (0, 0) (polarCoord.symm x)))) := by
    have hc : Continuous (fun w : ℝ × ℝ => dist2 (0, 0) w) := by
      unfold dist2
      exact (((continuous_const.sub continuous_fst).pow 2).add
        ((continuous_const.sub continuous_snd).pow 2)).sqrt
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (hF_cont.comp (hc.comp continuous_polarCoord_symm)).measurable)
  rw [lintegral_prod_symm _ hmeas_int.aemeasurable]
  have hinner : ∀ θ : ℝ,
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (F (dist2 (0, 0) (polarCoord.symm (s, θ)))) =
      ENNReal.ofReal ((1 / (2 * b)) * ∫ s in (0 : ℝ)..R, (1 - Real.exp (-b * s ^ 2))) := by
    intro θ
    have hpt : ∀ s : ℝ,
        (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal s * ENNReal.ofReal (F (dist2 (0, 0) (polarCoord.symm (s, θ))))) s =
        (Ioc (0 : ℝ) R).indicator (fun s => ENNReal.ofReal (s * (R - s) * Real.exp (-b * s ^ 2))) s := by
      intro s
      by_cases hs0 : 0 < s
      · have hd : dist2 (0, 0) (polarCoord.symm (s, θ)) = s := by
          change dist2 (0, 0) (s * Real.cos θ, s * Real.sin θ) = s
          unfold dist2
          have hcs := Real.cos_sq_add_sin_sq θ
          have hsq : (0 - s * Real.cos θ) ^ 2 + (0 - s * Real.sin θ) ^ 2 = s ^ 2 := by nlinarith
          rw [hsq, Real.sqrt_sq (le_of_lt hs0)]
        by_cases hsR : s ≤ R
        · simp only [indicator_of_mem (Set.mem_Ioi.mpr hs0), indicator_of_mem (show s ∈ Ioc 0 R from ⟨hs0, hsR⟩),
            hd, F, max_eq_right (sub_nonneg.mpr hsR), ← ENNReal.ofReal_mul (le_of_lt hs0)]
          congr 1; ring
        · have hnot : s ∉ Ioc (0 : ℝ) R := fun h => hsR h.2
          simp only [indicator_of_mem (Set.mem_Ioi.mpr hs0), indicator_of_notMem hnot, hd, F,
            max_eq_left (by linarith : R - s ≤ 0), zero_mul, ENNReal.ofReal_zero, mul_zero]
      · have hnot1 : s ∉ Ioi (0 : ℝ) := hs0
        have hnot2 : s ∉ Ioc (0 : ℝ) R := fun h => hs0 h.1
        simp only [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr hpt, lintegral_indicator measurableSet_Ioc]
    have hcont_g : Continuous (fun s : ℝ => s * (R - s) * Real.exp (-b * s ^ 2)) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_g.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
        have h1 : 0 ≤ s := le_of_lt hs.1
        have h2 : 0 ≤ R - s := sub_nonneg.mpr hs.2
        positivity)]
    rw [← intervalIntegral.integral_of_le hR]
    congr 1
    let G : ℝ → ℝ := fun s => -((R - s) * Real.exp (-b * s ^ 2)) / (2 * b)
    let G' : ℝ → ℝ := fun s => s * (R - s) * Real.exp (-b * s ^ 2) + Real.exp (-b * s ^ 2) / (2 * b)
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt G (G' s) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => t - R) 1 s := by
        simpa using (hasDerivAt_id s).sub_const R
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2)) (Real.exp (-b * s ^ 2) * (-b * (2 * s))) s := by
        have hp : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * s)) s := by
          have := (hasDerivAt_pow 2 s).const_mul (-b)
          convert this using 1; ring
        exact hp.exp
      have hmul : HasDerivAt (fun t : ℝ => (t - R) * Real.exp (-b * t ^ 2) / (2 * b))
          ((1 * Real.exp (-b * s ^ 2) + (s - R) * (Real.exp (-b * s ^ 2) * (-b * (2 * s)))) / (2 * b)) s :=
        (h1.mul h2).div_const (2 * b)
      have hfn : (fun t : ℝ => (t - R) * Real.exp (-b * t ^ 2) / (2 * b)) = G := by
        funext t; dsimp only [G]; ring
      rw [hfn] at hmul
      convert hmul using 1
      dsimp only [G']
      field_simp [ne_of_gt hb]
      ring
    have hci1 : IntervalIntegrable (fun s : ℝ => s * (R - s) * Real.exp (-b * s ^ 2)) volume 0 R :=
      hcont_g.intervalIntegrable (μ := volume) 0 R
    have hci2 : IntervalIntegrable (fun s : ℝ => Real.exp (-b * s ^ 2) / (2 * b)) volume 0 R :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div_const (2 * b)).intervalIntegrable
        (μ := volume) 0 R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hci1.add hci2)
    have hG_R : G R = 0 := by simp [G]
    have hG_0 : G 0 = -R / (2 * b) := by simp [G]
    rw [hG_R, hG_0, intervalIntegral.integral_add hci1 hci2] at hftc
    have hci_exp : IntervalIntegrable (fun s : ℝ => Real.exp (-b * s ^ 2)) volume 0 R :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable (μ := volume) 0 R
    have hsub_int : ∫ s in (0 : ℝ)..R, (1 - Real.exp (-b * s ^ 2)) =
        R - ∫ s in (0 : ℝ)..R, Real.exp (-b * s ^ 2) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) hci_exp,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hdiv_int : ∫ s in (0 : ℝ)..R, Real.exp (-b * s ^ 2) / (2 * b) =
        (∫ s in (0 : ℝ)..R, Real.exp (-b * s ^ 2)) / (2 * b) :=
      intervalIntegral.integral_div _ _
    rw [hdiv_int] at hftc
    have hmul_b : (2 * b) * (∫ s in (0 : ℝ)..R, s * (R - s) * Real.exp (-b * s ^ 2)) =
        R - ∫ s in (0 : ℝ)..R, Real.exp (-b * s ^ 2) := by
      have h1 := congrArg ((2 * b) * ·) hftc
      have h2 : (2 * b) * ((∫ s in (0 : ℝ)..R, Real.exp (-b * s ^ 2)) / (2 * b)) =
          ∫ s in (0 : ℝ)..R, Real.exp (-b * s ^ 2) := mul_div_cancel₀ _ (by positivity)
      have h3 : (2 * b) * (0 - -R / (2 * b)) = R := by field_simp [ne_of_gt hb]; ring
      rw [mul_add, h2, h3] at h1
      linarith
    rw [hsub_int, ← hmul_b, ← mul_assoc, one_div_mul_cancel (by positivity : (2 * b) ≠ 0), one_mul]
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo]
  have hint_nn : 0 ≤ (1 / (2 * b)) * ∫ s in (0 : ℝ)..R, (1 - Real.exp (-b * s ^ 2)) := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hR fun s _ => ?_)
    have hle : Real.exp (-b * s ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg s]
    linarith
  rw [← ENNReal.ofReal_mul hint_nn]
  congr 1; ring


lemma measurable_emptyLens_term {n : ℕ} (u v : Fin n) (R : ℝ) :
    Measurable (fun X : Fin n → ℝ × ℝ =>
      if isEmptyLens X u v then max (0 : ℝ) (R - dist2 (X u) (X v)) else 0) := by
  have hdist : ∀ a b : Fin n, Measurable (fun X : Fin n → ℝ × ℝ => dist2 (X a) (X b)) := fun a b => by
    have hc : Continuous (fun X : Fin n → ℝ × ℝ => dist2 (X a) (X b)) := by
      unfold dist2
      have ha1 : Continuous (fun X : Fin n → ℝ × ℝ => (X a).1) := continuous_fst.comp (continuous_apply a)
      have hb1 : Continuous (fun X : Fin n → ℝ × ℝ => (X b).1) := continuous_fst.comp (continuous_apply b)
      have ha2 : Continuous (fun X : Fin n → ℝ × ℝ => (X a).2) := continuous_snd.comp (continuous_apply a)
      have hb2 : Continuous (fun X : Fin n → ℝ × ℝ => (X b).2) := continuous_snd.comp (continuous_apply b)
      exact (((ha1.sub hb1).pow 2).add ((ha2.sub hb2).pow 2)).sqrt
    exact hc.measurable
  have hmeas_set : MeasurableSet {X : Fin n → ℝ × ℝ | isEmptyLens X u v} := by
    have heq : {X : Fin n → ℝ × ℝ | isEmptyLens X u v} =
        ⋂ w : Fin n, ⋂ (_ : w ≠ u ∧ w ≠ v),
          ({X | dist2 (X u) (X w) < dist2 (X u) (X v)} ∩ {X | dist2 (X v) (X w) < dist2 (X u) (X v)})ᶜ := by
      ext X
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff, isEmptyLens]
      exact ⟨fun h w ⟨h1, h2⟩ => h w h1 h2, fun h w h1 h2 => h w ⟨h1, h2⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      ((measurableSet_lt (hdist u w) (hdist u v)).inter
        (measurableSet_lt (hdist v w) (hdist u v))).compl
  have hmax : Measurable (fun X : Fin n → ℝ × ℝ => max (0 : ℝ) (R - dist2 (X u) (X v))) :=
    measurable_const.max (measurable_const.sub (hdist u v))
  exact hmax.ite hmeas_set measurable_const

lemma integrable_emptyLens_term {n : ℕ} (u v : Fin n) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun X : Fin n → ℝ × ℝ =>
      if isEmptyLens X u v then max (0 : ℝ) (R - dist2 (X u) (X v)) else 0) (configMeasure n) := by
  refine Integrable.mono' (integrable_const R) (measurable_emptyLens_term u v R).aestronglyMeasurable ?_
  filter_upwards with X
  have hnn : 0 ≤ if isEmptyLens X u v then max (0 : ℝ) (R - dist2 (X u) (X v)) else 0 := by
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  rw [Real.norm_of_nonneg hnn]
  split_ifs
  · exact max_le hR (by linarith [dist2_nonneg (X u) (X v)])
  · exact hR

lemma expected_emptyLens_pair_le {m : ℕ} (hm : 0 < m) {u v : Fin (m + 2)} (huv : u < v)
    {R : ℝ} (hR0 : 0 < R) (hR4 : 4 * R ≤ 1) :
    ∫ X, (if isEmptyLens X u v then max (0 : ℝ) (R - dist2 (X u) (X v)) else 0) ∂configMeasure (m + 2) ≤
      8 * Real.pi * R ^ 4 +
      (Real.pi / ((m : ℝ) * lensConstLo)) *
        ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2)) := by
  obtain ⟨v', hv'⟩ : ∃ v' : Fin (m + 1), u.succAbove v' = v := by
    rcases Fin.exists_succAbove_eq (ne_of_gt huv) with ⟨v', hv'⟩
    exact ⟨v', hv'⟩
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ × ℝ) u
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) v'
  have hmp1 : MeasurePreserving e1 (configMeasure (m + 2))
      (unitSquareMeasure.prod (configMeasure (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ => unitSquareMeasure) u
  have hmp2 : MeasurePreserving e2 (configMeasure (m + 1))
      (unitSquareMeasure.prod (configMeasure m)) :=
    measurePreserving_piFinSuccAbove (fun _ => unitSquareMeasure) v'
  let f : (Fin (m + 2) → ℝ × ℝ) → ℝ :=
    fun X => if isEmptyLens X u v then max (0 : ℝ) (R - dist2 (X u) (X v)) else 0
  have hf_nn : ∀ X, 0 ≤ f X := fun X => by
    dsimp only [f]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hofReal : ENNReal.ofReal (∫ X, f X ∂configMeasure (m + 2)) =
      ∫⁻ X, ENNReal.ofReal (f X) ∂configMeasure (m + 2) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_emptyLens_term u v (le_of_lt hR0))
      (Filter.Eventually.of_forall hf_nn)
  have hmeas_f : Measurable (fun X => ENNReal.ofReal (f X)) :=
    ENNReal.measurable_ofReal.comp (measurable_emptyLens_term u v R)
  have hiter : ∫⁻ X, ENNReal.ofReal (f X) ∂configMeasure (m + 2) =
      ∫⁻ p, (∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m)
        ∂unitSquareMeasure) ∂unitSquareMeasure := by
    have h1 : ∫⁻ X, ENNReal.ofReal (f X) ∂configMeasure (m + 2) =
        ∫⁻ z, ENNReal.ofReal (f (e1.symm z)) ∂(unitSquareMeasure.prod (configMeasure (m + 1))) := by
      calc ∫⁻ X, ENNReal.ofReal (f X) ∂configMeasure (m + 2)
          = ∫⁻ X, (fun z => ENNReal.ofReal (f (e1.symm z))) (e1 X) ∂configMeasure (m + 2) :=
            lintegral_congr fun X => by simp
        _ = ∫⁻ z, ENNReal.ofReal (f (e1.symm z)) ∂(unitSquareMeasure.prod (configMeasure (m + 1))) :=
            hmp1.lintegral_comp (hmeas_f.comp e1.symm.measurable)
    rw [h1, lintegral_prod (fun z => ENNReal.ofReal (f (e1.symm z))) (hmeas_f.comp e1.symm.measurable).aemeasurable]
    refine lintegral_congr fun p => ?_
    have hmeas_p : Measurable (fun Y : Fin (m + 1) → ℝ × ℝ => ENNReal.ofReal (f (e1.symm (p, Y)))) :=
      (hmeas_f.comp e1.symm.measurable).comp (measurable_const.prodMk measurable_id)
    have h2 : ∫⁻ Y, ENNReal.ofReal (f (e1.symm (p, Y))) ∂configMeasure (m + 1) =
        ∫⁻ z, ENNReal.ofReal (f (e1.symm (p, e2.symm z))) ∂(unitSquareMeasure.prod (configMeasure m)) := by
      calc ∫⁻ Y, ENNReal.ofReal (f (e1.symm (p, Y))) ∂configMeasure (m + 1)
          = ∫⁻ Y, (fun z => ENNReal.ofReal (f (e1.symm (p, e2.symm z)))) (e2 Y) ∂configMeasure (m + 1) :=
            lintegral_congr fun Y => by simp
        _ = ∫⁻ z, ENNReal.ofReal (f (e1.symm (p, e2.symm z))) ∂(unitSquareMeasure.prod (configMeasure m)) :=
            hmp2.lintegral_comp (hmeas_p.comp e2.symm.measurable)
    rw [h2, lintegral_prod (fun z => ENNReal.ofReal (f (e1.symm (p, e2.symm z)))) (hmeas_p.comp e2.symm.measurable).aemeasurable]
  have hZ_bound : ∀ p q : ℝ × ℝ,
      ∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m ≤
        ENNReal.ofReal (max 0 (R - dist2 p q)) *
          (unitSquareMeasure (openLens p q)ᶜ) ^ m := by
    intro p q
    let Xof (Z : Fin m → ℝ × ℝ) := e1.symm (p, e2.symm (q, Z))
    have hXu : ∀ Z, Xof Z u = p := fun Z => by simp [Xof, e1]
    have hXv : ∀ Z, Xof Z v = q := fun Z => by rw [← hv']; simp [Xof, e1, e2]
    have hsub : ∀ Z, isEmptyLens (Xof Z) u v → Z ∈ Set.pi Set.univ (fun _ : Fin m => (openLens p q)ᶜ) := by
      intro Z hlens k _ hmem
      let w : Fin (m + 2) := u.succAbove (v'.succAbove k)
      have hwu : w ≠ u := Fin.succAbove_ne u _
      have hwv : w ≠ v := by
        rw [← hv']; intro heq
        exact Fin.succAbove_ne v' k (Fin.succAbove_right_injective heq)
      have hXw : Xof Z w = Z k := by simp [Xof, w, e1, e2]
      have hbad := hlens w hwu hwv
      rw [hXu Z, hXv Z, hXw] at hbad
      exact hbad hmem
    have hpt : ∀ Z, ENNReal.ofReal (f (Xof Z)) ≤
        (Set.pi Set.univ (fun _ : Fin m => (openLens p q)ᶜ)).indicator
          (fun _ => ENNReal.ofReal (max 0 (R - dist2 p q))) Z := by
      intro Z
      dsimp only [f]
      by_cases hl : isEmptyLens (Xof Z) u v
      · simp only [hl, ↓reduceIte, hXu Z, hXv Z, indicator_of_mem (hsub Z hl), le_rfl]
      · simp only [hl, ↓reduceIte, ENNReal.ofReal_zero]; exact bot_le
    calc ∫⁻ Z, ENNReal.ofReal (f (Xof Z)) ∂configMeasure m
        ≤ ∫⁻ Z, (Set.pi Set.univ (fun _ : Fin m => (openLens p q)ᶜ)).indicator
            (fun _ => ENNReal.ofReal (max 0 (R - dist2 p q))) Z ∂configMeasure m := lintegral_mono hpt
      _ = ENNReal.ofReal (max 0 (R - dist2 p q)) *
            configMeasure m (Set.pi Set.univ (fun _ : Fin m => (openLens p q)ᶜ)) :=
          lintegral_indicator_const (MeasurableSet.univ_pi fun _ => (measurableSet_openLens p q).compl) _
      _ = ENNReal.ofReal (max 0 (R - dist2 p q)) * (unitSquareMeasure (openLens p q)ᶜ) ^ m := by
          dsimp only [configMeasure]
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb_pos : 0 < (m : ℝ) * lensConstLo := by
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hl := lensConstLo_pos
    positivity
  have hq_int : ∀ p ∈ interiorSquare R,
      ∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m) ∂unitSquareMeasure ≤
        ENNReal.ofReal ((Real.pi / ((m : ℝ) * lensConstLo)) *
          ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2))) := by
    intro p hp
    have hpt_q : ∀ q : ℝ × ℝ,
        ENNReal.ofReal (max 0 (R - dist2 p q)) * (unitSquareMeasure (openLens p q)ᶜ) ^ m ≤
          ENNReal.ofReal (max 0 (R - dist2 p q) * Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2)) := by
      intro q
      by_cases hle : dist2 p q ≤ R
      · by_cases hpos : 0 < dist2 p q
        · have hL_le1 : lensConstLo * (dist2 p q) ^ 2 ≤ 1 := by
            unfold lensConstLo; nlinarith [sq_nonneg (dist2 p q)]
          have hcompl_le : unitSquareMeasure (openLens p q)ᶜ ≤
              ENNReal.ofReal (1 - lensConstLo * (dist2 p q) ^ 2) := by
            rw [measure_compl (measurableSet_openLens p q) (measure_ne_top _ _), measure_univ,
              show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
              ENNReal.ofReal_sub _ (by have := lensConstLo_pos; positivity)]
            exact tsub_le_tsub_left (unitSquareMeasure_openLens_ge hR0 hp hpos hle) _
          have hpow_le : (unitSquareMeasure (openLens p q)ᶜ) ^ m ≤
              ENNReal.ofReal (Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2)) := by
            calc (unitSquareMeasure (openLens p q)ᶜ) ^ m
                ≤ (ENNReal.ofReal (1 - lensConstLo * (dist2 p q) ^ 2)) ^ m :=
                  pow_le_pow_left' hcompl_le m
              _ = ENNReal.ofReal ((1 - lensConstLo * (dist2 p q) ^ 2) ^ m) :=
                  (ENNReal.ofReal_pow (by linarith) m).symm
              _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2)) := by
                  apply ENNReal.ofReal_le_ofReal
                  have h1 := pow_le_pow_left₀ (by linarith)
                    (by linarith [Real.add_one_le_exp (-(lensConstLo * (dist2 p q) ^ 2))] :
                      1 - lensConstLo * (dist2 p q) ^ 2 ≤ Real.exp (-(lensConstLo * (dist2 p q) ^ 2))) m
                  rw [← Real.exp_nat_mul] at h1
                  convert h1 using 2; ring
          calc ENNReal.ofReal (max 0 (R - dist2 p q)) * (unitSquareMeasure (openLens p q)ᶜ) ^ m
              ≤ ENNReal.ofReal (max 0 (R - dist2 p q)) *
                  ENNReal.ofReal (Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2)) :=
                mul_le_mul_right hpow_le _
            _ = ENNReal.ofReal (max 0 (R - dist2 p q) * Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2)) :=
                (ENNReal.ofReal_mul (le_max_left _ _)).symm
        · have hd0 : dist2 p q = 0 := le_antisymm (not_lt.mp hpos) (dist2_nonneg _ _)
          rw [hd0]
          have hle1 : (unitSquareMeasure (openLens p q)ᶜ) ^ m ≤ 1 := by
            calc _ ≤ (1 : ℝ≥0∞) ^ m := pow_le_pow_left' ((measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])) m
              _ = 1 := one_pow m
          simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
          exact (mul_le_mul_right hle1 _).trans (by rw [mul_one])
      · have h0 : max 0 (R - dist2 p q) = 0 := max_eq_left (by linarith)
        simp [h0]
    calc ∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m) ∂unitSquareMeasure
        ≤ ∫⁻ q, ENNReal.ofReal (max 0 (R - dist2 p q) * Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2))
            ∂unitSquareMeasure := lintegral_mono fun q => (hZ_bound p q).trans (hpt_q q)
      _ ≤ ∫⁻ q, ENNReal.ofReal (max 0 (R - dist2 p q) * Real.exp (-((m : ℝ) * lensConstLo) * (dist2 p q) ^ 2))
            ∂volume := lintegral_mono' unitSquareMeasure_le_volume le_rfl
      _ = ENNReal.ofReal ((Real.pi / ((m : ℝ) * lensConstLo)) *
            ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2))) :=
          lintegral_radial_exp_eq p (le_of_lt hR0) hb_pos
  have hq_bdy : ∀ p : ℝ × ℝ,
      ∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m) ∂unitSquareMeasure ≤
        ENNReal.ofReal (Real.pi * R ^ 3) := by
    intro p
    have hpt_q : ∀ q : ℝ × ℝ,
        ENNReal.ofReal (max 0 (R - dist2 p q)) * (unitSquareMeasure (openLens p q)ᶜ) ^ m ≤
          ({q : ℝ × ℝ | dist2 p q ≤ R}).indicator (fun _ => ENNReal.ofReal R) q := by
      intro q
      by_cases hle : dist2 p q ≤ R
      · rw [indicator_of_mem hle]
        have h1 : ENNReal.ofReal (max 0 (R - dist2 p q)) ≤ ENNReal.ofReal R :=
          ENNReal.ofReal_le_ofReal (max_le (le_of_lt hR0) (by linarith [dist2_nonneg p q]))
        have h2 : (unitSquareMeasure (openLens p q)ᶜ) ^ m ≤ 1 := by
          calc _ ≤ (1 : ℝ≥0∞) ^ m := pow_le_pow_left' ((measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])) m
            _ = 1 := one_pow m
        exact (mul_le_mul' h1 h2).trans (by rw [mul_one])
      · have h0 : max 0 (R - dist2 p q) = 0 := max_eq_left (by linarith)
        simp [h0]
    have hmeasB : MeasurableSet {q : ℝ × ℝ | dist2 p q ≤ R} := by
      have hc : Continuous (fun q : ℝ × ℝ => dist2 p q) := by
        unfold dist2
        exact (((continuous_const.sub continuous_fst).pow 2).add
          ((continuous_const.sub continuous_snd).pow 2)).sqrt
      exact measurableSet_le hc.measurable measurable_const
    calc ∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m) ∂unitSquareMeasure
        ≤ ∫⁻ q, ({q : ℝ × ℝ | dist2 p q ≤ R}).indicator (fun _ => ENNReal.ofReal R) q ∂unitSquareMeasure :=
          lintegral_mono fun q => (hZ_bound p q).trans (hpt_q q)
      _ ≤ ∫⁻ q, ({q : ℝ × ℝ | dist2 p q ≤ R}).indicator (fun _ => ENNReal.ofReal R) q ∂volume :=
          lintegral_mono' unitSquareMeasure_le_volume le_rfl
      _ = ENNReal.ofReal R * volume {q : ℝ × ℝ | dist2 p q ≤ R} := lintegral_indicator_const hmeasB _
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal (Real.pi * R ^ 2) :=
          mul_le_mul_right (integral_ball_indicator_le p (le_of_lt hR0)) _
      _ = ENNReal.ofReal (Real.pi * R ^ 3) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hR0)]; congr 1; ring
  let C_lens : ℝ := (Real.pi / ((m : ℝ) * lensConstLo)) *
    ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2))
  have hC_nn : 0 ≤ C_lens := by
    dsimp only [C_lens]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (le_of_lt hR0) fun s _ => ?_)
    have hle : Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg s]
    linarith
  have hpt_p : ∀ p : ℝ × ℝ,
      ∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m) ∂unitSquareMeasure ≤
        (interiorSquare R).indicator (fun _ => ENNReal.ofReal C_lens) p +
        (interiorSquare R)ᶜ.indicator (fun _ => ENNReal.ofReal (Real.pi * R ^ 3)) p := by
    intro p
    by_cases hp : p ∈ interiorSquare R
    · simp only [indicator_of_mem hp, indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero]
      exact hq_int p hp
    · simp only [indicator_of_notMem hp, indicator_of_mem (show p ∈ (interiorSquare R)ᶜ from hp), zero_add]
      exact hq_bdy p
  have htotal_enn : ENNReal.ofReal (∫ X, f X ∂configMeasure (m + 2)) ≤
      ENNReal.ofReal (8 * Real.pi * R ^ 4 + C_lens) := by
    rw [hofReal, hiter]
    calc ∫⁻ p, (∫⁻ q, (∫⁻ Z, ENNReal.ofReal (f (e1.symm (p, e2.symm (q, Z)))) ∂configMeasure m)
            ∂unitSquareMeasure) ∂unitSquareMeasure
        ≤ ∫⁻ p, ((interiorSquare R).indicator (fun _ => ENNReal.ofReal C_lens) p +
            (interiorSquare R)ᶜ.indicator (fun _ => ENNReal.ofReal (Real.pi * R ^ 3)) p)
            ∂unitSquareMeasure := lintegral_mono hpt_p
      _ = ENNReal.ofReal C_lens * unitSquareMeasure (interiorSquare R) +
            ENNReal.ofReal (Real.pi * R ^ 3) * unitSquareMeasure (interiorSquare R)ᶜ := by
          rw [lintegral_add_left (measurable_const.indicator (measurableSet_interiorSquare R)),
            lintegral_indicator_const (measurableSet_interiorSquare R),
            lintegral_indicator_const (measurableSet_interiorSquare R).compl]
      _ ≤ ENNReal.ofReal C_lens * 1 + ENNReal.ofReal (Real.pi * R ^ 3) * ENNReal.ofReal (8 * R) := by
          refine add_le_add ?_ (mul_le_mul_right (unitSquareMeasure_compl_interiorSquare_le (le_of_lt hR0) hR4) _)
          exact mul_le_mul_right ((measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])) _
      _ = ENNReal.ofReal (8 * Real.pi * R ^ 4 + C_lens) := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hC_nn (by positivity)]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hC_nn, show 0 ≤ 8 * Real.pi * R ^ 4 by positivity])).mp htotal_enn

theorem emstConst2DLB_ge_lens_integral {R0 : ℝ} (hR0 : 0 < R0) :
    R0 - (Real.pi / (2 * lensConstLo)) * ∫ t in (0 : ℝ)..R0, (1 - Real.exp (-lensConstLo * t ^ 2)) ≤
      emstConst2DLB := by
  let I0 : ℝ := ∫ t in (0 : ℝ)..R0, (1 - Real.exp (-lensConstLo * t ^ 2))
  let Lseq (n : ℕ) : ℝ :=
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R0 -
    ((((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2) / Real.sqrt (n : ℝ)) *
      (8 * Real.pi * (R0 / Real.sqrt (n : ℝ)) ^ 4) -
    (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (2 * ((n - 2 : ℕ) : ℝ) * (n : ℝ))) *
      (Real.pi / lensConstLo) * I0
  have hL_tend : Tendsto Lseq atTop (𝓝 (R0 - (Real.pi / (2 * lensConstLo)) * I0)) := by
    have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hinv_sq : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
        have h1 : max b 0 ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have h2 : max b 0 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (le_max_right b 0) (Nat.cast_nonneg n)]; exact h1
        exact le_trans (le_max_left b 0) h2
      exact (tendsto_inv_atTop_zero.comp hsq).congr fun n => by simp only [Function.comp_apply, one_div]
    have ht1 : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R0) atTop (𝓝 R0) := by
      have heq : (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R0) =ᶠ[atTop]
          fun n : ℕ => (1 - 1 / (n : ℝ)) * R0 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]
      rw [tendsto_congr' heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := R0))
    have ht2 : Tendsto (fun n : ℕ =>
        ((((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2) / Real.sqrt (n : ℝ)) *
          (8 * Real.pi * (R0 / Real.sqrt (n : ℝ)) ^ 4)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ =>
          ((((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2) / Real.sqrt (n : ℝ)) *
            (8 * Real.pi * (R0 / Real.sqrt (n : ℝ)) ^ 4)) =ᶠ[atTop]
          fun n : ℕ => (4 * Real.pi * R0 ^ 4) * (1 - 1 / (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
        rw [Nat.cast_sub hn, Nat.cast_one]
        field_simp [ne_of_gt hn_pos, ne_of_gt hsq_pos]
        have hsq5 : Real.sqrt (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
          calc Real.sqrt (n : ℝ) ^ 5 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 * Real.sqrt (n : ℝ) := by ring
            _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by rw [hsq2]
        nlinarith
      rw [tendsto_congr' heq]
      have hprod := ((tendsto_const_nhds (x := 4 * Real.pi * R0 ^ 4)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)).mul hinv_sq
      simpa using hprod
    have ht3 : Tendsto (fun n : ℕ =>
        (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (2 * ((n - 2 : ℕ) : ℝ) * (n : ℝ))) *
          (Real.pi / lensConstLo) * I0) atTop (𝓝 ((Real.pi / (2 * lensConstLo)) * I0)) := by
      have hratio : Tendsto (fun n : ℕ =>
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (2 * ((n - 2 : ℕ) : ℝ) * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
        have heq : (fun n : ℕ =>
            ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (2 * ((n - 2 : ℕ) : ℝ) * (n : ℝ))) =ᶠ[atTop]
            fun n : ℕ => (1 / 2) * ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))⁻¹) := by
          filter_upwards [eventually_ge_atTop 3] with n hn
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hm2 : (n : ℝ) - 2 ≠ 0 := by
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_one, Nat.cast_ofNat]
          field_simp [hn0, hm2]
        rw [tendsto_congr' heq]
        have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
        have hinv2 := (tendsto_const_nhds.sub h2).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul hinv2).const_mul (1 / 2 : ℝ)
      have hmul := (hratio.mul (tendsto_const_nhds (x := Real.pi / lensConstLo))).mul
        (tendsto_const_nhds (x := I0))
      have hlim : 1 / 2 * (Real.pi / lensConstLo) * I0 = Real.pi / (2 * lensConstLo) * I0 := by ring
      rwa [hlim] at hmul
    simpa [Lseq] using (ht1.sub ht2).sub ht3
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      Lseq n ≤ (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ) := by
    let N0 : ℕ := max 3 (Nat.ceil ((4 * R0) ^ 2))
    filter_upwards [eventually_ge_atTop N0] with n hn
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hm_pos : 0 < m := by omega
    have hsqn_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    let R : ℝ := R0 / Real.sqrt ((m + 2 : ℕ) : ℝ)
    have hR_pos : 0 < R := div_pos hR0 hsqn_pos
    have hR4 : 4 * R ≤ 1 := by
      dsimp only [R]
      rw [mul_div_assoc', div_le_one hsqn_pos, Real.le_sqrt (by positivity) (by positivity)]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    let pairs := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 < p.2)
    have hE_ge : ((m + 1 : ℕ) : ℝ) * R -
        ∑ p ∈ pairs, ∫ X, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)
          ∂configMeasure (m + 2) ≤
        ∫ X, mstLength (m + 2) X ∂configMeasure (m + 2) := by
      have hsum_int : ∀ s : Finset (Fin (m + 2) × Fin (m + 2)),
          Integrable (fun X : Fin (m + 2) → ℝ × ℝ =>
            ∑ p ∈ s, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0))
            (configMeasure (m + 2)) ∧
          (∫ X, (∑ p ∈ s, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0))
            ∂configMeasure (m + 2)) =
          ∑ p ∈ s, ∫ X, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)
            ∂configMeasure (m + 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          have hfun : (fun X : Fin (m + 2) → ℝ × ℝ =>
              ∑ p ∈ insert a t, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)) =
              fun X => (if isEmptyLens X a.1 a.2 then max (0 : ℝ) (R - dist2 (X a.1) (X a.2)) else 0) +
                ∑ p ∈ t, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0) := by
            funext X; exact Finset.sum_insert ha
          rw [hfun]
          have ha_int := integrable_emptyLens_term a.1 a.2 (le_of_lt hR_pos)
          refine ⟨ha_int.add ih.1, ?_⟩
          rw [integral_add ha_int ih.1, ih.2, Finset.sum_insert ha]
      have hint_sum := (hsum_int pairs).1
      have hsub_int : Integrable (fun X : Fin (m + 2) → ℝ × ℝ =>
          ((m + 1 : ℕ) : ℝ) * R -
            ∑ p ∈ pairs, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0))
          (configMeasure (m + 2)) :=
        (integrable_const _).sub hint_sum
      have hmono := integral_mono hsub_int
        (mstLength_integrable (m + 2) (Nat.succ_pos _))
        (fun X => mstLength_ge_emptyLens_sum (Nat.succ_pos _) X (le_of_lt hR_pos))
      rw [integral_sub (integrable_const _) hint_sum, integral_const, Measure.real, measure_univ,
        ENNReal.toReal_one, one_smul, (hsum_int pairs).2] at hmono
      exact hmono
    have hpair_card : (pairs.card : ℝ) = (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) / 2 := by
      have hnat : 2 * pairs.card = (m + 2) * (m + 1) := by
        have hdisj : Disjoint pairs ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.2 < p.1)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hcard_swap : ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.2 < p.1)).card =
            pairs.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro p1 _ p2 _ heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩; exact Prod.ext h2 h1
          · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
        have hne_card : ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 ≠ p.2)).card =
            (m + 2) * (m + 1) := by
          have hdiag_univ : ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 = p.2)).card =
              (Finset.univ : Finset (Fin (m + 2))).card := by
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro p1 hp1 p2 hp2 heq
              have h1 := (Finset.mem_filter.mp hp1).2
              have h2 := (Finset.mem_filter.mp hp2).2
              exact Prod.ext heq (h1.symm.trans (heq.trans h2))
            · intro i _; exact ⟨(i, i), by simp, rfl⟩
          have hdiag : ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 = p.2)).card = m + 2 :=
            hdiag_univ.trans (by simp)
          have hdisj_d : Disjoint
              ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p => p.1 = p.2)
              ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p => p.1 ≠ p.2) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion_d :
              ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p => p.1 = p.2) ∪
              ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p => p.1 ≠ p.2) =
              Finset.univ := by
            ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em _
          have htot := Finset.card_union_of_disjoint hdisj_d
          rw [hunion_d, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
          have : (m + 2) * (m + 2) = (m + 2) + (m + 2) * (m + 1) := by ring
          omega
        have hunion : pairs ∪ (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.2 < p.1) =
            Finset.univ.filter fun p => p.1 ≠ p.2 := by
          ext p; simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_iff_lt_or_gt.symm
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, hne_card, hcard_swap] at hc
        omega
      have hreal : (2 : ℝ) * (pairs.card : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hint_scale :
        ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2)) ≤
          I0 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
      have hmul := intervalIntegral.integral_comp_mul_left (a := 0) (b := R0)
        (f := fun s => 1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2))
        (inv_ne_zero (ne_of_gt hsqn_pos))
      rw [mul_zero, inv_mul_eq_div, smul_eq_mul, inv_inv] at hmul
      have hchange : ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2)) =
          (∫ t in (0 : ℝ)..R0, (1 - Real.exp (-((m : ℝ) * lensConstLo) * ((Real.sqrt ((m + 2 : ℕ) : ℝ))⁻¹ * t) ^ 2))) /
            Real.sqrt ((m + 2 : ℕ) : ℝ) := by
        dsimp only [R]
        rw [eq_div_iff (ne_of_gt hsqn_pos), mul_comm]
        exact hmul.symm
      rw [hchange]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hsqn_pos)
      refine intervalIntegral.integral_mono_on (le_of_lt hR0)
        ((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)))).intervalIntegrable (μ := volume) 0 R0)
        ((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).intervalIntegrable (μ := volume) 0 R0) ?_
      intro t _
      have hexp_ge : Real.exp (-lensConstLo * t ^ 2) ≤
          Real.exp (-((m : ℝ) * lensConstLo) * ((Real.sqrt ((m + 2 : ℕ) : ℝ))⁻¹ * t) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : ((Real.sqrt ((m + 2 : ℕ) : ℝ))⁻¹ * t) ^ 2 = t ^ 2 / ((m + 2 : ℕ) : ℝ) := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
        rw [hsq]
        have hrat : (m : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; push_cast; linarith
        have hL0 := lensConstLo_pos
        have hprod : -((m : ℝ) * lensConstLo) * (t ^ 2 / ((m + 2 : ℕ) : ℝ)) =
            -((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * (lensConstLo * t ^ 2) := by ring
        have hLt : 0 ≤ lensConstLo * t ^ 2 := mul_nonneg (le_of_lt hL0) (sq_nonneg t)
        rw [hprod]
        nlinarith
      linarith
    have hsum_le :
        (∑ p ∈ pairs, ∫ X, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)
          ∂configMeasure (m + 2)) ≤
        (pairs.card : ℝ) * (8 * Real.pi * R ^ 4 + (Real.pi / ((m : ℝ) * lensConstLo)) * (I0 / Real.sqrt ((m + 2 : ℕ) : ℝ))) := by
      calc _ ≤ ∑ _p ∈ pairs, (8 * Real.pi * R ^ 4 +
              (Real.pi / ((m : ℝ) * lensConstLo)) *
                ∫ s in (0 : ℝ)..R, (1 - Real.exp (-((m : ℝ) * lensConstLo) * s ^ 2))) :=
            Finset.sum_le_sum fun p hp =>
              expected_emptyLens_pair_le hm_pos (Finset.mem_filter.mp hp).2 hR_pos hR4
        _ = (pairs.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hint_scale (by have := lensConstLo_pos; positivity)
    have hdiv := div_le_div_of_nonneg_right (le_trans (sub_le_sub_left hsum_le _) hE_ge) (le_of_lt hsqn_pos)
    refine le_trans ?_ hdiv
    dsimp only [Lseq, R]
    rw [hpair_card]
    have hsub1 : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
    have hsub2 : ((m + 2 - 2 : ℕ) : ℝ) = (m : ℝ) := by simp
    rw [hsub1, hsub2]
    have hne_n : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_m : (m : ℝ) ≠ 0 := by positivity
    have hne_L : lensConstLo ≠ 0 := ne_of_gt lensConstLo_pos
    have hsq_mul : Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have ht1_eq : (((m + 1 : ℕ) : ℝ) * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ))) / Real.sqrt ((m + 2 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * R0 := by
      rw [mul_div_assoc, div_div, hsq_mul]; ring
    have ht2_eq : ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) *
          (8 * Real.pi * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ)) ^ 4)) / Real.sqrt ((m + 2 : ℕ) : ℝ) =
        ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) / Real.sqrt ((m + 2 : ℕ) : ℝ)) *
          (8 * Real.pi * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ)) ^ 4) := by ring
    have ht3_eq : ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) *
          ((Real.pi / ((m : ℝ) * lensConstLo)) * (I0 / Real.sqrt ((m + 2 : ℕ) : ℝ)))) /
          Real.sqrt ((m + 2 : ℕ) : ℝ) =
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ) * ((m + 2 : ℕ) : ℝ))) *
          (Real.pi / lensConstLo) * I0 := by
      have h1 : ((Real.pi / ((m : ℝ) * lensConstLo)) * (I0 / Real.sqrt ((m + 2 : ℕ) : ℝ))) /
          Real.sqrt ((m + 2 : ℕ) : ℝ) = (Real.pi / ((m : ℝ) * lensConstLo)) * (I0 / ((m + 2 : ℕ) : ℝ)) := by
        rw [mul_div_assoc, div_div, hsq_mul]
      rw [mul_div_assoc, h1]
      field_simp [hne_n, hne_m, hne_L]
    have hsplit_div : (((m + 1 : ℕ) : ℝ) * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ)) -
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) *
            (8 * Real.pi * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ)) ^ 4 +
              (Real.pi / ((m : ℝ) * lensConstLo)) * (I0 / Real.sqrt ((m + 2 : ℕ) : ℝ)))) /
          Real.sqrt ((m + 2 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ))) / Real.sqrt ((m + 2 : ℕ) : ℝ) -
        ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) *
          (8 * Real.pi * (R0 / Real.sqrt ((m + 2 : ℕ) : ℝ)) ^ 4)) / Real.sqrt ((m + 2 : ℕ) : ℝ) -
        ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) *
          ((Real.pi / ((m : ℝ) * lensConstLo)) * (I0 / Real.sqrt ((m + 2 : ℕ) : ℝ)))) /
          Real.sqrt ((m + 2 : ℕ) : ℝ) := by ring
    linarith [ht1_eq, ht2_eq, ht3_eq, hsplit_div]
  unfold emstConst2DLB
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop Lseq := hL_tend.isBoundedUnder_ge
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) := by
    refine ⟨6, fun a ha => ?_⟩
    have hle6 : ∀ᶠ n : ℕ in atTop,
        (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ) ≤ 6 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hint_le : ∫ X, mstLength n X ∂configMeasure n ≤ 6 * Real.sqrt (n : ℝ) := by
        have h1 := integral_mono_ae (mstLength_integrable n hn) (integrable_const (6 * Real.sqrt (n : ℝ)))
          (by filter_upwards [configMeasure_mem_ae n] with X hX; exact mstLength_le_six_sqrt hn X hX)
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h1
        exact h1
      exact (div_le_iff₀ hsq_pos).mpr hint_le
    rcases (hle6.and ha).exists with ⟨_, h2, h1⟩
    exact le_trans h1 h2
  calc R0 - (Real.pi / (2 * lensConstLo)) * I0
      = Filter.liminf Lseq atTop := hL_tend.liminf_eq.symm
    _ ≤ Filter.liminf (fun n : ℕ => (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) atTop :=
        Filter.liminf_le_liminf hev_ge hbdd hcob

end EMST2DLB
