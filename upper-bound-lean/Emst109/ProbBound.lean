module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds
public import Emst109.Kruskal
public import Emst109.AnalyticSound

@[expose] public section


namespace Emst109.ProbBound

open MeasureTheory Set Filter Topology Emst109 Emst109.Cert Emst109.CertSound Emst109.AnalyticSound Emst109.Kruskal
open scoped Classical

private lemma D_pos_nat : 0 < D := by decide
private lemma D_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D_pos_nat
private lemma D2_pos_nat : 0 < D2 := by decide
private lemma D2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast D2_pos_nat

instance : IsProbabilityMeasure unitSquareMeasure := by
  constructor
  simp only [unitSquareMeasure, Measure.prod_apply MeasurableSet.univ]
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    simp [Real.volume_Icc]
  simp [h1]

lemma unitSquareMeasure_eq_restrict :
    unitSquareMeasure = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [unitSquareMeasure, Measure.volume_eq_prod, Measure.prod_restrict]

lemma unitSquareMeasure_of_subset {A : Set Point}
    (hA : A ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    unitSquareMeasure A = volume A := by
  rw [unitSquareMeasure_eq_restrict, Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc),
    inter_eq_self_of_subset_left hA]

private lemma setIntegral_union_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s t : Set α} (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hs : IntegrableOn f s μ) (ht : IntegrableOn f t μ)
    (hms : MeasurableSet s) (hmt : MeasurableSet t) :
    ∫ x in s ∪ t, f x ∂μ ≤ (∫ x in s, f x ∂μ) + (∫ x in t, f x ∂μ) := by
  have hu : s ∪ t = s ∪ (t \ s) := by ext x; simp only [mem_union, Set.mem_sdiff]; tauto
  have hts : ∫ x in t \ s, f x ∂μ ≤ ∫ x in t, f x ∂μ :=
    setIntegral_mono_set ht (ae_restrict_of_ae hf) (Eventually.of_forall sdiff_subset)
  rw [hu, setIntegral_union disjoint_sdiff_self_right (hmt.diff hms) hs (ht.mono_set sdiff_subset)]
  linarith

lemma unitSquareMeasure_toReal_le_one (A : Set Point) : (unitSquareMeasure A).toReal ≤ 1 := by
  have h := measure_mono (μ := unitSquareMeasure) (subset_univ A)
  rw [measure_univ] at h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h

def shiftScale (p : Point) (r : ℝ) (q : Point) : Point :=
  (p.1 + r * q.1, p.2 + r * q.2)

lemma measurable_shiftScale (p : Point) (r : ℝ) : Measurable (shiftScale p r) :=
  (by unfold shiftScale; fun_prop : Continuous _).measurable

lemma shiftScale_injective (p : Point) {r : ℝ} (hr : 0 < r) : Function.Injective (shiftScale p r) := by
  intro a b hab
  simp only [shiftScale, Prod.mk.injEq] at hab
  exact Prod.ext (mul_left_cancel₀ hr.ne' (by linarith)) (mul_left_cancel₀ hr.ne' (by linarith))

lemma volume_shiftScale (p : Point) {r : ℝ} (hr : 0 < r) {A : Set Point} (hA : MeasurableSet A) :
    volume (shiftScale p r '' A) = ENNReal.ofReal (r ^ 2) * volume A := by
  have hmeas_img : MeasurableSet (shiftScale p r '' A) := by
    have heq : shiftScale p r '' A =
        (fun q : Point => ((q.1 - p.1) / r, (q.2 - p.2) / r)) ⁻¹' A := by
      ext q; simp only [mem_image, mem_preimage, shiftScale, Prod.ext_iff]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        have ha1 : (q.1 - p.1) / r = a.1 := by field_simp [hr.ne']; linarith
        have ha2 : (q.2 - p.2) / r = a.2 := by field_simp [hr.ne']; linarith
        rwa [ha1, ha2]
      · intro hq
        exact ⟨((q.1 - p.1) / r, (q.2 - p.2) / r), hq,
          by field_simp [hr.ne']; ring, by field_simp [hr.ne']; ring⟩
    rw [heq]
    exact hA.preimage (by fun_prop : Continuous _).measurable
  have h1d : ∀ (a : ℝ) (S : Set ℝ), MeasurableSet S →
      volume ((fun y : ℝ => a + r * y) '' S) = ENNReal.ofReal r * volume S := by
    intro a S hS
    have hpre : (fun y : ℝ => a + r * y) '' S = (fun z : ℝ => (z - a) / r) ⁻¹' S := by
      ext z; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have : (a + r * y - a) / r = y := by field_simp [hr.ne']; ring
        rwa [this]
      · intro hz; exact ⟨(z - a) / r, hz, by field_simp [hr.ne']; ring⟩
    rw [hpre]
    have h1 : (fun z : ℝ => (z - a) / r) ⁻¹' S = (fun z : ℝ => z - a) ⁻¹' ((fun z : ℝ => r⁻¹ * z) ⁻¹' S) := by
      ext z; simp [div_eq_inv_mul]
    rw [h1, show (fun z : ℝ => z - a) = fun z => z + (-a) by ext; ring, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hr.ne')]
    simp [abs_of_pos hr]
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_img]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' (shiftScale p r '' A)) =
      ENNReal.ofReal r * volume (Prod.mk ((x - p.1) / r) ⁻¹' A) := by
    intro x
    have heq : Prod.mk x ⁻¹' (shiftScale p r '' A) =
        (fun y : ℝ => p.2 + r * y) '' (Prod.mk ((x - p.1) / r) ⁻¹' A) := by
      ext y; simp only [mem_preimage, mem_image, shiftScale, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        refine ⟨a.2, ?_, h2⟩
        have : a.1 = (x - p.1) / r := by field_simp [hr.ne']; linarith
        rwa [← this]
      · rintro ⟨y0, hy0, rfl⟩
        exact ⟨((x - p.1) / r, y0), hy0, by field_simp [hr.ne']; ring, rfl⟩
    rw [heq, h1d p.2 _ (hA.preimage measurable_prodMk_left)]
  simp_rw [hslice]
  rw [lintegral_const_mul _ (by
    have hm : Measurable (fun u : ℝ => volume (Prod.mk u ⁻¹' A)) :=
      measurable_measure_prodMk_left hA
    exact hm.comp (by fun_prop : Continuous fun x : ℝ => (x - p.1) / r).measurable)]
  have hcov : ∫⁻ x : ℝ, volume (Prod.mk ((x - p.1) / r) ⁻¹' A) ∂volume =
      ENNReal.ofReal r * ∫⁻ u : ℝ, volume (Prod.mk u ⁻¹' A) ∂volume := by
    have hmap : Measure.map (fun x : ℝ => (x - p.1) / r) volume = ENNReal.ofReal r • volume := by
      ext S hS
      rw [Measure.map_apply (by fun_prop : Continuous _).measurable hS, smul_apply, smul_eq_mul]
      have : (fun x : ℝ => (x - p.1) / r) ⁻¹' S = (fun x : ℝ => x - p.1) ⁻¹' ((fun z : ℝ => r⁻¹ * z) ⁻¹' S) := by
        ext x; simp [div_eq_inv_mul]
      rw [this, show (fun x : ℝ => x - p.1) = fun x => x + (-p.1) by ext; ring, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hr.ne')]
      simp [abs_of_pos hr]
    rw [← lintegral_map (measurable_measure_prodMk_left hA) (by fun_prop : Continuous _).measurable,
      hmap, lintegral_smul_measure, smul_eq_mul]
  rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← sq, ← Measure.prod_apply hA]

lemma measurableSet_leftHalfDisk : MeasurableSet leftHalfDisk := by
  have h1 : MeasurableSet {p : Point | p.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have h2 : MeasurableSet {p : Point | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
    measurableSet_le (by fun_prop : Continuous fun p : Point => p.1 ^ 2 + p.2 ^ 2).measurable measurable_const
  exact h1.inter h2

lemma volume_leftHalfDisk : volume leftHalfDisk = ENNReal.ofReal (Real.pi / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_leftHalfDisk]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' leftHalfDisk) =
      if x ∈ Ico (-1 : ℝ) 0 then ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2)) else 0 := by
    intro x
    split_ifs with hx
    · have heq : Prod.mk x ⁻¹' leftHalfDisk = Icc (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)) := by
        ext y; simp only [mem_preimage, leftHalfDisk, mem_ofPred_eq, mem_Icc, hx.2, true_and]
        have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        constructor
        · intro hy
          have : y ^ 2 ≤ 1 - x ^ 2 := by linarith
          exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this)
        · intro ⟨hlo, hhi⟩
          have habs : |y| ≤ Real.sqrt (1 - x ^ 2) := abs_le.mpr ⟨hlo, hhi⟩
          have hsq : y ^ 2 ≤ 1 - x ^ 2 := by
            calc y ^ 2 = |y| ^ 2 := (sq_abs _).symm
              _ ≤ (Real.sqrt (1 - x ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = 1 - x ^ 2 := Real.sq_sqrt h1
          linarith
      rw [heq, Real.volume_Icc]; congr 1; ring
    · have hempty : Prod.mk x ⁻¹' leftHalfDisk = ∅ := by
        ext y; simp only [mem_preimage, leftHalfDisk, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hsq⟩
        apply hx
        refine ⟨?_, hx0⟩
        nlinarith [sq_nonneg y]
      rw [hempty, measure_empty]
  have hind : (fun x : ℝ => volume (Prod.mk x ⁻¹' leftHalfDisk)) =
      (Ico (-1 : ℝ) 0).indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2))) := by
    ext x; rw [hslice x, Set.indicator_apply]
  rw [hind, lintegral_indicator measurableSet_Ico]
  have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt (1 - x ^ 2)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont.integrableOn_Icc (a := (-1 : ℝ)) (b := 0)).mono_set Ico_subset_Icc_self)
      (ae_of_all _ fun x => by positivity)]
  congr 1
  have hIco : ∫ x in Ico (-1 : ℝ) 0, (2 * Real.sqrt (1 - x ^ 2)) =
      ∫ x in (-1 : ℝ)..0, (2 * Real.sqrt (1 - x ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  rw [hIco, intervalIntegral.integral_const_mul]
  have heven : ∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun x : ℝ => Real.sqrt (1 - x ^ 2))
    simpa using this.symm
  have hsum : (∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2)) +
      (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2)).intervalIntegrable (μ := volume) (-1) 0)
        ((by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2)).intervalIntegrable (μ := volume) 0 1)]
    exact integral_sqrt_one_sub_sq
  linarith

def posPart (A : Set Point) : Set Point := {q ∈ A | 0 < q.2}

def negPart (A : Set Point) : Set Point := reflectY '' posPart A

lemma measurableSet_cellSet (c : CellSpec) : MeasurableSet (cellSet c) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_probeSet (c : CellSpec) : MeasurableSet (probeSet c) := by
  have h : MeasurableSet (⋃ st ∈ c.strips.toFinset, stripSet st) :=
    Finset.measurableSet_biUnion c.strips.toFinset fun _ _ => measurableSet_Ico.prod measurableSet_Ico
  simpa only [probeSet, List.mem_toFinset] using h

lemma measurableSet_posPart {A : Set Point} (hA : MeasurableSet A) : MeasurableSet (posPart A) :=
  hA.inter (measurableSet_lt measurable_const measurable_snd)

lemma measurableSet_negPart {A : Set Point} (hA : MeasurableSet A) : MeasurableSet (negPart A) := by
  have heq : negPart A = reflectY ⁻¹' posPart A := by
    ext q; simp only [negPart, mem_image, mem_preimage, reflectY]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro hq; exact ⟨(q.1, -q.2), hq, by simp⟩
  rw [heq]
  exact (measurableSet_posPart hA).preimage (by unfold reflectY; fun_prop : Continuous _).measurable

lemma volume_posPart_eq {A : Set Point} (hA : MeasurableSet A) (hnonneg : ∀ q ∈ A, 0 ≤ q.2) :
    volume (posPart A) = volume A := by
  have hdiff : A \ posPart A ⊆ {q : Point | q.2 = 0} := by
    intro q ⟨hq, hn⟩
    simp only [posPart, mem_ofPred_eq, hq, true_and, not_lt] at hn
    exact le_antisymm hn (hnonneg q hq)
  have hzero : volume {q : Point | q.2 = 0} = 0 := by
    have heq : {q : Point | q.2 = 0} = (univ : Set ℝ) ×ˢ {(0 : ℝ)} := by ext q; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hdz : volume (A \ posPart A) = 0 := measure_mono_null hdiff hzero
  have hunion : A = posPart A ∪ (A \ posPart A) := by
    ext q; simp only [mem_union, Set.mem_sdiff, posPart, mem_ofPred_eq]
    tauto
  conv_rhs => rw [hunion]
  rw [measure_union disjoint_sdiff_self_right
      (hA.diff (measurableSet_posPart hA)), hdz, add_zero]

lemma volume_negPart_eq {A : Set Point} (hA : MeasurableSet A) :
    volume (negPart A) = volume (posPart A) := by
  have heq : negPart A = reflectY ⁻¹' posPart A := by
    ext q; simp only [negPart, mem_image, mem_preimage, reflectY]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro hq; exact ⟨(q.1, -q.2), hq, by simp⟩
  rw [heq]
  have hmp : MeasurePreserving reflectY volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact hmp.measure_preimage (measurableSet_posPart hA).nullMeasurableSet

lemma probeSet_bounds {c : CellSpec} (hc : checkCell c = true) {q : Point} (hq : q ∈ probeSet c) :
    -1 ≤ q.1 ∧ q.1 < 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 := by
  have hcell_sub := cellSet_subset_quarterDisk hc
  simp only [checkCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hx01, hy01⟩, hx1D⟩, hy1D⟩, _⟩, _⟩, hst⟩, _⟩ := hc
  have hx_in : ((c.x0 : ℝ) / (D : ℝ), (c.y0 : ℝ) / (D : ℝ)) ∈ cellSet c := by
    simp only [cellSet, mem_prod, mem_Ico]
    exact ⟨⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast hx01) D_pos⟩,
           ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast hy01) D_pos⟩⟩
  have hx_bd := hcell_sub hx_in
  have hdist := probeSet_dist_le_one (by
    simp only [checkCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hx01, hy01⟩, hx1D⟩, hy1D⟩, ‹_›⟩, ‹_›⟩, hst⟩, ‹_›⟩) hx_in hq
  have hdx : |((c.x0 : ℝ) / (D : ℝ)) - q.1| ≤ 1 := by
    have : (((c.x0 : ℝ) / (D : ℝ)) - q.1) ^ 2 ≤ 1 := by
      rw [euclDist, Real.sqrt_le_iff] at hdist; nlinarith [sq_nonneg (((c.y0 : ℝ) / (D : ℝ)) - q.2)]
    rw [← sq_le_one_iff_abs_le_one]; exact this
  have hdy : |q.2 - ((c.y0 : ℝ) / (D : ℝ))| ≤ 1 := by
    have : (((c.y0 : ℝ) / (D : ℝ)) - q.2) ^ 2 ≤ 1 := by
      rw [euclDist, Real.sqrt_le_iff] at hdist; nlinarith [sq_nonneg (((c.x0 : ℝ) / (D : ℝ)) - q.1)]
    rw [← sq_le_one_iff_abs_le_one]; nlinarith
  have hq_info : q.1 < 0 ∧ 0 ≤ q.2 := by
    rw [probeSet, mem_iUnion₂] at hq
    obtain ⟨⟨m, lo, hi⟩, hmem, hy_in⟩ := hq
    have hcheck := hst (m, lo, hi) hmem
    simp only [checkStrip, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hm_lt : m < Ku := hcheck.1.1.1.1
    simp only [stripSet, mem_prod, mem_Ico] at hy_in
    have hu1_le : (-(D : ℝ) + ((m + 1) * du : ℕ)) ≤ 0 := by
      have hnat : (m + 1) * du ≤ D := by
        have hd_eq : Ku * du = D := rfl
        exact (Nat.mul_le_mul_right du (Nat.succ_le_of_lt hm_lt)).trans_eq hd_eq
      have : (((m + 1) * du : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
      linarith
    have hq1 : q.1 < 0 := lt_of_lt_of_le hy_in.1.2 (div_nonpos_of_nonpos_of_nonneg hu1_le D_pos.le)
    have hq2 : 0 ≤ q.2 := le_trans (by positivity) hy_in.2.1
    exact ⟨hq1, hq2⟩
  have hx1_le : (c.x0 : ℝ) / (D : ℝ) ≤ 1 := hx_bd.2.2 |> fun h => by nlinarith [hx_bd.1, sq_nonneg ((c.y0 : ℝ) / (D : ℝ))]
  have hy1_le : (c.y0 : ℝ) / (D : ℝ) ≤ 1 := hx_bd.2.2 |> fun h => by nlinarith [hx_bd.2.1, sq_nonneg ((c.x0 : ℝ) / (D : ℝ))]
  refine ⟨by linarith [(abs_le.mp hdx).2, hx_bd.1], hq_info.1, hq_info.2, by linarith [(abs_le.mp hdy).2]⟩

lemma cellSet_disjoint_of_pairDisjoint {c1 c2 : CellSpec} (hd : pairDisjoint c1 c2 = true) :
    Disjoint (cellSet c1) (cellSet c2) := by
  simp only [pairDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
  rw [disjoint_left]
  intro p h1 h2
  simp only [cellSet, mem_prod, mem_Ico] at h1 h2
  rcases hd with ((h | h) | h) | h
  · have : (c1.x1 : ℝ) / D ≤ (c2.x0 : ℝ) / D := div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le
    linarith [h1.1.2, h2.1.1]
  · have : (c2.x1 : ℝ) / D ≤ (c1.x0 : ℝ) / D := div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le
    linarith [h2.1.2, h1.1.1]
  · have : (c1.y1 : ℝ) / D ≤ (c2.y0 : ℝ) / D := div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le
    linarith [h1.2.2, h2.2.1]
  · have : (c2.y1 : ℝ) / D ≤ (c1.y0 : ℝ) / D := div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le
    linarith [h2.2.2, h1.2.1]

private lemma prob_avoid_hit1 (m : ℕ) {F A : Set Point}
    (hF : MeasurableSet F) (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin m => unitSquareMeasure)
      {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ (∃ j, Y j ∈ A)} =
    ENNReal.ofReal ((1 - (unitSquareMeasure F).toReal) ^ m - (1 - (unitSquareMeasure (F ∪ A)).toReal) ^ m) := by
  let P := Measure.pi fun _ : Fin m => unitSquareMeasure
  have hmiss : ∀ (S : Set Point), MeasurableSet S →
      P {Y : Fin m → Point | ∀ j, Y j ∉ S} =
        ENNReal.ofReal ((1 - (unitSquareMeasure S).toReal) ^ m) := by
    intro S hS
    have heq : {Y : Fin m → Point | ∀ j, Y j ∉ S} = Set.pi univ (fun _ : Fin m => Sᶜ) := by
      ext Y; simp
    rw [heq, Measure.pi_pi]
    have hc : unitSquareMeasure Sᶜ = ENNReal.ofReal (1 - (unitSquareMeasure S).toReal) := by
      rw [measure_compl hS (measure_ne_top _ _), measure_univ]
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp [hc, ENNReal.ofReal_pow (sub_nonneg.mpr (unitSquareMeasure_toReal_le_one S))]
  have hmS : ∀ (S : Set Point), MeasurableSet S → MeasurableSet {Y : Fin m → Point | ∀ j, Y j ∉ S} :=
    fun S hS => by
      have : {Y : Fin m → Point | ∀ j, Y j ∉ S} = ⋂ j : Fin m, (fun Y : Fin m → Point => Y j) ⁻¹' Sᶜ := by
        ext Y; simp
      rw [this]; exact MeasurableSet.iInter fun j => hS.compl.preimage (measurable_pi_apply j)
  have hE : {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ (∃ j, Y j ∈ A)} =
      {Y | ∀ j, Y j ∉ F} \ {Y | ∀ j, Y j ∉ F ∪ A} := by
    ext Y; simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨h1, j, hj⟩; exact ⟨h1, fun h => h j (Or.inr hj)⟩
    · rintro ⟨h1, h2⟩; push Not at h2; obtain ⟨j, hj⟩ := h2; exact ⟨h1, j, hj.resolve_left (h1 j)⟩
  have hsub : {Y : Fin m → Point | ∀ j, Y j ∉ F ∪ A} ⊆ {Y | ∀ j, Y j ∉ F} :=
    fun Y h j hj => h j (Or.inl hj)
  rw [hE, measure_sdiff hsub (hmS _ (hF.union hA)).nullMeasurableSet (measure_ne_top _ _),
    hmiss F hF, hmiss (F ∪ A) (hF.union hA),
    ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr (unitSquareMeasure_toReal_le_one _)) _)]

private noncomputable def exactW1 (t : ℝ) : List CellSpec → ℝ → ℝ
  | [], accS => Real.exp (-t * accS)
  | c :: rest, accS =>
    let ca := (c.ca : ℝ) / (D2 : ℝ)
    let pa := (volume (posPart (probeSet c))).toReal
    Real.exp (-t * accS) * (1 - Real.exp (-t * ca)) * Real.exp (-t * pa) +
      exactW1 t rest (accS + ca)

private lemma exactW1_le_w1Raw {t : ℝ} (ht : 0 ≤ t) :
    ∀ (cs : List CellSpec), (∀ c ∈ cs, checkCell c = true) → ∀ (accS : ℝ),
      exactW1 t cs accS ≤ w1Raw t cs accS := by
  intro cs
  induction cs with
  | nil => intro _ _; exact le_rfl
  | cons c rest ih =>
    intro hvalid accS
    simp only [exactW1, w1Raw]
    have hc : checkCell c = true := hvalid c (List.mem_cons_self ..)
    have hpa : (c.pa : ℝ) / (D2 : ℝ) ≤ (volume (posPart (probeSet c))).toReal := by
      have hnn : ∀ q ∈ probeSet c, 0 ≤ q.2 := fun q hq => (probeSet_bounds hc hq).2.2.1
      rw [volume_posPart_eq (measurableSet_probeSet c) hnn]
      exact volume_probeSet_ge hc
    have hca_nn : 0 ≤ (c.ca : ℝ) / (D2 : ℝ) := by positivity
    have h1 : Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ t * ((c.ca : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    have hpa_exp : Real.exp (-t * (volume (posPart (probeSet c))).toReal) ≤
        Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hterm := mul_le_mul_of_nonneg_left hpa_exp
      (mul_nonneg (Real.exp_pos (-t * accS)).le (sub_nonneg.mpr h1))
    exact add_le_add hterm (ih (fun d hd => hvalid d (List.mem_cons_of_mem _ hd)) _)

private noncomputable def finW1Term (m : ℕ) (r2 : ℝ) (base : ℝ) : List CellSpec → ℝ → ℝ
  | [], accS => (1 - r2 * (base + accS)) ^ m
  | c :: rest, accS =>
    let ca := (c.ca : ℝ) / (D2 : ℝ)
    let pa := (volume (posPart (probeSet c))).toReal
    ((1 - r2 * (base + accS + pa)) ^ m - (1 - r2 * (base + accS + ca + pa)) ^ m) +
      finW1Term m r2 base rest (accS + ca)

private lemma tendsto_finW1Term (u base : ℝ) (cs : List CellSpec) (accS : ℝ) :
    Tendsto (fun n : ℕ => finW1Term (n - 1) (u ^ 2 / (n : ℝ)) base cs accS) atTop
      (𝓝 (Real.exp (-(u ^ 2) * base) * exactW1 (u ^ 2) cs accS)) := by
  have hpow : ∀ c : ℝ, Tendsto (fun n : ℕ => (1 - c / (n : ℝ)) ^ (n - 1)) atTop (𝓝 (Real.exp (-c))) := by
    intro c
    have h0 : Tendsto (fun n : ℕ => (1 + (-c) / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) :=
      Real.tendsto_one_add_div_pow_exp (-c)
    have h1 : Tendsto (fun n : ℕ => (1 - c / (n : ℝ)) ^ (n - 1) * (1 - c / (n : ℝ))) atTop (𝓝 (Real.exp (-c))) := by
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpow_eq : (1 + (-c) / (n : ℝ)) ^ n = (1 - c / (n : ℝ)) ^ ((n - 1) + 1) := by
        rw [Nat.sub_add_cancel hn]; congr 1; ring
      rw [hpow_eq, pow_succ]
    have hden : Tendsto (fun n : ℕ => 1 - c / (n : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub this
    have hq := h1.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hden.eventually (IsOpen.mem_nhds isOpen_ne one_ne_zero)] with n hne
    simp only [Pi.div_apply]; field_simp [hne]
  induction cs generalizing accS with
  | nil =>
    simp only [finW1Term, exactW1]
    have h := hpow (u ^ 2 * (base + accS))
    have he : Real.exp (-(u ^ 2 * (base + accS))) = Real.exp (-(u ^ 2) * base) * Real.exp (-(u ^ 2) * accS) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he] at h
    exact h.congr fun n => by congr 2; ring
  | cons c rest ih =>
    simp only [finW1Term, exactW1]
    set ca := (c.ca : ℝ) / (D2 : ℝ)
    set pa := (volume (posPart (probeSet c))).toReal
    have ht1 := hpow (u ^ 2 * (base + accS + pa))
    have ht2 := hpow (u ^ 2 * (base + accS + ca + pa))
    have hdiff := ht1.sub ht2
    have hsub := ih (accS + ca)
    have hlim_eq :
        (Real.exp (-(u ^ 2 * (base + accS + pa))) - Real.exp (-(u ^ 2 * (base + accS + ca + pa)))) +
        Real.exp (-(u ^ 2) * base) * exactW1 (u ^ 2) rest (accS + ca) =
        Real.exp (-(u ^ 2) * base) *
          (Real.exp (-(u ^ 2) * accS) * (1 - Real.exp (-(u ^ 2) * ca)) * Real.exp (-(u ^ 2) * pa) +
            exactW1 (u ^ 2) rest (accS + ca)) := by
      have he1 : Real.exp (-(u ^ 2 * (base + accS + pa))) =
          Real.exp (-(u ^ 2) * base) * Real.exp (-(u ^ 2) * accS) * Real.exp (-(u ^ 2) * pa) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(u ^ 2 * (base + accS + ca + pa))) =
          Real.exp (-(u ^ 2) * base) * Real.exp (-(u ^ 2) * accS) *
            Real.exp (-(u ^ 2) * ca) * Real.exp (-(u ^ 2) * pa) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he1, he2]; ring
    rw [← hlim_eq]
    refine (hdiff.congr fun n => ?_).add hsub
    congr 2 <;> ring

private noncomputable def finW1PairGo (m : ℕ) (r2 : ℝ) (cs : List CellSpec) : List CellSpec → ℝ → ℝ
  | [], accS => finW1Term m r2 (Real.pi / 2 + accS) cs 0
  | c :: rest, accS =>
    let ca := (c.ca : ℝ) / (D2 : ℝ)
    let pa := (volume (posPart (probeSet c))).toReal
    (finW1Term m r2 (Real.pi / 2 + accS + pa) cs 0 -
     finW1Term m r2 (Real.pi / 2 + accS + ca + pa) cs 0) +
    finW1PairGo m r2 cs rest (accS + ca)

private noncomputable def finW1Pair (m : ℕ) (r2 : ℝ) (cs : List CellSpec) : ℝ :=
  finW1PairGo m r2 cs cs 0

private lemma tendsto_finW1Pair (u : ℝ) (cs : List CellSpec) :
    Tendsto (fun n : ℕ => finW1Pair (n - 1) (u ^ 2 / (n : ℝ)) cs) atTop
      (𝓝 (Real.exp (-Real.pi * u ^ 2 / 2) * (exactW1 (u ^ 2) cs 0) ^ 2)) := by
  have hgo : ∀ (ls : List CellSpec) (accS : ℝ),
      Tendsto (fun n : ℕ => finW1PairGo (n - 1) (u ^ 2 / (n : ℝ)) cs ls accS) atTop
        (𝓝 (Real.exp (-Real.pi * u ^ 2 / 2) * exactW1 (u ^ 2) ls accS * exactW1 (u ^ 2) cs 0)) := by
    intro ls
    induction ls with
    | nil =>
      intro accS
      simp only [finW1PairGo, exactW1]
      have h := tendsto_finW1Term u (Real.pi / 2 + accS) cs 0
      have he : Real.exp (-(u ^ 2) * (Real.pi / 2 + accS)) =
          Real.exp (-Real.pi * u ^ 2 / 2) * Real.exp (-(u ^ 2) * accS) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he] at h; exact h
    | cons c rest ih =>
      intro accS
      simp only [finW1PairGo, exactW1]
      set ca := (c.ca : ℝ) / (D2 : ℝ)
      set pa := (volume (posPart (probeSet c))).toReal
      have h1 := tendsto_finW1Term u (Real.pi / 2 + accS + pa) cs 0
      have h2 := tendsto_finW1Term u (Real.pi / 2 + accS + ca + pa) cs 0
      have hsub := ih (accS + ca)
      have heq :
          (Real.exp (-(u ^ 2) * (Real.pi / 2 + accS + pa)) * exactW1 (u ^ 2) cs 0 -
           Real.exp (-(u ^ 2) * (Real.pi / 2 + accS + ca + pa)) * exactW1 (u ^ 2) cs 0) +
          Real.exp (-Real.pi * u ^ 2 / 2) * exactW1 (u ^ 2) rest (accS + ca) * exactW1 (u ^ 2) cs 0 =
          Real.exp (-Real.pi * u ^ 2 / 2) *
            (Real.exp (-(u ^ 2) * accS) * (1 - Real.exp (-(u ^ 2) * ca)) * Real.exp (-(u ^ 2) * pa) +
              exactW1 (u ^ 2) rest (accS + ca)) * exactW1 (u ^ 2) cs 0 := by
        have he1 : Real.exp (-(u ^ 2) * (Real.pi / 2 + accS + pa)) =
            Real.exp (-Real.pi * u ^ 2 / 2) * Real.exp (-(u ^ 2) * accS) * Real.exp (-(u ^ 2) * pa) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-(u ^ 2) * (Real.pi / 2 + accS + ca + pa)) =
            Real.exp (-Real.pi * u ^ 2 / 2) * Real.exp (-(u ^ 2) * accS) *
              Real.exp (-(u ^ 2) * ca) * Real.exp (-(u ^ 2) * pa) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [he1, he2]; ring
      rw [← heq]
      exact (h1.sub h2).add hsub
  have h := hgo cs 0
  rw [show Real.exp (-Real.pi * u ^ 2 / 2) * exactW1 (u ^ 2) cs 0 * exactW1 (u ^ 2) cs 0 =
      Real.exp (-Real.pi * u ^ 2 / 2) * (exactW1 (u ^ 2) cs 0) ^ 2 by ring] at h
  exact h

private def oneMoveFail {m : ℕ} (T : Set Point → Set Point) (Y : Fin m → Point) : List CellSpec → Prop
  | [] => True
  | c :: rest =>
    ((∃ j : Fin m, Y j ∈ T (cellSet c)) ∧ (∀ j : Fin m, Y j ∉ T (probeSet c))) ∨
    ((∀ j : Fin m, Y j ∉ T (cellSet c)) ∧ oneMoveFail T Y rest)

private noncomputable def cellAreaSum : List CellSpec → ℝ
  | [] => 0
  | c :: rest => (c.ca : ℝ) / (D2 : ℝ) + cellAreaSum rest

private noncomputable def cellUnion (T : Set Point → Set Point) : List CellSpec → Set Point
  | [] => ∅
  | c :: rest => T (cellSet c) ∪ cellUnion T rest

private lemma measurableSet_cellUnion {T : Set Point → Set Point}
    (hT : ∀ c : CellSpec, MeasurableSet (T (cellSet c))) :
    ∀ ls : List CellSpec, MeasurableSet (cellUnion T ls)
  | [] => MeasurableSet.empty
  | c :: rest => (hT c).union (measurableSet_cellUnion hT rest)


private lemma measurableSet_oneMoveFail {m : ℕ} (T : Set Point → Set Point)
    (hTc : ∀ c : CellSpec, MeasurableSet (T (cellSet c)))
    (hTp : ∀ c : CellSpec, MeasurableSet (T (probeSet c))) :
    ∀ ls : List CellSpec, MeasurableSet {Y : Fin m → Point | oneMoveFail T Y ls}
  | [] => by simp [oneMoveFail]
  | a :: r => by
    have h1 : MeasurableSet {Y : Fin m → Point | ∃ j : Fin m, Y j ∈ T (cellSet a)} := by
      have : {Y : Fin m → Point | ∃ j : Fin m, Y j ∈ T (cellSet a)} =
          ⋃ j : Fin m, (fun Y : Fin m → Point => Y j) ⁻¹' T (cellSet a) := by ext; simp
      rw [this]; exact MeasurableSet.iUnion fun j => (hTc a).preimage (measurable_pi_apply j)
    have h2 : MeasurableSet {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ T (probeSet a)} := by
      have : {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ T (probeSet a)} =
          ⋂ j : Fin m, (fun Y : Fin m → Point => Y j) ⁻¹' (T (probeSet a))ᶜ := by ext; simp
      rw [this]; exact MeasurableSet.iInter fun j => (hTp a).compl.preimage (measurable_pi_apply j)
    have h3 : MeasurableSet {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ T (cellSet a)} := by
      have : {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ T (cellSet a)} =
          ⋂ j : Fin m, (fun Y : Fin m → Point => Y j) ⁻¹' (T (cellSet a))ᶜ := by ext; simp
      rw [this]; exact MeasurableSet.iInter fun j => (hTc a).compl.preimage (measurable_pi_apply j)
    exact (h1.inter h2).union (h3.inter (measurableSet_oneMoveFail T hTc hTp r))

private lemma measurableSet_avoid {m : ℕ} {S : Set Point} (hS : MeasurableSet S) :
    MeasurableSet {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ S} := by
  have : {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ S} =
      ⋂ j : Fin m, (fun Y : Fin m → Point => Y j) ⁻¹' Sᶜ := by ext; simp
  rw [this]; exact MeasurableSet.iInter fun j => hS.compl.preimage (measurable_pi_apply j)

private lemma prob_avoid_oneMoveFail (m : ℕ) (r : ℝ) (_hr : 0 < r) (base : ℝ)
    (T : Set Point → Set Point) (ls : List CellSpec)
    (F : Set Point) (hF : MeasurableSet F)
    (hF_area : (unitSquareMeasure F).toReal = r ^ 2 * base)
    (hT_meas_c : ∀ c : CellSpec, MeasurableSet (T (cellSet c)))
    (hT_meas_p : ∀ c : CellSpec, MeasurableSet (T (probeSet c)))
    (hT_vol_c : ∀ c ∈ ls, (unitSquareMeasure (T (cellSet c))).toReal = r ^ 2 * ((c.ca : ℝ) / (D2 : ℝ)))
    (hT_vol_p : ∀ c ∈ ls, (unitSquareMeasure (T (probeSet c))).toReal = r ^ 2 * (volume (posPart (probeSet c))).toReal)
    (hdisj_Fc : ∀ c ∈ ls, Disjoint F (T (cellSet c)))
    (hdisj_Fp : ∀ c ∈ ls, Disjoint F (T (probeSet c)))
    (hdisj_cp : ∀ c1 ∈ ls, ∀ c2 ∈ ls, Disjoint (T (cellSet c1)) (T (probeSet c2)))
    (hdisj_cc : ls.Pairwise (fun c1 c2 => Disjoint (T (cellSet c1)) (T (cellSet c2)))) :
    ((Measure.pi fun _ : Fin m => unitSquareMeasure)
      {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T Y ls}).toReal =
    finW1Term m (r ^ 2) base ls 0 := by
  suffices ∀ (ls : List CellSpec) (F : Set Point) (accS : ℝ),
      MeasurableSet F →
      (unitSquareMeasure F).toReal = r ^ 2 * (base + accS) →
      (∀ c ∈ ls, (unitSquareMeasure (T (cellSet c))).toReal = r ^ 2 * ((c.ca : ℝ) / (D2 : ℝ))) →
      (∀ c ∈ ls, (unitSquareMeasure (T (probeSet c))).toReal = r ^ 2 * (volume (posPart (probeSet c))).toReal) →
      (∀ c ∈ ls, Disjoint F (T (cellSet c))) →
      (∀ c ∈ ls, Disjoint F (T (probeSet c))) →
      (∀ c1 ∈ ls, ∀ c2 ∈ ls, Disjoint (T (cellSet c1)) (T (probeSet c2))) →
      ls.Pairwise (fun c1 c2 => Disjoint (T (cellSet c1)) (T (cellSet c2))) →
      ((Measure.pi fun _ : Fin m => unitSquareMeasure)
        {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T Y ls}).toReal =
      finW1Term m (r ^ 2) base ls accS from
    this ls F 0 hF (by simpa using hF_area) hT_vol_c hT_vol_p hdisj_Fc hdisj_Fp hdisj_cp hdisj_cc
  intro ls
  induction ls with
  | nil =>
    intro F accS hF hFa _ _ _ _ _ _
    simp only [oneMoveFail, and_true, finW1Term]
    have heq : {Y : Fin m → Point | ∀ j, Y j ∉ F} = Set.pi univ (fun _ : Fin m => Fᶜ) := by
      ext Y; simp
    rw [heq, Measure.pi_pi]
    have hc : unitSquareMeasure Fᶜ = ENNReal.ofReal (1 - (unitSquareMeasure F).toReal) := by
      rw [measure_compl hF (measure_ne_top _ _), measure_univ,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hnn : 0 ≤ 1 - (unitSquareMeasure F).toReal := sub_nonneg.mpr (unitSquareMeasure_toReal_le_one F)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, ← ENNReal.ofReal_pow hnn,
      ENNReal.toReal_ofReal (pow_nonneg hnn _), hFa]
  | cons c rest ih =>
    intro F accS hF hFa hvc hvp hFc hFp hcp hcc
    let P := Measure.pi fun _ : Fin m => unitSquareMeasure
    let E1 : Set (Fin m → Point) := {Y | (∀ j, Y j ∉ F ∪ T (probeSet c)) ∧ (∃ j, Y j ∈ T (cellSet c))}
    let E2 : Set (Fin m → Point) := {Y | (∀ j, Y j ∉ F ∪ T (cellSet c)) ∧ oneMoveFail T Y rest}
    have hsplit : {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T Y (c :: rest)} = E1 ∪ E2 := by
      ext Y; simp only [E1, E2, oneMoveFail, mem_ofPred_eq, mem_union, not_or]
      constructor
      · rintro ⟨h1, ⟨⟨j, hj⟩, hnp⟩ | ⟨hnc, hr2⟩⟩
        · exact Or.inl ⟨fun j' => ⟨h1 j', hnp j'⟩, j, hj⟩
        · exact Or.inr ⟨fun j' => ⟨h1 j', hnc j'⟩, hr2⟩
      · rintro (⟨h1, j, hj⟩ | ⟨h1, hr2⟩)
        · exact ⟨fun j' => (h1 j').1, Or.inl ⟨⟨j, hj⟩, fun j' => (h1 j').2⟩⟩
        · exact ⟨fun j' => (h1 j').1, Or.inr ⟨fun j' => (h1 j').2, hr2⟩⟩
    have hdisjE : Disjoint E1 E2 :=
      Set.disjoint_left.mpr fun Y ⟨_, j, hj⟩ ⟨h2, _⟩ => (h2 j) (Or.inr hj)
    have hmeasE2 : MeasurableSet E2 :=
      (measurableSet_avoid (hF.union (hT_meas_c c))).inter
        (measurableSet_oneMoveFail T hT_meas_c hT_meas_p rest)
    have hFP_area : (unitSquareMeasure (F ∪ T (probeSet c))).toReal =
        r ^ 2 * (base + accS + (volume (posPart (probeSet c))).toReal) := by
      rw [measure_union (hFp c (List.mem_cons_self ..)) (hT_meas_p c),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hFa, hvp c (List.mem_cons_self ..)]; ring
    have hFPC_area : (unitSquareMeasure ((F ∪ T (probeSet c)) ∪ T (cellSet c))).toReal =
        r ^ 2 * (base + accS + (c.ca : ℝ) / (D2 : ℝ) + (volume (posPart (probeSet c))).toReal) := by
      have hd : Disjoint (F ∪ T (probeSet c)) (T (cellSet c)) :=
        Disjoint.union_left (hFc c (List.mem_cons_self ..))
          (hcp c (List.mem_cons_self ..) c (List.mem_cons_self ..)).symm
      rw [measure_union hd (hT_meas_c c),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hFP_area, hvc c (List.mem_cons_self ..)]; ring
    have hP1 : (P E1).toReal =
        (1 - r ^ 2 * (base + accS + (volume (posPart (probeSet c))).toReal)) ^ m -
        (1 - r ^ 2 * (base + accS + (c.ca : ℝ) / (D2 : ℝ) + (volume (posPart (probeSet c))).toReal)) ^ m := by
      have hp1 := prob_avoid_hit1 m (hF.union (hT_meas_p c)) (hT_meas_c c)
      have hle : (unitSquareMeasure (F ∪ T (probeSet c))).toReal ≤
          (unitSquareMeasure ((F ∪ T (probeSet c)) ∪ T (cellSet c))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
          (measure_mono subset_union_left)
      have hle1 : (unitSquareMeasure ((F ∪ T (probeSet c)) ∪ T (cellSet c))).toReal ≤ 1 :=
        unitSquareMeasure_toReal_le_one _
      have hnn : 0 ≤ (1 - (unitSquareMeasure (F ∪ T (probeSet c))).toReal) ^ m -
          (1 - (unitSquareMeasure ((F ∪ T (probeSet c)) ∪ T (cellSet c))).toReal) ^ m :=
        sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) m)
      rw [hp1, ENNReal.toReal_ofReal hnn, hFP_area, hFPC_area]
    have hFC_area : (unitSquareMeasure (F ∪ T (cellSet c))).toReal =
        r ^ 2 * (base + (accS + (c.ca : ℝ) / (D2 : ℝ))) := by
      rw [measure_union (hFc c (List.mem_cons_self ..)) (hT_meas_c c),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hFa, hvc c (List.mem_cons_self ..)]; ring
    have hP2 : (P E2).toReal = finW1Term m (r ^ 2) base rest (accS + (c.ca : ℝ) / (D2 : ℝ)) :=
      ih (F ∪ T (cellSet c)) (accS + (c.ca : ℝ) / (D2 : ℝ))
        (hF.union (hT_meas_c c)) hFC_area
        (fun d hd => hvc d (List.mem_cons_of_mem _ hd))
        (fun d hd => hvp d (List.mem_cons_of_mem _ hd))
        (fun d hd => Disjoint.union_left (hFc d (List.mem_cons_of_mem _ hd))
          ((List.pairwise_cons.mp hcc).1 d hd))
        (fun d hd => Disjoint.union_left (hFp d (List.mem_cons_of_mem _ hd))
          (hcp c (List.mem_cons_self ..) d (List.mem_cons_of_mem _ hd)))
        (fun c1 h1 c2 h2 => hcp c1 (List.mem_cons_of_mem _ h1) c2 (List.mem_cons_of_mem _ h2))
        (List.pairwise_cons.mp hcc).2
    rw [hsplit, measure_union hdisjE hmeasE2,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hP1, hP2]
    rfl

private lemma prob_avoid_oneMovePair (m : ℕ) (r : ℝ) (hr : 0 < r)
    (T1 T2 : Set Point → Set Point) (cs : List CellSpec)
    (F : Set Point) (hF : MeasurableSet F)
    (hF_area : (unitSquareMeasure F).toReal = r ^ 2 * (Real.pi / 2))
    (hT1_mc : ∀ c : CellSpec, MeasurableSet (T1 (cellSet c)))
    (hT1_mp : ∀ c : CellSpec, MeasurableSet (T1 (probeSet c)))
    (hT2_mc : ∀ c : CellSpec, MeasurableSet (T2 (cellSet c)))
    (hT2_mp : ∀ c : CellSpec, MeasurableSet (T2 (probeSet c)))
    (hT1_vc : ∀ c ∈ cs, (unitSquareMeasure (T1 (cellSet c))).toReal = r ^ 2 * ((c.ca : ℝ) / (D2 : ℝ)))
    (hT1_vp : ∀ c ∈ cs, (unitSquareMeasure (T1 (probeSet c))).toReal = r ^ 2 * (volume (posPart (probeSet c))).toReal)
    (hT2_vc : ∀ c ∈ cs, (unitSquareMeasure (T2 (cellSet c))).toReal = r ^ 2 * ((c.ca : ℝ) / (D2 : ℝ)))
    (hT2_vp : ∀ c ∈ cs, (unitSquareMeasure (T2 (probeSet c))).toReal = r ^ 2 * (volume (posPart (probeSet c))).toReal)
    (hFc1 : ∀ c ∈ cs, Disjoint F (T1 (cellSet c)))
    (hFp1 : ∀ c ∈ cs, Disjoint F (T1 (probeSet c)))
    (hFc2 : ∀ c ∈ cs, Disjoint F (T2 (cellSet c)))
    (hFp2 : ∀ c ∈ cs, Disjoint F (T2 (probeSet c)))
    (hcp1 : ∀ c1 ∈ cs, ∀ c2 ∈ cs, Disjoint (T1 (cellSet c1)) (T1 (probeSet c2)))
    (hcp2 : ∀ c1 ∈ cs, ∀ c2 ∈ cs, Disjoint (T2 (cellSet c1)) (T2 (probeSet c2)))
    (hcc1 : cs.Pairwise (fun c1 c2 => Disjoint (T1 (cellSet c1)) (T1 (cellSet c2))))
    (hcc2 : cs.Pairwise (fun c1 c2 => Disjoint (T2 (cellSet c1)) (T2 (cellSet c2))))
    (hc1c2 : ∀ c1 ∈ cs, ∀ c2 ∈ cs, Disjoint (T1 (cellSet c1)) (T2 (cellSet c2)))
    (hc1p2 : ∀ c1 ∈ cs, ∀ c2 ∈ cs, Disjoint (T1 (cellSet c1)) (T2 (probeSet c2)))
    (hp1c2 : ∀ c1 ∈ cs, ∀ c2 ∈ cs, Disjoint (T1 (probeSet c1)) (T2 (cellSet c2)))
    (hp1p2 : ∀ c1 ∈ cs, ∀ c2 ∈ cs, Disjoint (T1 (probeSet c1)) (T2 (probeSet c2))) :
    ((Measure.pi fun _ : Fin m => unitSquareMeasure)
      {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T1 Y cs ∧ oneMoveFail T2 Y cs}).toReal =
    finW1PairGo m (r ^ 2) cs cs 0 := by
  suffices ∀ (ls : List CellSpec) (F : Set Point) (accS : ℝ),
      MeasurableSet F →
      (unitSquareMeasure F).toReal = r ^ 2 * (Real.pi / 2 + accS) →
      (∀ c ∈ ls, (unitSquareMeasure (T1 (cellSet c))).toReal = r ^ 2 * ((c.ca : ℝ) / (D2 : ℝ))) →
      (∀ c ∈ ls, (unitSquareMeasure (T1 (probeSet c))).toReal = r ^ 2 * (volume (posPart (probeSet c))).toReal) →
      (∀ c ∈ ls, Disjoint F (T1 (cellSet c))) →
      (∀ c ∈ ls, Disjoint F (T1 (probeSet c))) →
      (∀ c ∈ cs, Disjoint F (T2 (cellSet c))) →
      (∀ c ∈ cs, Disjoint F (T2 (probeSet c))) →
      (∀ c1 ∈ ls, ∀ c2 ∈ ls, Disjoint (T1 (cellSet c1)) (T1 (probeSet c2))) →
      ls.Pairwise (fun c1 c2 => Disjoint (T1 (cellSet c1)) (T1 (cellSet c2))) →
      (∀ c1 ∈ ls, ∀ c2 ∈ cs, Disjoint (T1 (cellSet c1)) (T2 (cellSet c2))) →
      (∀ c1 ∈ ls, ∀ c2 ∈ cs, Disjoint (T1 (cellSet c1)) (T2 (probeSet c2))) →
      (∀ c1 ∈ ls, ∀ c2 ∈ cs, Disjoint (T1 (probeSet c1)) (T2 (cellSet c2))) →
      (∀ c1 ∈ ls, ∀ c2 ∈ cs, Disjoint (T1 (probeSet c1)) (T2 (probeSet c2))) →
      ((Measure.pi fun _ : Fin m => unitSquareMeasure)
        {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T1 Y ls ∧ oneMoveFail T2 Y cs}).toReal =
      finW1PairGo m (r ^ 2) cs ls accS by
    exact this cs F 0 hF (by rw [hF_area, add_zero]) hT1_vc hT1_vp hFc1 hFp1 hFc2 hFp2 hcp1 hcc1 hc1c2 hc1p2 hp1c2 hp1p2
  intro ls
  induction ls with
  | nil =>
    intro F accS hF hFa _ _ _ _ hFc2' hFp2' _ _ _ _ _ _
    simp only [oneMoveFail, true_and, finW1PairGo]
    exact prob_avoid_oneMoveFail m r hr (Real.pi / 2 + accS) T2 cs F hF hFa
      hT2_mc hT2_mp hT2_vc hT2_vp hFc2' hFp2' hcp2 hcc2
  | cons c rest ih =>
    intro F accS hF hFa hvc1 hvp1 hFc1' hFp1' hFc2' hFp2' hcp1' hcc1' hc1c2' hc1p2' hp1c2' hp1p2'
    let P := Measure.pi fun _ : Fin m => unitSquareMeasure
    let E1 : Set (Fin m → Point) :=
      {Y | (∀ j, Y j ∉ F ∪ T1 (probeSet c)) ∧ (∃ j, Y j ∈ T1 (cellSet c)) ∧ oneMoveFail T2 Y cs}
    let E2 : Set (Fin m → Point) :=
      {Y | (∀ j, Y j ∉ F ∪ T1 (cellSet c)) ∧ oneMoveFail T1 Y rest ∧ oneMoveFail T2 Y cs}
    have hsplit : {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T1 Y (c :: rest) ∧ oneMoveFail T2 Y cs} =
        E1 ∪ E2 := by
      ext Y; simp only [E1, E2, oneMoveFail, mem_ofPred_eq, mem_union, not_or]
      constructor
      · rintro ⟨h1, ⟨⟨j, hj⟩, hnp⟩ | ⟨hnc, hr1⟩, hr2⟩
        · exact Or.inl ⟨fun j' => ⟨h1 j', hnp j'⟩, ⟨j, hj⟩, hr2⟩
        · exact Or.inr ⟨fun j' => ⟨h1 j', hnc j'⟩, hr1, hr2⟩
      · rintro (⟨h1, ⟨j, hj⟩, hr2⟩ | ⟨h1, hr1, hr2⟩)
        · exact ⟨fun j' => (h1 j').1, Or.inl ⟨⟨j, hj⟩, fun j' => (h1 j').2⟩, hr2⟩
        · exact ⟨fun j' => (h1 j').1, Or.inr ⟨fun j' => (h1 j').2, hr1⟩, hr2⟩
    have hdisjE : Disjoint E1 E2 :=
      Set.disjoint_left.mpr fun Y ⟨_, ⟨j, hj⟩, _⟩ ⟨h2, _, _⟩ => (h2 j) (Or.inr hj)
    have hmeasE2 : MeasurableSet E2 :=
      (measurableSet_avoid (hF.union (hT1_mc c))).inter
        ((measurableSet_oneMoveFail T1 hT1_mc hT1_mp rest).inter
          (measurableSet_oneMoveFail T2 hT2_mc hT2_mp cs))
    have hFP_area : (unitSquareMeasure (F ∪ T1 (probeSet c))).toReal =
        r ^ 2 * (Real.pi / 2 + accS + (volume (posPart (probeSet c))).toReal) := by
      rw [measure_union (hFp1' c (List.mem_cons_self ..)) (hT1_mp c),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hFa, hvp1 c (List.mem_cons_self ..)]; ring
    have hFPC_area : (unitSquareMeasure ((F ∪ T1 (probeSet c)) ∪ T1 (cellSet c))).toReal =
        r ^ 2 * (Real.pi / 2 + accS + (c.ca : ℝ) / (D2 : ℝ) + (volume (posPart (probeSet c))).toReal) := by
      have hd : Disjoint (F ∪ T1 (probeSet c)) (T1 (cellSet c)) :=
        Disjoint.union_left (hFc1' c (List.mem_cons_self ..))
          (hcp1' c (List.mem_cons_self ..) c (List.mem_cons_self ..)).symm
      rw [measure_union hd (hT1_mc c),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hFP_area, hvc1 c (List.mem_cons_self ..)]; ring
    have hP1 : (P E1).toReal =
        finW1Term m (r ^ 2) (Real.pi / 2 + accS + (volume (posPart (probeSet c))).toReal) cs 0 -
        finW1Term m (r ^ 2) (Real.pi / 2 + accS + (c.ca : ℝ) / (D2 : ℝ) + (volume (posPart (probeSet c))).toReal) cs 0 := by
      let A : Set (Fin m → Point) := {Y | (∀ j, Y j ∉ F ∪ T1 (probeSet c)) ∧ oneMoveFail T2 Y cs}
      let B : Set (Fin m → Point) := {Y | (∀ j, Y j ∉ (F ∪ T1 (probeSet c)) ∪ T1 (cellSet c)) ∧ oneMoveFail T2 Y cs}
      have hE1_eq : E1 = A \ B := by
        ext Y; simp only [E1, A, B, mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro ⟨h1, ⟨j, hj⟩, h2⟩
          exact ⟨⟨h1, h2⟩, fun ⟨hb, _⟩ => hb j (Or.inr hj)⟩
        · rintro ⟨⟨h1, h2⟩, hb⟩
          have hnot : ¬ ∀ j, Y j ∉ (F ∪ T1 (probeSet c)) ∪ T1 (cellSet c) := fun h => hb ⟨h, h2⟩
          push Not at hnot; obtain ⟨j, hj⟩ := hnot
          exact ⟨h1, ⟨j, hj.resolve_left (h1 j)⟩, h2⟩
      have hBA : B ⊆ A := fun Y ⟨h1, h2⟩ => ⟨fun j hj => h1 j (Or.inl hj), h2⟩
      have hmeasB : MeasurableSet B :=
        (measurableSet_avoid ((hF.union (hT1_mp c)).union (hT1_mc c))).inter
          (measurableSet_oneMoveFail T2 hT2_mc hT2_mp cs)
      have hPA := prob_avoid_oneMoveFail m r hr (Real.pi / 2 + accS + (volume (posPart (probeSet c))).toReal)
        T2 cs (F ∪ T1 (probeSet c)) (hF.union (hT1_mp c)) hFP_area
        hT2_mc hT2_mp hT2_vc hT2_vp
        (fun d hd => Disjoint.union_left (hFc2' d hd) (hp1c2' c (List.mem_cons_self ..) d hd))
        (fun d hd => Disjoint.union_left (hFp2' d hd) (hp1p2' c (List.mem_cons_self ..) d hd))
        hcp2 hcc2
      have hPB := prob_avoid_oneMoveFail m r hr
        (Real.pi / 2 + accS + (c.ca : ℝ) / (D2 : ℝ) + (volume (posPart (probeSet c))).toReal)
        T2 cs ((F ∪ T1 (probeSet c)) ∪ T1 (cellSet c)) ((hF.union (hT1_mp c)).union (hT1_mc c)) hFPC_area
        hT2_mc hT2_mp hT2_vc hT2_vp
        (fun d hd => Disjoint.union_left
          (Disjoint.union_left (hFc2' d hd) (hp1c2' c (List.mem_cons_self ..) d hd))
          (hc1c2' c (List.mem_cons_self ..) d hd))
        (fun d hd => Disjoint.union_left
          (Disjoint.union_left (hFp2' d hd) (hp1p2' c (List.mem_cons_self ..) d hd))
          (hc1p2' c (List.mem_cons_self ..) d hd))
        hcp2 hcc2
      rw [hE1_eq, measure_sdiff hBA hmeasB.nullMeasurableSet (measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (measure_mono hBA) (measure_ne_top _ _), hPA, hPB]
    have hFC_area : (unitSquareMeasure (F ∪ T1 (cellSet c))).toReal =
        r ^ 2 * (Real.pi / 2 + (accS + (c.ca : ℝ) / (D2 : ℝ))) := by
      rw [measure_union (hFc1' c (List.mem_cons_self ..)) (hT1_mc c),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hFa, hvc1 c (List.mem_cons_self ..)]; ring
    have hP2 : (P E2).toReal = finW1PairGo m (r ^ 2) cs rest (accS + (c.ca : ℝ) / (D2 : ℝ)) :=
      ih (F ∪ T1 (cellSet c)) (accS + (c.ca : ℝ) / (D2 : ℝ))
        (hF.union (hT1_mc c)) hFC_area
        (fun d hd => hvc1 d (List.mem_cons_of_mem _ hd))
        (fun d hd => hvp1 d (List.mem_cons_of_mem _ hd))
        (fun d hd => Disjoint.union_left (hFc1' d (List.mem_cons_of_mem _ hd))
          ((List.pairwise_cons.mp hcc1').1 d hd))
        (fun d hd => Disjoint.union_left (hFp1' d (List.mem_cons_of_mem _ hd))
          (hcp1' c (List.mem_cons_self ..) d (List.mem_cons_of_mem _ hd)))
        (fun d hd => Disjoint.union_left (hFc2' d hd) (hc1c2' c (List.mem_cons_self ..) d hd))
        (fun d hd => Disjoint.union_left (hFp2' d hd) (hc1p2' c (List.mem_cons_self ..) d hd))
        (fun c1 h1 c2 h2 => hcp1' c1 (List.mem_cons_of_mem _ h1) c2 (List.mem_cons_of_mem _ h2))
        (List.pairwise_cons.mp hcc1').2
        (fun c1 h1 c2 h2 => hc1c2' c1 (List.mem_cons_of_mem _ h1) c2 h2)
        (fun c1 h1 c2 h2 => hc1p2' c1 (List.mem_cons_of_mem _ h1) c2 h2)
        (fun c1 h1 c2 h2 => hp1c2' c1 (List.mem_cons_of_mem _ h1) c2 h2)
        (fun c1 h1 c2 h2 => hp1p2' c1 (List.mem_cons_of_mem _ h1) c2 h2)
    rw [hsplit, measure_union hdisjE hmeasE2,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hP1, hP2]
    rfl

noncomputable def condLeftmost (m : ℕ) (r : ℝ) (p : Point) : ℝ :=
  ((Measure.pi fun _ : Fin m => unitSquareMeasure)
    {Y : Fin m → Point | isLeftmost (Fin.cons p Y) r 0}).toReal

lemma condLeftmost_nonneg (m : ℕ) (r : ℝ) (p : Point) : 0 ≤ condLeftmost m r p :=
  ENNReal.toReal_nonneg

lemma condLeftmost_le_one (m : ℕ) (r : ℝ) (p : Point) : condLeftmost m r p ≤ 1 := by
  unfold condLeftmost
  have h := measure_mono (μ := Measure.pi fun _ : Fin m => unitSquareMeasure) (subset_univ {Y : Fin m → Point | isLeftmost (Fin.cons p Y) r 0})
  rw [measure_univ] at h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h

private lemma not_leftmost_of_close_left {m : ℕ} (p : Point) (Y : Fin m → Point) (r : ℝ)
    (j : Fin m) (hleft : (Y j).1 < p.1) (hdist : euclDist p (Y j) ≤ r) :
    ¬ isLeftmost (Fin.cons p Y) r 0 := by
  intro hlm
  have hadj : (threshGraph (Fin.cons p Y) r).Adj 0 j.succ :=
    ⟨(Fin.succ_ne_zero j).symm, by simpa using hdist⟩
  rcases hlm j.succ hadj.reachable with hlt | ⟨heq, _⟩
  · simp at hlt; linarith
  · simp at heq; linarith

private lemma not_leftmost_of_two_step {m : ℕ} (p : Point) (Y : Fin m → Point) (r : ℝ)
    (j1 j2 : Fin m) (hleft : (Y j2).1 < p.1)
    (hd1 : euclDist p (Y j1) ≤ r) (hd2 : euclDist (Y j1) (Y j2) ≤ r) :
    ¬ isLeftmost (Fin.cons p Y) r 0 := by
  intro hlm
  have h1 : (threshGraph (Fin.cons p Y) r).Adj 0 j1.succ :=
    ⟨(Fin.succ_ne_zero j1).symm, by simpa using hd1⟩
  by_cases hj : j1 = j2
  · subst hj; exact not_leftmost_of_close_left p Y r j1 hleft hd1 hlm
  · have h2 : (threshGraph (Fin.cons p Y) r).Adj j1.succ j2.succ :=
      ⟨fun h => hj (Fin.succ_injective _ h), by simpa using hd2⟩
    rcases hlm j2.succ (h1.reachable.trans h2.reachable) with hlt | ⟨heq, _⟩
    · simp at hlt; linarith
    · simp at heq; linarith

private lemma condLeftmost_interior_le (m : ℕ) {r : ℝ} (hr : 0 < r) {p : Point}
    (hp : p ∈ Icc (2 * r) (1 - 2 * r) ×ˢ Icc (2 * r) (1 - 2 * r)) :
    condLeftmost m r p ≤ finW1Pair m (r ^ 2) cells ∧ finW1Pair m (r ^ 2) cells ≤ 1 := by
  let T1 : Set Point → Set Point := fun A => shiftScale p r '' posPart A
  let T2 : Set Point → Set Point := fun A => shiftScale p r '' negPart A
  let F : Set Point := shiftScale p r '' leftHalfDisk
  have hsq_in : ∀ q : Point, -1 ≤ q.1 → q.1 ≤ 1 → -2 ≤ q.2 → q.2 ≤ 2 →
      shiftScale p r q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro q hx1 hx2 hy1 hy2
    simp only [shiftScale, mem_prod, mem_Icc]
    exact ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩,
           ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩⟩
  have hF_sub : F ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hsq_in q (by nlinarith [hq.2, sq_nonneg q.2]) (by linarith [hq.1])
      (by nlinarith [hq.2, sq_nonneg q.1]) (by nlinarith [hq.2, sq_nonneg q.1])
  have hvalid : ∀ c ∈ cells, checkCell c = true := by
    have hv := cells_valid
    simp only [List.all_eq_true] at hv
    exact hv
  have hdist_scale : ∀ a b : Point, euclDist (shiftScale p r a) (shiftScale p r b) = r * euclDist a b := by
    intro a b; unfold euclDist shiftScale
    have : (p.1 + r * a.1 - (p.1 + r * b.1)) ^ 2 + (p.2 + r * a.2 - (p.2 + r * b.2)) ^ 2 =
        r ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hdist_origin : ∀ a : Point, euclDist p (shiftScale p r a) = r * Real.sqrt (a.1 ^ 2 + a.2 ^ 2) := by
    intro a; unfold euclDist shiftScale
    have : (p.1 - (p.1 + r * a.1)) ^ 2 + (p.2 - (p.2 + r * a.2)) ^ 2 =
        r ^ 2 * (a.1 ^ 2 + a.2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hmeas_ss : ∀ A : Set Point, MeasurableSet A → MeasurableSet (shiftScale p r '' A) := by
    intro A hA
    have heq : shiftScale p r '' A = (fun q : Point => ((q.1 - p.1) / r, (q.2 - p.2) / r)) ⁻¹' A := by
      ext q; simp only [mem_image, mem_preimage, shiftScale, Prod.ext_iff]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        have ha1 : (q.1 - p.1) / r = a.1 := by field_simp [hr.ne']; linarith
        have ha2 : (q.2 - p.2) / r = a.2 := by field_simp [hr.ne']; linarith
        rwa [ha1, ha2]
      · intro hq
        exact ⟨((q.1 - p.1) / r, (q.2 - p.2) / r), hq,
          by field_simp [hr.ne']; ring, by field_simp [hr.ne']; ring⟩
    rw [heq]; exact hA.preimage (by fun_prop : Continuous _).measurable
  have hsub_ev : {Y : Fin m → Point | isLeftmost (Fin.cons p Y) r 0} ⊆
      {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T1 Y cells ∧ oneMoveFail T2 Y cells} := by
    intro Y hlm
    have hmissF : ∀ j : Fin m, Y j ∉ F := by
      rintro j ⟨q, hq, hEq⟩
      apply not_leftmost_of_close_left p Y r j
      · rw [← hEq]; simp only [shiftScale]; nlinarith [hq.1]
      · rw [← hEq, hdist_origin]
        have : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [hq.2]⟩
        nlinarith
      · exact hlm
    have hfail_gen : ∀ (T : Set Point → Set Point) (ls : List CellSpec),
        (∀ c ∈ ls, checkCell c = true) →
        (∀ c ∈ ls, ∀ q1 ∈ T (cellSet c), euclDist p q1 ≤ r) →
        (∀ c ∈ ls, ∀ q2 ∈ T (probeSet c), q2.1 < p.1) →
        (∀ c ∈ ls, ∀ q1 ∈ T (cellSet c), ∀ q2 ∈ T (probeSet c), euclDist q1 q2 ≤ r) →
        oneMoveFail T Y ls := by
      intro T ls
      induction ls with
      | nil => intro _ _ _ _; trivial
      | cons c rest ih =>
        intro hv hd0 hlt hdc
        by_cases hhit : ∃ j : Fin m, Y j ∈ T (cellSet c)
        · left
          refine ⟨hhit, fun j2 hj2 => ?_⟩
          obtain ⟨j1, hj1⟩ := hhit
          exact not_leftmost_of_two_step p Y r j1 j2
            (hlt c (List.mem_cons_self ..) _ hj2)
            (hd0 c (List.mem_cons_self ..) _ hj1)
            (hdc c (List.mem_cons_self ..) _ hj1 _ hj2) hlm
        · right
          push Not at hhit
          exact ⟨hhit, ih
            (fun d hd => hv d (List.mem_cons_of_mem _ hd))
            (fun d hd => hd0 d (List.mem_cons_of_mem _ hd))
            (fun d hd => hlt d (List.mem_cons_of_mem _ hd))
            (fun d hd => hdc d (List.mem_cons_of_mem _ hd))⟩
    have hfail1 : oneMoveFail T1 Y cells := hfail_gen T1 cells hvalid
      (fun c hc _ ⟨q1, hq1, hEq⟩ => by
        rw [← hEq, hdist_origin]
        have hqd := cellSet_subset_quarterDisk (hvalid c hc) hq1.1
        have : Real.sqrt (q1.1 ^ 2 + q1.2 ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [hqd.2.2]⟩
        nlinarith)
      (fun c hc _ ⟨q2, hq2, hEq⟩ => by
        rw [← hEq]; simp only [shiftScale]; nlinarith [(probeSet_bounds (hvalid c hc) hq2.1).2.1])
      (fun c hc _ ⟨q1, hq1, hEq1⟩ _ ⟨q2, hq2, hEq2⟩ => by
        rw [← hEq1, ← hEq2, hdist_scale]
        have := probeSet_dist_le_one (hvalid c hc) hq1.1 hq2.1
        nlinarith)
    have hfail2 : oneMoveFail T2 Y cells := hfail_gen T2 cells hvalid
      (fun c hc _ ⟨_, ⟨q1, hq1, hEq0⟩, hEq⟩ => by
        rw [← hEq, ← hEq0, hdist_origin]
        have hqd := cellSet_subset_quarterDisk (hvalid c hc) hq1.1
        have : Real.sqrt ((reflectY q1).1 ^ 2 + (reflectY q1).2 ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
          simp only [reflectY]; nlinarith [hqd.2.2]
        nlinarith)
      (fun c hc _ ⟨_, ⟨q2, hq2, hEq0⟩, hEq⟩ => by
        rw [← hEq, ← hEq0]; simp only [shiftScale, reflectY]
        nlinarith [(probeSet_bounds (hvalid c hc) hq2.1).2.1])
      (fun c hc _ ⟨_, ⟨q1, hq1, hEq01⟩, hEq1⟩ _ ⟨_, ⟨q2, hq2, hEq02⟩, hEq2⟩ => by
        rw [← hEq1, ← hEq2, ← hEq01, ← hEq02, hdist_scale]
        have hrefl_d : euclDist (reflectY q1) (reflectY q2) = euclDist q1 q2 := by
          unfold euclDist reflectY; congr 1; ring
        rw [hrefl_d]
        have := probeSet_dist_le_one (hvalid c hc) hq1.1 hq2.1
        nlinarith)
    exact ⟨hmissF, hfail1, hfail2⟩
  have hF_area : (unitSquareMeasure F).toReal = r ^ 2 * (Real.pi / 2) := by
    rw [unitSquareMeasure_of_subset hF_sub, volume_shiftScale p hr measurableSet_leftHalfDisk,
      volume_leftHalfDisk, ← ENNReal.ofReal_mul (sq_nonneg r),
      ENNReal.toReal_ofReal (by positivity)]
  have hT1_sub_c : ∀ c ∈ cells, T1 (cellSet c) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro c hc _ ⟨q, hq, rfl⟩
    have hb := cellSet_subset_quarterDisk (hvalid c hc) hq.1
    exact hsq_in q (by linarith [hb.1]) (by nlinarith [hb.2.2, sq_nonneg q.2])
      (by linarith [hb.2.1]) (by nlinarith [hb.2.2, sq_nonneg q.1])
  have hT1_sub_p : ∀ c ∈ cells, T1 (probeSet c) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro c hc _ ⟨q, hq, rfl⟩
    have hb := probeSet_bounds (hvalid c hc) hq.1
    exact hsq_in q hb.1 (by linarith [hb.2.1]) (by linarith [hb.2.2.1]) hb.2.2.2
  have hT2_sub_c : ∀ c ∈ cells, T2 (cellSet c) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro c hc _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hb := cellSet_subset_quarterDisk (hvalid c hc) hq.1
    exact hsq_in (reflectY q) (by simp [reflectY]; linarith [hb.1])
      (by simp [reflectY]; nlinarith [hb.2.2, sq_nonneg q.2])
      (by simp [reflectY]; nlinarith [hb.2.2, sq_nonneg q.1])
      (by simp [reflectY]; linarith [hb.2.1])
  have hT2_sub_p : ∀ c ∈ cells, T2 (probeSet c) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro c hc _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hb := probeSet_bounds (hvalid c hc) hq.1
    exact hsq_in (reflectY q) (by simp [reflectY]; exact hb.1)
      (by simp [reflectY]; linarith [hb.2.1])
      (by simp [reflectY]; linarith [hb.2.2.2])
      (by simp [reflectY]; linarith [hb.2.2.1])
  have hinj := shiftScale_injective p hr
  have hdisj_pw : cells.Pairwise (fun c1 c2 => pairDisjoint c1 c2 = true) := by
    have haux : ∀ (l : List CellSpec), checkDisjoint l = true →
        l.Pairwise (fun c1 c2 => pairDisjoint c1 c2 = true) := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons a rest ih =>
        intro h
        simp only [checkDisjoint, Bool.and_eq_true, List.all_eq_true] at h
        exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩
    exact haux cells cells_disjoint
  have heq := prob_avoid_oneMovePair m r hr T1 T2 cells F
    (hmeas_ss leftHalfDisk measurableSet_leftHalfDisk) hF_area
    (fun c => hmeas_ss _ (measurableSet_posPart (measurableSet_cellSet c)))
    (fun c => hmeas_ss _ (measurableSet_posPart (measurableSet_probeSet c)))
    (fun c => hmeas_ss _ (measurableSet_negPart (measurableSet_cellSet c)))
    (fun c => hmeas_ss _ (measurableSet_negPart (measurableSet_probeSet c)))
    (fun c hc => by
      have hv := hvalid c hc
      simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [unitSquareMeasure_of_subset (hT1_sub_c c hc),
        volume_shiftScale p hr (measurableSet_posPart (measurableSet_cellSet c)),
        volume_posPart_eq (measurableSet_cellSet c) (fun q hq => (cellSet_subset_quarterDisk (hvalid c hc) hq).2.1),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
        volume_cellSet c hv.1.1.1.1.1.1.1.le hv.1.1.1.1.1.1.2.le])
    (fun c hc => by
      rw [unitSquareMeasure_of_subset (hT1_sub_p c hc),
        volume_shiftScale p hr (measurableSet_posPart (measurableSet_probeSet c)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)])
    (fun c hc => by
      have hv := hvalid c hc
      simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [unitSquareMeasure_of_subset (hT2_sub_c c hc),
        volume_shiftScale p hr (measurableSet_negPart (measurableSet_cellSet c)),
        volume_negPart_eq (measurableSet_cellSet c),
        volume_posPart_eq (measurableSet_cellSet c) (fun q hq => (cellSet_subset_quarterDisk (hvalid c hc) hq).2.1),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
        volume_cellSet c hv.1.1.1.1.1.1.1.le hv.1.1.1.1.1.1.2.le])
    (fun c hc => by
      rw [unitSquareMeasure_of_subset (hT2_sub_p c hc),
        volume_shiftScale p hr (measurableSet_negPart (measurableSet_probeSet c)),
        volume_negPart_eq (measurableSet_probeSet c),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)])
    (fun c hc => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 hq2 => by
      linarith [hq1.1, (cellSet_subset_quarterDisk (hvalid c hc) hq2.1).1])
    (fun c hc => (Set.disjoint_image_iff hinj).mpr <| (probeSet_disjoint_leftHalfDisk (hvalid c hc)).symm.mono_right (fun _ h => h.1))
    (fun c hc => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have h1 : q.1 = a.1 := by rw [← hEq]; rfl
      linarith [hq1.1, (cellSet_subset_quarterDisk (hvalid c hc) ha.1).1])
    (fun c hc => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have h1 : q.1 = a.1 ∧ q.2 = -a.2 := by rw [← hEq]; exact ⟨rfl, rfl⟩
      have hsq_eq : a.1 ^ 2 + a.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by rw [h1.1, h1.2]; ring
      have hd : a ∈ leftHalfDisk := ⟨by linarith [hq1.1, h1.1], by linarith [hq1.2, hsq_eq]⟩
      exact Set.disjoint_left.mp (probeSet_disjoint_leftHalfDisk (hvalid c hc)) ha.1 hd)
    (fun c1 h1 c2 h2 => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 hq2 => by
      linarith [(cellSet_subset_quarterDisk (hvalid c1 h1) hq1.1).1, (probeSet_bounds (hvalid c2 h2) hq2.1).2.1])
    (fun c1 h1 c2 h2 => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q ⟨a1, ha1, hE1⟩ ⟨a2, ha2, hE2⟩ => by
      have hx1 : q.1 = a1.1 := by rw [← hE1]; rfl
      have hx2 : q.1 = a2.1 := by rw [← hE2]; rfl
      linarith [(cellSet_subset_quarterDisk (hvalid c1 h1) ha1.1).1, (probeSet_bounds (hvalid c2 h2) ha2.1).2.1])
    (hdisj_pw.imp fun {_c1 _c2} hd => (Set.disjoint_image_iff hinj).mpr <|
      Set.disjoint_left.mpr fun q (h1 : q ∈ posPart _) (h2 : q ∈ posPart _) =>
        Set.disjoint_left.mp (cellSet_disjoint_of_pairDisjoint hd) h1.1 h2.1)
    (hdisj_pw.imp fun {_c1 _c2} hd => (Set.disjoint_image_iff hinj).mpr <|
      Set.disjoint_left.mpr fun q (hq1 : q ∈ negPart _) (hq2 : q ∈ negPart _) => by
      rcases hq1 with ⟨a1, ha1, hE1⟩
      rcases hq2 with ⟨a2, ha2, hE2⟩
      have ha_eq : a1 = a2 := by
        rw [← hE2] at hE1; simp only [reflectY, Prod.mk.injEq] at hE1
        exact Prod.ext hE1.1 (by linarith [hE1.2])
      subst ha_eq
      exact Set.disjoint_left.mp (cellSet_disjoint_of_pairDisjoint hd) ha1.1 ha2.1)
    (fun c1 _ c2 _ => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have : q.2 = -a.2 := by rw [← hEq]; rfl
      linarith [hq1.2, ha.2])
    (fun c1 _ c2 _ => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have : q.2 = -a.2 := by rw [← hEq]; rfl
      linarith [hq1.2, ha.2])
    (fun c1 _ c2 _ => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have : q.2 = -a.2 := by rw [← hEq]; rfl
      linarith [hq1.2, ha.2])
    (fun c1 _ c2 _ => (Set.disjoint_image_iff hinj).mpr <| Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have : q.2 = -a.2 := by rw [← hEq]; rfl
      linarith [hq1.2, ha.2])
  have hmono : ((Measure.pi fun _ : Fin m => unitSquareMeasure)
      {Y : Fin m → Point | isLeftmost (Fin.cons p Y) r 0}).toReal ≤
      ((Measure.pi fun _ : Fin m => unitSquareMeasure)
        {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T1 Y cells ∧ oneMoveFail T2 Y cells}).toReal :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (measure_mono hsub_ev)
  have hle1 : finW1Pair m (r ^ 2) cells ≤ 1 := by
    change finW1PairGo m (r ^ 2) cells cells 0 ≤ 1
    rw [← heq]
    have h := measure_mono (μ := Measure.pi fun _ : Fin m => unitSquareMeasure)
      (subset_univ {Y : Fin m → Point | (∀ j, Y j ∉ F) ∧ oneMoveFail T1 Y cells ∧ oneMoveFail T2 Y cells})
    rw [measure_univ] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h
  exact ⟨hmono.trans_eq heq, hle1⟩

private lemma volume_upperQuarterDisk :
    volume {q : Point | q.1 < 0 ∧ 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ 1} = ENNReal.ofReal (Real.pi / 4) := by
  let U : Set Point := {q | q.1 < 0 ∧ 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ 1}
  have hU_m : MeasurableSet U :=
    (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (by fun_prop : Continuous fun q : Point => q.1 ^ 2 + q.2 ^ 2).measurable measurable_const))
  have hUp : volume (posPart U) = volume U := volume_posPart_eq hU_m (fun q hq => hq.2.1)
  have hUn : volume (negPart U) = volume U := by rw [volume_negPart_eq hU_m, hUp]
  have hdisj : Disjoint (posPart U) (negPart U) :=
    Set.disjoint_left.mpr fun q hq1 ⟨a, ha, hEq⟩ => by
      have : q.2 = -a.2 := by rw [← hEq]; rfl
      linarith [hq1.2, ha.2]
  have hdiff : leftHalfDisk \ (posPart U ∪ negPart U) ⊆ {q : Point | q.2 = 0} := by
    intro q ⟨hq, hnot⟩
    simp only [mem_union, not_or] at hnot
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot.2 ⟨(q.1, -q.2), ⟨⟨hq.1, by linarith, by nlinarith [hq.2]⟩, by linarith⟩, by simp [reflectY]⟩
    · exact hnot.1 ⟨⟨hq.1, hgt.le, hq.2⟩, hgt⟩
  have hzero : volume {q : Point | q.2 = 0} = 0 := by
    have : {q : Point | q.2 = 0} = (univ : Set ℝ) ×ˢ {(0 : ℝ)} := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hunion : volume leftHalfDisk = volume (posPart U) + volume (negPart U) := by
    have h1 : leftHalfDisk = (posPart U ∪ negPart U) ∪ (leftHalfDisk \ (posPart U ∪ negPart U)) := by
      ext q; simp only [mem_union, Set.mem_sdiff]
      constructor
      · intro h; by_cases hm : q ∈ posPart U ∪ negPart U <;> [exact Or.inl hm; exact Or.inr ⟨h, hm⟩]
      · rintro (h | ⟨h, _⟩)
        · rcases h with h | ⟨a, ha, rfl⟩
          · exact ⟨h.1.1, h.1.2.2⟩
          · exact ⟨ha.1.1, by simp [reflectY]; nlinarith [ha.1.2.2]⟩
        · exact h
    conv_lhs => rw [h1]
    rw [measure_union disjoint_sdiff_self_right
        (measurableSet_leftHalfDisk.diff ((measurableSet_posPart hU_m).union (measurableSet_negPart hU_m))),
      measure_mono_null hdiff hzero, add_zero,
      measure_union hdisj (measurableSet_negPart hU_m)]
  rw [volume_leftHalfDisk, hUp, hUn] at hunion
  have hfin : (volume U).toReal = Real.pi / 4 := by
    have := congr_arg ENNReal.toReal hunion
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (by
        have : volume U ≤ volume leftHalfDisk := measure_mono fun q hq => ⟨hq.1, hq.2.2⟩
        exact (lt_of_le_of_lt this (by rw [volume_leftHalfDisk]; exact ENNReal.ofReal_lt_top)).ne)
      (by
        have : volume U ≤ volume leftHalfDisk := measure_mono fun q hq => ⟨hq.1, hq.2.2⟩
        exact (lt_of_le_of_lt this (by rw [volume_leftHalfDisk]; exact ENNReal.ofReal_lt_top)).ne)] at this
    linarith
  have hne : volume U ≠ ⊤ := by
    have : volume U ≤ volume leftHalfDisk := measure_mono fun q hq => ⟨hq.1, hq.2.2⟩
    exact (lt_of_le_of_lt this (by rw [volume_leftHalfDisk]; exact ENNReal.ofReal_lt_top)).ne
  rw [← ENNReal.ofReal_toReal hne, hfin]

private lemma condLeftmost_le_exp_of_subset (m : ℕ) (r : ℝ) (p : Point) (S : Set Point)
    (hSm : MeasurableSet S) (_hS_in : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hS_left : ∀ q ∈ S, q.1 < p.1 ∧ euclDist p q ≤ r) :
    condLeftmost m r p ≤ Real.exp (-(m : ℝ) * (unitSquareMeasure S).toReal) := by
  have hsub : {Y : Fin m → Point | isLeftmost (Fin.cons p Y) r 0} ⊆
      {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ S} := by
    intro Y hlm j hj
    exact not_leftmost_of_close_left p Y r j (hS_left _ hj).1 (hS_left _ hj).2 hlm
  have hP : ((Measure.pi fun _ : Fin m => unitSquareMeasure)
      {Y : Fin m → Point | ∀ j : Fin m, Y j ∉ S}).toReal = (1 - (unitSquareMeasure S).toReal) ^ m := by
    have heq : {Y : Fin m → Point | ∀ j, Y j ∉ S} = Set.pi univ (fun _ : Fin m => Sᶜ) := by
      ext Y; simp
    rw [heq, Measure.pi_pi]
    have hc : unitSquareMeasure Sᶜ = ENNReal.ofReal (1 - (unitSquareMeasure S).toReal) := by
      rw [measure_compl hSm (measure_ne_top _ _), measure_univ,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hnn : 0 ≤ 1 - (unitSquareMeasure S).toReal := sub_nonneg.mpr (unitSquareMeasure_toReal_le_one S)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, ← ENNReal.ofReal_pow hnn,
      ENNReal.toReal_ofReal (pow_nonneg hnn _)]
  have hmono : condLeftmost m r p ≤ (1 - (unitSquareMeasure S).toReal) ^ m := by
    unfold condLeftmost
    rw [← hP]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (measure_mono hsub)
  have hexp : (1 - (unitSquareMeasure S).toReal) ^ m ≤ Real.exp (-(m : ℝ) * (unitSquareMeasure S).toReal) := by
    have h1 : 1 - (unitSquareMeasure S).toReal ≤ Real.exp (-(unitSquareMeasure S).toReal) := by
      linarith [Real.add_one_le_exp (-(unitSquareMeasure S).toReal)]
    calc (1 - (unitSquareMeasure S).toReal) ^ m
        ≤ (Real.exp (-(unitSquareMeasure S).toReal)) ^ m :=
          pow_le_pow_left₀ (sub_nonneg.mpr (unitSquareMeasure_toReal_le_one S)) h1 m
      _ = Real.exp (-(m : ℝ) * (unitSquareMeasure S).toReal) := by
          rw [← Real.exp_nat_mul]; ring_nf
  exact hmono.trans hexp

lemma condLeftmost_halfDisk_le (m : ℕ) {r : ℝ} (hr : 0 < r) {p : Point}
    (hx : r ≤ p.1) (hx1 : p.1 ≤ 1) (hy0 : r ≤ p.2) (hy1 : p.2 ≤ 1 - r) :
    condLeftmost m r p ≤ Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) := by
  let S := shiftScale p r '' leftHalfDisk
  have hSm : MeasurableSet S := by
    have heq : S = (fun q : Point => ((q.1 - p.1) / r, (q.2 - p.2) / r)) ⁻¹' leftHalfDisk := by
      ext q; simp only [S, mem_image, mem_preimage, shiftScale, Prod.ext_iff]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        have ha1 : (q.1 - p.1) / r = a.1 := by field_simp [hr.ne']; linarith
        have ha2 : (q.2 - p.2) / r = a.2 := by field_simp [hr.ne']; linarith
        rwa [ha1, ha2]
      · intro hq
        exact ⟨((q.1 - p.1) / r, (q.2 - p.2) / r), hq,
          by field_simp [hr.ne']; ring, by field_simp [hr.ne']; ring⟩
    rw [heq]; exact measurableSet_leftHalfDisk.preimage (by fun_prop : Continuous _).measurable
  have hS_in : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [shiftScale, mem_prod, mem_Icc]
    have hx_lo : -1 ≤ q.1 := by nlinarith [hq.2, sq_nonneg q.2]
    have hy_lo : -1 ≤ q.2 := by nlinarith [hq.2, sq_nonneg q.1]
    have hy_hi : q.2 ≤ 1 := by nlinarith [hq.2, sq_nonneg q.1]
    exact ⟨⟨by nlinarith, by nlinarith [hq.1]⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hS_left : ∀ q ∈ S, q.1 < p.1 ∧ euclDist p q ≤ r := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨by simp [shiftScale]; nlinarith [hq.1], ?_⟩
    unfold euclDist shiftScale
    rw [Real.sqrt_le_iff]
    exact ⟨hr.le, by nlinarith [hq.2]⟩
  have hvol : (unitSquareMeasure S).toReal = Real.pi / 2 * r ^ 2 := by
    rw [unitSquareMeasure_of_subset hS_in, volume_shiftScale p hr measurableSet_leftHalfDisk,
      volume_leftHalfDisk, ← ENNReal.ofReal_mul (sq_nonneg r),
      ENNReal.toReal_ofReal (by positivity)]; ring
  calc condLeftmost m r p
      ≤ Real.exp (-(m : ℝ) * (unitSquareMeasure S).toReal) :=
        condLeftmost_le_exp_of_subset m r p S hSm hS_in hS_left
    _ = Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) := by rw [hvol]; ring_nf

lemma condLeftmost_quarterDisk_le (m : ℕ) {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hs_half : s ≤ 1 / 2)
    {p : Point} (hx : s ≤ p.1) (hx1 : p.1 ≤ 1) (hy0 : 0 ≤ p.2) (hy1 : p.2 ≤ 1) :
    condLeftmost m r p ≤ Real.exp (-(m : ℝ) * (Real.pi / 4) * s ^ 2) := by
  let U : Set Point := {q | q.1 < 0 ∧ 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ 1}
  have hUm : MeasurableSet U :=
    (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (by fun_prop : Continuous fun q : Point => q.1 ^ 2 + q.2 ^ 2).measurable measurable_const))
  let Q : Set Point := if p.2 ≤ 1 / 2 then U else reflectY '' U
  have hQm : MeasurableSet Q := by
    unfold Q; split_ifs
    · exact hUm
    · have : reflectY '' U = reflectY ⁻¹' U := by
        ext q; simp only [mem_image, mem_preimage, reflectY]
        exact ⟨fun ⟨a, ha, h⟩ => by cases h; simpa using ha, fun hq => ⟨(q.1, -q.2), hq, by simp⟩⟩
      rw [this]; exact hUm.preimage (by unfold reflectY; fun_prop : Continuous _).measurable
  have hQ_vol : volume Q = ENNReal.ofReal (Real.pi / 4) := by
    unfold Q; split_ifs
    · exact volume_upperQuarterDisk
    · have : reflectY '' U = reflectY ⁻¹' U := by
        ext q; simp only [mem_image, mem_preimage, reflectY]
        exact ⟨fun ⟨a, ha, h⟩ => by cases h; simpa using ha, fun hq => ⟨(q.1, -q.2), hq, by simp⟩⟩
      rw [this]
      have hmp : MeasurePreserving reflectY volume volume := by
        rw [Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
      rw [hmp.measure_preimage hUm.nullMeasurableSet, volume_upperQuarterDisk]
  let S := shiftScale p s '' Q
  have hSm : MeasurableSet S := by
    have heq : S = (fun q : Point => ((q.1 - p.1) / s, (q.2 - p.2) / s)) ⁻¹' Q := by
      ext q; simp only [S, mem_image, mem_preimage, shiftScale, Prod.ext_iff]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        have ha1 : (q.1 - p.1) / s = a.1 := by field_simp [hs.ne']; linarith
        have ha2 : (q.2 - p.2) / s = a.2 := by field_simp [hs.ne']; linarith
        rwa [ha1, ha2]
      · intro hq
        exact ⟨((q.1 - p.1) / s, (q.2 - p.2) / s), hq,
          by field_simp [hs.ne']; ring, by field_simp [hs.ne']; ring⟩
    rw [heq]; exact hQm.preimage (by fun_prop : Continuous _).measurable
  have hS_in : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro _ ⟨q, hq, rfl⟩
    unfold Q at hq; split_ifs at hq with hp2
    · simp only [shiftScale, mem_prod, mem_Icc]
      have hx_lo : -1 ≤ q.1 := by nlinarith [hq.2.2, sq_nonneg q.2]
      have hy_hi : q.2 ≤ 1 := by nlinarith [hq.2.2, sq_nonneg q.1]
      exact ⟨⟨by nlinarith, by nlinarith [hq.1]⟩, ⟨by nlinarith [hq.2.1], by nlinarith⟩⟩
    · rcases hq with ⟨a, ha, rfl⟩
      simp only [shiftScale, reflectY, mem_prod, mem_Icc]
      have hx_lo : -1 ≤ a.1 := by nlinarith [ha.2.2, sq_nonneg a.2]
      have hy_hi : a.2 ≤ 1 := by nlinarith [ha.2.2, sq_nonneg a.1]
      exact ⟨⟨by nlinarith, by nlinarith [ha.1]⟩, ⟨by nlinarith, by nlinarith [ha.2.1]⟩⟩
  have hS_left : ∀ q ∈ S, q.1 < p.1 ∧ euclDist p q ≤ r := by
    rintro _ ⟨q, hq, rfl⟩
    have hq_info : q.1 < 0 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ 1 := by
      unfold Q at hq; split_ifs at hq
      · exact ⟨hq.1, hq.2.2⟩
      · rcases hq with ⟨a, ha, rfl⟩
        exact ⟨ha.1, by simp [reflectY]; nlinarith [ha.2.2]⟩
    refine ⟨by simp [shiftScale]; nlinarith [hq_info.1], ?_⟩
    unfold euclDist shiftScale
    rw [Real.sqrt_le_iff]
    exact ⟨le_trans hs.le hsr, by
      have h1 : (p.1 - (p.1 + s * q.1)) ^ 2 + (p.2 - (p.2 + s * q.2)) ^ 2 = s ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
      rw [h1]; nlinarith [hq_info.2, pow_le_pow_left₀ hs.le hsr 2]⟩
  have hvol : (unitSquareMeasure S).toReal = Real.pi / 4 * s ^ 2 := by
    rw [unitSquareMeasure_of_subset hS_in, volume_shiftScale p hs hQm, hQ_vol,
      ← ENNReal.ofReal_mul (sq_nonneg s), ENNReal.toReal_ofReal (by positivity)]; ring
  calc condLeftmost m r p
      ≤ Real.exp (-(m : ℝ) * (unitSquareMeasure S).toReal) :=
        condLeftmost_le_exp_of_subset m r p S hSm hS_in hS_left
    _ = Real.exp (-(m : ℝ) * (Real.pi / 4) * s ^ 2) := by rw [hvol]; ring_nf

lemma condLeftmost_leftRect_le (m : ℕ) {r s : ℝ} (hs : 0 < s) (hsr : s * Real.sqrt 2 ≤ r) (hs_half : s ≤ 1 / 2)
    {p : Point} (hx0 : 0 ≤ p.1) (hxs : p.1 ≤ s) (hy0 : 0 ≤ p.2) (hy1 : p.2 ≤ 1) :
    condLeftmost m r p ≤ Real.exp (-(m : ℝ) * p.1 * s) := by
  let yLo : ℝ := if p.2 ≤ 1 / 2 then p.2 else p.2 - s
  let yHi : ℝ := if p.2 ≤ 1 / 2 then p.2 + s else p.2
  let S : Set Point := Ico 0 p.1 ×ˢ Icc yLo yHi
  have hS_in : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro q ⟨hqx, hqy⟩
    refine ⟨⟨hqx.1, by linarith [hqx.2]⟩, ?_⟩
    simp only [yLo, yHi, mem_Icc] at hqy
    split_ifs at hqy with hp2
    · exact ⟨by linarith [hqy.1], by linarith [hqy.2]⟩
    · exact ⟨by linarith [hqy.1], by linarith [hqy.2]⟩
  have hS_left : ∀ q ∈ S, q.1 < p.1 ∧ euclDist p q ≤ r := by
    intro q ⟨hqx, hqy⟩
    refine ⟨hqx.2, ?_⟩
    have hdx : (p.1 - q.1) ^ 2 ≤ s ^ 2 := by nlinarith [hqx.1, hqx.2]
    have hdy : (p.2 - q.2) ^ 2 ≤ s ^ 2 := by
      simp only [yLo, yHi, mem_Icc] at hqy
      split_ifs at hqy <;> nlinarith [hqy.1, hqy.2]
    unfold euclDist
    rw [Real.sqrt_le_iff]
    refine ⟨by nlinarith [Real.sqrt_nonneg 2], ?_⟩
    have hs2 : 2 * s ^ 2 ≤ r ^ 2 := by
      calc 2 * s ^ 2 = (s * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        _ ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hsr 2
    linarith
  have hvol : (unitSquareMeasure S).toReal = p.1 * s := by
    rw [unitSquareMeasure_of_subset hS_in]
    simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
      sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0]
    have hlen : yHi - yLo = s := by unfold yLo yHi; split_ifs <;> ring
    rw [hlen, ENNReal.toReal_ofReal hs.le]
  calc condLeftmost m r p
      ≤ Real.exp (-(m : ℝ) * (unitSquareMeasure S).toReal) :=
        condLeftmost_le_exp_of_subset m r p S (measurableSet_Ico.prod measurableSet_Icc) hS_in hS_left
    _ = Real.exp (-(m : ℝ) * p.1 * s) := by rw [hvol]; ring_nf

lemma measurable_condLeftmost (m : ℕ) (r : ℝ) : Measurable (fun p : Point => condLeftmost m r p) := by
  have hm_ev : MeasurableSet {z : Point × (Fin m → Point) | isLeftmost (Fin.cons z.1 z.2) r 0} := by
    have hcons : Continuous (fun z : Point × (Fin m → Point) => (Fin.cons z.1 z.2 : Fin (m + 1) → Point)) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ i
      · exact continuous_fst
      · intro j; exact (continuous_apply j).comp continuous_snd
    exact (hcons.measurable.prodMk measurable_const) (measurableSet_isLeftmost (n := m + 1) 0)
  have hm_len : Measurable (fun p : Point =>
      (Measure.pi fun _ : Fin m => unitSquareMeasure)
        {Y : Fin m → Point | isLeftmost (Fin.cons p Y) r 0}) :=
    measurable_measure_prodMk_left hm_ev
  exact hm_len.ennreal_toReal

private lemma integral_exp_neg_le {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ x in Icc (0 : ℝ) a, Real.exp (-c * x) ≤ 1 / c := by
  have h1 : ∫ x in Icc (0 : ℝ) a, Real.exp (-c * x) = ∫ x in (0 : ℝ)..a, Real.exp (-c * x) := by
    rw [intervalIntegral.integral_of_le ha, integral_Icc_eq_integral_Ioc]
  rw [h1]
  have hsub : ∫ x in (0 : ℝ)..a, Real.exp (-c * x) ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_mono_set
      (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0)
      (ae_of_all _ fun x => (Real.exp_pos _).le)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have heval : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) = 1 / c := by
    rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]
    simp [neg_div]
  exact hsub.trans_eq heval

lemma probLeftmost_mid_le (m : ℕ) (hm : 0 < m) {r : ℝ} (hr : 0 < r) (hr_half : r ≤ 1 / 2) :
    ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure ≤
      Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) +
      3 * r * Real.exp (-(m : ℝ) * (Real.pi / 16) * r ^ 2) +
      2 / ((m : ℝ) * r) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let s : ℝ := r / 2
  have hs : 0 < s := by positivity
  have hs_half : s ≤ 1 / 2 := by change r / 2 ≤ 1 / 2; linarith
  have hsr : s * Real.sqrt 2 ≤ r := by
    have h1 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    change (r / 2) * Real.sqrt 2 ≤ r; nlinarith
  let A : Set Point := Icc r 1 ×ˢ Icc r (1 - r)
  let B : Set Point := Icc r 1 ×ˢ (Ico 0 r ∪ Ioc (1 - r) 1)
  let C1 : Set Point := Ico 0 s ×ˢ Icc 0 1
  let C2 : Set Point := Ico s r ×ˢ Icc 0 1
  have hAm : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hBm : MeasurableSet B := measurableSet_Icc.prod (measurableSet_Ico.union measurableSet_Ioc)
  have hC1m : MeasurableSet C1 := measurableSet_Ico.prod measurableSet_Icc
  have hC2m : MeasurableSet C2 := measurableSet_Ico.prod measurableSet_Icc
  have hint_c : Integrable (fun p : Point => condLeftmost m r p) unitSquareMeasure :=
    Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
      (measurable_condLeftmost m r).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (condLeftmost_nonneg m r p)]; exact condLeftmost_le_one m r p)
  have hcov : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ ((A ∪ B) ∪ C2) ∪ C1 := by
    intro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    by_cases hxs : p.1 < s
    · exact Or.inr ⟨⟨hx0, hxs⟩, ⟨hy0, hy1⟩⟩
    · push Not at hxs
      by_cases hxr : p.1 < r
      · exact Or.inl (Or.inr ⟨⟨hxs, hxr⟩, ⟨hy0, hy1⟩⟩)
      · push Not at hxr
        by_cases hyr : r ≤ p.2 ∧ p.2 ≤ 1 - r
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hxr, hx1⟩, hyr⟩))
        · push Not at hyr
          by_cases hyl : p.2 < r
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hxr, hx1⟩, Or.inl ⟨hy0, hyl⟩⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hxr, hx1⟩, Or.inr ⟨hyr (not_lt.mp hyl), hy1⟩⟩))
  have htot : ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure ≤
      (∫ p in A, condLeftmost m r p ∂unitSquareMeasure) +
      (∫ p in B, condLeftmost m r p ∂unitSquareMeasure) +
      (∫ p in C2, condLeftmost m r p ∂unitSquareMeasure) +
      (∫ p in C1, condLeftmost m r p ∂unitSquareMeasure) := by
    have hI_int : IntegrableOn (fun p : Point => condLeftmost m r p) ((A ∪ B) ∪ C2 ∪ C1) unitSquareMeasure :=
      hint_c.integrableOn
    have h1 := setIntegral_mono_set hI_int (ae_of_all _ fun p => condLeftmost_nonneg m r p)
      (Eventually.of_forall hcov)
    have hsq_eq : ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure =
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, condLeftmost m r p ∂unitSquareMeasure := by
      conv_lhs => rw [← setIntegral_univ]
      rw [unitSquareMeasure_eq_restrict, Measure.restrict_univ,
        Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc), inter_self]
    have h2 := setIntegral_union_le (s := (A ∪ B) ∪ C2) (t := C1)
      (ae_of_all _ fun p => condLeftmost_nonneg m r p) hint_c.integrableOn hint_c.integrableOn
      ((hAm.union hBm).union hC2m) hC1m
    have h3 := setIntegral_union_le (s := A ∪ B) (t := C2)
      (ae_of_all _ fun p => condLeftmost_nonneg m r p) hint_c.integrableOn hint_c.integrableOn
      (hAm.union hBm) hC2m
    have h4 := setIntegral_union_le (s := A) (t := B)
      (ae_of_all _ fun p => condLeftmost_nonneg m r p) hint_c.integrableOn hint_c.integrableOn
      hAm hBm
    linarith [hsq_eq, h1, h2, h3, h4]
  have hA : ∫ p in A, condLeftmost m r p ∂unitSquareMeasure ≤ Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) := by
    calc ∫ p in A, condLeftmost m r p ∂unitSquareMeasure
        ≤ ∫ _p in A, Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) ∂unitSquareMeasure :=
          setIntegral_mono_on hint_c.integrableOn (integrableOn_const (measure_ne_top _ _)) hAm
            fun p hp => condLeftmost_halfDisk_le m hr hp.1.1 hp.1.2 hp.2.1 hp.2.2
      _ = (unitSquareMeasure A).toReal * Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ 1 * Real.exp (-(m : ℝ) * (Real.pi / 2) * r ^ 2) :=
          mul_le_mul_of_nonneg_right (unitSquareMeasure_toReal_le_one A) (Real.exp_pos _).le
      _ = _ := one_mul _
  have hB : ∫ p in B, condLeftmost m r p ∂unitSquareMeasure ≤
      2 * r * Real.exp (-(m : ℝ) * (Real.pi / 16) * r ^ 2) := by
    have hB_in : B ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      intro p ⟨⟨hx0, hx1⟩, hy⟩
      refine ⟨⟨by linarith, hx1⟩, ?_⟩
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    have hB_vol : (unitSquareMeasure B).toReal ≤ 2 * r := by
      rw [unitSquareMeasure_of_subset hB_in]
      simp only [B, Measure.volume_eq_prod, Measure.prod_prod]
      have h1 : volume (Icc r 1) ≤ 1 := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_le_one.mpr (by linarith)
      have h2 : volume (Ico 0 r ∪ Ioc (1 - r) 1) ≤ ENNReal.ofReal (2 * r) := by
        calc volume (Ico 0 r ∪ Ioc (1 - r) 1)
            ≤ volume (Ico (0 : ℝ) r) + volume (Ioc (1 - r) 1) := measure_union_le _ _
          _ = ENNReal.ofReal r + ENNReal.ofReal r := by simp [Real.volume_Ico, Real.volume_Ioc]
          _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
      have hprod := mul_le_mul' h1 h2
      rw [one_mul] at hprod
      exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hprod ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hprod
        |>.trans_eq (ENNReal.toReal_ofReal (by linarith))
    calc ∫ p in B, condLeftmost m r p ∂unitSquareMeasure
        ≤ ∫ _p in B, Real.exp (-(m : ℝ) * (Real.pi / 4) * r ^ 2) ∂unitSquareMeasure :=
          setIntegral_mono_on hint_c.integrableOn (integrableOn_const (measure_ne_top _ _)) hBm
            fun p hp => by
              have hin := hB_in hp
              exact condLeftmost_quarterDisk_le m hr le_rfl hr_half hp.1.1 hp.1.2 hin.2.1 hin.2.2
      _ = (unitSquareMeasure B).toReal * Real.exp (-(m : ℝ) * (Real.pi / 4) * r ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ 2 * r * Real.exp (-(m : ℝ) * (Real.pi / 16) * r ^ 2) := by
          refine mul_le_mul hB_vol (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
          nlinarith [mul_nonneg hmR.le (sq_nonneg r), Real.pi_pos]
  have hC2 : ∫ p in C2, condLeftmost m r p ∂unitSquareMeasure ≤
      r * Real.exp (-(m : ℝ) * (Real.pi / 16) * r ^ 2) := by
    have hC2_in : C2 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      fun p ⟨⟨h1, h2⟩, hy⟩ => ⟨⟨le_trans hs.le h1, by linarith⟩, hy⟩
    have hC2_vol : (unitSquareMeasure C2).toReal ≤ r := by
      rw [unitSquareMeasure_of_subset hC2_in]
      simp only [C2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
        sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 by norm_num), mul_one,
        ENNReal.toReal_ofReal (show 0 ≤ r - s by change 0 ≤ r - r / 2; linarith)]
      change r - r / 2 ≤ r; linarith
    calc ∫ p in C2, condLeftmost m r p ∂unitSquareMeasure
        ≤ ∫ _p in C2, Real.exp (-(m : ℝ) * (Real.pi / 4) * s ^ 2) ∂unitSquareMeasure :=
          setIntegral_mono_on hint_c.integrableOn (integrableOn_const (measure_ne_top _ _)) hC2m
            fun p hp => condLeftmost_quarterDisk_le m hs (by change r / 2 ≤ r; linarith) hs_half hp.1.1 (by linarith [hp.1.2]) hp.2.1 hp.2.2
      _ = (unitSquareMeasure C2).toReal * Real.exp (-(m : ℝ) * (Real.pi / 16) * r ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]; congr 2; simp only [s]; ring
      _ ≤ r * Real.exp (-(m : ℝ) * (Real.pi / 16) * r ^ 2) :=
          mul_le_mul_of_nonneg_right hC2_vol (Real.exp_pos _).le
  have hC1 : ∫ p in C1, condLeftmost m r p ∂unitSquareMeasure ≤ 2 / ((m : ℝ) * r) := by
    have hC1_in : C1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      fun p ⟨⟨h1, h2⟩, hy⟩ => ⟨⟨h1, (h2.le.trans hs_half).trans (by norm_num)⟩, hy⟩
    have h1d : IntegrableOn (fun x : ℝ => Real.exp (-(m : ℝ) * s * x)) (Ico 0 s) volume :=
      (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hprod_int : IntegrableOn (fun p : Point => Real.exp (-(m : ℝ) * s * p.1)) C1 volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h : Integrable (fun p : Point => Real.exp (-(m : ℝ) * s * p.1) * (1 : ℝ))
          ((volume.restrict (Ico 0 s)).prod (volume.restrict (Icc 0 1))) :=
        h1d.mul_prod (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
      simpa using h
    calc ∫ p in C1, condLeftmost m r p ∂unitSquareMeasure
        = ∫ p in C1, condLeftmost m r p ∂volume := by
          rw [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hC1m,
            inter_eq_self_of_subset_left hC1_in]
      _ ≤ ∫ p in C1, Real.exp (-(m : ℝ) * s * p.1) ∂volume :=
          setIntegral_mono_on (by
              have htmp : IntegrableOn (fun p : Point => condLeftmost m r p) C1 unitSquareMeasure := hint_c.integrableOn
              unfold IntegrableOn at htmp ⊢
              rwa [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hC1m,
                inter_eq_self_of_subset_left hC1_in] at htmp)
            hprod_int hC1m
            fun p hp => by
              have := condLeftmost_leftRect_le m hs hsr hs_half hp.1.1 hp.1.2.le hp.2.1 hp.2.2
              simpa [mul_assoc, mul_comm, mul_left_comm] using this
      _ = (∫ x in Ico 0 s, Real.exp (-(m : ℝ) * s * x)) * (∫ _y in Icc (0 : ℝ) 1, (1 : ℝ)) := by
          have h := setIntegral_prod_mul (μ := volume) (ν := volume)
            (f := fun x : ℝ => Real.exp (-(m : ℝ) * s * x))
            (g := fun _ : ℝ => (1 : ℝ)) (Ico 0 s) (Icc 0 1)
          rw [Measure.volume_eq_prod]; simpa only [mul_one] using h
      _ = ∫ x in Ico 0 s, Real.exp (-(m : ℝ) * s * x) := by
          simp [measureReal_def, Real.volume_Icc]
      _ ≤ ∫ x in Icc 0 s, Real.exp (-(m : ℝ) * s * x) :=
          setIntegral_mono_set ((by fun_prop : Continuous _).integrableOn_Icc)
            (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall Ico_subset_Icc_self)
      _ ≤ 1 / ((m : ℝ) * s) := by
          simpa only [neg_mul] using integral_exp_neg_le (mul_pos hmR hs) hs.le
      _ = 2 / ((m : ℝ) * r) := by simp only [s]; field_simp [hmR.ne', hr.ne']
  linarith

lemma probLeftmost_large_le (m : ℕ) (hm : 0 < m) {r : ℝ} (hr_lo : 1 / 2 ≤ r) :
    ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure ≤
      Real.exp (-(m : ℝ) * (Real.pi / 36)) + 3 / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let s : ℝ := 1 / 3
  have hs : 0 < s := by norm_num
  have hsr : s * Real.sqrt 2 ≤ r := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    change (1 / 3 : ℝ) * Real.sqrt 2 ≤ r; nlinarith
  have hs_le_r : s ≤ r := by change (1 : ℝ) / 3 ≤ r; linarith
  have hs_half : s ≤ 1 / 2 := by change (1 : ℝ) / 3 ≤ 1 / 2; norm_num
  let C1 : Set Point := Ico 0 s ×ˢ Icc 0 1
  let C2 : Set Point := Icc s 1 ×ˢ Icc 0 1
  have hC1m : MeasurableSet C1 := measurableSet_Ico.prod measurableSet_Icc
  have hC2m : MeasurableSet C2 := measurableSet_Icc.prod measurableSet_Icc
  have hint_c : Integrable (fun p : Point => condLeftmost m r p) unitSquareMeasure :=
    Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
      (measurable_condLeftmost m r).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (condLeftmost_nonneg m r p)]; exact condLeftmost_le_one m r p)
  have hcov : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ C2 ∪ C1 := by
    intro p ⟨⟨hx0, hx1⟩, hy⟩
    by_cases hxs : p.1 < s
    · exact Or.inr ⟨⟨hx0, hxs⟩, hy⟩
    · exact Or.inl ⟨⟨not_lt.mp hxs, hx1⟩, hy⟩
  have htot : ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure ≤
      (∫ p in C2, condLeftmost m r p ∂unitSquareMeasure) +
      (∫ p in C1, condLeftmost m r p ∂unitSquareMeasure) := by
    have hsq_eq : ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure =
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, condLeftmost m r p ∂unitSquareMeasure := by
      conv_lhs => rw [← setIntegral_univ]
      rw [unitSquareMeasure_eq_restrict, Measure.restrict_univ,
        Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc), inter_self]
    have h1 := setIntegral_mono_set (hint_c.integrableOn (s := C2 ∪ C1))
      (ae_of_all _ fun p => condLeftmost_nonneg m r p) (Eventually.of_forall hcov)
    have h2 := setIntegral_union_le (s := C2) (t := C1)
      (ae_of_all _ fun p => condLeftmost_nonneg m r p) hint_c.integrableOn hint_c.integrableOn
      hC2m hC1m
    linarith [hsq_eq, h1, h2]
  have hC2 : ∫ p in C2, condLeftmost m r p ∂unitSquareMeasure ≤ Real.exp (-(m : ℝ) * (Real.pi / 36)) := by
    calc ∫ p in C2, condLeftmost m r p ∂unitSquareMeasure
        ≤ ∫ _p in C2, Real.exp (-(m : ℝ) * (Real.pi / 4) * s ^ 2) ∂unitSquareMeasure :=
          setIntegral_mono_on hint_c.integrableOn (integrableOn_const (measure_ne_top _ _)) hC2m
            fun p hp => condLeftmost_quarterDisk_le m hs hs_le_r hs_half hp.1.1 hp.1.2 hp.2.1 hp.2.2
      _ = (unitSquareMeasure C2).toReal * Real.exp (-(m : ℝ) * (Real.pi / 36)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]; congr 2; simp only [s]; ring
      _ ≤ 1 * Real.exp (-(m : ℝ) * (Real.pi / 36)) :=
          mul_le_mul_of_nonneg_right (unitSquareMeasure_toReal_le_one C2) (Real.exp_pos _).le
      _ = _ := one_mul _
  have hC1 : ∫ p in C1, condLeftmost m r p ∂unitSquareMeasure ≤ 3 / (m : ℝ) := by
    have hC1_in : C1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      fun p ⟨⟨h1, h2⟩, hy⟩ => ⟨⟨h1, (h2.le.trans hs_half).trans (by norm_num)⟩, hy⟩
    have h1d : IntegrableOn (fun x : ℝ => Real.exp (-(m : ℝ) * s * x)) (Ico 0 s) volume :=
      (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hprod_int : IntegrableOn (fun p : Point => Real.exp (-(m : ℝ) * s * p.1)) C1 volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h : Integrable (fun p : Point => Real.exp (-(m : ℝ) * s * p.1) * (1 : ℝ))
          ((volume.restrict (Ico 0 s)).prod (volume.restrict (Icc 0 1))) :=
        h1d.mul_prod (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
      simpa using h
    calc ∫ p in C1, condLeftmost m r p ∂unitSquareMeasure
        = ∫ p in C1, condLeftmost m r p ∂volume := by
          rw [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hC1m,
            inter_eq_self_of_subset_left hC1_in]
      _ ≤ ∫ p in C1, Real.exp (-(m : ℝ) * s * p.1) ∂volume :=
          setIntegral_mono_on (by
              have htmp : IntegrableOn (fun p : Point => condLeftmost m r p) C1 unitSquareMeasure := hint_c.integrableOn
              unfold IntegrableOn at htmp ⊢
              rwa [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hC1m,
                inter_eq_self_of_subset_left hC1_in] at htmp)
            hprod_int hC1m
            fun p hp => by
              have := condLeftmost_leftRect_le m hs hsr hs_half hp.1.1 hp.1.2.le hp.2.1 hp.2.2
              simpa [mul_assoc, mul_comm, mul_left_comm] using this
      _ = ∫ x in Ico 0 s, Real.exp (-(m : ℝ) * s * x) := by
          have h := setIntegral_prod_mul (μ := volume) (ν := volume)
            (f := fun x : ℝ => Real.exp (-(m : ℝ) * s * x))
            (g := fun _ : ℝ => (1 : ℝ)) (Ico 0 s) (Icc 0 1)
          rw [Measure.volume_eq_prod]; simpa only [mul_one, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 by norm_num)] using h
      _ ≤ ∫ x in Icc 0 s, Real.exp (-(m : ℝ) * s * x) :=
          setIntegral_mono_set ((by fun_prop : Continuous _).integrableOn_Icc)
            (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall Ico_subset_Icc_self)
      _ ≤ 1 / ((m : ℝ) * s) := by
          simpa only [neg_mul] using integral_exp_neg_le (mul_pos hmR hs) hs.le
      _ = 3 / (m : ℝ) := by simp only [s]; field_simp [hmR.ne']
  linarith

private lemma probLeftmost_small_le (m : ℕ) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure ≤
      finW1Pair m (r ^ 2) cells + 8 * r := by
  let I : Set Point := Icc (2 * r) (1 - 2 * r) ×ˢ Icc (2 * r) (1 - 2 * r)
  let B : Set Point := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ I
  have hIm : MeasurableSet I := measurableSet_Icc.prod measurableSet_Icc
  have hBm : MeasurableSet B := (measurableSet_Icc.prod measurableSet_Icc).diff hIm
  have hI_sub : I ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hint_c : Integrable (fun p : Point => condLeftmost m r p) unitSquareMeasure :=
    Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
      (measurable_condLeftmost m r).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (condLeftmost_nonneg m r p)]; exact condLeftmost_le_one m r p)
  have hsplit : ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure =
      (∫ p in I, condLeftmost m r p ∂unitSquareMeasure) +
      (∫ p in B, condLeftmost m r p ∂unitSquareMeasure) := by
    have hu : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = I ∪ B := by
      ext p; simp only [B, mem_union, Set.mem_sdiff]
      exact ⟨fun h => by by_cases hi : p ∈ I <;> [exact Or.inl hi; exact Or.inr ⟨h, hi⟩],
        fun h => h.elim (fun hi => hI_sub hi) (fun hb => hb.1)⟩
    have hd : Disjoint I B := Set.disjoint_left.mpr fun _ hi hb => hb.2 hi
    have hsq_eq : ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure =
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, condLeftmost m r p ∂volume := by
      conv_lhs => rw [← setIntegral_univ]
      rw [unitSquareMeasure_eq_restrict, Measure.restrict_univ]
    rw [hsq_eq, hu]
    have hI_int : IntegrableOn (fun p : Point => condLeftmost m r p) I unitSquareMeasure := hint_c.integrableOn
    have hB_int : IntegrableOn (fun p : Point => condLeftmost m r p) B unitSquareMeasure := hint_c.integrableOn
    have hI_v : IntegrableOn (fun p : Point => condLeftmost m r p) I volume := by
      unfold IntegrableOn at hI_int ⊢
      rwa [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hIm,
        inter_eq_self_of_subset_left hI_sub] at hI_int
    have hB_v : IntegrableOn (fun p : Point => condLeftmost m r p) B volume := by
      unfold IntegrableOn at hB_int ⊢
      rwa [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hBm,
        inter_eq_self_of_subset_left sdiff_subset] at hB_int
    have h1 := setIntegral_union hd hBm hI_v hB_v
    rw [h1]
    have hEqI : ∫ p in I, condLeftmost m r p ∂volume = ∫ p in I, condLeftmost m r p ∂unitSquareMeasure := by
      rw [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hIm, inter_eq_self_of_subset_left hI_sub]
    have hEqB : ∫ p in B, condLeftmost m r p ∂volume = ∫ p in B, condLeftmost m r p ∂unitSquareMeasure := by
      rw [unitSquareMeasure_eq_restrict, Measure.restrict_restrict hBm, inter_eq_self_of_subset_left sdiff_subset]
    rw [hEqI, hEqB]
  have hI_bd : ∫ p in I, condLeftmost m r p ∂unitSquareMeasure ≤ finW1Pair m (r ^ 2) cells := by
    calc ∫ p in I, condLeftmost m r p ∂unitSquareMeasure
        ≤ ∫ _p in I, finW1Pair m (r ^ 2) cells ∂unitSquareMeasure :=
          setIntegral_mono_on hint_c.integrableOn (integrableOn_const (measure_ne_top _ _)) hIm
            fun p hp => (condLeftmost_interior_le m hr hp).1
      _ = (unitSquareMeasure I).toReal * finW1Pair m (r ^ 2) cells := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ 1 * finW1Pair m (r ^ 2) cells := by
          have hnn : 0 ≤ finW1Pair m (r ^ 2) cells := by
            let p0 : Point := (1 / 2, 1 / 2)
            have hp0 : p0 ∈ I := ⟨⟨by change 2 * r ≤ 1 / 2; linarith, by change 1 / 2 ≤ 1 - 2 * r; linarith⟩, ⟨by change 2 * r ≤ 1 / 2; linarith, by change 1 / 2 ≤ 1 - 2 * r; linarith⟩⟩
            exact (condLeftmost_nonneg m r p0).trans (condLeftmost_interior_le m hr hp0).1
          exact mul_le_mul_of_nonneg_right (unitSquareMeasure_toReal_le_one I) hnn
      _ = _ := one_mul _
  have hB_vol : (unitSquareMeasure B).toReal ≤ 8 * r := by
    rw [unitSquareMeasure_of_subset sdiff_subset,
      measure_sdiff hI_sub hIm.nullMeasurableSet (by
        change volume (Icc (2 * r) (1 - 2 * r) ×ˢ Icc (2 * r) (1 - 2 * r)) ≠ ⊤
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    have hsq : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
    have hI_v : volume I = ENNReal.ofReal ((1 - 4 * r) ^ 2) := by
      simp only [I, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    rw [hsq, hI_v, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (by nlinarith)) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (sq_nonneg _)]
    nlinarith
  have hB_bd : ∫ p in B, condLeftmost m r p ∂unitSquareMeasure ≤ 8 * r := by
    calc ∫ p in B, condLeftmost m r p ∂unitSquareMeasure
        ≤ ∫ _p in B, (1 : ℝ) ∂unitSquareMeasure :=
          setIntegral_mono_on hint_c.integrableOn (integrableOn_const (measure_ne_top _ _)) hBm
            fun p _ => condLeftmost_le_one m r p
      _ = (unitSquareMeasure B).toReal := by simp [measureReal_def]
      _ ≤ 8 * r := hB_vol
  linarith


private lemma ae_distinct_x (n : ℕ) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin n => unitSquareMeasure),
      ∀ a b : Fin n, a ≠ b → (X a).1 ≠ (X b).1 := by
  let μn := Measure.pi fun _ : Fin n => unitSquareMeasure
  rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
  by_cases hab : a = b
  · exact ae_of_all _ fun _ h => absurd hab h
  ·
    have hzero : μn {X : Fin n → Point | (X a).1 = (X b).1} = 0 := by
      cases n with
      | zero => exact Fin.elim0 a
      | succ m =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Point) a
        have hmp : MeasurePreserving e μn
            (unitSquareMeasure.prod (Measure.pi fun _ : Fin m => unitSquareMeasure)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitSquareMeasure) a
        obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
        have hpre : {X : Fin (m + 1) → Point | (X a).1 = (X b).1} =
            e ⁻¹' {z : Point × (Fin m → Point) | z.1.1 = (z.2 b').1} := by
          ext X; simp [e, ← hb', Fin.insertNthEquiv, Fin.removeNth]
        have hm_eq : MeasurableSet {z : Point × (Fin m → Point) | z.1.1 = (z.2 b').1} :=
          measurableSet_eq_fun (measurable_fst.comp measurable_fst)
            (measurable_fst.comp ((measurable_pi_apply b').comp measurable_snd))
        rw [hpre, hmp.measure_preimage hm_eq.nullMeasurableSet,
          Measure.prod_apply_symm hm_eq]
        have hslice : ∀ Y : Fin m → Point,
            unitSquareMeasure {p : Point | p.1 = (Y b').1} = 0 := by
          intro Y
          have hset : {p : Point | p.1 = (Y b').1} = {(Y b').1} ×ˢ (univ : Set ℝ) := by ext; simp
          rw [hset, unitSquareMeasure, Measure.prod_prod]
          have h1 : (volume.restrict (Icc (0 : ℝ) 1)) {(Y b').1} = 0 := by
            rw [Measure.restrict_apply (measurableSet_singleton _)]
            exact measure_mono_null inter_subset_left Real.volume_singleton
          rw [h1, zero_mul]
        have hzero_f : ∀ y : Fin m → Point, unitSquareMeasure ((fun x => (x, y)) ⁻¹' {z : Point × (Fin m → Point) | z.1.1 = (z.2 b').1}) = 0 := fun y => hslice y
        simp_rw [hzero_f, lintegral_zero]
    exact mem_ae_iff.mpr (by convert hzero using 2; ext X; simp [hab])

private lemma measurePreserving_swap_pi {n : ℕ} (i j : Fin n) :
    MeasurePreserving (fun X : Fin n → Point => X ∘ Equiv.swap i j)
      (Measure.pi fun _ : Fin n => unitSquareMeasure)
      (Measure.pi fun _ : Fin n => unitSquareMeasure) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => unitSquareMeasure) (Equiv.swap i j)
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point) (Equiv.swap i j) : (Fin n → Point) → (Fin n → Point)) =
      fun X => X ∘ Equiv.swap i j := by
    funext X k
    have h2 : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point) (Equiv.swap i j)) X k =
        X ((Equiv.swap i j).symm k) := by
      have hswap := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Point) (Equiv.swap i j) X ((Equiv.swap i j).symm k)
      simp only [Equiv.apply_symm_apply] at hswap
      simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.symm_swap] using hswap
    rw [h2, Equiv.symm_swap]; rfl
  rwa [heq] at h

private lemma prob_leftmost_zero_eq (m : ℕ) (r : ℝ) :
    ((Measure.pi fun _ : Fin (m + 1) => unitSquareMeasure)
      {X : Fin (m + 1) → Point | isLeftmost X r 0}).toReal =
    ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure := by
  let μn := Measure.pi fun _ : Fin (m + 1) => unitSquareMeasure
  let μm := Measure.pi fun _ : Fin m => unitSquareMeasure
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Point) 0
  have hmp : MeasurePreserving e μn (unitSquareMeasure.prod μm) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitSquareMeasure) 0
  have hpre : {X : Fin (m + 1) → Point | isLeftmost X r 0} =
      e ⁻¹' {z : Point × (Fin m → Point) | isLeftmost (Fin.cons z.1 z.2) r 0} := by
    ext X
    simp only [mem_preimage, mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_apply]
    have hcons : Fin.cons ((Fin.insertNthEquiv (fun _ => Point) 0).symm X).1
        ((Fin.insertNthEquiv (fun _ => Point) 0).symm X).2 = X := by
      simp [Fin.insertNthEquiv]
    rw [hcons]
  have hm_ev : MeasurableSet {z : Point × (Fin m → Point) | isLeftmost (Fin.cons z.1 z.2) r 0} := by
    have hcons : Continuous (fun z : Point × (Fin m → Point) => (Fin.cons z.1 z.2 : Fin (m + 1) → Point)) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ i
      · exact continuous_fst
      · intro j; exact (continuous_apply j).comp continuous_snd
    exact (hcons.measurable.prodMk measurable_const) (measurableSet_isLeftmost (n := m + 1) 0)
  rw [hpre, hmp.measure_preimage hm_ev.nullMeasurableSet, Measure.prod_apply hm_ev]
  have hlint : ∫⁻ p : Point, μm (Prod.mk p ⁻¹' {z | isLeftmost (Fin.cons z.1 z.2) r 0}) ∂unitSquareMeasure =
      ∫⁻ p : Point, ENNReal.ofReal (condLeftmost m r p) ∂unitSquareMeasure := by
    congr 1; ext p
    unfold condLeftmost
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [hlint]
  have hint : Integrable (fun p : Point => condLeftmost m r p) unitSquareMeasure :=
    Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
      (measurable_condLeftmost m r).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (condLeftmost_nonneg m r p)]; exact condLeftmost_le_one m r p)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p => condLeftmost_nonneg m r p),
    ENNReal.toReal_ofReal (integral_nonneg fun p => condLeftmost_nonneg m r p)]

theorem expectedMSTLength_div_sqrt_le (m : ℕ) :
    expectedMSTLength (m + 1) / Real.sqrt (m + 1 : ℝ) ≤
      ∫ u in Ioc (0 : ℝ) (Real.sqrt (2 * (m + 1 : ℝ))),
        ∫ p : Point, condLeftmost m (u / Real.sqrt (m + 1 : ℝ)) p ∂unitSquareMeasure := by
  let n := m + 1
  have hn_pos : 0 < n := Nat.succ_pos m
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hnR
  let μn := Measure.pi fun _ : Fin n => unitSquareMeasure
  have : IsProbabilityMeasure μn := Measure.pi.instIsProbabilityMeasure _
  have hX_ae : ∀ᵐ X ∂μn, ∀ i : Fin n, X i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have h1 : (unitSquareMeasure ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ)) = 0 := by
      rw [unitSquareMeasure_eq_restrict, Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc)]
      simp
    have h2 : μn ((fun X : Fin n → Point => X i) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ) = 0 := by
      have hms : MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ) :=
        (measurableSet_Icc.prod measurableSet_Icc).compl
      have hm := (measurePreserving_eval (fun _ : Fin n => unitSquareMeasure) i).measure_preimage
        hms.nullMeasurableSet
      exact hm.trans h1
    exact mem_ae_iff.mpr (by convert h2 using 2; ext X; simp)
  have hint_mst : Integrable (fun X : Fin n → Point => mstLength n X) μn :=
    Integrable.mono' (g := fun _ => (n : ℝ) * Real.sqrt 2) (integrable_const _)
      (measurable_mstLength hn_pos).aestronglyMeasurable
      (hX_ae.mono fun X hX => by
        rw [Real.norm_of_nonneg (mstLength_nonneg hn_pos X)]
        exact mstLength_le_const hn_pos X hX)
  have hterm_int : ∀ i : Fin n,
      Integrable (fun X : Fin n → Point =>
        ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume) μn := by
    intro i
    have hf_m : Measurable (fun z : (Fin n → Point) × ℝ =>
        if isLeftmost z.1 z.2 i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_isLeftmost i) measurable_const measurable_const
    have hν_fin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (Real.sqrt 2))) :=
      ⟨by simp⟩
    have hf_int : Integrable (fun z : (Fin n → Point) × ℝ =>
        if isLeftmost z.1 z.2 i then (1 : ℝ) else 0)
        (μn.prod (volume.restrict (Ioc (0 : ℝ) (Real.sqrt 2)))) :=
      Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
        hf_m.aestronglyMeasurable (ae_of_all _ fun z => by split_ifs <;> simp)
    exact hf_int.integral_prod_left
  have hsymm : ∀ i : Fin n,
      (∫ X : Fin n → Point, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
          (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume ∂μn) =
      ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
        (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume := by
    intro i
    have hf_m : Measurable (fun z : (Fin n → Point) × ℝ =>
        if isLeftmost z.1 z.2 i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_isLeftmost i) measurable_const measurable_const
    have hν_fin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (Real.sqrt 2))) :=
      ⟨by simp⟩
    have hf_int : Integrable (fun z : (Fin n → Point) × ℝ =>
        if isLeftmost z.1 z.2 i then (1 : ℝ) else 0)
        (μn.prod (volume.restrict (Ioc (0 : ℝ) (Real.sqrt 2)))) :=
      Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
        hf_m.aestronglyMeasurable (ae_of_all _ fun z => by split_ifs <;> simp)
    rw [integral_integral_swap hf_int]
    congr 1; ext r
    have hmi : MeasurableSet {X : Fin n → Point | isLeftmost X r i} :=
      (measurable_id.prodMk measurable_const) (measurableSet_isLeftmost i)
    have hprob_i : (∫ X : Fin n → Point, (if isLeftmost X r i then (1 : ℝ) else 0) ∂μn) =
        (μn {X : Fin n → Point | isLeftmost X r i}).toReal := by
      have heq : (fun X : Fin n → Point => if isLeftmost X r i then (1 : ℝ) else 0) =
          Set.indicator {X | isLeftmost X r i} (fun _ => (1 : ℝ)) := by ext X; simp [Set.indicator]
      rw [heq, integral_indicator hmi, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [hprob_i, ← prob_leftmost_zero_eq m r]
    congr 1
    let σ := Equiv.swap (0 : Fin n) i
    have hmp := measurePreserving_swap_pi (0 : Fin n) i
    have hdiff_null : ∀ X : Fin n → Point, (∀ a b : Fin n, a ≠ b → (X a).1 ≠ (X b).1) →
        (isLeftmost (X ∘ σ) r 0 ↔ isLeftmost X r i) := by
      intro X hdist
      have hreach_swap : ∀ a b : Fin n,
          (threshGraph (X ∘ σ) r).Reachable a b ↔ (threshGraph X r).Reachable (σ a) (σ b) := by
        intro a b
        have hadj : ∀ x y, (threshGraph (X ∘ σ) r).Adj x y ↔ (threshGraph X r).Adj (σ x) (σ y) := by
          intro x y; simp [threshGraph]
        constructor
        · rintro ⟨w⟩; induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih => exact (SimpleGraph.Adj.reachable ((hadj _ _).mp h)).trans ih
        · intro h
          have hwalk : ∀ x y : Fin n, (threshGraph X r).Reachable x y →
              (threshGraph (X ∘ σ) r).Reachable (σ x) (σ y) := by
            intro x y hxy; rcases hxy with ⟨w⟩
            induction w with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ih =>
              refine (SimpleGraph.Adj.reachable ?_).trans ih
              simp only [threshGraph, Function.comp_apply] at hxy ⊢
              exact ⟨σ.injective.ne hxy.1, by simpa [σ, Equiv.swap_apply_self] using hxy.2⟩
          simpa [σ, Equiv.swap_apply_self] using hwalk (σ a) (σ b) h
      constructor
      · intro h j hj
        have h1 := h (σ j) (by rw [hreach_swap]; simpa [σ, Equiv.swap_apply_self] using hj)
        rcases h1 with hlt | ⟨heq, _⟩
        · exact Or.inl (by simpa [σ, Equiv.swap_apply_self] using hlt)
        · have heq' : (X i).1 = (X j).1 := by simpa [σ, Equiv.swap_apply_self] using heq
          have hij : i = j := by by_contra hne; exact hdist i j hne heq'
          exact Or.inr ⟨heq', hij.le⟩
      · intro h j hj
        have h1 := h (σ j) (by simpa [σ, Equiv.swap_apply_self] using (hreach_swap 0 j).mp hj)
        rcases h1 with hlt | ⟨heq, _⟩
        · exact Or.inl (by simpa [σ, Equiv.swap_apply_self] using hlt)
        · have heq' : (X i).1 = (X (σ j)).1 := heq
          have h0j : (0 : Fin n) = j := by
            by_contra hne
            have : i ≠ σ j := fun he => hne (by
              have := congr_arg σ he; simpa [σ, Equiv.swap_apply_self] using this)
            exact hdist i (σ j) this heq'
          exact Or.inr ⟨by simpa [σ, Equiv.swap_apply_self] using heq', h0j.le⟩
    have hae_eq : ({X : Fin n → Point | isLeftmost X r i} : Set _) =ᵐ[μn]
        ((fun X : Fin n → Point => X ∘ σ) ⁻¹' {X | isLeftmost X r 0}) :=
      (ae_distinct_x n).mono fun X hX => show X ∈ {X | isLeftmost X r i} ↔ X ∈ (fun X : Fin n → Point => X ∘ σ) ⁻¹' {X | isLeftmost X r 0} from (hdiff_null X hX).symm
    have hm0 : MeasurableSet {X : Fin n → Point | isLeftmost X r 0} :=
      (measurable_id.prodMk measurable_const) (measurableSet_isLeftmost 0)
    rw [measure_congr hae_eq, hmp.measure_preimage hm0.nullMeasurableSet]
  have hsum_int : ∀ (S : Finset (Fin n)),
      Integrable (fun X : Fin n → Point => ∑ i ∈ S,
        ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume) μn ∧
      (∫ X : Fin n → Point, ∑ i ∈ S,
        ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume ∂μn) =
      ∑ i ∈ S, ∫ X : Fin n → Point,
        ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume ∂μn := by
    intro S
    induction S using Finset.cons_induction with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | cons a s ha ih =>
      have hadd : Integrable
          ((fun X : Fin n → Point => ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
              (if isLeftmost X r a then (1 : ℝ) else 0) ∂volume) +
           (fun X : Fin n → Point => ∑ i ∈ s, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
              (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume)) μn := (hterm_int a).add ih.1
      refine ⟨hadd.congr (ae_of_all _ fun X => by simp only [Pi.add_apply, Finset.sum_cons]), ?_⟩
      simp only [Finset.sum_cons]
      rw [integral_add (hterm_int a) ih.1, ih.2]
  have h1 : expectedMSTLength n ≤
      (n : ℝ) * ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
        (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume := by
    unfold expectedMSTLength
    calc ∫ X : Fin n → Point, mstLength n X ∂μn
        ≤ ∫ X : Fin n → Point, ∑ i : Fin n,
            ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume ∂μn :=
          integral_mono_ae hint_mst (hsum_int Finset.univ).1
            (hX_ae.mono fun X hX => mstLength_le_sum_integral_leftmost hn_pos X hX)
      _ = ∑ i : Fin n, ∫ X : Fin n → Point,
            ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ∂volume ∂μn :=
          (hsum_int Finset.univ).2
      _ = ∑ _i : Fin n, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
            (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume :=
          Finset.sum_congr rfl fun i _ => hsymm i
      _ = (n : ℝ) * ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
            (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcov : ∫ u in Ioc (0 : ℝ) (Real.sqrt (2 * (n : ℝ))),
        (∫ p : Point, condLeftmost m (u / Real.sqrt (n : ℝ)) p ∂unitSquareMeasure) ∂volume =
      Real.sqrt (n : ℝ) * ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
        (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume := by
    have h1' : ∫ u in (0 : ℝ)..Real.sqrt (2 * (n : ℝ)),
        (∫ p : Point, condLeftmost m (u / Real.sqrt (n : ℝ)) p ∂unitSquareMeasure) =
      Real.sqrt (n : ℝ) * ∫ r in (0 : ℝ)..Real.sqrt 2,
        (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) := by
      have := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := Real.sqrt (2 * (n : ℝ)))
        (f := fun r : ℝ => ∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) hsqn.ne'
      rw [zero_div, show Real.sqrt (2 * (n : ℝ)) / Real.sqrt (n : ℝ) = Real.sqrt 2 by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel_right₀ _ hsqn.ne']] at this
      simpa [smul_eq_mul] using this
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
      intervalIntegral.integral_of_le (Real.sqrt_nonneg _)] at h1'
    exact h1'
  have hn_cast : ((m : ℝ) + 1) = (n : ℝ) := by simp [n]
  rw [hn_cast, div_le_iff₀ hsqn]
  calc expectedMSTLength n
      ≤ (n : ℝ) * ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
          (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume := h1
    _ = (Real.sqrt (n : ℝ) * ∫ r in Ioc (0 : ℝ) (Real.sqrt 2),
          (∫ p : Point, condLeftmost m r p ∂unitSquareMeasure) ∂volume) * Real.sqrt (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR.le
        calc (n : ℝ) * _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * _ := by rw [hsq]
          _ = _ := by ring
    _ = _ := by rw [← hcov]

theorem limsup_expectedMSTLength_div_sqrt_le :
    limsup (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) atTop ≤
      (∫ u in (0 : ℝ)..4, Real.exp (-Real.pi * u ^ 2 / 2) * (w1Real cells (u ^ 2)) ^ 2) +
      ∫ u in Ioi (4 : ℝ), Real.exp (-Real.pi * u ^ 2 / 2) := by
  let P : ℕ → ℝ → ℝ := fun n u =>
    ∫ p : Point, condLeftmost (n - 1) (u / Real.sqrt (n : ℝ)) p ∂unitSquareMeasure
  let rhs : ℕ → ℝ := fun n =>
    (∫ u in Ioc (0 : ℝ) 4, finW1Pair (n - 1) (u ^ 2 / (n : ℝ)) cells) +
    64 / Real.sqrt (n : ℝ) +
    (∫ u in Ioi (4 : ℝ), Real.exp (-((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u ^ 2 / 2)) +
    (3 / Real.sqrt (n : ℝ)) * (16 / Real.pi) +
    (2 * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (Real.sqrt (n : ℝ))) +
    Real.sqrt (2 * (n : ℝ)) * (36 / (((n - 1 : ℕ) : ℝ) * Real.pi) + 3 / ((n - 1 : ℕ) : ℝ))
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      expectedMSTLength n / Real.sqrt (n : ℝ) ≤ rhs n := by
    filter_upwards [eventually_ge_atTop 256] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hnR : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hsqn : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos_of_pos hnR
    have hsqn_ge : (16 : ℝ) ≤ Real.sqrt (m + 1 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (show 256 ≤ m + 1 by omega)
    have hsq2n_ge : Real.sqrt (m + 1 : ℝ) / 2 ≤ Real.sqrt (2 * (m + 1 : ℝ)) := by
      have : Real.sqrt (m + 1 : ℝ) ≤ Real.sqrt (2 * (m + 1 : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    have h4_le_half : (4 : ℝ) ≤ Real.sqrt (m + 1 : ℝ) / 2 := by linarith
    have hm_pos : 0 < m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hP_int : ∀ a b : ℝ, IntegrableOn (P (m + 1)) (Ioc a b) volume := by
      intro a b
      have hmeas_P : Measurable (P (m + 1)) := by
        have hm_ev : MeasurableSet {z : (ℝ × Point) × (Fin m → Point) |
            isLeftmost (Fin.cons z.1.2 z.2) (z.1.1 / Real.sqrt (m + 1 : ℝ)) 0} := by
          have hcons : Continuous (fun z : (ℝ × Point) × (Fin m → Point) =>
              (Fin.cons z.1.2 z.2 : Fin (m + 1) → Point)) := by
            refine continuous_pi fun i => ?_
            refine Fin.cases ?_ ?_ i
            · exact continuous_snd.comp continuous_fst
            · intro j; exact (continuous_apply j).comp continuous_snd
          have hr_c : Continuous (fun z : (ℝ × Point) × (Fin m → Point) =>
              z.1.1 / Real.sqrt (m + 1 : ℝ)) := (continuous_fst.comp continuous_fst).div_const _
          exact (hcons.measurable.prodMk hr_c.measurable) (measurableSet_isLeftmost (n := m + 1) 0)
        have hsm : StronglyMeasurable (fun u : ℝ => ∫ p : Point,
            ((Measure.pi fun _ : Fin m => unitSquareMeasure)
              {Y : Fin m → Point | isLeftmost (Fin.cons p Y) (u / Real.sqrt (m + 1 : ℝ)) 0}).toReal
              ∂unitSquareMeasure) :=
          (measurable_measure_prodMk_left hm_ev).ennreal_toReal.stronglyMeasurable.integral_prod_right'
        have heq_f : P (m + 1) = fun u => ∫ p : Point, ((Measure.pi fun _ : Fin m => unitSquareMeasure) {Y : Fin m → Point | isLeftmost (Fin.cons p Y) (u / Real.sqrt (m + 1 : ℝ)) 0}).toReal ∂unitSquareMeasure := by
          funext u
          change ∫ p : Point, condLeftmost m (u / Real.sqrt ((m + 1 : ℕ) : ℝ)) p ∂unitSquareMeasure = _
          simp only [condLeftmost, Nat.cast_add, Nat.cast_one]
        rw [heq_f]; exact hsm.measurable
      exact Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const measure_Ioc_lt_top.ne)
        hmeas_P.aestronglyMeasurable
        (ae_of_all _ fun u => by
          rw [Real.norm_of_nonneg (integral_nonneg fun p => condLeftmost_nonneg _ _ p)]
          calc P (m + 1) u ≤ ∫ _p : Point, (1 : ℝ) ∂unitSquareMeasure :=
                integral_mono
                  (Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
                    (measurable_condLeftmost _ _).aestronglyMeasurable
                    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (condLeftmost_nonneg _ _ p)]; exact condLeftmost_le_one _ _ p))
                  (integrable_const 1) (fun p => condLeftmost_le_one _ _ p)
            _ = 1 := by simp)
    have hsplit_all :
        ∫ u in Ioc (0 : ℝ) (Real.sqrt (2 * (m + 1 : ℝ))), P (m + 1) u =
        (∫ u in Ioc (0 : ℝ) 4, P (m + 1) u) +
        (∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), P (m + 1) u) +
        (∫ u in Ioc (Real.sqrt (m + 1 : ℝ) / 2) (Real.sqrt (2 * (m + 1 : ℝ))), P (m + 1) u) := by
      have hu1 : Ioc (0 : ℝ) (Real.sqrt (2 * (m + 1 : ℝ))) =
          Ioc 0 (Real.sqrt (m + 1 : ℝ) / 2) ∪ Ioc (Real.sqrt (m + 1 : ℝ) / 2) (Real.sqrt (2 * (m + 1 : ℝ))) :=
        (Ioc_union_Ioc_eq_Ioc (by linarith) hsq2n_ge).symm
      have hu2 : Ioc (0 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2) =
          Ioc 0 4 ∪ Ioc 4 (Real.sqrt (m + 1 : ℝ) / 2) :=
        (Ioc_union_Ioc_eq_Ioc (by norm_num) h4_le_half).symm
      rw [hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hP_int _ _) (hP_int _ _),
        hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hP_int _ _) (hP_int _ _)]
    have hpart1 : ∫ u in Ioc (0 : ℝ) 4, P (m + 1) u ≤
        (∫ u in Ioc (0 : ℝ) 4, finW1Pair m (u ^ 2 / (m + 1 : ℝ)) cells) + 64 / Real.sqrt (m + 1 : ℝ) := by
      have hpw : ∀ u ∈ Ioc (0 : ℝ) 4,
          P (m + 1) u ≤ finW1Pair m (u ^ 2 / (m + 1 : ℝ)) cells + 8 * u / Real.sqrt (m + 1 : ℝ) := by
        intro u hu
        have h1 := probLeftmost_small_le m (div_pos hu.1 hsqn) (by
          rw [div_le_iff₀ hsqn]; linarith [hu.2])
        have hsq : (u / Real.sqrt (m + 1 : ℝ)) ^ 2 = u ^ 2 / (m + 1 : ℝ) := by
          rw [div_pow, Real.sq_sqrt hnR.le]
        rw [hsq] at h1; simpa only [P, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_assoc] using h1
      have hcont_f : Continuous (fun u : ℝ => finW1Pair m (u ^ 2 / (m + 1 : ℝ)) cells) := by
        have hct : ∀ (ls : List CellSpec) (b a : ℝ), Continuous (fun u : ℝ => finW1Term m (u ^ 2 / (m + 1 : ℝ)) b ls a) := by
          intro ls; induction ls with
          | nil => intro b a; simp only [finW1Term]; fun_prop
          | cons c r ih => intro b a; simp only [finW1Term]; exact ((by fun_prop : Continuous _).sub (by fun_prop : Continuous _)).add (ih b _)
        have hcg : ∀ (ls : List CellSpec) (a : ℝ), Continuous (fun u : ℝ => finW1PairGo m (u ^ 2 / (m + 1 : ℝ)) cells ls a) := by
          intro ls; induction ls with
          | nil => intro a; simp only [finW1PairGo]; exact hct cells _ 0
          | cons c r ih => intro a; simp only [finW1PairGo]; exact ((hct cells _ 0).sub (hct cells _ 0)).add (ih _)
        exact hcg cells 0
      have hi1 : IntegrableOn (fun u : ℝ => finW1Pair m (u ^ 2 / (m + 1 : ℝ)) cells) (Ioc 0 4) volume :=
        hcont_f.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun u : ℝ => 8 * u / Real.sqrt (m + 1 : ℝ)) (Ioc 0 4) volume :=
        (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hlin : ∫ u in Ioc (0 : ℝ) 4, (8 * u / Real.sqrt (m + 1 : ℝ)) = 64 / Real.sqrt (m + 1 : ℝ) := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
        simp only [div_eq_mul_inv]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          show (∫ u in (0 : ℝ)..4, u) = (4 ^ 2 - 0 ^ 2) / 2 from integral_id]
        ring
      calc ∫ u in Ioc (0 : ℝ) 4, P (m + 1) u
          ≤ ∫ u in Ioc (0 : ℝ) 4, (finW1Pair m (u ^ 2 / (m + 1 : ℝ)) cells + 8 * u / Real.sqrt (m + 1 : ℝ)) :=
            setIntegral_mono_on (hP_int _ _) (hi1.add hi2) measurableSet_Ioc hpw
        _ = (∫ u in Ioc (0 : ℝ) 4, finW1Pair m (u ^ 2 / (m + 1 : ℝ)) cells) +
            (∫ u in Ioc (0 : ℝ) 4, (8 * u / Real.sqrt (m + 1 : ℝ))) := integral_add hi1 hi2
        _ = _ := by rw [hlin]
    have hpart2 : ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), P (m + 1) u ≤
        (∫ u in Ioi (4 : ℝ), Real.exp (-(m : ℝ) / (m + 1 : ℝ) * Real.pi * u ^ 2 / 2)) +
        (3 / Real.sqrt (m + 1 : ℝ)) * (16 / Real.pi) +
        (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * (2 * Real.sqrt (Real.sqrt (m + 1 : ℝ))) := by
      let c1 : ℝ := (m : ℝ) / (m + 1 : ℝ) * Real.pi / 2
      let c2 : ℝ := (m : ℝ) / (m + 1 : ℝ) * Real.pi / 16
      have hc1 : 0 < c1 := by positivity
      have hc2 : 0 < c2 := by positivity
      have hpw : ∀ u ∈ Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2),
          P (m + 1) u ≤
            Real.exp (-c1 * u ^ 2) +
            (3 / Real.sqrt (m + 1 : ℝ)) * (u * Real.exp (-c2 * u ^ 2)) +
            (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * u⁻¹ := by
        intro u hu
        have h1 := probLeftmost_mid_le m hm_pos (r := u / Real.sqrt (m + 1 : ℝ)) (div_pos (by linarith [hu.1] : 0 < u) hsqn) (by
          rw [div_le_iff₀ hsqn]; linarith [hu.2])
        have hsq : (u / Real.sqrt (m + 1 : ℝ)) ^ 2 = u ^ 2 / (m + 1 : ℝ) := by
          rw [div_pow, Real.sq_sqrt hnR.le]
        have he1 : -(m : ℝ) * (Real.pi / 2) * (u / Real.sqrt (m + 1 : ℝ)) ^ 2 = -c1 * u ^ 2 := by
          rw [hsq]; simp only [c1]; ring
        have he2 : -(m : ℝ) * (Real.pi / 16) * (u / Real.sqrt (m + 1 : ℝ)) ^ 2 = -c2 * u ^ 2 := by
          rw [hsq]; simp only [c2]; ring
        have ht3 : 2 / ((m : ℝ) * (u / Real.sqrt (m + 1 : ℝ))) = (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * u⁻¹ := by
          have hu_ne : u ≠ 0 := by linarith [hu.1]
          field_simp [hmR.ne', hsqn.ne', hu_ne]
        rw [he1, he2, ht3] at h1
        have hPeq : P (m + 1) u = ∫ p : Point, condLeftmost m (u / Real.sqrt (m + 1 : ℝ)) p ∂unitSquareMeasure := by
          simp only [P, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        calc P (m + 1) u
            = ∫ p : Point, condLeftmost m (u / Real.sqrt (m + 1 : ℝ)) p ∂unitSquareMeasure := hPeq
          _ ≤ Real.exp (-c1 * u ^ 2) + 3 * (u / Real.sqrt (m + 1 : ℝ)) * Real.exp (-c2 * u ^ 2) +
                (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * u⁻¹ := h1
          _ = Real.exp (-c1 * u ^ 2) + (3 / Real.sqrt (m + 1 : ℝ)) * (u * Real.exp (-c2 * u ^ 2)) +
                (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * u⁻¹ := by ring
      have hI1 : IntegrableOn (fun u : ℝ => Real.exp (-c1 * u ^ 2)) (Ioi (4 : ℝ)) volume :=
        (integrableOn_exp_mul_Ioi (show -c1 < 0 by linarith) (4 : ℝ)).mono' (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (by
              have hu4 : (4 : ℝ) < u := Set.mem_Ioi.mp hu
              have hsq : u ≤ u ^ 2 := by calc u = u * 1 := (mul_one u).symm
                                            _ ≤ u * u := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                                            _ = u ^ 2 := (sq u).symm
              exact mul_le_mul_of_nonpos_left hsq (by linarith)))
      have hI2_int : IntegrableOn (fun u : ℝ => u * Real.exp (-c2 * u ^ 2)) (Ioi (0 : ℝ)) volume := by
        have h := integrableOn_rpow_mul_exp_neg_mul_sq hc2 (show (-1 : ℝ) < 1 by norm_num)
        exact h.congr_fun (fun u hu => by simp [Real.rpow_one]) measurableSet_Ioi
      have hI2_val : ∫ u in Ioi (0 : ℝ), (u * Real.exp (-c2 * u ^ 2)) ≤ 16 / Real.pi := by
        have hc2_ge : Real.pi / 32 ≤ c2 := by
          simp only [c2]
          have hhalf : (1 : ℝ) / 2 ≤ (m : ℝ) / (m + 1 : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hnR]
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            linarith
          have := mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le
          linarith
        have hpw2 : ∀ u ∈ Ioi (0 : ℝ), u * Real.exp (-c2 * u ^ 2) ≤ u * Real.exp (-(Real.pi / 32) * u ^ 2) :=
          fun u hu => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hc2_ge]) (sq_nonneg u))) (Set.mem_Ioi.mp hu).le
        have hdom : IntegrableOn (fun u : ℝ => u * Real.exp (-(Real.pi / 32) * u ^ 2)) (Ioi (0 : ℝ)) volume := by
          have h := integrableOn_rpow_mul_exp_neg_mul_sq (show 0 < Real.pi / 32 by positivity) (show (-1 : ℝ) < 1 by norm_num)
          exact h.congr_fun (fun u _ => by simp [Real.rpow_one]) measurableSet_Ioi
        have heval : ∫ u in Ioi (0 : ℝ), u * Real.exp (-(Real.pi / 32) * u ^ 2) = 16 / Real.pi := by
          have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -(16 / Real.pi) * Real.exp (-(Real.pi / 32) * x ^ 2))
              (u * Real.exp (-(Real.pi / 32) * u ^ 2)) u := by
            intro u
            have hd := ((Real.hasDerivAt_exp (-(Real.pi / 32) * u ^ 2)).comp u
              ((hasDerivAt_pow 2 u).const_mul (-(Real.pi / 32)))).const_mul (-(16 / Real.pi))
            exact hd.congr_deriv (by field_simp [Real.pi_ne_zero]; ring)
          have hlim : Tendsto (fun x : ℝ => -(16 / Real.pi) * Real.exp (-(Real.pi / 32) * x ^ 2)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun x : ℝ => -(Real.pi / 32) * x ^ 2) atTop atBot :=
              Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos] : -(Real.pi / 32) < 0)
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
            simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(16 / Real.pi))
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hderiv u) hdom hlim
          simpa using hftc
        exact (setIntegral_mono_on hI2_int hdom measurableSet_Ioi hpw2).trans_eq heval
      have hI3_val : ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), u⁻¹ ≤ 2 * Real.sqrt (Real.sqrt (m + 1 : ℝ)) := by
        rw [← intervalIntegral.integral_of_le h4_le_half,
          integral_inv_of_pos (by norm_num) (by linarith)]
        have hlog : Real.log ((Real.sqrt (m + 1 : ℝ) / 2) / 4) ≤ 2 * Real.sqrt (Real.sqrt (m + 1 : ℝ)) := by
          have hpos : 0 < Real.sqrt (m + 1 : ℝ) := hsqn
          have h1 : Real.log ((Real.sqrt (m + 1 : ℝ) / 2) / 4) ≤ Real.log (Real.sqrt (m + 1 : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
          have h2 : Real.log (Real.sqrt (m + 1 : ℝ)) = 2 * Real.log (Real.sqrt (Real.sqrt (m + 1 : ℝ))) := by
            have hcast : (2 : ℝ) * Real.log (Real.sqrt (Real.sqrt (m + 1 : ℝ))) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (Real.sqrt (m + 1 : ℝ))) := by norm_num
            rw [hcast, ← Real.log_pow, Real.sq_sqrt hsqn.le]
          have h3 : Real.log (Real.sqrt (Real.sqrt (m + 1 : ℝ))) ≤ Real.sqrt (Real.sqrt (m + 1 : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hsqn)
          linarith
        exact hlog
      have hsub1 : ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), Real.exp (-c1 * u ^ 2) ≤
          ∫ u in Ioi (4 : ℝ), Real.exp (-c1 * u ^ 2) :=
        setIntegral_mono_set hI1 (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have hsub2 : ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), (u * Real.exp (-c2 * u ^ 2)) ≤
          ∫ u in Ioi (0 : ℝ), (u * Real.exp (-c2 * u ^ 2)) :=
        setIntegral_mono_set hI2_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => mul_nonneg (Set.mem_Ioi.mp hu).le (Real.exp_pos _).le)
          (Eventually.of_forall fun u hu => show (0 : ℝ) < u by linarith [hu.1])
      have hi_a : IntegrableOn (fun u : ℝ => Real.exp (-c1 * u ^ 2)) (Ioc 4 (Real.sqrt (m + 1 : ℝ) / 2)) volume :=
        hI1.mono_set Ioc_subset_Ioi_self
      have hi_b : IntegrableOn (fun u : ℝ => (3 / Real.sqrt (m + 1 : ℝ)) * (u * Real.exp (-c2 * u ^ 2)))
          (Ioc 4 (Real.sqrt (m + 1 : ℝ) / 2)) volume :=
        (hI2_int.mono_set fun u hu => show (0 : ℝ) < u by linarith [hu.1]).const_mul _
      have hi_c : IntegrableOn (fun u : ℝ => (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * u⁻¹)
          (Ioc 4 (Real.sqrt (m + 1 : ℝ) / 2)) volume :=
        ((ContinuousOn.inv₀ continuousOn_id (s := Icc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2)) fun u hu => show u ≠ 0 by linarith [hu.1]).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).const_mul _
      calc ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), P (m + 1) u
          ≤ ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2),
              (Real.exp (-c1 * u ^ 2) + (3 / Real.sqrt (m + 1 : ℝ)) * (u * Real.exp (-c2 * u ^ 2)) +
               (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * u⁻¹) :=
            setIntegral_mono_on (hP_int _ _) ((hi_a.add hi_b).add hi_c) measurableSet_Ioc hpw
        _ = (∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), Real.exp (-c1 * u ^ 2)) +
            (3 / Real.sqrt (m + 1 : ℝ)) * (∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), (u * Real.exp (-c2 * u ^ 2))) +
            (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) * (∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), u⁻¹) := by
            have h1 := integral_add (hi_a.add hi_b) hi_c
            have h2 := integral_add hi_a hi_b
            have h3 := integral_const_mul (μ := volume.restrict (Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2)))
              (3 / Real.sqrt (m + 1 : ℝ)) (fun u : ℝ => u * Real.exp (-c2 * u ^ 2))
            have h4 := integral_const_mul (μ := volume.restrict (Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2)))
              (2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ)) (fun u : ℝ => u⁻¹)
            dsimp only [Pi.add_apply] at h1 h2
            rw [h1, h2, h3, h4]
        _ ≤ _ := by
            have ha : ∫ u in Ioc (4 : ℝ) (Real.sqrt (m + 1 : ℝ) / 2), Real.exp (-c1 * u ^ 2) ≤
                ∫ u in Ioi (4 : ℝ), Real.exp (-(m : ℝ) / (m + 1 : ℝ) * Real.pi * u ^ 2 / 2) := by
              convert hsub1 using 2 with u; simp only [c1]; ring
            have hb := mul_le_mul_of_nonneg_left (hsub2.trans hI2_val) (by positivity : (0 : ℝ) ≤ 3 / Real.sqrt (m + 1 : ℝ))
            have hc := mul_le_mul_of_nonneg_left hI3_val (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (m + 1 : ℝ) / (m : ℝ))
            linarith [ha, hb, hc]
    have hpart3 : ∫ u in Ioc (Real.sqrt (m + 1 : ℝ) / 2) (Real.sqrt (2 * (m + 1 : ℝ))), P (m + 1) u ≤
        Real.sqrt (2 * (m + 1 : ℝ)) * (36 / ((m : ℝ) * Real.pi) + 3 / (m : ℝ)) := by
      let K : ℝ := 36 / ((m : ℝ) * Real.pi) + 3 / (m : ℝ)
      have hpw : ∀ u ∈ Ioc (Real.sqrt (m + 1 : ℝ) / 2) (Real.sqrt (2 * (m + 1 : ℝ))),
          P (m + 1) u ≤ K := by
        intro u hu
        have h1 := probLeftmost_large_le m hm_pos (r := u / Real.sqrt (m + 1 : ℝ)) (by rw [le_div_iff₀ hsqn]; linarith [hu.1])
        have hPeq : P (m + 1) u = ∫ p : Point, condLeftmost m (u / Real.sqrt (m + 1 : ℝ)) p ∂unitSquareMeasure := by
          simp only [P, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [hPeq]
        have hexp : Real.exp (-(m : ℝ) * (Real.pi / 36)) ≤ 36 / ((m : ℝ) * Real.pi) := by
          have hp := Real.add_one_le_exp ((m : ℝ) * (Real.pi / 36))
          rw [show -(m : ℝ) * (Real.pi / 36) = -((m : ℝ) * (Real.pi / 36)) by ring, Real.exp_neg]
          calc (Real.exp ((m : ℝ) * (Real.pi / 36)))⁻¹
              ≤ ((m : ℝ) * (Real.pi / 36))⁻¹ := inv_anti₀ (by positivity) (by linarith)
            _ = 36 / ((m : ℝ) * Real.pi) := by field_simp [hmR.ne', Real.pi_ne_zero]
        exact h1.trans (add_le_add hexp le_rfl)
      calc ∫ u in Ioc (Real.sqrt (m + 1 : ℝ) / 2) (Real.sqrt (2 * (m + 1 : ℝ))), P (m + 1) u
          ≤ ∫ _u in Ioc (Real.sqrt (m + 1 : ℝ) / 2) (Real.sqrt (2 * (m + 1 : ℝ))), K :=
            setIntegral_mono_on (hP_int _ _) (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hpw
        _ = (Real.sqrt (2 * (m + 1 : ℝ)) - Real.sqrt (m + 1 : ℝ) / 2) * K := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]
        _ ≤ Real.sqrt (2 * (m + 1 : ℝ)) * K :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hbase_le : expectedMSTLength (m + 1) / Real.sqrt (m + 1 : ℝ) ≤
        ∫ u in Ioc (0 : ℝ) (Real.sqrt (2 * (m + 1 : ℝ))), P (m + 1) u := by
      simpa only [P, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using expectedMSTLength_div_sqrt_le m
    rw [Nat.cast_succ]
    change expectedMSTLength (m + 1) / Real.sqrt (m + 1 : ℝ) ≤ rhs (m + 1)
    calc expectedMSTLength (m + 1) / Real.sqrt (m + 1 : ℝ)
        ≤ ∫ u in Ioc (0 : ℝ) (Real.sqrt (2 * (m + 1 : ℝ))), P (m + 1) u := hbase_le
      _ = _ := hsplit_all
      _ ≤ rhs (m + 1) := by
          simp only [rhs, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          linarith [hpart1, hpart2, hpart3]
  have hlim_int1 : Tendsto (fun n : ℕ => ∫ u in Ioc (0 : ℝ) 4, finW1Pair (n - 1) (u ^ 2 / (n : ℝ)) cells) atTop
      (𝓝 (∫ u in Ioc (0 : ℝ) 4, Real.exp (-Real.pi * u ^ 2 / 2) * (exactW1 (u ^ 2) cells 0) ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 256] with n hn
      have hct : ∀ (ls : List CellSpec) (b a : ℝ), Continuous (fun u : ℝ => finW1Term (n - 1) (u ^ 2 / (n : ℝ)) b ls a) := by
        intro ls; induction ls with
        | nil => intro b a; simp only [finW1Term]; fun_prop
        | cons c r ih => intro b a; simp only [finW1Term]; exact ((by fun_prop : Continuous _).sub (by fun_prop : Continuous _)).add (ih b _)
      have hcg : ∀ (ls : List CellSpec) (a : ℝ), Continuous (fun u : ℝ => finW1PairGo (n - 1) (u ^ 2 / (n : ℝ)) cells ls a) := by
        intro ls; induction ls with
        | nil => intro a; simp only [finW1PairGo]; exact hct cells _ 0
        | cons c r ih => intro a; simp only [finW1PairGo]; exact ((hct cells _ 0).sub (hct cells _ 0)).add (ih _)
      exact (hcg cells 0).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 256] with n hn
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hnR
      have hr : 0 < u / Real.sqrt (n : ℝ) := div_pos hu.1 hsqn
      have hr4 : u / Real.sqrt (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hsqn]
        have : (16 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hnR.le]; exact_mod_cast hn
        linarith [hu.2]
      have hsq : (u / Real.sqrt (n : ℝ)) ^ 2 = u ^ 2 / (n : ℝ) := by rw [div_pow, Real.sq_sqrt hnR.le]
      let p0 : Point := (1 / 2, 1 / 2)
      have hp0 : p0 ∈ Icc (2 * (u / Real.sqrt (n : ℝ))) (1 - 2 * (u / Real.sqrt (n : ℝ))) ×ˢ
          Icc (2 * (u / Real.sqrt (n : ℝ))) (1 - 2 * (u / Real.sqrt (n : ℝ))) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hbd_pair := condLeftmost_interior_le (n - 1) hr hp0
      have hnn : 0 ≤ finW1Pair (n - 1) (u ^ 2 / (n : ℝ)) cells := by
        rw [← hsq]; exact (condLeftmost_nonneg _ _ p0).trans hbd_pair.1
      rw [Real.norm_of_nonneg hnn, ← hsq]
      exact hbd_pair.2
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · exact ae_of_all _ fun u => tendsto_finW1Pair u cells
  have hlim_int2 : Tendsto (fun n : ℕ => ∫ u in Ioi (4 : ℝ), Real.exp (-((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u ^ 2 / 2)) atTop
      (𝓝 (∫ u in Ioi (4 : ℝ), Real.exp (-Real.pi * u ^ 2 / 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun u : ℝ => Real.exp (-3 * u)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n _
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with n hn
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hhalf : (1 : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hnR]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
        have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hpi := Real.pi_gt_three
      have hu4 := Set.mem_Ioi.mp hu
      have h1 : 6 * u ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u ^ 2 := by
        calc 6 * u = (1 / 2) * 3 * 4 * u := by ring
          _ ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u * u := by gcongr
          _ = _ := by ring
      have harg_eq : -((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u ^ 2 / 2 =
          -(((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u ^ 2) / 2 := by ring
      rw [harg_eq]; linarith
    · exact integrableOn_exp_mul_Ioi (show (-3 : ℝ) < 0 by norm_num) (4 : ℝ)
    · exact ae_of_all _ fun u => by
        have hrat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [sub_zero] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one]
          rw [hcast]; field_simp [hnR]
        have harg : Tendsto (fun n : ℕ => -((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi * u ^ 2 / 2) atTop
            (𝓝 (-Real.pi * u ^ 2 / 2)) := by
          simpa [neg_div] using (((hrat.neg.mul_const Real.pi).mul_const (u ^ 2)).div_const 2)
        exact Real.continuous_exp.tendsto _ |>.comp harg
  have hlim_rhs : Tendsto rhs atTop
      (𝓝 ((∫ u in Ioc (0 : ℝ) 4, Real.exp (-Real.pi * u ^ 2 / 2) * (exactW1 (u ^ 2) cells 0) ^ 2) +
        ∫ u in Ioi (4 : ℝ), Real.exp (-Real.pi * u ^ 2 / 2))) := by
    have he1 : Tendsto (fun n : ℕ => 64 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have he2 : Tendsto (fun n : ℕ => (3 / Real.sqrt (n : ℝ)) * (16 / Real.pi)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (16 / Real.pi)
    have he3 : Tendsto (fun n : ℕ => (2 * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (2 * Real.sqrt (Real.sqrt (n : ℝ)))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ => 16 / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hdom
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hmR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
        linarith
      set q := Real.sqrt (Real.sqrt (n : ℝ))
      have hpos : 0 < q := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hnR)
      have hsq_q : Real.sqrt (n : ℝ) = q ^ 2 := by
        rw [sq]; exact (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
      have hn_q : (n : ℝ) = q ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← hsq_q]; exact (Real.sq_sqrt hnR.le).symm
      calc (2 * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (2 * q)
          ≤ (2 * Real.sqrt (n : ℝ) / ((n : ℝ) / 2)) * (2 * q) := by gcongr
        _ = 8 / q := by
            rw [hsq_q, hn_q]; field_simp [hpos.ne']; ring
        _ ≤ 16 / q := by gcongr; norm_num
    have he4 : Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ)) *
        (36 / (((n - 1 : ℕ) : ℝ) * Real.pi) + 3 / ((n - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ => 60 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hdom
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
        linarith
      have hsq2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsum : 36 / (((n - 1 : ℕ) : ℝ) * Real.pi) + 3 / ((n - 1 : ℕ) : ℝ) ≤ 30 / (n : ℝ) := by
        have hmR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
        have h1 : 36 / (((n - 1 : ℕ) : ℝ) * Real.pi) ≤ 12 / ((n - 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hmR Real.pi_pos) hmR]; nlinarith
        have hadd15 : 12 / ((n - 1 : ℕ) : ℝ) + 3 / ((n - 1 : ℕ) : ℝ) = 15 / ((n - 1 : ℕ) : ℝ) := by ring
        have h2 : 15 / ((n - 1 : ℕ) : ℝ) ≤ 30 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) hnR]; linarith
        linarith [h1, hadd15, h2]
      calc Real.sqrt (2 * (n : ℝ)) * (36 / (((n - 1 : ℕ) : ℝ) * Real.pi) + 3 / ((n - 1 : ℕ) : ℝ))
          ≤ (2 * Real.sqrt (n : ℝ)) * (30 / (n : ℝ)) := by gcongr
        _ = 60 / Real.sqrt (n : ℝ) := by
            have hsq := Real.mul_self_sqrt hnR.le
            have hpos := Real.sqrt_pos_of_pos hnR
            field_simp [hnR.ne', hpos.ne']; linear_combination 60 * hsq
    simpa [rhs] using (((((hlim_int1.add he1).add hlim_int2).add he2).add he3).add he4)
  have hvalid : ∀ c ∈ cells, checkCell c = true := by
    have hv := cells_valid; simp only [List.all_eq_true] at hv; exact hv
  have hle_exact :
      ∫ u in Ioc (0 : ℝ) 4, Real.exp (-Real.pi * u ^ 2 / 2) * (exactW1 (u ^ 2) cells 0) ^ 2 ≤
      ∫ u in (0 : ℝ)..4, Real.exp (-Real.pi * u ^ 2 / 2) * (w1Real cells (u ^ 2)) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    have hcont_w : Continuous (fun u : ℝ => w1Real cells (u ^ 2)) := by
      have : ∀ l acc, Continuous (fun t : ℝ => w1Raw t l acc) := fun l => by
        induction l with
        | nil => intro acc; simp only [w1Raw]; fun_prop
        | cons c rs ih => intro acc; simp only [w1Raw]; exact (by fun_prop : Continuous _).add (ih _)
      exact (this cells 0).comp (continuous_pow 2)
    have hcont_e : Continuous (fun u : ℝ => exactW1 (u ^ 2) cells 0) := by
      have : ∀ l acc, Continuous (fun t : ℝ => exactW1 t l acc) := fun l => by
        induction l with
        | nil => intro acc; simp only [exactW1]; fun_prop
        | cons c rs ih => intro acc; simp only [exactW1]; exact (by fun_prop : Continuous _).add (ih _)
      exact (this cells 0).comp (continuous_pow 2)
    refine setIntegral_mono_on
      (((by fun_prop : Continuous _).mul (hcont_e.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((by fun_prop : Continuous _).mul (hcont_w.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun u _ => ?_
    have hnn_e : 0 ≤ exactW1 (u ^ 2) cells 0 := by
      have : ∀ (ls : List CellSpec) (acc : ℝ), 0 ≤ exactW1 (u ^ 2) ls acc := fun ls => by
        induction ls with
        | nil => intro acc; simp only [exactW1]; positivity
        | cons c rs ih =>
          intro acc; simp only [exactW1]
          have h1 : Real.exp (-(u ^ 2) * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have : 0 ≤ u ^ 2 * ((c.ca : ℝ) / (D2 : ℝ)) := by positivity
            linarith
          exact add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h1)) (Real.exp_pos _).le) (ih _)
      exact this cells 0
    have hle_ew : exactW1 (u ^ 2) cells 0 ≤ w1Real cells (u ^ 2) :=
      exactW1_le_w1Raw (sq_nonneg u) cells hvalid 0
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn_e hle_ew 2) (Real.exp_pos _).le
  have hcbdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := 0) <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold expectedMSTLength
      exact div_nonneg (integral_nonneg fun X => mstLength_nonneg hn X) (Real.sqrt_nonneg _)
  calc limsup (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) atTop
      ≤ limsup rhs atTop := limsup_le_limsup hbound_ev hcbdd hlim_rhs.isBoundedUnder_le
    _ = (∫ u in Ioc (0 : ℝ) 4, Real.exp (-Real.pi * u ^ 2 / 2) * (exactW1 (u ^ 2) cells 0) ^ 2) +
        ∫ u in Ioi (4 : ℝ), Real.exp (-Real.pi * u ^ 2 / 2) := hlim_rhs.limsup_eq
    _ ≤ _ := add_le_add hle_exact le_rfl

end Emst109.ProbBound
