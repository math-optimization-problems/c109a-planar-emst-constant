module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Emst109.Defs
public import Emst109.CertData
public import Emst109.ExpSound

@[expose] public section


namespace Emst109.CertSound

open MeasureTheory Set Filter Emst109 Emst109.Cert Emst109.ExpSound

private lemma S_pos_nat : 0 < S := by decide
private lemma S_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos_nat
private lemma D_pos_nat : 0 < D := by decide
private lemma D_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D_pos_nat
private lemma D2_eq : (D2 : ℝ) = (D : ℝ) ^ 2 := by
  have : D2 = D * D := rfl; rw [this]; push_cast; ring

def leftHalfDisk : Set Point :=
  {p | p.1 < 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1}

noncomputable def cellSet (c : CellSpec) : Set Point :=
  Ico ((c.x0 : ℝ) / (D : ℝ)) ((c.x1 : ℝ) / (D : ℝ)) ×ˢ
  Ico ((c.y0 : ℝ) / (D : ℝ)) ((c.y1 : ℝ) / (D : ℝ))

noncomputable def stripSet (st : ℕ × ℕ × ℕ) : Set Point :=
  let (m, lo, hi) := st
  Ico ((-(D : ℝ) + (m * du : ℕ)) / (D : ℝ)) ((-(D : ℝ) + ((m + 1) * du : ℕ)) / (D : ℝ)) ×ˢ
  Ico ((lo : ℝ) / (D : ℝ)) ((hi : ℝ) / (D : ℝ))

noncomputable def probeSet (c : CellSpec) : Set Point :=
  ⋃ st ∈ c.strips, stripSet st

def reflectY (p : Point) : Point := (p.1, -p.2)

lemma probeSet_dist_le_one {c : CellSpec} (hc : checkCell c = true)
    {x y : Point} (hx : x ∈ cellSet c) (hy : y ∈ probeSet c) :
    euclDist x y ≤ 1 := by
  simp only [checkCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hst⟩, _⟩ := hc
  rw [probeSet, mem_iUnion₂] at hy
  obtain ⟨⟨m, lo, hi⟩, hmem, hy_in⟩ := hy
  have hcheck := hst (m, lo, hi) hmem
  simp only [checkStrip, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hd1⟩, hd2⟩ := hcheck
  simp only [cellSet, mem_prod, mem_Ico] at hx
  simp only [stripSet, mem_prod, mem_Ico] at hy_in
  have hd1R : ((c.x1 : ℝ) - (-(D : ℝ) + (m * du : ℕ))) ^ 2 + ((c.y1 : ℝ) - (lo : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).mpr hd1
    push_cast at this ⊢; rw [D2_eq] at this; nlinarith
  have hd2R : ((c.x1 : ℝ) - (-(D : ℝ) + (m * du : ℕ))) ^ 2 + ((hi : ℝ) - (c.y0 : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).mpr hd2
    push_cast at this ⊢; rw [D2_eq] at this; nlinarith
  unfold euclDist
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hdx : (x.1 - y.1) ^ 2 ≤ (((c.x1 : ℝ) - (-(D : ℝ) + (m * du : ℕ))) / (D : ℝ)) ^ 2 := by
    have hlo_x : 0 ≤ x.1 - y.1 := by
      have hm_lt : m < Ku := by
        have := hst (m, lo, hi) hmem
        simp only [checkStrip, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1.1.1
      have hu1_le : (-(D : ℝ) + ((m + 1) * du : ℕ)) ≤ 0 := by
        have hnat : (m + 1) * du ≤ D := by
          have hd_eq : Ku * du = D := rfl
          exact (Nat.mul_le_mul_right du (Nat.succ_le_of_lt hm_lt)).trans_eq hd_eq
        have : (((m + 1) * du : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
        linarith
      have : y.1 < 0 := lt_of_lt_of_le hy_in.1.2 (div_nonpos_of_nonpos_of_nonneg hu1_le D_pos.le)
      have : 0 ≤ x.1 := le_trans (by positivity) hx.1.1
      linarith
    have hhi_x : x.1 - y.1 ≤ ((c.x1 : ℝ) - (-(D : ℝ) + (m * du : ℕ))) / (D : ℝ) := by
      rw [sub_div]; linarith [hx.1.2, hy_in.1.1]
    nlinarith
  have hdy : (x.2 - y.2) ^ 2 ≤ max (((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ)) (((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ)) ^ 2 := by
    have h1 : x.2 - y.2 ≤ ((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ) := by
      rw [sub_div]; linarith [hx.2.2, hy_in.2.1]
    have h2 : y.2 - x.2 ≤ ((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ) := by
      rw [sub_div]; linarith [hx.2.1, hy_in.2.2]
    have hm1 : ((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ) ≤ max (((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ)) (((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ)) := le_max_left _ _
    have hm2 : ((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ) ≤ max (((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ)) (((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ)) := le_max_right _ _
    have habs : |x.2 - y.2| ≤ max (((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ)) (((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ)) := by
      rw [abs_le]; constructor <;> linarith
    calc (x.2 - y.2) ^ 2 = |x.2 - y.2| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hmax : (((c.x1 : ℝ) - (-(D : ℝ) + (m * du : ℕ))) / (D : ℝ)) ^ 2 +
      max (((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ)) (((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ)) ^ 2 ≤ 1 := by
    rcases le_total (((c.y1 : ℝ) - (lo : ℝ)) / (D : ℝ)) (((hi : ℝ) - (c.y0 : ℝ)) / (D : ℝ)) with h | h
    · rw [max_eq_right h, div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos D_pos)]; exact hd2R
    · rw [max_eq_left h, div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos D_pos)]; exact hd1R
  linarith

lemma probeSet_disjoint_leftHalfDisk {c : CellSpec} (hc : checkCell c = true) :
    Disjoint (probeSet c) leftHalfDisk := by
  simp only [checkCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hst⟩, _⟩ := hc
  rw [disjoint_left]
  intro y hy hl
  rw [probeSet, mem_iUnion₂] at hy
  obtain ⟨⟨m, lo, hi⟩, hmem, hy_in⟩ := hy
  have hcheck := hst (m, lo, hi) hmem
  simp only [checkStrip, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hm_lt, _⟩, hu_gt⟩, _⟩, _⟩ := hcheck
  simp only [stripSet, mem_prod, mem_Ico] at hy_in
  have hu1_le : (-(D : ℝ) + ((m + 1) * du : ℕ)) ≤ 0 := by
    have hnat : (m + 1) * du ≤ D := by
      have hd_eq : Ku * du = D := rfl
      exact (Nat.mul_le_mul_right du (Nat.succ_le_of_lt hm_lt)).trans_eq hd_eq
    have : (((m + 1) * du : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hy1_sq : ((-(D : ℝ) + ((m + 1) * du : ℕ)) / (D : ℝ)) ^ 2 ≤ y.1 ^ 2 := by
    have h1 : y.1 < (-(D : ℝ) + ((m + 1) * du : ℕ)) / (D : ℝ) := hy_in.1.2
    have h2 : (-(D : ℝ) + ((m + 1) * du : ℕ)) / (D : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu1_le D_pos.le
    nlinarith
  have hy2_sq : ((lo : ℝ) / (D : ℝ)) ^ 2 ≤ y.2 ^ 2 := by
    have h1 : (lo : ℝ) / (D : ℝ) ≤ y.2 := hy_in.2.1
    have h2 : 0 ≤ (lo : ℝ) / (D : ℝ) := by positivity
    nlinarith
  have hgtR : (D : ℝ) ^ 2 < (-(D : ℝ) + ((m + 1) * du : ℕ)) ^ 2 + (lo : ℝ) ^ 2 := by
    have := (Int.cast_lt (R := ℝ)).mpr hu_gt
    push_cast at this ⊢; rw [D2_eq] at this
    nlinarith
  have hsum : 1 < y.1 ^ 2 + y.2 ^ 2 := by
    have : 1 < ((-(D : ℝ) + ((m + 1) * du : ℕ)) / (D : ℝ)) ^ 2 + ((lo : ℝ) / (D : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, ← add_div, one_lt_div (sq_pos_of_pos D_pos)]; exact hgtR
    linarith
  linarith [hl.2]

lemma cellSet_subset_quarterDisk {c : CellSpec} (hc : checkCell c = true) :
    cellSet c ⊆ {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hsq : c.x1 * c.x1 + c.y1 * c.y1 ≤ D2 := hc.1.1.1.2
  intro x hx
  simp only [cellSet, mem_prod, mem_Ico] at hx
  have hx0 : 0 ≤ x.1 := le_trans (by positivity) hx.1.1
  have hy0 : 0 ≤ x.2 := le_trans (by positivity) hx.2.1
  refine ⟨hx0, hy0, ?_⟩
  have hsqR : (c.x1 : ℝ) ^ 2 + (c.y1 : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have h : (c.x1 : ℝ) * (c.x1 : ℝ) + (c.y1 : ℝ) * (c.y1 : ℝ) ≤ (D2 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hsq
      push_cast at this; exact this
    rw [D2_eq] at h; nlinarith
  have h1 : x.1 ^ 2 ≤ ((c.x1 : ℝ) / (D : ℝ)) ^ 2 := by nlinarith [hx.1.2]
  have h2 : x.2 ^ 2 ≤ ((c.y1 : ℝ) / (D : ℝ)) ^ 2 := by nlinarith [hx.2.2]
  have : ((c.x1 : ℝ) / (D : ℝ)) ^ 2 + ((c.y1 : ℝ) / (D : ℝ)) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos D_pos)]; exact hsqR
  linarith

lemma volume_cellSet (c : CellSpec) (hx : c.x0 ≤ c.x1) (hy : c.y0 ≤ c.y1) :
    (volume (cellSet c)).toReal = (c.ca : ℝ) / (D2 : ℝ) := by
  simp only [cellSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hx) D_pos.le)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hy) D_pos.le))]
  unfold CellSpec.ca
  rw [Nat.cast_mul, Nat.cast_sub hx, Nat.cast_sub hy, D2_eq]
  field_simp [D_pos.ne']

lemma volume_probeSet_ge {c : CellSpec} (hc : checkCell c = true) :
    (c.pa : ℝ) / (D2 : ℝ) ≤ (volume (probeSet c)).toReal := by
  simp only [checkCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have hsort_st : checkStripsSorted c.strips = true := hc.1.1.2
  have hst_all : ∀ st ∈ c.strips, checkStrip c st = true := hc.1.2
  have hpa_le : c.pa ≤ stripAreaSum c.strips := hc.2
  have hfold : ∀ (sts : List (ℕ × ℕ × ℕ)) (acc : ℕ),
      sts.foldl (fun a st => a + (st.2.2 - st.2.1) * du) acc =
      acc + (sts.map fun st => (st.2.2 - st.2.1) * du).sum := by
    intro sts; induction sts with
    | nil => intro acc; simp
    | cons s r ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hvol_sum : ∀ (sts : List (ℕ × ℕ × ℕ)), checkStripsSorted sts = true →
      (∀ st ∈ sts, st.2.1 ≤ st.2.2) →
      volume (⋃ st ∈ sts, stripSet st) =
        ENNReal.ofReal (((sts.map fun st => (st.2.2 - st.2.1) * du).sum : ℕ) / (D2 : ℝ)) := by
    intro sts
    induction sts with
    | nil => intro _ _; simp
    | cons a rest ih =>
      intro hsort hle
      have hrest_sort : checkStripsSorted rest = true := by
        cases rest with
        | nil => rfl
        | cons b r2 => exact (Bool.and_eq_true _ _ |>.mp hsort).2
      have hrest_le : ∀ st ∈ rest, st.2.1 ≤ st.2.2 := fun st h => hle st (List.mem_cons_of_mem _ h)
      have ha_le : a.2.1 ≤ a.2.2 := hle a (List.mem_cons_self ..)
      have hdisj : Disjoint (stripSet a) (⋃ st ∈ rest, stripSet st) := by
        rw [disjoint_iUnion₂_right]
        intro b hb
        have hlt : a.1 < b.1 := by
          have : ∀ (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)), checkStripsSorted (x :: l) = true →
              ∀ y ∈ l, x.1 < y.1 := by
            intro x l; induction l generalizing x with
            | nil => intro _ y hy; cases hy
            | cons z r ih2 =>
              intro hs y hy
              simp only [checkStripsSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
              rcases List.mem_cons.mp hy with rfl | hyr
              · exact hs.1
              · exact lt_trans hs.1 (ih2 z hs.2 y hyr)
          exact this a rest hsort b hb
        rw [disjoint_left]
        intro p hp1 hp2
        simp only [stripSet, mem_prod, mem_Ico] at hp1 hp2
        have hle_m : ((a.1 + 1) * du : ℕ) ≤ b.1 * du := Nat.mul_le_mul_right du (Nat.succ_le_of_lt hlt)
        have hleR : ((-(D : ℝ) + ((a.1 + 1) * du : ℕ)) / (D : ℝ)) ≤ ((-(D : ℝ) + (b.1 * du : ℕ)) / (D : ℝ)) := by
          apply div_le_div_of_nonneg_right _ D_pos.le
          have : (((a.1 + 1) * du : ℕ) : ℝ) ≤ ((b.1 * du : ℕ) : ℝ) := by exact_mod_cast hle_m
          linarith
        linarith [hp1.1.2, hp2.1.1]
      have hmeas_rest : MeasurableSet (⋃ st ∈ rest, stripSet st) := by
        have h : MeasurableSet (⋃ st ∈ rest.toFinset, stripSet st) :=
          Finset.measurableSet_biUnion rest.toFinset (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)
        simpa only [List.mem_toFinset] using h
      have hvol_a : volume (stripSet a) = ENNReal.ofReal (((a.2.2 - a.2.1) * du : ℕ) / (D2 : ℝ)) := by
        simp only [stripSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (by
          have : ((a.1 * du : ℕ) : ℝ) ≤ (((a.1 + 1) * du : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right du (Nat.le_succ a.1)
          exact div_le_div_of_nonneg_right (by linarith) D_pos.le))]
        congr 1; rw [Nat.cast_mul ((a.2.2 - a.2.1)), Nat.cast_sub ha_le, D2_eq]; push_cast; field_simp [D_pos.ne']; ring
      have hunion : (⋃ st ∈ (a :: rest), stripSet st) = stripSet a ∪ (⋃ st ∈ rest, stripSet st) := by
        ext p; simp
      rw [hunion, measure_union hdisj hmeas_rest, hvol_a, ih hrest_sort hrest_le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
  have hst_le : ∀ st ∈ c.strips, st.2.1 ≤ st.2.2 := fun st h => by
    have := hst_all st h
    simp only [checkStrip, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.2.le
  rw [probeSet, hvol_sum c.strips hsort_st hst_le, ENNReal.toReal_ofReal (by positivity)]
  rw [stripAreaSum, hfold, zero_add] at hpa_le
  exact div_le_div_of_nonneg_right (by exact_mod_cast hpa_le) (by positivity)

end Emst109.CertSound
