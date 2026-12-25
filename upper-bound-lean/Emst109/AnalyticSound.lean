module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
public import Emst109.CertSound

@[expose] public section


namespace Emst109.AnalyticSound

open MeasureTheory Set Filter Emst109 Emst109.Cert Emst109.ExpSound Emst109.CertSound

private lemma S_pos_nat : 0 < S := by decide
private lemma S_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos_nat
private lemma D2_pos_nat : 0 < D2 := by decide
private lemma D2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast D2_pos_nat
private lemma piLoDen_pos_nat : 0 < piLoDen := by decide
private lemma piLoDen_pos : (0 : ℝ) < (piLoDen : ℝ) := by exact_mod_cast piLoDen_pos_nat

lemma pi_ge_piLo : (piLoNum : ℝ) / (piLoDen : ℝ) ≤ Real.pi := by
  have h := Real.pi_gt_d20
  have heq : (piLoNum : ℝ) / (piLoDen : ℝ) = 3.1415926 := by norm_num [piLoNum, piLoDen]
  linarith

noncomputable def w1Raw (t : ℝ) : List CellSpec → ℝ → ℝ
  | [], accS => Real.exp (-t * accS)
  | c :: rest, accS =>
    Real.exp (-t * accS) * (1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ)))) *
      Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) +
    w1Raw t rest (accS + (c.ca : ℝ) / (D2 : ℝ))

noncomputable def w1Real (cs : List CellSpec) (t : ℝ) : ℝ :=
  w1Raw t cs 0

noncomputable def w1TailReal (t : ℝ) (cumCa prevPa : ℝ) : List CellSpec → ℝ
  | [] => Real.exp (-t * cumCa) * (1 - Real.exp (-t * prevPa))
  | c :: rest =>
    Real.exp (-t * cumCa) * (Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) - Real.exp (-t * prevPa)) +
      w1TailReal t (cumCa + (c.ca : ℝ) / (D2 : ℝ)) ((c.pa : ℝ) / (D2 : ℝ)) rest

lemma w1Raw_eq_tail (t : ℝ) (l : List CellSpec) :
    ∀ (S0 prevPa : ℝ),
      w1Raw t l S0 = Real.exp (-t * S0) * Real.exp (-t * prevPa) + w1TailReal t S0 prevPa l := by
  induction l with
  | nil =>
    intro S0 prevPa
    simp only [w1Raw, w1TailReal]; ring
  | cons c rs ih =>
    intro S0 prevPa
    simp only [w1Raw, w1TailReal]
    have hsub := ih (S0 + (c.ca : ℝ) / (D2 : ℝ)) ((c.pa : ℝ) / (D2 : ℝ))
    have he : Real.exp (-t * (S0 + (c.ca : ℝ) / (D2 : ℝ))) =
        Real.exp (-t * S0) * Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsub, he]; ring

lemma w1Real_cons_eq (c0 : CellSpec) (rest : List CellSpec) (t : ℝ) :
    w1Real (c0 :: rest) t =
      Real.exp (-t * ((c0.pa : ℝ) / (D2 : ℝ))) +
        w1TailReal t ((c0.ca : ℝ) / (D2 : ℝ)) ((c0.pa : ℝ) / (D2 : ℝ)) rest := by
  unfold w1Real w1Raw
  rw [w1Raw_eq_tail t rest (0 + (c0.ca : ℝ) / (D2 : ℝ)) ((c0.pa : ℝ) / (D2 : ℝ))]
  simp only [mul_zero, Real.exp_zero, one_mul, zero_add]; ring

lemma w1Raw_nonneg (t : ℝ) (ht : 0 ≤ t) (cs : List CellSpec) (accS : ℝ) :
    0 ≤ w1Raw t cs accS := by
  induction cs generalizing accS with
  | nil => simp only [w1Raw]; positivity
  | cons c rs ih =>
    simp only [w1Raw]
    have h1 : Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ t * ((c.ca : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    have hterm : 0 ≤ Real.exp (-t * accS) * (1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ)))) *
        Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h1)) (Real.exp_pos _).le
    exact add_nonneg hterm (ih _)

lemma w1Real_nonneg (cs : List CellSpec) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w1Real cs t :=
  w1Raw_nonneg t ht cs 0

lemma w1Raw_le_exp (t : ℝ) (ht : 0 ≤ t) (cs : List CellSpec) (accS : ℝ) :
    w1Raw t cs accS ≤ Real.exp (-t * accS) := by
  induction cs generalizing accS with
  | nil => simp only [w1Raw, le_rfl]
  | cons c rs ih =>
    simp only [w1Raw]
    have hp : Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ t * ((c.pa : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    have hc : Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ t * ((c.ca : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    have he : Real.exp (-t * (accS + (c.ca : ℝ) / (D2 : ℝ))) =
        Real.exp (-t * accS) * Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub := ih (accS + (c.ca : ℝ) / (D2 : ℝ))
    rw [he] at hsub
    have h1c : 0 ≤ 1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) := sub_nonneg.mpr hc
    have hmul : Real.exp (-t * accS) * (1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ)))) *
        Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) ≤
        Real.exp (-t * accS) * (1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ)))) * 1 :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (Real.exp_pos _).le h1c)
    linarith

lemma w1Real_le_one (cs : List CellSpec) {t : ℝ} (ht : 0 ≤ t) : w1Real cs t ≤ 1 := by
  simpa [w1Real] using w1Raw_le_exp t ht cs 0

lemma w1Raw_ge_exp_pa_nonneg (cs : List CellSpec) {t : ℝ} (ht : 0 ≤ t) {pMax : ℝ}
    (hp0 : 0 ≤ pMax) (hp : ∀ c ∈ cs, (c.pa : ℝ) / (D2 : ℝ) ≤ pMax) :
    ∀ (accS : ℝ), Real.exp (-t * (accS + pMax)) ≤ w1Raw t cs accS := by
  induction cs with
  | nil =>
    intro accS; simp only [w1Raw]
    exact Real.exp_le_exp.mpr (by nlinarith)
  | cons c rs ih =>
    intro accS; simp only [w1Raw]
    have h1 : Real.exp (-t * (accS + pMax)) ≤ Real.exp (-t * (accS + (c.pa : ℝ) / (D2 : ℝ))) :=
      Real.exp_le_exp.mpr (by have := hp c (List.mem_cons_self ..); nlinarith)
    have h2 : Real.exp (-t * (accS + (c.ca : ℝ) / (D2 : ℝ) + pMax)) ≤ w1Raw t rs (accS + (c.ca : ℝ) / (D2 : ℝ)) :=
      ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)) _
    have hsplit : Real.exp (-t * (accS + (c.pa : ℝ) / (D2 : ℝ))) =
        Real.exp (-t * accS) * Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsplit2 : Real.exp (-t * (accS + (c.ca : ℝ) / (D2 : ℝ) + pMax)) =
        Real.exp (-t * accS) * Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) * Real.exp (-t * pMax) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsplit3 : Real.exp (-t * (accS + pMax)) =
        Real.exp (-t * accS) * Real.exp (-t * pMax) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp_le : Real.exp (-t * pMax) ≤ Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) :=
      Real.exp_le_exp.mpr (by have := hp c (List.mem_cons_self ..); nlinarith)
    have hc_le : Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ t * ((c.ca : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    have hterm : Real.exp (-t * accS) * (1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ)))) * Real.exp (-t * pMax) ≤
        Real.exp (-t * accS) * (1 - Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ)))) * Real.exp (-t * ((c.pa : ℝ) / (D2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hp_le (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hc_le))
    linarith

lemma w1Raw_shift (t : ℝ) (cs : List CellSpec) (accS : ℝ) :
    w1Raw t cs accS = Real.exp (-t * accS) * w1Raw t cs 0 := by
  induction cs generalizing accS with
  | nil => simp [w1Raw]
  | cons c rs ih =>
    simp only [w1Raw, zero_add]
    have h1 := ih (accS + (c.ca : ℝ) / (D2 : ℝ))
    have h2 := ih ((c.ca : ℝ) / (D2 : ℝ))
    have he : Real.exp (-t * (accS + (c.ca : ℝ) / (D2 : ℝ))) =
        Real.exp (-t * accS) * Real.exp (-t * ((c.ca : ℝ) / (D2 : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, he, mul_zero, Real.exp_zero]; ring

theorem w1Real_antitone (cs : List CellSpec) (hsort : checkSortedPa cs = true)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    w1Real cs t2 ≤ w1Real cs t1 := by
  unfold w1Real
  induction cs with
  | nil => simp [w1Raw]
  | cons c rs ih =>
    have hrs_sort : checkSortedPa rs = true := by
      cases rs with
      | nil => rfl
      | cons b r2 => exact (Bool.and_eq_true _ _ |>.mp hsort).2
    have hpa_bd : ∀ d ∈ rs, (d.pa : ℝ) / (D2 : ℝ) ≤ (c.pa : ℝ) / (D2 : ℝ) := by
      have haux : ∀ (x : CellSpec) (l : List CellSpec), checkSortedPa (x :: l) = true →
          ∀ y ∈ l, y.pa ≤ x.pa := by
        intro x l; induction l generalizing x with
        | nil => intro _ y hy; cases hy
        | cons z r ih2 =>
          intro hs y hy
          simp only [checkSortedPa, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact hs.1
          · exact (ih2 z hs.2 y hyr).trans hs.1
      intro d hd
      exact div_le_div_of_nonneg_right (by exact_mod_cast haux c rs hsort d hd) D2_pos.le
    have hih := ih hrs_sort
    have hf1_ge : Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ))) ≤ w1Raw t1 rs 0 := by
      simpa using w1Raw_ge_exp_pa_nonneg rs ht1 (by positivity) hpa_bd 0
    have hf2_ge : Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ))) ≤ w1Raw t2 rs 0 := by
      simpa using w1Raw_ge_exp_pa_nonneg rs (ht1.trans h12) (by positivity) hpa_bd 0
    have hp_anti : Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ))) ≤ Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ (c.pa : ℝ) / (D2 : ℝ) := by positivity
      nlinarith
    have hc_anti : Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) ≤ Real.exp (-t1 * ((c.ca : ℝ) / (D2 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ (c.ca : ℝ) / (D2 : ℝ) := by positivity
      nlinarith
    have hc1_le : Real.exp (-t1 * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ t1 * ((c.ca : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    simp only [w1Raw, mul_zero, Real.exp_zero, one_mul, zero_add]
    rw [w1Raw_shift t2 rs, w1Raw_shift t1 rs]
    have hlhs : (1 - Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ)))) * Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ))) +
        Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * w1Raw t2 rs 0 =
        Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ))) +
        Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t2 rs 0 - Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ)))) := by ring
    have hrhs : (1 - Real.exp (-t1 * ((c.ca : ℝ) / (D2 : ℝ)))) * Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ))) +
        Real.exp (-t1 * ((c.ca : ℝ) / (D2 : ℝ))) * w1Raw t1 rs 0 =
        Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ))) +
        Real.exp (-t1 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t1 rs 0 - Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ)))) := by ring
    rw [hlhs, hrhs]
    have hstep1 : Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t2 rs 0 - Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ)))) ≤
        Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t1 rs 0 - Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hih _) (Real.exp_pos _).le
    have hstep2 : Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ))) +
        Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t1 rs 0 - Real.exp (-t2 * ((c.pa : ℝ) / (D2 : ℝ)))) ≤
        Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ))) +
        Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t1 rs 0 - Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ)))) := by
      have hc2_le : Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) ≤ 1 := hc_anti.trans hc1_le
      nlinarith
    have hstep3 : Real.exp (-t2 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t1 rs 0 - Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ)))) ≤
        Real.exp (-t1 * ((c.ca : ℝ) / (D2 : ℝ))) * (w1Raw t1 rs 0 - Real.exp (-t1 * ((c.pa : ℝ) / (D2 : ℝ)))) :=
      mul_le_mul_of_nonneg_right hc_anti (sub_nonneg.mpr hf1_ge)
    linarith

private lemma floor_div_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]; exact_mod_cast Nat.div_mul_le_self a b

private lemma ceil_div_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ (a + b - 1) / b * b := by
    have hdm : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hcomm : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

private lemma mulCeilS_ge (a b : ℕ) :
    ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) ≤ ((mulCeilS a b : ℕ) : ℝ) / (S : ℝ) := by
  unfold mulCeilS
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos S_pos S_pos) S_pos]
  have hc := ceil_div_ge (a * b) S S_pos_nat
  rw [div_le_iff₀ S_pos] at hc
  push_cast at hc
  nlinarith [S_pos]

private lemma expNegHi_argFloor_ge (area rNum rDen : ℕ) (hr : 0 < rDen) :
    Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((area : ℝ) / (D2 : ℝ))) ≤
      ((expNegHi (argFloor area rNum rDen) : ℕ) : ℝ) / (S : ℝ) := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (expNegHi_sound _)
  unfold argFloor
  have hf := floor_div_le (S * area * rNum * rNum) (D2 * rDen * rDen) (Nat.mul_pos (Nat.mul_pos D2_pos_nat hr) hr)
  have hle : ((S * area * rNum * rNum / (D2 * rDen * rDen) : ℕ) : ℝ) / (S : ℝ) ≤
      ((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((area : ℝ) / (D2 : ℝ)) := by
    rw [div_le_iff₀ S_pos]
    calc _ ≤ ((S * area * rNum * rNum : ℕ) : ℝ) / ((D2 * rDen * rDen : ℕ) : ℝ) := hf
      _ = ((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((area : ℝ) / (D2 : ℝ)) * (S : ℝ) := by
        have hd := D2_pos.ne'; have hrR : (rDen : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
        push_cast; field_simp [hd, hrR]
  rw [neg_div]; linarith

private lemma expNegLo_argCeil_le (area rNum rDen : ℕ) (hr : 0 < rDen)
    (hbd : argCeil area rNum rDen ≤ S * 16384) :
    ((expNegLo (argCeil area rNum rDen) : ℕ) : ℝ) / (S : ℝ) ≤
      Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((area : ℝ) / (D2 : ℝ))) := by
  refine le_trans (expNegLo_sound _ hbd) (Real.exp_le_exp.mpr ?_)
  unfold argCeil
  have hc := ceil_div_ge (S * area * rNum * rNum) (D2 * rDen * rDen) (Nat.mul_pos (Nat.mul_pos D2_pos_nat hr) hr)
  have hge : ((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((area : ℝ) / (D2 : ℝ)) ≤
      (((S * area * rNum * rNum + D2 * rDen * rDen - 1) / (D2 * rDen * rDen) : ℕ) : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ S_pos]
    calc ((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((area : ℝ) / (D2 : ℝ)) * (S : ℝ)
        = ((S * area * rNum * rNum : ℕ) : ℝ) / ((D2 * rDen * rDen : ℕ) : ℝ) := by
          have hd := D2_pos.ne'; have hrR : (rDen : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
          push_cast; field_simp [hd, hrR]
      _ ≤ _ := hc
  rw [neg_div]; linarith

private lemma w1TailLoop_sound (rNum rDen : ℕ) (hr : 0 < rDen)
    (l : List CellSpec) :
    ∀ (cumCa prevPa acc : ℕ) (accR : ℝ),
      prevPa ≤ D2 → rNum ≤ 4 * rDen →
      accR ≤ (acc : ℝ) / (S : ℝ) →
      (∀ c ∈ l, c.pa ≤ D2) →
      accR + w1TailReal (((rNum : ℝ) / (rDen : ℝ)) ^ 2) ((cumCa : ℝ) / (D2 : ℝ)) ((prevPa : ℝ) / (D2 : ℝ)) l ≤
        ((w1TailLoop rNum rDen cumCa prevPa acc l : ℕ) : ℝ) / (S : ℝ) := by
  have harg_bd : ∀ a : ℕ, a ≤ D2 → rNum ≤ 4 * rDen → argCeil a rNum rDen ≤ S * 16384 := by
    intro a ha hr4
    unfold argCeil
    have hr2 : rNum * rNum ≤ 16 * rDen * rDen := by nlinarith
    have hnum : S * a * rNum * rNum ≤ 16 * S * (D2 * rDen * rDen) := by
      have : S * a * rNum * rNum = S * a * (rNum * rNum) := by ring
      rw [this]
      calc S * a * (rNum * rNum) ≤ S * D2 * (16 * rDen * rDen) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left S ha) hr2
        _ = 16 * S * (D2 * rDen * rDen) := by ring
    have hden_pos : 0 < D2 * rDen * rDen := Nat.mul_pos (Nat.mul_pos D2_pos_nat hr) hr
    have h1' : (S * a * rNum * rNum + D2 * rDen * rDen - 1) / (D2 * rDen * rDen) ≤ 16 * S := by
      refine (Nat.div_le_iff_le_mul_add_pred hden_pos).mpr ?_
      have hcomm : 16 * S * (D2 * rDen * rDen) = D2 * rDen * rDen * (16 * S) := Nat.mul_comm _ _
      rw [← hcomm, ← Nat.add_sub_assoc hden_pos]
      exact Nat.sub_le_sub_right (Nat.add_le_add_right hnum _) 1
    calc (S * a * rNum * rNum + D2 * rDen * rDen - 1) / (D2 * rDen * rDen)
        ≤ 16 * S := h1'
      _ ≤ S * 16384 := by rw [Nat.mul_comm 16 S]; exact Nat.mul_le_mul_left S (by decide)
  induction l with
  | nil =>
    intro cumCa prevPa acc accR hpa hr4 hacc _
    simp only [w1TailReal, w1TailLoop]
    have hs := expNegHi_argFloor_ge cumCa rNum rDen hr
    have ha := expNegLo_argCeil_le prevPa rNum rDen hr (harg_bd prevPa hpa hr4)
    have h1 : Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ ((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ)) := by positivity
      linarith
    have ha_le_S : expNegLo (argCeil prevPa rNum rDen) ≤ S := by
      have : ((expNegLo (argCeil prevPa rNum rDen) : ℕ) : ℝ) / (S : ℝ) ≤ 1 := ha.trans h1
      rw [div_le_one S_pos] at this; exact_mod_cast this
    have hdiff : 1 - Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ))) ≤
        ((S - expNegLo (argCeil prevPa rNum rDen) : ℕ) : ℝ) / (S : ℝ) := by
      rw [Nat.cast_sub ha_le_S, sub_div, div_self S_pos.ne']; linarith
    have hprod : Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((cumCa : ℝ) / (D2 : ℝ))) *
          (1 - Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ)))) ≤
        ((mulCeilS (expNegHi (argFloor cumCa rNum rDen)) (S - expNegLo (argCeil prevPa rNum rDen)) : ℕ) : ℝ) / (S : ℝ) :=
      (mul_le_mul hs hdiff (sub_nonneg.mpr h1) (by positivity)).trans (mulCeilS_ge _ _)
    rw [Nat.cast_add, add_div]; linarith
  | cons c rs ih =>
    intro cumCa prevPa acc accR hpa hr4 hacc hbd
    simp only [w1TailReal, w1TailLoop]
    have hc_pa : c.pa ≤ D2 := hbd c (List.mem_cons_self ..)
    have hs := expNegHi_argFloor_ge cumCa rNum rDen hr
    have hnext := expNegHi_argFloor_ge c.pa rNum rDen hr
    have hprev := expNegLo_argCeil_le prevPa rNum rDen hr (harg_bd prevPa hpa hr4)
    have hdiff : Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((c.pa : ℝ) / (D2 : ℝ))) -
          Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ))) ≤
        ((if expNegLo (argCeil prevPa rNum rDen) ≤ expNegHi (argFloor c.pa rNum rDen) then
            expNegHi (argFloor c.pa rNum rDen) - expNegLo (argCeil prevPa rNum rDen) else 0 : ℕ) : ℝ) / (S : ℝ) := by
      split_ifs with hle
      · rw [Nat.cast_sub hle, sub_div]; linarith
      · simp only [Nat.cast_zero, zero_div]
        have : ((expNegHi (argFloor c.pa rNum rDen) : ℕ) : ℝ) ≤ (expNegLo (argCeil prevPa rNum rDen) : ℝ) := by
          exact_mod_cast (Nat.le_of_not_le hle)
        have : ((expNegHi (argFloor c.pa rNum rDen) : ℕ) : ℝ) / (S : ℝ) ≤
            ((expNegLo (argCeil prevPa rNum rDen) : ℕ) : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right this S_pos.le
        linarith
    have hprod : Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((cumCa : ℝ) / (D2 : ℝ))) *
          (Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((c.pa : ℝ) / (D2 : ℝ))) -
           Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ)))) ≤
        ((mulCeilS (expNegHi (argFloor cumCa rNum rDen))
          (if expNegLo (argCeil prevPa rNum rDen) ≤ expNegHi (argFloor c.pa rNum rDen) then
            expNegHi (argFloor c.pa rNum rDen) - expNegLo (argCeil prevPa rNum rDen) else 0) : ℕ) : ℝ) / (S : ℝ) := by
      have hterm_le : Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((cumCa : ℝ) / (D2 : ℝ))) *
          (Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((c.pa : ℝ) / (D2 : ℝ))) -
           Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ)))) ≤
          ((expNegHi (argFloor cumCa rNum rDen) : ℕ) : ℝ) / (S : ℝ) *
          (((if expNegLo (argCeil prevPa rNum rDen) ≤ expNegHi (argFloor c.pa rNum rDen) then
              expNegHi (argFloor c.pa rNum rDen) - expNegLo (argCeil prevPa rNum rDen) else 0 : ℕ) : ℝ) / (S : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiff
          (Real.exp_pos (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((cumCa : ℝ) / (D2 : ℝ)))).le
        let d := (if expNegLo (argCeil prevPa rNum rDen) ≤ expNegHi (argFloor c.pa rNum rDen) then
            expNegHi (argFloor c.pa rNum rDen) - expNegLo (argCeil prevPa rNum rDen) else 0 : ℕ)
        have h2 := mul_le_mul_of_nonneg_right hs (div_nonneg (Nat.cast_nonneg d) S_pos.le)
        exact h1.trans h2
      exact hterm_le.trans (mulCeilS_ge _ _)
    have hacc' : accR + Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((cumCa : ℝ) / (D2 : ℝ))) *
          (Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((c.pa : ℝ) / (D2 : ℝ))) -
           Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((prevPa : ℝ) / (D2 : ℝ)))) ≤
        ((acc + mulCeilS (expNegHi (argFloor cumCa rNum rDen))
          (if expNegLo (argCeil prevPa rNum rDen) ≤ expNegHi (argFloor c.pa rNum rDen) then
            expNegHi (argFloor c.pa rNum rDen) - expNegLo (argCeil prevPa rNum rDen) else 0) : ℕ) : ℝ) / (S : ℝ) := by
      rw [Nat.cast_add, add_div]; linarith
    have hres := ih (cumCa + c.ca) c.pa _ _ hc_pa hr4 hacc' (fun d hd => hbd d (List.mem_cons_of_mem _ hd))
    rw [Nat.cast_add, add_div] at hres
    linarith

theorem w1Hi_sound (cs : List CellSpec) (rNum rDen : ℕ) (hr : 0 < rDen) (hr4 : rNum ≤ 4 * rDen)
    (hbd : ∀ c ∈ cs, c.pa ≤ D2) :
    w1Real cs (((rNum : ℝ) / (rDen : ℝ)) ^ 2) ≤ ((w1Hi cs rNum rDen : ℕ) : ℝ) / (S : ℝ) := by
  cases cs with
  | nil => simp [w1Real, w1Raw, w1Hi, div_self S_pos.ne']
  | cons c0 rest =>
    rw [w1Real_cons_eq, w1Hi, Nat.cast_min, ← min_div_div_right S_pos.le, div_self S_pos.ne']
    refine le_min (by
      rw [← w1Real_cons_eq]
      exact w1Real_le_one (c0 :: rest) (sq_nonneg _)) ?_
    exact w1TailLoop_sound rNum rDen hr rest c0.ca c0.pa (expNegHi (argFloor c0.pa rNum rDen))
      (Real.exp (-((rNum : ℝ) / (rDen : ℝ)) ^ 2 * ((c0.pa : ℝ) / (D2 : ℝ))))
      (hbd c0 (List.mem_cons_self ..)) hr4 (expNegHi_argFloor_ge c0.pa rNum rDen hr)
      (fun d hd => hbd d (List.mem_cons_of_mem _ hd))

lemma gaussPtHi_sound (rNum rDen : ℕ) (hr : 0 < rDen) :
    Real.exp (-Real.pi * ((rNum : ℝ) / (rDen : ℝ)) ^ 2 / 2) ≤
      ((gaussPtHi rNum rDen : ℕ) : ℝ) / (S : ℝ) := by
  unfold gaussPtHi
  refine le_trans (Real.exp_le_exp.mpr ?_) (expNegHi_sound _)
  have hf := floor_div_le (S * piLoNum * rNum * rNum) (2 * piLoDen * rDen * rDen)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) piLoDen_pos_nat) hr) hr)
  have hle : ((S * piLoNum * rNum * rNum / (2 * piLoDen * rDen * rDen) : ℕ) : ℝ) / (S : ℝ) ≤
      ((piLoNum : ℝ) / (piLoDen : ℝ)) * ((rNum : ℝ) / (rDen : ℝ)) ^ 2 / 2 := by
    rw [div_le_iff₀ S_pos]
    calc _ ≤ ((S * piLoNum * rNum * rNum : ℕ) : ℝ) / ((2 * piLoDen * rDen * rDen : ℕ) : ℝ) := hf
      _ = ((piLoNum : ℝ) / (piLoDen : ℝ)) * ((rNum : ℝ) / (rDen : ℝ)) ^ 2 / 2 * (S : ℝ) := by
        have hpd := piLoDen_pos.ne'; have hrR : (rDen : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
        push_cast; field_simp [hpd, hrR]
  have hpi := pi_ge_piLo
  have hr2 : 0 ≤ ((rNum : ℝ) / (rDen : ℝ)) ^ 2 / 2 := by positivity
  rw [neg_div]; nlinarith

private lemma gauss_slice_le (a lo hi : ℝ) (ha : 0 < a) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) :
    (a * hi ^ 2 ≤ 1 → ∫ r in lo..hi, Real.exp (-a * r ^ 2 / 2) ≤ (hi - lo) * Real.exp (-a * ((lo + hi) / 2) ^ 2 / 2)) ∧
    (1 ≤ a * lo ^ 2 → ∫ r in lo..hi, Real.exp (-a * r ^ 2 / 2) ≤ (hi - lo) * (Real.exp (-a * lo ^ 2 / 2) + Real.exp (-a * hi ^ 2 / 2)) / 2) ∧
    ∫ r in lo..hi, Real.exp (-a * r ^ 2 / 2) ≤ (hi - lo) * Real.exp (-a * lo ^ 2 / 2) := by
  have hcont : Continuous (fun r : ℝ => Real.exp (-a * r ^ 2 / 2)) := by fun_prop
  have hd1 : ∀ r : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2 / 2)) (-a * r * Real.exp (-a * r ^ 2 / 2)) r := by
    intro r
    have h := (Real.hasDerivAt_exp (-a * r ^ 2 / 2)).comp r (((hasDerivAt_pow 2 r).const_mul (-a)).div_const 2)
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  have hd2 : ∀ r : ℝ, HasDerivAt (fun x : ℝ => -a * x * Real.exp (-a * x ^ 2 / 2))
      (a * (a * r ^ 2 - 1) * Real.exp (-a * r ^ 2 / 2)) r := by
    intro r
    have h := ((hasDerivAt_id r).const_mul (-a)).mul (hd1 r)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hanti : ∀ r ∈ Icc lo hi, Real.exp (-a * r ^ 2 / 2) ≤ Real.exp (-a * lo ^ 2 / 2) := by
    intro r hr
    refine Real.exp_le_exp.mpr ?_
    have : lo ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  ·
    intro hconc
    set m := (lo + hi) / 2
    have htan : ∀ r ∈ Icc lo hi,
        Real.exp (-a * r ^ 2 / 2) ≤ Real.exp (-a * m ^ 2 / 2) + (-a * m * Real.exp (-a * m ^ 2 / 2)) * (r - m) := by
      intro r hr
      have hd1_anti : AntitoneOn (fun x : ℝ => -a * x * Real.exp (-a * x ^ 2 / 2)) (Icc lo hi) :=
        antitoneOn_of_deriv_nonpos (convex_Icc lo hi)
          (by fun_prop) (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hd2 x).deriv]
            have hxm : x ≤ hi := (interior_subset hx).2
            have hx0 : 0 ≤ x := hlo.trans (interior_subset hx).1
            have hsq : x ^ 2 ≤ hi ^ 2 := by nlinarith
            have : a * x ^ 2 ≤ 1 := by nlinarith
            have : a * (a * x ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos _).le)
      let g := fun x : ℝ => Real.exp (-a * m ^ 2 / 2) + (-a * m * Real.exp (-a * m ^ 2 / 2)) * (x - m) - Real.exp (-a * x ^ 2 / 2)
      have hgd : ∀ x : ℝ, HasDerivAt g (-a * m * Real.exp (-a * m ^ 2 / 2) - (-a * x * Real.exp (-a * x ^ 2 / 2))) x := by
        intro x
        have hlin : HasDerivAt (fun y : ℝ => Real.exp (-a * m ^ 2 / 2) + (-a * m * Real.exp (-a * m ^ 2 / 2)) * (y - m))
            (-a * m * Real.exp (-a * m ^ 2 / 2)) x := by
          have h := (hasDerivAt_const x (Real.exp (-a * m ^ 2 / 2))).add
            (((hasDerivAt_id x).sub_const m).const_mul (-a * m * Real.exp (-a * m ^ 2 / 2)))
          exact h.congr_deriv (by ring)
        exact hlin.sub (hd1 x)
      have hm_in : m ∈ Icc lo hi := ⟨by change lo ≤ (lo + hi) / 2; linarith, by change (lo + hi) / 2 ≤ hi; linarith⟩
      rcases le_total m r with hmr | hrm
      · have hmono : MonotoneOn g (Icc m hi) := monotoneOn_of_deriv_nonneg (convex_Icc m hi)
          (by fun_prop)
          (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hgd x).deriv]
            have hx' := interior_subset hx
            have := hd1_anti hm_in ⟨hm_in.1.trans hx'.1, hx'.2⟩ hx'.1
            linarith)
        have := hmono ⟨le_rfl, hm_in.2⟩ ⟨hmr, hr.2⟩ hmr
        simp only [g, sub_self, mul_zero, add_zero] at this; linarith
      · have hanti_g : AntitoneOn g (Icc lo m) := antitoneOn_of_deriv_nonpos (convex_Icc lo m)
          (by fun_prop)
          (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hgd x).deriv]
            have hx' := interior_subset hx
            have := hd1_anti ⟨hx'.1, hx'.2.trans hm_in.2⟩ hm_in hx'.2
            linarith)
        have := hanti_g ⟨hr.1, hrm⟩ ⟨hm_in.1, le_rfl⟩ hrm
        simp only [g, sub_self, mul_zero, add_zero] at this; linarith
    have hint1 : IntervalIntegrable (fun r : ℝ => Real.exp (-a * r ^ 2 / 2)) volume lo hi := hcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun r : ℝ => Real.exp (-a * m ^ 2 / 2) + (-a * m * Real.exp (-a * m ^ 2 / 2)) * (r - m)) volume lo hi :=
      (by fun_prop : Continuous (fun r : ℝ => Real.exp (-a * m ^ 2 / 2) + (-a * m * Real.exp (-a * m ^ 2 / 2)) * (r - m))).intervalIntegrable _ _
    calc ∫ r in lo..hi, Real.exp (-a * r ^ 2 / 2)
        ≤ ∫ r in lo..hi, (Real.exp (-a * m ^ 2 / 2) + (-a * m * Real.exp (-a * m ^ 2 / 2)) * (r - m)) :=
          intervalIntegral.integral_mono_on hhi hint1 hint2 htan
      _ = (hi - lo) * Real.exp (-a * m ^ 2 / 2) := by
          have hlin : ∫ r in lo..hi, (r - m) = 0 := by
            have hid : ∫ r in lo..hi, r = (hi ^ 2 - lo ^ 2) / 2 := integral_id
            have h1 : IntervalIntegrable (fun r : ℝ => r) volume lo hi :=
              (by fun_prop : Continuous fun r : ℝ => r).intervalIntegrable (μ := volume) lo hi
            rw [intervalIntegral.integral_sub h1 intervalIntegrable_const, hid, intervalIntegral.integral_const]
            simp [m, smul_eq_mul]; ring
          have hint_lin : IntervalIntegrable (fun r : ℝ => (-a * m * Real.exp (-a * m ^ 2 / 2)) * (r - m)) volume lo hi :=
            (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_lin,
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlin]
          simp [smul_eq_mul]
  ·
    intro hconv
    have hcvx : ConvexOn ℝ (Icc lo hi) (fun r : ℝ => Real.exp (-a * r ^ 2 / 2)) :=
      have hderiv1 : deriv (fun r : ℝ => Real.exp (-a * r ^ 2 / 2)) = fun r => -a * r * Real.exp (-a * r ^ 2 / 2) :=
        funext fun r => (hd1 r).deriv
      convexOn_of_deriv2_nonneg (convex_Icc lo hi) hcont.continuousOn
        (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
        (fun x _ => by rw [hderiv1]; exact (hd2 x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          change 0 ≤ deriv (deriv (fun r : ℝ => Real.exp (-a * r ^ 2 / 2))) x
          rw [hderiv1, (hd2 x).deriv]
          have hxl : lo ≤ x := (interior_subset hx).1
          have hsq : lo ^ 2 ≤ x ^ 2 := by nlinarith
          have : 1 ≤ a * x ^ 2 := by nlinarith
          have : 0 ≤ a * (a * x ^ 2 - 1) := mul_nonneg ha.le (by linarith)
          exact mul_nonneg this (Real.exp_pos _).le)
    by_cases heq : lo = hi
    · subst heq; simp
    · have hpos_len : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne hhi heq)
      have hsec : ∀ r ∈ Icc lo hi,
          Real.exp (-a * r ^ 2 / 2) ≤
            (hi - r) / (hi - lo) * Real.exp (-a * lo ^ 2 / 2) + (r - lo) / (hi - lo) * Real.exp (-a * hi ^ 2 / 2) := by
        intro r hr
        have ht1 : 0 ≤ (hi - r) / (hi - lo) := div_nonneg (sub_nonneg.mpr hr.2) hpos_len.le
        have ht2 : 0 ≤ (r - lo) / (hi - lo) := div_nonneg (sub_nonneg.mpr hr.1) hpos_len.le
        have hsum : (hi - r) / (hi - lo) + (r - lo) / (hi - lo) = 1 := by field_simp [hpos_len.ne']; ring
        have hpt : (hi - r) / (hi - lo) * lo + (r - lo) / (hi - lo) * hi = r := by field_simp [hpos_len.ne']; ring
        have := hcvx.2 (left_mem_Icc.mpr hhi) (right_mem_Icc.mpr hhi) ht1 ht2 hsum
        simpa [smul_eq_mul, hpt] using this
      calc ∫ r in lo..hi, Real.exp (-a * r ^ 2 / 2)
          ≤ ∫ r in lo..hi, ((hi - r) / (hi - lo) * Real.exp (-a * lo ^ 2 / 2) + (r - lo) / (hi - lo) * Real.exp (-a * hi ^ 2 / 2)) :=
            intervalIntegral.integral_mono_on hhi (hcont.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) hsec
        _ = (hi - lo) * (Real.exp (-a * lo ^ 2 / 2) + Real.exp (-a * hi ^ 2 / 2)) / 2 := by
            have h1 : ∫ r in lo..hi, (hi - r) / (hi - lo) = (hi - lo) / 2 := by
              have hsub : ∫ r in lo..hi, (hi - r) = (hi - lo) ^ 2 / 2 := by
                have hci : ∫ _r in lo..hi, hi = (hi - lo) * hi := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]
                have hid : ∫ r in lo..hi, r = (hi ^ 2 - lo ^ 2) / 2 := integral_id
                have hri : IntervalIntegrable (fun r : ℝ => r) volume lo hi :=
                  (by fun_prop : Continuous fun r : ℝ => r).intervalIntegrable (μ := volume) lo hi
                rw [intervalIntegral.integral_sub intervalIntegrable_const hri, hci, hid]
                ring
              rw [intervalIntegral.integral_div, hsub]; field_simp [hpos_len.ne']
            have h2 : ∫ r in lo..hi, (r - lo) / (hi - lo) = (hi - lo) / 2 := by
              have hsub : ∫ r in lo..hi, (r - lo) = (hi - lo) ^ 2 / 2 := by
                have hci : ∫ _r in lo..hi, lo = (hi - lo) * lo := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]
                have hid : ∫ r in lo..hi, r = (hi ^ 2 - lo ^ 2) / 2 := integral_id
                have hri : IntervalIntegrable (fun r : ℝ => r) volume lo hi :=
                  (by fun_prop : Continuous fun r : ℝ => r).intervalIntegrable (μ := volume) lo hi
                rw [intervalIntegral.integral_sub hri intervalIntegrable_const, hid, hci]
                ring
              rw [intervalIntegral.integral_div, hsub]; field_simp [hpos_len.ne']
            rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
              intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, h1, h2]
            ring
  ·
    calc ∫ r in lo..hi, Real.exp (-a * r ^ 2 / 2)
        ≤ ∫ _r in lo..hi, Real.exp (-a * lo ^ 2 / 2) :=
          intervalIntegral.integral_mono_on hhi (hcont.intervalIntegrable _ _) intervalIntegrable_const hanti
      _ = (hi - lo) * Real.exp (-a * lo ^ 2 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]

theorem gaussSliceHi_sound (hDen k : ℕ) (hh : 0 < hDen) :
    ∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
      Real.exp (-Real.pi * r ^ 2 / 2) ≤
      ((gaussSliceHi k hDen : ℕ) : ℝ) / (S : ℝ) / (hDen : ℝ) := by
  have hhR : (0 : ℝ) < (hDen : ℝ) := by exact_mod_cast hh
  have hlen : (((k + 1 : ℕ) : ℝ) / (hDen : ℝ)) - ((k : ℝ) / (hDen : ℝ)) = 1 / (hDen : ℝ) := by
    push_cast; field_simp [hhR.ne']; ring
  have hstep : ∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
      Real.exp (-Real.pi * r ^ 2 / 2) ≤
      ∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
        Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * r ^ 2 / 2) :=
    intervalIntegral.integral_mono_on (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hhR.le)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun r _ => Real.exp_le_exp.mpr (by have := pi_ge_piLo; nlinarith [sq_nonneg r]))
  have hgs := gauss_slice_le ((piLoNum : ℝ) / (piLoDen : ℝ)) ((k : ℝ) / (hDen : ℝ)) (((k + 1 : ℕ) : ℝ) / (hDen : ℝ))
    (by norm_num [piLoNum, piLoDen]) (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hhR.le)
  have hpt : ∀ rn rd : ℕ, 0 < rd →
      Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ 2 / 2) ≤
        ((gaussPtHi rn rd : ℕ) : ℝ) / (S : ℝ) := by
    intro rn rd hrd
    unfold gaussPtHi
    refine le_trans (Real.exp_le_exp.mpr ?_) (expNegHi_sound _)
    have hf := floor_div_le (S * piLoNum * rn * rn) (2 * piLoDen * rd * rd)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) piLoDen_pos_nat) hrd) hrd)
    have hle : ((S * piLoNum * rn * rn / (2 * piLoDen * rd * rd) : ℕ) : ℝ) / (S : ℝ) ≤
        ((piLoNum : ℝ) / (piLoDen : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ 2 / 2 := by
      rw [div_le_iff₀ S_pos]
      calc _ ≤ ((S * piLoNum * rn * rn : ℕ) : ℝ) / ((2 * piLoDen * rd * rd : ℕ) : ℝ) := hf
        _ = ((piLoNum : ℝ) / (piLoDen : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ 2 / 2 * (S : ℝ) := by
          have hpd := piLoDen_pos.ne'; have hrR : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
          push_cast; field_simp [hpd, hrR]
    rw [neg_div]; linarith
  refine hstep.trans ?_
  unfold gaussSliceHi
  split_ifs with h1 h2
  · have hconc : ((piLoNum : ℝ) / (piLoDen : ℝ)) * (((k + 1 : ℕ) : ℝ) / (hDen : ℝ)) ^ 2 ≤ 1 := by
      have hk : (((k + 1 : ℕ) : ℝ) / (hDen : ℝ)) ≤ 56 / 100 := by
        rw [div_le_iff₀ hhR]
        have : (((k + 1) * 100 : ℕ) : ℝ) ≤ ((56 * hDen : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this ⊢; linarith
      have hpi : ((piLoNum : ℝ) / (piLoDen : ℝ)) = 3.1415926 := by norm_num [piLoNum, piLoDen]
      rw [hpi]; nlinarith [show 0 ≤ (((k + 1 : ℕ) : ℝ) / (hDen : ℝ)) by positivity]
    have hmid : (((k : ℝ) / (hDen : ℝ)) + (((k + 1 : ℕ) : ℝ) / (hDen : ℝ))) / 2 = ((2 * k + 1 : ℕ) : ℝ) / ((2 * hDen : ℕ) : ℝ) := by
      push_cast; field_simp [hhR.ne']; ring
    calc _ ≤ (1 / (hDen : ℝ)) * Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * (((k : ℝ) / (hDen : ℝ) + ((k + 1 : ℕ) : ℝ) / (hDen : ℝ)) / 2) ^ 2 / 2) := by
          rw [← hlen]; exact hgs.1 hconc
      _ = (1 / (hDen : ℝ)) * Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * (((2 * k + 1 : ℕ) : ℝ) / ((2 * hDen : ℕ) : ℝ)) ^ 2 / 2) := by rw [hmid]
      _ ≤ (1 / (hDen : ℝ)) * (((gaussPtHi (2 * k + 1) (2 * hDen) : ℕ) : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpt (2 * k + 1) (2 * hDen) (by positivity)) (by positivity)
      _ = _ := by ring
  · have hconv : 1 ≤ ((piLoNum : ℝ) / (piLoDen : ℝ)) * ((k : ℝ) / (hDen : ℝ)) ^ 2 := by
      have hk : (57 : ℝ) / 100 ≤ (k : ℝ) / (hDen : ℝ) := by
        rw [le_div_iff₀ hhR]
        have : ((57 * hDen : ℕ) : ℝ) ≤ ((k * 100 : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith
      have hpi : ((piLoNum : ℝ) / (piLoDen : ℝ)) = 3.1415926 := by norm_num [piLoNum, piLoDen]
      rw [hpi]; nlinarith
    have htrap := hgs.2.1 hconv
    rw [hlen] at htrap
    have hp1 := hpt k hDen hh
    have hp2 := hpt (k + 1) hDen hh
    have hceil : (((gaussPtHi k hDen : ℕ) : ℝ) + ((gaussPtHi (k + 1) hDen : ℕ) : ℝ)) / 2 ≤
        (((gaussPtHi k hDen + gaussPtHi (k + 1) hDen + 1) / 2 : ℕ) : ℝ) := by
      have := ceil_div_ge (gaussPtHi k hDen + gaussPtHi (k + 1) hDen) 2 (by decide)
      push_cast at this ⊢; linarith
    calc _ ≤ (1 / (hDen : ℝ)) * (Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * ((k : ℝ) / (hDen : ℝ)) ^ 2 / 2) +
          Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * (((k + 1 : ℕ) : ℝ) / (hDen : ℝ)) ^ 2 / 2)) / 2 := htrap
      _ ≤ (1 / (hDen : ℝ)) * ((((gaussPtHi k hDen : ℕ) : ℝ) / (S : ℝ) + ((gaussPtHi (k + 1) hDen : ℕ) : ℝ) / (S : ℝ)) / 2) := by
          have := add_le_add hp1 hp2; linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / (hDen : ℝ) / 2 by positivity)]
      _ ≤ (1 / (hDen : ℝ)) * ((((gaussPtHi k hDen + gaussPtHi (k + 1) hDen + 1) / 2 : ℕ) : ℝ) / (S : ℝ)) := by
          rw [← add_div, div_div, mul_comm (S : ℝ) 2, ← div_div]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hceil S_pos.le) (by positivity)
      _ = _ := by ring
  · have hmon := hgs.2.2
    rw [hlen] at hmon
    calc _ ≤ (1 / (hDen : ℝ)) * Real.exp (-((piLoNum : ℝ) / (piLoDen : ℝ)) * ((k : ℝ) / (hDen : ℝ)) ^ 2 / 2) := hmon
      _ ≤ (1 / (hDen : ℝ)) * (((gaussPtHi k hDen : ℕ) : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpt k hDen hh) (by positivity)
      _ = _ := by ring

theorem sliceBound_sound (cs : List CellSpec) (hsort : checkSortedPa cs = true)
    (hbd : ∀ c ∈ cs, c.pa ≤ D2) (hDen k : ℕ) (hh : 0 < hDen) (hk : k < 4 * hDen) :
    ∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
      Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cs (r ^ 2)) ^ 2 ≤
      ((sliceBound cs hDen k : ℕ) : ℝ) / (S : ℝ) := by
  have hhR : (0 : ℝ) < (hDen : ℝ) := by exact_mod_cast hh
  have hle : (k : ℝ) / (hDen : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (hDen : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hhR.le
  have hw_cont : Continuous (fun r : ℝ => w1Real cs (r ^ 2)) := by
    have : ∀ l acc, Continuous (fun t : ℝ => w1Raw t l acc) := fun l => by
      induction l with
      | nil => intro acc; simp only [w1Raw]; fun_prop
      | cons c rs ih => intro acc; simp only [w1Raw]; exact (by fun_prop : Continuous _).add (ih _)
    exact (this cs 0).comp (continuous_pow 2)
  have hw_hi := w1Hi_sound cs k hDen hh (by omega) hbd
  have hpw : ∀ r ∈ Icc ((k : ℝ) / (hDen : ℝ)) (((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
      Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cs (r ^ 2)) ^ 2 ≤
      Real.exp (-Real.pi * r ^ 2 / 2) * (((w1Hi cs k hDen : ℕ) : ℝ) / (S : ℝ)) ^ 2 := by
    intro r hr
    have h1 : w1Real cs (r ^ 2) ≤ w1Real cs (((k : ℝ) / (hDen : ℝ)) ^ 2) :=
      w1Real_antitone cs hsort (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hr.1 2)
    have h2 : (w1Real cs (r ^ 2)) ^ 2 ≤ (((w1Hi cs k hDen : ℕ) : ℝ) / (S : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (w1Real_nonneg cs (sq_nonneg _)) (h1.trans hw_hi) 2
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hint : ∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
      Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cs (r ^ 2)) ^ 2 ≤
      (∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)),
        Real.exp (-Real.pi * r ^ 2 / 2)) * (((w1Hi cs k hDen : ℕ) : ℝ) / (S : ℝ)) ^ 2 := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hle
      (((by fun_prop : Continuous (fun r : ℝ => Real.exp (-Real.pi * r ^ 2 / 2))).mul (hw_cont.pow 2)).intervalIntegrable (μ := volume) _ _)
      (((by fun_prop : Continuous (fun r : ℝ => Real.exp (-Real.pi * r ^ 2 / 2))).mul continuous_const).intervalIntegrable (μ := volume) _ _) hpw
  have hg := gaussSliceHi_sound hDen k hh
  have hw2 : (((w1Hi cs k hDen : ℕ) : ℝ) / (S : ℝ)) ^ 2 ≤ ((mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen) : ℕ) : ℝ) / (S : ℝ) := by
    rw [sq]; exact mulCeilS_ge _ _
  have hprod : ((gaussSliceHi k hDen : ℕ) : ℝ) / (S : ℝ) / (hDen : ℝ) *
      (((mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen) : ℕ) : ℝ) / (S : ℝ)) ≤
      ((sliceBound cs hDen k : ℕ) : ℝ) / (S : ℝ) := by
    unfold sliceBound
    have hm1 := mulCeilS_ge (gaussSliceHi k hDen) (mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen))
    have hc := ceil_div_ge (mulCeilS (gaussSliceHi k hDen) (mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen))) hDen hh
    have hlhs : ((gaussSliceHi k hDen : ℕ) : ℝ) / (S : ℝ) / (hDen : ℝ) *
        (((mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen) : ℕ) : ℝ) / (S : ℝ)) =
        (((gaussSliceHi k hDen : ℕ) : ℝ) / (S : ℝ) *
          (((mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen) : ℕ) : ℝ) / (S : ℝ))) / (hDen : ℝ) := by ring
    rw [hlhs]
    calc _ ≤ (((mulCeilS (gaussSliceHi k hDen) (mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen)) : ℕ) : ℝ) / (S : ℝ)) / (hDen : ℝ) :=
          div_le_div_of_nonneg_right hm1 hhR.le
      _ = ((mulCeilS (gaussSliceHi k hDen) (mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen)) : ℕ) : ℝ) / (hDen : ℝ) / (S : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hc S_pos.le
  calc _ ≤ (∫ r in ((k : ℝ) / (hDen : ℝ))..(((k + 1 : ℕ) : ℝ) / (hDen : ℝ)), Real.exp (-Real.pi * r ^ 2 / 2)) *
        (((w1Hi cs k hDen : ℕ) : ℝ) / (S : ℝ)) ^ 2 := hint
    _ ≤ (((gaussSliceHi k hDen : ℕ) : ℝ) / (S : ℝ) / (hDen : ℝ)) *
        (((mulCeilS (w1Hi cs k hDen) (w1Hi cs k hDen) : ℕ) : ℝ) / (S : ℝ)) :=
        mul_le_mul hg hw2 (by positivity) (by positivity)
    _ ≤ ((sliceBound cs hDen k : ℕ) : ℝ) / (S : ℝ) := hprod

theorem gauss_tail_le :
    ∫ r in Set.Ioi (4 : ℝ), Real.exp (-Real.pi * r ^ 2 / 2) ≤ (1 : ℝ) / 1000000000 := by
  have hpw : ∀ r ∈ Set.Ioi (4 : ℝ),
      Real.exp (-Real.pi * r ^ 2 / 2) ≤ Real.exp (-6 * r) := by
    intro r hr
    apply Real.exp_le_exp.mpr
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hr4 : (4 : ℝ) < r := Set.mem_Ioi.mp hr
    have h1 : 12 * r ≤ Real.pi * r ^ 2 := by nlinarith
    linarith
  have hint_exp : IntegrableOn (fun r : ℝ => Real.exp (-6 * r)) (Ioi (4 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (show (-6 : ℝ) < 0 by norm_num) (4 : ℝ)
  have hint_g : IntegrableOn (fun r : ℝ => Real.exp (-Real.pi * r ^ 2 / 2)) (Ioi (4 : ℝ)) volume :=
    hint_exp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpw r hr)
  have hle := setIntegral_mono_on hint_g hint_exp measurableSet_Ioi hpw
  have heval : ∫ r in Ioi (4 : ℝ), Real.exp (-6 * r) = Real.exp (-24) / 6 := by
    have h := integral_exp_mul_Ioi (show (-6 : ℝ) < 0 by norm_num) (4 : ℝ)
    rw [h]; norm_num
  have hexp24 : Real.exp (-24) / 6 ≤ (1 : ℝ) / 1000000000 := by
    have h1 : ((8 : ℝ) / 3) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hpow : ((8 : ℝ) / 3) ^ 24 ≤ Real.exp 24 := by
      calc ((8 : ℝ) / 3) ^ 24 ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h1 24
        _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]
    calc (Real.exp 24)⁻¹ / 6 ≤ (((8 : ℝ) / 3) ^ 24)⁻¹ / 6 := by
          gcongr
      _ ≤ 1 / 1000000000 := by norm_num
  linarith

theorem certified_integral_le :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cells (r ^ 2)) ^ 2 ≤
      (683 : ℝ) / 1000 := by
  have hbd : ∀ c ∈ cells, c.pa ≤ D2 := by
    have hcheck : cells.all (fun c => decide (c.pa ≤ D2)) = true := by decide +kernel
    exact fun c hc => of_decide_eq_true (List.all_eq_true.mp hcheck c hc)
  have hsum_all : sumSlices cells 40 (List.range 160) = totalBound := by
    have hsplit : ∀ a b : List ℕ, sumSlices cells 40 (a ++ b) = sumSlices cells 40 a + sumSlices cells 40 b := by
      intro a b; induction a with
      | nil => simp [sumSlices]
      | cons x r ih => simp [sumSlices, ih]; omega
    have hr : List.range 160 =
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++
        [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ++
        [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] ++
        [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] ++
        [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] ++
        [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] ++
        [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] ++
        [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by decide
    rw [hr]; simp only [hsplit, slice_sum_0, slice_sum_1, slice_sum_2, slice_sum_3,
      slice_sum_4, slice_sum_5, slice_sum_6, slice_sum_7]
    rfl
  set f : ℝ → ℝ := fun r => Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cells (r ^ 2)) ^ 2
  have hf_cont : Continuous f := by
    have : ∀ l acc, Continuous (fun t : ℝ => w1Raw t l acc) := fun l => by
      induction l with
      | nil => intro acc; simp only [w1Raw]; fun_prop
      | cons c rs ih => intro acc; simp only [w1Raw]; exact (by fun_prop : Continuous _).add (ih _)
    exact (by fun_prop : Continuous _).mul (((this cells 0).comp (continuous_pow 2)).pow 2)
  have hf_nonneg : ∀ r : ℝ, 0 ≤ f r := fun r => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hfin_int : ∫ r in (0 : ℝ)..(4 : ℝ), f r ≤ ((sumSlices cells 40 (List.range 160) : ℕ) : ℝ) / (S : ℝ) := by
    have hsum_range : ∀ n : ℕ, n ≤ 160 →
        ∫ r in (0 : ℝ)..((n : ℝ) / 40), f r ≤ ((sumSlices cells 40 (List.range n) : ℕ) : ℝ) / (S : ℝ) := by
      intro n
      induction n with
      | zero => intro _; simp [sumSlices]
      | succ n ih =>
        intro hn
        have hstep := sliceBound_sound cells cells_sorted hbd 40 n (by decide) (by omega)
        change ∫ r in ((n : ℝ) / 40)..(((n + 1 : ℕ) : ℝ) / 40), f r ≤ ((sliceBound cells 40 n : ℕ) : ℝ) / (S : ℝ) at hstep
        have hadd := (intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := (n : ℝ) / 40) (c := ((n + 1 : ℕ) : ℝ) / 40)
          (μ := volume)
          (hf_cont.intervalIntegrable _ _)
          (hf_cont.intervalIntegrable _ _)).symm
        have hlr : List.range (n + 1) = List.range n ++ [n] := List.range_succ
        have hss : sumSlices cells 40 (List.range n ++ [n]) = sumSlices cells 40 (List.range n) + sliceBound cells 40 n := by
          clear hstep hadd
          induction List.range n with
          | nil => simp [sumSlices]
          | cons x r ihr => simp [sumSlices, ihr]; omega
        rw [hadd, hlr, hss, Nat.cast_add (sumSlices cells 40 (List.range n)), add_div]
        exact add_le_add (ih (by omega)) hstep
    have h160 : ((160 : ℕ) : ℝ) / 40 = 4 := by norm_num
    have := hsum_range 160 le_rfl
    rwa [h160] at this
  have hint_tail_g : IntegrableOn (fun r : ℝ => Real.exp (-Real.pi * r ^ 2 / 2)) (Ioi (4 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (show (-6 : ℝ) < 0 by norm_num) (4 : ℝ)).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr
        have hpi := Real.pi_gt_three
        have hr4 : (4 : ℝ) < r := Set.mem_Ioi.mp hr
        have h1 : 12 * r ≤ Real.pi * r ^ 2 := by
          calc 12 * r = 3 * 4 * r := by ring
            _ ≤ Real.pi * r * r := mul_le_mul_of_nonneg_right
                (mul_le_mul hpi.le hr4.le (by norm_num) (by linarith)) (by linarith)
            _ = Real.pi * r ^ 2 := by ring
        linarith)
  have hint_tail_f : IntegrableOn f (Ioi (4 : ℝ)) volume :=
    hint_tail_g.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (hf_nonneg r)]
      have hw := w1Real_le_one cells (sq_nonneg r)
      have hw0 := w1Real_nonneg cells (sq_nonneg r)
      have hw2 : (w1Real cells (r ^ 2)) ^ 2 ≤ 1 := by
        calc (w1Real cells (r ^ 2)) ^ 2 = w1Real cells (r ^ 2) * w1Real cells (r ^ 2) := sq _
          _ ≤ w1Real cells (r ^ 2) * 1 := mul_le_mul_of_nonneg_left hw hw0
          _ ≤ 1 := by linarith
      exact mul_le_of_le_one_right (Real.exp_pos _).le hw2)
  have hint_04 : IntegrableOn f (Ioc (0 : ℝ) 4) volume :=
    (hf_cont.intervalIntegrable (0 : ℝ) 4).1
  have hsplit_int : ∫ r in Ioi (0 : ℝ), f r = (∫ r in (0 : ℝ)..4, f r) + ∫ r in Ioi (4 : ℝ), f r := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 4 ∪ Ioi 4 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_04 hint_tail_f,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  have htail : ∫ r in Ioi (4 : ℝ), f r ≤ (1 : ℝ) / 1000000000 :=
    (setIntegral_mono_on hint_tail_f hint_tail_g measurableSet_Ioi fun r _ => by
      have hw := w1Real_le_one cells (sq_nonneg r)
      have hw0 := w1Real_nonneg cells (sq_nonneg r)
      have hw2 : (w1Real cells (r ^ 2)) ^ 2 ≤ 1 := by
        calc (w1Real cells (r ^ 2)) ^ 2 = w1Real cells (r ^ 2) * w1Real cells (r ^ 2) := sq _
          _ ≤ w1Real cells (r ^ 2) * 1 := mul_le_mul_of_nonneg_left hw hw0
          _ ≤ 1 := by linarith
      exact mul_le_of_le_one_right (Real.exp_pos _).le hw2).trans gauss_tail_le
  have htb : ((totalBound : ℕ) : ℝ) / (S : ℝ) ≤ (6829 : ℝ) / 10000 := by
    rw [div_le_iff₀ S_pos]
    have : ((totalBound : ℕ) : ℝ) ≤ 682900000000 := by exact_mod_cast totalBound_le
    have hSd : (S : ℝ) = 1000000000000 := by norm_num [S]
    linarith
  rw [hsum_all] at hfin_int
  linarith [hsplit_int, hfin_int, htail, htb]


theorem certified_split_le :
    (∫ r in (0 : ℝ)..4, Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cells (r ^ 2)) ^ 2) +
    (∫ r in Set.Ioi (4 : ℝ), Real.exp (-Real.pi * r ^ 2 / 2)) ≤ (683 : ℝ) / 1000 := by
  have hbd : ∀ c ∈ cells, c.pa ≤ D2 := by
    have hcheck : cells.all (fun c => decide (c.pa ≤ D2)) = true := by decide +kernel
    exact fun c hc => of_decide_eq_true (List.all_eq_true.mp hcheck c hc)
  have hsum_all : sumSlices cells 40 (List.range 160) = totalBound := by
    have hsplit : ∀ a b : List ℕ, sumSlices cells 40 (a ++ b) = sumSlices cells 40 a + sumSlices cells 40 b := by
      intro a b; induction a with
      | nil => simp [sumSlices]
      | cons x r ih => simp [sumSlices, ih]; omega
    have hr : List.range 160 =
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++
        [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ++
        [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] ++
        [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] ++
        [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] ++
        [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] ++
        [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] ++
        [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by decide
    rw [hr]; simp only [hsplit, slice_sum_0, slice_sum_1, slice_sum_2, slice_sum_3,
      slice_sum_4, slice_sum_5, slice_sum_6, slice_sum_7]
    rfl
  set f : ℝ → ℝ := fun r => Real.exp (-Real.pi * r ^ 2 / 2) * (w1Real cells (r ^ 2)) ^ 2
  have hf_cont : Continuous f := by
    have : ∀ l acc, Continuous (fun t : ℝ => w1Raw t l acc) := fun l => by
      induction l with
      | nil => intro acc; simp only [w1Raw]; fun_prop
      | cons c rs ih => intro acc; simp only [w1Raw]; exact (by fun_prop : Continuous _).add (ih _)
    exact (by fun_prop : Continuous _).mul (((this cells 0).comp (continuous_pow 2)).pow 2)
  have hfin_int : ∫ r in (0 : ℝ)..(4 : ℝ), f r ≤ ((sumSlices cells 40 (List.range 160) : ℕ) : ℝ) / (S : ℝ) := by
    have hsum_range : ∀ n : ℕ, n ≤ 160 →
        ∫ r in (0 : ℝ)..((n : ℝ) / 40), f r ≤ ((sumSlices cells 40 (List.range n) : ℕ) : ℝ) / (S : ℝ) := by
      intro n
      induction n with
      | zero => intro _; simp [sumSlices]
      | succ n ih =>
        intro hn
        have hstep := sliceBound_sound cells cells_sorted hbd 40 n (by decide) (by omega)
        change ∫ r in ((n : ℝ) / 40)..(((n + 1 : ℕ) : ℝ) / 40), f r ≤ ((sliceBound cells 40 n : ℕ) : ℝ) / (S : ℝ) at hstep
        have hadd := (intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := (n : ℝ) / 40) (c := ((n + 1 : ℕ) : ℝ) / 40)
          (μ := volume)
          (hf_cont.intervalIntegrable _ _)
          (hf_cont.intervalIntegrable _ _)).symm
        have hlr : List.range (n + 1) = List.range n ++ [n] := List.range_succ
        have hss : sumSlices cells 40 (List.range n ++ [n]) = sumSlices cells 40 (List.range n) + sliceBound cells 40 n := by
          clear hstep hadd
          induction List.range n with
          | nil => simp [sumSlices]
          | cons x r ihr => simp [sumSlices, ihr]; omega
        rw [hadd, hlr, hss, Nat.cast_add (sumSlices cells 40 (List.range n)), add_div]
        exact add_le_add (ih (by omega)) hstep
    have h160 : ((160 : ℕ) : ℝ) / 40 = 4 := by norm_num
    have := hsum_range 160 le_rfl
    rwa [h160] at this
  have htb : ((totalBound : ℕ) : ℝ) / (S : ℝ) ≤ (6829 : ℝ) / 10000 := by
    rw [div_le_iff₀ S_pos]
    have : ((totalBound : ℕ) : ℝ) ≤ 682900000000 := by exact_mod_cast totalBound_le
    have hSd : (S : ℝ) = 1000000000000 := by norm_num [S]
    linarith
  rw [hsum_all] at hfin_int
  linarith [hfin_int, gauss_tail_le, htb]

end Emst109.AnalyticSound
