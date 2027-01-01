module

public import EMST2DLB.LensArea
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace EMST2DLB

open Finset BigOperators MeasureTheory Set


private lemma exp_neg_alternating_bounds (m : ℕ) :
    ∀ x : ℝ, 0 ≤ x →
      (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * x ^ k / (Nat.factorial k : ℝ) := by
  induction m with
  | zero =>
    intro x hx
    simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ k ih =>
    have hstep_lb : ∀ x : ℝ, 0 ≤ x →
        (∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * x ^ j / (Nat.factorial j : ℝ)) ≤ Real.exp (-x) := by
      intro x hx
      let f : ℝ → ℝ := fun t => Real.exp (-t) -
        ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ)
      let f' : ℝ → ℝ := fun t =>
        (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ)) - Real.exp (-t)
      have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
        intro t
        have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        have hs : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * s ^ j / (Nat.factorial j : ℝ))
            (-(∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ))) t := by
          have hsum_d : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * s ^ j / (Nat.factorial j : ℝ))
              (∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * ((j : ℝ) * t ^ (j - 1)) / (Nat.factorial j : ℝ)) t := by
            have hd1 : ∀ j ∈ Finset.range (2 * k + 2),
                HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ j / (Nat.factorial j : ℝ))
                  ((-1 : ℝ) ^ j * ((j : ℝ) * t ^ (j - 1)) / (Nat.factorial j : ℝ)) t := by
              intro j _
              exact ((hasDerivAt_pow j t).const_mul ((-1 : ℝ) ^ j)).div_const (Nat.factorial j : ℝ)
            simpa using HasDerivAt.fun_sum hd1
          convert hsum_d using 1
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf0 : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
          field_simp [hj1, hf0]
        convert he.sub hs using 1
        dsimp only [f']; ring
      have hnonneg : ∀ t ∈ Icc (0 : ℝ) x, 0 ≤ f' t := fun t ht => by
        dsimp only [f']; linarith [(ih t ht.1).2]
      have hf'_cont : Continuous f' := by
        dsimp only [f']
        have hsum_cont : ∀ s : Finset ℕ, Continuous (fun t : ℝ => ∑ j ∈ s, (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
          | insert a t ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((continuous_const.mul (continuous_pow a)).div_const _).add ih
        exact (hsum_cont _).sub (Real.continuous_exp.comp continuous_neg)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hf'_cont.intervalIntegrable (μ := volume) 0 x)
      have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, f' t :=
        intervalIntegral.integral_nonneg hx fun t ht => hnonneg t ht
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        rw [Finset.sum_range_succ']
        have hz : ∀ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ (j + 1) * (0 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) = 0 := by
          intro j _; simp [zero_pow (Nat.succ_ne_zero j)]
        rw [Finset.sum_eq_zero hz]
        simp
      have hge : 0 ≤ f x := by linarith
      dsimp only [f] at hge
      linarith
    intro x hx
    refine ⟨hstep_lb x hx, ?_⟩
    let g : ℝ → ℝ := fun t =>
      (∑ j ∈ Finset.range (2 * k + 3), (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ)) - Real.exp (-t)
    let g' : ℝ → ℝ := fun t =>
      Real.exp (-t) - ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ)
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hs : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (2 * k + 3), (-1 : ℝ) ^ j * s ^ j / (Nat.factorial j : ℝ))
          (-(∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ))) t := by
        have hsum_d : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (2 * k + 3), (-1 : ℝ) ^ j * s ^ j / (Nat.factorial j : ℝ))
            (∑ j ∈ Finset.range (2 * k + 3), (-1 : ℝ) ^ j * ((j : ℝ) * t ^ (j - 1)) / (Nat.factorial j : ℝ)) t := by
          have hd1 : ∀ j ∈ Finset.range (2 * k + 3),
              HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ j / (Nat.factorial j : ℝ))
                ((-1 : ℝ) ^ j * ((j : ℝ) * t ^ (j - 1)) / (Nat.factorial j : ℝ)) t := by
            intro j _
            exact ((hasDerivAt_pow j t).const_mul ((-1 : ℝ) ^ j)).div_const (Nat.factorial j : ℝ)
          simpa using HasDerivAt.fun_sum hd1
        convert hsum_d using 1
        symm
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf0 : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        field_simp [hj1, hf0]
      convert hs.sub he using 1
      dsimp only [g']; ring
    have hnonneg : ∀ t ∈ Icc (0 : ℝ) x, 0 ≤ g' t := fun t ht => by
      dsimp only [g']; linarith [hstep_lb t ht.1]
    have hg'_cont : Continuous g' := by
      dsimp only [g']
      have hsum_cont : ∀ s : Finset ℕ, Continuous (fun t : ℝ => ∑ j ∈ s, (-1 : ℝ) ^ j * t ^ j / (Nat.factorial j : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((continuous_const.mul (continuous_pow a)).div_const _).add ih
      exact (Real.continuous_exp.comp continuous_neg).sub (hsum_cont _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hg'_cont.intervalIntegrable (μ := volume) 0 x)
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, g' t :=
      intervalIntegral.integral_nonneg hx fun t ht => hnonneg t ht
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [Finset.sum_range_succ']
      have hz : ∀ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ (j + 1) * (0 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) = 0 := by
        intro j _; simp [zero_pow (Nat.succ_ne_zero j)]
      rw [Finset.sum_eq_zero hz]
      simp
    have hge : 0 ≤ g x := by linarith
    dsimp only [g] at hge
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    linarith

private lemma integral_one_sub_exp_le_poly9 {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (1 - Real.exp (-a * t ^ 2)) ≤
      ∑ j ∈ Finset.range 9,
        (-1 : ℝ) ^ j * a ^ (j + 1) * R ^ (2 * j + 3) / ((Nat.factorial (j + 1) : ℝ) * (2 * j + 3 : ℝ)) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) R,
      1 - Real.exp (-a * t ^ 2) ≤
        ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
    intro t _
    have hlb := (exp_neg_alternating_bounds 5 (a * t ^ 2) (by positivity)).1
    rw [show (2 * 5 : ℕ) = 10 by norm_num, Finset.sum_range_succ'] at hlb
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hlb
    have hneg : 1 - (1 + ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ (j + 1) * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) =
        ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
      rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    have heq : -(a * t ^ 2) = -a * t ^ 2 := by ring
    rw [heq] at hlb
    linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => 1 - Real.exp (-a * t ^ 2)) volume 0 R :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable
      (μ := volume) 0 R
  have hsum_int : ∀ s : Finset ℕ,
      IntervalIntegrable (fun t : ℝ => ∑ j ∈ s, (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
        volume 0 R ∧
      (∫ t in (0 : ℝ)..R, ∑ j ∈ s, (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) =
        ∑ j ∈ s, ∫ t in (0 : ℝ)..R, (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨intervalIntegrable_const (μ := volume), by simp⟩
    | insert k t hk ih =>
      have hfun : (fun x : ℝ => ∑ j ∈ insert k t, (-1 : ℝ) ^ j * (a * x ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) =
          fun x => ((-1 : ℝ) ^ k * (a * x ^ 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) +
            ∑ j ∈ t, (-1 : ℝ) ^ j * (a * x ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
        funext x; exact Finset.sum_insert hk
      have hk_int : IntervalIntegrable (fun x : ℝ => (-1 : ℝ) ^ k * (a * x ^ 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          volume 0 R :=
        ((((continuous_const.mul (continuous_pow 2)).pow (k + 1)).const_mul _).div_const _).intervalIntegrable
          (μ := volume) 0 R
      rw [hfun]
      refine ⟨hk_int.add ih.1, ?_⟩
      rw [intervalIntegral.integral_add hk_int ih.1, ih.2, Finset.sum_insert hk]
  calc ∫ t in (0 : ℝ)..R, (1 - Real.exp (-a * t ^ 2))
      ≤ ∫ t in (0 : ℝ)..R, ∑ j ∈ Finset.range 9,
          (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) :=
        intervalIntegral.integral_mono_on hR hint_lhs (hsum_int (Finset.range 9)).1 hpt
    _ = ∑ j ∈ Finset.range 9,
          ∫ t in (0 : ℝ)..R, (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) :=
        (hsum_int (Finset.range 9)).2
    _ = ∑ j ∈ Finset.range 9,
          (-1 : ℝ) ^ j * a ^ (j + 1) * R ^ (2 * j + 3) / ((Nat.factorial (j + 1) : ℝ) * (2 * j + 3 : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrew : (fun t : ℝ => (-1 : ℝ) ^ j * (a * t ^ 2) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) =
            fun t => ((-1 : ℝ) ^ j * a ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * t ^ (2 * j + 2) := by
          funext t; rw [mul_pow, ← pow_mul]; ring
        rw [hrew, intervalIntegral.integral_const_mul]
        have hpow : ∫ t in (0 : ℝ)..R, t ^ (2 * j + 2) = R ^ (2 * j + 3) / (2 * j + 3 : ℝ) := by
          have hderiv : ∀ t ∈ uIcc (0 : ℝ) R,
              HasDerivAt (fun x : ℝ => x ^ (2 * j + 3) / (2 * j + 3 : ℝ)) (t ^ (2 * j + 2)) t := by
            intro t _
            have hd := (hasDerivAt_pow (2 * j + 3) t).div_const (2 * j + 3 : ℝ)
            convert hd using 1
            have hne : (2 * j + 3 : ℝ) ≠ 0 := by positivity
            have hcast : ((2 * j + 3 : ℕ) : ℝ) = 2 * j + 3 := by push_cast; ring
            have hsub : 2 * j + 3 - 1 = 2 * j + 2 := by omega
            rw [hcast, hsub]
            field_simp [hne]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((continuous_pow (2 * j + 2)).intervalIntegrable (μ := volume) 0 R)]
          simp [zero_pow (by omega : 2 * j + 3 ≠ 0)]
        rw [hpow, div_mul_div_comm]

theorem c109a_ge_bound :
    (6293 : ℝ) / 10000 ≤ emstConst2DLB := by
  have hmain := emstConst2DLB_ge_lens_integral (R0 := (111 : ℝ) / 100) (by norm_num)
  have hI := integral_one_sub_exp_le_poly9 (le_of_lt lensConstLo_pos) (by norm_num : (0 : ℝ) ≤ 111 / 100)
  have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..((111 : ℝ) / 100), (1 - Real.exp (-lensConstLo * t ^ 2)) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
    have hle : Real.exp (-lensConstLo * t ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := lensConstLo_pos; nlinarith [sq_nonneg t]
    linarith
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; linarith
  have hprod : (Real.pi / (2 * lensConstLo)) *
        (∫ t in (0 : ℝ)..((111 : ℝ) / 100), (1 - Real.exp (-lensConstLo * t ^ 2))) ≤
      (((3141593 : ℝ) / 1000000) / (2 * lensConstLo)) *
        (∑ j ∈ Finset.range 9,
          (-1 : ℝ) ^ j * lensConstLo ^ (j + 1) * ((111 : ℝ) / 100) ^ (2 * j + 3) /
            ((Nat.factorial (j + 1) : ℝ) * (2 * j + 3 : ℝ))) := by
    have hfac : Real.pi / (2 * lensConstLo) ≤ ((3141593 : ℝ) / 1000000) / (2 * lensConstLo) :=
      div_le_div_of_nonneg_right (le_of_lt hpi_hi) (by have := lensConstLo_pos; positivity)
    exact mul_le_mul hfac hI hI_nn (by have := lensConstLo_pos; positivity)
  have hnum : (6293 : ℝ) / 10000 ≤
      (111 : ℝ) / 100 -
        (((3141593 : ℝ) / 1000000) / (2 * lensConstLo)) *
          (∑ j ∈ Finset.range 9,
            (-1 : ℝ) ^ j * lensConstLo ^ (j + 1) * ((111 : ℝ) / 100) ^ (2 * j + 3) /
              ((Nat.factorial (j + 1) : ℝ) * (2 * j + 3 : ℝ))) := by
    unfold lensConstLo
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  linarith

end EMST2DLB
