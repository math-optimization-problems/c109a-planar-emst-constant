module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Emst109.CertCheck

@[expose] public section


namespace Emst109.ExpSound

open Emst109.Cert

private lemma S_pos_nat : 0 < S := by decide
private lemma S_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos_nat

lemma exp_neg_ge_taylor5 {y : ℝ} (hy0 : 0 ≤ y) (_hy1 : y ≤ 1) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  have hftc : ∀ (f f' : ℝ → ℝ) (a b : ℝ), a ≤ b →
      (∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Icc a b, 0 ≤ f' t) → f a ≤ f b := by
    intro f f' a b hab hd hpos
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hpos t (interior_subset ht))
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hd_exp : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := fun u => by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
    simpa [Function.comp_def] using h
  have hd_p2 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + u) u := fun u => by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    have h2 := ((hasDerivAt_pow 2 u).div_const 2)
    have h3 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) ((0 - 1) + (2 * u ^ 1 / 2)) u := h1.add h2
    exact h3.congr_deriv (by ring)
  have hd_p3 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + u - u ^ 2 / 2) u := fun u => by
    have h := (hd_p2 u).sub ((hasDerivAt_pow 3 u).div_const 6)
    exact h.congr_deriv (by norm_num; ring)
  have hd_p4 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
      (-1 + u - u ^ 2 / 2 + u ^ 3 / 6) u := fun u => by
    have h := (hd_p3 u).add ((hasDerivAt_pow 4 u).div_const 24)
    exact h.congr_deriv (by norm_num; ring)
  have hd_p5 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
      (-1 + u - u ^ 2 / 2 + u ^ 3 / 6 - u ^ 4 / 24) u := fun u => by
    have h := (hd_p4 u).sub ((hasDerivAt_pow 5 u).div_const 120)
    exact h.congr_deriv (by norm_num; ring)
  have hg1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have hg2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) - (1 - t + t ^ 2 / 2) ≤ 0 := fun t ht => by
    have hf := hftc (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u))
      (fun u => Real.exp (-u) - (1 - u)) 0 t ht
      (fun u _ => ((hd_p2 u).sub (hd_exp u)).congr_deriv (by ring))
      (fun u hu => hg1 u hu.1)
    simp only [neg_zero, Real.exp_zero] at hf; norm_num at hf; linarith
  have hg3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := fun t ht => by
    have hf := hftc (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
      (fun u => -Real.exp (-u) + (1 - u + u ^ 2 / 2)) 0 t ht
      (fun u _ => ((hd_exp u).sub (hd_p3 u)).congr_deriv (by ring))
      (fun u hu => by linarith [hg2 u hu.1])
    simp only [neg_zero, Real.exp_zero] at hf; norm_num at hf; linarith
  have hg4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) ≤ 0 := fun t ht => by
    have hf := hftc (fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u))
      (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) 0 t ht
      (fun u _ => ((hd_p4 u).sub (hd_exp u)).congr_deriv (by ring))
      (fun u hu => hg3 u hu.1)
    simp only [neg_zero, Real.exp_zero] at hf; norm_num at hf; linarith
  have hf := hftc (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120))
    (fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u)) 0 y hy0
    (fun u _ => ((hd_exp u).sub (hd_p5 u)).congr_deriv (by ring))
    (fun u hu => by linarith [hg4 u hu.1])
  simp only [neg_zero, Real.exp_zero] at hf; norm_num at hf; linarith

lemma exp_ge_taylor5 {y : ℝ} (hy0 : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy0 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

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

private lemma floor_div_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma sqPow_false_le (v : ℕ) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (hv : (v : ℝ) / (S : ℝ) ≤ t) :
    ((sqPow v false k : ℕ) : ℝ) / (S : ℝ) ≤ t ^ (2 ^ k) := by
  induction k generalizing v t with
  | zero => simpa [sqPow] using hv
  | succ k ih =>
    simp only [sqPow, Bool.false_eq_true, ↓reduceIte]
    have hstep : (((v * v) / S : ℕ) : ℝ) / (S : ℝ) ≤ t ^ 2 := by
      have h1 := floor_div_le (v * v) S S_pos_nat
      have h2 : (((v * v) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((v : ℝ) / (S : ℝ)) ^ 2 := by
        rw [div_le_iff₀ S_pos]
        calc (((v * v) / S : ℕ) : ℝ) ≤ ((v * v : ℕ) : ℝ) / (S : ℝ) := h1
          _ = ((v : ℝ) / (S : ℝ)) ^ 2 * (S : ℝ) := by push_cast; field_simp [S_pos.ne']
      exact h2.trans (pow_le_pow_left₀ (by positivity) hv 2)
    have hres := ih ((v * v) / S) (sq_nonneg t) hstep
    calc ((sqPow ((v * v) / S) false k : ℕ) : ℝ) / (S : ℝ) ≤ (t ^ 2) ^ (2 ^ k) := hres
      _ = t ^ (2 ^ (k + 1)) := by rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring]

private lemma sqPow_true_ge (v : ℕ) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv : t ≤ (v : ℝ) / (S : ℝ)) :
    t ^ (2 ^ k) ≤ ((sqPow v true k : ℕ) : ℝ) / (S : ℝ) := by
  induction k generalizing v t with
  | zero => simpa [sqPow] using hv
  | succ k ih =>
    simp only [sqPow, ↓reduceIte]
    have hstep : t ^ 2 ≤ ((min S ((v * v + S - 1) / S) : ℕ) : ℝ) / (S : ℝ) := by
      rw [Nat.cast_min, ← min_div_div_right S_pos.le, div_self S_pos.ne']
      refine le_min (by nlinarith) ?_
      have h1 := ceil_div_ge (v * v) S S_pos_nat
      have h2 : ((v : ℝ) / (S : ℝ)) ^ 2 ≤ (((v * v + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ S_pos]
        calc ((v : ℝ) / (S : ℝ)) ^ 2 * (S : ℝ) = ((v * v : ℕ) : ℝ) / (S : ℝ) := by
              push_cast; field_simp [S_pos.ne']
          _ ≤ (((v * v + S - 1) / S : ℕ) : ℝ) := h1
      exact (pow_le_pow_left₀ ht0 hv 2).trans h2
    have hres := ih (min S ((v * v + S - 1) / S)) (sq_nonneg t) (by nlinarith) hstep
    calc t ^ (2 ^ (k + 1)) = (t ^ 2) ^ (2 ^ k) := by rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring]
      _ ≤ ((sqPow (min S ((v * v + S - 1) / S)) true k : ℕ) : ℝ) / (S : ℝ) := hres

private lemma exp_neg_pow_two (y : ℝ) (s : ℕ) :
    (Real.exp (-y)) ^ (2 ^ s) = Real.exp (-(y * (2 ^ s : ℕ))) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem expNegLo_sound (x : ℕ) (hx : x ≤ S * 16384) :
    ((expNegLo x : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (-(x : ℝ) / (S : ℝ)) := by
  unfold expNegLo
  set s := halvings 16 x 0
  set den := 1 <<< s
  have hden_eq : den = 2 ^ s := by simp [den, Nat.shiftLeft_eq]
  have hden_pos : 0 < den := by rw [hden_eq]; positivity
  have hdenR_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  set y := (x + den - 1) / den
  have hy_ge : (x : ℝ) / (S : ℝ) / (den : ℝ) ≤ (y : ℝ) / (S : ℝ) := by
    rw [div_div, div_le_div_iff₀ (mul_pos S_pos hdenR_pos) S_pos]
    have hc := ceil_div_ge x den hden_pos
    rw [div_le_iff₀ hdenR_pos] at hc
    nlinarith
  have hbase_le :
      (((let t1 := y
         let t2 := (y * y) / (2 * S)
         let t3 := (y * y * y + 6 * S * S - 1) / (6 * S * S)
         let y4 := y * y * y * y
         let t4 := y4 / (24 * S * S * S)
         let t5 := (y4 * y + 120 * S * S * S * S - 1) / (120 * S * S * S * S)
         let pos := S + t2 + t4
         let neg := t1 + t3 + t5
         if neg ≤ pos then pos - neg else 0) : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (-(y : ℝ) / (S : ℝ)) := by
    dsimp only
    split_ifs with hnp
    · have hyR0 : 0 ≤ (y : ℝ) / (S : ℝ) := by positivity
      have hy_le_S : y ≤ S := by
        have hx_halv : x ≤ (S / 4) * (1 <<< s) := by
          have : ∀ fuel x a, x ≤ (S / 4) * (1 <<< (a + fuel)) → x ≤ (S / 4) * (1 <<< halvings fuel x a) := by
            intro fuel
            induction fuel with
            | zero => intro x a h; simpa [halvings] using h
            | succ fuel ih =>
              intro x a h
              simp only [halvings]
              split_ifs with hc
              · exact hc
              · exact ih x (a + 1) (by rw [show a + 1 + fuel = a + (fuel + 1) by omega]; exact h)
          have hbound : S * 16384 = (S / 4) * (1 <<< 16) := by decide
          exact this 16 x 0 (by rw [zero_add, ← hbound]; exact hx)
        have h1 : x + den - 1 ≤ (S / 4 + 1) * den := by
          change x ≤ S / 4 * den at hx_halv
          have hmul : (S / 4 + 1) * den = S / 4 * den + den := by ring
          omega
        have h2 : y ≤ S / 4 + 1 := Nat.div_le_of_le_mul (by rw [mul_comm]; exact h1)
        have h3 : S / 4 + 1 ≤ S := by decide
        omega
      have hyR1 : (y : ℝ) / (S : ℝ) ≤ 1 := (div_le_one S_pos).mpr (by exact_mod_cast hy_le_S)
      have ht := exp_neg_ge_taylor5 hyR0 hyR1
      rw [Nat.cast_sub hnp]; push_cast
      have hSp : 0 < S := S_pos_nat
      have h2 := floor_div_le (y * y) (2 * S) (by positivity)
      have h3 := ceil_div_ge (y * y * y) (6 * S * S) (by positivity)
      have h4 := floor_div_le (y * y * y * y) (24 * S * S * S) (by positivity)
      have h5 := ceil_div_ge (y * y * y * y * y) (120 * S * S * S * S) (by positivity)
      have hS := S_pos.ne'
      have hdiv_le :
          ((S : ℝ) + ((y * y / (2 * S) : ℕ) : ℝ) + ((y * y * y * y / (24 * S * S * S) : ℕ) : ℝ) -
            ((y : ℝ) + (((y * y * y + 6 * S * S - 1) / (6 * S * S) : ℕ) : ℝ) +
             (((y * y * y * y * y + 120 * S * S * S * S - 1) / (120 * S * S * S * S) : ℕ) : ℝ))) / (S : ℝ)
          ≤ 1 - (y : ℝ) / (S : ℝ) + ((y : ℝ) / (S : ℝ)) ^ 2 / 2 - ((y : ℝ) / (S : ℝ)) ^ 3 / 6
            + ((y : ℝ) / (S : ℝ)) ^ 4 / 24 - ((y : ℝ) / (S : ℝ)) ^ 5 / 120 := by
        rw [div_le_iff₀ S_pos]
        push_cast at h2 h3 h4 h5
        have heq : (1 - (y : ℝ) / (S : ℝ) + ((y : ℝ) / (S : ℝ)) ^ 2 / 2 - ((y : ℝ) / (S : ℝ)) ^ 3 / 6
            + ((y : ℝ) / (S : ℝ)) ^ 4 / 24 - ((y : ℝ) / (S : ℝ)) ^ 5 / 120) * (S : ℝ) =
            (S : ℝ) - (y : ℝ) + (y : ℝ) * (y : ℝ) / (2 * (S : ℝ)) -
            (y : ℝ) * (y : ℝ) * (y : ℝ) / (6 * (S : ℝ) * (S : ℝ)) +
            (y : ℝ) * (y : ℝ) * (y : ℝ) * (y : ℝ) / (24 * (S : ℝ) * (S : ℝ) * (S : ℝ)) -
            (y : ℝ) * (y : ℝ) * (y : ℝ) * (y : ℝ) * (y : ℝ) / (120 * (S : ℝ) * (S : ℝ) * (S : ℝ) * (S : ℝ)) := by
          field_simp [hS]
        rw [heq]; linarith
      exact hdiv_le.trans (by simpa [neg_div] using ht)
    · simp only [Nat.cast_zero, zero_div]; positivity
  have hsq := sqPow_false_le _ s (by positivity) hbase_le
  rw [show (Real.exp (-(y : ℝ) / (S : ℝ))) ^ (2 ^ s) = Real.exp (-((y : ℝ) / (S : ℝ) * (2 ^ s : ℕ))) by
    rw [← Real.exp_nat_mul]; congr 1; ring] at hsq
  refine hsq.trans (Real.exp_le_exp.mpr ?_)
  have : (x : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) * (2 ^ s : ℕ) := by
    rw [← hden_eq]
    have := mul_le_mul_of_nonneg_right hy_ge hdenR_pos.le
    simpa [div_mul_cancel₀ _ hdenR_pos.ne'] using this
  rw [neg_div]; linarith

theorem expNegHi_sound (x : ℕ) :
    Real.exp (-(x : ℝ) / (S : ℝ)) ≤ ((expNegHi x : ℕ) : ℝ) / (S : ℝ) := by
  unfold expNegHi
  set s := halvings 16 x 0
  set den := 1 <<< s
  have hden_eq : den = 2 ^ s := by simp [den, Nat.shiftLeft_eq]
  have hden_pos : 0 < den := by rw [hden_eq]; positivity
  have hdenR_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  set y := x / den
  have hy_le : (y : ℝ) / (S : ℝ) ≤ (x : ℝ) / (S : ℝ) / (den : ℝ) := by
    rw [div_div, div_le_div_iff₀ S_pos (mul_pos S_pos hdenR_pos)]
    have hf := floor_div_le x den hden_pos
    rw [le_div_iff₀ hdenR_pos] at hf
    nlinarith
  have hbase_ge :
      Real.exp (-(y : ℝ) / (S : ℝ)) ≤
        (((let p1 := y
           let p2 := (y * y) / (2 * S)
           let p3 := (y * y * y) / (6 * S * S)
           let y4 := y * y * y * y
           let p4 := y4 / (24 * S * S * S)
           let p5 := (y4 * y) / (120 * S * S * S * S)
           let polyLo := S + p1 + p2 + p3 + p4 + p5
           (S * S + polyLo - 1) / polyLo) : ℕ) : ℝ) / (S : ℝ) := by
    dsimp only
    set polyLo := S + y + y * y / (2 * S) + y * y * y / (6 * S * S) +
      y * y * y * y / (24 * S * S * S) + y * y * y * y * y / (120 * S * S * S * S)
    have hpoly_pos : 0 < polyLo := by
      have h1 : S ≤ polyLo := by dsimp only [polyLo]; simp [Nat.add_assoc]
      exact lt_of_lt_of_le S_pos_nat h1
    have hpolyR_pos : (0 : ℝ) < (polyLo : ℝ) := by exact_mod_cast hpoly_pos
    have hSp : 0 < S := S_pos_nat
    have h2 := floor_div_le (y * y) (2 * S) (by positivity)
    have h3 := floor_div_le (y * y * y) (6 * S * S) (by positivity)
    have h4 := floor_div_le (y * y * y * y) (24 * S * S * S) (by positivity)
    have h5 := floor_div_le (y * y * y * y * y) (120 * S * S * S * S) (by positivity)
    have hS := S_pos.ne'
    have hpoly_le : (polyLo : ℝ) / (S : ℝ) ≤ Real.exp ((y : ℝ) / (S : ℝ)) := by
      refine le_trans ?_ (exp_ge_taylor5 (by positivity))
      rw [div_le_iff₀ S_pos]
      have heq : (1 + (y : ℝ) / (S : ℝ) + ((y : ℝ) / (S : ℝ)) ^ 2 / 2 + ((y : ℝ) / (S : ℝ)) ^ 3 / 6
          + ((y : ℝ) / (S : ℝ)) ^ 4 / 24 + ((y : ℝ) / (S : ℝ)) ^ 5 / 120) * (S : ℝ) =
          (S : ℝ) + (y : ℝ) + (y : ℝ) * (y : ℝ) / (2 * (S : ℝ)) +
          (y : ℝ) * (y : ℝ) * (y : ℝ) / (6 * (S : ℝ) * (S : ℝ)) +
          (y : ℝ) * (y : ℝ) * (y : ℝ) * (y : ℝ) / (24 * (S : ℝ) * (S : ℝ) * (S : ℝ)) +
          (y : ℝ) * (y : ℝ) * (y : ℝ) * (y : ℝ) * (y : ℝ) / (120 * (S : ℝ) * (S : ℝ) * (S : ℝ) * (S : ℝ)) := by
        field_simp [hS]
      rw [heq]; push_cast [polyLo] at h2 h3 h4 h5 ⊢; linarith
    have hinv : Real.exp (-(y : ℝ) / (S : ℝ)) ≤ (S : ℝ) / (polyLo : ℝ) := by
      rw [neg_div, Real.exp_neg]
      have := one_div_le_one_div_of_le (div_pos hpolyR_pos S_pos) hpoly_le
      simpa [one_div, inv_div] using this
    have hc := ceil_div_ge (S * S) polyLo hpoly_pos
    have hceil : (S : ℝ) / (polyLo : ℝ) ≤ (((S * S + polyLo - 1) / polyLo : ℕ) : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ hpolyR_pos S_pos]
      rw [div_le_iff₀ hpolyR_pos] at hc
      push_cast at hc; linarith
    exact hinv.trans hceil
  have hsq := sqPow_true_ge _ s (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
    rw [neg_div]; exact neg_nonpos.mpr (by positivity))) hbase_ge
  rw [show (Real.exp (-(y : ℝ) / (S : ℝ))) ^ (2 ^ s) = Real.exp (-((y : ℝ) / (S : ℝ) * (2 ^ s : ℕ))) by
    rw [← Real.exp_nat_mul]; congr 1; ring] at hsq
  refine le_trans (Real.exp_le_exp.mpr ?_) hsq
  have : (y : ℝ) / (S : ℝ) * (2 ^ s : ℕ) ≤ (x : ℝ) / (S : ℝ) := by
    rw [← hden_eq]
    have := mul_le_mul_of_nonneg_right hy_le hdenR_pos.le
    simpa [div_mul_cancel₀ _ hdenR_pos.ne'] using this
  rw [neg_div]; linarith

end Emst109.ExpSound
