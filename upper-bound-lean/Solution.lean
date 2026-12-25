module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Emst109.Defs
import Emst109.Main

@[expose] public section


namespace Emst109

open MeasureTheory Filter

theorem c109a_emst_upper_bound :
    limsup (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) atTop ≤ (683 : ℝ) / 1000 :=
  Emst109.Main.c109a_emst_upper_bound_proof

end Emst109
