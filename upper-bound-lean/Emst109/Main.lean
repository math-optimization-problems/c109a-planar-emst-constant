module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Emst109.Defs
import Emst109.ProbBound
import Emst109.AnalyticSound


namespace Emst109.Main

open Filter Emst109

public theorem c109a_emst_upper_bound_proof :
    limsup (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) atTop ≤ (683 : ℝ) / 1000 :=
  Emst109.ProbBound.limsup_expectedMSTLength_div_sqrt_le.trans
    Emst109.AnalyticSound.certified_split_le

end Emst109.Main
