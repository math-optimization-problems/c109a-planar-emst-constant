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

@[expose] public section

/-!
# Upper Bound for the Planar Euclidean Minimum Spanning Tree Constant (`C_109a <= 683 / 1000`)

Defines the expected Euclidean minimum spanning tree length `expectedMSTLength n`
of `n` independent uniform points in the unit square `[0, 1] × [0, 1]` and states
the upper bound `limsup (fun n => expectedMSTLength n / √n) atTop ≤ 683 / 1000`,
matching `teorth/optimizationproblems` constant `109a` (whose mean-convergence
limit `C_109a` equals `lim expectedMSTLength n / √n` by Steele's theorem).
-/

namespace Emst109

open MeasureTheory Filter

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point : Type := ℝ × ℝ

/-- Euclidean distance between two points in `ℝ²`. -/
noncomputable def euclDist (p q : Point) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Predicate stating that a finite set of unordered vertex pairs forms a spanning tree on `Fin n`. -/
def isSpanningTree (n : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsTree

/-- Total Euclidean length of an edge set with vertex positions `X : Fin n → Point`. -/
noncomputable def treeLength (n : ℕ) (X : Fin n → Point) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ E, Sym2.lift ⟨fun i j => euclDist (X i) (X j), fun i j =>
    congrArg Real.sqrt (congrArg₂ (· + ·)
      ((congrArg (· ^ 2) (neg_sub (X j).1 (X i).1).symm).trans (neg_sq _))
      ((congrArg (· ^ 2) (neg_sub (X j).2 (X i).2).symm).trans (neg_sq _)))⟩ e

/-- Length of a minimum spanning tree on `X : Fin n → Point` (0 when `n ≤ 1`). -/
noncomputable def mstLength (n : ℕ) (X : Fin n → Point) : ℝ :=
  sInf {L : ℝ | ∃ E : Finset (Sym2 (Fin n)), isSpanningTree n E ∧ L = treeLength n X E}

/-- Uniform probability measure on the unit square `[0, 1] × [0, 1]`. -/
noncomputable def unitSquareMeasure : Measure Point :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Expected Euclidean MST length of `n` independent uniform points in `[0, 1]²`. -/
noncomputable def expectedMSTLength (n : ℕ) : ℝ :=
  ∫ X : Fin n → Point, mstLength n X ∂(Measure.pi fun _ : Fin n => unitSquareMeasure)

/-- Upper bound `C_109a ≤ 683 / 1000` (improves on Gilbert's 1965 unstarred bound `1 / √2 ≈ 0.7071`;
weaker than the three 2026 computer-assisted starred upper bounds in `109a`, down to `0.6573556*`). -/
theorem c109a_emst_upper_bound :
    limsup (fun n : ℕ => expectedMSTLength n / Real.sqrt (n : ℝ)) atTop ≤ (683 : ℝ) / 1000 := by
  sorry

end Emst109
