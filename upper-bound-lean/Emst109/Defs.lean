module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Emst109

open MeasureTheory Filter

abbrev Point : Type := ℝ × ℝ

noncomputable def euclDist (p q : Point) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

def isSpanningTree (n : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsTree

noncomputable def treeLength (n : ℕ) (X : Fin n → Point) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ E, Sym2.lift ⟨fun i j => euclDist (X i) (X j), fun i j =>
    congrArg Real.sqrt (congrArg₂ (· + ·)
      ((congrArg (· ^ 2) (neg_sub (X j).1 (X i).1).symm).trans (neg_sq _))
      ((congrArg (· ^ 2) (neg_sub (X j).2 (X i).2).symm).trans (neg_sq _)))⟩ e

noncomputable def mstLength (n : ℕ) (X : Fin n → Point) : ℝ :=
  sInf {L : ℝ | ∃ E : Finset (Sym2 (Fin n)), isSpanningTree n E ∧ L = treeLength n X E}

noncomputable def unitSquareMeasure : Measure Point :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def expectedMSTLength (n : ℕ) : ℝ :=
  ∫ X : Fin n → Point, mstLength n X ∂(Measure.pi fun _ : Fin n => unitSquareMeasure)

end Emst109
