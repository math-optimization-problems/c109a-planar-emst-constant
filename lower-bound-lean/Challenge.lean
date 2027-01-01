module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Planar Euclidean Minimum Spanning Tree Constant ($C_{109a}$): Lower Bound Challenge

Defines the planar Euclidean minimum spanning tree constant $C_{109a}$ directly from finite i.i.d.
uniform point sets $X_1, \dots, X_n \in [0, 1]^2$:
$$C_{109a}^{\mathrm{LB}} = \liminf_{n \to \infty} \frac{\mathbb{E}[L_{\mathrm{MST}}(X_1, \dots, X_n)]}{\sqrt{n}}.$$

Certifies the rational lower bound:
$$C_{109a}^{\mathrm{LB}} \ge \frac{6293}{10000} = 0.6293.$$
-/

@[expose] public section

namespace EMST2DLB

open Finset BigOperators MeasureTheory

/-- Euclidean distance between two points in `ℝ × ℝ`. -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Total Euclidean edge length of a graph `T` on `Fin n` with vertex positions `X`. -/
noncomputable def treeWeight (n : ℕ) (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decRel T.Adj
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    if T.Adj p.1 p.2 then dist2 (X p.1) (X p.2) else 0

/-- Minimum Euclidean spanning tree length on `n` points `X : Fin n → ℝ × ℝ`. -/
noncomputable def mstLength (n : ℕ) (X : Fin n → ℝ × ℝ) : ℝ :=
  sInf {w : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ w = treeWeight n X T}

/-- Uniform Lebesgue probability measure on the unit square `[0, 1] × [0, 1]`. -/
noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Product probability measure for `n` i.i.d. uniform points in `[0, 1]^2`. -/
noncomputable def configMeasure (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => unitSquareMeasure

/-- Lower asymptotic constant for the planar Euclidean minimum spanning tree:
    `lim inf_{n → ∞} E[L_MST(X_1, ..., X_n)] / √n`. -/
noncomputable def emstConst2DLB : ℝ :=
  Filter.liminf (fun n : ℕ => (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) Filter.atTop

/-- Main certified rational lower bound on `C_109a`:
    `6293 / 10000 ≤ emstConst2DLB`. -/
theorem c109a_ge_bound :
    (6293 : ℝ) / 10000 ≤ emstConst2DLB := by
  sorry

end EMST2DLB
