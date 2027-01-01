module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace EMST2DLB

open Finset BigOperators MeasureTheory
open scoped Classical

noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def treeWeight (n : ℕ) (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decRel T.Adj
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    if T.Adj p.1 p.2 then dist2 (X p.1) (X p.2) else 0

noncomputable def mstLength (n : ℕ) (X : Fin n → ℝ × ℝ) : ℝ :=
  sInf {w : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ w = treeWeight n X T}

noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def configMeasure (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => unitSquareMeasure

noncomputable def emstConst2DLB : ℝ :=
  Filter.liminf (fun n : ℕ => (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) Filter.atTop


lemma dist2_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

lemma dist2_symm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  unfold dist2; congr 1; ring

lemma dist2_le_sqrt_two {p q : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hq : q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1) :
    dist2 p q ≤ Real.sqrt 2 := by
  unfold dist2
  apply Real.sqrt_le_sqrt
  have h1 : (p.1 - q.1) ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have h2 : (p.2 - q.2) ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  linarith

lemma treeWeight_nonneg (n : ℕ) (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) :
    0 ≤ treeWeight n X T := by
  unfold treeWeight
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact dist2_nonneg _ _
  · exact le_rfl

lemma mstLength_le_treeWeight {n : ℕ} (X : Fin n → ℝ × ℝ) {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) : mstLength n X ≤ treeWeight n X T := by
  unfold mstLength
  refine csInf_le ⟨0, ?_⟩ ⟨T, hT, rfl⟩
  rintro w ⟨T', _, rfl⟩
  exact treeWeight_nonneg n X T'

lemma mstLength_nonneg (n : ℕ) (X : Fin n → ℝ × ℝ) : 0 ≤ mstLength n X := by
  unfold mstLength
  by_cases hne : ({w : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ w = treeWeight n X T}).Nonempty
  · exact le_csInf hne fun w ⟨T, _, hw⟩ => hw ▸ treeWeight_nonneg n X T
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

instance instIsProbabilityMeasureUnitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasureUnitSquare :
    IsProbabilityMeasure unitSquareMeasure := by
  unfold unitSquareMeasure
  infer_instance

instance instIsProbabilityMeasureConfig (n : ℕ) :
    IsProbabilityMeasure (configMeasure n) := by
  unfold configMeasure
  infer_instance

lemma unitSquareMeasure_mem_ae :
    ∀ᵐ p ∂unitSquareMeasure, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitSquareMeasure
  have hcov : ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have hprod : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
    rw [measure_compl (measurableSet_Icc.prod measurableSet_Icc) (measure_ne_top _ _),
        measure_univ, hcov, tsub_self]
  have hset : {p : ℝ × ℝ | ¬ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)} =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hset]
  exact hprod

lemma configMeasure_mem_ae (n : ℕ) :
    ∀ᵐ X ∂configMeasure n, ∀ i : Fin n, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hmap : Measure.map (fun X : Fin n → ℝ × ℝ => X i) (configMeasure n) = unitSquareMeasure :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n => unitSquareMeasure) i |>.map_eq
  have hm : Measurable (fun X : Fin n → ℝ × ℝ => X i) := measurable_pi_apply i
  have h0 : (configMeasure n) ((fun X : Fin n → ℝ × ℝ => X i) ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply hm (measurableSet_Icc.prod measurableSet_Icc).compl, hmap]
    exact ae_iff.mp unitSquareMeasure_mem_ae
  have hset : {X : Fin n → ℝ × ℝ | ¬ ((X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1)} =
      (fun X : Fin n → ℝ × ℝ => X i) ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hset]
  exact h0

private lemma continuous_dist2_pair {n : ℕ} (a b : Fin n) :
    Continuous (fun X : Fin n → ℝ × ℝ => dist2 (X a) (X b)) := by
  unfold dist2
  have ha1 : Continuous (fun X : Fin n → ℝ × ℝ => (X a).1) := continuous_fst.comp (continuous_apply a)
  have hb1 : Continuous (fun X : Fin n → ℝ × ℝ => (X b).1) := continuous_fst.comp (continuous_apply b)
  have ha2 : Continuous (fun X : Fin n → ℝ × ℝ => (X a).2) := continuous_snd.comp (continuous_apply a)
  have hb2 : Continuous (fun X : Fin n → ℝ × ℝ => (X b).2) := continuous_snd.comp (continuous_apply b)
  exact (((ha1.sub hb1).pow 2).add ((ha2.sub hb2).pow 2)).sqrt

private lemma continuous_treeWeight (n : ℕ) (T : SimpleGraph (Fin n)) :
    Continuous (fun X : Fin n → ℝ × ℝ => treeWeight n X T) := by
  unfold treeWeight
  have hsum : ∀ s : Finset (Fin n × Fin n),
      Continuous (fun X : Fin n → ℝ × ℝ => ∑ p ∈ s, if T.Adj p.1 p.2 then dist2 (X p.1) (X p.2) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin n → ℝ × ℝ => (0 : ℝ))
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ ih
      by_cases h : T.Adj a.1 a.2
      · simp only [h, ↓reduceIte]; exact continuous_dist2_pair a.1 a.2
      · simp only [h, ↓reduceIte]; exact continuous_const
  exact hsum _

lemma exists_mst_attaining {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeWeight n X T = mstLength n X := by
  let trees : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun T => T.IsTree
  have hne : trees.Nonempty :=
    ⟨SimpleGraph.pathGraph n, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)⟩⟩
  rcases Finset.exists_mem_eq_inf' hne (fun T => treeWeight n X T) with ⟨T0, hT0, hval⟩
  have hT0_tree : T0.IsTree := (Finset.mem_filter.mp hT0).2
  refine ⟨T0, hT0_tree, le_antisymm ?_ (mstLength_le_treeWeight X hT0_tree)⟩
  unfold mstLength
  refine le_csInf ⟨treeWeight n X T0, T0, hT0_tree, rfl⟩ ?_
  rintro w ⟨T, hT, rfl⟩
  rw [← hval]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)

lemma continuous_mstLength (n : ℕ) (hn : 0 < n) :
    Continuous (fun X : Fin n → ℝ × ℝ => mstLength n X) := by
  let trees : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun T => T.IsTree
  have hne : trees.Nonempty :=
    ⟨SimpleGraph.pathGraph n, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)⟩⟩
  have heq : (fun X : Fin n → ℝ × ℝ => mstLength n X) =
      fun X => trees.inf' hne (fun T => treeWeight n X T) := by
    funext X
    unfold mstLength
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne (fun T => treeWeight n X T) with ⟨T0, hT0, hval⟩
      rw [hval]
      exact mstLength_le_treeWeight X (Finset.mem_filter.mp hT0).2
    · refine le_csInf ⟨treeWeight n X (SimpleGraph.pathGraph n), SimpleGraph.pathGraph n,
        SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn), rfl⟩ ?_
      rintro w ⟨T, hT, rfl⟩
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  rw [heq]
  have hcont : ∀ (s : Finset (SimpleGraph (Fin n))) (hs : s.Nonempty),
      Continuous (fun X => s.inf' hs (fun T => treeWeight n X T)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs (by simp)
    | insert a t ha ih =>
      intro _
      by_cases ht : t.Nonempty
      · have hfn : (fun X => (insert a t).inf' (Finset.insert_nonempty a t) (fun T => treeWeight n X T)) =
            fun X => min (treeWeight n X a) (t.inf' ht (fun T => treeWeight n X T)) := by
          funext X; exact Finset.inf'_insert ht _
        rw [hfn]
        exact (continuous_treeWeight n a).min (ih ht)
      · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst ht0
        simpa using continuous_treeWeight n a
  exact hcont trees hne

lemma mstLength_le_bound_on_unitSquare {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ)
    (hX : ∀ i, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1) :
    mstLength n X ≤ (n * n : ℝ) * Real.sqrt 2 := by
  have hT : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)
  calc mstLength n X ≤ treeWeight n X (SimpleGraph.pathGraph n) := mstLength_le_treeWeight X hT
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), Real.sqrt 2 := by
        unfold treeWeight
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs
        · exact dist2_le_sqrt_two (hX p.1) (hX p.2)
        · exact Real.sqrt_nonneg 2
    _ ≤ (n * n : ℝ) * Real.sqrt 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg 2)
        have hc : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card ≤ n * n := by
          calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
            _ = n * n := by simp
        exact_mod_cast hc

lemma mstLength_integrable (n : ℕ) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ × ℝ => mstLength n X) (configMeasure n) := by
  refine Integrable.mono' (integrable_const ((n * n : ℝ) * Real.sqrt 2))
    (continuous_mstLength n hn).aestronglyMeasurable ?_
  filter_upwards [configMeasure_mem_ae n] with X hX
  rw [Real.norm_of_nonneg (mstLength_nonneg n X)]
  exact mstLength_le_bound_on_unitSquare hn X hX


def isEmptyLens {n : ℕ} (X : Fin n → ℝ × ℝ) (u v : Fin n) : Prop :=
  ∀ w : Fin n, w ≠ u → w ≠ v →
    ¬ (dist2 (X u) (X w) < dist2 (X u) (X v) ∧ dist2 (X v) (X w) < dist2 (X u) (X v))

private lemma walk_reach_after_delete {n : ℕ} {T : SimpleGraph (Fin n)} {u v : Fin n}
    {a w : Fin n} (p : T.Walk a w)
    (ha : (T.deleteEdges {s(u, v)}).Reachable u a ∨ (T.deleteEdges {s(u, v)}).Reachable v a) :
    (T.deleteEdges {s(u, v)}).Reachable u w ∨ (T.deleteEdges {s(u, v)}).Reachable v w := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy rest ih =>
    apply ih
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact Or.inr (SimpleGraph.Reachable.refl v)
      · rw [h2]; exact Or.inl (SimpleGraph.Reachable.refl u)
    · have hadj : (T.deleteEdges {s(u, v)}).Adj x y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
      rcases ha with h1 | h2
      · exact Or.inl (h1.trans hadj.reachable)
      · exact Or.inr (h2.trans hadj.reachable)

private lemma not_reachable_after_delete_tree_edge {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {u v : Fin n} (huv : T.Adj u v) :
    ¬ (T.deleteEdges {s(u, v)}).Reachable u v := by
  rintro ⟨p⟩
  let q : T.Walk u v := SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil
  have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
    simp [huv.ne])
  let pT : T.Walk u v := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
  have hp_notmem : s(u, v) ∉ pT.edges := by
    have hsub : ∀ {a b : Fin n} (w : (T.deleteEdges {s(u, v)}).Walk a b),
        s(u, v) ∉ (w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))).edges := by
      intro a b w
      induction w with
      | nil => simp
      | @cons x y z hxy _ ih =>
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, ih⟩
        intro heq
        have hdel := (SimpleGraph.deleteEdges_adj.mp hxy).2
        exact hdel (Set.mem_singleton_iff.mpr heq.symm)
    exact hsub p
  have hp_path_eq : (pT.toPath : T.Walk u v) = q :=
    (hT.existsUnique_path u v).unique pT.toPath.2 hq_path
  have hmem_q : s(u, v) ∈ (pT.toPath : T.Walk u v).edges := by
    rw [hp_path_eq]; simp [q]
  exact hp_notmem (SimpleGraph.Walk.edges_toPath_subset_edges pT hmem_q)

private lemma treeWeight_swap_edge {n : ℕ} (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n))
    {u v a b : Fin n} (huv : T.Adj u v) (hab_ne : a ≠ b)
    (hnot : ¬ (T.deleteEdges {s(u, v)}).Adj a b) :
    treeWeight n X ((T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) +
      dist2 (X u) (X v) = treeWeight n X T + dist2 (X a) (X b) := by
  let Tdel := T.deleteEdges {s(u, v)}
  let T' := Tdel ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hcard_swap : ∀ (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : x < y) (hG : G.Adj x y),
      treeWeight n X (G.deleteEdges {s(x, y)}) + dist2 (X x) (X y) = treeWeight n X G := by
    intro G x y hxy hG
    unfold treeWeight
    have hmem : (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hnot_del : ¬ (G.deleteEdges {s(x, y)}).Adj x y := by simp [SimpleGraph.deleteEdges_adj]
    simp only [hnot_del, hG, ↓reduceIte, zero_add]
    rw [add_comm _ (dist2 (X x) (X y))]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_erase.mp hp with ⟨hne, hlt⟩
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hlt).2
    have hiff : (G.deleteEdges {s(x, y)}).Adj p.1 p.2 ↔ G.Adj p.1 p.2 := by
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Prod.ext h1 h2)
      · exact absurd (lt_trans (h1 ▸ hplt) (h2 ▸ hxy)) (lt_irrefl _)
    by_cases hGp : G.Adj p.1 p.2 <;> simp only [hiff, hGp, ↓reduceIte]
  have hadd_ord : ∀ (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : x < y) (hnotG : ¬ G.Adj x y),
      treeWeight n X (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) = treeWeight n X G + dist2 (X x) (X y) := by
    intro G x y hxy hnotG
    unfold treeWeight
    have hmem : (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hadj_xy : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj x y :=
      Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, ne_of_lt hxy])
    simp only [hadj_xy, hnotG, ↓reduceIte, zero_add]
    rw [add_comm (dist2 (X x) (X y))]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_erase.mp hp with ⟨hne, hlt⟩
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hlt).2
    have hiff : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj p.1 p.2 ↔ G.Adj p.1 p.2 := by
      constructor
      · rintro (hG | hE)
        · exact hG
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Prod.ext h1 h2) hne
          · exact absurd (lt_trans (h1 ▸ hplt) (h2 ▸ hxy)) (lt_irrefl _)
      · exact Or.inl
    by_cases hGp : G.Adj p.1 p.2 <;> simp only [hiff, hGp, ↓reduceIte]
  have h1 : treeWeight n X Tdel + dist2 (X u) (X v) = treeWeight n X T := by
    rcases lt_or_gt_of_ne huv.ne with hlt | hlt
    · exact hcard_swap T hlt huv
    · rw [dist2_symm (X u) (X v)]
      have heq : Tdel = T.deleteEdges {s(v, u)} := by simp [Tdel, Sym2.eq_swap]
      rw [heq]
      exact hcard_swap T hlt huv.symm
  have h2 : treeWeight n X T' = treeWeight n X Tdel + dist2 (X a) (X b) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hlt
    · exact hadd_ord Tdel hlt hnot
    · rw [dist2_symm (X a) (X b)]
      have heq : T' = Tdel ⊔ SimpleGraph.fromEdgeSet {s(b, a)} := by simp [T', Sym2.eq_swap]
      rw [heq]
      exact hadd_ord Tdel hlt (fun h => hnot h.symm)
  linarith

private lemma card_edgeSet_swap {n : ℕ} (T : SimpleGraph (Fin n))
    {u v a b : Fin n} (huv : T.Adj u v) (hab_ne : a ≠ b)
    (hnot : ¬ (T.deleteEdges {s(u, v)}).Adj a b) :
    Nat.card ((T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet =
      Nat.card T.edgeSet := by
  let Tdel := T.deleteEdges {s(u, v)}
  have hset1 : Tdel.edgeSet = T.edgeSet \ {s(u, v)} := by
    ext e; induction e using Sym2.ind with
    | _ x y => simp [Tdel, SimpleGraph.mem_edgeSet]
  have hset2 : (Tdel ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = insert s(a, b) Tdel.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨heq, _⟩)
        · exact Or.inr h
        · exact Or.inl heq
      · rintro (heq | h)
        · refine Or.inr ⟨heq, ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab_ne
          · exact hab_ne.symm
        · exact Or.inl h
  have hmem_uv : s(u, v) ∈ T.edgeSet := huv
  have hnot_ab : s(a, b) ∉ Tdel.edgeSet := hnot
  rw [hset2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hA : Fintype.card (insert s(a, b) Tdel.edgeSet : Set (Sym2 (Fin n))) =
      (insert s(a, b) Tdel.edgeSet).toFinset.card := (Set.toFinset_card _).symm
  have hB : Fintype.card (T.edgeSet : Set (Sym2 (Fin n))) = T.edgeSet.toFinset.card :=
    (Set.toFinset_card _).symm
  have hC : Tdel.edgeSet.toFinset = T.edgeSet.toFinset.erase s(u, v) := by
    ext e; simp [hset1, and_comm]
  rw [hA, hB, Set.toFinset_insert, Finset.card_insert_of_notMem (by simpa using hnot_ab),
    hC, Finset.card_erase_add_one (by simpa using hmem_uv)]

theorem mst_edge_empty_lens {n : ℕ} (X : Fin n → ℝ × ℝ) {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hmin : treeWeight n X T = mstLength n X)
    {u v : Fin n} (huv : T.Adj u v) :
    isEmptyLens X u v := by
  intro w hwu hwv ⟨hdu, hdv⟩
  let Tdel := T.deleteEdges {s(u, v)}
  have hnot_uv : ¬ Tdel.Reachable u v := not_reachable_after_delete_tree_edge hT huv
  have hreach_all : ∀ x : Fin n, Tdel.Reachable u x ∨ Tdel.Reachable v x := fun x => by
    rcases hT.connected u x with ⟨p⟩
    exact walk_reach_after_delete p (Or.inl (SimpleGraph.Reachable.refl u))
  have hcardT : Nat.card T.edgeSet + 1 = n := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at hc
    exact hc
  have hnonempty : Nonempty (Fin n) := ⟨u⟩
  rcases hreach_all w with hwu_r | hwv_r
  ·
    have hnot_vw : ¬ Tdel.Adj v w := fun h => hnot_uv (hwu_r.trans h.symm.reachable)
    let T' := Tdel ⊔ SimpleGraph.fromEdgeSet {s(v, w)}
    have hadj_vw : T'.Adj v w := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, hwv.symm])
    have hconn' : T'.Connected := by
      refine ⟨fun a b => ?_⟩
      have hto_u : ∀ x : Fin n, T'.Reachable x u := fun x => by
        rcases hreach_all x with hx | hx
        · exact (hx.mono le_sup_left).symm
        · exact ((hx.mono le_sup_left).symm.trans hadj_vw.reachable).trans (hwu_r.mono le_sup_left).symm
      exact (hto_u a).trans (hto_u b).symm
    have hT'_tree : T'.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn', ?_⟩
      rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, card_edgeSet_swap T huv hwv.symm hnot_vw]
      exact hcardT
    have hwt := treeWeight_swap_edge X T huv hwv.symm hnot_vw
    have hle := mstLength_le_treeWeight X hT'_tree
    linarith
  ·
    have hnot_uw : ¬ Tdel.Adj u w := fun h => hnot_uv (h.reachable.trans hwv_r.symm)
    let T' := Tdel ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
    have hadj_uw : T'.Adj u w := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, hwu.symm])
    have hconn' : T'.Connected := by
      refine ⟨fun a b => ?_⟩
      have hto_v : ∀ x : Fin n, T'.Reachable x v := fun x => by
        rcases hreach_all x with hx | hx
        · exact ((hx.mono le_sup_left).symm.trans hadj_uw.reachable).trans (hwv_r.mono le_sup_left).symm
        · exact (hx.mono le_sup_left).symm
      exact (hto_v a).trans (hto_v b).symm
    have hT'_tree : T'.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn', ?_⟩
      rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, card_edgeSet_swap T huv hwu.symm hnot_uw]
      exact hcardT
    have hwt := treeWeight_swap_edge X T huv hwu.symm hnot_uw
    have hle := mstLength_le_treeWeight X hT'_tree
    linarith


private lemma card_adj_lt_eq_card_edgeSet {n : ℕ} (T : SimpleGraph (Fin n)) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ T.Adj p.1 p.2)).card) =
      Nat.card T.edgeSet := by
  let s1 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ T.Adj p.1 p.2)
  let s2 := T.edgeSet.toFinset
  have hcard_eq : Nat.card T.edgeSet = s2.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [hcard_eq]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa [s2, SimpleGraph.mem_edgeSet] using hp.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact absurd (lt_trans (h1 ▸ hp1.1) (h2 ▸ hp2.1)) (lt_irrefl _)
  · intro e he
    simp only [s2, Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : T.Adj a b := he
      rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
      · exact ⟨(a, b), by simp [hlt, hadj], rfl⟩
      · exact ⟨(b, a), by simp [hlt, hadj.symm], Sym2.eq_swap⟩

theorem mstLength_ge_emptyLens_sum {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    ((n - 1 : ℕ) : ℝ) * R -
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0) ≤
      mstLength n X := by
  rcases exists_mst_attaining hn X with ⟨T, hT, hmin⟩
  rw [← hmin]
  have hcardT : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ T.Adj p.1 p.2)).card = n - 1 := by
    rw [card_adj_lt_eq_card_edgeSet T]
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at hc
    omega
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have hsum_ge :
      ∑ p ∈ pairs, (if T.Adj p.1 p.2 then R - max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0) ≤
        treeWeight n X T := by
    unfold treeWeight
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · have h1 : R - dist2 (X p.1) (X p.2) ≤ max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) := le_max_right _ _
      linarith
    · exact le_rfl
  have hsplit :
      (∑ p ∈ pairs, (if T.Adj p.1 p.2 then R - max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)) =
      (∑ p ∈ pairs, (if T.Adj p.1 p.2 then R else 0)) -
      (∑ p ∈ pairs, (if T.Adj p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  have hfirst : (∑ p ∈ pairs, (if T.Adj p.1 p.2 then R else 0)) = ((n - 1 : ℕ) : ℝ) * R := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : pairs.filter (fun p => T.Adj p.1 p.2) =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ T.Adj p.1 p.2) := by
      ext p; simp [pairs]
    rw [hfilt, hcardT]
  have hsecond :
      (∑ p ∈ pairs, (if T.Adj p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0)) ≤
      ∑ p ∈ pairs, (if isEmptyLens X p.1 p.2 then max (0 : ℝ) (R - dist2 (X p.1) (X p.2)) else 0) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hadj : T.Adj p.1 p.2
    · have hlens : isEmptyLens X p.1 p.2 := mst_edge_empty_lens X hT hmin hadj
      simp [hadj, hlens]
    · simp only [hadj, ↓reduceIte]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
  linarith


private lemma dist2_le_abs_add_abs (p q : ℝ × ℝ) :
    dist2 p q ≤ |p.1 - q.1| + |p.2 - q.2| := by
  unfold dist2
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (p.1 - q.1) ^ 2 = |p.1 - q.1| ^ 2 := (sq_abs _).symm
  have h2 : (p.2 - q.2) ^ 2 = |p.2 - q.2| ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  nlinarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]

theorem mstLength_le_six_sqrt {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ)
    (hX : ∀ i, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1) :
    mstLength n X ≤ 6 * Real.sqrt (n : ℝ) := by
  let K : ℕ := Nat.sqrt n + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let strip : ℝ × ℝ → ℕ := fun p => min (K - 1) (Nat.floor (p.1 * (K : ℝ)))
  let rkey : ℝ × ℝ → ℝ := fun p => (strip p : ℝ) + p.2
  let ble : Fin n → Fin n → Bool := fun a b =>
    decide (strip (X a) < strip (X b) ∨ (strip (X a) = strip (X b) ∧ (X a).2 ≤ (X b).2))
  let L : List (Fin n) := (List.finRange n).mergeSort ble
  have hperm : L.Perm (List.finRange n) := List.mergeSort_perm (List.finRange n) ble
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hble_trans : ∀ a b c : Fin n, ble a b = true → ble b c = true → ble a c = true := by
    intro a b c h1 h2
    simp only [ble, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩
  have hble_total : ∀ a b : Fin n, (ble a b || ble b a) = true := by
    intro a b
    rw [Bool.or_eq_true]
    simp only [ble, decide_eq_true_eq]
    rcases lt_trichotomy (strip (X a)) (strip (X b)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (X a).2 (X b).2 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  have hsorted : L.Pairwise (fun a b => ble a b = true) :=
    List.pairwise_mergeSort hble_trans hble_total (List.finRange n)
  let f : Fin n → Fin n := fun i => L.get ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hget := (List.nodup_iff_injective_get.mp hnodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  let T : SimpleGraph (Fin n) := SimpleGraph.comap σ.symm (SimpleGraph.pathGraph n)
  have hiso : T ≃g SimpleGraph.pathGraph n :=
    { toEquiv := σ.symm
      map_rel_iff' := Iff.rfl }
  have hT_tree : T.IsTree :=
    hiso.isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn))
  have hwt_eq : treeWeight n X T =
      ∑ j : Fin (n - 1),
        dist2 (X (f ⟨j.1, by omega⟩)) (X (f ⟨j.1 + 1, by omega⟩)) := by
    let E_T := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).filter (fun p => T.Adj p.1 p.2)
    have hfilt_eq : treeWeight n X T = ∑ p ∈ E_T, dist2 (X p.1) (X p.2) := by
      unfold treeWeight
      symm
      dsimp only [E_T]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by by_cases h : T.Adj p.1 p.2 <;> simp [h]
    rw [hfilt_eq]
    refine Finset.sum_bij
      (fun p hp => (⟨min (σ.symm p.1).1 (σ.symm p.2).1, by
        simp only [E_T, Finset.mem_filter, Finset.mem_univ, true_and, T, SimpleGraph.comap_adj,
          SimpleGraph.pathGraph_adj] at hp
        rcases hp.2 with h1 | h2 <;> omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 heq
      have heq_val : min (σ.symm p1.1).1 (σ.symm p1.2).1 = min (σ.symm p2.1).1 (σ.symm p2.2).1 :=
        congrArg Fin.val heq
      simp only [E_T, Finset.mem_filter, Finset.mem_univ, true_and, T, SimpleGraph.comap_adj,
        SimpleGraph.pathGraph_adj] at hp1 hp2
      set a1 := σ.symm p1.1; set b1 := σ.symm p1.2
      set a2 := σ.symm p2.1; set b2 := σ.symm p2.2
      have hset : ({a1, b1} : Finset (Fin n)) = {a2, b2} := by
        have h1 : (a1.1 = min a1.1 b1.1 ∧ b1.1 = min a1.1 b1.1 + 1) ∨
            (b1.1 = min a1.1 b1.1 ∧ a1.1 = min a1.1 b1.1 + 1) := by
          rcases hp1.2 with h | h <;> omega
        have h2 : (a2.1 = min a2.1 b2.1 ∧ b2.1 = min a2.1 b2.1 + 1) ∨
            (b2.1 = min a2.1 b2.1 ∧ a2.1 = min a2.1 b2.1 + 1) := by
          rcases hp2.2 with h | h <;> omega
        rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
        · have ea : a1 = a2 := Fin.ext (by omega)
          have eb : b1 = b2 := Fin.ext (by omega)
          rw [ea, eb]
        · have ea : a1 = b2 := Fin.ext (by omega)
          have eb : b1 = a2 := Fin.ext (by omega)
          rw [ea, eb, Finset.pair_comm]
        · have ea : a1 = b2 := Fin.ext (by omega)
          have eb : b1 = a2 := Fin.ext (by omega)
          rw [ea, eb, Finset.pair_comm]
        · have ea : a1 = a2 := Fin.ext (by omega)
          have eb : b1 = b2 := Fin.ext (by omega)
          rw [ea, eb]
      have hp_eq : ({p1.1, p1.2} : Finset (Fin n)) = {p2.1, p2.2} := by
        have hmap := congrArg (Finset.image σ) hset
        simpa [a1, b1, a2, b2] using hmap
      have hm1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← hp_eq]; simp
      have hm2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← hp_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exfalso; exact absurd (h1.trans h2.symm) (ne_of_lt hp1.1)
      · exact Prod.ext h1 h2
      · exfalso; exact absurd (lt_trans (h1 ▸ hp1.1) (h2 ▸ hp2.1)) (lt_irrefl _)
      · exfalso; exact absurd (h1.trans h2.symm) (ne_of_lt hp1.1)
    · intro j _
      let x := σ ⟨j.1, by omega⟩
      let y := σ ⟨j.1 + 1, by omega⟩
      have hne : x ≠ y := fun h => by
        have := σ.injective h; simp at this
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨(x, y), ?_, ?_⟩
        · simp only [E_T, Finset.mem_filter, Finset.mem_univ, true_and, T, SimpleGraph.comap_adj,
            SimpleGraph.pathGraph_adj, x, y, Equiv.symm_apply_apply]
          exact ⟨hlt, Or.inl trivial⟩
        · ext; simp [x, y]
      · refine ⟨(y, x), ?_, ?_⟩
        · simp only [E_T, Finset.mem_filter, Finset.mem_univ, true_and, T, SimpleGraph.comap_adj,
            SimpleGraph.pathGraph_adj, x, y, Equiv.symm_apply_apply]
          exact ⟨hlt, Or.inr trivial⟩
        · ext; simp [x, y]
    · intro p hp
      simp only [E_T, Finset.mem_filter, Finset.mem_univ, true_and, T, SimpleGraph.comap_adj,
        SimpleGraph.pathGraph_adj] at hp
      rcases hp.2 with h1 | h2
      · have hmin : min (σ.symm p.1).1 (σ.symm p.2).1 = (σ.symm p.1).1 := by omega
        have heq1 : f ⟨min (σ.symm p.1).1 (σ.symm p.2).1, by omega⟩ = p.1 := by
          change σ ⟨min (σ.symm p.1).1 (σ.symm p.2).1, by omega⟩ = p.1
          have : (⟨min (σ.symm p.1).1 (σ.symm p.2).1, by omega⟩ : Fin n) = σ.symm p.1 := Fin.ext hmin
          rw [this, Equiv.apply_symm_apply]
        have heq2 : f ⟨min (σ.symm p.1).1 (σ.symm p.2).1 + 1, by omega⟩ = p.2 := by
          change σ ⟨min (σ.symm p.1).1 (σ.symm p.2).1 + 1, by omega⟩ = p.2
          have : (⟨min (σ.symm p.1).1 (σ.symm p.2).1 + 1, by omega⟩ : Fin n) = σ.symm p.2 := Fin.ext (by dsimp only; omega)
          rw [this, Equiv.apply_symm_apply]
        rw [heq1, heq2]
      · have hmin : min (σ.symm p.1).1 (σ.symm p.2).1 = (σ.symm p.2).1 := by omega
        have heq1 : f ⟨min (σ.symm p.1).1 (σ.symm p.2).1, by omega⟩ = p.2 := by
          change σ ⟨min (σ.symm p.1).1 (σ.symm p.2).1, by omega⟩ = p.2
          have : (⟨min (σ.symm p.1).1 (σ.symm p.2).1, by omega⟩ : Fin n) = σ.symm p.2 := Fin.ext hmin
          rw [this, Equiv.apply_symm_apply]
        have heq2 : f ⟨min (σ.symm p.1).1 (σ.symm p.2).1 + 1, by omega⟩ = p.1 := by
          change σ ⟨min (σ.symm p.1).1 (σ.symm p.2).1 + 1, by omega⟩ = p.1
          have : (⟨min (σ.symm p.1).1 (σ.symm p.2).1 + 1, by omega⟩ : Fin n) = σ.symm p.1 := Fin.ext (by dsimp only; omega)
          rw [this, Equiv.apply_symm_apply]
        rw [heq1, heq2, dist2_symm]
  have hstrip_bounds : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 →
      (strip p : ℝ) ≤ p.1 * (K : ℝ) ∧ p.1 * (K : ℝ) ≤ (strip p : ℝ) + 1 := by
    intro p hp
    dsimp only [strip]
    by_cases hfl : Nat.floor (p.1 * (K : ℝ)) ≤ K - 1
    · rw [min_eq_right hfl]
      exact ⟨Nat.floor_le (by nlinarith [hp.1]), le_of_lt (Nat.lt_floor_add_one _)⟩
    · have hgt : K - 1 ≤ Nat.floor (p.1 * (K : ℝ)) := by omega
      rw [min_eq_left hgt]
      have h1 : ((K - 1 : ℕ) : ℝ) ≤ (Nat.floor (p.1 * (K : ℝ)) : ℝ) := by exact_mod_cast hgt
      have h2 : (Nat.floor (p.1 * (K : ℝ)) : ℝ) ≤ p.1 * (K : ℝ) := Nat.floor_le (by nlinarith [hp.1])
      have h3 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
      exact ⟨le_trans h1 h2, by nlinarith [hp.2]⟩
  have hstep : ∀ j : Fin (n - 1),
      dist2 (X (f ⟨j.1, by omega⟩)) (X (f ⟨j.1 + 1, by omega⟩)) ≤
        1 / (K : ℝ) +
        (rkey (X (f ⟨j.1 + 1, by omega⟩)) - rkey (X (f ⟨j.1, by omega⟩))) +
        Real.sqrt 2 * ((strip (X (f ⟨j.1 + 1, by omega⟩)) : ℝ) - (strip (X (f ⟨j.1, by omega⟩)) : ℝ)) := by
    intro j
    let a := f ⟨j.1, by omega⟩
    let b := f ⟨j.1 + 1, by omega⟩
    have hord : ble a b = true := by
      have hpw := List.pairwise_iff_get.mp hsorted
      exact hpw ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp)
    simp only [ble, decide_eq_true_eq] at hord
    rcases hord with hlt | ⟨heq, hy⟩
    · have hstep1 : (1 : ℝ) ≤ (strip (X b) : ℝ) - (strip (X a) : ℝ) := by
        have : strip (X a) + 1 ≤ strip (X b) := hlt
        have h' : (strip (X a) : ℝ) + 1 ≤ (strip (X b) : ℝ) := by exact_mod_cast this
        linarith
      have hrkey_nn : 0 ≤ rkey (X b) - rkey (X a) := by
        dsimp only [rkey]
        linarith [(hX a).2.2, (hX b).2.1]
      have hd2 := dist2_le_sqrt_two (hX a) (hX b)
      have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hinv_nn : 0 ≤ 1 / (K : ℝ) := by positivity
      nlinarith
    · have hba := hstrip_bounds (X a) (hX a).1
      have hbb := hstrip_bounds (X b) (hX b).1
      have hdx : |(X a).1 - (X b).1| ≤ 1 / (K : ℝ) := by
        rw [abs_le]
        rw [heq] at hba
        have h1 : (X a).1 * (K : ℝ) - (X b).1 * (K : ℝ) ≤ 1 := by linarith
        have h2 : (X b).1 * (K : ℝ) - (X a).1 * (K : ℝ) ≤ 1 := by linarith
        constructor
        · rw [← neg_div, div_le_iff₀ hK_pos]; nlinarith
        · rw [le_div_iff₀ hK_pos]; nlinarith
      have hdy : |(X a).2 - (X b).2| = (X b).2 - (X a).2 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]
      have hdist := dist2_le_abs_add_abs (X a) (X b)
      rw [hdy] at hdist
      dsimp only [rkey]; rw [heq]
      linarith
  have htele : ∀ (m : ℕ) (hm : m < n) (g : Fin n → ℝ),
      (∑ j : Fin m, (g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩)) =
        g ⟨m, hm⟩ - g ⟨0, hn⟩ := by
    intro m
    induction m with
    | zero => intro _ g; simp
    | succ k ih =>
      intro hk g
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega) g]
      ring
  have hsum_le : treeWeight n X T ≤
      ((n - 1 : ℕ) : ℝ) * (1 / (K : ℝ)) +
      (rkey (X (f ⟨n - 1, by omega⟩)) - rkey (X (f ⟨0, hn⟩))) +
      Real.sqrt 2 * ((strip (X (f ⟨n - 1, by omega⟩)) : ℝ) - (strip (X (f ⟨0, hn⟩)) : ℝ)) := by
    rw [hwt_eq]
    calc ∑ j : Fin (n - 1), dist2 (X (f ⟨j.1, by omega⟩)) (X (f ⟨j.1 + 1, by omega⟩))
        ≤ ∑ j : Fin (n - 1),
            (1 / (K : ℝ) +
              (rkey (X (f ⟨j.1 + 1, by omega⟩)) - rkey (X (f ⟨j.1, by omega⟩))) +
              Real.sqrt 2 * ((strip (X (f ⟨j.1 + 1, by omega⟩)) : ℝ) - (strip (X (f ⟨j.1, by omega⟩)) : ℝ))) :=
          Finset.sum_le_sum fun j _ => hstep j
      _ = ((n - 1 : ℕ) : ℝ) * (1 / (K : ℝ)) +
          (∑ j : Fin (n - 1), (rkey (X (f ⟨j.1 + 1, by omega⟩)) - rkey (X (f ⟨j.1, by omega⟩)))) +
          Real.sqrt 2 * (∑ j : Fin (n - 1),
            ((strip (X (f ⟨j.1 + 1, by omega⟩)) : ℝ) - (strip (X (f ⟨j.1, by omega⟩)) : ℝ))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ = _ := by
          rw [htele (n - 1) (by omega) (fun i => rkey (X (f i))),
            htele (n - 1) (by omega) (fun i => (strip (X (f i)) : ℝ))]
  have hK_ge_sq : Real.sqrt (n : ℝ) ≤ (K : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hreal : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (le_of_lt (by simpa [sq] using hlt : n < (Nat.sqrt n + 1) ^ 2))
    exact hreal
  have hK_le_sq : (K : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : (Nat.sqrt n) ^ 2 ≤ n)
    dsimp only [K]; push_cast; linarith
  have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hrkey_hi : rkey (X (f ⟨n - 1, by omega⟩)) ≤ (K : ℝ) := by
    dsimp only [rkey, strip]
    have h1_nat : min (K - 1) (Nat.floor ((X (f ⟨n - 1, by omega⟩)).1 * (K : ℝ))) ≤ K - 1 :=
      Nat.min_le_left _ _
    have h1 : ((min (K - 1) (Nat.floor ((X (f ⟨n - 1, by omega⟩)).1 * (K : ℝ))) : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast h1_nat
    have h2 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
    linarith [(hX (f ⟨n - 1, by omega⟩)).2.2]
  have hrkey_lo : 0 ≤ rkey (X (f ⟨0, hn⟩)) := by
    dsimp only [rkey]
    have hnn : (0 : ℝ) ≤ (strip (X (f ⟨0, hn⟩)) : ℝ) := Nat.cast_nonneg _
    linarith [(hX (f ⟨0, hn⟩)).2.1, hnn]
  have hst_hi : (strip (X (f ⟨n - 1, by omega⟩)) : ℝ) ≤ (K : ℝ) := by
    dsimp only [strip]
    have : min (K - 1) (Nat.floor ((X (f ⟨n - 1, by omega⟩)).1 * (K : ℝ))) ≤ K :=
      le_trans (min_le_left _ _) (Nat.sub_le _ _)
    exact_mod_cast this
  have hst_lo : 0 ≤ (strip (X (f ⟨0, hn⟩)) : ℝ) := Nat.cast_nonneg _
  have hterm1 : ((n - 1 : ℕ) : ℝ) * (1 / (K : ℝ)) ≤ Real.sqrt (n : ℝ) := by
    rw [mul_one_div, div_le_iff₀ hK_pos]
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hmul : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hT_le := mstLength_le_treeWeight X hT_tree
  nlinarith [Real.sqrt_nonneg 2]

end EMST2DLB
