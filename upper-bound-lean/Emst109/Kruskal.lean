module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.List.Sort
public import Emst109.Defs

@[expose] public section


namespace Emst109.Kruskal

open MeasureTheory Set Filter Emst109
open scoped Classical

def threshGraph {n : ℕ} (X : Fin n → Point) (r : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ euclDist (X i) (X j) ≤ r
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have heq : euclDist (X j) (X i) = euclDist (X i) (X j) := by
      unfold euclDist; congr 1; ring
    exact heq.le.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma euclDist_symm (p q : Point) : euclDist p q = euclDist q p := by
  unfold euclDist; congr 1; ring

lemma euclDist_nonneg (p q : Point) : 0 ≤ euclDist p q := Real.sqrt_nonneg _

lemma euclDist_self (p : Point) : euclDist p p = 0 := by
  simp [euclDist]

lemma euclDist_le_sqrt_two {p q : Point}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    euclDist p q ≤ Real.sqrt 2 := by
  unfold euclDist
  apply Real.sqrt_le_sqrt
  have hx : (p.1 - q.1) ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have hy : (p.2 - q.2) ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  linarith

lemma threshGraph_mono {n : ℕ} (X : Fin n → Point) {r1 r2 : ℝ} (h : r1 ≤ r2) :
    threshGraph X r1 ≤ threshGraph X r2 :=
  fun _ _ hadj => ⟨hadj.1, hadj.2.trans h⟩

def isLeftmost {n : ℕ} (X : Fin n → Point) (r : ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, (threshGraph X r).Reachable i j →
    (X i).1 < (X j).1 ∨ ((X i).1 = (X j).1 ∧ i ≤ j)

private def lexLt {n : ℕ} (X : Fin n → Point) (i j : Fin n) : Prop :=
  (X i).1 < (X j).1 ∨ ((X i).1 = (X j).1 ∧ i < j)

private lemma lexLe_iff {n : ℕ} (X : Fin n → Point) (i j : Fin n) :
    ((X i).1 < (X j).1 ∨ ((X i).1 = (X j).1 ∧ i ≤ j)) ↔ (i = j ∨ lexLt X i j) := by
  constructor
  · rintro (h | ⟨he, hle⟩)
    · exact Or.inr (Or.inl h)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨he, hlt⟩)
  · rintro (rfl | h | ⟨he, hlt⟩)
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨he, hlt.le⟩

lemma isLeftmost_antitone {n : ℕ} (X : Fin n → Point) {r1 r2 : ℝ} (h : r1 ≤ r2) {i : Fin n}
    (hi : isLeftmost X r2 i) : isLeftmost X r1 i :=
  fun j hr => hi j (SimpleGraph.Reachable.mono (threshGraph_mono X h) hr)

noncomputable def numComp {n : ℕ} (X : Fin n → Point) (r : ℝ) : ℕ :=
  Fintype.card (threshGraph X r).ConnectedComponent

lemma numComp_eq_card_leftmost {n : ℕ} (X : Fin n → Point) (r : ℝ) :
    numComp X r = (Finset.univ.filter (fun i : Fin n => isLeftmost X r i)).card := by
  classical
  let G := threshGraph X r
  let S := Finset.univ.filter (fun i : Fin n => isLeftmost X r i)
  have huniq : ∀ c : G.ConnectedComponent, ∃! i : Fin n, G.connectedComponentMk i = c ∧ isLeftmost X r i := by
    intro c
    obtain ⟨v0, hv0⟩ := Quot.exists_rep c
    let C : Finset (Fin n) := Finset.univ.filter (fun j => G.connectedComponentMk j = c)
    have hCne : C.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
    obtain ⟨m, hmC, hm_min⟩ := C.exists_min_image (fun j : Fin n => toLex ((X j).1, j)) hCne
    refine ⟨m, ⟨(Finset.mem_filter.mp hmC).2, ?_⟩, ?_⟩
    · intro j hr
      have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← (Finset.mem_filter.mp hmC).2]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hr).symm⟩
      have hle := Prod.Lex.le_iff.mp (hm_min j hjC)
      rcases hle with hlt | ⟨heq, h2⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, h2⟩
    · rintro j ⟨hjc, hjlm⟩
      have hr : G.Reachable m j := SimpleGraph.ConnectedComponent.eq.mp
        (((Finset.mem_filter.mp hmC).2).trans hjc.symm)
      have h1 := hjlm m hr.symm
      have hm_lm : (X m).1 < (X j).1 ∨ ((X m).1 = (X j).1 ∧ m ≤ j) := by
        have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩
        rcases Prod.Lex.le_iff.mp (hm_min j hjC) with hlt | ⟨heq, h2⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, h2⟩
      rcases h1 with h1 | ⟨he1, hle1⟩ <;> rcases hm_lm with h2 | ⟨he2, hle2⟩
      · linarith
      · linarith
      · linarith
      · exact le_antisymm hle1 hle2
  have hcard_eq : Fintype.card S = Fintype.card G.ConnectedComponent := Fintype.card_of_bijective (f := fun x : S => G.connectedComponentMk x.1) (by
    constructor
    · intro a b hab
      have ha := (Finset.mem_filter.mp a.2).2
      have hb := (Finset.mem_filter.mp b.2).2
      obtain ⟨_, _, huniq_c⟩ := huniq (G.connectedComponentMk a.1)
      exact Subtype.ext ((huniq_c a.1 ⟨rfl, ha⟩).trans (huniq_c b.1 ⟨hab.symm, hb⟩).symm)
    · intro c
      obtain ⟨i, ⟨hic, hilm⟩, _⟩ := huniq c
      exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilm⟩⟩, hic⟩)
  unfold numComp
  rw [← hcard_eq, Fintype.card_coe]

private lemma reachable_iff_short_path {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    G.Reachable i j ↔
      ∃ k : Fin (n + 1), ∃ p : Fin (k.1 + 1) → Fin n,
        p 0 = i ∧ p ⟨k.1, Nat.lt_succ_self _⟩ = j ∧
        ∀ t : Fin k.1, G.Adj (p t.castSucc) (p t.succ) := by
  constructor
  · rintro ⟨w⟩
    let p0 := w.toPath
    have hlen : p0.1.length < n + 1 := by
      have := p0.2.length_lt
      rw [Fintype.card_fin] at this
      omega
    refine ⟨⟨p0.1.length, hlen⟩, fun t => p0.1.getVert t.1, ?_, ?_, ?_⟩
    · simp [SimpleGraph.Walk.getVert_zero]
    · simp [SimpleGraph.Walk.getVert_length]
    · intro t; exact p0.1.adj_getVert_succ t.2
  · rintro ⟨k, p, h0, hk, hadj⟩
    have haux : ∀ m : ℕ, (hm : m ≤ k.1) → G.Reachable (p 0) (p ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        exact (ih (Nat.le_of_succ_le hm)).trans
          (SimpleGraph.Adj.reachable (hadj ⟨m, Nat.lt_of_succ_le hm⟩))
    have := haux k.1 le_rfl
    rwa [h0, hk] at this

lemma measurableSet_isLeftmost {n : ℕ} (i : Fin n) :
    MeasurableSet {p : (Fin n → Point) × ℝ | isLeftmost p.1 p.2 i} := by
  have hmeas_reach : ∀ j : Fin n,
      MeasurableSet {p : (Fin n → Point) × ℝ | (threshGraph p.1 p.2).Reachable i j} := by
    intro j
    have heq : {p : (Fin n → Point) × ℝ | (threshGraph p.1 p.2).Reachable i j} =
        ⋃ k : Fin (n + 1), ⋃ q : {q : Fin (k.1 + 1) → Fin n // q 0 = i ∧ q ⟨k.1, Nat.lt_succ_self _⟩ = j},
          ⋂ t : Fin k.1, {p : (Fin n → Point) × ℝ |
            q.1 t.castSucc ≠ q.1 t.succ ∧ euclDist (p.1 (q.1 t.castSucc)) (p.1 (q.1 t.succ)) ≤ p.2} := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      rw [reachable_iff_short_path]
      constructor
      · rintro ⟨k, q, h0, hk, ha⟩
        exact ⟨k, ⟨q, h0, hk⟩, ha⟩
      · rintro ⟨k, ⟨q, h0, hk⟩, ha⟩
        exact ⟨k, q, h0, hk, ha⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun q => MeasurableSet.iInter fun t => ?_
    have hc : Continuous (fun p : (Fin n → Point) × ℝ =>
        euclDist (p.1 (q.1 t.castSucc)) (p.1 (q.1 t.succ))) := by
      unfold euclDist
      fun_prop
    by_cases hne : q.1 t.castSucc ≠ q.1 t.succ
    · simpa [hne] using measurableSet_le hc.measurable measurable_snd
    · simp [hne]
  have hord : ∀ j : Fin n,
      MeasurableSet {p : (Fin n → Point) × ℝ | (p.1 i).1 < (p.1 j).1 ∨ ((p.1 i).1 = (p.1 j).1 ∧ i ≤ j)} := by
    intro j
    have h1 : MeasurableSet {p : (Fin n → Point) × ℝ | (p.1 i).1 < (p.1 j).1} :=
      measurableSet_lt (by fun_prop : Continuous fun p : (Fin n → Point) × ℝ => (p.1 i).1).measurable
        (by fun_prop : Continuous fun p : (Fin n → Point) × ℝ => (p.1 j).1).measurable
    have h2 : MeasurableSet {p : (Fin n → Point) × ℝ | (p.1 i).1 = (p.1 j).1} :=
      measurableSet_eq_fun (by fun_prop : Continuous fun p : (Fin n → Point) × ℝ => (p.1 i).1).measurable
        (by fun_prop : Continuous fun p : (Fin n → Point) × ℝ => (p.1 j).1).measurable
    by_cases hij : i ≤ j
    · have heq : {p : (Fin n → Point) × ℝ | (p.1 i).1 < (p.1 j).1 ∨ ((p.1 i).1 = (p.1 j).1 ∧ i ≤ j)} =
          {p | (p.1 i).1 < (p.1 j).1} ∪ {p | (p.1 i).1 = (p.1 j).1} := by
        ext p; simp [hij]
      rw [heq]; exact h1.union h2
    · have heq : {p : (Fin n → Point) × ℝ | (p.1 i).1 < (p.1 j).1 ∨ ((p.1 i).1 = (p.1 j).1 ∧ i ≤ j)} =
          {p | (p.1 i).1 < (p.1 j).1} := by
        ext p; simp [hij]
      rw [heq]; exact h1
  have heq : {p : (Fin n → Point) × ℝ | isLeftmost p.1 p.2 i} =
      ⋂ j : Fin n, ({p | (threshGraph p.1 p.2).Reachable i j}ᶜ ∪
        {p | (p.1 i).1 < (p.1 j).1 ∨ ((p.1 i).1 = (p.1 j).1 ∧ i ≤ j)}) := by
    ext p; simp [isLeftmost, imp_iff_not_or]
  rw [heq]
  exact MeasurableSet.iInter fun j => (hmeas_reach j).compl.union (hord j)

lemma exists_spanningTree (n : ℕ) (hn : 0 < n) :
    ∃ E : Finset (Sym2 (Fin n)), isSpanningTree n E := by
  let v0 : Fin n := ⟨0, hn⟩
  let E : Finset (Sym2 (Fin n)) := (Finset.univ.erase v0).image (fun j => s(v0, j))
  refine ⟨E, ?_⟩
  have hge : SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) = SimpleGraph.starGraph v0 := by
    ext a b
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, E, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨⟨j, hj, heq⟩, hne⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, Or.inl rfl⟩
      · exact ⟨hne, Or.inr rfl⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact ⟨⟨b, hne.symm, rfl⟩, hne⟩
      · exact ⟨⟨a, hne, Sym2.eq_swap⟩, hne⟩
  rw [isSpanningTree, hge]
  refine ⟨?_, SimpleGraph.isAcyclic_starGraph v0⟩
  have : Nonempty (Fin n) := ⟨v0⟩
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : Fin n, (SimpleGraph.starGraph v0).Reachable v0 x := by
    intro x
    by_cases hx : x = v0
    · subst hx; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (SimpleGraph.starGraph_center_adj (Ne.symm hx))
  exact (h0 a).symm.trans (h0 b)

lemma treeLength_nonneg (n : ℕ) (X : Fin n → Point) (E : Finset (Sym2 (Fin n))) :
    0 ≤ treeLength n X E := by
  unfold treeLength
  refine Finset.sum_nonneg fun e _ => ?_
  induction e using Sym2.ind with
  | _ i j => exact euclDist_nonneg _ _

lemma mstLength_nonneg {n : ℕ} (hn : 0 < n) (X : Fin n → Point) :
    0 ≤ mstLength n X := by
  obtain ⟨E0, hE0⟩ := exists_spanningTree n hn
  unfold mstLength
  refine le_csInf ⟨treeLength n X E0, E0, hE0, rfl⟩ ?_
  rintro L ⟨E, _, rfl⟩
  exact treeLength_nonneg n X E

lemma mstLength_le_of_spanningTree {n : ℕ} (X : Fin n → Point) {E : Finset (Sym2 (Fin n))}
    (hE : isSpanningTree n E) :
    mstLength n X ≤ treeLength n X E := by
  unfold mstLength
  refine csInf_le ⟨0, ?_⟩ ⟨E, hE, rfl⟩
  rintro L ⟨E', _, rfl⟩
  exact treeLength_nonneg n X E'

lemma measurable_mstLength {n : ℕ} (hn : 0 < n) :
    Measurable (fun X : Fin n → Point => mstLength n X) := by
  classical
  let T : Finset (Finset (Sym2 (Fin n))) := Finset.univ.filter (fun E => isSpanningTree n E)
  obtain ⟨E0, hE0⟩ := exists_spanningTree n hn
  have hTne : T.Nonempty := ⟨E0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE0⟩⟩
  have heq : (fun X : Fin n → Point => mstLength n X) =
      fun X => T.inf' hTne (fun E => treeLength n X E) := by
    ext X
    apply le_antisymm
    · refine Finset.le_inf' hTne _ fun E hE => ?_
      exact mstLength_le_of_spanningTree X (Finset.mem_filter.mp hE).2
    · obtain ⟨E1, hE1T, hmin⟩ := T.exists_mem_eq_inf' hTne (fun E => treeLength n X E)
      rw [hmin]
      unfold mstLength
      refine le_csInf ⟨treeLength n X E0, E0, hE0, rfl⟩ ?_
      rintro L ⟨E, hE, rfl⟩
      rw [← hmin]
      exact Finset.inf'_le (f := fun E => treeLength n X E)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
  rw [heq]
  have hmeas_edge : ∀ e : Sym2 (Fin n),
      Measurable (fun X : Fin n → Point => Sym2.lift ⟨fun i j => euclDist (X i) (X j), fun i j => by
        simp [euclDist, sub_eq_add_neg]; congr 1; ring⟩ e) := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      exact (by unfold euclDist; fun_prop : Continuous fun X : Fin n → Point => euclDist (X i) (X j)).measurable
  have hmeas_tree : ∀ E : Finset (Sym2 (Fin n)), Measurable (fun X : Fin n → Point => treeLength n X E) := by
    intro E
    unfold treeLength
    exact Finset.measurable_sum E fun e _ => hmeas_edge e
  clear heq hE0 E0
  have hmeas_inf : ∀ (U : Finset (Finset (Sym2 (Fin n)))) (hU : U.Nonempty),
      Measurable (fun X : Fin n → Point => U.inf' hU (fun E => treeLength n X E)) := by
    intro U
    induction U using Finset.cons_induction with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | cons a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · have : (fun X : Fin n → Point => (Finset.cons a s ha).inf' (Finset.cons_nonempty _) (fun E => treeLength n X E)) =
            fun X => min (treeLength n X a) (s.inf' hs (fun E => treeLength n X E)) := by
          ext X
          exact Finset.inf'_cons hs (fun E => treeLength n X E)
        rw [this]
        exact (hmeas_tree a).min (ih hs)
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have : (fun X : Fin n → Point => (Finset.cons a s ha).inf' (Finset.cons_nonempty _) (fun E => treeLength n X E)) =
            fun X => treeLength n X a := by
          ext X; subst hs_eq; simp
        rw [this]
        exact hmeas_tree a
  exact hmeas_inf T hTne

private lemma card_comp_sup_edge {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : ¬ G.Reachable u v) :
    Fintype.card (G ⊔ SimpleGraph.edge u v).ConnectedComponent + 1 =
      Fintype.card G.ConnectedComponent := by
  classical
  let G' := G ⊔ SimpleGraph.edge u v
  let cu : G.ConnectedComponent := G.connectedComponentMk u
  let cv : G.ConnectedComponent := G.connectedComponentMk v
  have hcuv : cu ≠ cv := fun h => huv (SimpleGraph.ConnectedComponent.eq.mp h)
  have hreach_G' : ∀ x y : Fin n, G'.Reachable x y →
      G.Reachable x y ∨
        ((G.Reachable x u ∨ G.Reachable x v) ∧ (G.Reachable y u ∨ G.Reachable y v)) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      have hab' : G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
        rcases hab with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases hab' with hg | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hb, hc⟩
        · exact Or.inl (hg.reachable.trans hbc)
        · exact Or.inr ⟨hb.elim (fun h => Or.inl (hg.reachable.trans h))
            (fun h => Or.inr (hg.reachable.trans h)), hc⟩
      · rcases ih with hvc | ⟨_, hc⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr hvc.symm⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), hc⟩
      · rcases ih with huc | ⟨_, hc⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl huc.symm⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), hc⟩
  let q : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE le_sup_left)
  have hq_surj : Function.Surjective q := by
    intro c'
    obtain ⟨x, rfl⟩ := Quot.exists_rep c'
    exact ⟨G.connectedComponentMk x, rfl⟩
  have hq_uv : q cu = q cv := by
    apply SimpleGraph.ConnectedComponent.eq.mpr
    have hne : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl _)
    have hadj : G'.Adj u v := by
      simp only [G', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      exact Or.inr ⟨Or.inl ⟨trivial, trivial⟩, hne⟩
    exact hadj.reachable
  let S : Finset G.ConnectedComponent := Finset.univ.erase cv
  have hbij : Function.Bijective (fun c : S => q c.1) := by
    constructor
    · intro a b hab
      obtain ⟨xa, hxa⟩ := Quot.exists_rep a.1
      obtain ⟨xb, hxb⟩ := Quot.exists_rep b.1
      have hreach : G'.Reachable xa xb := by
        apply SimpleGraph.ConnectedComponent.eq.mp
        have : q (G.connectedComponentMk xa) = q (G.connectedComponentMk xb) := by
          change q (Quot.mk _ xa) = q (Quot.mk _ xb)
          rw [hxa, hxb]; exact hab
        exact this
      rcases hreach_G' xa xb hreach with hg | ⟨ha, hb⟩
      · exact Subtype.ext (by rw [← hxa, ← hxb]; exact SimpleGraph.ConnectedComponent.eq.mpr hg)
      · have hane : a.1 ≠ cv := (Finset.mem_erase.mp a.2).1
        have hbne : b.1 ≠ cv := (Finset.mem_erase.mp b.2).1
        have ha_eq : a.1 = cu := by
          rcases ha with h | h
          · rw [← hxa]; exact SimpleGraph.ConnectedComponent.eq.mpr h
          · exact absurd (by rw [← hxa]; exact SimpleGraph.ConnectedComponent.eq.mpr h) hane
        have hb_eq : b.1 = cu := by
          rcases hb with h | h
          · rw [← hxb]; exact SimpleGraph.ConnectedComponent.eq.mpr h
          · exact absurd (by rw [← hxb]; exact SimpleGraph.ConnectedComponent.eq.mpr h) hbne
        exact Subtype.ext (ha_eq.trans hb_eq.symm)
    · intro c'
      obtain ⟨c, rfl⟩ := hq_surj c'
      by_cases hc : c = cv
      · subst hc
        exact ⟨⟨cu, Finset.mem_erase.mpr ⟨hcuv, Finset.mem_univ _⟩⟩, hq_uv⟩
      · exact ⟨⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩, rfl⟩
  have hcard_S : Fintype.card S = Fintype.card G'.ConnectedComponent :=
    Fintype.card_of_bijective hbij
  have hScard : Fintype.card S + 1 = Fintype.card G.ConnectedComponent := by
    have h1 : Fintype.card S = S.card := Fintype.card_coe S
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ cv), Finset.card_univ]
    have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
    omega
  rw [← hcard_S]; exact hScard

private lemma extend_forest {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n)))
    (hacyc : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsAcyclic)
    (hsub : SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G)
    (hno_diag : ∀ e ∈ E, ¬ e.IsDiag) :
    ∃ E' : Finset (Sym2 (Fin n)),
      E ⊆ E' ∧
      (∀ e ∈ E', ¬ e.IsDiag) ∧
      (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).IsAcyclic ∧
      SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n))) ≤ G ∧
      (∀ i j : Fin n, (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).Reachable i j ↔ G.Reachable i j) ∧
      E'.card + Fintype.card G.ConnectedComponent =
        E.card + Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).ConnectedComponent := by
  classical
  suffices ∀ m : ℕ, ∀ (E : Finset (Sym2 (Fin n))),
      Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).ConnectedComponent = m →
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsAcyclic →
      SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G →
      (∀ e ∈ E, ¬ e.IsDiag) →
      ∃ E' : Finset (Sym2 (Fin n)),
        E ⊆ E' ∧
        (∀ e ∈ E', ¬ e.IsDiag) ∧
        (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).IsAcyclic ∧
        SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n))) ≤ G ∧
        (∀ i j : Fin n, (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).Reachable i j ↔ G.Reachable i j) ∧
        E'.card + Fintype.card G.ConnectedComponent =
          E.card + Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).ConnectedComponent from
    this _ E rfl hacyc hsub hno_diag
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E hm hacyc hsub hno_diag
    let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
    by_cases hdone : ∀ u v : Fin n, G.Adj u v → F.Reachable u v
    ·
      have hreach_eq : ∀ i j : Fin n, F.Reachable i j ↔ G.Reachable i j := by
        intro i j
        constructor
        · exact SimpleGraph.Reachable.mono hsub
        · rintro ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hab _ ihw => exact (hdone _ _ hab).trans ihw
      have hcard_eq : Fintype.card F.ConnectedComponent = Fintype.card G.ConnectedComponent := by
        let q : F.ConnectedComponent → G.ConnectedComponent :=
          SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hsub)
        refine Fintype.card_of_bijective (f := q) ⟨?_, ?_⟩
        · intro a b hab
          obtain ⟨xa, rfl⟩ := Quot.exists_rep a
          obtain ⟨xb, rfl⟩ := Quot.exists_rep b
          exact SimpleGraph.ConnectedComponent.eq.mpr
            ((hreach_eq xa xb).mpr (SimpleGraph.ConnectedComponent.eq.mp hab))
        · intro c
          obtain ⟨x, rfl⟩ := Quot.exists_rep c
          exact ⟨F.connectedComponentMk x, rfl⟩
      exact ⟨E, Finset.Subset.refl _, hno_diag, hacyc, hsub, hreach_eq, by rw [hcard_eq]⟩
    · push Not at hdone
      obtain ⟨u, v, huv_G, hnreach⟩ := hdone
      have hne : u ≠ v := huv_G.ne
      have he_not_mem : s(u, v) ∉ E := fun hmem =>
        hnreach (SimpleGraph.Adj.reachable (by
          exact ⟨hmem, hne⟩))
      let E1 := insert s(u, v) E
      have hF1 : SimpleGraph.fromEdgeSet (E1 : Set (Sym2 (Fin n))) = F ⊔ SimpleGraph.edge u v := by
        ext a b
        simp only [F, E1, Finset.coe_insert, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          SimpleGraph.sup_adj, SimpleGraph.edge_adj, Sym2.eq_iff]
        tauto
      have hacyc1 : (SimpleGraph.fromEdgeSet (E1 : Set (Sym2 (Fin n)))).IsAcyclic := by
        rw [hF1]; exact hacyc.sup_edge_of_not_reachable hnreach
      have hsub1 : SimpleGraph.fromEdgeSet (E1 : Set (Sym2 (Fin n))) ≤ G := by
        rw [hF1]
        refine sup_le hsub ?_
        intro a b hab
        simp only [SimpleGraph.edge_adj] at hab
        rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_G
        · exact huv_G.symm
      have hnd1 : ∀ e ∈ E1, ¬ e.IsDiag := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | hmem
        · exact Sym2.mk_isDiag_iff.not.mpr hne
        · exact hno_diag e hmem
      have hdrop : Fintype.card (SimpleGraph.fromEdgeSet (E1 : Set (Sym2 (Fin n)))).ConnectedComponent + 1 = m := by
        rw [hF1, ← hm]; exact card_comp_sup_edge F hnreach
      have hcard1 : E1.card = E.card + 1 := Finset.card_insert_of_notMem he_not_mem
      obtain ⟨E', hE1sub, hnd', hacyc', hsub', hreach', hcard_eq⟩ :=
        ih _ (by omega) E1 rfl hacyc1 hsub1 hnd1
      exact ⟨E', (Finset.subset_insert _ _).trans hE1sub, hnd', hacyc', hsub', hreach', by omega⟩

private noncomputable def kruskalSum {n : ℕ} (X : Fin n → Point) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | r0, r1 :: rest =>
    ((numComp X r0 : ℝ) - (numComp X r1 : ℝ)) * r1 + kruskalSum X r1 rest

private noncomputable def stepArea {n : ℕ} (X : Fin n → Point) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | r0, r1 :: rest =>
    (numComp X r0 : ℝ) * (r1 - r0) + stepArea X r1 rest

private lemma kruskalSum_eq_stepArea {n : ℕ} (X : Fin n → Point) :
    ∀ (r0 : ℝ) (rs : List ℝ),
      kruskalSum X r0 rs =
        stepArea X r0 rs + (numComp X r0 : ℝ) * r0 - (numComp X (rs.getLastD r0) : ℝ) * rs.getLastD r0 := by
  intro r0 rs
  induction rs generalizing r0 with
  | nil => simp [kruskalSum, stepArea]
  | cons r1 rest ih =>
    simp only [kruskalSum, stepArea, List.getLastD_cons]
    have h := ih r1
    linarith

private lemma build_kruskal_aux {n : ℕ} (X : Fin n → Point) :
    ∀ (r0 : ℝ) (rs : List ℝ) (E0 : Finset (Sym2 (Fin n))),
      0 ≤ r0 →
      (∀ r ∈ rs, r0 ≤ r) →
      rs.Pairwise (· ≤ ·) →
      (∀ e ∈ E0, ¬ e.IsDiag) →
      (SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin n)))).IsAcyclic →
      SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin n))) ≤ threshGraph X r0 →
      (∀ i j : Fin n, (SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable i j ↔
        (threshGraph X r0).Reachable i j) →
      ∃ E' : Finset (Sym2 (Fin n)),
        E0 ⊆ E' ∧
        (∀ e ∈ E', ¬ e.IsDiag) ∧
        (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).IsAcyclic ∧
        SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n))) ≤ threshGraph X (rs.getLastD r0) ∧
        (∀ i j : Fin n, (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).Reachable i j ↔
          (threshGraph X (rs.getLastD r0)).Reachable i j) ∧
        treeLength n X (E' \ E0) ≤ kruskalSum X r0 rs := by
  intro r0 rs
  induction rs generalizing r0 with
  | nil =>
    intro E0 _ _ _ hnd hacyc hsub hreach
    exact ⟨E0, Finset.Subset.refl _, hnd, hacyc, hsub, hreach, by simp [treeLength, kruskalSum]⟩
  | cons r1 rest ih =>
    intro E0 hr0 hall hpair hnd hacyc hsub hreach
    have hr01 : r0 ≤ r1 := hall r1 (List.mem_cons_self ..)
    have hrest_ge : ∀ r ∈ rest, r1 ≤ r := fun r hr =>
      (List.pairwise_cons.mp hpair).1 r hr
    have hrest_pair : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hsub1 : SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin n))) ≤ threshGraph X r1 :=
      hsub.trans (threshGraph_mono X hr01)
    obtain ⟨E1, hE01, hnd1, hacyc1, hsub1', hreach1, hcard1⟩ :=
      extend_forest (threshGraph X r1) E0 hacyc hsub1 hnd
    have hcomp0 : Fintype.card (SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin n)))).ConnectedComponent =
        numComp X r0 := by
      unfold numComp
      let F0 := SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin n)))
      let q : F0.ConnectedComponent → (threshGraph X r0).ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hsub)
      refine Fintype.card_of_bijective (f := q) ⟨?_, ?_⟩
      · intro a b hab
        obtain ⟨xa, rfl⟩ := Quot.exists_rep a
        obtain ⟨xb, rfl⟩ := Quot.exists_rep b
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach xa xb).mpr (SimpleGraph.ConnectedComponent.eq.mp hab))
      · intro c
        obtain ⟨x, rfl⟩ := Quot.exists_rep c
        exact ⟨F0.connectedComponentMk x, rfl⟩
    have hstep_len : treeLength n X (E1 \ E0) ≤ ((numComp X r0 : ℝ) - (numComp X r1 : ℝ)) * r1 := by
      have hcard_diff : ((E1 \ E0).card : ℝ) = (numComp X r0 : ℝ) - (numComp X r1 : ℝ) := by
        have h1 : E1.card = (E1 \ E0).card + E0.card := by
          rw [Finset.card_sdiff_add_card_eq_card hE01]
        have h2 : (E1 \ E0).card + numComp X r1 = numComp X r0 := by
          rw [← hcomp0]; unfold numComp; omega
        have : ((E1 \ E0).card : ℝ) + (numComp X r1 : ℝ) = (numComp X r0 : ℝ) := by
          exact_mod_cast h2
        linarith
      calc treeLength n X (E1 \ E0)
          ≤ ∑ _e ∈ E1 \ E0, r1 := by
            refine Finset.sum_le_sum fun e he => ?_
            have hmem1 : e ∈ E1 := (Finset.mem_sdiff.mp he).1
            induction e using Sym2.ind with
            | _ i j =>
              have hne : i ≠ j := Sym2.mk_isDiag_iff.not.mp (hnd1 _ hmem1)
              have hadj : (threshGraph X r1).Adj i j := hsub1' ⟨hmem1, hne⟩
              exact hadj.2
        _ = ((E1 \ E0).card : ℝ) * r1 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((numComp X r0 : ℝ) - (numComp X r1 : ℝ)) * r1 := by rw [hcard_diff]
    obtain ⟨E', hE1', hnd', hacyc', hsub', hreach', hlen_rest⟩ :=
      ih r1 E1 (hr0.trans hr01) hrest_ge hrest_pair hnd1 hacyc1 hsub1' hreach1
    have hsplit_sdiff : E' \ E0 = (E' \ E1) ∪ (E1 \ E0) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨h1, h0⟩
        by_cases hm : e ∈ E1
        · exact Or.inr ⟨hm, h0⟩
        · exact Or.inl ⟨h1, hm⟩
      · rintro (⟨h1, hm⟩ | ⟨hm, h0⟩)
        · exact ⟨h1, fun h0 => hm (hE01 h0)⟩
        · exact ⟨hE1' hm, h0⟩
    have hdisj : Disjoint (E' \ E1) (E1 \ E0) :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hlen_tot : treeLength n X (E' \ E0) = treeLength n X (E' \ E1) + treeLength n X (E1 \ E0) := by
      unfold treeLength; rw [hsplit_sdiff, Finset.sum_union hdisj]
    refine ⟨E', hE01.trans hE1', hnd', hacyc', ?_, ?_, ?_⟩
    · rw [List.getLastD_cons]; exact hsub'
    · rw [List.getLastD_cons]; exact hreach'
    · simp only [kruskalSum]; linarith

private lemma stepArea_eq_integral {n : ℕ} (X : Fin n → Point) :
    ∀ (r0 : ℝ) (rs : List ℝ),
      0 ≤ r0 →
      (∀ r ∈ rs, r0 ≤ r) →
      rs.Pairwise (· ≤ ·) →
      (∀ i j : Fin n, euclDist (X i) (X j) ≤ r0 ∨ euclDist (X i) (X j) ∈ rs) →
      stepArea X r0 rs = ∫ r in Ico r0 (rs.getLastD r0), (numComp X r : ℝ) := by
  intro r0 rs
  induction rs generalizing r0 with
  | nil =>
    intro _ _ _ _
    simp [stepArea]
  | cons r1 rest ih =>
    intro hr0 hall hpair hmem
    have hr01 : r0 ≤ r1 := hall r1 (List.mem_cons_self ..)
    have hrest_ge : ∀ r ∈ rest, r1 ≤ r := fun r hr =>
      (List.pairwise_cons.mp hpair).1 r hr
    have hrest_pair : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast_ge : r1 ≤ rest.getLastD r1 := by
      cases rest with
      | nil => simp
      | cons a l =>
        have h1 : (a :: l).getLastD r1 = (a :: l).getLast (List.cons_ne_nil a l) := rfl
        rw [h1]
        exact hrest_ge _ (List.getLast_mem (List.cons_ne_nil a l))
    have hunion : Ico r0 (rest.getLastD r1) = Ico r0 r1 ∪ Ico r1 (rest.getLastD r1) :=
      (Ico_union_Ico_eq_Ico hr01 hlast_ge).symm
    have hdisj : Disjoint (Ico r0 r1) (Ico r1 (rest.getLastD r1)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
    have hconst : ∀ r ∈ Ico r0 r1, numComp X r = numComp X r0 := by
      intro r hr
      unfold numComp
      have hg : threshGraph X r = threshGraph X r0 := by
        ext i j
        simp only [threshGraph]
        constructor
        · rintro ⟨hne, hle⟩
          refine ⟨hne, ?_⟩
          rcases hmem i j with h0 | hmr
          · exact h0
          · rcases List.mem_cons.mp hmr with rfl | hrest_m
            · linarith [hr.2]
            · linarith [hr.2, hrest_ge _ hrest_m]
        · rintro ⟨hne, hle⟩
          exact ⟨hne, hle.trans hr.1⟩
      rw [hg]
    have hint1 : IntegrableOn (fun r : ℝ => (numComp X r : ℝ)) (Ico r0 r1) volume := by
      have hc : IntegrableOn (fun _r : ℝ => (numComp X r0 : ℝ)) (Ico r0 r1) volume :=
        integrableOn_const measure_Ico_lt_top.ne
      exact hc.congr_fun (fun r hr => by simp [hconst r hr]) measurableSet_Ico
    have hint_all : ∀ a b : ℝ, IntegrableOn (fun r : ℝ => (numComp X r : ℝ)) (Ico a b) volume := by
      intro a b
      have hmeas : Measurable (fun r : ℝ => (numComp X r : ℝ)) := by
        have heq : (fun r : ℝ => (numComp X r : ℝ)) =
            fun r => ∑ i : Fin n, if isLeftmost X r i then (1 : ℝ) else 0 := by
          ext r; rw [numComp_eq_card_leftmost]; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        have hmi : MeasurableSet {r : ℝ | isLeftmost X r i} :=
          (measurable_const.prodMk measurable_id) (measurableSet_isLeftmost i)
        exact Measurable.ite hmi measurable_const measurable_const
      refine Integrable.mono' (g := fun _ => (n : ℝ))
        (integrableOn_const measure_Ico_lt_top.ne) hmeas.aestronglyMeasurable
        (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hle : numComp X r ≤ n := by
        rw [numComp_eq_card_leftmost]
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => isLeftmost X r i)
      exact_mod_cast hle
    have hmem_rest : ∀ i j : Fin n, euclDist (X i) (X j) ≤ r1 ∨ euclDist (X i) (X j) ∈ rest := by
      intro i j
      rcases hmem i j with h0 | hmr
      · exact Or.inl (h0.trans hr01)
      · rcases List.mem_cons.mp hmr with heq | hrest_m
        · exact Or.inl heq.le
        · exact Or.inr hrest_m
    have hpart1 : ∫ r in Ico r0 r1, (numComp X r : ℝ) = (numComp X r0 : ℝ) * (r1 - r0) := by
      rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => (numComp X r0 : ℝ))
          (fun r hr => by simp [hconst r hr]),
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hr01), mul_comm]
    simp only [stepArea, List.getLastD_cons]
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hint1 (hint_all r1 _),
      hpart1, ih r1 (hr0.trans hr01) hrest_ge hrest_pair hmem_rest]

theorem mstLength_le_sum_integral_leftmost {n : ℕ} (hn : 0 < n) (X : Fin n → Point)
    (hX : ∀ i : Fin n, X i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    mstLength n X ≤
      ∑ i : Fin n, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), if isLeftmost X r i then (1 : ℝ) else 0 := by
  classical
  let rawDists : List ℝ := (Finset.univ : Finset (Fin n × Fin n)).toList.map
    (fun p => euclDist (X p.1) (X p.2)) ++ [Real.sqrt 2]
  let dists : List ℝ := rawDists.mergeSort (fun a b => decide (a ≤ b))
  have hmem_iff : ∀ x : ℝ, x ∈ dists ↔ x ∈ rawDists := fun x =>
    (List.mergeSort_perm rawDists (fun a b => decide (a ≤ b))).mem_iff
  have hmem_all : ∀ i j : Fin n, euclDist (X i) (X j) ≤ 0 ∨ euclDist (X i) (X j) ∈ dists := by
    intro i j
    right
    exact (hmem_iff _).mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))
  have hpair : dists.Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (r := (· ≤ ·)) rawDists
  have hall_nonneg : ∀ r ∈ dists, 0 ≤ r := by
    intro r hr
    have hr' := (hmem_iff r).mp hr
    rcases List.mem_append.mp hr' with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
      exact euclDist_nonneg _ _
    · simp only [List.mem_singleton] at h2; subst h2; exact Real.sqrt_nonneg _
  have hall_le : ∀ r ∈ dists, r ≤ Real.sqrt 2 := by
    intro r hr
    have hr' := (hmem_iff r).mp hr
    rcases List.mem_append.mp hr' with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
      exact euclDist_le_sqrt_two (hX p.1) (hX p.2)
    · simp only [List.mem_singleton] at h2; subst h2; exact le_rfl
  have hsqrt_mem : Real.sqrt 2 ∈ dists :=
    (hmem_iff _).mpr (List.mem_append_right _ (List.mem_singleton_self _))
  have hne : dists ≠ [] := List.ne_nil_of_mem hsqrt_mem
  have hlast_eq : dists.getLastD 0 = Real.sqrt 2 := by
    have hld : ∀ (l : List ℝ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons a t => rfl
    rw [hld dists hne]
    apply le_antisymm (hall_le _ (List.getLast_mem hne))
    have hle_last : ∀ (l : List ℝ) (h : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, x ≤ l.getLast h := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hp x hx
        cases t with
        | nil =>
          simp only [List.mem_singleton] at hx; subst hx; simp
        | cons b s =>
          have hcons := List.pairwise_cons.mp hp
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact (hcons.1 b (List.mem_cons_self ..)).trans
              (ih (List.cons_ne_nil b s) hcons.2 b (List.mem_cons_self ..))
          · exact ih (List.cons_ne_nil b s) hcons.2 x hxt
    exact hle_last dists hne hpair _ hsqrt_mem
  have hempty_nd : ∀ e ∈ (∅ : Finset (Sym2 (Fin n))), ¬ e.IsDiag := by simp
  have hempty_acyc : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).IsAcyclic := by
    have : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) = ⊥ := by
      ext a b; simp
    rw [this]; exact SimpleGraph.isAcyclic_bot
  have hempty_sub : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ≤ threshGraph X 0 := by
    intro a b hab; simp at hab
  obtain ⟨E0, _, hE0_nd, hE0_acyc, hE0_sub, hE0_reach, _⟩ :=
    extend_forest (threshGraph X 0) ∅ hempty_acyc hempty_sub hempty_nd
  have hE0_len : treeLength n X E0 = 0 := by
    unfold treeLength
    refine Finset.sum_eq_zero fun e he => ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hne : i ≠ j := Sym2.mk_isDiag_iff.not.mp (hE0_nd _ he)
      have hle : euclDist (X i) (X j) ≤ 0 := (hE0_sub ⟨he, hne⟩).2
      exact le_antisymm hle (euclDist_nonneg _ _)
  obtain ⟨E', hE0_sub', _, hacyc', _, hreach', hlen'⟩ :=
    build_kruskal_aux X 0 dists E0 le_rfl hall_nonneg hpair hE0_nd hE0_acyc hE0_sub hE0_reach
  rw [hlast_eq] at hreach'
  have hconn' : (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun i j => (hreach' i j).mpr ?_⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hij, euclDist_le_sqrt_two (hX i) (hX j)⟩
  have htree' : isSpanningTree n E' := ⟨hconn', hacyc'⟩
  have hcomp_end : numComp X (Real.sqrt 2) = 1 := by
    unfold numComp
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hconn_top : (threshGraph X (Real.sqrt 2)).Connected := by
      refine ⟨fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hij, euclDist_le_sqrt_two (hX i) (hX j)⟩
    refine Fintype.card_eq_one_iff.mpr ⟨(threshGraph X (Real.sqrt 2)).connectedComponentMk ⟨0, hn⟩, ?_⟩
    intro c
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn_top.preconnected x ⟨0, hn⟩)
  have hlen_E' : treeLength n X E' = treeLength n X (E' \ E0) := by
    unfold treeLength at hE0_len ⊢
    have hsplit : E' \ E0 ∪ E0 = E' := Finset.sdiff_union_of_subset hE0_sub'
    have h1 : ∑ e ∈ E', Sym2.lift ⟨fun i j => euclDist (X i) (X j), fun i j => by
        simp [euclDist, sub_eq_add_neg]; congr 1; ring⟩ e =
      ∑ e ∈ E' \ E0, Sym2.lift ⟨fun i j => euclDist (X i) (X j), fun i j => by
        simp [euclDist, sub_eq_add_neg]; congr 1; ring⟩ e +
      ∑ e ∈ E0, Sym2.lift ⟨fun i j => euclDist (X i) (X j), fun i j => by
        simp [euclDist, sub_eq_add_neg]; congr 1; ring⟩ e := by
      conv_lhs => rw [← hsplit]
      exact Finset.sum_union Finset.sdiff_disjoint
    rw [h1, hE0_len, add_zero]
  have hks := kruskalSum_eq_stepArea X 0 dists
  rw [hlast_eq, hcomp_end] at hks
  have hsa := stepArea_eq_integral X 0 dists le_rfl hall_nonneg hpair hmem_all
  rw [hlast_eq] at hsa
  have hIco_eq_Ioc : ∫ r in Ico (0 : ℝ) (Real.sqrt 2), (numComp X r : ℝ) =
      ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (numComp X r : ℝ) := by
    rw [integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hsum_swap : ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (numComp X r : ℝ) =
      ∑ i : Fin n, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), if isLeftmost X r i then (1 : ℝ) else 0 := by
    have heq : (fun r : ℝ => (numComp X r : ℝ)) =
        fun r => ∑ i : Fin n, if isLeftmost X r i then (1 : ℝ) else 0 := by
      ext r; rw [numComp_eq_card_leftmost]; simp
    have hi_int : ∀ i : Fin n,
        IntegrableOn (fun r : ℝ => if isLeftmost X r i then (1 : ℝ) else 0)
          (Ioc (0 : ℝ) (Real.sqrt 2)) volume := by
      intro i
      have hmi : MeasurableSet {r : ℝ | isLeftmost X r i} :=
        (measurable_const.prodMk measurable_id) (measurableSet_isLeftmost i)
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const measure_Ioc_lt_top.ne)
        (Measurable.ite hmi measurable_const measurable_const).aestronglyMeasurable
        (ae_of_all _ fun r => by split_ifs <;> simp)
    rw [heq]
    have hfin : ∀ (S : Finset (Fin n)),
        IntegrableOn (fun r : ℝ => ∑ i ∈ S, if isLeftmost X r i then (1 : ℝ) else 0)
          (Ioc (0 : ℝ) (Real.sqrt 2)) volume ∧
        ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (∑ i ∈ S, if isLeftmost X r i then (1 : ℝ) else 0) =
          ∑ i ∈ S, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), if isLeftmost X r i then (1 : ℝ) else 0 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => exact ⟨integrableOn_zero, by simp⟩
      | cons a s ha ih =>
        refine ⟨?_, ?_⟩
        · have hadd : IntegrableOn
              ((fun r : ℝ => if isLeftmost X r a then (1 : ℝ) else 0) +
               (fun r : ℝ => ∑ i ∈ s, if isLeftmost X r i then (1 : ℝ) else 0))
              (Ioc (0 : ℝ) (Real.sqrt 2)) volume := (hi_int a).add ih.1
          exact hadd.congr_fun (fun r _ => by simp only [Pi.add_apply, Finset.sum_cons]) measurableSet_Ioc
        · simp only [Finset.sum_cons]
          rw [integral_add (hi_int a) ih.1, ih.2]
    exact (hfin Finset.univ).2
  calc mstLength n X
      ≤ treeLength n X E' := mstLength_le_of_spanningTree X htree'
    _ = treeLength n X (E' \ E0) := hlen_E'
    _ ≤ kruskalSum X 0 dists := hlen'
    _ = stepArea X 0 dists - Real.sqrt 2 := by
        rw [hks]; ring
    _ ≤ stepArea X 0 dists := by linarith [Real.sqrt_nonneg 2]
    _ = ∫ r in Ico (0 : ℝ) (Real.sqrt 2), (numComp X r : ℝ) := hsa
    _ = ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (numComp X r : ℝ) := hIco_eq_Ioc
    _ = ∑ i : Fin n, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), if isLeftmost X r i then (1 : ℝ) else 0 := hsum_swap

theorem mstLength_le_const {n : ℕ} (hn : 0 < n) (X : Fin n → Point)
    (hX : ∀ i : Fin n, X i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    mstLength n X ≤ (n : ℝ) * Real.sqrt 2 := by
  have h1 := mstLength_le_sum_integral_leftmost hn X hX
  have h2 : ∑ i : Fin n, ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0) ≤
      ∑ _i : Fin n, Real.sqrt 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hmi : MeasurableSet {r : ℝ | isLeftmost X r i} :=
      (measurable_const.prodMk measurable_id) (measurableSet_isLeftmost i)
    have hi1 : IntegrableOn (fun r : ℝ => if isLeftmost X r i then (1 : ℝ) else 0)
        (Ioc (0 : ℝ) (Real.sqrt 2)) volume :=
      Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const measure_Ioc_lt_top.ne)
        (Measurable.ite hmi measurable_const measurable_const).aestronglyMeasurable
        (ae_of_all _ fun r => by split_ifs <;> simp)
    calc ∫ r in Ioc (0 : ℝ) (Real.sqrt 2), (if isLeftmost X r i then (1 : ℝ) else 0)
        ≤ ∫ _r in Ioc (0 : ℝ) (Real.sqrt 2), (1 : ℝ) :=
          setIntegral_mono_on hi1 (integrableOn_const measure_Ioc_lt_top.ne)
            measurableSet_Ioc (fun r _ => by split_ifs <;> norm_num)
      _ = Real.sqrt 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
            sub_zero, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact h1.trans (by simpa [Finset.sum_const, nsmul_eq_mul] using h2)

end Emst109.Kruskal
