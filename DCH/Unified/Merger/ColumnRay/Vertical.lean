module
public import DCH.Unified.Merger.ColumnRay.RoofRead
public import DCH.Merger.InitializeSites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp SymbolicApply Overlay
def peekVerticalRoutine : Program := embed (.seq 23 probe roofTest)
def verticalCost (v : Window) := probeCost v + 1 + (17 + aboveCode.cost)

variable {τ : Params} {v : Window} {a b w : Loc} {U : Finset Point}
  {s : StoreCol} {phi : ℕ} {o f : Rows}

theorem heightSign {l r p : Point} (lt : l.1 < r.1) :
    orientReal l r p = (r.1-l.1)*(p.2-edgeHeight l r p.1) := by
  unfold orientReal edgeHeight edgeSlope
  field_simp [(sub_pos.mpr lt).ne']
  ring

theorem aboveBit_spec (lt : (a.eval τ).1 < (b.eval τ).1)
    (sign : Perturb.HasSign (decidePred polyOrient ![a.point,b.point,w.point])
      (orientReal (a.eval τ) (b.eval τ) (w.eval τ))) :
    aboveBit a b w = true ↔ edgeHeight (a.eval τ) (b.eval τ) (w.eval τ).1 ≤ (w.eval τ).2 := by
  rw [heightSign lt] at sign
  have pos := sub_pos.mpr lt
  unfold aboveBit
  cases e : decidePred polyOrient ![a.point,b.point,w.point] <;> rw [e] at sign <;>
    simp [Perturb.HasSign,Shadow.accepts] at sign ⊢
  · exact sub_neg.mp (neg_of_mul_neg_right sign pos.le)
  · exact (sub_eq_zero.mp (sign.resolve_left pos.ne')).ge
  exact (sub_pos.mp (pos_of_mul_pos_right sign pos.le)).le

/-- Read-only query. The tree and both fingers survive in ports 25, 29, 30.
Port 14 holds the inversion flag for a non-contact query. -/
theorem peekVerticalRoutine_runs (input : Input (low s) v w phi o f) (h : Brackets τ v w)
    (cover : Cover f v a b) (ta : TaggedPointRow f a.cache a.point)
    (tb : TaggedPointRow f b.cache b.point)
    (edge : (⟨a.eval τ,b.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    (lt : (a.eval τ).1 < (b.eval τ).1)
    (span : (w.eval τ).1 ∈ Set.Icc (a.eval τ).1 (b.eval τ).1)
    (sign : Perturb.HasSign (decidePred polyOrient ![a.point,b.point,w.point])
      (orientReal (a.eval τ) (b.eval τ) (w.eval τ)))
    (ne : (w.eval τ).2 ≠ roof (UpperChain U) (w.eval τ).1) :
    ∃ t, peekVerticalRoutine.Runs s t (verticalCost v) s.size ∧ t.heap = s.heap ∧
      ColumnTree ((low t).reg 25) ((low t).reg 29) ((low t).reg 30) v.all phi o ∧
      ((low t).reg 14 = .nil ↔ (w.eval τ).2 < roof (UpperChain U) (w.eval τ).1) ∧
      ((low t).reg 14 = .scalar 1 ↔ roof (UpperChain U) (w.eval τ).1 < (w.eval τ).2) ∧
      ∀ arr : ColumnArray (UpperChain U), arr.Valid (w.eval τ).1 →
        (arr.vertical (w.eval τ).1).2 = roof (UpperChain U) (w.eval τ).1 := by
  obtain ⟨u,d,p,go,hu,lay,m,pos⟩ := probe_runs input h
  obtain ⟨y,run,hy,bit,tree⟩ := roofTest_runs pos lay m (hu.trans input.heap)
    input.dis cover ta tb input.cache
  obtain ⟨t,call,out,_⟩ := embed_runs (s:=s) (Routine.seq_runs 23 go run)
  have sort := upperChain_increasing U
  have g : Overlay.Graph (edges (UpperChain U))
      ((w.eval τ).1,edgeHeight (a.eval τ) (b.eval τ) (w.eval τ).1) := ⟨_,edge,span,rfl⟩
  obtain ⟨sp,height⟩ := (graph_roof sort _).mp g
  have spec := aboveBit_spec lt sign
  dsimp only at height sp
  rw [height] at spec
  refine ⟨_,call.mono le_rfl (max_le le_rfl go.output_size),
    (congrArg Store.heap out).trans (hy.trans hu),?_⟩
  rw [out,bit]
  have strict := ne.lt_or_gt
  refine ⟨tree,?_,?_,?_⟩
  · cases e : aboveBit a b w <;> simp [Shadow.bit,e] at spec ⊢ <;> grind
  · cases e : aboveBit a b w <;> simp [Shadow.bit,e] at spec ⊢ <;> grind
  intro arr valid
  simpa only [arr.vertical_x] using ((graph_roof sort _).mp (arr.vertical_on sort valid sp)).2

end DCH.Unified.Merger.ColumnRay
