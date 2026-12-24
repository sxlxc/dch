module

public import DCH.Hull.ChartSlotOpen
import Mathlib.Tactic

/-! Charge the two merger creations to the same primary join clock.
The old threaded indexes pay for both inputs. The fresh output is
counted by its actual load and has exactly the reported length. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame Kinetic
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {H : Rows 9} {d : JoinDelete.Physical.Directory} {S : Finset Point} {w : Word}

theorem thread_space {s : Threaded.Index} (ok : Threaded.Rep s S) :
    (UpperChain S).length ≤ Threaded.space s := by
  have sub : ((ChainTree.sequence s.tree).map Threaded.Tag.name).toFinset ⊆ Finset.range s.next := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (ok.bound t ht)
  have size := Finset.card_le_card sub
  rw [Finset.card_range,List.toFinset_card_of_nodup ok.distinct,List.length_map,ok.length] at size
  unfold Threaded.space;omega

theorem Root.length (q : Root d H S w) : q.cells.length=(UpperChain S).length := by
  simpa using congrArg List.length q.hull.points

def Present (b : BlockState.Store rep) := ∃c,c∈b.block

theorem present_leaf (hs : Merger.Spec ops rep φ C) (p : Point) :
    Present ((BlockState.primary hs).singleton p).ret := ⟨BlockState.singleton rep p,rfl⟩

theorem present_join (hs : Merger.Spec ops rep φ C) {a b : BlockState.Store rep}
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines) :
    let z := (BlockState.primary hs).join a b
    Present z.ret ∧ (UpperChain a.lines).length+(UpperChain b.lines).length+
      (UpperChain (a.lines∪b.lines)).length+3 ≤ z.time := by
  obtain ⟨c,hc⟩ := left
  obtain ⟨d,hd⟩ := right
  have l : a.lines = c.lines := by simp [BlockState.Store.lines,show a.block=some c from hc]
  have r : b.lines = d.lines := by simp [BlockState.Store.lines,show b.block=some d from hd]
  obtain ⟨f,hf,ran⟩ := (BlockState.joinCall hs a b).property.evaluated c hc d hd (l ▸ r ▸ dis)
  obtain ⟨t,e,_,_,built,_,ticks⟩ := ran.eval
  have output : f.lines = a.lines∪b.lines := by
    have set_ := (BlockState.joinCall hs a b).property.set_eq dis
    have eq : (BlockState.joinCall hs a b).val.ret.block=some f := hf
    exact (show (BlockState.joinCall hs a b).val.ret.lines=f.lines by
      simp [BlockState.Store.lines,eq]).symm.trans set_
  have idx := f.indexed
  rw [built] at idx
  have report : ChainTree.reported ops e=UpperChain (a.lines∪b.lines) := by
    rw [←output];exact BlockState.published_eq idx
  refine ⟨⟨f,hf⟩,?_⟩
  change _ ≤ (BlockState.joinCall hs a b).val.time
  rw [ticks,←report,l,r]
  have ca : (UpperChain c.lines).length ≤ Threaded.space c.threads := thread_space c.threaded
  have cb : (UpperChain d.lines).length ≤ Threaded.space d.threads := thread_space d.threaded
  simp only [Threaded.load]
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
