module
public import DCH.Unified.Merger.DisjointCoreCreate.CutGraph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Name Returned values)
open Filter

def buildMarked : Routine R_core 10 := .seq (Bands.pin 8) buildCutGraph Mark.both
def markedRate := cutGraphRate+356

private theorem mark_limits (n l m v size : ℕ) (len : l ≤ 8*v) (pos : 1 ≤ v)
    (sz : size ≤ n*v+m) :
    n*v+1+(42*l+19) ≤ (n+356)*v ∧ max (n*v+m) size ≤ (n+356)*v+m := by
  rw [Nat.add_mul];omega

theorem buildMarked_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t x u h, buildMarked.Runs s t (markedRate*volume I) (markedRate*volume I+f.keys.card) ∧
      MarkedState d I f t x u h := by
  obtain ⟨q,x,u,h,go,g⟩ := buildCutGraph_runs d I s f a b legal heap ds left right
  obtain ⟨_,m,p,_⟩ := g.layout
  obtain ⟨t,y,k,run,rep⟩ := Mark.build m p ds
  have l := congrArg List.length (m.sources false)
  have r := congrArg List.length (m.sources true)
  simp [source,wrap] at l r
  have len : x.all.length ≤ 8*volume I := by rw [Data.all,List.length_append,volume];omega
  have pos : 1 ≤ volume I := by unfold volume;omega
  have sz := go.output_size
  have bound := mark_limits cutGraphRate _ _ _ _ len pos sz
  exact ⟨_,_,_,_,(Routine.seq_runs _ go run).mono bound.1 bound.2,rep⟩

variable {d : Directory} {I : Inputs} {f h : Heap} {s : Bank} {x : Data} {u : Name}

theorem MarkedState.publish (m : MarkedState d I f s x u h) (dir : DirStored10 d f I.points) :
    ∃ t r g, finishCoreRoutine.Runs s t (32*I.visible.length+43) (s.size+1+I.visible.length) ∧
      (small t).reg 9 = .ptr r ∧ Mounted d I x u r g ∧
      Returned (values d I ∅ u) t.heap g f ((small t).reg 0) I.visible := by
  obtain ⟨z,r,g,go,split,cur,rep⟩ := Mounted.mount_runs (s:=small s)
    m.part m.body m.heads m.names m.order m.bases dir
  obtain ⟨t,run,ptr,out⟩ := Mounted.publish_runs rep split.eq split.sep cur
  have sz : z.size ≤ s.size+1 := go.output_size
  have total : publishCore.Runs (small s) t (32*I.visible.length+43)
      (s.size+1+I.visible.length) :=
    (Routine.seq_runs 8 go run).mono (by omega) (by have : (small s).size = s.size := rfl;omega)
  obtain ⟨w,call,e⟩ := inCore_runs total
  subst t
  exact ⟨_,_,_,call,ptr,rep,out⟩

theorem MarkedState.owners (m : MarkedState d I f s x u h) :
    ∀ᶠ p in levels, ∀ b, CutFacts x (painted p I ∅) p b ∧
      ∀ v ∈ x.lane b, ∀ c ∈ x.cuts b, v.shortcut = some c.addr ↔
        ∃ k, c.symbolic.evalOption p = some k ∧ k.height (v.eval p).1 < (v.eval p).2 := by
  filter_upwards [m.projection,initialCutFacts m.legal m.cuts] with p pr facts
  exact fun b => ⟨facts b,fun v mv c mc =>
    (m.marks b v mv c mc).1.trans (Cuts.below pr (m.marks b) (facts b) v mv c mc)⟩

end DCH.Unified.Merger.DisjointCoreCreate
