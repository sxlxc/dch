module

public import DCH.Unified.Merger.MergerReplace.Full
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Splice

def locate : Step 16 10 := .seqList [.clear 8,.read 0 6 11,
  .ifEq 11 8 (.seqList [.read 9 0 10,.read 10 0 10,.read 10 0 10]) (.copy 11 10)]

def fromLocator (side : Bool) : CertRefine.Program := .seq 8 (locate.toRoutine 8)
  (ifEq 11 8 (routine side (Seed.field side)) (routine side 1))

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {dir phi : ℕ} {side : Bool}
    {h f : Rows 10} {s : Mem} {p : Point} {L : List Point} {ads : List ℕ}

theorem locate_runs (rep : MergerRep d dir I loc phi h)
    (exposed : p ∈ I.visible) (unique : p ∉ I.side (!side))
    (heap : s.heap = h ∪ f) (root : s.reg 9 = .ptr dir)
    (cur : s.reg 0 = .ptr (loc.locate p)) :
    ∃ u, ∃ c : Cut, (locate.toRoutine 8).Runs s u 10 s.size ∧
      c.victim = loc.locate p ∧ Cut.Stored c h ∧ u.heap = s.heap ∧
      u.reg 0 = .ptr c.victim ∧ u.reg 1 = s.reg 1 ∧ u.reg 9 = .ptr dir ∧
      u.reg 10 = .ptr c.parent ∧
      ((u.reg 11 = u.reg 8 ∧ c.field = Seed.field side) ∨ (u.reg 11 ≠ u.reg 8 ∧ c.field = 1)) := by
  obtain ⟨x,y,band,index,a,b,l,m,core,v,rd,hd,edges⟩ := rep.wired
  obtain ⟨tag,k,c,e,stored,how⟩ := edges _ exposed
  have same : tag = side := by
    by_contra ne
    exact unique ((show tag = !side by cases tag <;> cases side <;> first | rfl | exact (ne rfl).elim) ▸ k)
  subst tag
  have sub : Seed.Contains h s.heap := by
    intro i w lk
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have here := cur.trans (congrArg Word.ptr e.symm)
  rcases how with ⟨nil,first,field⟩ | ⟨prev,field⟩
  · let t := ((((s.put 8 .nil).put 11 .nil).put 10 (.ptr index)).put 10 (.ptr band)).put
      10 (.ptr core)
    have ev : locate.exec s = some t := by
      simp +decide [locate,Step.seqList,Step.exec,Store.put,t,root,here,sub _ _ stored.victim,
        nil,sub _ _ a,b,sub _ _ l,m,sub _ _ rd,hd]
    refine ⟨t,c,(Step.sound _ _ ev).1,e,stored,rfl,?_,?_,?_,?_,.inl ⟨?_,field⟩⟩ <;>
      simp +decide [t,Store.put,here,root,first]
  let t := ((s.put 8 .nil).put 11 (.ptr c.parent)).put 10 (.ptr c.parent)
  have ev : locate.exec s = some t := by
    simp +decide [locate,Step.seqList,Step.exec,Store.put,t,here,sub _ _ stored.victim,prev]
  refine ⟨t,c,(Step.sound _ _ ev).1,e,stored,rfl,?_,?_,?_,?_,.inr ⟨?_,field⟩⟩ <;>
    simp +decide [t,Store.put,here,root]

/-- For an occurrence exclusive to the edited side, the only input
pointers needed for the splice are the public locator, packet and root. -/
theorem fromLocator_runs {d' : Directory} (rep : MergerRep d dir I loc phi h)
    (edit : LegalReplace I side p L) (unique : p ∉ I.side (!side))
    (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset)) (root : s.reg 9 = .ptr dir)
    (cur : s.reg 0 = .ptr (loc.locate p)) (pkt : Packet10 d' f (s.reg 1) L ads) :
    ∃ t, ∃ c : Cut, ∃ g xs, (fromLocator side).Runs s t (46*L.length+43) (s.size+2*L.length) ∧
      t.reg 9 = .ptr dir ∧ c.victim = loc.locate p ∧ Cut.Stored c h ∧
      Result d' side L c h f g xs t := by
  obtain ⟨u,c,go,e,data,hu,ptr,pack,dir',prev,which⟩ :=
    locate_runs rep edit.exposed unique heap root cur
  obtain ⟨t,g,xs,run,top,res⟩ := routine_runs side data (hu.trans heap) dis stored
    (fun _ m => Finset.mem_union_right _ (List.mem_toFinset.mpr m)) (pack.symm ▸ pkt) ptr prev
  have sz := go.output_size
  refine ⟨t,c,g,xs,?_,top.trans dir',e,data,res⟩
  rcases which with ⟨a,b⟩|⟨a,b⟩
  · rw [b] at run
    exact (Routine.seq_runs 8 go (ifEq_true a run)).mono (by omega) (by omega)
  rw [b] at run
  exact (Routine.seq_runs 8 go (ifEq_false a run)).mono (by omega) (by omega)

end Splice

end DCH.Unified.Merger.MergerReplace
