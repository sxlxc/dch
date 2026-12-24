module

public import DCH.Unified.Merger.PhysMergerImpl.Sources
public import DCH.Unified.Merger.MergerReplaceCycle.Membership
import all DCH.Unified.Merger.MergerReplaceCycle.Membership
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Source
open MergerReplace.Splice
open MergerReplaceCycle.Shared

open MergerReplaceCycle
variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {s : State} {h f : Rows 10}

private theorem route (rep : Resident d dir I loc phi h) (side : Bool) :
    ∃ root r xs, Shared.Route h dir root ∧ h.lookup root = some r ∧
      r (Seed.field side) = head xs ∧ Copy.Source h (.report 1) xs ∧
      Based d xs ∧ xs.map Cell.point = I.side side := by
  obtain ⟨root,A,B,_,_,_,path,load,chg,_,_,_,_,more,headRow⟩ := Source.coreView rep
  obtain ⟨a,b,rfl,sep,ca,cb⟩ := load.parts
  cases side
  · exact ⟨root,_,A,path,headRow,by simp [Seed.field,directoryRow],
      MergerReplaceCycle.Membership.links (ca.source (fun _ m => Finmap.lookup_union_right
        (fun k => sep _ k (Finmap.mem_keys.mp m)))) chg more,ca.based,ca.points⟩
  exact ⟨root,_,B,path,headRow,by simp [Seed.field,directoryRow],
    MergerReplaceCycle.Membership.links (cb.source (fun _ m => Finmap.lookup_union_left (Finmap.mem_keys.mp m)))
      chg more,cb.based,cb.points⟩

theorem membership_runs (side : Bool) (rep : Resident d dir I loc phi h)
    (exposed : p ∈ I.visible) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p)) :
    ∃ t, (Membership.routine side).Runs s t (8*(I.side side).length+15) s.size ∧
      t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      (t.reg 4 = t.reg 8 ↔ p ∉ I.side side) := by
  obtain ⟨root,r,xs,⟨i,j,x,y,z,a,b,c,e,l,m⟩,rd,link,src,based,pts⟩ := route rep side
  obtain ⟨v,lk,base⟩ := rep.locator_base p exposed
  have inc : Seed.Contains h s.heap := fun _ _ q => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some q),q]
  let u := ((((((s.put 2 (.ptr (d.base p))).put 3 (.ptr i)).put 3 (.ptr j)).put 3
    (.ptr root)).put 5 (head xs)).put 8 .nil).put 4 .nil
  have ev : (Membership.beginScan side).exec s = some u := by
    simp +decide [Membership.beginScan,Step.seqList,Step.exec,Store.put,top,cur,inc _ _ a,b,inc _ _ c,e,
      inc _ _ l,m,inc _ _ rd,link,inc _ _ lk,base,u]
  have go : ((Membership.beginScan side).toRoutine 8).Runs s u 13 s.size := (Step.sound _ _ ev).1
  have full : Copy.Source u.heap (.report 1) xs := by
    apply reportSource_mono src
    intro q mq
    obtain ⟨_,read,_⟩ := MergerBands.Update.read_report src q mq
    exact (inc _ _ read).trans read.symm
  obtain ⟨t,run,ht,w,k,root',eq⟩ := MergerReplaceCycle.Membership.loop_runs (key:=d.base p) full
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put]) (by simp [u,Store.put])
  have len : xs.length = (I.side side).length := by simpa using congrArg List.length pts
  refine ⟨t,(Routine.seq_runs 8 go run).mono (by omega) (by have := go.output_size;omega),
    ht,w.trans (by simp +decide [u,Store.put]),k.trans (by simp +decide [u,Store.put]),
    root'.trans (by simp +decide [u,Store.put]),?_⟩
  rw [eq,← pts]
  apply not_congr
  simp only [List.mem_map]
  constructor
  · rintro ⟨q,mq,hit⟩
    exact ⟨q,mq,rep.base_disjoint.2 (Tie.side_in (d:=side) (pts ▸ List.mem_map_of_mem mq))
      (Tie.visible_point exposed) ((based q mq).symm.trans hit)⟩
  rintro ⟨q,mq,rfl⟩
  exact ⟨q,mq,based q mq⟩


end Source

end DCH.Unified.Merger.PhysMergerImpl
