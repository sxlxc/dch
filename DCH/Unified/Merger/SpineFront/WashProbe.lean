module
public import DCH.Unified.Merger.SpineFront.CurrentIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Sweep
open ArchivePath Crossing
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}

def chosen (b : BoundRec) (hit : Bool) : Option Loc :=
  if hit then b.line.bind fun l => if l.route = none then l.hitA else none else some b.vertex

def onLine : Step 124 10 :=
  .seq (.read 2 2 2) (.ifEq 2 0 .skip (.seq (.read 2 4 1) (.ifEq 1 0 (.read 2 2 2) (.clear 2))))

def probe (q : Port) (high hit : Bool) : Step 124 10 :=
  .ifEq q 0 (.clear 2) (.seq (.read q (Scrubbing.field high) 2)
    (if hit then onLine else .read 2 1 2))

def Entry (x : Data) (h : Heap) (z : SiteData) :=
  ∀ high, (z.endAt high).stored x h ∧ ∃ r, h.lookup z.addr = some r ∧
    r (Scrubbing.field high) = .ptr (z.endAt high).addr

def fetched (v : Option Loc) := optPtr (v.map Loc.cache)

theorem line_exec {b : BoundRec} (bd : b.stored x s.heap) (nil : s.reg 0 = .nil)
    (cur : s.reg 2 = .ptr b.addr) :
    ∃ t, onLine.exec s = some t ∧ t.heap = s.heap ∧ safeRegs s t ∧
      t.reg 2 = fetched (chosen b true) ∧ ∀ v ∈ chosen b true, v ∈ x.all := by
  have lk := bd.2.1
  cases e : b.line with
  | none =>
    refine ⟨s.put 2 .nil,?_,rfl,fun _ _ n => Function.update_of_ne n ..,?_,?_⟩ <;>
      simp +decide [onLine,Step.exec,cur,nil,lk,boundRow,e,Store.put,fetched,chosen,optPtr]
  | some l =>
    obtain ⟨_,_,rd,src,_⟩ := bd.2.2 _ e
    let y := (s.put 2 (.ptr l.addr)).put 1 (optPtr l.route)
    rcases src with ⟨off,mem⟩|⟨c,_,route,_⟩
    · refine ⟨y.put 2 (optPtr (l.hitA.map Loc.cache)),?_,rfl,?_,?_,?_⟩
      · simp +decide [onLine,Step.exec,cur,nil,lk,boundRow,e,Store.put,y,rd,lineRow,off,optPtr]
      · exact fun i a b => by simp [y,Store.put,a,b]
      · simp [y,chosen,e,off,Store.put,fetched]
      simpa [chosen,e,off] using mem
    refine ⟨y.put 2 .nil,?_,rfl,?_,?_,?_⟩
    · simp +decide [onLine,Step.exec,cur,nil,lk,boundRow,e,Store.put,y,rd,lineRow,route,optPtr]
    · exact fun i a b => by simp [y,Store.put,a,b]
    · simp [y,chosen,e,route,Store.put,fetched,optPtr]
    simp [chosen,e,route]

theorem probe_exec (nil : s.reg 0 = .nil) (start : s.reg q = .ptr z.addr)
    (input : Entry x s.heap z) (high hit : Bool) :
    ∃ t, (probe q high hit).exec s = some t ∧ t.heap = s.heap ∧ safeRegs s t ∧
      t.reg 2 = fetched (chosen (z.endAt high) hit) ∧ ∀ v ∈ chosen (z.endAt high) hit, v ∈ x.all := by
  obtain ⟨bd,_,read,first⟩ := input high
  let u := s.put 2 (.ptr (z.endAt high).addr)
  have keep : safeRegs s u := fun _ _ ne => Function.update_of_ne ne ..
  simp [probe,Step.exec,start,nil,read,first]
  cases hit
  · refine ⟨u.put 2 (.ptr (z.endAt high).vertex.cache),?_,rfl,?_,rfl,?_⟩
    · simp +decide [Step.exec,Store.put,bd.2.1,boundRow,u]
    · exact fun i a b => by simp [u,Store.put,b]
    simpa [chosen] using bd.1
  obtain ⟨t,ev,eq,same,rest⟩ := line_exec (s:=u) bd nil rfl
  exact ⟨_,ev,eq,keep.trans same,rest⟩

end Sweep

end DCH.Unified.Merger.SpineFront
