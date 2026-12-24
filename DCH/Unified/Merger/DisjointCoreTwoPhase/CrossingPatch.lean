module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open PerturbCmp
namespace Crossing

variable {c : Contact} {back : Bool} {z : SiteData} {s : State} {f : Heap} {p q l r w : Word}

theorem patch_runs (pos : (low s).reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (cursor : saved s (Emit.source 2) = .ptr c.query.sep)
    (data : RowsAt s.heap (boundary z back) c back) :
    ∃ t, ((patch back).toRoutine (port 27)).Runs s t 33 s.size ∧ saved t = saved s ∧
      t.heap = replace s.heap (boundary z back) c := by
  let d := boundary z back
  obtain ⟨_,line,⟨stop,b⟩,edge,⟨row,lk,v,a,h⟩,cache,ne⟩ := data
  have ptr : siteRow z p q l r w (if back then 3 else 2) = .ptr d.addr := by cases back <;> rfl
  have link : boundRow d stop 2 = .ptr c.old.addr := by
    change DCH.Unified.JoinDelete.optPtr ((boundary z back).line.map Line.addr) = _
    rw [line];rfl
  have addr : cached c.source 6 = .ptr c.source.addr := rfl
  have lr : Function.update (Function.update (Function.update (Function.update (Function.update
      (lineRow c.old) 0 (.ptr c.a.cache)) 1 (.ptr c.b.cache)) 2 .nil) 3 .nil) 4 .nil =
      lineRow c.line := by funext i;fin_cases i <;> rfl
  have br : Function.update (Function.update (Function.update (Function.update
      (boundRow d stop) 0 (.scalar 0)) 1 (.ptr c.source.cache)) 3 .nil) 4 (.ptr c.source.addr) =
      boundRow (c.bound d) := by
    funext i;fin_cases i <;> first | rfl | exact link
  let u := (((s.put (port 1) (.ptr d.addr)).put (port 2) (.ptr c.old.addr)).put
    (port 3) (.ptr c.source.cache)).put (port 4) (.ptr c.source.addr)
  let t : State := ⟨((((u.put (port 5) (.ptr c.a.cache)).put (port 6) (.ptr c.b.cache)).put
    (port 7) .nil).put (port 8) (.scalar 0)).reg,replace s.heap d c⟩
  change s.reg (port 0) = _ at pos
  change s.reg (slot _) = _ at cursor
  change s.heap.lookup d.addr = some (boundRow d stop) at b
  change d.addr ≠ _ at ne
  have ev : (patch back).exec s = some t := by
    simp +decide [patch,Step.seqList,Step.exec,Store.put,pos,head,ptr,b,link,cursor,lk,
      v,cache,addr,a,h,edge,lr,Finmap.lookup_insert_of_ne _ ne,br,t,u,replace]
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl⟩
  funext i
  change t.reg (slot i) = s.reg (slot i)
  simp [t,u,Store.put,apart]

def Outside (i : ℕ) (z : SiteData) (back : Bool) (c : Contact) :=
  i ≠ z.addr ∧ i ≠ (boundary z back).addr ∧ i ≠ c.old.addr

theorem apply_rows {d : BoundRec} {g : Heap} (sp : Split s.heap g f)
    (data : RowsAt f d c back) :
    Split (replace s.heap d c) g (replace f d c) ∧
      (replace s.heap d c).lookup d.addr = some (boundRow (c.bound d)) ∧
      (replace s.heap d c).lookup c.old.addr = some (lineRow c.line) := by
  have off {i r} (lk : f.lookup i = some r) : i ∉ g :=
    fun m => sp.sep _ m (Finmap.mem_of_lookup_eq_some lk)
  obtain ⟨_,b⟩ := data.bound
  exact ⟨swapSplit (((swapSplit sp).insert (off data.edge) _).insert (off b) _),
    Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ data.diff.symm).trans (Finmap.lookup_insert _)⟩

end Crossing

end DCH.Unified.Merger.DisjointCoreTwoPhase
