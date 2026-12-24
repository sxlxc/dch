module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactOriginal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {east pick : Bool} {τ : Params}

open DisjointCoreTwoPhase.Crossing

structure PatchRows (h : Heap) (d : BoundRec) (c : Crossing.Contact) (back : Bool) : Prop where
  line : d.line = some c.old
  bound : ∃ stop, h.lookup d.addr = some (Refine.invertRow d stop)
  edge : ∃ raw, h.lookup c.old.addr = some raw ∧ ∀ i : Fin 10, 5 ≤ i.val → raw i = .nil
  sep : ∃ row, h.lookup c.query.sep = some row ∧
    row (if back then 1 else 2) = .ptr c.source.cache ∧
    row 3 = .ptr c.a.cache ∧ row 4 = .ptr c.b.cache
  cache : ∃ row, h.lookup c.source.cache = some row ∧ row 6 = .ptr c.source.addr
  diff : d.addr ≠ c.old.addr

variable {c : Crossing.Contact} {back : Bool} {z : SiteData} {p q l r w : Word}

theorem patch_runs (pos : (low s).reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (cursor : saved s (Emit.source 2) = .ptr c.query.sep)
    (data : PatchRows s.heap (boundary z back) c back) :
    ∃ t, ((patch back).toRoutine (port 27)).Runs s t 33 s.size ∧ saved t = saved s ∧
      t.heap = replace s.heap (boundary z back) c := by
  let d := boundary z back
  obtain ⟨line,⟨stop,b⟩,⟨raw,edge,tail⟩,⟨row,lk,v,a,h⟩,⟨_,cache,addr⟩,ne⟩ := data
  have ptr : siteRow z p q l r w (if back then 3 else 2) = .ptr d.addr := by cases back <;> rfl
  have link : Refine.invertRow d stop 2 = .ptr c.old.addr := by
    change DCH.Unified.JoinDelete.optPtr ((boundary z back).line.map Line.addr) = _
    rw [line];rfl
  have lr : Function.update (Function.update (Function.update (Function.update (Function.update
      raw 0 (.ptr c.a.cache)) 1 (.ptr c.b.cache)) 2 .nil) 3 .nil) 4 .nil =
      lineRow c.line := by
    funext i;fin_cases i <;> first | rfl | exact tail _ (by decide)
  have br : Function.update (Function.update (Function.update (Function.update
      (Refine.invertRow d stop) 0 (.scalar 0)) 1 (.ptr c.source.cache)) 3 .nil) 4 (.ptr c.source.addr) =
      boundRow (c.bound d) := by
    funext i;fin_cases i <;> first | rfl | exact link
  let u := (((s.put (port 1) (.ptr d.addr)).put (port 2) (.ptr c.old.addr)).put
    (port 3) (.ptr c.source.cache)).put (port 4) (.ptr c.source.addr)
  let t : State := ⟨((((u.put (port 5) (.ptr c.a.cache)).put (port 6) (.ptr c.b.cache)).put
    (port 7) .nil).put (port 8) (.scalar 0)).reg,replace s.heap d c⟩
  change s.reg (port 0) = _ at pos
  change s.reg (slot _) = _ at cursor
  change s.heap.lookup d.addr = some (Refine.invertRow d stop) at b
  change d.addr ≠ _ at ne
  have ev : (patch back).exec s = some t := by
    simp +decide [patch,Step.seqList,Step.exec,Store.put,pos,head,ptr,b,link,cursor,lk,
      v,cache,addr,a,h,edge,lr,Finmap.lookup_insert_of_ne _ ne,br,t,u,replace]
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl⟩
  funext i
  change t.reg (slot i) = s.reg (slot i)
  simp [t,u,Store.put,apart]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
