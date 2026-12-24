module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Retire

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Mem Micro Code Split)
open FingerTree24Mut (Step)
open DisjointCore DisjointCoreBack SymbolicCreate

/-- Start at the first cut in the interval, or at its successor if the
interval is empty. A nil entry uses the lane-tail finger in register 5. -/
def findPre : Micro := .ifEq 4 8 (.copy 5 3) (.read 4 7 3)

structure Boundary (c : Mem) (f : Heap) (e : Slab.Hook) (cs : List Cut) : Prop where
  cursor : c.reg 4 = cutStart cs e.post
  back : cs = [] → ∀ i, e.post = some i → ∃ row, f.lookup i = some row ∧ row 7 = optPtr e.pre
  tail : cs = [] → e.post = none → c.reg 5 = optPtr e.pre

theorem findPre_runs {s c : Mem} {f b : Heap} {e : Slab.Hook} {cs : List Cut}
    (a : Boundary c f e cs) (part : Split s.heap b f)
    (slice : CutSlice b e.post e.pre cs) (reg : s.reg = c.reg) (nil : c.reg 8 = .nil) :
    (findPre.toRoutine 8).Runs s (s.put 3 (optPtr e.pre)) 2 s.size := by
  have ev : findPre.exec s = some (s.put 3 (optPtr e.pre)) := by
    cases cs with
    | nil =>
      have cur : s.reg 4 = optPtr e.post := (congrFun reg 4).trans a.cursor
      cases post : e.post with
      | none =>
        have p : s.reg 5 = optPtr e.pre := (congrFun reg 5).trans (a.tail rfl post)
        simp [findPre,Step.exec,cur,post,optPtr,reg,nil,p]
      | some i =>
        obtain ⟨row,lk,back⟩ := a.back rfl i post
        have rd : s.heap.lookup i = some row := part.eq ▸ TieBookWrapper.rightRead part.sep lk
        simp [findPre,Step.exec,cur,post,optPtr,reg,nil,rd,back]
    | cons d ds =>
      have cur : s.reg 4 = .ptr d.addr := (congrFun reg 4).trans a.cursor
      have lk := part.read slice.1
      simp [findPre,Step.exec,cur,reg,nil,lk,cutRow]
  exact (Step.sound _ _ ev).1

def collectCuts (j : Fin 10) : Code := .seq 8 (findPre.toRoutine 8) (isolateCuts j)

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
