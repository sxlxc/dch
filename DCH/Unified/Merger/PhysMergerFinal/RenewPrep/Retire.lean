module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.CutSlice

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open DisjointCore DisjointCoreBack SymbolicCreate DisjointCoreCreate

def retireStep : Micro := .seq (.copy 0 1) (.read 0 2 0)
def retireWalk : Code := repeatWhileNeq 0 10 8 (retireStep.toRoutine 8)

theorem retireWalk_runs {s : Mem} {b : Heap} {cs : List Cut} {pre post lastSeen : Option ℕ}
    (inc : HeapSub b s.heap) (slice : CutSlice b post pre cs)
    (cur : s.reg 0 = cutStart cs post) (stop : s.reg 10 = optPtr post)
    (prev : s.reg 1 = optPtr lastSeen) :
    ∃ t, retireWalk.Runs s t (5*cs.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 1 = optPtr (cutLast cs lastSeen) ∧ t.reg 0 = optPtr post ∧
      ∀ i : Fin 16, i ≠ 0 → i ≠ 1 → t.reg i = s.reg i := by
  induction cs generalizing s pre lastSeen with
  | nil => exact ⟨s,whileNeq_done (cur.trans stop.symm),rfl,prev,cur,fun _ _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨lk,off,tail⟩ := slice
    change s.reg 0 = .ptr c.addr at cur
    let u := (s.put 1 (.ptr c.addr)).put 0 (cutStart cs post)
    have ev : retireStep.exec s = some u := by
      simp [retireStep,Step.exec,cur,inc _ _ lk,cutRow,u,Store.put]
    have go : (retireStep.toRoutine 8).Runs s u 3 s.size := (Step.sound _ _ ev).1
    have keep (i : Fin 16) (a : i ≠ 0) (b : i ≠ 1) : u.reg i = s.reg i := by
      simp [u,Store.put,a,b]
    obtain ⟨t,run,hp,back,last,fixed⟩ := ih (s:=u) (lastSeen:=some c.addr) inc tail rfl
      ((keep 10 (by decide) (by decide)).trans stop) (by simp +decide [u,Store.put,optPtr])
    have e : cutLast (c::cs) lastSeen = cutLast cs (some c.addr) := by
      cases cs with
      | nil => rfl
      | cons d ds => simp [cutLast,List.getLast?_eq_some_getLast]
    exact ⟨t,(whileNeq_step (by rwa [cur,stop]) go run).mono (by simp;omega) (by simp [u,Store.size,Store.put]),
      hp,e.symm ▸ back,last,fun i a b => (fixed i a b).trans (keep i a b)⟩

def oldHead : Micro := .ifEq 0 10 (.clear 2) (.copy 0 2)
def cutEnd : Code := .seq 8 (poke 1 2 8) (poke 2 7 8)

def detached (b : Heap) (cs : List Cut) : Heap :=
  updField (updField b (cs.map Cut.addr).getLast? 2 .nil) (cs.map Cut.addr).head? 7 .nil

/-- The starting link is at either the root or the known predecessor.
The post sentinel comes from the local band boundary. -/
def cutEntry (j : Fin 10) (f : Heap) (e : Slab.Hook) (cs : List Cut) : Prop :=
  match e.pre with
  | none => ∃ r, f.lookup e.root = some r ∧ r j = cutStart cs e.post
  | some i => ∃ r, f.lookup i = some r ∧ r 2 = cutStart cs e.post

def enterCut (j : Fin 10) : Micro := .ifEq 3 8 (.read 9 j 0) (.read 3 2 0)
def isolateCuts (j : Fin 10) : Code := .seq 8 ((enterCut j).toRoutine 8)
  (.seq 8 (oldHead.toRoutine 8) (.seq 8 (rClear 1) (.seq 8 retireWalk cutEnd)))

theorem enterCut_runs {s : Mem} {f : Heap} {e : Slab.Hook} {cs : List Cut} (j : Fin 10)
    (a : cutEntry j f e cs) (sub : HeapSub f s.heap)
    (root : s.reg 9 = .ptr e.root) (pre : s.reg 3 = optPtr e.pre) (nil : s.reg 8 = .nil) :
    ((enterCut j).toRoutine 8).Runs s (s.put 0 (cutStart cs e.post)) 2 s.size := by
  have ev : (enterCut j).exec s = some (s.put 0 (cutStart cs e.post)) := by
    cases ep : e.pre with
    | none =>
      obtain ⟨r,lk,val⟩ := (show ∃ r, f.lookup e.root = some r ∧ r j = cutStart cs e.post by
        simpa [cutEntry,ep] using a)
      simp [enterCut,Step.exec,pre,ep,optPtr,nil,root,sub _ _ lk,val]
    | some i =>
      obtain ⟨r,lk,val⟩ := (show ∃ r, f.lookup i = some r ∧ r 2 = cutStart cs e.post by
        simpa [cutEntry,ep] using a)
      simp [enterCut,Step.exec,pre,ep,optPtr,nil,sub _ _ lk,val]
  exact (Step.sound _ _ ev).1

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
