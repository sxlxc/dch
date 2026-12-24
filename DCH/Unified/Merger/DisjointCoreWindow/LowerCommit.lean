module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open FingerTree24Mut (Step)

def commitPivot : Step 124 10 := .seqList [
  .read 16 3 4,.write 16 3 0,.write 16 4 1,.read 16 7 0,.read 0 2 1,
  .read 0 8 20,.read 0 9 21,.read 0 3 22,.read 0 1 23,
  .const 2 2,.const 1 3,.write 1 2 2,.write 1 4 3,.write 0 7 4]

def loweredHeap (w : Heap) (a : Anchors) (rec_ : IncidentRec) (q : Row) (owner : Word) :=
  (lowerRows w a.pivot q).insert a.pivot.addr (Function.update (pinned a.row rec_) 7 owner)

def KeepsPorts (s t : Store R_win 10) :=
  ∀ i : Fin 124, 5 ≤ i.val → (i.val < 20 ∨ 24 ≤ i.val) → i ≠ 34 → t.reg (win i) = s.reg (win i)

theorem commitPivot_runs {q : Row} {owner : Word} {rec_ : IncidentRec}
    (rd : PivotRows a rec_ w) (sp : Split s.heap w f)
    (pt : a.pivot.point = real K b p)
    (lk : w.lookup a.pivot.node = some q)
    (hp : y.heap = s.heap.insert a.pivot.node (Function.update (isolatedRow q) 3 owner))
    (node : y.reg (win 16) = .ptr a.pivot.node)
    (prev : y.reg (win 0) = q 3) (next : y.reg (win 1) = q 4) :
    ∃ t, ((commitPivot.toRoutine 8).bank spare).Runs y t 27 y.size ∧
      Split t.heap (loweredHeap w a rec_ q owner) f ∧
      KeepsPorts y t ∧ t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull ∧
      t.reg (win 22) = a.loLoc ∧ t.reg (win 23) = a.hiLoc ∧
      t.reg (markBank centerAliveReg) = y.reg (markBank centerAliveReg) := by
  obtain ⟨_,eq,_,_,tag⟩ := rd.node
  obtain rfl := Option.some.inj (lk.symm.trans eq)
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  let m := windowBank y
  let z := ((((m.put 4 owner).put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put
    20 a.preHull).put 21 a.postHull
  let u := (((z.put 22 a.loLoc).put 23 a.hiLoc).put 2 (.scalar 2)).put 3 (.scalar 1)
  let v : State := ⟨u.reg,loweredHeap s.heap a rec_ q owner⟩
  have back : Function.update (Function.update (isolatedRow q) 3
      (q 3)) 4 (q 4) = lowerNode q := by
    funext i;fin_cases i <;> rfl
  have ptr : m.reg 16 = .ptr a.pivot.node := node
  have l : m.reg 0 = q 3 := prev
  have r : m.reg 1 = q 4 := next
  have ev : commitPivot.exec m = some v := by
    have heap : m.heap = _ := hp
    simp +decide [commitPivot,Step.seqList,Step.exec,v,u,z,Store.put,ptr,heap,l,r,
      Finmap.insert_insert,back,loweredHeap,lowerRows,Finmap.lookup_insert_of_ne _ nl,
      Finmap.lookup_insert_of_ne _ nc,Finmap.lookup_insert_of_ne _ cl,sp.read rd.loc,
      pinned,Anchors.row,locRow,sp.read rd.cache,lower_cache pt,show lowerNode q 7 = _ from tag]
    rw [Finmap.insert_insert_of_ne _ nc]
  have run := (commitPivot.toRoutine 8).bank_runs (y.extra (R:=124) (K:=spare))
    (Step.sound _ _ ev).1
  rw [show m.extend (y.extra (R:=124) (K:=spare)) = y from Store.extend_base _] at run
  have off {i} {row : Row} (read : w.lookup i = some row) := sp.sep i (Finmap.mem_of_lookup_eq_some read)
  refine ⟨_,run,((sp.insert (off rd.cache) _).insert (off lk) _).insert (off rd.loc) _,
    ?_,rfl,rfl,rfl,rfl,?_⟩
  · intro i hi n ne
    simp [Store.extend,win,v,u,z,Store.put,show i ≠ 0 by omega,show i ≠ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 20 by omega,
      show i ≠ 21 by omega,show i ≠ 22 by omega,show i ≠ 23 by omega,m,windowBank,Store.base]
  change (v.extend (y.extra (R:=124) (K:=spare))).reg (Fin.natAdd 124 (Fin.castLE mark_room centerAliveReg)) = _
  simp only [Store.extend,Fin.addCases_right]
  rfl

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
