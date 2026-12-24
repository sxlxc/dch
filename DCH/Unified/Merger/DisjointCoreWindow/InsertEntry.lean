module
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeHead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

abbrev Entries := List (ℝ × Word)

variable {s t : ArchivePath.State} {a f : Heap} {es : Entries} {n : ℕ} {v : Loc}
  {right : Bool} {w : Word}

/-- A packet path reads only the two physical locator fields and the x
coordinate. Field 7 of a cache may point to a live incident record. -/
structure Link (f : Heap) (right : Bool) (v : Loc) (w : Word) : Prop where
  loc : ∃ row, f.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧ row (if right then 1 else 3) = w
  coord : ∃ row, f.lookup v.cache = some row ∧ row 0 = .scalar v.point.pt.1

def advance (right : Bool) : Step 124 10 :=
  .seqList [.read 37 2 3,.read 3 0 2,.read 37 (if right then 1 else 3) 37]

def insertEntry (right : Bool) : Routine 124 10 :=
  .seq 8 ((advance right).toRoutine 8) ((mutate right).bank 92)

def rawEntry (v : Loc) := (v.point.pt.1,Word.ptr v.cache)

theorem insertEntry_runs (tree : Rep (s.reg 0) (s.reg 24) (s.reg 25) es n a)
    (sp : Split s.heap a f) (cur : s.reg 37 = .ptr v.addr) (src : Link f right v w)
    (ord : extendsOrder right v.point.pt.1 es) :
    ∃ t q g work, (insertEntry right).Runs s t work (max s.size (f.keys.card+2*(es.length+1)+1)) ∧
      Split t.heap g f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) (add right (rawEntry v) es) q g ∧
      work + fastSplitter.openPhi (add right (rawEntry v) es) q ≤
        fastSplitter.openPhi es n + (fastSplitter.C+6) ∧
      t.reg 37 = w ∧ (∀ i : Fin 124, 32 ≤ i.val → i ≠ 37 → t.reg i = s.reg i) := by
  obtain ⟨⟨row,lk,pay,next⟩,r,cache,x⟩ := src
  let u := ((s.put 3 (.ptr v.cache)).put 2 (.scalar v.point.pt.1)).put 37 w
  have read {i} {z : Row} (hit : f.lookup i = some z) : s.heap.lookup i = some z := by
    rw [sp.eq,Finmap.lookup_union_right (fun m => sp.sep _ m (Finmap.mem_of_lookup_eq_some hit)),hit]
  have ev : (advance right).exec s = some u := by
    simp +decide [advance,Step.seqList,Step.exec,Store.put,u,cur,read lk,read cache,pay,x,next]
  have one : ((advance right).toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
  let k := base32 u
  have t0 : Rep (k.reg 0) (k.reg 24) (k.reg 25) es n a := tree
  have key : k.reg 2 = .scalar v.point.pt.1 := rfl
  have addr : k.reg 3 = .ptr v.cache := rfl
  have go : ∃ t q g work, (mutate right).Runs k t work (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (add right (rawEntry v) es) q g ∧
      work + fastSplitter.openPhi (add right (rawEntry v) es) q ≤
        fastSplitter.openPhi es n + (SplitterFast.C_mut+4) := by
    cases right
    · exact fastSplitter.extendLeft_fast_runs (s:=k) t0 sp.eq sp.sep key addr ord
    exact fastSplitter.extendRight_fast_runs (s:=k) t0 sp.eq sp.sep key addr ord
  obtain ⟨t,q,g,work,run,hp,dis,rep,fee⟩ := go
  let ext := u.extra (R:=32) (K:=92)
  have call := (mutate right).bank_runs ext run
  rw [show k.extend ext = u from Store.extend_base _] at call
  refine ⟨_,q,g,_,Routine.seq_runs 8 one call,⟨hp,dis⟩,rep,?_,rfl,?_⟩
  · have := fastSplitter.change_le
    omega
  intro i m ne
  have same : u.reg i = s.reg i := by
    simp [u,Store.put,ne,show i ≠ 2 by omega,show i ≠ 3 by omega]
  rw [← same]
  let j : Fin 92 := ⟨i.val-32,by omega⟩
  have e : i = Fin.natAdd 32 j := by ext; simp [j]; omega
  rw [e];simp [Store.extend,ext,Store.extra]

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
