module
public import DCH.Unified.Merger.DisjointCoreWindow.Connect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def reachEnds : Step 35 10 := .seq (.read 34 7 6) (.read 4 5 7)
def linkPacket : Step 35 10 :=
  .ifEq 34 8 (connect 22 17 23 18) (.seq reachEnds
    (.seq (connect 22 17 6 34) (connect 4 7 23 18)))

def linked (h : Heap) (a b : Pair) : Option Endpoints → Heap
  | none => joinPair h a b
  | some e => joinPair (joinPair h a e.start) e.stop b

variable {s : Wide} {h w f : Heap} {ls ads : List ℕ} {e : Option Endpoints} {a b : Pair}

theorem linked_keys (h : Heap) (a b : Pair) (e : Option Endpoints) :
    (linked h a b e).keys = h.keys := by cases e <;> simp [linked,pair_keys]

theorem linkPacket_runs (sp : Split s.heap h f) (sub : ∀ i ∈ w, i ∈ h)
    (ends : Ends s w ls ads e) (nil : s.reg 8 = .nil) (left : a.live h) (right : b.live h)
    (src : a.atPorts s 22 17) (dst : b.atPorts s 23 18) :
    ∃ t, (linkPacket.toRoutine 8).Runs s t 20 s.size ∧ Split t.heap (linked h a b e) f ∧
      ∀ j : Fin 35, j ≠ 6 → j ≠ 7 → t.reg j = s.reg j := by
  cases ends with
  | empty top =>
    obtain ⟨t,go,same,out⟩ := connect_exec sp left right src dst
    have ev : linkPacket.exec s = some t := by simp [linkPacket,Step.exec,top,nil,go]
    exact ⟨t,(Step.sound _ _ ev).1,out,fun i _ _ => congrFun same i⟩
  | @segment ls ads e ready mem start stop west east =>
    obtain ⟨head,tail,⟨_,lk,first⟩,_,rd,last⟩ := ready
    let z := (s.put 6 (.ptr e.firstLoc)).put 7 (.ptr e.lastNode)
    have ev : reachEnds.exec s = some z := by
      simp +decide [reachEnds,Step.exec,z,Store.put,head,tail,lk,rd,first,last]
    have l : e.start.live h := ⟨sub _ mem.1,sub _ mem.2.2.1⟩
    have r : e.stop.live h := ⟨sub _ mem.2.1,sub _ mem.2.2.2⟩
    obtain ⟨v,one,save,frame⟩ := connect_exec (s:=z) (l:=22) (i:=17) (r:=6) (j:=34)
      sp left l ⟨src.1,src.2⟩ ⟨rfl,head⟩
    obtain ⟨t,two,keep,out⟩ := connect_exec frame (Pair.move r (pair_keys ..)) (Pair.move right (pair_keys ..))
      (l:=4) (i:=7) (r:=23) (j:=18) (by rw [Pair.atPorts,save];exact ⟨tail,rfl⟩)
      (by rw [Pair.atPorts,save];exact ⟨dst.1,dst.2⟩)
    have run : linkPacket.exec s = some t := by
      simp [linkPacket,Step.exec,head,nil,ev,one,two]
    refine ⟨t,(Step.sound _ _ run).1,out,?_⟩
    intro j p q
    rw [keep,save];simp [z,Store.put,p,q]

end DCH.Unified.Merger.DisjointCoreWindow
