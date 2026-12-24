module
public import DCH.Unified.Merger.SpineFront.PointerIndex
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open ArchivePath CutList
open InitLane (Wide)

def readSide : Step 35 10 :=
  .seqList [.read 16 4 3,.const 0 4,.copy 30 0]

def build : Routine 35 10 := .seq 8 (readSide.toRoutine 8) (.seq 8 chooseSide PatchIndex.finish)
def buildPacket : Routine R_win 10 := (build.bank 89).bank spare

variable {D : Directory} {xs : List Point} {s : Wide} {a : Anchors}
  {h f : Heap} {u : IncidentRec}

theorem build_runs {row : Row} (rd : s.heap.lookup a.pivot.addr = some row)
    (tag : row 4 = TieBookWrapper.bit a.pivot.side) (sub : SymbolicCreate.HeapSub f s.heap)
    (loc : s.reg 16 = .ptr a.pivot.addr) (input : Supplied D f (s.reg 30) false xs) :
    ∃ t, build.Runs s t (96*xs.length+46) (s.size+4*xs.length+1) ∧
      Built D xs a.pivot.side s.heap t ∧ ∀ j : Fin 35, 16 ≤ j.val → j.val < 34 → t.reg j = s.reg j := by
  let m := ((s.put 3 (TieBookWrapper.bit a.pivot.side)).put 4
    (.scalar 0)).put 0 (s.reg 30)
  have ev : readSide.exec s = some m := by
    simp +decide [readSide,Step.seqList,Step.exec,Store.put,loc,rd,tag,m]
  have start : (readSide.toRoutine 8).Runs s m 5 s.size := (Step.sound _ _ ev).1
  obtain ⟨ids,pkt,dir⟩ := input rfl
  have ready : DisjointCoreFront.Ready D xs false (m.base (R:=16) (K:=19)) :=
    ⟨ids,InitLane.packet_keep sub pkt,InitLane.dir_keep sub dir⟩
  obtain ⟨v,build,rows,keep⟩ := chooseSide_runs (b:=a.pivot.side) rfl rfl ready
  obtain ⟨t,last,result,idx⟩ := pointer_finish rows
  have vt : v.size = s.size + 3*xs.length := rows.size
  have same : m.size = s.size := rfl
  refine ⟨t,(Routine.seq_runs 8 start (Routine.seq_runs 8 build last)).mono
    (by omega) (by omega),⟨v,rows,result,idx⟩,?_⟩
  intro j l r
  let i : Fin 19 := ⟨j.val-16,by omega⟩
  have eq : Fin.natAdd 16 i = j := Fin.ext (Nat.add_sub_of_le l)
  have reg : t.reg j = m.reg j := by
    rw [← eq];exact (result.keep i (by dsimp [i];omega)).trans (congrFun keep i)
  rw [reg]
  simp [m,Store.put,show j ≠ 0 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]

theorem buildPacket_runs {s : Store R_win 10} {row : Row} (rd : s.heap.lookup a.pivot.addr = some row)
    (tag : row 4 = TieBookWrapper.bit a.pivot.side) (sub : SymbolicCreate.HeapSub f s.heap)
    (loc : s.reg (win 16) = .ptr a.pivot.addr) (input : Supplied D f (s.reg (win 30)) false xs) :
    ∃ t, buildPacket.Runs s t (96*xs.length+46) (s.size+4*xs.length+1) ∧
      Built D xs a.pivot.side s.heap (mainBank t) ∧
      ∀ j : Fin 124, 16 ≤ j.val → j ≠ 34 → t.reg (win j) = s.reg (win j) := by
  obtain ⟨v,run,idx,keep⟩ := build_runs (s:=mainBank s) rd tag sub loc input
  let extra := (detailBank s).reg
  have first := build.bank_runs extra run
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at first
  let ext := s.extra (R:=124) (K:=spare)
  have call := (build.bank 89).bank_runs ext first
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  refine ⟨_,call,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact idx
  intro j l ne
  change ((v.extend extra).extend ext).reg (Fin.castAdd spare j) = (windowBank s).reg j
  simp only [Store.extend,Fin.addCases_left]
  induction j using Fin.addCases (m:=35) (n:=89) with
  | left i =>
    rw [Fin.addCases_left]
    exact keep _ l (by simp [Fin.ext_iff] at ne;omega)
  | right i => rw [Fin.addCases_right];rfl

end DCH.Unified.Merger.SpineFront
