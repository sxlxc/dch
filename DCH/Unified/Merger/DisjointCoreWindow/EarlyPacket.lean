module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedAttach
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

open FingerTree24Mut (Step)
open DCH.JoinDelete.Physical (Directory)
open InitLane (Wide)

def snapshot : Step 35 10 :=
  .seqList [.read 16 7 0,.read 0 4 3,.const 0 4,.copy 30 0]

def early : Routine 35 10 := .seq 8 (snapshot.toRoutine 8) (.seq 8 chooseSide PatchIndex.finish)
def earlyPacket : Routine R_win 10 := (early.bank 89).bank spare

variable {D : Directory} {xs : List Point} {s : Wide} {a : Anchors}
  {h f : Heap} {u : IncidentRec}

theorem early_runs (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) (input : Supplied D f (s.reg 30) false xs) :
    ∃ t, early.Runs s t (96*xs.length+46) (s.size+4*xs.length+1) ∧
      Indexed D xs a.pivot.side s.heap t ∧ ∀ j : Fin 35, 16 ≤ j.val → j.val < 34 → t.reg j = s.reg j := by
  obtain ⟨_,lk,_,_,tag⟩ := rd.node
  let m := (((s.put 0 (.ptr a.pivot.addr)).put 3 (TieBookWrapper.bit a.pivot.side)).put 4
    (.scalar 0)).put 0 (s.reg 30)
  have ev : snapshot.exec s = some m := by
    simp +decide [snapshot,Step.seqList,Step.exec,Store.put,node,sp.read lk,tag,sp.read rd.loc,
      pinned,Anchors.row,locRow,m]
  have start : (snapshot.toRoutine 8).Runs s m 7 s.size := (Step.sound _ _ ev).1
  obtain ⟨ids,pkt,dir⟩ := input rfl
  have sub : SymbolicCreate.HeapSub f s.heap := by
    intro i r lk
    rw [sp.eq];exact TieBookWrapper.rightRead sp.sep lk
  have ready : DisjointCoreFront.Ready D xs false (m.base (R:=16) (K:=19)) :=
    ⟨ids,InitLane.packet_keep sub pkt,InitLane.dir_keep sub dir⟩
  obtain ⟨v,build,rows,keep⟩ := chooseSide_runs (b:=a.pivot.side) rfl rfl ready
  obtain ⟨t,last,result,idx⟩ := index_finish rows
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

theorem earlyPacket_runs {s : Store R_win 10} (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg (win 16) = .ptr a.pivot.node) (input : Supplied D f (s.reg (win 30)) false xs) :
    ∃ t, earlyPacket.Runs s t (96*xs.length+46) (s.size+4*xs.length+1) ∧
      Indexed D xs a.pivot.side s.heap (mainBank t) ∧
      ∀ j : Fin 124, 16 ≤ j.val → j ≠ 34 → t.reg (win j) = s.reg (win j) := by
  obtain ⟨v,run,idx,keep⟩ := early_runs (s:=mainBank s) rd sp node input
  let extra := (detailBank s).reg
  have first := early.bank_runs extra run
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at first
  let ext := s.extra (R:=124) (K:=spare)
  have call := (early.bank 89).bank_runs ext first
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

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
