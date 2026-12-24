module
public import DCH.Unified.Merger.DisjointCoreWindow.ProbeLoop
public import DCH.Unified.Merger.DisjointCoreWindow.PacketSpan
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

open SymbolicApply TaggedLane
open FingerTree24Mut (Step)
open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}

def beginProbe : Step R_win 10 := .seqList [
  .read (win 17) 4 (markBank patchCurReg),.copy (win 18) (markBank SymbolicApply.tmpReg),
  .copy (win 46) (markBank cand1Reg),.clear (markBank winnerReg),.clear (markBank nilReg),
  .const 1 (markBank oneReg)]

def packetProbe : Routine R_win 10 := .seq (win 8) (beginProbe.toRoutine (win 8))
  (RegisterMap.program scanAndRecord markBank)

theorem beginProbe_exec {i : ℕ} {row : Row} (pos : s.reg (win 17) = .ptr i)
    (rd : s.heap.lookup i = some row) :
    ∃ y, beginProbe.exec s = some y ∧ y.heap = s.heap ∧
      (∀ j, y.reg (win j) = s.reg (win j)) ∧
      y.reg (markBank patchCurReg) = row 4 ∧
      y.reg (markBank SymbolicApply.tmpReg) = s.reg (win 18) ∧
      y.reg (markBank cand1Reg) = s.reg (win 46) ∧
      y.reg (markBank winnerReg) = .nil ∧ y.reg (markBank nilReg) = .nil ∧
      y.reg (markBank oneReg) = .scalar 1 := by
  let y := (((((s.put (markBank patchCurReg) (row 4)).put
    (markBank SymbolicApply.tmpReg) (s.reg (win 18))).put
    (markBank cand1Reg) (s.reg (win 46))).put (markBank winnerReg) .nil).put
    (markBank nilReg) .nil).put (markBank oneReg) (.scalar 1)
  refine ⟨y,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [beginProbe,Step.seqList,Step.exec,Store.put,y,separate_mark,pos,rd]
  · intro j;simp [Store.put,y,separate_mark]
  all_goals simp +decide [Store.put,y,patchCurReg,SymbolicApply.tmpReg,cand1Reg,winnerReg,
    nilReg,oneReg,markReg]

def detected (c : Choice) (ps : List TaggedPoint) := decide (∃ p ∈ ps, supportedBy c p)

theorem packetProbe_runs {c : Choice} (span : PacketSpan s J G b flip lo hi xs)
    (cand : CandStored s.heap (s.reg (win 46)) c) :
    ∃ t, packetProbe.Runs s t (probeCost * xs.length + 16) s.size ∧ t.heap = s.heap ∧
      (∀ i, t.reg (win i) = s.reg (win i)) ∧
      t.reg (markBank centerAliveReg) = .scalar (if detected c (packet flip b xs) then 1 else 0) := by
  obtain ⟨left,right,_,_,pre,vs,post,j,pts,_,path⟩ := span
  obtain ⟨_,_,_,_,rd⟩ := read path (show _ = pre ++ lo :: (vs ++ hi :: post) by simp)
  obtain ⟨y,ev,hp,keep,cur,stop,key,empty,nil,one⟩ := beginProbe_exec left rd
  let m := RegisterMap.gather markBank y
  have heap : m.heap = s.heap := hp
  have test : Testing m hi c := ⟨nil,one,stop.trans right,by
    rw [heap];change CandStored s.heap (y.reg _) c;rw [key];exact cand⟩
  have path' : Tagged m.heap ((pre ++ [lo]) ++ (vs ++ hi::post)) j := by
    rw [heap,← List.append_assoc];exact path
  obtain ⟨t,run,same,bit⟩ := scanAndRecord_runs test path' cur empty
  have call := RegisterMap.runs _ markBank y.reg run
  unfold m at call
  rw [RegisterMap.store_gather] at call
  have init : (beginProbe.toRoutine (win 8)).Runs s y 11 s.size := (Step.sound _ _ ev).1
  have sz : y.size = s.size := congrArg (fun k : Heap => k.keys.card) hp
  have len : vs.length = xs.length := by simpa [packet] using congrArg List.length pts
  rw [len] at call
  refine ⟨_,(Routine.seq_runs (win 8) init call).mono (by omega) (max_le le_rfl sz.le),
    same.trans heap,?_,?_⟩
  · exact fun i => (RegisterMap.outside markBank y.reg t.reg
      (fun j => (separate_mark i j).symm)).trans (keep i)
  refine ((RegisterMap.inside markBank y.reg t.reg centerAliveReg).trans bit).trans ?_
  rw [← pts]
  simp [detected]

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
