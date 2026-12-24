module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerPacket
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

open TaggedLane SymbolicApply
open FingerTree24Mut (Step)

def beginCommit : Step 124 10 := .seqList [.clear 0,.clear 2,.copy 34 3]

def commit : Routine 124 10 := .seq 8 (beginCommit.toRoutine 8) commitLoop

variable {h : Heap} {vs : List Loc} {j : PointerBridgeSearch.Links}
  {l m r : Choice} {s : Store R_win 10}

theorem commit_runs (out : Marked l m r h s.heap (payload vs)) (path : Tagged h vs j)
    (nd : (vs.flatMap pair).Nodup) (live : ∀ w ∈ vs, w.addr ∈ h)
    (cur : s.reg (win 34) = after vs) :
    ∃ t, (commit.bank spare).Runs s t (13*vs.length+7) s.size ∧
      Committed h t.heap (ownerWord l m r) vs ∧
      (∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)) ∧
      t.reg (markBank centerAliveReg) = s.reg (markBank centerAliveReg) := by
  let a := windowBank s
  let u := ((a.put 0 .nil).put 2 .nil).put 3 (a.reg 34)
  have init : (beginCommit.toRoutine 8).Runs a u 5 a.size :=
    (Step.sound _ _ (show beginCommit.exec a = some u from rfl)).1
  obtain ⟨t,run,keys,each,away,save⟩ := commitLoop_runs (s:=u) nd
    (out.pending path nd live) cur rfl rfl
  have all : commit.Runs a t (13*vs.length+7) a.size :=
    (Routine.seq_runs 8 init run).mono (by omega) (max_le le_rfl init.output_size)
  let extra := s.extra (R:=124) (K:=spare)
  have go := commit.bank_runs extra all
  rw [show a.extend extra = s from Store.extend_base _] at go
  refine ⟨_,go,⟨keys.trans out.keys,fun w m => (each w m).1,fun w m => (each w m).2,?_⟩,?_,?_⟩
  · intro i off
    by_cases node : i ∈ vs.map Loc.node
    · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp node
      exact (each w mw).1
    refine (away _ ?_).trans (out.away _ (by rwa [payload_nodes]))
    intro hit
    obtain ⟨w,mw,k⟩ := List.mem_flatMap.mp hit
    simp [pair] at k
    exact k.elim (fun e => node (List.mem_map.mpr ⟨w,mw,e.symm⟩))
      (fun e => off (List.mem_map.mpr ⟨w,mw,e.symm⟩))
  · intro i hi
    have old := save i (.inr hi)
    simpa [Store.extend,win,u,Store.put,a,windowBank,Store.base,show i ≠ 0 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega] using old
  let k := Fin.castLE mark_room centerAliveReg
  change (t.extend extra).reg (Fin.natAdd 124 k) = extra k
  simp [Store.extend]

def markLocators : Routine R_win 10 := .seq (win 8) markDistinctRoutine (commit.bank spare)

theorem markLocators_runs (path : Tagged s.heap vs j) (nd : (vs.flatMap pair).Nodup)
    (live : ∀ w ∈ vs, w.addr ∈ s.heap) (cur : s.reg (win 34) = after vs)
    (left : CandStored s.heap (s.reg (win 45)) l)
    (mid : CandStored s.heap (s.reg (win 46)) m)
    (right : CandStored s.heap (s.reg (win 47)) r) :
    ∃ t, markLocators.Runs s t (35 + vs.length * (112 + 3 * predClock polyOrient)) s.size ∧
      Committed s.heap t.heap (ownerWord l m r) vs ∧ Tagged t.heap vs j ∧
      (∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)) ∧
      t.reg (markBank centerAliveReg) = .scalar
        (if centerSurvived (dropSame l m) m (third l m r) (payload vs) then 1 else 0) := by
  obtain ⟨y,first,res,bit,keep⟩ := markDistinctRoutine_runs
    (cur.trans (payload_start vs).symm) (payload_rows path) left mid right
  obtain ⟨t,last,done_,save,flag⟩ := commit_runs res path nd live ((keep _).trans cur)
  refine ⟨t,(Routine.seq_runs (win 8) first last).mono ?_ (max_le le_rfl first.output_size),
    done_,path.move done_.nodes,fun i hi => (save i hi).trans (keep i),flag.trans bit⟩
  simp only [payload,List.length_map,markStepClock,Nat.mul_add]
  omega

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
