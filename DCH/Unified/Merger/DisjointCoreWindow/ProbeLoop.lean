module
public import DCH.Unified.Merger.DisjointCoreWindow.ProbeStep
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

variable {s t : ProbeStore} {c : Choice} {hi : Loc} {pre vs post : List Loc}

def scan : Routine MarkRegs 10 := repeatWhileNeq patchCurReg SymbolicApply.tmpReg nilReg probe
def probeCost := 31 + predClock polyOrient

theorem scan_runs {j : PointerBridgeSearch.Links} (inv : Testing s hi c)
    (chain : Tagged s.heap (pre ++ (vs ++ hi::post)) j)
    (cur : s.reg patchCurReg = after (vs ++ hi::post)) :
    ∃ t, scan.Runs s t (probeCost * vs.length + 1) s.size ∧ t.heap = s.heap ∧
      Testing t hi c ∧ (t.reg winnerReg ≠ .nil ↔
        s.reg winnerReg ≠ .nil ∨ ∃ v ∈ vs, supportedBy c v.point) := by
  induction vs generalizing pre s with
  | nil =>
    exact ⟨s,(whileNeq_done (cur.trans inv.stop.symm)).mono (by simp) le_rfl,rfl,inv,by simp⟩
  | cons v vs ih =>
    have pos : s.reg patchCurReg = .ptr v.node := cur
    have nd := chain.nd
    rw [List.map_append,List.cons_append,List.map_cons] at nd
    have off := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    have ne : s.reg patchCurReg ≠ s.reg SymbolicApply.tmpReg := by
      rw [pos,inv.stop]
      exact fun e => off ((Word.ptr.inj e).symm ▸ List.mem_map_of_mem
        (List.mem_append_right vs List.mem_cons_self : hi ∈ vs ++ hi :: post))
    obtain ⟨_,_,_,_,rd⟩ := read chain (show _ = pre ++ v :: (vs ++ hi :: post) by rfl)
    obtain ⟨u,go,hp,next,link,hit⟩ := probe_runs (v:=v) inv pos ⟨_,rd,rfl,rfl,rfl⟩ rd
    have remain : Tagged u.heap ((pre ++ [v]) ++ (vs ++ hi :: post)) j := by
      rw [hp,List.append_assoc];exact chain
    obtain ⟨t,run,heap,done_,result⟩ := ih next remain link
    have sz : u.size = s.size := congrArg (fun k : Heap => k.keys.card) hp
    refine ⟨t,(whileNeq_step ne go run).mono ?_ (by simp [sz]),heap.trans hp,done_,?_⟩
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one]
      unfold probeCost;omega
    rw [result,hit]
    simp [or_assoc]

def recordHit : Step MarkRegs 10 :=
  .ifEq winnerReg nilReg (.const 0 centerAliveReg) (.const 1 centerAliveReg)

def scanAndRecord : Routine MarkRegs 10 :=
  .seq nilReg scan (recordHit.toRoutine nilReg)

theorem scanAndRecord_runs {j : PointerBridgeSearch.Links} (inv : Testing s hi c)
    (chain : Tagged s.heap (pre ++ (vs ++ hi::post)) j)
    (cur : s.reg patchCurReg = after (vs ++ hi::post)) (empty : s.reg winnerReg = .nil) :
    ∃ t, scanAndRecord.Runs s t (probeCost * vs.length + 4) s.size ∧ t.heap = s.heap ∧
      t.reg centerAliveReg = .scalar
        (if ∃ v ∈ vs, supportedBy c v.point then 1 else 0) := by
  obtain ⟨u,go,hp,last,hit⟩ := scan_runs inv chain cur
  simp only [empty,ne_eq,not_true_eq_false,false_or] at hit
  let w : Word := .scalar (if ∃ v ∈ vs, supportedBy c v.point then 1 else 0)
  have ev : recordHit.exec u = some (u.put centerAliveReg w) := by
    simp only [recordHit,Step.exec,last.nil,w,← hit]
    split <;> simp_all only [not_true_eq_false]
  have sz : u.size = s.size := congrArg (fun k : Heap => k.keys.card) hp
  have run : (recordHit.toRoutine nilReg).Runs u _ 2 u.size := (Step.sound _ _ ev).1
  exact ⟨_,(Routine.seq_runs nilReg go run).mono (by omega) (max_le le_rfl sz.le),hp,
    by simp [Store.put,w]⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
