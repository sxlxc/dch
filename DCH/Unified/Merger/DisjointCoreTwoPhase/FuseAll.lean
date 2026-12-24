module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)
open Splitter (Packet values firstPtr)
open DCH.Unified.JoinDelete
open Candidate
namespace Fusion

def init : Step R_tp 10 := .seqList [.copy (slot (cell 25)) (port 0),
  .clear (port 1),.clear (slot (cell 24)),.clear (slot (arg 9))]

theorem init_runs (s : State) :
    ∃ u, (init.toRoutine (port 27)).Runs s u 7 s.size ∧ u.heap = s.heap ∧
      u.reg (port 0) = saved s (cell 25) ∧ u.reg (port 1) = .nil ∧
      saved u (cell 24) = .nil ∧ saved u (arg 9) = .nil ∧ Preserved s u := by
  let u := (((s.put (port 0) (saved s (cell 25))).put (port 1) .nil).put
    (slot (cell 24)) .nil).put (slot (arg 9)) .nil
  have ev : init.exec s = some u := rfl
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_⟩
  have keep : Preserved s u := by
    intro i h
    unfold Protected at h
    have a : i.val ≠ (arg 9).val := by change i.val ≠ 9;omega
    have b : i.val ≠ (cell 24).val := by change i.val ≠ 24;omega
    simp only [reg_saved,u,Store.put,Function.update_of_ne (slots_ne a),
      Function.update_of_ne (slots_ne b),Function.update_of_ne (apart _ _)]
  simp only [keep,and_true]
  simp +decide [u,Store.put,reg_saved,slots_ne (i:=cell 24) (j:=arg 9) (by decide)]

theorem Made.length {side : Bool} {f g : Heap} {a b : Word} {xs ys : List SiteData} {js : List Job}
    (m : Made side f a b js g xs ys) : xs.length = js.length ∧ ys.length = js.length := by
  induction m with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih.1,ih.2]

theorem top_eq (xs : List SiteData) : top xs .nil = front (xs.reverse.map SiteData.addr) := by
  simp [top,front,optPtr,List.head?_reverse,Function.comp_def]
  cases xs.getLast? <;> rfl

end Fusion

open Fusion

/-- Consume a tape of consecutive open pairs. Cell 24 receives the forward
chain and port 1 receives the candidate worklist for the second drain. -/
def fuseAllRoutine (side : Bool) : Machine :=
  .seq (port 27) (Fusion.init.toRoutine (port 27)) (Fusion.loop side)

theorem fuseAllRoutine_runs (side : Bool) {s : State} {h f : Heap} {js : List Fusion.Job}
    (tape : Tape h (saved s (cell 25)) js) (part : Split s.heap h f)
    (paths : ∀ j ∈ js, Job.ready j f) :
    ∃ t xs ys k, (fuseAllRoutine side).Runs s t k (s.size + space js) ∧
      Made side f .nil .nil js t.heap xs ys ∧ xs.length = js.length ∧ ys.length = js.length ∧
      t.reg (port 0) = .nil ∧ t.reg (port 1) = front (ys.reverse.map SiteData.addr) ∧
      saved t (cell 24) = front (xs.reverse.map SiteData.addr) ∧ saved t (arg 9) = .nil ∧
      Preserved s t ∧ k + archiveReserve xs + archiveReserve ys ≤ credit js + charges js + 9 := by
  obtain ⟨u,one,hp,pos,head,acc,nil,keep⟩ := Fusion.init_runs s
  obtain ⟨t,xs,ys,k,two,done_,stop,rev,forward,z,kept,paid⟩ :=
    Fusion.loop_runs side tape (hp.symm ▸ part) pos nil paths
  rw [acc,head] at done_
  rw [head,top_eq] at rev
  rw [acc,top_eq] at forward
  have sz := one.output_size
  exact ⟨t,xs,ys,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by omega),
    done_,done_.length.1,done_.length.2,stop,rev,forward,z,keep.trans kept,by omega⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
