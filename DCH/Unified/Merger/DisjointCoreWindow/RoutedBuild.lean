module
public import DCH.Unified.Merger.DisjointCoreWindow.ReplacementSides
public import DCH.Unified.Merger.DisjointCoreWindow.GuardRanges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open CutList PacketSite
open DisjointCoreCreate.Payload (Path key index)
open FingerTree24Mut (Step)
open Cursor (keys)
open WindowQueue (Rows)

variable {I J : Inputs} {K G : Finset Point} {b : Bool} {p : Point} {xs : List Point}
  {vs : List Loc} {z : SiteData} {zs tail : List SiteData} {s t : Store R_win 10}
  {h g f : Heap} {x : Data} {w : Interval}

theorem replacement_order (edit : PerturbedEdit I K b p xs J G false)
    (pts : vs.map Loc.point = packet false b xs) :
    (vs.map (key 0)).Pairwise (· < ·) := by
  have sub {us : List Point} (m : p ∈ us) : xs.Sublist (splice p xs us) := by
    induction us with
    | nil => contradiction
    | cons q us ih =>
      by_cases e : q = p
      · rw [splice,ite_eq_left e];exact List.sublist_append_left ..
      rw [splice,ite_eq_right e]
      exact (ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))).cons _
  have inc : xs.Pairwise (fun q r => q.1 < r.1) := by
    have ord : (J.side b).Pairwise (fun q r => q.1 < r.1) :=
      (edit.pivot.2.2.2.side_canonical b).symm ▸ upperChain_increasing (J.side b).toFinset
    refine List.Pairwise.sublist ?_ ord
    cases edit with
    | replace _ _ e _ =>
      have hit := sub e.present
      cases b <;> exact hit
  rw [show key 0 = index 0 ∘ Loc.point from rfl,← List.map_map,pts]
  simpa [packet,real,index,List.pairwise_map] using inc

def stageHead (b : Bool) : Step 124 10 :=
  .seq (.copy (head b) 32) (.seq fetch (.seqList [
    .copy 2 33,.copy 3 34,.copy 22 35,.copy 23 36,.copy 26 0,.copy 27 1,.const 0 2]))

def prepareHead (b : Bool) : Routine R_win 10 := ((stageHead b).toRoutine 8).bank spare

theorem prepareHead_runs (rd : guards (windowBank s) w) (b : Bool) :
    ∃ t, (prepareHead b).Runs s t 27 s.size ∧ t.heap = s.heap ∧
      t.reg (win 32) = s.reg (win (head b)) ∧ t.reg (win 0) = s.reg (win 26) ∧
      t.reg (win 1) = s.reg (win 27) ∧ t.reg (win 2) = .scalar 0 ∧
      Cursor.Slice w.lane (t.reg (win 33)) (t.reg (win 34)) (t.reg (win 35)) (t.reg (win 36)) := by
  let v := (windowBank s).put 32 (s.reg (win (head b)))
  have ready : guards v w := ⟨rd.1,by simpa +decide [v,Store.put] using rd.2.1,
    by simpa +decide [v,Store.put] using rd.2.2⟩
  let u := fetched v w.ends
  let y := ((((((u.put 33 w.ends.head).put 34 w.ends.tail).put 35 w.ends.west).put 36
    w.ends.east).put 0 (s.reg (win 26))).put 1 (s.reg (win 27))).put 2 (.scalar 0)
  have ev : (stageHead b).exec (windowBank s) = some y := by
    change ((Step.seq fetch _).exec v) = _
    rw [Step.exec,fetch_exec ready];rfl
  have go : ((stageHead b).toRoutine 8).Runs (windowBank s) y 27 s.size := (Step.sound _ _ ev).1
  let ext := s.extra (R:=124) (K:=spare)
  have run := ((stageHead b).toRoutine 8).bank_runs ext go
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at run
  refine ⟨_,run,rfl,?_⟩
  simp only [Store.extend,win,Fin.addCases_left]
  exact ⟨rfl,rfl,rfl,rfl,w.slice⟩

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
