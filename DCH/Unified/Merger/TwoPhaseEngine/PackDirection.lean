module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedJobs
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalescingModels
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second.Direction
open Fusion Pinned ArchiveWindow
open FingerTree24Mut (Step)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData}

/-- These cells hold the event stream, retirement queue and saved directory.
Cell 30 is free for the snapshot. Cell 33 must survive through publication. -/
def publication (i : Fin R_core) := i = Emit.source 3 ∨ i = cell 29 ∨ i = cell 33

def Keeps (s t : State) := ∀ i, publication i → saved t i = saved s i

theorem Keeps.trans {u : State} (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  fun i m => (b i m).trans (a i m)

theorem Keeps.of_preserved (h : Preserved s t) : Keeps s t := by
  rintro i (rfl|rfl|rfl) <;> exact h _ (by unfold Protected; decide)

def snap : Step R_tp 10 := .seq (.copy (slot (cell 31)) (slot (cell 30)))
  (.copy (slot (cell 25)) (slot (cell 34)))

def mark : Step R_tp 10 :=
  .ifEq (slot (cell 31)) (slot (cell 30))
    (.ifEq (slot (cell 25)) (slot (cell 34)) .skip (.const 1 (slot (cell 32))))
    (.clear (slot (cell 32)))

def body : Machine := .seq (port 27) (snap.toRoutine (port 27))
  (.seq (port 27) packBody (mark.toRoutine (port 27)))

def loop : Machine := repeatWhileNeq (slot (arg 3)) (slot (arg 9)) (port 27) body
def routine : Machine := .seq (port 27) (rClear (slot (cell 25))) loop

def start (s : State) :=
  (s.put (slot (cell 30)) (saved s (cell 31))).put (slot (cell 34)) (saved s (cell 25))

theorem keep (s : State) (i : Fin R_core) (a : i ≠ cell 30) (b : i ≠ cell 34) :
    saved (start s) i = saved s i := by
  simp only [reg_saved,start,Store.put,Function.update_of_ne (slots_ne (fun h => a (Fin.ext h))),
    Function.update_of_ne (slots_ne (fun h => b (Fin.ext h)))]

def first (bs : List (SiteBand S T H)) (d : Bool) : Bool :=
  match bs with
  | [] => d
  | b::_ => !isForward b

def bit (s : State) := decide (saved s (cell 32) ≠ .nil)

theorem along (xs ys : List (SiteBand S T H)) (d : Bool) :
    first (xs ++ ys) d = first xs (first ys d) := by cases xs <;> rfl

theorem wrap {k : ℕ} (go : packBody.Runs (start s) t k s.size)
    (save : ∀ i : Fin 35, (i.val = 30 ∨ 32 ≤ i.val) → saved t (cell i) = saved (start s) (cell i)) :
    ∃ u, body.Runs s u (k+8) s.size ∧ u.heap = t.heap ∧
      (∀ i, i ≠ cell 32 → saved u i = saved t i) ∧
      bit u = if saved t (cell 31) = saved s (cell 31) then
        (if saved t (cell 25) = saved s (cell 25) then bit s else true) else false := by
  have a : (snap.toRoutine (port 27)).Runs s (start s) 3 s.size := by
    have ev : snap.exec s = some (start s) := by
      simp only [snap,Step.exec,Option.bind_some,start,reg_saved,Store.put,
        Function.update_of_ne (slots_ne (by decide : (cell 25).val ≠ (cell 30).val))]
    exact (Step.sound _ _ ev).1
  have l : saved t (cell 30) = saved s (cell 31) := by
    rw [save _ (by decide)]
    simp only [start,reg_saved,Store.put,Function.update_self,
      Function.update_of_ne (slots_ne (by decide : (cell 30).val ≠ (cell 34).val))]
  have r : saved t (cell 34) = saved s (cell 25) := (save _ (by decide)).trans (Function.update_self ..)
  have prev := (save 32 (by decide)).trans (keep _ _ (by decide) (by decide))
  have ev : ∃ u, mark.exec t = some u ∧ u.heap = t.heap ∧
      (∀ i, i ≠ cell 32 → saved u i = saved t i) ∧
      bit u = if saved t (cell 31) = saved s (cell 31) then
        (if saved t (cell 25) = saved s (cell 25) then bit s else true) else false := by
    have off (v : Word) (i) (ne : i ≠ cell 32) : saved (t.put (slot (cell 32)) v) i = saved t i :=
      Function.update_of_ne (slots_ne fun e => ne (Fin.ext e)) ..
    simp only [mark,Step.exec,←reg_saved,l,r]
    split
    · split
      · exact ⟨t,rfl,rfl,fun _ _ => rfl,by rw [bit,bit,prev]⟩
      exact ⟨_,rfl,rfl,off _,by simp [bit,reg_saved,Store.put]⟩
    exact ⟨_,rfl,rfl,off _,by simp [bit,reg_saved,Store.put]⟩
  obtain ⟨u,end_,rest⟩ := ev
  have last : (mark.toRoutine (port 27)).Runs t u 3 t.size := (Step.sound _ _ end_).1
  exact ⟨u,(Routine.seq_runs _ a (Routine.seq_runs _ go last)).mono (by omega)
    (max_le le_rfl (max_le le_rfl go.output_size)),rest⟩

end Second.Direction

end DCH.Unified.Merger.TwoPhaseEngine
