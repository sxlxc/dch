module

public import DCH.Merger.Machine.ScanPivotNativeWires
import Mathlib.Tactic

/-! When no point is reported, the two public guards form the only potentially new edge. Install or clear its mixed bridge by inspecting ownership on the actual surviving handles. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Mark

def prepareGuard : Small := .seq (assign (.copy 5 1)) (assign (.copy 4 2))
def guardPair : Routine 10 9 := .seq 0 (prepareGuard.code 0) write
def guardCost := prepareGuard.cost+1+edge.cost

theorem silent_repair (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (silent : fresh_=[]) :
    ∃m : Memory,guardPair.Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ guardCost w.heap.keys.card ∧
      Repaired w m target_ loc := by
  have cut : (target_).visible=left++right := by simpa [silent] using snap.now
  have before (q) (hq : q∈left.getLast?) : q∈(target_).visible :=
    cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
  have after (q) (hq : q∈right.head?) : q∈(target_).visible :=
    cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)
  let s : Local := ⟨w.regs,w.heap⟩
  let b := (s.put 1 (s.reg 5)).put 2 (s.reg 4)
  have init := (prepareGuard.sound 0 (s:=s) (t:=b) rfl).1
  obtain ⟨t,run,wrote⟩ := write_runs (s:=b) (members snap.staged) before after snap.nil_ snap.hi snap.lo
  refine ⟨⟨t.reg,t.heap⟩,(Routine.seq_runs 0 init run).mono le_rfl (max_self _).le,
    final_wiring snap legal missing dis wrote.size ?_ ?_ ?_⟩
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact wrote.regs _ (by decide)
  · intro i f safe
    apply wrote.frame
    exact safe.imp_right fun no hit => no (by
      rw [editedEnds,silent,List.nil_append,←Option.toList_map]
      exact Option.mem_toList.mpr hit)
  · rw [editedEnds,silent,List.nil_append]
    exact fun q h => at_guard cut wrote.hit q (Option.mem_toList.mp h)

theorem silent (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (empty : fresh_=[]) :
    ∃t es loc,(replace guardPair d).Runs s t (140+guardCost+37*L.length)
      (s.size+2*L.length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut guardPair guardCost (fun _ _ _ _ _ _ _ snap =>
      silent_repair snap legal (absent ready legal gone away) dis empty)
  exact ⟨t,es,loc,by simpa [clock_closed,empty] using run,⟨reg,ready⟩,result⟩

end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
