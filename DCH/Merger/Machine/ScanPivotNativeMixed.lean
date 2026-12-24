module

public import DCH.Merger.Machine.ScanPivotNativeLeading
import Mathlib.Tactic

/-! One window may have three distinct modified boundaries. Repair the first at the packet head, run the tangent walk from the right to the packet's last vertex and update both remaining boundaries without allocating a scratch row. -/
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

namespace Crossing
variable {g : Bool}

theorem completed {mid : List Point} (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (report : fresh_=mid++arc) (first : ∀q∈mid,q∈(target_).side d)
    (one : ∀q∈arc,q∈(target_).side g)
    (write : Started w m target_ loc left mid)
    (bound : Mark.Linked m n target_ loc (left++mid) arc right) : Repaired w n target_ loc := by
  have cut : (target_).visible=(left++mid)++(arc++right) := by simp [snap.now,report]
  refine Mark.final_wiring snap legal gone dis (bound.size.trans write.size)
    (fun j hj => (bound.guards _ hj).trans (write.guards _ hj)) ?_ ?_
  · intro i f safe
    rw [editedEnds,report] at safe
    refine Eq.trans (bound.frame _ _ (safe.imp_right fun no => ⟨?_,?_⟩))
      (write.frame _ _ (safe.imp_right fun no => ?_))
    · intro hit
      obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
      exact no (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_head? hx)),id⟩)
    · intro hit
      obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
      exact no (List.mem_map.mpr ⟨_,List.mem_append_right _ (Option.mem_toList.mpr hx),id⟩)
    · intro hit
      obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
      exact no (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_head? hx)),id⟩)
  · rw [editedEnds,report]
    refine both_correct snap.staged dis write cut bound ?_ first one
    intro x hx
    rw [←report] at hx
    obtain ⟨vis,hidden⟩ := List.mem_filter.mp hx
    exact snap.blank _ (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)

def code (d : Bool) : Routine 10 9 := .seq 0 (enter d) across

theorem repair (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (nonempty : L≠[]) (report : fresh_=L++arc) (first : ∀q∈L,q∈(target_).side d)
    (one : ∀q∈arc++right.head?.toList,q∈(target_).side g) :
    ∃n : Memory,(code d).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩ (170+76*arc.length) w.heap.keys.card ∧
      Repaired w n target_ loc := by
  obtain ⟨m,start,write⟩ := enter_runs update snap nonempty report
  have same := retarget (m:=m) snap.staged (write.guards 9 (by decide)) (fun _ _ ne => write.frame _ _ (.inl ne))
  have cut : (target_).visible=(left++L)++arc++right := by simp [snap.now,report]
  obtain ⟨n,run,out⟩ := across_runs same dis cut one ((write.guards 0 (by decide)).trans snap.nil_)
    write.last (by simp [nonempty]) ((write.guards 5 (by decide)).trans snap.hi)
  rw [write.size] at run
  exact ⟨n,(Routine.seq_runs 0 start run).mono (by omega) (max_self _).le,
    completed snap legal gone dis report first (fun _ h => one _ (List.mem_append_left _ h)) write out⟩

def nonempty (d : Bool) : Routine 10 9 := replace (code d) d

theorem nonempty_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (ne : L≠[]) (report : fresh_=L++arc)
    (one : ∀left right,I.visible=left++p::right → ∃g,∀q∈arc++right.head?.toList,q∈(target_).side g) :
    ∃t es loc,(nonempty d).Runs s t (310+37*L.length+51*(fresh_).length+76*arc.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨g,side⟩ := one left right cut
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut (code d) (170+76*arc.length)
    (fun _ _ _ _ _ _ u snap => repair u snap legal (absent ready legal gone away) dis ne report
      (fun _ h => Tie.inserted ready.legal legal gone h) side)
  rw [clock_closed] at run
  exact ⟨t,es,loc,run.mono (by omega) le_rfl,⟨reg,ready⟩,result⟩

end Crossing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
