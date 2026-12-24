module

public import DCH.Merger.Machine.ScanPivotNativeInit
import Mathlib.Tactic

/-! Native setup costs one stitching pass and one mark pass on the creation packet. The caller’s packet remains transferable with the same addresses. -/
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

namespace Init

theorem boot_runs (I : Inputs) (loc : Point → ℕ) (s : Local) (base : Storage) {ids : List ℕ}
    (al : Allocated base s.heap ids)
    (out : Nodes SharedHandle.Creation.program s.heap (s.reg 2) ids (I.visible.map loc))
    (owns : Membership base I loc) (nd : (I.visible.map loc).Nodup)
    (live : ∀q∈I.visible,loc q∈base.keys) :
    ∃u,boot.Runs s u (initCost I.visible.length) s.size ∧
      Allocated (publicFields base I loc) u.heap ids ∧
      Nodes SharedHandle.Creation.program u.heap (u.reg 2) ids (I.visible.map loc) ∧
      Doubly (publicFields base I loc) (I.visible.map loc) ∧ Incoming (publicFields base I loc) I loc ∧
      ∀q∈I.visible,FingerTree.Code.read (publicFields base I loc) (loc q) 2=some (.ptr (loc q)) := by
  let a := wide first s
  let t := (((a.put 1 .nil).put 3 .nil).put 5 .nil).put 19 (.scalar 0)
  have prep : clearGuards.exec a=some t := by simp [clearGuards,t,ops,Script.exec,Atom.exec,Assignment.eval]
  have ⟨startup,sz⟩ := clearGuards.sound 5 prep
  let v := I.visible.map loc
  have liveV (a) (ha : a∈v) : a∈base.keys := by
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp ha
    exact live q m
  have alive : ∀a∈(none : Option ℕ).toList++v++(none : Option ℕ).toList,a∈base.keys := by simpa using liveV
  obtain ⟨m,sew_,newBase,nodes⟩ :=
    sew_runs (s:=t) al (forms (P:=sew) out) alive rfl rfl rfl rfl
  have early := runs first _ fit_left (Routine.seq_runs 5 startup sew_)
  change (narrow first firstLoop).Runs (select first (wide first s)) _ _ _ at early
  rw [shrink_wide,sz,List.length_map] at early
  let h := applyEdits base (stitch none none v)
  have retained (i f) (f1 : f≠1) (f2 : f≠2) (f6 : f≠6) :
      FingerTree.Code.read h i f=FingerTree.Code.read base i f :=
    stitch_frame base none none v i f (fun bad => (f1 bad).elim) (fun bad => (f6 bad).elim) (fun bad => (f2 bad).elim)
  have mem : Membership m.heap I loc := by
    intro q hq d;obtain ⟨w,rd,iff⟩ := owns q hq d
    exact ⟨w,BridgeCode.allocated_read newBase
      ((retained _ _ (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)).trans rd),iff⟩
  obtain ⟨dbl,flag⟩ := stitch_initial base v nd liveV
  have liveH (q) (hq : q∈I.visible) : loc q∈h.keys := by simpa [h] using live q hq
  let b := wide second (select first m)
  obtain ⟨u,mark_,heap,_,_,cursor⟩ :=
    mark_initial (s:=b) mem ⟨links_lift newBase dbl.forward,links_lift newBase dbl.backward⟩ nodes nd
      (fun q hq => base_live newBase (liveH q hq))
  have late := runs second _ fit_right mark_
  rw [show b=wide second (select first m) from rfl,shrink_wide] at late
  obtain ⟨final,unchanged⟩ := mirror_list newBase (marks I loc none I.visible) (fun e he i inside => by
    obtain ⟨q,hq,at_⟩ := mark_owner he
    rw [at_] at inside
    exact Option.mem_some_iff.mp inside ▸ liveH q hq)
  have run := Routine.seq_runs 0 early late
  refine ⟨select second u,run.mono ?_ ?_,heap ▸ final,?_,?_,marks_incoming nd liveH,?_⟩
  · simp [initCost,Nat.add_assoc]
  · exact max_le (max_self _).le (early.output_size.trans (max_self _).le)
  · change Nodes SharedHandle.Creation.program u.heap (u.reg 2) _ _
    rw [heap,cursor]
    exact asNodes (nodes_same sew nodes unchanged)
  · exact ⟨dbl.forward.copy (fun _ _ => mark_frame _ _ _ _ _ _ _ (.inr (by decide))),
      dbl.backward.copy (fun _ _ => mark_frame _ _ _ _ _ _ _ (.inr (by decide)))⟩
  · intro q hq
    exact (mark_frame h I loc none I.visible (loc q) 2 (.inr (by decide))).trans
      (flag _ (List.mem_map_of_mem hq))

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
