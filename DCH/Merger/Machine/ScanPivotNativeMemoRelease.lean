module

public import DCH.Merger.Machine.ScanPivotNativeMemoFrame
import Mathlib.Tactic

/-! The public entry releases only the pair incident to the retiring handle. It returns an ordinary splice input whose private addresses and visible guards agree with the old merger. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f : Mate}

def retire : Small := .seq (assign (.clear 2)) (release 0 2)

theorem retire_exec (law : Law I f) (tab : Table s.heap I loc f) (hit : p∈I.points)
    (arg : s.reg 0=.ptr (loc p)) :
    ∃b,retire.exec s=some b ∧ b.reg 0=s.reg 0 ∧ b.reg 1=s.reg 1 ∧ b.reg 9=s.reg 9 ∧
      Writes s.heap b.heap I loc ∧ Table b.heap I loc (detach f p) := by
  let u := s.put 2 .nil
  obtain ⟨b,ev,keep,frame,after⟩ := release_exec (s:=u) law tab hit (src:=0) (nilReg:=2) arg rfl
    (by decide) (by decide)
  have first : (assign (.clear 2)).exec s=some u := rfl
  exact ⟨b,by simp only [retire,Script.exec,first,Option.bind_some,ev],
    keep _ (by decide),keep _ (by decide),keep _ (by decide),frame,after⟩

theorem excluded (ready : Ready a I dir l r A B es)
    (align : ∀q∈(A++B).map Cell.point,locate es q=loc q) (away : i∉owned dir l r A B es)
    (q : Point) (hq : q∈I.points) : i≠loc q := by
  intro eq
  obtain ⟨e,m,_,at_⟩ := ready.item (points_of_ready ready hq)
  apply away
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨e,m,(at_.trans (align _ (points_of_ready ready hq))).trans eq.symm⟩

theorem private_rows {es' : List Item} (ready : Ready a I dir l r A B es)
    (align : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (other : Ready m I dir l r A B es') (match_ : ∀q∈(A++B).map Cell.point,locate es' q=loc q)
    (away : i∉owned dir l r A B es) : i∉owned dir l r A B es' := by
  intro hit
  rcases List.mem_append.mp hit with src|handle
  · exact away (List.mem_append_left _ src)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handle
  obtain ⟨⟨_,valid⟩,back,_⟩ := other.refs _ he
  obtain ⟨g,v,own,_⟩ := valid.owned
  have hv : v∈if g then B else A := by rw [←other.side];exact List.mem_filterMap.mpr ⟨e,he,own⟩
  obtain ⟨j,hj,member,_,id⟩ := other.members hv
  have eq := Word.ptr.inj (Option.some.inj (((other.refs j hj).2.1 g v member).symm.trans (back g v own)))
  have old : v.point∈I.points := by
    apply Tangent.side_subset I g
    rw [←other.side_points]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hv)
  exact excluded ready align away _ old
    ((eq.symm.trans id.symm).trans (match_ _ (points_of_ready ready old)))

theorem Writes.before (ready : Ready a I dir l r A B es)
    (align : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (frame : Writes h k I loc) (away : i∉owned dir l r A B es) :
    k.lookup i=h.lookup i :=
  frame.outside i (excluded ready align away)

theorem Writes.later (frame : Writes h k target_ loc)
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (ready : Ready a I dir l r A B es) (live : i∈a.heap.keys) (away : i∉owned dir l r A B es) :
    k.lookup i=h.lookup i := by
  apply frame.outside
  intro q hq eq
  subst i
  by_cases m : q∈L
  · rw [←up.inserts] at m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    exact up.registered _ hc live
  · have member := points_of_ready ready (was hq m)
    obtain ⟨e,he,_,at_⟩ := ready.item member
    rw [up.stable _ member,←at_] at away
    exact away (List.mem_append_right _ (List.mem_map_of_mem he))

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
