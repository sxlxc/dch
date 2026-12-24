module

public import DCH.Merger.Machine.ScanPivotNativeZigRepair
import Mathlib.Tactic

/-! Physical Replace for both disjoint sources, including empty packets and retained coordinates. The proof records the precise extra scan term in the same execution as splicing, output publication and representation restoration. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def Receipt (I : Inputs) (d : Bool) (p : Point) (L skipped : List Point) :=
  (p∈L ∧ skipped=[]) ∨
    (p∉L ∧ ∃left right,I.visible=left++p::right ∧ Plan (I.replace d p L) left
      (I.report (I.replace d p L)) right skipped)

theorem receipt (ready : Ready a I dir l r A B es) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃skipped,Receipt I d p L skipped := by
  by_cases keep : p∈L
  · exact ⟨[],.inl ⟨keep,rfl⟩⟩
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice (absent ready legal keep away) legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  obtain ⟨_,path⟩ := plan legal.result dis now
  exact ⟨_,.inr ⟨keep,left,right,cut,path⟩⟩

theorem Receipt.limit (path : Receipt I d p L skipped) :
    skipped.length≤(target_).left.length+(target_).right.length := by
  rcases path with ⟨_,rfl⟩|⟨_,_,_,_,walk⟩
  · simp
  · exact le_trans (Nat.le_add_right ..) walk.limit

def algorithm (d : Bool) : Routine 10 9 := Clip.selectCall (replace repair d) repair d

theorem actual (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L skipped) (gone : p∉L) :
    ∃t es loc,(replace repair d).Runs s t (440+37*L.length+351*(fresh_).length+300*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨_,left,right,cut,plan⟩ := path.resolve_left (fun h => gone h.1)
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut repair (300+300*((fresh_).length+skipped.length))
    (fun _ _ _ _ _ _ _ snap => repair_runs snap legal (absent ready legal gone away) dis plan)
  rw [clock_closed] at run
  exact ⟨t,es,loc,run.mono (by omega) le_rfl,⟨reg,ready⟩,result⟩

theorem runs_with (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L skipped) :
    ∃t es loc,(algorithm d).Runs s t (457+37*L.length+351*(fresh_).length+300*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨t,es,loc,go,ready,result⟩ := Clip.select_runs
    (budget:=440+37*L.length+351*(fresh_).length+300*skipped.length)
    (idle:=replace repair d) (repair:=repair) initial arg root packet legal (by omega)
    (fun rep lo hi pkt eq => actual rep lo hi pkt legal away dis private_ path (by simp [eq]))
    (fun rep lo hi pkt gone _ => actual rep lo hi pkt legal away dis private_ path gone)
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,ready,result⟩

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t es loc,Receipt I d p L skipped ∧
      (algorithm d).Runs s t (457+37*L.length+351*(fresh_).length+300*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨skipped,path⟩ := receipt ready legal away dis
  obtain ⟨t,es,loc,go,ok,out⟩ := runs_with initial arg root packet legal away dis private_ path
  exact ⟨skipped,t,es,loc,path,go,ok,out⟩

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
