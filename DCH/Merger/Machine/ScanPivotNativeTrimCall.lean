module

public import DCH.Merger.Machine.ScanPivotNativeTrimEdit
public import DCH.Merger.Machine.ScanPivotNativeZigCall
import Mathlib.Tactic

/-! An unrestricted disjoint-source Replace with an independently bounded charge. Every extra step in the receipt is a distinct point on the unchanged input, outside the report. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

def Receipt (I : Inputs) (d : Bool) (p : Point) (L skipped : List Point) :=
  (p∈L ∧ skipped=[]) ∨
    (p∉L ∧ ∃U V left right rest,Tie.Cut I d p L U V ∧ I.visible=left++p::right ∧
      Survey (I.replace d p L) d U L V left (I.report (I.replace d p L)) right rest ∧
      skipped=due (I.replace d p L) d rest)

theorem receipt (ready : Ready a I dir l r A B es) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃skipped,Receipt I d p L skipped := by
  by_cases keep : p∈L
  · exact ⟨[],.inl ⟨keep,rfl⟩⟩
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice (absent ready legal keep away) legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  obtain ⟨U,V,piece⟩ := Tie.split ready.legal legal keep
  obtain ⟨rest,path⟩ := survey ready.legal legal dis piece cut now
  exact ⟨_,.inr ⟨keep,U,V,left,right,rest,piece,cut,path,rfl⟩⟩

theorem Receipt.bound (path : Receipt I d p L skipped) :
    skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀q∈skipped,q∉fresh_ := by
  rcases path with ⟨_,rfl⟩|⟨_,U,V,left,right,rest,_,_,walk,rfl⟩
  · simp
  · have eq : (target_).side (!d)=I.side (!d) := by cases d <;>rfl
    exact ⟨walk.unique.filter _,fun _ h => eq ▸ (walk.opposing _ h).1,
      fun _ h => (walk.opposing _ h).2.1⟩

theorem Receipt.limit (path : Receipt I d p L skipped) :
    skipped.length≤(I.side (!d)).length :=
  List.Nodup.length_le_of_subset path.bound.1 path.bound.2.1

def algorithm (d : Bool) : Routine 10 9 := Clip.selectCall (replace (rebuild d) d) (rebuild d) d

theorem actual (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L skipped) (gone : p∉L) :
    ∃t es loc,(replace (rebuild d) d).Runs s t (1140+357*L.length+371*(fresh_).length+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨_,U,V,left,right,extra,view,cut,plan,rfl⟩ := path.resolve_left (fun h => gone h.1)
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut view plan
  exact ⟨t,es,loc,run,⟨reg,ready⟩,result⟩

theorem runs_with (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L skipped) :
    ∃t es loc,(algorithm d).Runs s t (1157+357*L.length+371*(fresh_).length+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨t,es,loc,go,ready,result⟩ := Clip.select_runs
    (budget:=1140+357*L.length+371*(fresh_).length+320*skipped.length)
    (idle:=replace (rebuild d) d) (repair:=rebuild d) initial arg root packet legal (by omega)
    (fun rep lo hi pkt eq => actual rep lo hi pkt legal away dis private_ path (by simp [eq]))
    (fun rep lo hi pkt gone _ => actual rep lo hi pkt legal away dis private_ path gone)
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,ready,result⟩

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t es loc,Receipt I d p L skipped ∧
      (algorithm d).Runs s t (1157+357*L.length+371*(fresh_).length+320*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨skipped,path⟩ := receipt ready legal away dis
  obtain ⟨t,es,loc,go,ok,out⟩ := runs_with initial arg root packet legal away dis private_ path
  exact ⟨skipped,t,es,loc,path,go,ok,out⟩


end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
