module

public import DCH.Merger.Machine.ScanPivotNativeSplitEdit
import Mathlib.Tactic

/-! Public call for arbitrary packets with a single switch to the other input in the local output. -/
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

namespace Zig.Split
open March Trim
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def algorithm (d : Bool) : Routine 10 9 := Clip.selectCall (replace (rebuild d) d) (rebuild d) d

theorem actual_owned (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (allowed : Allows I d p L) (gone : p∉L) :
    ∃t es loc,(replace (rebuild d) d).Runs s t (1190+377*L.length+391*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨_,path⟩ := Trim.receipt ready legal away dis
  obtain ⟨_,U,V,left,right,extra,view,cut,plan,_⟩ := path.resolve_left (fun h => gone h.1)
  obtain ⟨t,loc,run,result⟩ := end_owned initial ready rfl align_ arg root packet legal gone away
    dis private_ cut view allowed plan
  exact ⟨t,es,loc,run,⟨reg,ready⟩,result⟩

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (allowed : Allows I d p L) :
    ∃t es loc,(algorithm d).Runs s t (1207+377*L.length+391*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨t,es,loc,go,ready,result⟩ := Clip.select_owned
    (budget:=1190+377*L.length+391*(fresh_).length)
    (idle:=replace (rebuild d) d) (repair:=rebuild d) initial arg root packet legal (by omega)
    (fun rep lo hi pkt eq => actual_owned rep lo hi pkt legal away dis private_ allowed (by simp [eq]))
    (fun rep lo hi pkt gone _ => actual_owned rep lo hi pkt legal away dis private_ allowed gone)
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,ready,result⟩

end Zig.Split

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
