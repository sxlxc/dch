module

public import DCH.Merger.Machine.ScanPivotNativeMarchRepair
import Mathlib.Tactic

/-! Physical Replace on either input side for a possibly clipped packet followed by a homogeneous report suffix. The machine discovers the joining tangent from local predecessor links. No auxiliary rows are allocated. -/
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

namespace March
variable {x y z q : Point} {edge prior : Option Point} {P mid seen : List Point} {t : Local}

theorem nonempty_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (ne : L≠[]) (ok : Allowed I target_ p L) :
    ∃t es loc,(replace (repair d) d).Runs s t (420+287*L.length+377*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut (repair d) (280+250*L.length+326*(fresh_).length)
    (fun _ _ _ _ _ _ u snap => choose_runs u snap ready.legal legal gone
      (absent ready legal gone away) dis ne ok)
  rw [clock_closed] at run
  exact ⟨t,es,loc,run.mono (by omega) le_rfl,⟨reg,ready⟩,result⟩

def algorithm (d : Bool) : Routine 10 9 := Clip.main (repair d) d

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (shape : p∉L → Allowed I target_ p L) :
    ∃t es loc,(algorithm d).Runs s t (437+287*L.length+377*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨t,es,loc,go,ready,result⟩ := Clip.main_runs (budget:=420+287*L.length+377*(fresh_).length)
    (repair:=repair d) initial arg root packet legal away dis private_ (by omega)
    (fun eq => by subst L; exact empty_packet legal (shape (by simp)))
    (fun rep lo hi pkt keep ne => nonempty_runs rep lo hi pkt legal keep away dis private_ ne (shape keep))
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,ready,result⟩

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
