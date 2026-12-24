module

public import DCH.Merger.Machine.ScanPivotNativeHandoffStore
import Mathlib.Tactic

/-! The PM moves the other side’s guard past a retired pivot. The surviving predecessor is the first probe. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def repair (d : Bool) : Routine 16 9 :=
  .seq 0 (setup.code 0) (.seq 0 (((Glide.ahead d).bank 4).bank 2) ((finish d).code 0))

theorem repair_runs (ok : I.Legal) (h : Exit I d p u y) (legal : LegalReplace I d p L)
    (post : Stored D dir l r A B target_ loc s.heap) :
    ∃R j t,Climb target_ d y u R j ∧
      (repair d).Runs (wide s loc empty (saved loc u y))
        (wide t loc (renew empty (!d) y (target R y)) (saved loc u y))
        (810+150*L.length) s.size ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 := by
  obtain ⟨hu,hy⟩ := h.after legal
  obtain ⟨P,Q,cut⟩ := List.append_of_mem hu.1
  obtain ⟨R,j,path⟩ := Glide.climb (y:=y) cut
  obtain ⟨reg,v⟩ := post.1.index
  have st : Staged ⟨reg,s.heap⟩ target_ dir l r A B loc (target_).visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have args : Glide.State (staged s loc u y) loc u y (some u) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨t,run,eq,hold,arr⟩ := (Glide.Route.climb (h.lower legal).below path).runs
    (s:=staged s loc u y) st rfl hy.2 args (by simpa using hu.1)
  have mid := Routine.bank_runs _ (saved loc u y) (Routine.bank_runs _ (book loc empty) run)
  have last := ((finish d).sound 0 (finish_exec (saved loc u y) d arr (endpoint path))).1
  have first := (setup.sound 0 (setup_exec s loc u y)).1
  have fee (d : Bool) : setup.cost+(finish d).cost≤25 := by cases d <;> decide
  specialize fee d
  have pay := (h.climb_bound legal ok path).1
  have size : t.size=s.size := congrArg Finset.card (congrArg Finmap.keys eq)
  refine ⟨R,j,_,path,(Routine.seq_runs 0 first (Routine.seq_runs 0 mid last)).mono
    (by omega) ?_,eq,hold.far_⟩
  change max s.size (max s.size t.size)≤s.size
  simp [size]

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
