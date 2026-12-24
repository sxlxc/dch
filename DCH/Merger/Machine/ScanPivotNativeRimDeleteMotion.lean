module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteMaximum
import Mathlib.Tactic

/-! The terminal call pauses both banks. All ledger bounds are for this one physical execution. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open Boundary
open Rebound (charge Special pauseAll pause_live pause_cost potential)
variable {a₀ a₁ : Marks}

def Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : Marks) :=
  (¬Top I p L ∧ Rebound.Motion I d p L a b) ∨ (Top I p L ∧ b=pauseAll a)

theorem pause_active (live : Boundary.Live a₀) : Boundary.Live (pauseAll a₀) :=
  fun g => (pause_step _).2.2 (live g)

theorem Maximum.move (h : Maximum I d p L) (ok : I.Legal)
    (legal : LegalReplace I d p L) (live : Boundary.Live a₀) :
    ∃a₁,Motion I d p L a₀ a₁ ∧ Boundary.Live a₁ := by
  by_cases top : Top I p L
  · exact ⟨_,.inr ⟨top,rfl⟩,pause_active live⟩
  rcases (h.cases ok legal).resolve_left top with mode|maxD
  · exact ⟨_,.inl ⟨top,.inr ⟨mode,rfl⟩⟩,pause_active live⟩
  obtain ⟨_,step,active⟩ := maxD.move legal live
  exact ⟨_,.inl ⟨top,.inl step⟩,active⟩

theorem combined (path : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Match wallet a₀) (pass : Motion I d p L a₀ a₁) :
    Match new_ a₁ ∧
    180*k+150*j+500*charge (Special I d p L) skipped+potential target_ F new_ a₁≤
      potential I f wallet a₀+3520+2840*L.length := by
  rcases path with ⟨top,rfl,rfl,rfl,rfl,rfl⟩|⟨no,rc⟩
  · obtain ⟨_,rfl⟩ := pass.resolve_left (fun a => a.1 top)
    have cost := pause_cost (f:=f) (d:=d) (F:=spliced f p L) (p:=p) (L:=L)
      ready.legal (was_exclusive away dis) valid live
    exact ⟨pause_live _,by simp [charge,Rebound.potential];omega⟩
  exact Rebound.combined rc ready law valid legal away dis live
    (pass.resolve_right (fun a => no a.1)).2

theorem billed (e : Handoff.Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (live : Match wallet a₀) (pass : Motion I d p L a₀ a₁) :
    ∃F new_ k j skipped t es loc e' time,Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (Handoff.wide s start wallet e) (Handoff.wide t loc new_ e') time
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F ∧ Match new_ a₁ ∧
      time+potential target_ F new_ a₁≤potential I f wallet a₀+9196*(1+L.length+(fresh_).length) := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,e',path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    runs e initial valid law tab arg root packet legal away dis private_
  obtain ⟨held,fee⟩ := combined path ready law valid legal away dis live pass
  exact ⟨F,new_,k,j,skipped,t,es,loc,e',_,path,go,⟨reg,ready⟩,res,out,next_,law',fields,held,by omega⟩

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
