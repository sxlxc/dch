module

public import DCH.Merger.Machine.ScanPivotNativeDuoScreen
import Mathlib.Tactic

/-! When the edit is beyond the opposite maximum every charged skip would lie both before and after the left guard. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem no_skip (path : Trim.Receipt I d p L skipped)
    (track : Tracked I (!d) b u wallet) (ok : I.Legal) (after : u.1<p.1) :
    skipped=[] := by
  rcases path with h|⟨_,_,_,left,right,_,_,cut,walk,rfl⟩
  · exact h.2
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  have early : u∈left := by
    have old := track.high.2
    rw [cut] at old
    refine (List.mem_append.mp old).resolve_right ?_
    intro late
    rcases List.mem_cons.mp late with rfl|later
    · exact after.false
    · exact after.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ later)
  obtain ⟨v,last,le⟩ := last_ge early (List.pairwise_append.mp inc).1
  rw [List.eq_nil_iff_forall_not_mem]
  intro z hz
  obtain ⟨mem,_,live⟩ := walk.opposing _ hz
  rw [Solo.other_after] at mem
  exact (live _ last).not_ge ((track.toSpan.maximal ok mem).trans le)

def outer (d : Bool) : Routine 14 9 :=
  .seq 0 ((Peel.clearOther (!d)).code 0) ((algorithm d).bank 4)

theorem outer_runs (initial : Stored D dir l r A B I start s.heap)
    (tracked : Tracked I (!d) b u wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (after : u.1<p.1) :
    ∃F new_ t es loc,
      (outer d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_)
        (1184+357*L.length+371*(fresh_).length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧ Tracked target_ (!d) b u new_ ∧
      stock target_ (!d) u new_≤stock I (!d) u wallet+180*L.length := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨_,path⟩ := Trim.receipt ready legal away dis
  obtain rfl := no_skip path tracked ready.legal after
  obtain ⟨t,es,loc,run,at_,out,frame,law_,tab_⟩ :=
    local_call initial law tab arg root packet legal away dis private_ path
  obtain ⟨x,hit⟩ := tracked.hit
  have first := ((Peel.clearOther (!d)).sound 0 (Peel.clearOther_exec s start hit)).1
  have second := Routine.bank_runs _ (book start (Peel.solo (!d) u x)) run
  have size : (Relay.enter s start wallet).size=s.size := rfl
  have cap : (Peel.clearOther (!d)).cost≤5 := by cases d <;> decide
  have old := Peel.solo_valid tracked.valid hit
  refine ⟨_,_,t,es,loc,?_,at_,out,frame,law_,tab_,
    retained ready.legal tracked (was_exclusive away dis) legal after hit⟩
  unfold Relay.enter
  rw [agree old out.stable]
  exact (Routine.seq_runs 0 first second).mono (by simp;omega) (by omega)

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
