module

public import DCH.Merger.Machine.ScanPivotNativeStrideRun
import Mathlib.Tactic

/-! Prepass and bank maintenance. The two searches and their skipped records remain metered even without a favorable order. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}
def cycle (d : Bool) : Routine 14 9 := .seq 0 (replay d)
  (.seq 0 (Stride.prepass d) (save d))

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (j : ℕ) (skipped : List Point) :=
  ∃left right M j₁ j₂,I.visible=left++p::right ∧ Move I d p left right (revive f wallet d) wallet M j₁ ∧
    Relay.Saved I d right M wallet new_ ∧ Swing.Receipt I d p L M F j₂ skipped ∧ j=j₁+j₂

theorem Receipt.bound (path : Receipt I d p L f wallet F new_ j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀x∈skipped,x∉fresh_ := by
  obtain ⟨_,_,_,_,_,cut,mv,_,plan,rfl⟩ := path
  have a := (mv.active (valid.law old) valid ok legal.present (was_exclusive away dis) cut).2.1
  have b := plan.probes
  exact ⟨by omega,plan.bound⟩

theorem receipt (ready : Ready a I dir l r A B es) (law : Law I f)
    (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃F new_ j skipped,Receipt I d p L f wallet F new_ j skipped := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have old := was_exclusive away dis
  obtain ⟨M,j₁,mv⟩ := choose (valid.law (d:=d) law) valid legal.present old cut
  have mid := mv.active (valid.law law) valid ready.legal legal.present old cut
  obtain ⟨F,j₂,skipped,plan⟩ := Swing.receipt ready mid.1 legal away dis
  by_cases h : Same I d right
  · obtain ⟨y,pos,high⟩ := h
    obtain ⟨x,hit,le⟩ := mid.2.2 y pos high
    exact ⟨_,_,_,_,_,_,_,_,_,cut,mv,.next pos high hit le,plan,rfl⟩
  · exact ⟨_,_,_,_,_,_,_,_,_,cut,mv,.end_ h,plan,rfl⟩

theorem cycle_runs (init : Stored D dir l r A B I loc s.heap) (valid : Relay.Valid I wallet)
    (old : Law I f) (tab : Table s.heap I loc f) (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (off : exclusive I) (hp : p∈I.side d) (cut : I.visible=left++p::right)
    (mv : Move I d p left right (revive f wallet d) wallet F j)
    (path : Relay.Saved I d right F wallet new_) :
    ∃t,(cycle d).Runs (Relay.enter s loc wallet) (Relay.enter t loc new_) (527+150*j) s.size ∧
      Installed s t I loc F := by
  obtain ⟨b,first,h⟩ := replay_runs s d valid old tab
  obtain ⟨c,body,r⟩ := mv.runs valid (h.frame.stored init) (valid.law old) h.table (h.pivot_.trans arg)
    (h.root.trans root) hp off cut
  have change := h.frame.trans r.frame
  obtain ⟨t,last,eq,keep,pkt,dir_⟩ := save_runs (change.stored init) r.table
    (r.pivot_.trans (h.pivot_.trans arg)) cut path
  have run := Routine.seq_runs 0 first (Routine.seq_runs 0 body last)
  have sb : b.size=s.size := congrArg Finset.card h.frame.size
  have sc : c.size=s.size := congrArg Finset.card change.size
  exact ⟨t,run.mono (by omega) (by simp [sb,sc]),keep.trans (r.pivot_.trans h.pivot_),
    pkt.trans (r.packet.trans h.packet),dir_.trans (r.root.trans h.root),eq ▸ change,eq ▸ r.table⟩

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
