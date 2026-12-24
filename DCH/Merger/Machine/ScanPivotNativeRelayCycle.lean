module

public import DCH.Merger.Machine.ScanPivotNativeRelaySave
import Mathlib.Tactic

/-! A finger is kept even if the opposite search evicts its old mate. While the right neighbor has the edited color, the former pivot cannot be the idle finger's contact. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

theorem Saved.survives (path : Saved I d right f wallet new_) (valid : Valid I wallet)
    (law : Law I f) (off : exclusive I) (legal : LegalReplace I d p L)
    (cut : I.visible=left++p::right) : Valid I new_ ∧ Valid target_ new_ := by
  cases path with
  | end_ => exact ⟨Valid.empty,Valid.empty⟩
  | @next y x pos high hit le =>
    obtain ⟨tail_,rfl⟩ := List.head?_eq_some_iff.mp pos
    have vy := (advance_guard cut pos).1
    have hy := upperVertices_subset _ (mem_upperChain.mp vy)
    have hx := (law.close _ hy _ hit).1
    have rel := law.cap _ hy _ hit le
    refine ⟨?_,valid.renew off legal cut high rel hx⟩
    intro g u q eq
    by_cases side : g=d
    · subst g
      obtain ⟨rfl,rfl⟩ : y=u ∧ x=q := by simpa [renew] using eq
      exact ⟨⟨high,vy⟩,rel,hx⟩
    · exact valid g u q (by simpa [renew,side] using eq)

def cycle (d : Bool) : Routine 14 9 := .seq 0 (replay d)
  (.seq 0 ((Anchor.prepass d).bank 4) (save d))

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (j : ℕ) (skipped : List Point) :=
  ∃left right M j₁ j₂,I.visible=left++p::right ∧ Anchor.Move I d p left right (revive f wallet d) M j₁ ∧
    Saved I d right M wallet new_ ∧ Swing.Receipt I d p L M F j₂ skipped ∧ j=j₁+j₂

theorem Receipt.anchor (path : Receipt I d p L f wallet F new_ j skipped) :
    Anchor.Receipt I d p L (revive f wallet d) F j skipped := by
  obtain ⟨_,_,_,_,_,eq,mv,_,plan,rfl⟩ := path
  exact ⟨_,_,_,_,_,eq,mv,plan,rfl⟩

theorem receipt (ready : Ready a I dir l r A B es) (law : Law I f)
    (valid : Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃F new_ j skipped,Receipt I d p L f wallet F new_ j skipped := by
  obtain ⟨F,j,skipped,left,right,M,j₁,j₂,cut,mv,plan,rfl⟩ :=
    Anchor.receipt ready (valid.law law) legal away dis
  by_cases h : Same I d right
  · obtain ⟨y,pos,high⟩ := h
    obtain ⟨⟨x,hit,le⟩,_⟩ := (mv.sweep (valid.law law) ready.legal legal.present
      (was_exclusive away dis) cut).2.2 y pos high
    exact ⟨_,_,_,_,_,_,_,_,_,cut,mv,.next pos high hit le,plan,rfl⟩
  · exact ⟨_,_,_,_,_,_,_,_,_,cut,mv,.end_ h,plan,rfl⟩

theorem cycle_runs (init : Stored D dir l r A B I loc s.heap) (valid : Valid I wallet)
    (old : Law I f) (tab : Table s.heap I loc f) (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (off : exclusive I) (hp : p∈I.side d) (cut : I.visible=left++p::right)
    (mv : Anchor.Move I d p left right (revive f wallet d) F j)
    (path : Saved I d right F wallet new_) :
    ∃t,(cycle d).Runs (enter s loc wallet) (enter t loc new_) (455+150*j) s.size ∧
      Installed s t I loc F := by
  obtain ⟨b,first,h⟩ := replay_runs s d valid old tab
  obtain ⟨c,body,r⟩ := mv.runs (h.frame.stored init) (valid.law old) h.table (h.pivot_.trans arg)
    (h.root.trans root) hp off cut
  have change := h.frame.trans r.frame
  obtain ⟨t,last,eq,keep,pkt,dir_⟩ := save_runs (change.stored init) r.table
    (r.pivot_.trans (h.pivot_.trans arg)) cut path
  have run := Routine.seq_runs 0 first (Routine.seq_runs 0 (Routine.bank_runs _ (book loc wallet) body) last)
  have sb : b.size=s.size := congrArg Finset.card h.frame.size
  have sc : c.size=s.size := congrArg Finset.card change.size
  exact ⟨t,run.mono (by omega) (by simp [sb,sc]),keep.trans (r.pivot_.trans h.pivot_),
    pkt.trans (r.packet.trans h.packet),dir_.trans (r.root.trans h.root),eq ▸ change,eq ▸ r.table⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
