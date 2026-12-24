module

public import DCH.Merger.Machine.ScanPivotNativeHandoffReserve
import Mathlib.Tactic

/-! Local bounds for an ordinary guard and the opposite guard installed by the postpass. -/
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

variable {o o' c c' : Spot}

structure Invoice (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) (o c o' c' : Spot) : Prop where
  here : Matches new_ d o'
  there : Matches new_ (!d) c'
  spent : 180*k+150*j+320*skipped.length+reserve (I.replace d p L) F new_ d o'≤
    reserve I f wallet d o+1310
  retained : reserve (I.replace d p L) F new_ (!d) c'≤reserve I f wallet (!d) c+450+1420*L.length

theorem ordinary (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (active : Matches wallet d o) (idle : Matches wallet (!d) c) (pass : Enter I d left y o) :
    Invoice I d p L f wallet F new_ k j skipped o c (.vertex y) c := by
  have no : ¬Trigger I d left (y::right) := fun h' => h'.1 ⟨_,rfl,h.1⟩
  have path := rc.regular_of (was_exclusive away dis) cut no
  have next : Next I d p y := ⟨h.1,_,_,cut⟩
  have kept := path.other next
  obtain ⟨held,direct⟩ := returning path ready old valid legal away dis cut h active pass
  have live : o≠.done := by rintro rfl;rcases pass with b|⟨_,e,_⟩;exact b;cases e
  refine ⟨held,idle.same kept,pay (fun _ => live) direct,hold id ?_⟩
  obtain ⟨_,_,M,pos,app,rest⟩ := path
  have mid := app.valid valid ready.legal pos
  have track : Tracked M (!d) c := fun u eq => by rw [app.other];exact idle.held _ eq
  have bound := (rest.idle ready.legal mid legal away dis track (.inr ⟨_,next⟩)).2
  simp only [revive,app.other] at bound ⊢
  omega

theorem transfer (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=(left++[u])++p::y::right) (low : u∈I.side d) (high : y∈I.side (!d))
    (active : Matches wallet d o) (idle : Matches wallet (!d) c)
    (from_ : Stride.Origin I d (left++[u]) y o) (pass : Returning p y c) :
    Invoice I d p L f wallet F new_ k j skipped o c (.across y) (.vertex y) := by
  have h : Exit I d p u y := ⟨low,high,_,_,by simpa using cut⟩
  have off := was_exclusive away dis
  obtain ⟨step,R,a,walk,rfl⟩ := rc.exit_of off h
  obtain ⟨_,rfl,plan⟩ := clear step cut (h.on off cut).1
  have charge := (plan.leave ready old valid legal away dis cut high active.held from_).2
  have live : o≠.done := by rintro rfl;exact from_
  refine ⟨by simp [Matches,renew,empty],⟨target R y,by simp [renew]⟩,pay (fun _ => live) ?_,
    hold (fun _ => by rintro rfl;exact pass) (h.idle ready.legal off legal walk valid idle.held pass)⟩
  simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte] at charge ⊢
  omega

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
