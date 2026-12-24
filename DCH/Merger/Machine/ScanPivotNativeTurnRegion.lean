module

public import DCH.Merger.Machine.ScanPivotNativeTurnProtect
import Mathlib.Tactic

/-! One potential pays both for moving over successive guards and for leaving an isolated vertex in a separate interval. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

namespace Full
open Glide

def Regional (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  Region.Flexible I d p L ∨ Isolated I d p L

def potential (I : Inputs) (d : Bool) (f : Mate) := 2*Region.potential I d f

theorem potential_le : potential I d f≤1240*(I.side (!d)).length := by
  have bound := Region.cap (I:=I) (d:=d) (f:=f)
  unfold potential
  omega

theorem Regional.paid (pass : Regional I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+potential target_ d F≤potential I d f+1240+150*(fresh_).length := by
  unfold potential
  have off := was_exclusive away dis
  rcases pass with (⟨left,right,y,win,rule⟩|⟨left,right,alone⟩)|isolated
  · have standard := path_.same win.cut win.high away dis
    have use_ : Region.Flexible I d p L := Or.inl ⟨left,right,y,win,rule⟩
    have bill := use_.paid ready old next legal away dis standard
    omega
  · have single : Region.Single I d p L := by
      intro z m own
      exact False.elim (distinct dis own (by rw [Solo.other_after];exact alone.sibling m) rfl)
    rcases path_.single single away dis with ordinary|⟨rfl,le,bill⟩
    · have use_ := alone.paid ready old legal away dis ordinary
      omega
    · have gap : Gap I d p L left right := ⟨alone.cut,alone.initial,alone.final_,alone.gone,
        legal,absent ready legal alone.gone away,away,off⟩
      have cost := gap.nonincrease single ready.legal old dis
      omega
  · obtain ⟨rfl,le,bill⟩ := path_.isolated isolated away dis
    obtain ⟨left,right,b,y,cut,low,own,high,gone,one⟩ := isolated
    have gap : Gap I d p L left (y::right) := ⟨cut,by simpa [low] using own,by simpa using high,
      gone,legal,absent ready legal gone away,away,off⟩
    have cost := gap.nonincrease one ready.legal old dis
    omega

end Full

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
