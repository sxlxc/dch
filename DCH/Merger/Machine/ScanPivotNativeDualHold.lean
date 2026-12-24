module

public import DCH.Merger.Machine.ScanPivotNativeDualGuard
import Mathlib.Tactic

/-! Follow the opposing certificate through the actual enrollment, detachment, packet insertion and second scan, on either edited side. -/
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

namespace Zig.Dual
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Open (I : Inputs) (d : Bool) (p u : Point) :=
  Protected I (!d) u ∧ ∃y,Next I d p y ∧ Protected I d y

theorem hold (ready : Ready a I dir l r A B es)
    (old : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (path : Anchor.Receipt I d p L f F j skipped)
    (open_ : Open I d p u) (seen : x∈prior f u) : F u=f u := by
  obtain ⟨idle_,y,⟨high,left,right,cut⟩,next⟩ := open_
  have off := was_exclusive away dis
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  obtain ⟨mid,_,guards⟩ := move.sweep old ready.legal legal.present off cut
  obtain ⟨on,_,_⟩ := guards y rfl high
  have same : M u=f u := by
    cases move with
    | still wrong => exact False.elim (wrong ⟨_,rfl,high⟩)
    | @glide z R _ at_ _ _ =>
      obtain rfl : y=z := Option.some.inj at_
      have loc : enroll f (target R y) y y=some (target R y) := by
        unfold enroll;split;exact congrArg some (by assumption);simp
      obtain ⟨v,link,le⟩ := on
      obtain rfl := Option.some.inj ((show _=some v from link).symm.trans loc)
      exact rank_enroll idle_ next off old mid loc le seen
  rcases plan with ⟨_,rfl,_⟩|⟨gone,U,V,P,Q,piece,where_,process⟩
  · exact same
  obtain ⟨rfl,rfl⟩ := same_position cut where_
  have stay : y≠p := fun eq => (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne'
    (congrArg Prod.fst eq)
  have hit := active_after ready.legal legal gone mid dis away high stay on
  have eq := (process.traced (Trim.split_after piece) hit (keep_side high stay)).1
  subst F
  have safe := (prev cut legal.present high).off off old idle_.1 idle_.visible seen
  have link : f u=some x := (asc seen).1
  have actual := detach_keeps mid (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
    (same.trans link) (Ne.symm (distinct off legal.present idle_.1)) safe
  have out := fresh ready.legal legal gone dis (upperVertices_subset _ (mem_upperChain.mp idle_.visible))
  simp [spliced,out,actual,link]

theorem marked (ok : I.Legal) (legal : LegalReplace I d p L)
    (same : ∀x∈prior f u,F u=f u) :
    rank f u (I.side d) ≤ rank F u ((target_).side d) + 1 := by
  cases eq : prior f u with
  | none => simp [rank,eq]
  | some x =>
    have kept : prior F u=some x := by simpa only [prior,same x eq] using eq
    simp only [rank,eq,kept,Option.map_some,Option.getD_some]
    by_cases old : p∈L
    · have one := Solo.retain_one ok legal old
      have id_ (xs : List Point) : splice p [p] xs=xs := by
        induction xs with
        | nil => rfl
        | cons z zs ih => by_cases m : z=p <;> simp [splice,m,ih]
      rw [Solo.side_after,one,id_]
      omega
    obtain ⟨U,V,part⟩ := Tie.split ok legal old
    rw [part.old,part.after]
    by_cases lt : p.1<x.1 <;> simp [prefixLen,lt] <;> omega

end Zig.Dual

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
