module

public import DCH.Merger.Machine.ScanPivotNativeHotDirect
import Mathlib.Tactic

/-! Record that a successful scan before the intervening opposing point is erased leaves a contact distinct from that point. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Prime (I : Inputs) (d : Bool) (p y b : Point) :=
  ∃left right,I.visible=left++p::y::right ∧ y∈I.side d ∧
    b∈BridgeCode.mixed I left.getLast? p ∧ ¬Chord I d p left (y::right)

theorem Prime.produced (prime : Prime I d p y b)
    (gone : p∉L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (run : Bypass.Receipt I d p L f F j skipped) :
    Public target_ d y ∧ Memo.Active F y ∧ F y≠some b := by
  obtain ⟨left,right,cut,own,low,off⟩ := prime
  have ne : y≠p := fun eq => (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne'
    (congrArg Prod.fst eq)
  have vis := (advance_guard cut (show y∈(y::right).head? from rfl)).1
  have high : Public target_ d y := ⟨keep_side own ne,legal.survivors vis ne⟩
  have ex := was_exclusive away dis
  have no : F y≠some b := by
    intro pair
    have cap := (Anchor.contact ex legal.present cut low).2
    have lt := cap.1.trans (advance_guard cut (show y∈(y::right).head? from rfl)).2
    obtain ⟨g,side,self|contact⟩ :=
      next.cap _ (upperVertices_subset _ (mem_upperChain.mp high.2)) _ pair lt.le
    · exact lt.ne (congrArg Prod.fst self.1)
    · have eq : g=(!d) := by rw [←unique_owner dis side high.1];simp
      subst g
      rw [Solo.other_after] at contact
      exact off ⟨y,rfl,own,b,low,contact.2⟩
  cases run with
  | chord pos plan =>
    obtain ⟨rfl,rfl⟩ := same_position cut pos
    exact False.elim (off plan)
  | standard _ _ path =>
    obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path.same cut own away dis
    obtain ⟨rfl,rfl⟩ := same_position cut eq
    obtain ⟨mid,_,guards⟩ := move.sweep old ready.legal legal.present ex cut
    have active := (guards y rfl own).1
    obtain ⟨_,U,V,P,Q,piece,where_,survey⟩ := plan.resolve_left (fun m => gone m.1)
    obtain ⟨rfl,rfl⟩ := same_position cut where_
    have on := active_after ready.legal legal gone mid dis away own ne active
    have eq := (survey.traced (split_after piece) on high.1).1
    exact ⟨high,eq ▸ on,no⟩

theorem preserve (m : Public I (!d) y) (active : Memo.Active f y) (exclude : f y≠some p)
    (alone : Alone I d p L left right) (old : Law I f) (ok : I.Legal)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (run : Bypass.Receipt I d p L f F j skipped) :
    Memo.Active F y := by
  have off := was_exclusive away dis
  have final : F=spliced f p L := by
    cases run with
    | chord => exact ite_eq_right alone.gone
    | standard _ _ path =>
      have single : Region.Single I d p L := by
        intro z h own
        exact False.elim (distinct dis own (by rw [Solo.other_after];exact alone.sibling h) rfl)
      rcases path.single single away dis with orig|res
      · exact (alone.path off orig).1
      · exact res.1
  subst F
  obtain ⟨x,hit,lt⟩ := active
  have ne := visible_away off legal.present m
  have nx : x≠p := fun eq => exclude (eq ▸ hit)
  have keep := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) hit ne nx
  have skip := fresh ok legal alone.gone dis (upperVertices_subset _ (mem_upperChain.mp m.2))
  exact ⟨x,by simp [spliced,skip,keep],lt⟩

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
