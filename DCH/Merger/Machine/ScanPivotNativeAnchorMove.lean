module

public import DCH.Merger.Machine.ScanPivotNativeAnchorCommit
import Mathlib.Tactic

/-! Execute the guarded search and retain its lower-bound rank from the old bridge. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}
def prepass (d : Bool) : Routine 10 9 :=
  .seq 0 ((inspectRight d).code 0) (.branch (.equal 2 3) Tangent.halt (commit (!d)))

inductive Move (I : Inputs) (d : Bool) (p : Point) (left right : List Point) (f : Mate) :
    Mate → ℕ → Prop
  | still (other : ¬Same I d right) : Move I d p left right f f 0
  | glide {y : Point} {R : List Point} {j : ℕ} (at_ : y∈right.head?) (side : y∈I.side d)
      (path : Glide.Route I (!d) y (cursor (seeded I f left p) p y (I.side (!d))) R j) :
      Move I d p left right f (enroll f (target R y) y) j

theorem choose_move (law : Law I f) (hp : p∈I.side d) (dis : exclusive I)
    (cut : I.visible=left++p::right) : ∃F j,Move I d p left right f F j := by
  by_cases next_ : Same I d right
  · obtain ⟨y,at_,side⟩ := next_
    have vp : p∈I.visible := by simp [cut]
    have ⟨vy,lt⟩ := advance_guard cut at_
    obtain ⟨_,_,path⟩ := Glide.route (prepare dis law hp side cut vp vy lt)
    exact ⟨_,_,.glide at_ side path⟩
  · exact ⟨_,_,.still next_⟩

theorem Move.runs (move : Move I d p left right f F j)
    (init : Stored D dir l r A B I loc s.heap) (law : Law I f) (tab : Table s.heap I loc f)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right) :
    ∃t,(prepass d).Runs s t (350+150*j) s.size ∧ Installed s t I loc F := by
  obtain ⟨b,ev,eq,keep,pkt,dir_,next_,flag⟩ := inspectRight_exec d init arg cut
  have age : b.size=s.size := by simp [Store.size,eq]
  have fee : (inspectRight d).cost≤28 := by cases d <;> decide
  have go := ((inspectRight d).sound 0 ev).1
  cases move with
  | still other =>
    rw [decide_eq_true other] at flag
    have tiny : Tangent.halt.Runs b b 0 b.size := ((.skip : Small).sound 0 (s:=b) (t:=b) rfl).1
    have act := Routine.branch_runs (Q:=commit (!d)) flag tiny
    exact ⟨b,(Routine.seq_runs 0 go act).mono (by omega) (by simp [age]),keep,pkt,dir_,
      eq ▸ Writes.refl _,eq ▸ tab⟩
  | @glide y R j at_ side path =>
    obtain ⟨reg,v⟩ := init.1.index
    have st : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
      ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
        v.privateHeaders,v.refs,fun _ _ => id⟩
    have vp : p∈I.visible := by simp [cut]
    have ⟨vy,lt⟩ := advance_guard cut at_
    rw [decide_eq_false (not_not.mpr (show Same I d right from ⟨_,at_,side⟩))] at flag
    have high : b.reg 4=.ptr (loc y) := by rw [next_,show right.head?=some y from at_];rfl
    have link : FingerTree.Code.read s.heap (loc p) 5=some (Publish.encode loc (mixed I left.getLast? p)) :=
      incoming_iff.mp init.1.bridges _ _ _ cut
    have ne : y≠p := fun id => lt.ne' (congrArg Prod.fst id)
    obtain ⟨t,body,out⟩ := commit_runs st eq law (eq ▸ tab) (keep.trans arg) (dir_.trans root) high vp vy
      cut ne link (prepare dis law hp side cut vp vy lt) path
    have act := Routine.branch_runs (P:=Tangent.halt) flag body
    exact ⟨t,(Routine.seq_runs 0 go act).mono (by omega) (by simp [age]),out.pivot_.trans keep,
      out.packet.trans pkt,out.root.trans dir_,eq ▸ out.frame,out.table⟩


theorem Move.sweep (move : Move I d p left right f F j)
    (law : Law I f) (ok : I.Legal) (hp : p∈I.side d) (dis : exclusive I)
    (cut : I.visible=left++p::right) :
    Law I F ∧ j≤(I.side (!d)).length ∧
    ∀y∈right.head?,y∈I.side d →
      Memo.Active F y ∧ j+rank (seeded I f left p) p (I.side (!d))≤rank F y (I.side (!d)) ∧
      j+rank f y (I.side (!d))≤rank F y (I.side (!d)) := by
  cases move with
  | still other => exact ⟨law,Nat.zero_le _,fun _ h m => False.elim (other ⟨_,h,m⟩)⟩
  | @glide y R j at_ side path =>
    have vp : p∈I.visible := by simp [cut]
    have ⟨vy,lt⟩ := advance_guard cut at_
    have init := prepare dis law hp side cut vp vy lt
    obtain ⟨head_,prev,base⟩ := path.support vy ok init rfl
    have hy := upperVertices_subset _ (mem_upperChain.mp vy)
    have hx : target R y∈I.points := by
      unfold target
      cases eq : R.getLast? with
      | none => exact hy
      | some x => exact Tangent.side_subset _ _ (List.mem_toFinset.mpr (head_.members (List.mem_of_getLast? eq)))
    have own : y∈I.side (!(!d)) := by simpa using side
    have chosen : Hit I (!d) y (enroll f (target R y) y) R :=
      ⟨by unfold enroll;split;exact congrArg some (by assumption);simp,head_⟩
    rw [←rank_of_hit ok chosen] at prev base
    refine ⟨law.enroll hx hy (head_.directed own),le_trans (Nat.le_add_right _ _)
      (le_trans prev rank_le),?_⟩
    intro z pos _
    have eq : y=z := Option.some.inj ((show right.head?=some y from at_).symm.trans pos)
    subst z
    have ne : y≠p := fun id => lt.ne' (congrArg Prod.fst id)
    unfold rank at base
    rw [seeded_y ne] at base
    exact ⟨chosen.active own,prev,base⟩


end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
