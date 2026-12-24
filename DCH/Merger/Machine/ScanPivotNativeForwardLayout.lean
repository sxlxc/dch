module

public import DCH.Merger.Machine.ScanPivotNativeForwardWire
import Mathlib.Tactic

/-! Select forward search from the two surviving guard handles and recover its initial candidate interval from the edited slab. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {Z C : List Point}

def Gate (I : Inputs) (d : Bool) (left right : List Point) :=
  (∃b∈left.getLast?,b∈I.side (!d)) ∧ (∀y∈right.head?,y∈I.side d)

def Allows (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  p∉L → ∀left right,I.visible=left++p::right →
    Split.Ordered (I.replace d p L) (if Gate I d left right then !d else d)
      (editedEnds I (I.replace d p L) right)

theorem divide (order : Split.Ordered J (!d) P) (pub : P⊆J.visible) :
    ∃W Z,P=W++Z ∧ (∀q∈W,q∈J.side (!d)) ∧ ∀q∈Z,q∈J.side d := by
  induction P with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons x xs ih =>
    by_cases own : x∈J.side (!d)
    · obtain ⟨W,Z,rfl,first,rest⟩ := ih (List.pairwise_cons.mp order).2
        (fun _ m => pub (List.mem_cons_of_mem _ m))
      exact ⟨x::W,Z,rfl,by simp [own];exact fun _ _ => first _,rest⟩
    refine ⟨[],x::xs,rfl,by simp,?_⟩
    intro y hy
    have no : y∉J.side (!d) := by
      rcases List.mem_cons.mp hy with rfl|later
      · exact own
      exact fun h => own ((List.pairwise_cons.mp order).1 y later h)
    have mem := upperVertices_subset _ (mem_upperChain.mp (pub hy))
    rw [←side_union _ d] at mem
    exact List.mem_toFinset.mp ((Finset.mem_union.mp mem).resolve_right (fun h => no (List.mem_toFinset.mp h)))

theorem arrange (ok : I.Legal) (legal : LegalReplace I d p L) (dis : exclusive target_)
    (cut : I.visible=left++p::right) (view : Tie.Cut I d p L U V)
    (current : (target_).visible=left++fresh_++right)
    (gate : Gate I d left right)
    (order : Split.Ordered target_ (!d) (editedEnds I target_ right)) :
    ∃b W Z C R,left.getLast?=some b ∧ editedEnds I target_ right=W++Z ∧
      Site target_ d b W Z C R ∧ U.getLast?.toList++L++V=C++R ∧
      W.length≤(fresh_).length ∧ C.length≤2+L.length := by
  obtain ⟨⟨b,prior,own⟩,side⟩ := gate
  have full : (target_).visible=left++editedEnds I target_ right++right.tail := by
    simp only [current,editedEnds,List.append_assoc,split_first]
  have sub : editedEnds I target_ right⊆(target_).visible := fun _ hz =>
    full ▸ List.mem_append_left _ (List.mem_append_right _ hz)
  obtain ⟨W,Z,packet,initial,later⟩ := divide order sub
  have no : ∀q∈right.head?,q∉W := by
    intro q mem hit
    have lt := (Glide.advance_guard cut mem).2
    have public_ := Memo.keep_side (d:=d) (L:=L) (side _ mem)
      (fun eq : q=p => lt.ne' (congrArg Prod.fst eq))
    exact distinct dis public_ (initial _ hit) rfl
  have bound : W.length≤(fresh_).length := by
    have le := congrArg List.length packet
    simp only [editedEnds,List.length_append] at le
    cases hr : right.head? with
    | none => simp [hr] at le;omega
    | some x =>
      have hit : x∈W++Z := packet ▸ List.mem_append_right _ (Option.mem_toList.mpr hr)
      have pos := List.length_pos_of_mem ((List.mem_append.mp hit).resolve_left (no x hr))
      simp [hr] at le;omega
  have empty : Z=[] → right=[] := by
    intro hz
    rw [List.eq_nil_iff_forall_not_mem]
    cases right with
    | nil => simp
    | cons x xs =>
      exfalso
      exact no x rfl (by simpa [hz] using
        (show x∈W++Z from packet ▸ List.mem_append_right _ (by simp)))
  have candidates : ∃C R,U.getLast?.toList++L++V=C++R ∧
      C.length≤2+L.length ∧ R.head?=Z.head? := by
    have short : (slab U L V).length≤2+L.length := slab_size
    have fix : U.getLast?.toList++L++V=slab U L V++V.tail :=
      by rw [slab,List.append_assoc (U.getLast?.toList++L),split_first]
    cases Z with
    | nil =>
      have none_ := right_open ok view (empty rfl ▸ cut)
      exact ⟨slab U L V,V.tail,fix,short,by simp [none_]⟩
    | cons x Z =>
      have hit : x∈editedEnds I target_ right := packet ▸ List.mem_append_right _ List.mem_cons_self
      have inside := bound_y ok legal view cut hit (later _ List.mem_cons_self)
      obtain ⟨C,T,eq⟩ := List.append_of_mem inside
      rw [eq,List.length_append,List.length_cons] at short
      exact ⟨C,x::(T++V.tail),by simp [fix,eq],by omega,rfl⟩
  obtain ⟨C,R,eq,fee,first⟩ := candidates
  obtain ⟨P,pos⟩ := List.getLast?_eq_some_iff.mp prior
  refine ⟨b,W,Z,C,R,prior,packet,⟨by rw [Solo.other_after];exact own,initial,later,
    ⟨P,right.tail,?_,fun h => by rw [empty h];rfl⟩,
    ⟨U.dropLast,?_⟩,first⟩,eq,bound,fee⟩
  · simp [full,packet,pos]
  · rw [←eq,view.after,←List.append_assoc,←List.append_assoc,split_last]

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
