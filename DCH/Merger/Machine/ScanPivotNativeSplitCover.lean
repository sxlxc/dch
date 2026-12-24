module

public import DCH.Merger.Machine.ScanPivotNativeSplitGuard
import Mathlib.Tactic

/-! A virtual supporting line proves that the public handoff is safe without allocating or searching for any contact at run time. -/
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

namespace Zig.Split
open March Trim
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open Memo Relay
open Peel (Span Tracked)
open History

theorem tracked (span : Span I d b u) (ok : I.Legal) (off : exclusive I) :
    ∃wallet,Tracked I d b u wallet := by
  obtain ⟨P,Q,cut⟩ := List.append_of_mem span.high.2
  obtain ⟨R,T,own⟩ := List.append_of_mem span.high.1
  have site : Slice I [] P Q (!d) (I.side (!d)) R u :=
    ⟨ok,off,by simpa using cut,⟨T,by simpa using own⟩,⟨[],by simp⟩,fun _ _ hit => hit⟩
  obtain ⟨Z,bad,path⟩ := Memo.retreat site
  have cap := path.complete span.high.2
  let x := Memo.target Z u
  have dir_ : Directed I x u := cap.directed site.own_y
  have mem : x∈I.points := by
    unfold x Memo.target
    cases last : Z.getLast? with
    | none => exact upperVertices_subset _ (mem_upperChain.mp span.high.2)
    | some z => exact Tangent.side_subset _ _ (List.mem_toFinset.mpr (cap.members (List.mem_of_getLast? last)))
  refine ⟨Peel.solo d u x,span,?_,x,by simp [Peel.solo,renew]⟩
  intro g v y hit
  by_cases same : g=d
  · subst g
    obtain ⟨rfl,rfl⟩ : u=v ∧ x=y := by simpa [Peel.solo,renew] using hit
    exact ⟨span.high,dir_,mem⟩
  · simp [Peel.solo,renew,same,Relay.empty] at hit

def Step (I : Inputs) (g : Bool) (b : Point) (e : Request) :=
  b.1<e.point.1 ∧ ((I.side g).getLast?=some e.point → e.packet=[] ∨ ∃v,Span (e.next I) g b v)

theorem covered (span : Span I g b u) (ok : I.Legal)
    {e : Request} (legal : Accepted e D h I) (perm : Step I g b e) :
    Allows I e.side e.point e.packet ∧ ∃v,Span (e.next I) g b v := by
  obtain ⟨wallet,tr⟩ := tracked span ok (Glide.was_exclusive legal.away legal.exclusive)
  by_cases same : g=e.side
  · subst g
    have after : ∃v,Span (e.next I) e.side b v := by
      by_cases final_ : u=e.point
      · subst u
        rcases perm.2 span.last with empty|next
        · obtain ⟨v,_,_,_,_,_,_,post,_⟩ := tr.shrink ok (Glide.was_exclusive legal.away legal.exclusive)
            legal.edit ⟨perm.1,fun _ => empty⟩
          exact ⟨v,post⟩
        exact next
      have h : Peel.Allowed I e.side b e.point e.packet :=
        ⟨perm.1,fun eq => (final_ (Option.some.inj (span.last.symm.trans eq))).elim⟩
      exact ⟨u,span.inner ok legal.edit h (Ne.symm final_)⟩
    obtain ⟨v,after⟩ := after
    exact ⟨guarded ok legal.edit legal.away span.low.2 perm.1 (inside after legal.edit.result),v,after⟩
  · obtain rfl : g=(!e.side) := by cases g <;> cases he : e.side <;> simp_all
    have high : u.1<e.point.1 := by
      by_contra! early
      obtain ⟨_,shelter⟩ := tr.shelter (Glide.was_exclusive legal.away legal.exclusive) (perm.1.trans_le early)
      exact legal.away (shelter.source tr.valid (Glide.was_exclusive legal.away legal.exclusive)
        legal.edit.exposed perm.1 early)
    obtain ⟨x,hit⟩ := tr.hit
    obtain ⟨after,_⟩ := Duo.retained ok tr (Glide.was_exclusive legal.away legal.exclusive) legal.edit high hit
    exact ⟨beyond span ok legal.edit legal.away high,u,after.toSpan⟩

def Covered (g : Bool) (b : Point) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Step I g b e ∧ Covered g b (e.next I) es

variable {jobs : List Request}

theorem admits (span : Span I g b u) (ok : I.Legal) (legal : Zig.Legal D h I jobs)
    (permit : Covered g b I jobs) : Edits I jobs := by
  induction jobs generalizing I u with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨head,tail⟩ := legal
    obtain ⟨perm,rest⟩ := permit
    obtain ⟨allow_,_,after⟩ := covered span ok head perm
    exact ⟨allow_,ih after head.edit.result tail rest⟩

theorem includes (edits : Duo.Edits g b I jobs) : Covered g b I jobs := by
  induction jobs generalizing I with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨perm,rest⟩ := edits
    exact ⟨⟨perm.1,fun eq => .inl (perm.2 eq)⟩,ih rest⟩

end Zig.Split

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
