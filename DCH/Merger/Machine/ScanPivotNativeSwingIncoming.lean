module

public import DCH.Merger.Machine.ScanPivotNativeSwingVisited
import Mathlib.Tactic

/-! The contact is either the guard’s incoming bridge or the incoming bridge of its newly visible predecessor. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open Trim
variable {b : Point} {T cold_ : List Point}

def Mixed (J : Inputs) (d : Bool) (left : List Point) (y : Point) :=
  (∃b∈left.getLast?, b∈J.side (!d)) ∧
    ∃q∈J.side d,Adjacent (upperVertices J.points) q y ∧ Glide.Crossing J d q

def Control (J : Inputs) (d : Bool) (left : List Point) (y : Point) :=
  Covered (J.side (!d)) left y ∨ Glide.Crossing J d y ∨ Mixed J d left y

def Reached (J : Inputs) (d : Bool) (y : Point) (R : List Point) :=
  R=[] ∨ ∃q T,q.1≤y.1 ∧ Head J (!d) q T ∧ Glide.Crossing J d q ∧ R⊆T

theorem finished (site : Slice J left (arc++[q]) right g P Q y) :
    Adjacent (upperVertices J.points) q y :=
  (prev_iff site.cut).mp (by simp)

theorem only_one (adj : Adjacent (upperVertices J.points) x y)
    (other : Adjacent (upperVertices J.points) q y) : x=q :=
  Option.some.inj (Publish.previous_unique (p:=y) (a:=some x) (b:=some q)
    upperVertex_x_injective adj other)

theorem nonempty_route (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (diff : d≠g) (ne : P≠[]) : Head J g y P ∧ Pass left.getLast? y P := by
  cases path with
  | direct same => contradiction
  | @consult T _ _ _ lookup =>
    have head_ := lookup.head seed.site.visible
    unfold reduced at ne ⊢
    split
    · exact ⟨head_,by assumption⟩
    · rename_i bad;exact False.elim (ne (by simp [bad]))

theorem Plan.reached (shift : Plan J d g left P Q y R j)
    (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail)
    (own : y∈J.side d) (rule : Control J d left y) : Reached J d y R := by
  have same := unique_owner seed.site.dis seed.site.own_y own
  have opp : g=(!d) := by rw [←same];simp
  have diff : d≠g := by rw [←same];cases g <;> decide
  obtain ⟨_,part,_⟩ := shift.site path seed split
  by_cases empty : P=[]
  · exact Or.inl (List.eq_nil_of_subset_nil (empty ▸ part))
  have site := (path.chosen seed split).site
  obtain ⟨head_,pass⟩ := nonempty_route path seed diff empty
  rcases rule with cover|bridge|mixed
  · have bare := Covered.empty (g:=g) (opp ▸ cover) head_
    rw [reduced,ite_eq_left pass] at bare
    contradiction
  · exact Or.inr ⟨y,P,le_rfl,opp ▸ head_,bridge,part⟩
  · obtain ⟨exists_,q,qside,edge,step⟩ := mixed
    have yes_ : Enabled J d g left P := ⟨diff,empty,opp ▸ exists_⟩
    cases shift with
    | off => contradiction
    | @stay T x on face hold =>
      obtain ⟨_,rfl⟩ := face.exchange site hold
      have id := only_one (finished site) edge
      have mem := site.candidates x (face.subset (by simp))
      exact False.elim (distinct site.dis qside (opp ▸ id ▸ mem) rfl)
    | @slide T R x b a j on face go high low walk =>
      obtain ⟨_,rfl⟩ := face.advance site go high
      obtain rfl := only_one (finished site) edge
      have cap := (climbed site (enabled_owner on low) low walk).1
      exact Or.inr ⟨_,R,edge.2.2.1.le,opp ▸ cap,step,List.Subset.refl _⟩

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
