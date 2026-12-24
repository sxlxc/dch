module

public import DCH.Hull.ChartSlotArchiveData
import DCH.Hull.ChartSlotGroveIndexLayout
import Mathlib.Tactic

/-! The new live and archived block views have one and the same root chain. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}


namespace Historical
variable {past : Archived rep j} {v : Tagged hs hp j} {p : Point}

open Lift.Owner (chain)

theorem shared_hull {w : Word} {b : Block rep}
    (current : PointsTo d H w b) (tree : Rooted hs m.keys d H w out) :
    UpperChain b.lines=UpperChain out.lines := by
  obtain ⟨live,⟨q⟩⟩ := current
  obtain ⟨_,i,X,ptr,t⟩ := tree
  have eq : i=q.node := Word.ptr.inj (ptr.symm.trans q.handle)
  subst i
  have same := Prepare.Operand.Index.same_cells q.thread t.current.thread
  exact q.hull.points.symm.trans ((congrArg (List.map Merger.Physical.Cell.point) same).trans
    t.current.hull.points)

variable {s : Blocks.Work} {r : Route (epochHeight j)}

theorem selected_apart (state : Blocks.State v db ids s m) (big : 256≤j)
    (ok : Postponed v past) (new_ : Fresh v past p)
    {i : Route (epochHeight j)} (hi : i∈v.data.frame.epoch.head.ranks.flatten)
    (off : i∉retired v) : Disjoint (promoted v past p).lines (past i).lines := by
  obtain ⟨lines,_⟩ := promoted_data state big ok new_
  refine Finset.disjoint_left.mpr ?_
  intro q hq h
  rcases (lines q).mp hq with rfl|⟨k,hk,key⟩
  · exact new_ _ hi h
  exact Finset.disjoint_left.mp (ok.apart k (retired_active hk) i hi (fun e => off (e ▸ hk))) key h

set_option maxRecDepth 4096 in
theorem advance_ok (state : Blocks.State v db ids s m)
    (ok : Postponed v past) (new_ : Fresh v past p) (big room fresh_)
    (pick : retired v++v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free)
    (finish : (v.add p big room fresh_).ret.data.frame.epoch.head.ranks=
      (plan (degree j) v.data.frame.epoch.head.ranks).finish r)
    (hull : chain (v.add p big room fresh_).ret r=UpperChain (promoted v past p).lines) :
    Postponed (v.add p big room fresh_).ret (advance v past p r) := by
  let b := (v.add p big room fresh_).ret
  obtain ⟨_,_,rest⟩ := added_shape v p big room fresh_ state pick
  obtain ⟨live,mass⟩ := live_at state ok new_ big room fresh_ pick
  have dis (i) (hi : i∈b.data.frame.epoch.head.ranks.flatten) (off : i≠r) :=
    selected_apart state big ok new_ (rest i hi off).1 (outside_retired (v:=v) finish hi off)
  have same : b.data.live=Insert.insert p v.data.live := (v.data.frame.add p big room fresh_).geometry
  constructor
  · intro i hi k hk ne
    unfold advance
    by_cases one : i=r
    · subst i;rw [Function.update_self,Function.update_of_ne ne.symm]
      exact dis k hk ne.symm
    rw [Function.update_of_ne one]
    by_cases two : k=r
    · subst k;rw [Function.update_self]
      exact (dis i hi ne).symm
    rw [Function.update_of_ne two]
    exact ok.apart i (rest i hi one).1 k (rest k hk two).1 ne
  · intro i hi
    unfold advance
    by_cases hit : i=r
    · subst i;rw [Function.update_self];exact live
    obtain ⟨mem,kept⟩ := rest i hi hit
    rw [Function.update_of_ne hit,kept,ok.live _ mem]
    change _=(past i).lines ∩ b.data.live
    rw [same]
    ext q
    by_cases eq : q=p
    · simp [eq,new_ i mem]
    simp [eq]
  · intro i hi
    unfold advance
    by_cases hit : i=r
    · subst i;rw [Function.update_self];exact mass
    obtain ⟨mem,kept⟩ := rest i hi hit
    rw [Function.update_of_ne hit,kept,ok.mass _ mem]
  · intro i hi
    unfold advance
    by_cases hit : i=r
    · subst i;rw [Function.update_self];exact hull
    obtain ⟨mem,kept⟩ := rest i hi hit
    rw [Function.update_of_ne hit,chain,kept]
    exact ok.hull _ mem
  · intro i hi q hq
    unfold advance at hq
    obtain ⟨more,known,_⟩ := v.book.intern_ok p
    by_cases hit : i=r
    · subst i;rw [Function.update_self] at hq
      rcases (promoted_data state big ok new_).1 _ |>.mp hq with rfl|⟨k,hk,key⟩
      · exact known
      exact more.old (ok.known _ (retired_active hk) _ key)
    rw [Function.update_of_ne hit] at hq
    exact more.old (ok.known _ (rest i hi hit).1 _ hq)

end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
