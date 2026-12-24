module

public import DCH.Merger.SearchSpineBuild
public import DCH.Merger.SearchSpineFinger
import Mathlib.Tactic

/-! A single-list update from two station pointers and the locally emitted streams. The program obtains both end links and traverses exactly the detached interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links

variable {g h : Store} {i j low high : Point} {left right : Bool} {k : Cut}

structure Window (lo hi i j : Point) (left right : Bool) (k : Cut) : Prop where
  located : ∃l r, Line lo l k.front ∧ Line l r k.old ∧ Line r hi k.back ∧
    Near k.before left l i ∧ Near k.before right j r

theorem Window.read (w : Window low high i j left right k) (p : Path g none k.before none) :
    (fingers g (atGuard high i) (atGuard high j) left right).ret=
      (Links.last none k.front,Links.first k.back none) := by
  obtain ⟨⟨l,r,prefix_,mid,after,before_,later⟩⟩ := w
  have full := prefix_.append (mid.append after)
  have fromLeft := (path_append.mp p).1.last_edge
  rw [(mid.append after).terminal] at fromLeft
  simp only [fingers,TimeM.ret_bind,TimeM.ret_pure,before_.backwards full p,later.forwards full p,
    fromLeft.2,after.terminal]

/-- Inputs to the program are the guard addresses, two branch bits and
the locally emitted packets. The spent stream records the actual frees. -/
def Exec (g : Store) (l r : Ref) (left right : Bool) (xs ys : Tape) (h : Store) (work : ℕ) :=
  let f := fingers g l r left right
  ∃zs mergeTime spent t,
    Merge (packet xs).ret (packet ys).ret zs mergeTime ∧
    Links.Run g f.ret.1 f.ret.2 zs h spent t ∧
    work=f.time+(packet xs).time+(packet ys).time+mergeTime+t+6

theorem execute (w : Window low high i j left right k)
    (valid : Links.Valid g k.before) (post : Ordered k.after)
    (front : Ordered (xs.map ready)) (back : Ordered (ys.map ready))
    (emit : k.fresh.Perm ((xs.map ready)++(ys.map ready))) :
    ∃h work,Exec g (atGuard high i) (atGuard high j) left right xs ys h work ∧
      Links.Valid h k.after ∧
      work+5*k.after.length≤5*k.before.length+39*(xs.length+ys.length)+30 := by
  have fresh : Ordered k.fresh :=
    (List.pairwise_append.mp (List.pairwise_append.mp post).2.1).1
  obtain ⟨time,output⟩ := merge front back fresh emit
  obtain ⟨h,t,run,next⟩ := Links.execute (xs:=k.front) (zs:=k.back)
    (old:=k.old) (fresh:=k.fresh) valid post.unique
  let f := fingers g (atGuard high i) (atGuard high j) left right
  have cost : f.time≤14 := fingers_paid ..
  have meet : f.ret=(Links.last none k.front,Links.first k.back none) := w.read valid.chain
  refine ⟨h,f.time+(packet xs).time+(packet ys).time+time+t+6,
    ⟨k.fresh,time,k.old,t,?_,?_,rfl⟩,next,?_⟩
  · rw [(prepare xs).1,(prepare ys).1]
    exact output
  · change Links.Run g f.ret.1 f.ret.2 k.fresh h k.old t
    rw [meet]
    exact run
  · have size := emit.length_eq
    rw [List.length_append,List.length_map,List.length_map] at size
    rw [(prepare xs).2,(prepare ys).2,output.paid.1,run.cost]
    simp only [Cut.after,Cut.before,List.length_append]
    omega

end Spine
end DCH.Merger.ReversePatch
