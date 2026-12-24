module

public import DCH.Hull.ChartSlotWireResident
public import DCH.Hull.ChartSlotVertical
import Mathlib.Tactic

/-! The two physical occurrences installed at a join extend the existing path of every visible point. The lower link uses its actual source side, the upper one always descends to the lower merger. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

variable {S T : Finset Point} {l r child leaf root dir : ℕ}

theorem current (ok : Path H X) (owned : ∀x∈X,word H x.addr 2=some (.ptr n))
    (mem : x∈X) : Occurrence H x.base n x.addr := by
  induction X with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨v,hit,base,link,⟨w,rd,pt,_⟩,tail⟩ := ok
    rcases List.mem_cons.mp mem with rfl|more
    · refine ⟨⟨x.point.1,Option.map_eq_some_iff.mpr ⟨_,rd,pt⟩⟩,Option.map_eq_some_iff.mpr ⟨_,hit,base⟩,
        ⟨_,Option.map_eq_some_iff.mpr ⟨_,hit,link⟩,?_⟩,owned _ List.mem_cons_self⟩
      intro b;cases ys <;> simp [Merger.Physical.head]
    · exact ih tail (fun _ h => owned _ (.tail _ h)) more

theorem ancestor (level : JoinLevel.Root H n dir l r X)
    (owned : ∀x∈X,word H x.addr 2=some (.ptr n)) (mem : x∈X) : Ancestor H n := by
  cases X with
  | nil => cases mem
  | cons y ys =>
    exact ⟨⟨y.addr,y.base,thread_head level.level,current level.level.cells owned List.mem_cons_self⟩,
      ⟨(y::ys).length,Option.map_eq_some_iff.mpr ⟨_,level.data,rfl⟩⟩⟩

theorem Published.portal {dir loc node slot a : ℕ} {p : Point}
    (ok : Published H p node slot loc dir)
    (side : Bool) (below : word H node (if side then 4 else 3)=some (.ptr a)) :
    Portal H node slot a := by
  obtain ⟨b,ptr,x,_⟩ := ok.name
  exact ⟨_,_,b,_,side,ok.handleAt,ok.directory,ok.parent,ptr,x,below⟩

theorem Wired.paths (q : Wired H K d S T A B l r child leaf root)
    (lhs : JoinVisibility.HullList d H S A)
    (rhs : JoinVisibility.HullList d H T B)
    (left : Paths H l A) (right : Paths H r B) : Paths K root q.fork.upper := by
  have low (x) (hx : x∈q.fork.lower) := (q.low x hx).2
  have high (x) (hx : x∈q.fork.upper) := (q.high x hx).2
  have lower_ : Paths K child q.fork.lower := by
    intro x hx
    obtain ⟨side,_,z,hz,pt,ptr⟩ := (q.low _ hx).1
    have head := current q.lowerLevel.level.cells low hx
    have top := ancestor q.lowerLevel low hx
    have more := Above.extend q.extends_
    cases side
    · obtain ⟨n,path⟩ := more.paths left z hz
      have base : z.base=x.base :=
        (lhs.handles z hz).trans ((congrArg d.base pt).trans (q.fork.lowerHull.handles x hx).symm)
      rw [base] at path
      exact ⟨n+1,.push head top ptr ((q.location_low hx).portal false
        (Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩)) path⟩
    · obtain ⟨n,path⟩ := more.paths right z hz
      have base : z.base=x.base :=
        (rhs.handles z hz).trans ((congrArg d.base pt).trans (q.fork.lowerHull.handles x hx).symm)
      rw [base] at path
      exact ⟨n+1,.push head top ptr ((q.location_low hx).portal true
        (Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩)) path⟩
  intro x hx
  obtain ⟨side,_,z,hz,pt,ptr⟩ := (q.high _ hx).1
  have here := current q.parent.level.cells high hx
  have top := ancestor q.parent high hx
  cases side
  · obtain ⟨n,path⟩ := lower_ z hz
    have base : z.base=x.base :=
      (q.fork.lowerHull.handles z hz).trans ((congrArg d.base pt).trans (q.fork.upperHull.handles x hx).symm)
    rw [base] at path
    exact ⟨n+1,.push here top ptr ((q.location_high hx).portal false
      (Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩)) path⟩
  · cases hz

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
