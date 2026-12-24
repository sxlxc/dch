module

public import DCH.Hull.ChartSlotGroveIndexStart
import Mathlib.Tactic

/-! Initialize both private inputs with their true public positions in a pair of streaming passes. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

theorem changes_append (a : Write.Changes H J A) (b : Write.Changes J K B) :
    Write.Changes H K (A++B) := by
  refine ⟨b.keys.trans a.keys,?_,fun i f ne => (b.field i f ne).trans (a.field i f ne)⟩
  intro i off
  rw [Write.ids,List.map_append,List.mem_append,not_or] at off
  exact (b.other i off.2).trans (a.other i off.1)

def seed : Routine 16 9 := .seq 0 (arm false) (arm true)

theorem seed_runs (s : Store 16 9) (g : Wire.Image J s.heap d S T A B i j child leaf root)
    (src : s.reg 12=.ptr child)
    (th₁ : Thread s.heap i A) (th₂ : Thread s.heap j B)
    (a : A.map Merger.Physical.Cell.point=UpperChain S)
    (b : B.map Merger.Physical.Cell.point=UpperChain T) :
    let c := g.lowerCache
    ∃t,seed.Runs s t (11*(A.length+B.length)+41) s.size ∧ Wire.Held s t ∧
      Write.Changes s.heap t.heap (c.a++c.b) ∧ Anchors t.heap c.a c.b A B := by
  let c := g.lowerCache
  have dir : Wire.word s.heap child 0=some (.ptr g.childDir) :=
    Option.map_eq_some_iff.mpr ⟨_,g.lowerLevel.data,rfl⟩
  have atL : Wire.word s.heap child 3=some (.ptr i) :=
    Option.map_eq_some_iff.mpr ⟨_,g.lowerLevel.data,rfl⟩
  have atR : Wire.word s.heap child 4=some (.ptr j) :=
    Option.map_eq_some_iff.mpr ⟨_,g.lowerLevel.data,rfl⟩
  have pa := c.ready.left.trans a.symm
  have pb := c.ready.right.trans b.symm
  obtain ⟨u,first,kept,early,lhs⟩ := arm_runs (e:=false) src dir c.ready.roots.leftHeader atL
    c.ready.roots.leftSource th₁ pa
  obtain ⟨t,second,fixed,late,rhs⟩ := arm_runs (s:=u) (e:=true) ((kept 12 (by decide)).trans src)
    ((early.field _ _ (by decide)).trans dir)
    ((early.field _ 4 (by decide)).trans c.ready.roots.rightHeader)
    ((early.field _ _ (by decide)).trans atR)
    (updates_thread early c.ready.roots.rightSource) (updates_thread early th₂) pb
  have left := congrArg List.length pa
  have right := congrArg List.length pb
  simp only [List.length_map] at left right
  refine ⟨t,(Routine.seq_runs 0 first second).mono (by omega) (max_le le_rfl first.output_size),
    fun i hi => (fixed i hi).trans (kept i hi),changes_append early late,?_⟩
  intro side x hx
  cases side
  · obtain ⟨y,hy,eq,anchor⟩ := lhs _ hx
    have nd := c.ready.shells
    rw [Merger.Physical.SharedHandle.Alignment.addresses,List.map_append,List.nodup_append] at nd
    have away : x.addr∉Write.ids c.b :=
      fun h => nd.2.2 _ (List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) hx) _ h rfl
    exact ⟨y,hy,eq,by rw [Wire.word,FingerTree.Code.read,late.other _ away];exact anchor⟩
  · exact rhs x hx

theorem seed_growing : RecordFields.Growing seed :=
  (arm_growing _).seq (arm_growing _) 0

open Write (Changes)

def staged (q : Wire.Wired H J d S T A B i j child leaf root)
    (edit : Changes J K (q.fork.lowerCache.a++q.fork.lowerCache.b)) :
    Wire.Mounted H K d S T A B i j child leaf root where
  before := H
  after_ := K
  issued := newImage q.image edit
  extends_ := by
    intro i row rd
    have off : i∉(q.fork.lowerCache.a++q.fork.lowerCache.b).map Merger.Physical.Cell.addr :=
      fun hit => q.fork.lowerCache.shells _ hit (Finmap.mem_of_lookup_eq_some rd)
    exact (edit.other _ off).trans (q.extends_ _ _ rd)
  fresh_ := q.owned_fresh
  read := fun _ _ => rfl
  coords := fun _ _ _ u v => ⟨u,v⟩

theorem paths (q : Wire.Mounted H K d S T A B i j child leaf root)
    (lhs : JoinVisibility.HullList d H S A)
    (rhs : JoinVisibility.HullList d H T B)
    (left : Paths H i A) (right : Paths H j B) : Paths K root q.fork.upper := by
  have low (x) (hx : x∈q.fork.lower) := (q.low x hx).2
  have high (x) (hx : x∈q.fork.upper) := (q.high x hx).2
  have lower_ : Paths K child q.fork.lower := by
    intro x hx
    obtain ⟨side,_,z,hz,pt,ptr⟩ := (q.low _ hx).1
    have head := Wire.current q.lowerLevel.level.cells low hx
    have top := Wire.ancestor q.lowerLevel low hx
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
  have here := Wire.current q.parent.level.cells high hx
  have top := Wire.ancestor q.parent high hx
  cases side
  · obtain ⟨n,path⟩ := lower_ z hz
    have base : z.base=x.base :=
      (q.fork.lowerHull.handles z hz).trans ((congrArg d.base pt).trans (q.fork.upperHull.handles x hx).symm)
    rw [base] at path
    exact ⟨n+1,.push here top ptr ((q.location_high hx).portal false
      (Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩)) path⟩
  · cases hz

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
