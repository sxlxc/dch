module

public import DCH.Hull.ChartSlotSingleton
import Mathlib.Tactic

/-! The locator of a visible point is a chain of occurrence cells, ordered
from the active upper hull down to its leaf. Every occurrence retains
its own counted header and the same permanent point base. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open scoped Classical


structure Occurrence (H : Rows 9) (base node i : ℕ) : Prop where
  baseRow : ∃x,FingerTree.Code.read H base 0=some (.scalar x)
  payload : FingerTree.Code.read H i 0=some (.ptr base)
  next : ∃w,FingerTree.Code.read H i 1=some w ∧ (∀x,w≠.scalar x)
  level : FingerTree.Code.read H i 2=some (.ptr node)

structure Ancestor (H : Rows 9) (node : ℕ) : Prop where
  first : ∃i base,FingerTree.Code.read H node 1=some (.ptr i) ∧ Occurrence H base node i
  count : ∃n : ℕ,FingerTree.Code.read H node 2=some (.scalar n)

/-- The terminal header created by the native MakeSet instruction, ignoring
the return field written during a later descent. -/
structure Terminal (H : Rows 9) (node i : ℕ) : Prop where
  end_ : FingerTree.Code.read H i 5=some .nil
  next : FingerTree.Code.read H i 1=some .nil
  prev : FingerTree.Code.read H i 8=some .nil
  first : FingerTree.Code.read H node 1=some (.ptr i)
  last : FingerTree.Code.read H node 8=some (.ptr i)
  one : FingerTree.Code.read H node 2=some (.scalar 1)
  empty : FingerTree.Code.read H node 0=some .nil

/-- The parent occurrence names its merger handle. The handle and the
counted header both reach the same directory, and the selected parent
edge points to the node below this occurrence. -/
def Portal (H : Rows 9) (node slot child : ℕ) : Prop :=
  ∃loc dir base x,∃side : Bool,
    FingerTree.Code.read H slot 3=some (.ptr loc) ∧
    FingerTree.Code.read H node 0=some (.ptr dir) ∧
    FingerTree.Code.read H loc 8=some (.ptr dir) ∧
    FingerTree.Code.read H loc 0=some (.ptr base) ∧
    FingerTree.Code.read H base 0=some (.scalar x) ∧
    FingerTree.Code.read H node (if side then 4 else 3)=some (.ptr child)

inductive Vertical (H : Rows 9) (base : ℕ) : ℕ → ℕ → ℕ → Prop
  | leaf (here : Occurrence H base node i) (top : Ancestor H node)
      (bottom : Terminal H node i) : Vertical H base node i 0
  | push (here : Occurrence H base node i) (top : Ancestor H node)
      (link : FingerTree.Code.read H i 5=some (.ptr j))
      (portal : Portal H node i child) (below : Vertical H base child j n) : Vertical H base node i (n+1)

def Paths (H : Rows 9) (node : ℕ) (cells : List Merger.Physical.Cell) :=
  ∀x∈cells,∃n,Vertical H x.base node x.addr n

def adjusted (g : ℕ → ℕ) : Word → Word
  | .ptr i => .ptr (g i)
  | .nil => .nil
  | .scalar x => .scalar x

structure Above (g : ℕ → ℕ) (H K : Rows 9) : Prop where
  point : ∀i x,FingerTree.Code.read H i 0=some (.scalar x) →
    FingerTree.Code.read K (g i) 0=some (.scalar x)
  slot : ∀b node i,Occurrence H b node i → ∀f : Fin 9,
    ∀w,FingerTree.Code.read H i f=some w → FingerTree.Code.read K (g i) f=some (adjusted g w)
  header : ∀node,Ancestor H node → ∀f : Fin 9,
    ∀w,FingerTree.Code.read H node f=some w → FingerTree.Code.read K (g node) f=some (adjusted g w)
  directory : ∀i b x,FingerTree.Code.read H i 0=some (.ptr b) →
    FingerTree.Code.read H b 0=some (.scalar x) → ∀v,FingerTree.Code.read H i 8=some (.ptr v) →
      FingerTree.Code.read K (g i) 0=some (.ptr (g b)) ∧
      FingerTree.Code.read K (g i) 8=some (.ptr (g v))

variable {H K : Rows 9} {base node i j n : ℕ}

theorem Above.occurrence {g} (more : Above g H K) (ok : Occurrence H base node i) :
    Occurrence K (g base) (g node) (g i) := by
  obtain ⟨x,hx⟩ := ok.baseRow
  obtain ⟨w,read_,link⟩ := ok.next
  have keep := more.slot _ _ _ ok
  refine ⟨⟨x,more.point _ _ hx⟩,keep 0 _ ok.payload,
    ⟨_,keep 1 _ read_,?_⟩,keep 2 _ ok.level⟩
  cases w with
  | ptr => simp [adjusted]
  | nil => simp [adjusted]
  | scalar x => exact (link x rfl).elim

theorem Above.ancestor {g} (more : Above g H K) (ok : Ancestor H node) :
    Ancestor K (g node) := by
  obtain ⟨i,b,ptr,first⟩ := ok.first
  obtain ⟨n,h⟩ := ok.count
  exact ⟨⟨g i,g b,more.header _ ok 1 _ ptr,more.occurrence first⟩,
    ⟨n,more.header _ ok 2 _ h⟩⟩

theorem Above.path {g} (more : Above g H K) (path : Vertical H base node i n) :
    Vertical K (g base) (g node) (g i) n := by
  induction path with
  | leaf here top bottom =>
    have get := more.slot _ _ _ here
    have hdr := more.header _ top
    exact .leaf (more.occurrence here) (more.ancestor top)
      ⟨get 5 _ bottom.end_,get 1 _ bottom.next,
        get 8 _ bottom.prev,hdr 1 _ bottom.first,
        hdr 8 _ bottom.last,hdr 2 _ bottom.one,hdr 0 _ bottom.empty⟩
  | push here top link portal _ ih =>
    obtain ⟨loc,dir,b,x,side,read_,owner,back,base_,coord,down⟩ := portal
    have keep := more.directory _ _ _ base_ coord _ back
    exact .push (more.occurrence here) (more.ancestor top) (more.slot _ _ _ here 5 _ link)
      ⟨g loc,g dir,g b,x,side,more.slot _ _ _ here 3 _ read_,more.header _ top 0 _ owner,
        keep.2,keep.1,more.point _ _ coord,more.header _ top _ _ down⟩ ih

theorem Above.paths (more : Above id H K) {xs} (old : Paths H node xs) : Paths K node xs := by
  intro x hx
  obtain ⟨n,p⟩ := old x hx
  exact ⟨n,more.path p⟩

theorem adjusted_id (w : Word) : adjusted id w=w := by cases w <;> rfl

theorem Above.extend (ext : Extends H K) : Above id H K := by
  refine ⟨fun _ _ rd => Merger.Physical.SourceSplice.Extends.read ext rd,?_,?_,?_⟩
  · intro _ _ _ _ _ w rd;rw [adjusted_id];exact Merger.Physical.SourceSplice.Extends.read ext rd
  · intro _ _ _ w rd;rw [adjusted_id];exact Merger.Physical.SourceSplice.Extends.read ext rd
  · intro _ _ _ pt _ _ back
    exact ⟨Merger.Physical.SourceSplice.Extends.read ext pt,Merger.Physical.SourceSplice.Extends.read ext back⟩

theorem singleton_vertical {p : Point} (ready : Singleton.Ready H node base i p) :
    Paths H node [⟨i,base,p⟩] := by
  have cell : Occurrence H base node i :=
    ⟨⟨p.1,Option.map_eq_some_iff.mpr ⟨_,ready.point,rfl⟩⟩,
      Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩,
      ⟨.nil,Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩,by simp⟩,
      Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩⟩
  have top : Ancestor H node :=
    ⟨⟨i,base,Option.map_eq_some_iff.mpr ⟨_,ready.header,rfl⟩,cell⟩,⟨1,by simpa using ready.count⟩⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨0,.leaf cell top ⟨Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩,
    Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩,Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩,
    Option.map_eq_some_iff.mpr ⟨_,ready.header,rfl⟩,Option.map_eq_some_iff.mpr ⟨_,ready.header,rfl⟩,
    ready.count,Option.map_eq_some_iff.mpr ⟨_,ready.header,rfl⟩⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
