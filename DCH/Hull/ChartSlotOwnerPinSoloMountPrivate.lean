module

public import DCH.Hull.ChartSlotOwnerPinSoloMount
import Mathlib.Tactic

/-! The cut removes only the fresh singleton rows. The original closed heap and the new rank table form a protected subheap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}


open Merger.Physical.SourceSplice (Thread)
open Wire (workspace workspace_frame workspace_shield)
open Merger.Physical (Cell)
open JoinDelete.Physical.JoinFork (extends_mem)
variable {T₀ U : Rows 9} {k : Rows 6} {node : ℕ}

structure Origin (J : Rows 9) (d : JoinDelete.Physical.Directory) (S T : Finset Point)
    (A B : List Merger.Physical.Cell) (l r : ℕ) (p : Point) (side : Bool) : Prop where
  src : Join.Children J d S T l r A B
  lhs : Paths J l A
  rhs : Paths J r B
  both : A≠[] ∧ B≠[]
  source : Wire.Solo J d A B l r p side
  single : (if side then T else S)={p}
  outside : p∉(if side then S else T)

theorem Origin.flip (ok : Origin J d S T A B l r p false) :
    Origin J d T S B A r l p true := by
  refine ⟨⟨ok.src.right,ok.src.left,ok.src.rhs,ok.src.lhs⟩,ok.rhs,ok.lhs,
    ok.both.symm,⟨ok.source.1.symm,?_⟩,ok.single,ok.outside⟩
  intro b z hz pt
  cases b
  · have bad := (ok.source.2 true _ hz pt).1
    cases bad
  · exact ⟨rfl,(ok.source.2 false _ hz pt).2⟩

theorem Origin.member (ok : Origin J d S T A B l r p side) :
    ∃x∈Wire.pair A B side,x.point=p := by
  have values : (Wire.pair A B side).map Merger.Physical.Cell.point=UpperChain (if side then T else S) :=
    by cases side;exact ok.src.left.points;exact ok.src.right.points
  rw [ok.single,BlockState.singleton_chain] at values
  exact List.mem_map.mp (show p∈(Wire.pair A B side).map Merger.Physical.Cell.point by rw [values];simp)

theorem Origin.ranked (ok : Origin J d S T A B l r p side)
    (fork : Wire.Mounted J H d S T A B l r child leaf_ root)
    (more : Extends H U) (safe : Shield U K) (k : Rows 6) :
    Origin (workspace J K k) d S T A B l r p side := by
  have keep := workspace_shield (fork.extends_.trans more) safe k
  exact ⟨held_children keep ok.src ok.lhs ok.rhs ok.both,keep.vertical.paths ok.lhs,
    keep.vertical.paths ok.rhs,ok.both,held_solo keep ok.source,ok.single,ok.outside⟩

theorem Origin.separate (ok : Origin J d S T A B l r p side)
    (fork : Wire.Mounted J H d S T A B l r child leaf_ root)
    (before : Extends T₀ J) (closed : Closed T₀) (fresh : d.base p∉T₀)
    (old : Over m T₀) (more : Extends H U) (change : FrameChange m k U K) (safe : Shield U K) :
    Join.Private (fork.ranked (old.more before) more change safe) (workspace T₀ K k) p side := by
  have after_ : Extends J U := fork.extends_.trans more
  have outside {i} (off : i∉T₀) (live : i∈J) : i∉workspace T₀ K k := by
    have free : i∉m := by
      intro hit
      obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hit
      obtain ⟨_,here,_⟩ := old.lookup rd
      exact off (Finmap.mem_of_lookup_eq_some here)
    have miss := (change.away i (extends_mem after_ live) free).1
    intro member
    have mem : i∈(workspace T₀ K k).keys := member
    rw [workspace,trim_keys] at mem
    exact (Finset.mem_union.mp (Finset.mem_inter.mp mem).2).elim off miss
  obtain ⟨x,hx,pt⟩ := ok.member
  obtain ⟨_,head,_,live⟩ := leaf_outside before closed fresh ok.source x hx pt
  obtain ⟨_,base⟩ := (ok.source.2 _ _ hx pt).2.origin.1.baseRow
  refine ⟨Wire.workspace_kept (fun _ hit => extends_mem before hit),
    outside fresh (Merger.Physical.SharedHandle.Retained.read_live base),outside head live,?_⟩
  intro y mem point
  obtain ⟨off,_,hit,_⟩ := leaf_outside before closed fresh ok.source y mem point
  exact outside off hit


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
