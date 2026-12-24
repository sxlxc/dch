module

public import DCH.Hull.ChartSlotOwnerPinSoloWait
public import DCH.Hull.ChartSlotWireMountedRank
import Mathlib.Tactic

/-! The child paths and terminal leaf survive rank-table commitment. Closedness of the caller heap proves the header and occurrence are fresh. -/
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
open JoinDelete.Physical (JoinFork.extends_mem)
variable {T₀ U : Rows 9} {k : Rows 6} {node : ℕ}

theorem held_thread (safe : Shield J K) (paths : Paths J node A) (live : A≠[])
    (thread : Thread J node A) : Thread K node A := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨n,path⟩ := paths x hx
  have top := path.origin.2
  obtain ⟨fresh,held⟩ := safe.chain thread.cells
  have head : K.lookup node=J.lookup node := by
    obtain ⟨v,rd,_⟩ := Option.map_eq_some_iff.mp top.count.choose_spec
    have all_ (f : Fin 9) := safe.vertical.header _ top f (v f)
      (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩)
    obtain ⟨w,hit,_⟩ := Option.map_eq_some_iff.mp (all_ 0)
    change K.lookup node=some w at hit
    have eq : w=v := by
      funext f
      simpa [id,FingerTree.Code.read,hit,adjusted_id] using all_ f
    rw [rd,hit,eq]
  have rd (f : Fin 9) (i : ℕ) (hi : i∈node::A.map Merger.Physical.Cell.addr) :
      FingerTree.Code.read K i f=FingerTree.Code.read J i f := by
    rcases List.mem_cons.mp hi with rfl|h
    · rw [FingerTree.Code.read,FingerTree.Code.read,head]
    · rw [FingerTree.Code.read,FingerTree.Code.read,held _ h]
  refine ⟨thread.forward.copy (rd _),thread.backward.copy ?_,thread.unique,fresh⟩
  intro i mem;apply rd;simpa using mem

theorem held_children (safe : Shield J K)
    (src : Join.Children J d S T l r A B) (lhs : Paths J l A) (rhs : Paths J r B)
    (both : A≠[] ∧ B≠[]) : Join.Children K d S T l r A B := by
  have left := held_thread safe lhs both.1 src.lhs
  have right := held_thread safe rhs both.2 src.rhs
  exact ⟨⟨left.cells,src.left.points,src.left.handles⟩,
    ⟨right.cells,src.right.points,src.right.handles⟩,left,right⟩

theorem held_solo (safe : Shield J K) (src : Wire.Solo J d A B l r p side) :
    Wire.Solo K d A B l r p side := by
  refine ⟨src.1,?_⟩
  intro choice z hz pt
  obtain ⟨eq,path⟩ := src.2 _ _ hz pt
  exact ⟨eq,safe.vertical.path path⟩

theorem earlier (old : Extends T₀ J) (closed : Closed T₀)
    {i j : ℕ} {f} (ptr : FingerTree.Code.read J i f=some (.ptr j))
    (absent : j∉T₀) : i∉T₀ := by
  intro hit
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hit
  rw [FingerTree.Code.read,old _ _ rd,Option.map_some] at ptr
  exact absent (closed _ _ rd f j (Option.some.inj ptr))

theorem leaf_outside (old : Extends T₀ J) (closed : Closed T₀)
    (fresh : d.base p∉T₀) (src : Wire.Solo J d A B l r p side)
    (x : Merger.Physical.Cell) (hx : x∈Wire.pair A B side) (pt : x.point=p) :
    x.addr∉T₀ ∧ (if side then r else l)∉T₀ ∧
      x.addr∈J ∧ (if side then r else l)∈J := by
  have path := (src.2 _ _ hx pt).2
  have first := (Descent.Vertical.bottom path).first
  have occ := path.origin.1.payload
  have never := earlier old closed occ fresh
  exact ⟨never,earlier old closed first never,Merger.Physical.SharedHandle.Retained.read_live occ,
    Merger.Physical.SharedHandle.Retained.read_live first⟩


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
