module

public import DCH.Hull.ChartSlotOwnerPinSoloBind
import Mathlib.Tactic

/-! The two choices of singleton input use the same packed Join and the same resident Replace implementation. -/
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


variable {a b : BlockState.Store rep} {v₁ v₂ : Word} {mass : Rows 6} {first : Word}


def peer (old : Root d H b.lines v₁) (outside : p∉b.lines)
    (more : Extends H J) (l base occ : ℕ) :
    Root (withLeaf d p l base occ) J b.lines v₁ :=
  old.move more (fun z mem => Function.update_of_ne (fun eq : z=p => outside (eq ▸ mem)) ..)

set_option maxRecDepth 4096 in
theorem fresh_bind (hs : Merger.Spec op rep φ C) (s : Host 24) (side : Bool)
    (start : Start s m frame J mate)
    (old : Root d H b.lines v₁) (live : Present b) (other : b.lines.Nonempty) (outside : p∉b.lines)
    (more : Extends H J) (closed : Closed H) {base occ : ℕ} (fresh : base∉H)
    (leaf : JoinDelete.Physical.Singleton.Ready J l base occ p)
    (left : s.reg 22=.ptr l) (right : s.reg 10=v₁) :
    let new_ := ((BlockState.primary hs).singleton p).ret
    let a₁ := if side then b else new_
    let a₂ := if side then new_ else b
    let z := (BlockState.primary hs).join a₁ a₂
    ∃t k K next,(bind side).Runs s t (948*z.time+7) (s.size+6*z.time) ∧
      948*z.time+Join.potential (inputsAt false a₁.lines a₂.lines) ≤ 1494*z.time ∧
      Kept J m mate K k next ∧
      Installed t frame J (withLeaf d p l base occ) a₁.lines a₂.lines p side K k next := by
  let q := Root.grown hs d leaf
  let u := peer old outside more l base occ
  let new_ := ((BlockState.primary hs).singleton p).ret
  have line : new_.lines={p} := (BlockState.primary hs).leaf_set p
  have dis : Disjoint new_.lines b.lines := by
    rw [line];exact Finset.disjoint_singleton_left.mpr outside
  have origin : Origin J (withLeaf d p l base occ) new_.lines b.lines q.cells u.cells
      q.node u.node p false := by
    change Origin J (withLeaf d p l base occ) new_.lines b.lines [⟨occ,base,p⟩] old.cells l old.node p false
    rw [line]
    exact Origin.grown more closed fresh leaf old other outside
  cases side
  · exact origin.bind_runs hs s start (present_leaf hs p) live dis q u left right
  · exact origin.flip.bind_runs hs s start live (present_leaf hs p) dis.symm u q right left


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
