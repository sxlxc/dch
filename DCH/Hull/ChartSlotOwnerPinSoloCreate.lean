module

public import DCH.Hull.ChartSlotOwnerPinSoloAvailable
import Mathlib.Tactic

/-! The physical two-level Join pays for the initial potential and supplies the installed pair for an immediate Replace. -/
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


theorem Origin.create_runs (hs : Merger.Spec op rep φ C) (s : Host 16)
    (heap : s.heap=m ∪ frame) (away : m.Disjoint frame) (release : Release m (s.reg head))
    (packed_ : Packed J m mate) (closed : Closed J)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d J a.lines v₁) (u : Root d J b.lines v₂)
    (lhs : s.reg (reg 12)=v₁) (rhs : s.reg (reg 15)=v₂)
    (origin : Origin J d a.lines b.lines q.cells u.cells q.node u.node p side) :
    let z := (BlockState.primary hs).join a b
    ∃t k K next, Lift.fork.Runs s t (948*z.time) (s.size+6*z.time) ∧
      948*z.time+Join.potential (inputsAt false a.lines b.lines) ≤ 1494*z.time ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Release k (t.reg head) ∧
      Kept J m mate K k next ∧ Packed K k next ∧ Closed K ∧ Extends J K ∧
      Present z.ret ∧ Nonempty (Root d K z.ret.lines (t.reg (reg 13))) ∧
      ∃child leaf root,
        ∃made : Wire.Mounted J K d a.lines b.lines q.cells u.cells q.node u.node child leaf root,
          Available origin made k t.heap frame next (t.reg head) ∧
          t.reg (reg 13)=.ptr root ∧ t.reg (reg 12)=.ptr child ∧ t.reg (reg 15)=.ptr leaf := by
  obtain ⟨t,k,K,next,run,union,sep,rel,_,kept,pk,cl,ext,live,out,c,e,r,⟨made⟩,v₁,v₂,v₃⟩ :=
    fork_resident hs s heap away release packed_ closed left right dis q u lhs rhs
  exact ⟨t,k,K,next,run,credit_join hs left right dis,union,sep,rel,kept,pk,cl,ext,live,
    out,c,e,r,made,origin.available made union sep pk rel cl,v₁,v₂,v₃⟩


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
