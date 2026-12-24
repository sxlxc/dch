module

public import DCH.Hull.ChartSlotOwnerPinSoloMountLeaf
public import DCH.Hull.ChartSlotForkResident
import Mathlib.Tactic

/-! A newly published physical pair supports a complete costed singleton-side Replace, returning a represented root on that very heap. -/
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


/-- The caller supplies the occurrence obtained from creation on the very
same heap. The directory, owner links, and legal Replace call are derived. -/
def Available (origin : Origin J d S T A B l r p side)
    (made : Wire.Mounted J H d S T A B l r child leaf_ root)
    (m heap frame : Rows 6) (mate : ℕ→ℕ) (first : Word) : Prop :=
  p∈UpperChain (S∪T) →
    ∃x∈made.fork.upper,x.point=p ∧
    ∀s : Descent.Machine,s.heap=heap → s.reg 25=first →
    s.reg 0=.ptr (d.base p) → s.reg 1=.ptr root → s.reg 2=.ptr x.addr →
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 1092*L.length+2021
    ∃t k W next,Join.trace.Runs s t price (s.size+8*L.length) ∧
      Descent.Ready t W next k frame ∧ Kept H m mate W k next ∧ Closed W ∧
      Merger.LegalReplace I side p [] ∧ Join.Accepted made s x p side origin.outside t W ∧
      Nonempty (Root d W (if side then S else T) (.ptr root)) ∧
      price+Join.potential I'=Join.potential I+2021 ∧
      price+Join.potential I' ≤ Join.potential I+2021*(1+([] : List Point).length+L.length)

theorem Origin.available (origin : Origin J d S T A B l r p side)
    (made : Wire.Mounted J H d S T A B l r child leaf_ root)
    (union : mass=m ∪ frame) (dis : m.Disjoint frame) (rep_ : Packed H m mate)
    (rel : Release m first) (closed : Closed H) :
    Available origin made m mass frame mate first := by
  intro hit
  rw [←made.fork.upperHull.points] at hit
  obtain ⟨x,hx,pt⟩ := List.mem_map.mp hit
  refine ⟨x,hx,pt,?_⟩
  intro s eq start arg top pos
  have ready : Descent.Ready s H mate m frame :=
    ⟨eq.trans union,dis,rep_,by rw [start];exact rel⟩
  obtain ⟨t,k,W,next,run,end_,held,live,legal,receipt,paid⟩ :=
    Join.represented_runs made origin.src origin.lhs origin.rhs origin.source origin.single
      origin.outside hx pt ready closed arg top pos
  exact ⟨t,k,W,next,run,end_,held,live,legal,receipt,
    receipt.path.current origin.outside origin.src origin.lhs origin.rhs origin.single pt,paid⟩

theorem credit_join (hs : Merger.Spec op rep φ C)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines) :
    let z := (BlockState.primary hs).join a b
    948*z.time+Join.potential (inputsAt false a.lines b.lines) ≤ 1494*z.time := by
  have h := (Wire.full_charge hs left right dis).2
  simp [Join.potential,inputsAt]
  omega


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
