module

public import DCH.Hull.ChartSlotOwnerPinSoloPair
import Mathlib.Tactic

/-! Call Replace on the heap returned by the just-completed construction. The caller supplies only its scratch register file and the returned public locator. -/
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


/-- The Replace call takes a base, root and locator from its caller. The
release stack is threaded from the construction. The other register values
are arbitrary, including any stale scratch words. -/
def invoke (t : Host 24) (saved : Fin 37 → Word) (base root occ : ℕ) : Descent.Machine :=
  ⟨fun i => if i=0 then .ptr base else if i=1 then .ptr root else if i=2 then .ptr occ
    else if i=25 then t.reg 17 else saved i,t.heap⟩

def Visited (t : Host 24) (frame : Rows 6) (J : Rows 9) (d : JoinDelete.Physical.Directory)
    (S T : Finset Point) (p : Point) (side : Bool) (K : Rows 9) (k : Rows 6) (next : ℕ → ℕ)
    (saved : Fin 37 → Word) : Prop :=
  let I := inputsAt false S T
  let I' := I.replace side p []
  let L := I.report I'
  let price := 1092*L.length+2021
  ∃A B l r child leaf root,∃origin : Origin J d S T A B l r p side,
    ∃pair : Wire.Mounted J K d S T A B l r child leaf root,
    ∃x∈pair.fork.upper,x.point=p ∧
    let s := invoke t saved (d.base p) root x.addr
    t.reg 13=.ptr root ∧
    ∃u z W ν,Join.trace.Runs s u price (t.size+8*L.length) ∧
      Descent.Ready u W ν z frame ∧ Kept K k next W z ν ∧ Closed W ∧
      Merger.LegalReplace I side p [] ∧ Join.Accepted pair s x p side origin.outside u W ∧
      Nonempty (Root d W (if side then S else T) (.ptr root)) ∧
      price+Join.potential I'=Join.potential I+2021 ∧
      price+Join.potential I' ≤ Join.potential I+2021*(1+([] : List Point).length+L.length)

theorem Installed.visit {t : Host 24}
    (post : Installed t frame J d S T p side K m mate)
    (visible : p∈UpperChain (S∪T)) (saved : Fin 37 → Word) :
    Visited t frame J d S T p side K m mate saved := by
  obtain ⟨_,_,_,_,_,_,_,A,B,l,r,child,leaf,root,origin,pair,issued,ptr,_⟩ := post
  obtain ⟨x,hx,pt,call⟩ := issued visible
  exact ⟨A,B,l,r,child,leaf,root,origin,pair,x,hx,pt,ptr,
    call (invoke t saved (d.base p) root x.addr) rfl rfl rfl rfl rfl⟩

theorem build_visit (hs : Merger.Spec op rep φ C) (s : Host 24) (side : Bool)
    (start : Start s m frame H mate)
    (old : Root d H b.lines v₁) (live : Present b) (other : b.lines.Nonempty) (outside : p∉b.lines)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) (rhs : s.reg 10=v₁)
    (visible : p∈UpperChain (insert p b.lines)) :
    let new_ := ((BlockState.primary hs).singleton p).ret
    let a₁ := if side then b else new_
    let a₂ := if side then new_ else b
    let z := (BlockState.primary hs).join a₁ a₂
    let cost := 948*z.time+225
    ∃t k K next J l base occ,
      (buildPair side).Runs s t cost (s.size+6+6*z.time) ∧
      cost+Join.potential (inputsAt false a₁.lines a₂.lines) ≤ 1494*z.time+225 ∧
      Extends H J ∧ base∉H ∧ JoinDelete.Physical.Singleton.Ready J l base occ p ∧
      Kept H m mate K k next ∧
      Installed t frame J (withLeaf d p l base occ) a₁.lines a₂.lines p side K k next ∧
      ∀saved,Visited t frame J (withLeaf d p l base occ) a₁.lines a₂.lines p side K k next saved := by
  obtain ⟨t,k,K,next,J,l,base,occ,run,paid,old_,fresh,leaf,kept,out⟩ :=
    buildPair_runs hs s side start old live other outside x y rhs
  refine ⟨t,k,K,next,J,l,base,occ,run,paid,old_,fresh,leaf,kept,out,out.visit ?_⟩
  have line : ((BlockState.primary hs).singleton p).ret.lines={p} :=
    (BlockState.primary hs).leaf_set p
  cases side <;> simpa [line,Finset.union_comm] using visible


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
