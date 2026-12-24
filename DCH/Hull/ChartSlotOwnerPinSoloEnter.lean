module

public import DCH.Hull.ChartSlotOwnerPinSolo
import Mathlib.Tactic

/-! The physical packed invocation starts at an issued occurrence and ends at a counted root for the actual post-erase slot. -/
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

theorem At.remaining (ok : At v p live db m fork side) (big : 256≤j) :
    ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines=
      if side then S else T := by
  rw [erased_target]
  refine ((BlockState.primary hs).erase_set _ _ (target_member v p live)).trans ?_
  change (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines.erase p=_
  rw [ok.lines]
  have dis := ok.outside
  have eq := ok.single
  cases side
  · change S={p} at eq
    change p∉T at dis
    subst S
    ext x
    by_cases same : x=p <;> simp [same,dis]
  · change T={p} at eq
    change p∉S at dis
    subst T
    ext x
    by_cases same : x=p <;> simp [same,dis]

structure Result (big : 256≤j) (ok : At v p live db m fork side)
    (s t : Desk) (K : Rows 9) : Prop where
  entry : Positive v p big live db m H d s
  slot : t.reg 8=.ptr (db.addr (Slot.target v p live))
  legal : Merger.LegalReplace (inputsAt false S T) side p []
  current : let r := Slot.target v p live
            Nonempty (Root d K ((v.erase p big live).ret.data.frame.epoch.head.blocks.get r).lines
              (content m db r).block)
  actual : ∃x∈fork.fork.upper,x.point=p ∧ s.reg 2=.ptr x.addr ∧
            Join.Accepted fork s x p side ok.outside t K ∧ Join.Caller s t x.addr

theorem At.enter (ok : At v p live db m fork side) (entry : Positive v p big live db m H d s)
    (lay : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 1092*L.length+2021
    ∃t z K next,Join.trace.Runs s t price (s.size+8*L.length) ∧
      Descent.Ready t K next z frame ∧ Kept H w mate K z next ∧ Closed K ∧
      Result big ok s t K ∧ price+Join.potential I'=Join.potential I+2021 := by
  obtain ⟨hdr,x,hx,pt,slot⟩ := ok.selected entry.entered
  obtain ⟨_,_,oc⟩ := lay.ranks
  have ready : Descent.Ready s H mate w frame := ⟨eq,dis,oc.start.data.heap,lay.ranks.release⟩
  have closed := oc.start.ready.1
  obtain ⟨t,z,K,next,run,done_,keep,live_,legal,res,budget,_⟩ :=
    Join.represented_runs fork ok.src ok.lhs ok.rhs ok.source ok.single ok.outside hx pt
      ready closed entry.entered.base hdr slot
  have call := res.path.caller ok.outside ok.src ok.lhs ok.rhs ok.source ok.single hx pt
    ready closed entry.entered.base hdr slot
  refine ⟨t,z,K,next,run,done_,keep,live_,⟨entry,(call.2 8 (by decide)).trans entry.entered.slot,
    legal,?_,x,hx,pt,slot,res,call⟩,budget⟩
  dsimp only
  rw [ok.stored,ok.remaining big]
  exact res.path.current ok.outside ok.src ok.lhs ok.rhs ok.single pt

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
