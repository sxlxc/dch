module

public import DCH.Hull.ChartSlotOwnerPinSoloCall
public import DCH.Hull.ChartSlotSoloSubframe
import Mathlib.Tactic

/-! Restore every counted rank, the packed release list and the surviving point metadata on the actual output heap. -/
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

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}

/-- Caller-owned regions of the old heap. The other blocks and rank table
are independent of the singleton being retired. -/
structure Context (at_ : At v p live db m fork side) (T₀ : Rows 9) : Prop where
  keep : Join.Private fork T₀ p side
  table : Over m T₀
  other : ∀u∈v.data.frame.epoch.head.ranks.flatten,u≠Slot.target v p live →
    Group.Native.Live d T₀ (content m db u) (v.data.frame.epoch.head.blocks.get u)
  points : ∀x∈v.data.live,x≠p → Located d T₀ x

theorem Context.old (fr : Context at_ T₀) : Extends T₀ H :=
  fun i row rd => fork.extends_ i row (fr.keep.part i row rd)

theorem Context.fresh (fr : Context at_ T₀) : root∉m := by
  intro h
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp h
  obtain ⟨u,hit,_⟩ := fr.table.lookup rd
  exact fork.fresh_ _ (fork.header List.mem_cons_self)
    (Finmap.mem_of_lookup_eq_some (fr.keep.part _ _ hit))

theorem Result.copies (out : Result big at_ s t K) (fr : Context at_ T₀) :
    Extends T₀ K ∧ H.keys ⊆ K.keys := by
  obtain ⟨_,_,pt,_,ok,_⟩ := out.actual
  exact ok.path.copies at_.outside fr.keep at_.source pt

theorem Result.handle_regs (out : Result big at_ s t K) :
    Lift.handles (ports t)=Function.update (Lift.handles (ports s)) 5 (t.reg 25) := by
  obtain ⟨_,_,_,_,_,_,hold⟩ := out.actual
  funext i
  fin_cases i
  · exact hold 5 (by decide)
  · exact hold 10 (by decide)
  · exact hold 12 (by decide)
  · exact hold 13 (by decide)
  · exact hold 14 (by decide)
  · rfl

theorem Result.waiting (out : Result big at_ s t K) (fr : Context at_ T₀)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (ready : Descent.Ready t K nextMate z frame) (closed : Closed K) :
    Waiting (v.erase p big live).ret d db ids (handles (ports t)) m z K nextMate := by
  obtain ⟨x,param,ok⟩ := wait
  obtain ⟨more,grow⟩ := out.copies fr
  let y : Host 24 := ⟨Function.update x.reg 25 (t.reg 25),z ∪ ∅⟩
  have same : y.reg ∘ reg=x.reg ∘ reg := by funext i;fin_cases i <;> rfl
  have handles_ : handles y=handles (ports t) := by
    rw [out.handle_regs,←param];funext i;fin_cases i <;> rfl
  have start : Start y z ∅ K nextMate := by
    refine ⟨?_,rfl,(Finmap.disjoint_empty _).symm,ready.release,ready.packed_,fun _ => rfl⟩
    rw [same]
    exact ⟨closed,fun i => (ok.start.ready.2 i).grow grow⟩
  have state : Blocks.State v db ids (slotBank (window y K) m) m := by
    apply state_heap ok.state
    change (Store.base (R:=16) (K:=8) (⟨y.reg ∘ reg,K⟩ : Raw 24)).reg=_
    rw [same];rfl
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  refine ⟨y,handles_,start,state.erase p big live,fr.table.more more,?_,?_⟩
  · rw [ranks]
    intro r hr
    by_cases same : r=Slot.target v p live
    · subst r
      exact ⟨erased_present v p big live,out.current⟩
    rw [others _ same];exact PointsTo.more (fr.other r hr same) more
  · rw [ranks]
    intro r hr
    by_cases same : r=Slot.target v p live
    · subst r
      exact fun _ i id => (Word.ptr.inj (at_.stored.symm.trans id)) ▸ fr.fresh
    rw [others _ same]
    exact ok.empty r hr

theorem Result.layout (out : Result big at_ s t K) (fr : Context at_ T₀)
    (old : Lift.Layout c v d db ids s m w H mate (some fb))
    (ready : Descent.Ready t K nextMate z frame) (closed : Closed K)
    (keep : Kept H w mate K z nextMate) :
    Lift.Layout c (v.erase p big live).ret d db ids t m z K nextMate (some fb) := by
  obtain ⟨h,fixed,cuts⟩ := old.cuts
  obtain ⟨_,_,_,_,_,_,reg⟩ := out.actual
  refine ⟨out.waiting fr old.ranks ready closed,
    ⟨h,fixed.kept ⟨keep.spare⟩,cuts.change (reg 35 (by decide)) (reg 36 (by decide))⟩,?_⟩
  rw [erased_live]
  intro q hq
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
  exact (old.points q mem).grow keep ((fr.points q mem ne).more (out.copies fr).1) rfl

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
