module

public import DCH.Hull.ChartSlotTaggedEntry
import Mathlib.Tactic

/-! Physical properties of block roots that pass through promotion, owner writes and journal execution. -/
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

open Buckets (Config)
variable {c : Config}


abbrev Shape (j : ℕ) := JoinDelete.Physical.Directory → Slot.Table (epochHeight j) →
  Rows 6 → Rows 9 → Prop

def anyShape (j : ℕ) : Shape j := fun _ _ _ _ => True

def Carries (v : Tagged hs hp j) (p : Point) (big : 256≤j)
    (room : v.data.count+1≤2^(j+1)) (fresh_ : p∉v.data.live)
    (prior next_ : Shape j) : Prop :=
  ∀ {d : JoinDelete.Physical.Directory} {db : Slot.Table (epochHeight j)} {ids : List ℕ}
    {m w frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ} {c : Config},
    prior d db m H → ∀ (s : Panel) (_wait : Waiting v d db ids (handles (panel s)) m w H mate)
    (_eq : s.heap=w ∪ frame) (_dis : w.Disjoint frame)
    (_cards : ∀q∈v.data.live,Paired c H w mate d q)
    (_x : s.reg 0=.scalar p.1) (_y : s.reg 1=.scalar p.2)
    (_arg : s.reg 32=exponent c p) (_handle : s.reg 33=incidence c p)
    (_active : c.line (c.tag p)),
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedEntry.Runs s t (2121*(j+1)+79828*price+703) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧ Spared H w mate K z next ∧
      Routed v b db e m k H K (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ d'.base p∉H ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      next_ d' e k K ∧ (∀q∈b.data.live,Paired c K z next d' q) ∧
      ∀change∈Group.Native.added p es,Group.Writer.Safe b.data.live change ∧
        (∀q∈change.1,Group.Writer.TaggedBase c z d' q) ∧
        (∀q∈change.2,Group.Writer.TaggedBase c z d' q)

/-- Old base addresses survive, the inserted point has a fresh base and
only the slot selected by the carry may change among the known slots. -/
def Promoted (v b : Tagged hs hp j) (p : Point) (prior : Shape j) : Shape j :=
  fun d' e k K => ∃d db m H slot,prior d db m H ∧ db.Extends e ∧
    (∀q∈v.data.live,d'.base q=d.base q) ∧ d'.base p∉H ∧ Routed v b db e m k H K slot

theorem promotion (v : Tagged hs hp j) (p : Point) (big room fresh_) (prior : Shape j) :
    Carries v p big room fresh_ prior (Promoted v (v.add p big room fresh_).ret p prior) := by
  intro d db ids m w frame H mate c saved s wait eq dis cards x y arg handle active
  obtain ⟨t,k,z,K,next,d',e,js,run,fin,safe,slot,commands,grow,fresh,bases,post⟩ :=
    packed_entry_fresh v p big room fresh_ s wait eq dis cards x y arg handle active
  exact ⟨t,k,z,K,next,d',e,js,run,fin,safe,slot,commands,grow,fresh,bases,
    ⟨d,db,m,H,_,saved,grow,bases,fresh,slot⟩,post⟩

theorem carries_any (v : Tagged hs hp j) (p : Point) (big room fresh_) :
    Carries v p big room fresh_ (anyShape j) (anyShape j) := by
  intro d db ids m w frame H mate c saved s wait eq dis cards x y arg handle active
  obtain ⟨t,k,z,K,next,d',e,js,run,fin,safe,slot,commands,grow,fresh,bases,post⟩ :=
    packed_entry_fresh v p big room fresh_ s wait eq dis cards x y arg handle active
  exact ⟨t,k,z,K,next,d',e,js,run,fin,safe,slot,commands,grow,fresh,bases,trivial,post⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
