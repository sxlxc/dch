module

public import DCH.Hull.ChartEpochTicketTracked
public import DCH.Hull.ChartSlotEraseCommand
import Mathlib.Tactic

/-! From registry delivery through line registration and the full carry to the exact command queue. This theorem measures the same embedded execution that produces the returned heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


def Bank.Pending (Z : Bank W) (b : State hs hp j) (links : Buckets.Lines.Links)
    (cs : List SCall) (m : Store K 6) : Prop :=
  ∃v addr td c dir table ids x w H mate fb book g,
    Tracked W b v addr td m ∧
    WithLinks c b dir table ids (Z.view m) x w H mate (some fb) book g links ∧
    Outside c m.heap w book td v.live ∧ Contacts b.book m.heap g td ∧
    ReadyQueue c w fb (m.reg (Z.saved 19)) cs

set_option maxRecDepth 4096 in
theorem Delivered.insert_runs (big room fresh) (ok : P.Delivered X mono P.wiring.add
    a (a.add p big room fresh).ret p cr t h frame)
    (ready : ∀m,P.Current X mono a cr m → Z.Ready a m) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after,Z.insert.Runs t r (2169*(j+1)+80075*plan.primary+1583)
      (t.size+334*plan.primary+35) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Z.Pending b a.data.idx.db.links plan.journal.ret ⟨r.extra,after⟩ := by
  obtain ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,r,book,g,i,post,hit,coord,old,safe,input⟩ :=
    ok.ranks big room fresh ready
  obtain ⟨u,b,full,k,z,M,mate',d',e,js,held,next,inner_,f,run,out,queue,_,_,_,_,same,change,
    ext,cells,eq,_,_,heap,split_,dis,_⟩ :=
    registeredInsert_runs a p big room fresh old.ranks input
  have away := (post.indexed.locate hit).2
  obtain ⟨after,cut,contacts,stable⟩ := safe.complete (h:=(Z.gather t).heap)
    ok.heap ok.disjoint (area post) hit away coord old.contacts same change ext cells eq heap split_ dis
  let y := (a.add p big room fresh).ret
  have part : Buckets.Lines.Restored (withBook b y.book) after full.heap frame z next td v.live :=
    ⟨cut.split,cut.apart,cut.read,cut.away,cut.tickets⟩
  obtain ⟨trim,apart⟩ := out.trim (Z.save_retained t full after) part
  have track := Z.track post stable (level_of_layout out.layout)
  refine ⟨Z.save t full,after,Z.store_runs run,cut.split,cut.apart,v,addr,td,_,d',e,js,k,z,
    M,mate',_,next,f,track,trim,apart,contacts,?_⟩
  change ReadyQueue _ _ _ ((Z.save t full).extra (Z.saved 19)) _
  rw [Z.save_private _ (by decide) (by decide) (by decide)]
  exact (ReadyQueue.of_ready queue).more (Buckets.PairPage.mask_keep _ _)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
