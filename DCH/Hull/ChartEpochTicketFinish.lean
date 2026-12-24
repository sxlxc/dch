module

public import DCH.Hull.ChartEpochTicketInsert
public import DCH.Hull.ChartEpochCommands
import Mathlib.Tactic

/-! At the empty queue the symbolic evaluator supplies the final incidence links. Reattach the current arena enumeration to the same roster and rank state. -/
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


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

theorem Bank.Pending.finish (pending : Y.Pending a a.data.idx.db.links [] m)
    (header : W.header.Stored j a.data.scan.ret m) :
    m.reg (Y.saved 19)=.nil ∧ Y.Ready a m := by
  obtain ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,fb,book,g,tracked,lay,away,cells,stop⟩ := pending
  obtain ⟨all_,release,nodup,cover,head⟩ := header.records
  let z : Roster.Image a := {v with all_:=all_}
  have index := tracked.indexed
  exact ⟨stop,z,addr,td,⟨⟨tracked.level,tracked.count,tracked.roster,release,nodup,cover,
    tracked.first,head⟩,⟨index.index,index.unique,index.matches_,index.separate,
      index.names.below,index.names.read⟩,tracked.book⟩,c,dir,table,ids,x,w,H,mate,some fb,
    book,g,lay,away,cells⟩

theorem finish_ready (loaded : Loaded P.compiler a idx [] cr m)
    (packet : P.packet a idx [] cr m → Z.Pending a idx.db.links [] m)
    (cursor : P.driver.cursor=Z.saved 19) :
    m.reg P.driver.cursor=.nil ∧ Z.Ready a m := by
  have result := packet loaded.queued.2
  have final_ : a.data.idx=idx := loaded.index
  rw [←final_] at result
  rw [cursor]
  exact result.finish loaded.header

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
