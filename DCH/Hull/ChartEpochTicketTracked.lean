module

public import DCH.Hull.ChartEpochTicketIndex
import Mathlib.Tactic

/-! Tree handles, point count and scan list after the private insertion returns. The reclaimable arena is a separate obligation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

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


variable {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

structure Tracked (W : Epoch.Registry.Wiring K) (a : State hs hp j) (v : Roster.Image a)
    (addr : Address → ℕ) (td : TicketTree.Directory) (m : Store K 6) : Prop where
  level : Header.Level (m.reg W.header.level) j
  count : Header.Count (m.reg W.header.live) a.data.scan.ret.length
  roster : Roster.At m.heap v.values v.links v.live
  first : m.reg W.header.points=Arena.front v.live .nil
  indexed : Roster.Indexed v addr m.heap td a.book
  book : TicketTree.Local m.heap (W.saved m) td a.book

theorem Bank.track (Z : Bank W) (old : W.Entry a v addr td a.book ⟨t.extra,h⟩ scope)
    (stable : Buckets.Lines.Intact h after td v.live) (level : Header.Level (full.reg 5) j) :
    Tracked W a v addr td ⟨(Z.save t full).extra,after⟩ := by
  obtain ⟨index,live⟩ := records old stable
  have eq : (W.saved ⟨(Z.save t full).extra,after⟩).reg=(W.saved ⟨t.extra,h⟩).reg := by
    funext i
    exact Z.save_kept (W.bank (Fin.castAdd 1 i)) (fun l => (Z.outside l _).symm)
  refine ⟨?_,?_,live,?_,index,index.index,?_,?_⟩
  · change Header.Level ((Z.save t full).extra W.header.level) j
    rw [← Z.level,Z.save_private _ (by decide) (by decide) (by decide)]
    exact level
  · change Header.Count ((Z.save t full).extra W.header.live) _
    rw [Z.save_kept _ Z.count]
    exact old.mounted.count
  · change (Z.save t full).extra W.header.points=_
    rw [Z.save_kept _ Z.points]
    exact old.mounted.first
  · unfold TicketTree.Numbers;rw [eq];exact old.book.count
  · rw [eq];exact old.book.root_

theorem level_of_layout {c d db ids m w H mate r} (ok :
    Layout c a d db ids (desk full) m w H mate r) : Header.Level (full.reg 5) j := by
  obtain ⟨s,same,ready⟩ := ok.ranks
  have eq : s.reg 5=full.reg 5 := congrFun same 0
  rw [← eq]
  exact ready.state.ready.level

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
