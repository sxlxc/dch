module

public import DCH.Hull.ChartEpochTicketFinish
import Mathlib.Tactic

/-! The dispatcher advances just the cursor in private memory. The slot table, ticket tree, scan handles and clock remain available to the callee. -/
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

variable {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

def Bank.shift (Y : Bank W) (m : Store K 6) (u : Word) : Store K 6 :=
  ⟨Function.update m.reg (Y.saved 19) u,m.heap⟩

theorem Bank.keep_view (Y : Bank W) (m : Store K 6) (u : Word) :
    Retained (Y.view m) (Y.view (Y.shift m u)) := by
  have same (i : Fin 39) (ne : i≠19) :
      (Y.view (Y.shift m u)).reg i=(Y.view m).reg i :=
    Function.update_of_ne (Y.saved.injective.ne ne) _ _
  refine ⟨?_,same 35 (by decide),same 36 (by decide),same 37 (by decide)⟩
  funext i
  fin_cases i
  · exact same 5 (by decide)
  · exact same 10 (by decide)
  · exact same 12 (by decide)
  · exact same 13 (by decide)
  · exact same 14 (by decide)
  · exact same 25 (by decide)

theorem Tracked.shift (ok : Tracked W a v addr td m) (Y : Bank W) (u : Word) :
    Tracked W a v addr td (Y.shift m u) := by
  have eq : (W.saved (Y.shift m u)).reg=(W.saved m).reg := by
    funext i
    exact Function.update_of_ne (Y.outside 19 (Fin.castAdd 1 i)) _ _
  have same (i) (ne : i≠Y.saved 19) : (Y.shift m u).reg i=m.reg i :=
    Function.update_of_ne ne _ _
  refine ⟨?_,?_,ok.roster,?_,ok.indexed,ok.book.model,?_,?_⟩
  · rw [same _ (by rw [← Y.level]; exact Y.saved.injective.ne (by decide))]
    exact ok.level
  · rw [same _ (Y.count 19).symm];exact ok.count
  · rw [same _ (Y.points 19).symm];exact ok.first
  · unfold TicketTree.Numbers;rw [eq];exact ok.book.count
  · rw [eq];exact ok.book.root_

theorem Bank.keep_layout (Y : Bank W) {c dir table ids x w H mate r book g}
    (old : WithLinks c a dir table ids (Y.view m) x w H mate r book g links) (u : Word) :
    WithLinks c a dir table ids (Y.view (Y.shift m u)) x w H mate r book g links := by
  have kept := Y.keep_view m u
  refine ⟨?_,old.tag,?_,old.read,old.off,old.apart,old.old,old.cells,old.stored,old.names⟩
  · exact old.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
      kept.same kept.top kept.bottom
  · rw [kept.number];exact old.count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
