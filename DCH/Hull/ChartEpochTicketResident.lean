module

public import DCH.Hull.ChartEpochTicketFetch
import Mathlib.Tactic

/-! Route the dispatcher's line argument to the native resident edit. Only the scratch registers and port three can change. -/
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

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

structure Scratch (Y : Bank W) where
  work : Fin 39 ↪ Fin K
  ranks : ∀j l,work j≠Y.saved l
  tickets : ∀j l,work j≠W.bank l
  count : ∀j,work j≠W.header.live
  points : ∀j,work j≠W.header.points
  release : ∀j,work j≠W.header.arena

namespace Scratch
variable (S : Scratch Y)
def route : Fin 39 ↪ Fin (9+K) where
  toFun j := if j=0 then port 3 else slot (S.work j)
  inj' := by
    intro i j eq
    dsimp only at eq
    split_ifs at eq
    · subst_vars; rfl
    · exact (slot_ne _ _ eq.symm).elim
    · exact (slot_ne _ _ eq).elim
    · apply S.work.injective; simpa [slot] using eq

def remove := RegisterMap.program (BucketMemory.Native.lookupRoute .actual true) S.route

def Fixed (s t : Memory K 6) : Prop :=
  ∀j,(∀n,S.work n≠j) → t.extra j=s.extra j

theorem runs (s : Memory K 6) (old : Joint c.registry c.extra c.pages c.page c.point
    s.heap idx.db.links f) (align : Aligned c.registry c.page f idx.db)
    (valid : Valid hp.toVerticalHeap c.point idx.db) (line : c.line i)
    (arg : s.reg (port 3)=.ptr (c.registry.nodes.address (.line i))) :
    let dest := idx.db.links.actual.owner i
    let out := (BucketMemory.erase hp.toVerticalHeap c.point idx.db i).ret
    ∃t n,S.remove.Runs s t n (s.size+roomPeak f c.page dest) ∧ S.Fixed s t ∧
      ∃g,Transition c.registry c.extra c.pages c.page c.point s.heap t.heap f g out ∧
        n+c.assets g≤c.assets f+roomCost f c.page true dest+198 := by
  obtain ⟨u,b,n,go,edit,paid⟩ := BucketMemory.Native.erase_runs
    (RegisterMap.gather S.route s) old align valid line arg
  let t := RegisterMap.store S.route s.reg u
  have run := RegisterMap.runs _ S.route s.reg go
  rw [RegisterMap.store_gather] at run
  refine ⟨t,n,run,?_,b,edit,paid⟩
  intro j out
  apply RegisterMap.outside
  intro n
  change (if n=0 then port 3 else slot (S.work n))≠slot j
  split
  · exact (slot_ne _ _).symm
  · exact Roster.different (out _)

end Scratch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
