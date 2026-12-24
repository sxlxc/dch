module

public import DCH.Hull.ChartSlotOwnerPrice
import Mathlib.Tactic

/-! Insert the redirect between packed promotion and publication. Clear temporary external pointers before reopening the packed heap. -/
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

def reset : Note := ops [.assignment (.clear 0),.assignment (.clear 1),
  .assignment (.clear 2),.assignment (.clear 3)]
def moved : Code37 := .seq 0 redirect (reset.code 0)
def resetRegs (s : Desk) := (((s.put 0 .nil).put 1 .nil).put 2 .nil).put 3 .nil

theorem reset_held (s : Desk) : Held s (resetRegs s) := by
  intro i hi
  have ne (j : Fin 37) (lt : j.val<4) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
  simp [resetRegs,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 2 (by decide)),
    Function.update_of_ne (ne 1 (by decide))]

theorem Held.opened {t : Desk} (held : Held s t) (ok : Opened H ((ports s).reg ∘ reg)) :
    Opened H ((ports (resetRegs t)).reg ∘ reg) := by
  refine ⟨ok.1,?_⟩
  intro i
  have all_ := held.trans (reset_held t)
  by_cases hi : 4 ≤ i.val
  · have eq : ((ports (resetRegs t)).reg ∘ reg) i=((ports s).reg ∘ reg) i :=
      all_ ⟨i.val,by omega⟩ hi
    rw [eq];exact ok.2 i
  · have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> exact fun _ eq => by contradiction

theorem Held.handles_eq {t : Desk} (held : Held s t) :
    handles (ports t)=handles (ports s) := by
  funext i;fin_cases i
  · exact held 5 (by decide)
  · exact held 10 (by decide)
  · exact held 12 (by decide)
  · exact held 13 (by decide)
  · exact held 14 (by decide)
  · exact held 25 (by decide)

structure Directory (c : Config) (g : Point → ℕ) (book frame : Rows 6) (S : Finset Point) : Prop where
  distinct : Set.InjOn g (↑S)
  origins : ∀q∈S,Origin c g frame q
  allocated : ∀q∈S,g q∈book

variable {e : Slot.Table (epochHeight j)} {x : Rows 6}

set_option maxRecDepth 4096 in
theorem moved_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {a : Blocks.Work} (original : Blocks.State v db ids a x) (old : Position v db g book)
    (ext : db.Extends e) (s : Desk)
    (ok : Occupied (v.add p big room fresh_).ret d e js (ports s) m w (book ∪ frame) H mate)
    (apart : book.Disjoint frame) (pick : Picked v (v.add p big room fresh_).ret e (s.reg 8))
    (cards : ∀q∈(v.add p big room fresh_).ret.data.live,Paired c H w mate d q)
    (dir : Directory c g book frame (v.add p big room fresh_).ret.data.live) :
    let b := (v.add p big room fresh_).ret
    let cost := (Journal.emitAdd v p big room fresh_).primary
    ∃t k,moved.Runs s t (17*cost+54) s.size ∧
      Occupied b d e js (ports t) m w (k ∪ frame) H mate ∧ k.Disjoint frame ∧
      Position b e g k ∧ Held s t ∧
      ∃r,r∈b.data.frame.epoch.head.ranks.flatten ∧ Redirect g (chain b r) (.ptr (e.addr r)) book k := by
  obtain ⟨r,carried,addr⟩ := pick
  obtain ⟨hr,size⟩ := price v p big room fresh_ original carried
  have src := load s ok addr hr cards
  have input : Layout book w frame s :=
    Layout.opened ok.start.data.union ok.start.data.disjoint apart
  obtain ⟨u,k,run,done_,edit,held⟩ := redirect_runs s input src
    (fun q hq => ⟨dir.origins _ (member hq),dir.allocated _ (member hq)⟩)
  rw [addr] at edit
  have new_ := old.promote p big room fresh_ original ext hr carried edit dir.allocated dir.distinct
  have ev : reset.exec u=some (resetRegs u) := rfl
  have both := Routine.seq_runs 0 run (reset.sound 0 ev).1
  have time : Script.cost reset=8 := rfl
  obtain ⟨heap,safe,free⟩ := done_.assemble
  have kept := held.trans (reset_held u)
  refine ⟨resetRegs u,k,both.mono (by omega) (max_le le_rfl run.output_size),
    ?_,free,new_,kept,r,hr,edit⟩
  exact reframe ok heap safe kept.handles_eq (held.opened ok.start.ready)

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
