module

public import DCH.Hull.ChartSlotGroveDormantSlots
import Mathlib.Tactic

/-! The lower parent Replace reads the actual return packet. Its receipt identifies the visited sibling vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

abbrev Lower (v : Layer hs ranks d p H) (s t : Store 16 9) (skipped : List Point) (loc : Point → ℕ) :=
  let c := v.pair.fork.lowerCache
  Issued d s t v.pair.fork.childDir c.l c.r c.a c.b c.entries v.before v.side p
    (packet v.chosen.lines p) skipped loc

theorem lower_runs (pending : Dormant v s.heap w)
    (slot : s.reg 0=.ptr v.y.addr) (links : s.reg 2=head v.pair.fork.lower)
    (packet_ : Packet d s.heap (packet v.chosen.lines p) (s.reg 1)) :
    ∃skipped t loc,call.Runs s t
      (cost v.before (packet v.chosen.lines p) (packet v.lines p) skipped)
      (s.size+2*(packet v.chosen.lines p).length+(packet v.lines p).length) ∧
      Lower v s t skipped loc := by
  have entry := lower_fields pending _ v.middle
  rw [v.py] at entry
  obtain ⟨ns,apart⟩ := low_names pending links
  obtain ⟨legal,eq,away,dis,replies⟩ := v.lower
  rw [←eq] at dis replies
  obtain ⟨skip,t,loc,run,done_⟩ := call_runs s pending.lower_ready rfl pending.lower_clean
    v.lower_bases ns apart slot entry packet_ (fun _ hit => (v.fresh hit).2.2.2) legal away dis v.lower_private
  rw [←replies]
  exact ⟨skip,t,loc,run,done_⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
