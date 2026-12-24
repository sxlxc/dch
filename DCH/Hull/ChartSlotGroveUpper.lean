module

public import DCH.Hull.ChartSlotGroveExtractorRoute
import Mathlib.Tactic

/-! Replace at the extractor receives the lower output packet as is and visits no opposite-side elements. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

abbrev Upper (v : Layer hs ranks d p H) (s t : Store 16 9) (loc : Point → ℕ) :=
  let c := v.pair.fork.upperCache
  Issued d s t v.pair.fork.topDir c.l c.r c.a c.b c.entries (side v.lines) false p
    (packet v.lines p) [] loc

theorem fresh_top {q : Point} (hit : p∈packet S q) : p∉(side S).points := by
  have hidden := (packet_source hit).2.2
  change p∉(UpperChain S).toFinset∪(UpperChain ∅).toFinset
  simp only [SingletonEdit.Upper.empty,List.toFinset_nil,Finset.union_empty,List.mem_toFinset,hidden,not_false_eq_true]

theorem upper_runs (pending : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (same : b.heap=t.heap) (slot : b.reg 0=.ptr v.x.addr)
    (arg : b.reg 1=t.reg 0) (links : b.reg 2=head v.pair.fork.upper) :
    ∃u name,call.Runs b u (cost (side v.lines) report_ report_ [])
      (b.size+2*(report_).length+(report_).length) ∧ Upper v b u name := by
  have entry := upper_fields pending _ v.top
  rw [v.px] at entry
  have copy : ∀i∈v.pair.fork.upper.map Merger.Physical.Cell.addr,b.heap.lookup i=s.heap.lookup i :=
    fun _ hi => (congrArg (fun a : Rows 9 => a.lookup _) same).trans
      (lower_public pending low (List.map_append .. ▸ List.mem_append_right _ hi))
  have field : Wire.word b.heap v.x.addr 3=some (.ptr (locate v.pair.fork.upperCache.entries p)) := by
    rw [Wire.word,FingerTree.Code.read,copy _ (List.mem_map_of_mem v.top)];exact entry
  have packet_ : Packet d b.heap report_ (b.reg 1) := by rw [same,arg];exact lower_packet low
  obtain ⟨ns,apart⟩ := high_names pending links
  obtain ⟨legal,eq,away,dis,replies⟩ := extractor v.hit
  rw [←eq] at dis replies
  obtain ⟨skip,u,name,run,done_⟩ := call_runs b (upper_ready pending low) same.symm (upper_clean pending low)
    v.upper_bases (ns.frame copy) apart slot field packet_ (fun _ hit => fresh_top hit) legal away dis v.upper_private
  have nil : skip=[] := by
    have zero := done_.receipt.limit
    change skip.length≤(UpperChain ∅).length at zero
    simpa [SingletonEdit.Upper.empty] using zero
  subst skip
  rw [replies] at run
  exact ⟨_,_,run,done_⟩

theorem upper_packet (high : Upper v b u name) :
    Packet d u.heap report_ (u.reg 0) := by
  obtain ⟨_,_,out⟩ := high.outcome
  obtain ⟨_,_,_,transfer,_⟩ := out.resident
  have out_ := transfer.packet
  change Packet d u.heap ((side v.lines).report ((side v.lines).replace false p report_)) (u.reg 0) at out_
  rw [(extractor v.hit).2.1,(extractor v.hit).2.2.2.2] at out_
  exact out_

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
