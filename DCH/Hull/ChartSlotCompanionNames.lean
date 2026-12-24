module

public import DCH.Hull.ChartSlotCompanionVisit
import Mathlib.Tactic

/-! The public handle, parent slot and all newly visible packet bases remain at their old addresses after the checked deletion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}

local notation "raw_" => native s_ heap

open Lift.Companion (launch launch_runs finish finish_runs Open)
open Paper.Refresh (Decision LowerTree checkedFirst throughReport)
variable {e t : Lift.Companion.Packed 16} {back : Rows 6} {n : ExtractorMove.Mem}
  {used : ℕ} {next : ℕ → ℕ}

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
open ForkPath
open Merger (LocatorTable CallResult)
variable {q}


local notation "visitCredit" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "visitRate" => (Uniform.rate meter+412+437+2114)

variable {take : Bool} {E : Routine 16 9}

theorem Reopened.smaller
    (called : q.Reopened rep pivot send ps step a cache table f n b e back frame J next used s_ heap) :
    b.store ⊆ S∪T := by
  obtain ⟨z,ans,dir,low,high,P,Q,es,bindings,out,eq,_,_,_,_,_,_,_,_,_,
    u,leaf_,state,_⟩ := called.native.rebuilt.layout
  change q.Framed rep raw_ pivot send ps u z at state
  rw [eq]
  change z.store ∪ (UpperChain (vertexFinset (a.store∪([] : List Point).toFinset))).toFinset ⊆ _
  refine Finset.union_subset state.smaller ?_
  rw [called.entered.points,List.toFinset_nil,Finset.union_empty]
  intro x hx
  exact upperVertices_subset _ (mem_vertexFinset.mp
    (upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp hx))))

theorem Reopened.announced
    (called : q.Reopened rep pivot send ps step a cache table f n b e back frame J next used s_ heap)
    (sub : Extends K heap) (fixed : ∀i∈heap.keys,g i=i) (news : Packet (directory g d) L (report_ b p) w) :
    Packet d L (report_ b p) w := by
  obtain ⟨cs,hd,thread,seq,base⟩ := news.contents
  refine ⟨cs,hd,thread,seq,?_⟩
  intro c hc
  have hit : c.point∈report_ b p := seq ▸ List.mem_map_of_mem hc
  have member := called.smaller (Finset.mem_of_mem_erase
    (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hit).1)))
  obtain ⟨r,rd,_⟩ := called.entered.owners_ _ member
  have live : d.base c.point∈heap.keys :=
    Finmap.mem_of_lookup_eq_some (sub _ _ (q.extends_ _ _ rd))
  exact (base _ hc).trans (fixed _ live)

def inspect (take : Bool) (E : Routine 16 9) := checkedFirst take E (.skip ..)

theorem Visit.inspect_runs (V : Visit d live step root leaf child X n b p take E) :
    (inspect take E).Runs (n.put 0 (.ptr (d.base p)))
      (loaded V.dest child leaf V.sib.store (V.xs.toFinset.erase p))
      (V.ticks+21) (n.size+4*b.store.card) := by
  by_cases need : needsExtraction V.sib.store (V.xs.toFinset.erase p)
  · have bound := V.through.output_size
    change V.dest.size≤n.size+4*b.store.card at bound
    have go := V.more (.skip ..) _ _ _ need (Routine.skip_runs _)
    exact go.mono le_rfl (max_le le_rfl bound)
  exact (V.keep (.skip ..) .leaf need).1

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
