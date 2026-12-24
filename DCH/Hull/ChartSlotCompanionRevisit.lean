module

public import DCH.Hull.ChartSlotCompanionChart
import Mathlib.Tactic

/-! Recover the very next public deletion and density decision from that same rebuilt state. -/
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

open Paper.Refresh (Decision LowerTree Header header_after)
variable {n : ExtractorMove.Mem}

theorem revisit (entry : q.Entered rep m pivot send ps a)
    (recurse : q.Recurse rep m pivot send ps Q step live budget)
    (done_ : q.Repaired rep m pivot send ps step a cache table f n b)
    (below : ∀k z,q.Framed rep m pivot send ps k z → LowerTree d live root leaf k z.store) :
    ∃ sib ys cm tab,b.tree=.fork sib (.leaf ys) cm tab ∧
      ∀p∈UpperChain b.store,(∀x∈newlyVisible b.store (b.store.erase p),live x=true) →
        ∀ (take : Bool) (E : Routine 16 9),
          Decision d live step root leaf child q.fork.upper
            (n.put 0 (.ptr (d.base p))) b sib ys cm tab p take E := by
  obtain ⟨sib,ys,cm,tab,shape,header⟩ := header_after (q.site entry recurse) done_.rebuilt
    (fun _ _ state => state.header)
  refine ⟨sib,ys,cm,tab,shape,?_⟩
  intro p hp good take E
  have count : FingerTree.Code.read n.heap leaf 2=some (.scalar q.fork.upper.length) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,posted,_⟩ := done_.rebuilt.layout
    exact posted.count_
  exact (Paper.Refresh.Origin.flushed (m:=n.put 0 (.ptr (d.base p))) take done_.origin
    below count hp (by simp [Store.put]) good).decision shape header

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
