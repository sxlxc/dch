module

public import DCH.Hull.ChartEpochTicketDeferred
public import DCH.Hull.ChartEpochTicketTreeHistory
import Mathlib.Tactic

/-! Repeated hidden deletions use the same edit routine as visible calls. Their precondition can be checked at the start, and they leave each stored tree intact through the final command. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open LowHistory (Request Runs result issued)
open Parametric.Outer Kinetic.Tournament
namespace Mixed

namespace Forest

variable {xs : List Request} {w peak : ℕ}

open Slot.Primary.Grove (Archived ArchivedForest Postponed original)
variable {past : Archived rep j} {ps : List Point}

/-- None of the listed live points occurs on its own block's exposed chain. -/
def Unpublished (a : State hs baseHeap j) (ps : List Point) :=
  ∀q∈ps,∃ h : q∈a.data.live,¬Visible a q h

theorem Unpublished.tail (ok : Unpublished a (p::ps)) (nd : (p::ps).Nodup)
    (big : 256≤j) (mem : p∈a.data.live) (hidden : ¬Visible a p mem) :
    Unpublished (a.erase p big mem).ret ps := by
  let b := (a.erase p big mem).ret
  intro q hq
  obtain ⟨live,miss⟩ := ok q (List.mem_cons_of_mem _ hq)
  have next : q∈b.data.live := by
    rw [show b.data.live=a.data.live.erase p from erased_live a p big mem]
    exact Finset.mem_erase.mpr ⟨fun e => (List.nodup_cons.mp nd).1 (e ▸ hq),live⟩
  refine ⟨next,?_⟩
  let u := Slot.target b q next
  have state := (Postponed.start a).erase p big mem hidden
  have belongs := state.current next
  have same : u=Slot.target a q live := by
    by_contra ne
    exact Finset.disjoint_left.mp
      (state.apart u (Slot.target_active b q next) _
        (by rw [(Slot.erase_order a p big mem).1];exact Slot.target_active a q live) ne)
      belongs (target_member a q live)
  intro hit
  have label := state.hull u (Slot.target_active b q next)
  rw [same] at label
  have here : q∈Owner.chain b u := hit
  rw [same,label] at here
  exact miss here

def retirements (ps : List Point) : List Request := ps.map fun p => (true,p)

set_option maxRecDepth 4096 in
theorem postpone (rates : Rates) (big : 256≤j) (old : RootedChart hs j s frame (ArchivedForest a past) a cap fee)
    (nd : ps.Nodup) (ok : Unpublished a ps) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Trace s t w (s.size+w) (retirements ps) ∧
      RootedChart hs j t frame (ArchivedForest b past) b m q ∧
      b.data.live=a.data.live \ ps.toFinset ∧ b.data.count=a.data.count ∧
      m≤cap+ps.length ∧ w+rates.fullCredit b q≤rates.fullCredit a fee+ps.length*rates.pruneBudget hs j := by
  induction ps generalizing s a cap fee with
  | nil =>
    exact ⟨s,0,a,_,_,⟨rfl,rfl,le_rfl⟩,old,by simp,rfl,le_rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨mem,hidden⟩ := ok p List.mem_cons_self
    obtain ⟨u,m,n,q,step,next,growth,paid⟩ :=
      (old.argument p).postpone rates p big mem (next_argument s p) repairArm hidden
    have new_ : RootedChart hs j u frame (ArchivedForest (a.erase p big mem).ret past)
        (a.erase p big mem).ret m q :=
      next.imply fun _ _ _ _ h => h.hidden p big mem hidden
    obtain ⟨t,w,b,m',q',loop,done,live,count,space,cost⟩ :=
      ih new_ (List.nodup_cons.mp nd).2 (ok.tail nd big mem hidden)
    have right := a.erase_ok p big mem base_mono
    rw [right.2.1] at live
    rw [right.1] at count
    refine ⟨t,n+w,b,m',q',loop.prepend (d:=true) (p:=p) step.peak_by_time,
      done,?_,count,?_,?_⟩
    · rw [live];ext z;simp [and_assoc,and_left_comm]
    · rw [List.length_cons];omega
    · rw [List.length_cons,Nat.succ_mul];omega

theorem postpone_from_cover (rates : Rates) (big : 256≤j)
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (nd : ps.Nodup) (ok : Unpublished a ps) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Trace s t w (s.size+w) (retirements ps) ∧
      RootedChart hs j t frame (ArchivedForest b (original a)) b m q ∧
      b.data.live=a.data.live \ ps.toFinset ∧ b.data.count=a.data.count ∧
      m≤cap+ps.length ∧ w+rates.fullCredit b q≤rates.fullCredit a fee+ps.length*rates.pruneBudget hs j :=
  postpone rates big (old.imply (fun _ _ _ _ h => ⟨Postponed.start a,h⟩)) nd ok

end Forest
end Mixed
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
