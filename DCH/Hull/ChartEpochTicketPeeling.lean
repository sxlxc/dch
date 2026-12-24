module

public import DCH.Hull.ChartEpochTicketPeel
import Mathlib.Tactic

/-! Execute a sequence of visible deletions with exact set difference, total report size and one shared peak bound. -/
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

def VisibleOrder (S : Finset Point) : List Point → Prop
  | [] => True
  | p::ps => p∈UpperChain S ∧ VisibleOrder (S.erase p) ps

def replyVolume (S : Finset Point) : List Point → ℕ
  | [] => 0
  | p::ps => (Slot.Primary.Grove.packet S p).length+replyVolume (S.erase p) ps

def Deletions (s t : Work 105) (w peak : ℕ) : List Point → Prop
  | [] => s=t ∧ w=0 ∧ s.size≤peak
  | p::ps => ∃u n m,w=n+m ∧ eraseTree.Runs (nextRequest s p) u n peak ∧
      Deletions u t m peak ps

theorem Deletions.enlarge {ps : List Point} {w peak cap : ℕ}
    (go : Deletions s t w peak ps) (more : peak≤cap) : Deletions s t w cap ps := by
  induction ps generalizing s w with
  | nil => exact ⟨go.1,go.2.1,go.2.2.trans more⟩
  | cons p ps ih =>
    obtain ⟨u,n,m,eq,step,tail⟩ := go
    exact ⟨u,n,m,eq,step.mono le_rfl more,ih tail⟩

theorem VisibleOrder.length {S : Finset Point} {ps : List Point} (ok : VisibleOrder S ps) :
    ps.length≤S.card := by
  induction ps generalizing S with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have lower := ih ok.2
    have live := upperVertices_subset _ (mem_upperChain.mp ok.1)
    have pos := Finset.card_pos.mpr ⟨p,live⟩
    rw [Finset.card_erase_of_mem live] at lower
    rw [List.length_cons];omega

set_option maxRecDepth 4096 in
theorem peel (rates : Rates) (big : 256≤j)
    (few : degree j<2*rankBudget j) {cap fee : ℕ}
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (count : a.data.count=degree j) (limit : a.data.live.card≤degree j)
    (ps : List Point) (seen : VisibleOrder a.data.live ps) :
    ∃t w,∃b : State hs baseHeap j,∃m q,
      Deletions s t w (s.size+w) ps ∧ RootedChart hs j t frame (forest b) b m q ∧
      b.data.live=a.data.live \ ps.toFinset ∧ b.data.count=degree j ∧
      w+rates.fullCredit b q+13922*replyVolume a.data.live ps≤
        rates.fullCredit a fee+eraseAllowance rates hs j*ps.length := by
  induction ps generalizing a s cap fee with
  | nil => exact ⟨s,0,a,cap,fee,⟨rfl,rfl,le_rfl⟩,old,by simp,count,by simp [replyVolume]⟩
  | cons p ps ih =>
    have live := upperVertices_subset _ (mem_upperChain.mp seen.1)
    obtain ⟨u,m,n,q,run,next,paid⟩ := peel_one rates big few old count limit seen.1 live
    have exact_ := a.erase_ok p big live base_mono
    obtain ⟨t,r,b,size,fee',tail,final_,result,num,bill⟩ := ih next (exact_.1.trans count)
      (by rw [exact_.2.1];exact (Finset.card_le_card (Finset.erase_subset _ _)).trans limit)
      (by rw [exact_.2.1];exact seen.2)
    rw [exact_.2.1] at result bill
    have space := run.output_size
    refine ⟨t,n+r,b,size,fee',⟨u,n,r,rfl,run.mono le_rfl (by omega),tail.enlarge (by omega)⟩,
      final_,?_,num,?_⟩
    · rw [result]
      ext x
      simp
      tauto
    rw [replyVolume,List.length_cons,Nat.mul_succ]
    omega

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
