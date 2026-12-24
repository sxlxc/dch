module

public import DCH.Hull.ChartEpochTicketArenaReplayStep
import Mathlib.Tactic

/-! Actual replay of the retired point stream, using one tracked insertion per coordinate. -/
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
open Slot.Primary.Lift hiding Host logical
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

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

namespace Tracked
open ArenaChart
variable {caller : Rows 8} {source dest : Memory8}


namespace Rebuild

variable {head_ cur tail : Word}

def rate (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  22*insertPrice rates hs j+10

theorem rate_bound (rates : Rates) (hs : Merger.Spec ops rep φ C) :
    ∃C,∀j,rate rates hs j≤C*(j+1) := by
  obtain ⟨c,h⟩ := insertPrice_linear rates hs
  refine ⟨22*c+10,fun j => ?_⟩
  have := h j
  rw [rate,Nat.add_mul,Nat.mul_assoc]
  omega

set_option maxRecDepth 6000 in
theorem restore_runs (rates : Rates) (big : 256≤j) (head_ : Word)
    (old : Ready source caller past a cap fee ∅ a.data.count)
    (empty : pendingPoints a past=∅)
    (es : Entries (Arena.project caller) cur ps)
    (once : ps.Nodup) (away : ∀p∈ps,p∉a.data.live)
    (room : Within j (a.data.count+ps.length)) :
    ∃t w,∃b : State hs baseHeap j,∃m q future,
      restore.Runs (source.extend (stream head_ cur)) (t.extend (closed head_)) w (source.size+w) ∧
      Ready t caller future b m q ∅ b.data.count ∧
      b.data.live=ps.toFinset ∪ a.data.live ∧ b.data.count=a.data.count+ps.length ∧
      pendingPoints b future=∅ ∧ w+potential rates t caller future b q ∅≤
        potential rates source caller past a fee ∅+rate rates hs j*ps.length+5 := by
  induction ps generalizing cur source a past cap fee with
  | nil =>
    change cur=.nil at es
    subst cur
    exact ⟨source,5,a,cap,fee,past,(finished ..).mono le_rfl (by omega),old,
      by simp,rfl,empty,by simp [add_comm]⟩
  | cons p ps ih =>
    rw [List.length_cons] at room
    obtain ⟨off,nd⟩ := List.nodup_cons.mp once
    obtain ⟨tail,scan,more_,ne⟩ := fetch_runs head_ old.1 es
    have ok : Within j (a.data.count+1) := room.weaken (by omega)
    obtain ⟨v,w,b,m,q,future,T,go,next,live_,num,eq,paid⟩ :=
      (old.2.entered p).insert rates big (argument (logical source) p)
        (by rw [Finset.union_empty];exact away _ List.mem_cons_self)
        (Nat.le_of_succ_le ok.1) (by simpa using ok)
    rw [empty] at eq
    have erased : T=∅ := Finset.subset_empty.mp (eq ▸ next.1)
    subst T
    rw [Finset.union_empty,Finset.union_empty] at live_
    rw [Finset.card_empty,Nat.add_zero,Nat.add_zero] at num
    change (edit false).Runs (enter (logical source) p) v w ((logical source).size+w) at go
    rw [logical_size] at go
    obtain ⟨u,ins,same,listed,fee_⟩ := invoke old.1 go
    have next_ : Ready u caller future b m q ∅ b.data.count := by
      rw [num]
      exact ⟨listed,same.symm ▸ next⟩
    have sep (x : Point) (hx : x∈ps) : x∉b.data.live := by
      rw [live_,Finset.mem_insert]
      exact not_or.mpr ⟨fun e => off (e ▸ hx),away x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨t,l,c,m',q',end_,rest,ready,live',count',eq',debit⟩ :=
      ih next_ eq more_ nd sep (room.weaken (by rw [num];omega))
    refine ⟨t,18*w+10+l,c,m',q',end_,step head_ ne scan ins rest (by omega),ready,?_,?_,eq',?_⟩
    · rw [live',live_,List.toFinset_cons]
      ext x
      simp only [Finset.mem_insert,Finset.mem_union]
      tauto
    · rw [count',num,List.length_cons]
      omega
    rw [List.length_cons,Nat.mul_succ]
    unfold rate potential at *
    omega

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
