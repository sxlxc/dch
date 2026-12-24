module

public import DCH.Hull.ChartEpochTicketRanked
public import DCH.Hull.ChartEpochTicketTreeWidth
import Mathlib.Tactic

/-! Interleave insertions, multi-block promotions, and deletions of visible vertices on one store. The admissibility test uses only live points and the number of insertions. -/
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

def Allowed (j : ℕ) (S : Finset Point) (n : ℕ) : List Request → Prop
  | [] => True
  | (false,p)::xs =>
    p∉S ∧ n+1≤2^(j+1) ∧ Fits j (S.card+1) (n+1) ∧ Allowed j (Insert.insert p S) (n+1) xs
  | (true,p)::xs =>
    p∈UpperChain S ∧ Fits j S.card n ∧ Allowed j (S.erase p) n xs

def edit (erase : Bool) := if erase then eraseTree else Terminal.add

abbrev Update := Bool → Routine (9+(width+105)) 6

def Execution (prog : Update) (s t : Work 105) (w peak : ℕ) : List Request → Prop
  | [] => s=t ∧ w=0 ∧ s.size≤peak
  | (del,p)::xs => ∃u n m,w=n+m ∧
      (prog del).Runs (nextRequest s p) u n peak ∧ Execution prog u t m peak xs

abbrev Trace := Execution edit

variable {prog : Update}

theorem Execution.enlarge (old : Execution prog s t w peak xs) (more : peak≤cap) :
    Execution prog s t w cap xs := by
  induction xs generalizing s w with
  | nil => exact ⟨old.1,old.2.1,old.2.2.trans more⟩
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    obtain ⟨u,n,m,eq,step,tail⟩ := old
    exact ⟨u,n,m,eq,step.mono le_rfl more,ih tail⟩

theorem Execution.prepend {d : Bool} {u : Work 105} {m n : ℕ}
    (tail : Execution prog u t m (u.size+m) xs)
    (call : (prog d).Runs (nextRequest s p) u n (s.size+n)) :
    Execution prog s t (n+m) (s.size+(n+m)) ((d,p)::xs) := by
  have size := call.output_size
  exact ⟨u,n,m,rfl,call.mono le_rfl (by omega),tail.enlarge (by omega)⟩

def bill (rates : Rates) (hs : Merger.Spec ops rep φ C) (j n : ℕ) : List Request → ℕ
  | [] => 0
  | (false,_)::xs => rates.insertBudget hs*(j+1)+bill rates hs j (n+1) xs
  | (true,_)::xs => highBudget rates hs j (2*rankBudget j) (Nat.log 2 n)+bill rates hs j n xs

set_option maxRecDepth 4096 in
theorem execute (rates : Rates) (big : 256≤j)
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (ok : Allowed j a.data.live a.data.count xs) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Trace s t w (s.size+w) xs ∧
      RootedChart hs j t frame (forest b) b m q ∧
      b.data.live=LowHistory.result a.data.live xs ∧ b.data.count=issued a.data.count xs ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+bill rates hs j a.data.count xs := by
  induction xs generalizing s a cap fee with
  | nil => exact ⟨s,0,a,_,_,⟨rfl,rfl,le_rfl⟩,old,rfl,rfl,by simp [bill]⟩
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d with
    | false =>
      obtain ⟨fresh,room,few,tail⟩ := ok
      obtain ⟨u,m,n,q,step,next,_,paid⟩ := (old.argument p).expand_queue rates p big room fresh
        (next_argument s p) (few.short big a p room fresh) (forest_step hs big a p room fresh)
      have right := a.add_ok p big room fresh base_mono
      obtain ⟨t,w,b,m',q',loop,done,set_,cnt,cost⟩ :=
        ih next (by rw [right.2.1,right.1];exact tail)
      rw [right.2.1] at set_
      rw [right.1] at cnt cost
      refine ⟨t,n+w,b,m',q',loop.prepend step.peak_by_time,done,set_,cnt,?_⟩
      rw [bill]
      omega
    | true =>
      obtain ⟨seen,few,tail⟩ := ok
      have live : p∈a.data.live := upperVertices_subset _ (mem_upperChain.mp seen)
      have bound : (Owner.removedLines a p live).card<2*rankBudget j :=
        few.target big a p live
      obtain ⟨u,m,n,q,step,next,paid⟩ := erase_visible rates big (old.argument p)
        (next_argument s p) (from_hull a p live seen) bound bound.le le_rfl
      have right := a.erase_ok p big live base_mono
      obtain ⟨t,w,b,m',q',loop,done,set_,cnt,cost⟩ :=
        ih next (by rw [right.2.1,right.1];exact tail)
      rw [right.2.1] at set_
      rw [right.1] at cnt cost
      refine ⟨t,n+w,b,m',q',loop.prepend step,done,set_,cnt,?_⟩
      rw [bill]
      omega

theorem start (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (old : Cold s j) (ok : Allowed j ∅ 0 xs) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Trace s t w (s.size+w) xs ∧
      RootedChart hs j t s.heap (forest b) b m q ∧
      b.data.live=LowHistory.result ∅ xs ∧ b.data.count=issued 0 xs ∧
      w+measured.fullCredit b q≤measured.credit (startState hs j) 0+bill measured hs j 0 xs := by
  have clear : ∀d db m H,forest (startState hs j) d db m H := by
    intro d db m H r hr
    exact (List.not_mem_nil hr).elim
  have pay := execute measured big (.initial old (frame:=s.heap) rfl clear) ok
  have first : measured.fullCredit (startState hs j) 0=measured.credit (startState hs j) 0 := by
    rw [Rates.fullCredit,extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]
  rw [first] at pay
  exact pay

end Forest

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
