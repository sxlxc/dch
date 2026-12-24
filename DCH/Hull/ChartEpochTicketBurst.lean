module

public import DCH.Hull.ChartEpochTicketDigits
import Mathlib.Tactic

/-! A cold start, the first carry, and a further insertion in the same physical store. This test is quantified over the actual point list. -/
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

open LowHistory (Request Runs result issued)

variable {xs : List Request} {r₀ : Rates}


open Parametric.Outer
open Kinetic.Tournament

namespace Mixed

def insertions (ps : List Point) : List Request := ps.map (fun p => (false,p))

theorem admissible (a : State hs baseHeap j) (big : 256≤j) (ps : List Point)
    (distinct : ps.Nodup) (fresh : ∀p∈ps,p∉a.data.live)
    (room : a.data.count+ps.length≤2^(j+1)) (few : a.data.live.card+ps.length<2*rankBudget j) :
    Legal big a (insertions ps) := by
  induction ps generalizing a with
  | nil => exact .nil _
  | cons p ps ih =>
    rw [List.length_cons] at room few
    have absent := fresh p List.mem_cons_self
    have size : a.data.count+1≤2^(j+1) := by omega
    obtain ⟨miss,nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨issued_,live,_⟩ := a.add_ok p big size absent base_mono
    refine .add size absent (by omega) (ih _ nodup ?_ ?_ ?_)
    · intro q h
      rw [live,Finset.mem_insert]
      exact fun m => m.elim (fun e => miss (e ▸ h)) (fresh q (.tail _ h))
    · rw [issued_];omega
    · rw [live,Finset.card_insert_of_notMem absent];omega

theorem added (ps : List Point) (S : Finset Point) (n : ℕ) :
    LowHistory.result S (insertions ps)=ps.toFinset ∪ S ∧
    issued n (insertions ps)=n+ps.length := by
  induction ps generalizing S n with
  | nil => simp [insertions,LowHistory.result,LowHistory.issued]
  | cons p ps ih =>
    change LowHistory.result (Insert.insert p S) (insertions ps)=_ ∧
      issued (n+1) (insertions ps)=_
    rw [(ih _ (n+1)).1,(ih (Insert.insert p S) _).2]
    constructor
    · ext x
      simp only [List.mem_toFinset,List.mem_cons,Finset.mem_union,Finset.mem_insert]
      tauto
    · rw [List.length_cons];omega

theorem burst (hs : Merger.Spec ops rep φ C) (big : 256≤j) (old : Cold s j)
    (ps : List Point) (distinct : ps.Nodup) (few : ps.length<2*rankBudget j) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Runs s t w (s.size+w) (insertions ps) ∧
      Low hs j t s.heap b m q ∧ b.data.live=ps.toFinset ∧ b.data.count=ps.length ∧
      w+measured.fullCredit b q≤measured.credit (startState hs j) 0+
        budget measured hs j (insertions ps) := by
  have cap : ps.length≤2^(j+1) := by
    have small : rankBudget j≤j := (epoch_parameters big).2.2.2.1
    have power : j<2^j := Nat.lt_two_pow_self
    rw [pow_succ];omega
  have legal := admissible (startState hs j) big ps distinct (fun _ _ => Finset.notMem_empty _)
    (by change 0+_≤_;omega) (by change 0+_<_;omega)
  obtain ⟨t,w,b,m,q,run,next,live,count,paid⟩ := from_empty hs big old legal
  rw [(added ps _ 0).1,Finset.union_empty] at live
  rw [(added ps ∅ _).2,Nat.zero_add] at count
  exact ⟨t,w,b,m,q,run,next,live,count,paid⟩

theorem first_carry (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=33) :
    ∃t w,∃ b : State hs baseHeap 256,∃m q,Runs s t w (s.size+w) (insertions ps) ∧
      Low hs 256 t s.heap b m q ∧ b.data.live=ps.toFinset ∧
      b.data.frame.epoch.head.ranks.map List.length=[1,1] ∧
      w+measured.fullCredit b q≤measured.credit (startState hs 256) 0+
        budget measured hs 256 (insertions ps) := by
  have size : degree 256=32 := by decide
  have upper : rankBudget 256=52 := by decide
  obtain ⟨t,w,b,m,q,run,next,live,count,paid⟩ :=
    burst hs le_rfl old ps distinct (by rw [len,upper];decide)
  have shape := rank_sizes b (by rw [count,len,size];decide)
  rw [count,len,size] at shape
  exact ⟨t,w,b,m,q,run,next,live,shape,paid⟩

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
