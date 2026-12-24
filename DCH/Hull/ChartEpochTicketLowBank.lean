module

public import DCH.Hull.ChartEpochTicketLowRank
import Mathlib.Tactic

/-! Couple the resident potential and the symbolic account on the same instruction trace. Keep both comparison costs opaque to the arithmetic proofs. -/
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

structure Rates where
  first : ℕ
  later : ℕ
  comparison : ℕ
  init_eq : plantRate keyTime navTime=first
  renew_eq : JournalAdapter.multiplier keyTime navTime=later
  compare_eq : navTime=comparison

def measured : Rates := ⟨_,_,_,rfl,rfl,rfl⟩

def Rates.scale (r : Rates) := insertionScale r.first r.later
def Rates.credit (r : Rates) (a : State hs baseHeap j) (fee : ℕ) :=
  fee+r.scale*a.data.balance
def Rates.budget (r : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (erase : Bool) :=
  let op := Tagged.factor hs baseHeap.toVerticalHeap
  if erase then removePrice j+r.scale*(op*((j+1)+(j^4*logBudget (j^4))^2))
    else (r.scale*op+insertionSlack r.comparison)*(j+1)

private theorem combine_insert {w fee q time after before scale rate slack j : ℕ}
    (paid : w+q≤fee+(scale*time+slack*(j+1)))
    (funded : time+after≤before+rate*(j+1)) :
    w+(q+scale*after)≤fee+scale*before+(scale*rate+slack)*(j+1) := by
  have h := Nat.mul_le_mul_left scale funded
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc] at h
  rw [Nat.add_mul]
  omega

private theorem combine_erase {w fee q time after before scale rate cost : ℕ}
    (paid : w+q≤fee+cost) (funded : time+after≤before+rate) :
    w+(q+scale*after)≤fee+scale*before+(cost+scale*rate) := by
  have h := Nat.mul_le_mul_left scale ((Nat.le_add_left after time).trans funded)
  rw [Nat.mul_add] at h
  omega

theorem Low.view (old : Low hs j s frame a cap fee) :
    ∃h,s.heap=h ∪ frame ∧ h.Disjoint frame ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project h) (s.extra (operand 105 1)) := by
  cases old with
  | initial cold eq =>
    have blank : s.extra (operand 105 1)=.nil :=
      cold.empty _ (JournalAdapter.separated 1 (Fin.natAdd 39 (5 : Fin 66)))
    refine ⟨∅,by simpa using eq,?_,fun _ => 0,fun _ => ∅,blank,?_⟩
    · intro i hi
      obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
      simp at rd
    · intro i path
      rcases path with ⟨x,hit⟩|⟨x,hit⟩ <;> exact (List.not_mem_nil hit).elim
  | live eq dis active _ => exact ⟨_,eq,dis,active.layer⟩

theorem Low.insert_paid (r : Rates) (old : Low hs j s frame a cap fee) (rank : SingleRank a)
    (p : Point) (big : 256≤j) (fresh : p∉a.data.live) (arg : Argument s p)
    (limit : a.data.count+1<degree j) :
    ∃room,let job := a.add p big room fresh
    let space := cap+insertionRoom j job.time
    ∃t m w q,add.Runs s t w (space+frame.keys.card) ∧
      Low hs j t frame job.ret m q ∧ SingleRank job.ret ∧ m≤space ∧
      w+r.credit job.ret q≤r.credit a fee+r.budget hs j false := by
  have bound : degree j≤j := (epoch_scales big).2.2.2.2
  have room : a.data.count+1≤2^(j+1) := (limit.le.trans bound).trans
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) Nat.lt_two_pow_self))
  obtain ⟨t,k,d,g,w,B,run,heap,sep,next,paired,_,_,space,paid⟩ :=
    old.step r.init_eq r.renew_eq r.compare_eq p big room fresh arg (rank.slot limit)
  have funded := (a.add_ok p big room fresh base_mono).2.2
  exact ⟨room,t,_,w,_,run,.live heap sep next paired,rank.push p big room fresh limit,space,
    combine_insert (scale:=r.scale) paid funded⟩

theorem Low.erase_paid (r : Rates) (old : Low hs j s frame a cap fee) (rank : SingleRank a)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) :
    let job := a.erase p big live
    ∃t m w q,Terminal.erase.Runs s t w (cap+eraseRoom j+frame.keys.card) ∧
      Low hs j t frame job.ret m q ∧ SingleRank job.ret ∧ m≤cap+12 ∧
      w+r.credit job.ret q≤r.credit a fee+r.budget hs j true := by
  obtain ⟨t,m,w,q,run,next,space,paid⟩ := old.erase rank p big live arg
  have funded := (a.erase_ok p big live base_mono).2.2
  exact ⟨t,m,w,q,run,next,rank.pull p big live,space,combine_erase (scale:=r.scale) paid funded⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
