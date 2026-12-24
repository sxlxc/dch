module

public import DCH.Hull.ChartEpochTicketMixed
import Mathlib.Tactic

/-! Derive the exact population of the first two ranks from the tagged trace, including exhausted blocks. Deletions leave this count unchanged. -/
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

def digits (g n : ℕ) : List ℕ :=
  if n=0 then [] else if n<g then [n] else [n-g,1]

theorem digits_step {ι : Type} {bs : List (List ι)} {g n : ℕ} (r : ι)
    (size : 2≤g) (room : n+1<2*g) (before : bs.map List.length=digits g n) :
    ((Kinetic.plan g bs).finish r).map List.length=digits g (n+1) := by
  by_cases empty : n=0
  · subst n
    simp only [digits,ite_true,List.map_eq_nil_iff] at before
    subst bs
    rw [show digits g (0+1)=[1] by simp [digits,show 1<g by omega]]
    rfl
  simp only [digits,ite_eq_right empty] at before
  by_cases small : n<g
  · rw [ite_eq_left small] at before
    rcases bs with _|⟨q,qs⟩
    · contradiction
    simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at before
    obtain ⟨rfl,rfl⟩ := before
    by_cases short : q.length+1<g
    · simp [Kinetic.plan,short,Kinetic.Plan.finish,digits]
    · have next : q.length+1-g=0 := by omega
      simp [Kinetic.plan,short,Kinetic.Plan.finish,digits,next]
  · rw [ite_eq_right small] at before
    rcases bs with _|⟨q,qs⟩
    · contradiction
    have len := (List.cons.inj before).1
    have tail := (List.cons.inj before).2
    have short : q.length+1<g := by omega
    have after : ¬n+1<g := by omega
    have plus : n+1-g=q.length+1 := by omega
    simp [Kinetic.plan,short,Kinetic.Plan.finish,digits,after,plus,tail]

theorem history_digits {U : Type} {E : ℕ→ℕ} {I : Instance U E} {point tag}
    {v : Dynamic hs I hp.toVerticalHeap point tag j} {ps n calls time prim}
    (tr : Dynamic.CostTrace v ps n calls time prim)
    (bound : v.outer.epoch.count<2*degree j) :
    v.outer.epoch.head.ranks.map List.length=digits (degree j) v.outer.epoch.count := by
  induction tr with
  | start => rfl
  | @add a ps n calls time prim prior p big room fresh ticket ih =>
    let z := a.outer.add p big room fresh
    obtain ⟨raw,head,_⟩ := add_origin hs a.outer.store (degree j) (rankBudget j) p z.data z.returned
    have eq : z.data.primary.head=z.after.epoch.head :=
      head.trans (congrArg Catalog.Store.head z.updated)
    obtain ⟨r,pick⟩ := Slot.choice a.outer.epoch.head p z.data.primary raw
    change z.after.epoch.count<2*degree j at bound
    change z.after.epoch.head.ranks.map List.length=digits (degree j) z.after.epoch.count
    rw [z.count] at bound
    rw [←eq,pick.ranks,z.count]
    exact digits_step r (epoch_parameters big).1 bound (ih (by omega))
  | @erase a ps n calls time prim prior i cell lookup alive big mon ih =>
    let z := a.outer.erase i cell lookup alive big mon
    change z.after.epoch.count<2*degree j at bound
    change z.after.epoch.head.ranks.map List.length=digits (degree j) z.after.epoch.count
    rw [z.ranks,z.count]
    exact ih (z.count ▸ bound)

theorem rank_sizes (a : State hs baseHeap j) (limit : a.data.count<2*degree j) :
    a.data.frame.epoch.head.ranks.map List.length=digits (degree j) a.data.count := by
  obtain ⟨v,_,_,_,_,_,eq,tr,_⟩ := a.data.history
  unfold TaggedPhase.count at *
  rw [←eq] at limit ⊢
  exact history_digits (hp:=baseHeap) tr.plain limit

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
