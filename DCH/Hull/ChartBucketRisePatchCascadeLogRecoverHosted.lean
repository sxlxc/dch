module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverHome
import Mathlib.Tactic

/-! Account for both memory barriers and the release list on each edit. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical
open Buckets (Config Fleet)
open Buckets.Renew.JournalAdapter (Work)
open Slot.Primary.Grove (Archived original)
open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
local notation "slots_" => Buckets.Renew.JournalAdapter.InPlace.Expanded.W 105
variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j N M n fee : ℕ}
  {a b : State hs baseHeap j} {past : Archived rep j} {R T : Finset Point}
  {frame : Rows 6} {big : 256≤j} {p : Point} {del : Bool}
set_option maxRecDepth 6000
open Buckets.Renew (width)
local notation "narrow" => Buckets.Renew.JournalAdapter.InPlace.Expanded.project
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count : ℕ}

namespace Framed
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

def input (home : Home) (p : Point) :=
  (home.put (Arena.port (Arena.port (1 : Fin total))) (.scalar p.1)).put
    (Arena.port (Arena.port (2 : Fin total))) (.scalar p.2)

theorem logical_input (home : Home) (p : Point) :
    logical (input home p)=Tracked.input (logical home) p := by
  have put (s : Home) (d : Fin arity) (w : Word) :
      logical (s.put (Arena.port d) w)=(logical s).put d w := by
    simp only [logical,Store.put]
    congr 1
    funext i
    by_cases h : i=d
    · subst i;simp
    simp [h,Arena.port]
  rw [input,put,put];rfl

theorem Resident.given (old : Resident home caller past a fee R n) (p : Point) :
    Resident (input home p) caller past a fee R n := by
  refine ⟨(old.listed.put _ _ (Protection.scalar_avoids _ _)).put _ _
    (Protection.scalar_avoids _ _),?_⟩
  rw [logical_input];exact old.ready.given _

def locked (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  SplitSession.Allocated.baseline hs measured.key measured.nav j

theorem lower (big : 256≤j) (a : State hs baseHeap j) (fee : ℕ)
    (past : Archived rep j) (R : Finset Point) :
    locked hs j≤credit measured a fee past R :=
  (SplitSession.Allocated.bound_below big measured.key measured.nav (j^4) a fee past).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

def reserve (s : Home) (frame : Rows 10) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) (R : Finset Point) :=
  688*(credit measured a fee past R-locked hs j)+payment s frame

def price (hs : Merger.Spec ops rep φ C) (j : ℕ) (d₀ : Bool) :=
  688*tariff measured hs j d₀+166

def edit (d₀ : Bool) : Program := Arena.program (Reserve.call (Recover.edit d₀))

theorem Resident.edit {d₀ : Bool} (big : 256≤j)
    (old : Resident home caller past a fee R n)
    (legal : (editOp d₀ p).legal (a.data.live ∪ R))
    (load_ : Load j (a.data.count+R.card) d₀)
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (editsCount d₀ (a.data.count+R.card))) :
    ∃t w,∃b : State hs baseHeap j,∃q future U l,
      (Framed.edit d₀).Runs (input home p) t (18*(38*w+9)) (home.size+1+w) ∧
      Resident t caller future b q U l ∧
      b.data.live ∪ U=(editOp d₀ p).apply (a.data.live ∪ R) ∧
      b.data.count+U.card≤editsCount d₀ (a.data.count+R.card) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      18*(38*w+9)+reserve t caller future b q U≤reserve home caller past a fee R+price hs j d₀ := by
  obtain ⟨v,w,b,q,future,U,l,go,post,result,count,seen,paid⟩ :=
    old.ready.edit measured big legal load_ lim room
  rw [←logical_input,logical_size] at go
  obtain ⟨t,run,eq,spine⟩ := (old.given p).listed.edit go
  refine ⟨t,w,b,q,future,U,l,run,⟨spine,eq.symm ▸ post⟩,result,count,seen,?_⟩
  have low := lower big a fee past R
  have high := lower big b q future U
  have size := run.output_size
  have le := old.listed.card
  unfold reserve price payment
  omega

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
