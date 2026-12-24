module

public import DCH.Hull.ChartBucketRisePatchProbeRegisters
import Mathlib.Tactic

/-! Pass both loaded operand pointers to the wider split-capable handler. Account for operand setup and expose the amortized cost on the same symbolic publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys hiding Report
open Growth.Epoch (slot slot_ne)
open Growth.Epoch.Journal (Driver State one)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open scoped Classical

variable {K : ℕ} {c : Config} {idx : Epoch} {q own frame after : Rows 6} {fb : Row} {m b : Fleet}
    {ids : List ℕ} {ticket : Point→ℕ} {N M k : ℕ} {rs : List Report}
    {tree : Sentinels.Symbolic.Tree (k+1)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j : ℕ}



open Kinetic (degree)
open Seek.Up.Flat (Local Retained)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort
  (degreeSlot Allows bill amount capacity)
open Sentinels.Symbolic (endpoints)
variable {post : Config} {e : Extras} {time : ℕ} {s t : Work K}
local notation "IP" => Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published



namespace Expanded
open Seek.Up.Flat.Rise (width_)
open Seek.Up.Flat.Rise.Adapter (L Program)
open Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Seek.Up.Flat.Rise.past
local notation "ProbeRate" => Seek.Up.Flat.Rise.Adapter.Probe.rate

variable {src dst : Wide K} {extra e₀ : Fin width_→Word}


open Perturb Filter
abbrev W (K : ℕ) := width_+K
variable {src₀ dst₀ : Mem}


def program (K : ℕ) := invoke K (Seek.Up.Flat.Rise.Adapter.Probe.publish (Routine.skip _ _))
def driver (cursor : Fin K) (erase : Routine (9+(width+W K)) 6) : Driver (width+W K) :=
  ⟨callerLane cursor,program K,erase⟩
def multiplier (N M : ℕ) := ProbeRate N M+72

theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (s : Wide K)
    (old : Endpoint c m s.heap frame idx fb q (s.extra (operand (W K) 2)))
    (root_ : s.extra (operand (W K) 1)=c.root)
    (lines : Packet.LineStack c q (s.reg (port 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (port 4)) rs)
    (logical : Stream.Legal c idx ids ticket rs)
    (room : accepts c idx ids ticket rs)
    (degree_ : s.extra (degreeLane (W K))=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t post b e time,(program K).Runs s t (time+5) (s.size+(time+5)) ∧ Saved s t ∧
      t.extra (degreeLane (W K))=s.extra (degreeLane (W K)) ∧
      PP N M c post idx q frame fb ids ticket rs m b e (localStore (launch s)) (localStore t) time := by
  obtain ⟨packet,gone,root,nav⟩ := routed s
  rw [←packet] at born
  rw [←gone] at lines
  rw [←nav] at old
  obtain ⟨dst,e₀,post,b,e,time,go,done⟩ :=
    Seek.Up.Flat.Rise.Adapter.Probe.publish_runs limit compareTime large logical
      (before:=localStore (launch s)) old (root.trans root_) lines born ((launch_degree s).trans degree_)
      room (temp (launch s)) (Routine.skip _ _)
  obtain ⟨t,run,eq,keep⟩ := invoke_runs s go
  subst dst
  exact ⟨t,post,b,e,time,run.peak_by_time,keep,done.degree_.trans (launch_degree s),done⟩

theorem charged (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j)
    (done : PP N M c post idx q frame fb ids state.book.tag rs m b e src₀ dst₀ time) :
    let out := one state idx (.publish ids rs)
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c idx η ids state.book.tag rs,Split.Separated p.old →
      time+5+(atExtra post e).potential b out.ret.data+ProbeClock M c p.past≤
        c.potential m idx+allowance M post idx ids state.book.tag rs+multiplier N M*out.time+
        ProbeClock M c (ProbePast p (endpoints rs)) := by
  have direct := Nat.mul_le_mul_left (ProbeRate N M) (clock_le state decode tags level idx ids rs)
  have pos := Nat.mul_le_mul_left 72 (Growth.Epoch.Journal.one_pos state idx (.publish ids rs))
  dsimp only [multiplier]
  filter_upwards [done.paid] with η cost
  intro p sep
  have paid := cost p sep
  rw [project state (done.resume.point.trans decode) (done.resume.tag.trans tags)
    (done.resume.exponent.trans level)] at paid
  rw [Nat.add_mul]
  omega

end Expanded
end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
