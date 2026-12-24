module

public import DCH.Hull.ChartBucketRisePatchPortPublish
public import DCH.Hull.ChartBucketRenewCommand
import Mathlib.Tactic

/-! The fitting endpoint handler uses exactly the driver's original register bank. Its degree word is passed unchanged to the next command. -/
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


def degreeLane (K : ℕ) := Fin.castAdd K degreeSlot
def handler (onSplit : Local) : Prog := Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.publish onSplit
def program (onSplit : Local) (K : ℕ) := invoke K (handler onSplit)
def driver (onSplit : Local) (cursor : Fin K) (erase : Routine (9+(width+K)) 6) : Driver (width+K) :=
  ⟨Fin.natAdd width cursor,program onSplit K,erase⟩

theorem away (i : Fin K) : degreeLane K ≠ Fin.natAdd width i := by
  intro eq
  exact saved degreeSlot i (congrArg slot eq)

theorem launch_degree (s : Work K) :
    (localStore (launch s)).reg degreeSlot=s.extra (degreeLane K) := by
  have ne (i) : embed K degreeSlot≠embed K (high i) :=
    fun eq => Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.aux_lane _ ((embed K).injective eq)
  change (launch s).reg (embed K degreeSlot)=s.reg (embed K degreeSlot)
  simp [launch,Store.put,ne]

def multiplier (N M : ℕ) := Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.rate N M+72

theorem charged (state : Growth.Epoch.Journal.State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j) {src dst : Mem}
    (done : IP N M c post idx q frame fb ids state.book.tag rs m b e src dst time) :
    let out := one state idx (.publish ids rs)
    amount N M c idx rs time+5+(atExtra post e).potential b out.ret.data≤
      c.potential m idx+allowance M post idx ids state.book.tag rs+multiplier N M*out.time := by
  have direct := Nat.mul_le_mul_left (Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.rate N M)
    (clock_le state decode tags level idx ids rs)
  have pos := Nat.mul_le_mul_left 72 (Growth.Epoch.Journal.one_pos state idx (.publish ids rs))
  have paid := done.paid
  rw [project state (done.resume.point.trans decode) (done.resume.tag.trans tags)
    (done.resume.exponent.trans level)] at paid
  dsimp only [multiplier]
  rw [Nat.add_mul]
  unfold bill at paid
  omega

set_option maxRecDepth 4096 in
theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (s : Work K)
    (old : Endpoint c m s.heap frame idx fb q (s.extra (operand K 2)))
    (root_ : s.extra (operand K 1)=c.root)
    (lines : Packet.LineStack c q (s.reg (port 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (port 4)) rs)
    (logical : Stream.Legal c idx ids ticket rs)
    (room : Allows c idx (endpoints rs))
    (degree_ : s.extra (degreeLane K)=.scalar ((degree c.exponent:ℕ):ℝ)) (onSplit : Local) :
    ∃t post b e time,(program onSplit K).Runs s t (amount N M c idx rs time+5)
        (capacity c idx frame s.size ids rs) ∧ Preserved s t ∧
      t.extra (degreeLane K)=s.extra (degreeLane K) ∧
      IP N M c post idx q frame fb ids ticket rs m b e (localStore (launch s)) (localStore t) time := by
  obtain ⟨packet,gone,root,nav⟩ := routed s
  rw [←packet] at born
  rw [←gone] at lines
  rw [←nav] at old
  obtain ⟨dst,post,b,e,time,go,done⟩ :=
    Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.publish_runs limit compareTime large
      (s₁:=localStore (launch s)) old (root.trans root_) lines born logical room
      ((launch_degree s).trans degree_) onSplit
  obtain ⟨t,run,eq,keep⟩ := invoke_runs s go
  subst dst
  exact ⟨t,post,b,e,time,run,keep,done.degree_.trans (launch_degree s),done⟩


end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
