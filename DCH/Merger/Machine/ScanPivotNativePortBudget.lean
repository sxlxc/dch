module

public import DCH.Merger.Machine.ScanPivotNativePortInvoke
import Mathlib.Tactic

/-! The exact dispatch includes entry, source reads, the full certificate execution, link fields and publication. Even at peak the extra link fields fit in a constant multiple of manager space. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


open History
open RimDelete (packetSize count_delta report_delta visible_count)
variable {links : Table ans.state} {before after : State} {e : Request}
local notation "total_" => RimDelete.count I
local notation "input_" => RimDelete.count before.input

def revised (r : ℕ) := r+240
def enlarge (r : ℕ) := 7*r+480
local notation "rate_" => revised Books.rate
local notation "cap_" => enlarge Books.rate

theorem Good.charge (g : Good bank I loc book) :
    total_+I.visible.length≤2*Books.ops.space bank.paper := by
  have vis := visible_count I
  let b := bank.paper.base
  obtain ⟨_,_,st,_⟩ := (g.attached b.root b.selected).tags
  have current := (b.uniform b.root b.selected).2.1
  have count : RimDelete.count I≤(b.view b.root b.selected).size := by
    have input := st.ready.1
    have first := b.root.inner.length (b.view b.root b.selected).core.raw.inputs
    rw [input] at first
    obtain ⟨a,a'⟩ := first
    obtain ⟨l,r⟩ := b.root.outer.length I
    unfold Labelled.Manager.size Labelled.Core.size RimDelete.count
    rw [input,a,a']
    simp only [Tie.Coding.paint,List.length_map]
    omega
  change _≤2*(25*b.volume)
  omega



private theorem clock_paid {a b c r n m : ℕ} (bound : a+b≤c+r*(1+n+m)) :
    a+240+126*n+94*m+b≤c+revised r*(1+n+m) := by
  unfold revised
  rw [Nat.add_mul]
  omega

private theorem peak_paid {a b k r n m t u : ℕ}
    (room : a≤r*(1+n+m))
    (prev : b≤r*(1+n))
    (fresh : k≤r*(1+t))
    (visible : u≤t)
    (delta : t+1=n+m) (s : ℕ) :
    s+a+3*b+3*k+240+126*m+94*u≤s+enlarge r*(1+n+m) := by
  unfold enlarge
  have bound := fresh.trans (Nat.mul_le_mul_left r (show 1+t≤1+n+m by omega))
  have old := prev.trans (Nat.mul_le_mul_left r (show 1+n≤1+n+m by omega))
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem Invoked.time (call : Invoked D h dir l r before bank book e ans links after s t i) :
    clock e.packet.length ans+Books.potential ans.state ≤
      Books.potential bank.paper+rate_*e.units before.input := by
  obtain ⟨_,order,_,cost,_⟩ :=
    Books.replace_correct call.prior.ready call.eligible.edit call.manager
  have len : ans.output.length=(e.output before.input).length := by rw [order,List.length_map];rfl
  rw [len] at cost
  rw [clock,len,Request.units]
  exact clock_paid cost

theorem Invoked.space (call : Invoked D h dir l r before bank book e ans links after s t i) :
    peak s bank e.packet.length ans≤
      before.heap.keys.card+cap_*(1+input_+e.packet.length) := by
  obtain ⟨rep,order,_,_,room⟩ := Books.replace_correct call.prior.ready call.eligible.edit call.manager
  have prev := Books.live_bound call.prior.ready
  have fresh := Books.live_bound rep
  have delta := count_delta (Symbolic.Rep.legal call.prior.ready) call.eligible.edit
  have size : s.size=before.heap.keys.card := by change s.heap.keys.card=_;rw [call.input]
  have visible : ans.output.length≤RimDelete.count (e.next before.input) := by
    rw [order,List.length_map]
    exact (List.length_filter_le _ _).trans (visible_count _)
  rw [Nat.add_assoc 1] at prev
  rw [Nat.add_assoc 1] at fresh
  rw [Nat.add_assoc 1 before.input.left.length before.input.right.length] at room
  rw [peak,size]
  exact peak_paid room prev fresh visible delta _

theorem Invoked.correct (call : Invoked D h dir l r before bank book e ans links after s t i) :
    let report := e.output before.input
    (report.map after.loc).map (peek t.heap)=report.map some ∧
    Transfer D t.heap report (t.reg 0) (publicTable after.loc t.heap)
      (Stored D dir l r after.a after.b after.input after.loc) ∧
    (∀q∈before.input.points,after.loc q=before.loc q) ∧
    clock e.packet.length ans+Books.potential ans.state ≤
      Books.potential bank.paper+rate_*(1+e.packet.length+report.length) ∧
    peak s bank e.packet.length ans≤before.heap.keys.card+cap_*(1+input_+e.packet.length) :=
  ⟨call.changed.output,by rw [call.update];exact call.changed.packet,
    call.changed.stable,call.time,call.space⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
