module

public import DCH.Merger.Machine.ScanPivotNativePortProjected
import Mathlib.Tactic

/-! Every edge write, including the final guard, is in the dispatch clock. The concrete representation preserves published slot addresses and emits the ordered report packet. -/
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

local notation "rate_" => revised Books.rate
local notation "cap_" => enlarge Books.rate
variable {last : Store} {nextBook : LocatorTable} {jobs : List Request}
  {time high : ℕ} {calls : List (CallResult ResidentState)}

variable {X Y : Finset Point} {base end_ : ExtractorMove.Mem}
  {node : ℕ} {cells_ : List Cell} {n_ : ℕ}

open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))

variable {id : ℕ} {q₀ q₁ : Image c} {nextName : Point → ℕ}

variable {ids : List ℕ}

theorem Feed.exact_cost (run : Feed s ids t k) : k=(ids.length+1)*17 := by
  have value : fee=17 := by decide
  induction run with
  | end_ => exact value
  | cons _ _ ih => rw [value,List.length_cons,ih];omega

theorem Feed.limit (run : Feed s ids t k) : t.size≤s.size := by
  induction run with
  | end_ act => exact act.output_size
  | cons act _ ih => exact ih.trans act.output_size

theorem Signals.count {m : Memory}
    (run : Feed (begins ⟨w.regs,w.heap⟩) ids ⟨m.regs,m.heap⟩ ((j+1)*fee)) :
    ids.length=j ∧ m.heap.keys.card≤w.heap.keys.card := by
  have exact_ := run.exact_cost
  rw [show fee=17 by decide] at exact_
  exact ⟨by omega,run.limit⟩

theorem requestTime_covers (n m raw added work channel : ℕ)
    (charge : channel≤71*n+26*m+23) :
    7+2+(18*n+2)+3+9+(raw+added+work)+(37*n+76)+channel+1+(m+1)*fee+deliveryCost m≤
      requestTime n m raw added work := by
  have eq : fee=17 := by decide
  have cost := clock_closed 0 0 m
  unfold Compact.clock at cost
  rw [requestTime,eq]
  omega

theorem requestPeak_covers {u : Local} {m : Memory}
    {n report raw added work charged : ℕ}
    (dispatch : (Init.openSlot.code 0).Runs s u 7 s.size)
    (insert : (Borrowed.program d).Runs u ⟨w.regs,w.heap⟩ (37*n+76) (u.size+2*n))
    (pass : charged≤71*n+26*report+23)
    (repair : Feed (begins ⟨w.regs,w.heap⟩) ids ⟨m.regs,m.heap⟩ ((report+1)*fee))
    (q₀ q₁ : Image c) :
    max (u.size+2*n) (max m.heap.keys.card (w.heap.keys.card+report))+
      (raw+added+occupied q₀+64*work)+3*occupied q₀+3*occupied q₁+
      (18*n+2)+charged+ids.length≤requestPeak s q₀ q₁ n report raw added work := by
  have bound := dispatch.output_size
  have cap : w.heap.keys.card≤u.size+2*n := insert.output_size
  obtain ⟨count,max_⟩ := Signals.count repair
  rw [requestPeak]
  omega

theorem Concrete.correct
    (call : Concrete D h dir l r before q₀ name e after q₁ nextName s t i time high) :
    let report := e.output before.input
    (report.map after.loc).map (peek t.heap)=report.map some ∧
    Transfer D t.heap report (t.reg 0) (publicTable after.loc t.heap)
      (Stored D dir l r after.a after.b after.input after.loc) ∧
    (∀q∈before.input.points,after.loc q=before.loc q) ∧
    (∀q∈before.input.visible,∀j,
      Published before.heap dir l r before.a before.b before.input before.loc q j →
      Published after.heap dir l r after.a after.b after.input after.loc q j) ∧
    Config D h dir l r after q₁ nextName ∧
    time+phi q₁≤phi q₀+rate_*(1+e.packet.length+report.length) ∧
    high≤before.heap.keys.card+cap_*(1+input_+e.packet.length) := by
  refine ⟨call.changed.output,by rw [call.update];exact call.changed.packet,
    call.changed.stable,?_,call.next,call.elapsed,call.memory⟩
  intro q vis j prior
  rw [←call.output,call.update]
  exact call.changed.preserves q (upperVertices_subset _ (mem_upperChain.mp vis)) j (call.input ▸ prior)

private theorem concat {u v w a b m n r : ℕ}
    (first : a+v≤u+r*m) (rest : b+w≤v+r*n) : a+b+w≤u+r*(m+n) := by
  rw [Nat.mul_add]
  omega

private theorem nil_paid (n r : ℕ) : 0+n≤n+r*0 := by simp

theorem Path.paid
    (run : Path c D h dir l r before q₀ name jobs after q₁ nextName time high) :
    time+phi q₁≤phi q₀+rate_*units before.input jobs := by
  induction run with
  | nil => rw [units];exact nil_paid _ _
  | cons head _ ih =>
    rw [head.update] at ih
    rw [units]
    exact concat head.elapsed ih
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
