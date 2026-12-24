module

public import DCH.Merger.Machine.ScanPivotNativePortSequence
import Mathlib.Tactic

/-! Telescope the manager potential and count the peak of the same native packet history. No hidden opposing-side traversal remains in this execution. -/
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

private theorem concat {u v w a b m n r : ℕ}
    (first : a+v≤u+r*m) (rest : b+w≤v+r*n) : a+b+w≤u+r*(m+n) := by
  rw [Nat.mul_add]
  omega

private theorem nil_paid (n r : ℕ) : 0+n≤n+r*0 := by simp

theorem Executes.paid
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    time+Books.potential last.paper≤Books.potential bank.paper+rate_*units before.input jobs := by
  induction run with
  | nil => rw [units];exact nil_paid _ _
  | cons head _ ih =>
    rw [head.update] at ih
    rw [units]
    exact concat head.time ih

private theorem base_bound {n b r : ℕ} (limit : b≤r*(1+n)) (s : ℕ) :
    s+3*b≤s+0+enlarge r*(1+n+0) := by
  simp only [enlarge,Nat.add_zero,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem step_bound {n m k s u b v c x y r : ℕ}
    (a : x≤s+enlarge r*(1+n+k))
    (p : y≤u+b+enlarge r*(1+m+c))
    (size : u+2=s+v) (delta : m+1=n+k) :
    max x y≤s+(v+b)+enlarge r*(1+n+(k+c)) := by
  have := Nat.mul_le_mul_left (enlarge r) (show 1+n+k≤1+n+(k+c) by omega)
  have := Nat.mul_le_mul_left (enlarge r) (show 1+m+c≤1+n+(k+c) by omega)
  omega

theorem Executes.space
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    high≤before.heap.keys.card+volume before.input jobs+cap_*(1+input_+packetSize jobs) := by
  induction run with
  | nil ok prior =>
    have limit := Books.live_bound prior.ready
    rw [Nat.add_assoc 1] at limit
    exact base_bound limit _
  | @cons s u t e es a b i time high bank last book nextBook ans links calls head _ ih =>
    rw [head.update] at ih
    have delta := count_delta (Symbolic.Rep.legal head.prior.ready) head.eligible.edit
    have size : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    rw [volume,packetSize]
    exact step_bound head.space ih size delta

theorem Executes.counts
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    RimDelete.count after.input+jobs.length=input_+packetSize jobs ∧
    before.input.visible.length+volume before.input jobs≤
      after.input.visible.length+jobs.length+2*packetSize jobs ∧
    units before.input jobs+packetSize jobs=jobs.length+volume before.input jobs := by
  induction run with
  | nil => simp [packetSize,volume,units]
  | cons head _ ih =>
    obtain ⟨_,_,ready,_⟩ := head.old.resident.1.expose
    have delta := count_delta ready.legal head.eligible.edit
    have show_ := report_delta ready head.eligible.edit head.eligible.away
    rw [head.update] at ih
    simp only [volume,Request.volume,Request.next,Request.output,packetSize,List.length_cons,
      units,Request.units] at ih ⊢
    omega

theorem Executes.linear
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    units before.input jobs≤2*input_+3*packetSize jobs ∧
    volume before.input jobs≤ input_+3*packetSize jobs := by
  obtain ⟨count,volume,units⟩ := run.counts
  have visible := visible_count after.input
  omega
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
