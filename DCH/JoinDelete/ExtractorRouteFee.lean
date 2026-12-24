module

public import DCH.JoinDelete.ExtractorRouteRelay
import Mathlib.Tactic

/-! Charge the two calls and the register sequence. Both resident managers count at peak, including the waiting one. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Merger.Physical.BridgeCode (exclusive)
variable {ans out : CallResult Cache} {x' y' : Site} {j : ℕ} {v : Local}

theorem Step.public (call : Step D x e u t i x' ans) :
    ops.replace x.data e.side (x.handle e.point) e.packet ans ∧
    ans.output=(e.output x.input).map x'.handle ∧
    ans.output.map (peek t.heap)=(e.output x.input).map some ∧
    (∀q∈x.input.visible,q∈x'.input.visible → x'.handle q=x.handle q) := by
  obtain ⟨_,_,_,act,rfl⟩ := call
  exact ⟨act.publicRun,act.ordered,act.physical,act.kept⟩

theorem Step.bounds (call : Step D x e u t i x' ans) :
    let N := RimDelete.count x.input
    let n := e.packet.length
    ans.peak≤cap_*(1+N+n) ∧ ops.space x'.data≤cap_*(1+N+n) ∧
    t.size≤u.size+N+3*n := by
  obtain ⟨a,fields,z,act,rfl⟩ := call
  have size := act.executed.changed.size
  have len := Paper.report_bound x.input e.side e.point e.packet
  have delta := RimDelete.count_delta
    (Merger.Physical.PaperReplace.Direct.Symbolic.Rep.legal act.executed.prior.ready)
    act.executed.eligible.edit
  have live := act.live
  have peak := act.space
  rw [act.returned,act.executed.update,Nat.add_assoc 1] at live
  rw [Nat.add_assoc 1 x.current.input.left.length x.current.input.right.length] at peak
  refine ⟨peak,live.trans (Nat.mul_le_mul_left _ ?_),?_⟩
  · change 1+RimDelete.count (x.current.input.replace e.side e.point e.packet)≤
      1+RimDelete.count x.current.input+e.packet.length
    omega
  · unfold RimDelete.count input at *
    omega

def combined (r : ℕ) := 2*r+3

private theorem pay_pair {r a b c d m n k x y : ℕ}
    (first : x+b≤a+r*(1+m+n))
    (second : y+d≤c+r*(1+n+k)) :
    x+3+y+(b+d)≤a+c+combined r*(1+m+n+k) := by
  simp only [combined,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

def room (x y : Site) (e : Request) :=
  1+RimDelete.count x.input+RimDelete.count y.input+e.packet.length

def space (x' y : Site) (u t : Local) (ans out : CallResult Cache) :=
  max (u.size+ans.peak+ops.space y.data) (t.size+out.peak+ops.space x'.data)

private theorem space_pair {r a b c d m n k u t w : ℕ}
    (first : a≤r*(1+m+k)) (after : b≤r*(1+m+k))
    (moved : t≤u+m+3*k) (old : c≤r*(1+n))
    (second : d≤r*(1+n+w)) (cnt : w≤m+k) :
    max (u+a+c) (t+d+b)≤u+combined r*(1+m+n+k) := by
  have x := Nat.mul_le_mul_left r (show 1+m+k≤1+m+n+k by omega)
  have y := Nat.mul_le_mul_left r (show 1+n≤1+m+n+k by omega)
  have z := Nat.mul_le_mul_left r (show 1+n+w≤1+m+n+k by omega)
  rw [combined,Nat.add_mul,Nat.mul_assoc]
  omega

local notation "parent_" => parent x e d t
local notation "low_" => Step D x e u t i x' ans
local notation "top_" => Step D (y.movedTo t.heap) parent_ (nextEntry t j) v j y' out

theorem both (ok : Pair D x y) (lower : low_) (upper : top_) :
    ans.time+3+out.time+(credit x'.data+credit y'.data)≤credit x.data+credit y.data+
      combined (Port.revised Books.rate)*(1+e.packet.length+ans.output.length+out.output.length) ∧
    space x' y u t ans out≤u.size+combined cap_*room x y e := by
  have old := ok.right.live
  rw [Nat.add_assoc 1] at old
  constructor
  · rw [lower.public.2.1,upper.public.2.1,List.length_map,List.length_map]
    exact pay_pair lower.time upper.time
  · obtain ⟨first,after,size⟩ := lower.bounds
    have count_ := Paper.report_bound x.input e.side e.point e.packet
    exact space_pair (w:=(e.output x.input).length) first after size old upper.bounds.1 count_

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
