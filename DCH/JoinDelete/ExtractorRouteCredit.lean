module

public import DCH.JoinDelete.ExtractorRouteInitialize
import Mathlib.Tactic

/-! Pay for the intermediate report using a credit on the hidden lower vertices. All costs, including passing the head to the next call, are charged to the original input and the final report. -/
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

def hidden (x : Site) := RimDelete.count x.input-x.input.visible.length

theorem Step.hidden (call : Step D x e u t i x' ans) :
    x'.hidden+ans.output.length≤x.hidden+e.packet.length := by
  obtain ⟨a,fields,z,run,rfl⟩ := call
  have legal := run.executed.eligible
  obtain ⟨reg,es,old,_⟩ := run.executed.old.resident.1.expose
  have delta := RimDelete.count_delta old.legal legal.edit
  have report := RimDelete.report_delta old legal.edit legal.away
  have size := RimDelete.visible_count (e.next x.current.input)
  rw [run.ordered,List.length_map]
  change RimDelete.count z.input-z.input.visible.length+(e.output x.current.input).length≤
    RimDelete.count x.current.input-x.current.input.visible.length+e.packet.length
  rw [run.executed.update]
  unfold Request.output Request.next at *
  omega

def potential (x y : Site) :=
  credit x.data+credit y.data+2*Port.revised Books.rate*x.hidden

def rate (r : ℕ) := 3*r+3

private theorem pay_intermediate {a b u v k n m r pre post : ℕ}
    (lower : a+u≤pre+r*(1+k+n))
    (upper : b+v≤post+r*(1+n+m))
    {h g : ℕ} (consumed : g+n≤h+k) :
    a+3+b+(u+v+2*r*g)≤pre+post+2*r*h+rate r*(1+k+m) := by
  have delta := Nat.mul_le_mul_left r consumed
  simp only [rate,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem charged (lower : Step D x e u t i x' ans)
    (upper : Step D (y.movedTo t.heap) (parent x e d t) (nextEntry t j) v j y' out) :
    ans.time+3+out.time+potential (x'.movedTo v.heap) y'≤
      potential x y+rate (Port.revised Books.rate)*(1+e.packet.length+out.output.length) := by
  have consume := lower.hidden
  rw [lower.public.2.1,List.length_map] at consume
  rw [upper.public.2.1,List.length_map]
  exact pay_intermediate lower.time upper.time consume

def birthRate (r : ℕ) := combined (Port.totalRate r)+2*Port.revised r

private theorem initial_credit {a b c d h n v r : ℕ}
    (pay : a+3+b+(c+d)≤combined (Port.totalRate r)*(1+n+v)) (size : h≤n) :
    a+3+b+(c+d+2*Port.revised r*h)≤birthRate r*(1+n+v) := by
  have bound := Nat.mul_le_mul_left (2*Port.revised r) (show h≤1+n+v by omega)
  rw [birthRate,Nat.add_mul]
  omega

theorem Initialized.deposit {m n n' : Mem} {V N thirdRoot : ℕ} {S R U : Finset Point}
    (started : Initialized D m l r thirdRoot S R U N V n n' x y ans out) :
    ans.time+3+out.time+potential (x.movedTo n'.heap) y≤birthRate Books.rate*(1+N+V) := by
  obtain ⟨_,_,_,_,child,_⟩ := started.run
  obtain ⟨_,_,_,_,actual,_⟩ := child.actual
  have amount : RimDelete.count x.input=N := by rw [child.input];exact actual.execution.amount
  have size : x.hidden≤N := (Nat.sub_le _ _).trans amount.le
  exact initial_credit started.time size

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
