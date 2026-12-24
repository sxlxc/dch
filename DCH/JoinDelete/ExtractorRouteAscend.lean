module

public import DCH.JoinDelete.ExtractorRouteGeometry
import Mathlib.Tactic

/-! Two complete costed replacements on one heap from a single geometric removal. The parent uses the fresh result of the lower call. -/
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

variable {S T R U : Finset Point} {live : Point → Bool}

structure Ascended (D : Physical.Directory) (S T R U : Finset Point)
    (x y : Site) (e : Request) (d : Bool) (u : Local) (i j : ℕ)
    (t v : Local) (x' y' : Site) (ans out : CallResult Cache) : Prop where
  lower : Step D x e u t i x' ans
  pass_ : (pass.code 0).Runs (t.extend (fun _ : Fin 1 => .ptr j)) (resume t j) 3 t.size
  upper : Step D (y.movedTo t.heap) (parent x e d t) (nextEntry t j) v j y' out
  ready : Pair D (x'.movedTo v.heap) y'
  selfLeft : Bases D x' x'.dir
  selfRight : Bases D y' y'.dir
  low : x'.input=inputsAt e.side T R
  high : y'.input=inputsAt d (T∪R) U
  inner : ans.output=(newlyVisible (S∪R) (T∪R)).map x'.handle
  report : out.output=(newlyVisible (S∪R∪U) (T∪R∪U)).map y'.handle
  read : out.output.map (peek v.heap)=(newlyVisible (S∪R∪U) (T∪R∪U)).map some
  paid : ans.time+3+out.time+(credit x'.data+credit y'.data)≤credit x.data+credit y.data+
    combined (Port.revised Books.rate)*(1+e.packet.length+ans.output.length+out.output.length)
  peak : space x' y u t ans out≤u.size+combined cap_*room x y e

theorem Step.self (call : Step D x e u t i x' ans)
    (self : Bases D x x.dir) : Bases D x' x'.dir := by
  obtain ⟨a,fields,z,act,rfl⟩ := call
  exact bases_self (x:=x) act self

/-- Enter the lower merger with the child occurrence and packet in
the low registers and the parent slot in the extra register. -/
theorem ascend (ok : Pair D x y) (g : Ascend live S T R U x y e d)
    (leftSelf : Bases D x x.dir) (rightSelf : Bases D y y.dir)
    (pkt : Packet D x.frame e.packet e.head)
    (base : ∀q∈e.packet,D.base q≠y.dir)
    (entry : x.Slot e.point i) (saved : y.Slot e.point j) (off : x.free j)
    (slot : u.reg 0=.ptr i) (head_ : u.reg 1=e.head) (heap : u.heap=x.heap) :
    ∃t v x' y' ans out,Ascended D S T R U x y e d u i j t v x' y' ans out := by
  obtain ⟨low,lowDis,lowAfter,lowReport⟩ := g.child
  obtain ⟨top,topDis,topAfter,topReport⟩ := g.upper
  obtain ⟨a,fields,z,t,ans,call⟩ := Routed.replace ok.left low lowDis pkt entry slot head_ heap
  let changed := updated x e a fields z
  have first : Step D x e u t i changed ans := ⟨a,fields,z,call,rfl⟩
  obtain ⟨v,y',out,second,ready⟩ := follow ok first saved off leftSelf base top topDis
  obtain ⟨paid,space⟩ := both ok first second
  have ordered : (parent x e d t).output (y.movedTo t.heap).input=
      newlyVisible (S∪R∪U) (T∪R∪U) := topReport
  refine ⟨t,v,changed,y',ans,out,first,(pass_runs _ _).1,second,ready,first.self leftSelf,
    second.self rightSelf,first.valid.2.2.1.trans lowAfter,second.valid.2.2.1.trans topAfter,
    ?_,?_,?_,paid,space⟩
  · rw [←lowReport];exact first.public.2.1
  · rw [←ordered];exact second.public.2.1
  · rw [←ordered];exact second.public.2.2.1

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
