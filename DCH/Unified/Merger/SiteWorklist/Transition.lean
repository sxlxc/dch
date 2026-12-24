module

public import DCH.Unified.Merger.SiteWorklist.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

def SameEdge (d : Atlas S T H) (x : Site) :=
  ∃ p q : EdgeEquality S T H, d.left x = .equality p ∧ d.right x = .equality q ∧
    p.l = q.l ∧ p.r = q.r

theorem gap (st : Stacks base (view s) (x::xs) ys) (fit : d.Fits x)
    (test : x.cell.splitterHandle = .nil ∨ SameEdge d x) :
    Nonempty (SlabWitness S T H (d.left x).toRight (d.right x).toLeft) := by
  rcases test with nil|⟨p,q,l,r,lo,hi⟩
  · obtain ⟨_,_,_,rep⟩ := st
    generalize (view s).reg 32 = w at rep
    generalize (view s).heap = a at rep
    cases rep with
    | cons one => exact fit.empty_gap (one.nil nil)
  rw [l,r]
  exact ⟨.trivial p.l p.r p.edge p.point q.point p.along
    (by rw [lo,hi];exact q.along) p.facing q.facing⟩

inductive Input (d : Atlas S T H) (base : Rows 10) (valid : Site → Prop) (x : Site) :
    Action → Prop
  | ray {e : Ray.Exit} (ready : e.Stored base x) : Input d base valid x (.ray e.back)
  | terminal (fit : d.Fits x) (test : x.cell.splitterHandle = .nil ∨ SameEdge d x) :
      Input d base valid x .terminal
  | reopen {c : ProtectedColoring x.inner.length} (mode : x.cell.closed = true)
      (width : 2 ≤ x.inner.length) (ok : ∀ h, x.Owns h → Compatible x h c)
      (ready : Ready base x c) (available : ∃ i, c.Uncolored i)
      (data : ∀ i, c.Uncolored i → ∀ m : Item, x.inner[i-1]? = some (m.key,m.payload) →
        1 < i → i < x.inner.length → ∃ v : Projection, v.Stored base m.payload) :
      Input d base valid x .reopen
  | walk {b ds} (mode : x.cell.closed = false) (data : Inputs base x.inner b ds) :
      Input d base valid x (.walk b)
  | probe (rules : Rules base valid) (ok : valid x) : Input d base valid x .probe

inductive Output (d : Atlas S T H) (base : Rows 10) (valid : Site → Prop)
    (x : Site) (xs ys : List Site) (prev : Word) (t : Memory) : Action → ℕ → Prop
  | ray {e : Ray.Exit} (ready : e.Stored base x)
      (out : Stacks base (view t) (e.update x::xs) ys) :
      Output d base valid x xs ys prev t (.ray e.back) (Ray.fee*e.charge+67)
  | terminal (clear : Nonempty (SlabWitness S T H (d.left x).toRight (d.right x).toLeft))
      (out : Stacks base (view t) xs (archived x prev::ys)) :
      Output d base valid x xs ys prev t .terminal 47
  | reopen {k i m kids} {c : ProtectedColoring x.inner.length} (mode : x.cell.closed = true)
      (ready : Ready base x c) (hit : c.Uncolored i) (idx : x.inner[i-1]? = some (Item.key m,m.payload))
      (rel : Children x i base m kids) (out : Stacks base (view t) (kids++xs) ys)
      (cost : k+rate*reserve kids ≤ rate*x.phi+rate*(1+physSplitter.C)+projectCost+111) :
      Output d base valid x xs ys prev t .reopen k
  | walk {b ds k is zs p q a g f bill} {u : Memory} (data : Inputs base x.inner b ds)
      (ctx : Context (view u) x.cell)
      (out : WorklistRep base ((view u).reg 34) ys g)
      (tail : WorklistRep g ((view u).reg 32) xs f)
      (tree : Splitter.OpenTreeRep (low (view u)) zs q a f) (eq : values is = x.inner)
      (trace : Walked (low (view u)) .nil (order b is) ds (order b zs) bill)
      (phi : x.phi = physSplitter.scale*p)
      (emit : Emitted base x xs ys (view u) (view t) b zs q)
      (cost : k+C_pot_del*q ≤ C_pot_del*p+bill+5*x.inner.length+38) :
      Output d base valid x xs ys prev t (.walk b) (k+1+79)
  | probe {k z} (post : Result base valid x xs ys t z)
      (cost : k+rate*z ≤ rate*x.phi + localFee x) :
      Output d base valid x xs ys prev t .probe k

end Active

end DCH.Unified.Merger.SiteWorklist
