module

public import DCH.Unified.Merger.SiteWorklist.Execute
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

def facing (x : Site) (b : Bool) := if b then x.cell.rightBound else x.cell.leftBound
def marked (x : Site) (b : Bool) := if b then x.rightUsed else x.leftUsed

/-- A crossing stores one new contact. Every other transition preserves
the geometric frame exactly. -/
inductive Move (d : Atlas S T H) (f : Rows 10) (x : Site) :
    Action → Rows 10 → List Site → List Site → Prop
  | ray {e : Ray.Exit} (st : e.Stored f x) :
      Move d f x (.ray e.back) f [e.update x] []
  | terminal {w} (gap : Nonempty (SlabWitness S T H (d.left x).toRight (d.right x).toLeft)) :
      Move d f x .terminal f [] [archived x w]
  | reopen {i m kids} {c : ProtectedColoring x.inner.length}
      (closed : x.cell.closed = true) (ready : Ready f x c)
      (hit : c.Uncolored i) (idx : x.inner[i-1]? = some (Item.key m,m.payload))
      (rel : Children x i f m kids) : Move d f x .reopen f kids []
  | far {b u is ds bill} (ctx : Context u x.cell) (data : Inputs f x.inner b ds)
      (eq : values is = x.inner) (tr : Walked (low u) .nil (order b is) ds [] bill) :
      Move d f x (.walk b) f [] [fragment b u (cut (!b) u) (edge (!b) u)]
  | hit {b u is zs ds q bill} (ctx : Context u x.cell) (data : Inputs f x.inner b ds)
      (eq : values is = x.inner) (tr : Walked (low u) .nil (order b is) ds (order b zs) bill)
      (live : zs ≠ []) (n : freshId u ∉ f) :
      Move d f x (.walk b) (f.insert (freshId u) (contact u))
        [residual b x u zs q] [fragment b u (equality u) (cursor u)]
  | probe {kids bands} (ch : Change f x kids bands) : Move d f x .probe f kids bands

theorem Output.move {a : Action} {t : Memory} {w k}
    (r : Output d base valid x xs ys w t a k) :
    ∃ f kids bands, Move d base x a f kids bands ∧
      Stacks f (view t) (kids++xs) (bands++ys) := by
  cases r with
  | ray ready post => exact ⟨_,_,_,.ray ready,post⟩
  | @terminal clear post => exact ⟨_,_,_,.terminal (w:=w) clear,post⟩
  | reopen mode ready hit idx rel post _ => exact ⟨_,_,_,.reopen mode ready hit idx rel,post⟩
  | probe post _ =>
    obtain ⟨_,_,ch,_,_,st⟩ := post.step
    exact ⟨_,_,_,.probe ch,st⟩
  | @walk b ds k is zs p q a g f bill u data ctx _ _ _ eq tr _ em _ =>
    cases em with
    | far done_ post =>
      subst zs
      rw [show order b [] = [] by simp [order]] at tr
      exact ⟨_,_,_,.far ctx data eq tr,post⟩
    | hit live fresh post =>
      exact ⟨_,_,_,.hit (q:=q) ctx data eq tr live fresh,post⟩

/-- Endpoint credit is attached to the descriptor, with zero credit
for contacts newly allocated during the walk. -/
def score (owed : Word → Bool) (x : Site) :=
  5*eligible x + 2 + (owed x.cell.leftBound).toNat + (owed x.cell.rightBound).toNat +
    x.cell.closed.toNat

def budget (owed : Word → Bool) (xs : List Site) := (xs.map (score owed)).sum

def Guard (owed : Word → Bool) (x : Site) : Action → Prop
  | .ray b => owed (facing x b) = true
  | .walk b => owed (facing x b) = true
  | _ => True

end Active

end DCH.Unified.Merger.SiteWorklist
