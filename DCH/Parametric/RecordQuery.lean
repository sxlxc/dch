module

public import DCH.Parametric.RecordRun
public import DCH.Parametric.SymbolicSpace
import Mathlib.Tactic

/-! Queries traverse tagged routing nodes directly. The original separator
uses the two defining pairs' coordinates, including when they coincide
after projection. The opaque resident heap still receives original inputs. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Cslib.Algorithms.Lean BTree
open scoped Classical

def Page.query {α β : Type} (select : ℝ→Bool) (child : α→TimeM ℕ β) : Page α→TimeM ℕ β
  | .tip a => child a.data
  | .fork _ _ a b l r =>
    let next := if select (a.logical.center b.logical) then l.query select child else r.query select child
    ⟨next.ret,40+next.time⟩

theorem Page.query_named {α β γ : Type} (tag : Point→ℕ) (f : α→γ) (select : ℝ→Bool) (a : α→TimeM ℕ β)
    (b : γ→TimeM ℕ β) (same : ∀ p,b (f p)=a p) (d : Symbolic.Page α) :
    (Page.named tag f d).query select b=d.query select a := by
  induction d with
  | tip e => exact same e.data
  | fork _ _ l r x y il ir => simp only [Page.named,Page.query,Symbolic.Page.query,Key.project,il,ir]

def descend (look : ℕ→TimeM ℕ (Option Point)) (merge : Option Point→Option Point→Option Point) (x : ℝ) :
    (h : ℕ)→Tree h→TimeM ℕ (Option Point)
  | 0,t => let a := look t.1;⟨merge a.ret none,a.time+2⟩
  | h+1,t =>
    let a := look t.1
    let b := t.2.dir.query (fun k => decide (x<k)) (descend look merge x h)
    ⟨merge a.ret b.ret,a.time+b.time+1⟩

def contact (look : ℕ→TimeM ℕ (Option Point)) (q : Point) : (h : ℕ)→Tree h→Option Point→TimeM ℕ (Option Point)
  | 0,t,a => let z := look t.1;⟨choose q a z.ret,z.time+2⟩
  | h+1,t,a =>
    let z := look t.1
    let n := choose q a z.ret
    let b := t.2.dir.query (fun k => decide (value q n < ↑k)) (fun c => contact look q h c n)
    ⟨b.ret,z.time+1+b.time⟩

theorem descend_named (tag : Point→ℕ) (look : ℕ→TimeM ℕ (Option Point)) (merge : Option Point→Option Point→Option Point)
    (x : ℝ) (h : ℕ) (t : Symbolic.Tree h) :
    descend look merge x h (treeNamed tag h t)=Symbolic.descend look merge x h t := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [descend,treeNamed,Store.named,Symbolic.descend,Page.query_named tag _ _ _ _ ih]

theorem contact_named (tag : Point→ℕ) (look : ℕ→TimeM ℕ (Option Point)) (q : Point)
    (h : ℕ) (t : Symbolic.Tree h) (a : Option Point) :
    contact look q h (treeNamed tag h t) a=Symbolic.contact look q h t a := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    let n := choose q a (look t.1).ret
    have next := Page.query_named tag (treeNamed tag h) (fun k => decide (value q n<↑k))
      (fun x => Symbolic.contact look q h x n) (fun x => contact look q h x n) (fun x => ih x n) t.2.dir
    exact congrArg (fun v : TimeM ℕ (Option Point) => (⟨v.ret,(look t.1).time+1+v.time⟩ : TimeM ℕ _)) next

def Root.descend (look : ℕ→TimeM ℕ (Option Point)) (merge : Option Point→Option Point→Option Point) (x : ℝ) :
    Root→TimeM ℕ (Option Point)
  | .empty => ⟨none,1⟩
  | .live h t => RecordKeys.descend look merge x h t
def Root.contact (look : ℕ→TimeM ℕ (Option Point)) (q : Point) : Root→Option Point→TimeM ℕ (Option Point)
  | .empty,a => ⟨a,1⟩
  | .live h t,a => RecordKeys.contact look q h t a

theorem Root.descend_named (tag : Point→ℕ) (look : ℕ→TimeM ℕ (Option Point)) (merge : Option Point→Option Point→Option Point) (x : ℝ) (p : Symbolic.Root) :
    (Root.named tag p).descend look merge x=p.descend look merge x := by
  cases p with | empty => rfl | live h t => exact RecordKeys.descend_named ..
theorem Root.contact_named (tag : Point→ℕ) (look : ℕ→TimeM ℕ (Option Point)) (q : Point) (p : Symbolic.Root) (a : Option Point) :
    (Root.named tag p).contact look q a=p.contact look q a := by
  cases p with | empty => rfl | live h t => exact RecordKeys.contact_named ..

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
