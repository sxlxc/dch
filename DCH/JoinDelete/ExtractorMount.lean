module

public import DCH.JoinDelete.ExtractorDispatch
public import DCH.JoinDelete.ExtractorTraced
import Mathlib.Tactic

/-! Follow a visible point from its stable base through the new leaf to the exact parent occurrence and its published handle. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

open ExtractorInstall
structure Link (D : Physical.Directory) (h : Storage) (g : Point → ℕ) (x : Cell) (j : ℕ) : Prop where
  index : FingerTree.Code.read h (D.base x.point) 6=some (.ptr j)
  leaf : FingerTree.Code.read h x.addr 5=some (.ptr j)
  parent : FingerTree.Code.read h j 4=some (.ptr x.addr)
  handle : FingerTree.Code.read h x.addr 3=some (.ptr (g x.point))

theorem attached {bound : List Binding} {outer out : List Cell} {owner : ℕ} {prev : Word} {k : Storage}
    (parents : bound.map Binding.parent=outer.map Cell.addr)
    (leaves : bound.map Binding.leaf=out.map Cell.addr)
    (bases : bound.map Binding.base=out.map Cell.base)
    (pts : outer.map Cell.point=out.map Cell.point)
    (indexes : ∀y∈out,y.base=D.base y.point)
    (ready : BeforeList k bound) (after : AfterList h owner prev bound)
    (handles : LocatorPublication.Published k g out) :
    ∀x∈outer,∃j, Link D h g x j := by
  induction bound generalizing outer out prev with
  | nil => simp at parents; simp [parents]
  | cons e es ih =>
    cases outer with
    | nil => simp at parents
    | cons x xs =>
      cases out with
      | nil => simp at leaves
      | cons y ys =>
        obtain ⟨par,pars⟩ := List.cons.inj parents
        obtain ⟨leaf,ls⟩ := List.cons.inj leaves
        obtain ⟨base,bs⟩ := List.cons.inj bases
        obtain ⟨pt,ps⟩ := List.cons.inj pts
        have obs := ready.1.locator
        rw [leaf] at obs
        have name := Word.ptr.inj (Option.some.inj (obs.symm.trans (handles _ List.mem_cons_self)))
        intro c hc
        rcases List.mem_cons.mp hc with rfl|in_
        · refine ⟨e.leaf,?_,?_,?_,?_⟩
          · rw [pt,←indexes y List.mem_cons_self,←base];exact after.1.index
          · rw [←par];exact after.1.lower
          · rw [←par];exact after.1.upper
          · rw [←par,pt,←name];exact after.1.locator
        · exact ih pars ls bs ps (fun q hq => indexes q (List.mem_cons_of_mem _ hq)) ready.2 after.2
            (fun q hq => handles q (List.mem_cons_of_mem _ hq)) c in_

structure Mounted (D : Physical.Directory) (outer : List Cell) (h : Storage) (dir : ℕ)
    (s : Cache) (I : Inputs) (loc : LocatorTable) : Prop extends Fresh D h dir s I loc where
  points : outer.map Cell.point=I.visible
  slots : ∀x∈outer,∃j,Link D h loc.locate x j

open Merger.Physical.BridgeCode

def ascend : Small := .seq (load 0 6 0) (.seq (load 0 4 0) (assign (.clear 1)))
def erase : Routine 10 9 := .seq 0 (ascend.code 0) Zig.program

theorem Mounted.remove {outer : List Cell} (mounted : Mounted D outer u.heap dir s I loc)
    (vis : p∈I.visible) (base : u.reg 0=.ptr (D.base p)) :
    ∃t ans next,Response (fun _ => erase) D dir u t s I loc true p [] ans next := by
  obtain ⟨c,hc,pt⟩ := List.mem_map.mp (mounted.points.symm ▸ vis : p∈outer.map Cell.point)
  obtain ⟨j,link⟩ := mounted.slots c hc
  let a := u.put 0 (.ptr j)
  let b := a.put 0 (.ptr c.addr)
  have first : (load 0 6 0).exec u=some a := load_exec base (pt ▸ link.index)
  have ptr : a.reg 0=.ptr j := by simp [a,Store.put]
  have second : (load 0 4 0).exec a=some b := load_exec ptr link.parent
  have go : ascend.exec u=some (b.put 1 .nil) := by
    simp [ascend,Script.exec,first,second,assign,Atom.exec,Assignment.eval]
  apply mounted.toFresh.dispatch vis ((ascend.sound 0 go).1.mono (by decide) le_rfl) rfl
    (i:=c.addr)
  · simp [b,Store.put]
  · rw [←pt];exact link.handle
  · simp [Store.put]

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
