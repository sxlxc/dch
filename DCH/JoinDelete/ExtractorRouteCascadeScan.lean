module

public import DCH.JoinDelete.ExtractorRouteCascadePacket
import Mathlib.Tactic

/-! Every live or dead branch reads field three of the base in the current store. -/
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

open Paper.Refresh
variable {g : Route} {cur last mid : Cursor} {live : Point → Bool} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

open BridgeCode (load Script Atom)

/-- The test uses the stable base taken from the pending list in
register zero and a scratch register. A self pointer means deleted. -/
def Route.Probe (g : Route) (s : Cursor) (p : Point) (deleted : Bool) :=
  ∀w : Word,
    let m : Store 2 9 := ⟨![.ptr (g.dir.base p),w],s.mem.heap⟩
    ∃t,((load 0 3 1).code 0).Runs m t 1 m.size ∧ t.heap=m.heap ∧
      t.reg 0=m.reg 0 ∧ t.reg 1=flag (g.dir.base p) deleted

theorem Route.probe (ok : g.Valid live cur) (used : p∈g.domain) :
    g.Probe cur p (!live p) := by
  have rd := (ok.1.flags p used).1
  rw [←ok.2] at rd
  obtain ⟨row,lk,hit⟩ := fetch rd
  intro w
  let m : Store 2 9 := ⟨![.ptr (g.dir.base p),w],cur.mem.heap⟩
  have act : (load 0 3 1).exec m=some (m.put 1 (flag (g.dir.base p) (!live p))) := by
    simp [load,Script.exec,Atom.exec,m,lk,hit]
  exact ⟨_,((load 0 3 1).sound 0 act).1,rfl,rfl,rfl⟩

/-- Each keep and drop is guarded by a read on the heap at this
stage. Drop recurses on its new packet before resuming the saved tail. -/
inductive Scanned (g : Route) (live : Point → Bool) :
    Cursor → List Point → List Point → Cursor → List Point → ℕ → ℕ → ℕ → Prop where
  | nil : Scanned g live s₁ [] acc₁ s₁ acc₁ 0 0 0
  | keep (read : g.Probe s₁ p₁ false) (tail : Scanned g live s₁ ps (p₁::acc₁) t₁ out v₁ d₁ g') :
      Scanned g live s₁ (p₁::ps) acc₁ t₁ out (v₁+1) d₁ g'
  | drop (read : g.Probe s₁ p₁ true) (del : g.purgeStep live s₁ p₁ t₁ fresh)
      (inside : Scanned g live t₁ fresh acc₁ u₁ mid₁ v₁ d₁ g')
      (tail : Scanned g live u₁ ps mid₁ z₁ out w₁ e₁ k₁) :
      Scanned g live s₁ (p₁::ps) acc₁ z₁ out (v₁+w₁+1) (d₁+e₁+1) (g'+k₁+fresh.length)

theorem Route.scanned (run : cascade_) (ok : g.Valid live cur) (local_ : g.inside pending) :
    Scanned g live cur pending acc last result visits deaths generated ∧ g.Valid live last := by
  induction run with
  | nil => exact ⟨.nil,ok⟩
  | keep a _ ih =>
    have read := Route.probe ok (local_ _ List.mem_cons_self)
    rw [a] at read
    obtain ⟨tail,valid⟩ := ih ok (fun _ h => local_ _ (List.mem_cons_of_mem _ h))
    exact ⟨.keep read tail,valid⟩
  | drop dead del _ _ first rest =>
    have read := Route.probe ok (local_ _ List.mem_cons_self)
    rw [dead] at read
    obtain ⟨next,inside⟩ := del.next dead
    obtain ⟨work,valid⟩ := first next inside
    obtain ⟨tail,final_⟩ := rest valid (fun _ h => local_ _ (List.mem_cons_of_mem _ h))
    exact ⟨.drop read del work tail,final_⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
