module

public import DCH.JoinDelete.ExtractorMount
import Mathlib.Tactic

/-! Record the separation needed by the next leaf splice at the point where the private rows are allocated. -/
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
variable {outer out : List Cell} {owner : ℕ}

structure Placed (D : Physical.Directory) (outer : List Cell) (owner : ℕ) (h : Storage) (dir : ℕ)
    (s : Cache) (I : Inputs) (loc : LocatorTable) : Prop extends Mounted D outer h dir s I loc where
  rows : ∃reg l r A B es out,
    loc.locate=locate es ∧ Ready ⟨reg,h⟩ I dir l r A B es ∧
    Stored D dir l r A B I loc.locate h ∧ Thread h owner out ∧ out.map Cell.point=I.right ∧
    (∀y∈out,y.base=D.base y.point) ∧
    (∀y∈out,∃x∈outer,x.point=y.point ∧ FingerTree.Code.read h y.addr 5=some .nil ∧ FingerTree.Code.read h y.addr 2=some (.ptr owner) ∧
      FingerTree.Code.read h x.addr 5=some (.ptr y.addr)) ∧
    ∀i∈cacheRows dir l r A B es,i∉owner::out.map Cell.addr ∧ i∉outer.map Cell.addr

theorem links_below {bound : List Binding} {prev : Word}
    (parents : bound.map Binding.parent=outer.map Cell.addr)
    (leaves : bound.map Binding.leaf=out.map Cell.addr)
    (pts : outer.map Cell.point=out.map Cell.point)
    (after : AfterList h owner prev bound) :
    ∀y∈out,∃x∈outer,x.point=y.point ∧ FingerTree.Code.read h y.addr 5=some .nil ∧ FingerTree.Code.read h y.addr 2=some (.ptr owner) ∧
      FingerTree.Code.read h x.addr 5=some (.ptr y.addr) := by
  induction bound generalizing outer out prev with
  | nil => simp at leaves; simp [leaves]
  | cons e es ih =>
    cases outer with
    | nil => simp at parents
    | cons x xs =>
      cases out with
      | nil => simp at leaves
      | cons y ys =>
        obtain ⟨par,pars⟩ := List.cons.inj parents
        obtain ⟨leaf,ls⟩ := List.cons.inj leaves
        obtain ⟨pt,ps⟩ := List.cons.inj pts
        intro c hc
        rcases List.mem_cons.mp hc with rfl|in_
        · refine ⟨x,List.mem_cons_self,pt,?_,?_,?_⟩
          · rw [←leaf];exact after.1.bottom
          · rw [←leaf];exact after.1.owner_
          · rw [←par,←leaf];exact after.1.lower
        · obtain ⟨q,hq,row⟩ := ih pars ls ps after.2 c in_
          exact ⟨q,List.mem_cons_of_mem _ hq,row⟩

theorem apart_rows {m : Memory} (ready : Ready m I dir l r A B es)
    (old : owner∈h.keys) (parent : Chain h 1 outer)
    (fresh : ∀i∈addresses A B,i∉h.keys)
    (other : ∀i∈[dir,l,r]++es.map Item.addr,i∉h.keys)
    (sep : ∀i∈out.map Cell.addr,i∉m.heap.keys) :
    ∀i∈cacheRows dir l r A B es,i∉owner::out.map Cell.addr ∧ i∉outer.map Cell.addr := by
  intro i hi
  have new_ : i∉h.keys := by
    rcases List.mem_append.mp hi with a|b
    · rcases List.mem_append.mp a with h|h
      · exact other _ (List.mem_append_left _ h)
      · exact fresh _ h
    · exact other _ (List.mem_append_right _ b)
  have used : i∈m.heap.keys := by
    simp only [cacheRows,List.mem_append] at hi
    rcases hi with (hdr|src)|handles
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
      rcases hdr with rfl|rfl|rfl
      · exact Finmap.mem_of_lookup_eq_some (fetch ready.roots.leftHeader).choose_spec.1
      · exact Finmap.mem_of_lookup_eq_some (fetch ready.roots.leftSource.forward.1).choose_spec.1
      · exact Finmap.mem_of_lookup_eq_some (fetch ready.roots.rightSource.forward.1).choose_spec.1
    · simp only [addresses,List.map_append,List.mem_append] at src
      exact src.elim (ready.roots.leftSource.cells.live i) (ready.roots.rightSource.cells.live i)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
      exact Finmap.mem_of_lookup_eq_some (fetch (ready.refs e he).2.2.1).choose_spec.1
  refine ⟨fun hit => ?_,fun hit => new_ (parent.live _ hit)⟩
  exact (List.mem_cons.mp hit).elim (fun eq => new_ (eq ▸ old)) (fun mem => sep _ mem used)

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
