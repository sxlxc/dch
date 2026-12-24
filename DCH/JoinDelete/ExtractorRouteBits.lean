module

public import DCH.JoinDelete.ExtractorRouteActivate
public import DCH.JoinDelete.RootDelete
import Mathlib.Tactic

/-! Transport source threads and both locator directions through writes to a point's two status flags. -/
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
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

/-- Only the flag fields of the client's point records may change. -/
structure Bits (h a b : Storage) : Prop where
  untouched : ∀i∉h.keys,b.lookup i=a.lookup i
  ptr : ∀i j,rd a i 0=some (.ptr j) → b.lookup i=a.lookup i
  fields : ∀i f,f≠3 → f≠4 → rd b i f=rd a i f

variable {H : Storage}

theorem Bits.base (fr : Bits h H k) (old : Base H c) : Base k c := by
  obtain ⟨row,lk,hx,hy⟩ := old
  have col (f) (neq : f≠3) (ne : f≠4) : rd k c.base f=some (row f) := by
    rw [fr.fields _ _ neq ne,FingerTree.Code.read,lk];rfl
  obtain ⟨r,hit,a⟩ := fetch (col 0 (by decide) (by decide))
  have b := col 1 (by decide) (by decide)
  rw [FingerTree.Code.read,hit] at b
  exact ⟨r,hit,a.trans hx,(Option.some.inj b).trans hy⟩

theorem Bits.stack (fr : Bits h H k) (old : Stack H i (slots p)) : Stack k i (slots p) := by
  refine ⟨old.down.copy (fun a _ => fr.fields a 5 (by decide) (by decide)),old.up.copy ?_,
    fun a ha => (fr.fields a 0 (by decide) (by decide)).trans (old.bases _ ha),old.unique⟩
  intro a ha
  rw [FingerTree.Code.read,fr.ptr _ _ (old.bases _ (List.mem_reverse.mp ha))];rfl

theorem Bits.leaf (fr : Bits h H k) (old : Promote.Leaf D H l₀ xs) :
    Promote.Leaf D k l₀ xs := by
  have fw := old.thread.forward.copy (k:=k) (fun _ _ => fr.fields _ 1 (by decide) (by decide))
  have bw := old.thread.backward.copy (k:=k) (fun _ _ => fr.fields _ 8 (by decide) (by decide))
  refine ⟨⟨fw,bw,old.thread.unique,build_chain _ fw.2 ?_⟩,
    (fr.fields _ 2 (by decide) (by decide)).trans old.count,old.points,old.bases,
    fun c hc => (fr.fields _ 6 (by decide) (by decide)).trans (old.index _ hc)⟩
  intro c hc
  have mem := Chain.hasPayload old.thread.cells hc
  exact ⟨(fr.fields _ 0 (by decide) (by decide)).trans mem.1,fr.base mem.2⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
