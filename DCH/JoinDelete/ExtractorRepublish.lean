module

public import DCH.JoinDelete.ExtractorLevel
public import DCH.JoinDelete.ExtractorLeafFrame
public import DCH.JoinDelete.ExtractorWritten
import Mathlib.Tactic

/-! Transport the stored index and its bridge links across publication, using only agreement of the locator maps on represented points. -/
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

open ExtractorInstall (cacheRows ready_copy)
variable {m : Memory} {z k : Storage}

theorem cache_live (ready : Ready m I dir l r A B es)
    {i : ℕ} (hi : i∈cacheRows dir l r A B es) : i∈m.heap.keys := by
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

theorem carry_links (ready : Ready m I dir l r A B es)
    (before : Stored D dir l r A B I g m.heap)
    (after : Ready ⟨m.regs,z⟩ I dir l r A B es)
    (align : ∀q∈(A++B).map Cell.point,locate es q=g q)
    (handles : ∀e∈es,z.lookup e.addr=m.heap.lookup e.addr) :
    Stored D dir l r A B I g z := by
  have same q (hq : q∈I.points) f : FingerTree.Code.read z (g q) f =
      FingerTree.Code.read m.heap (g q) f := by
    obtain ⟨e,he,_,addr⟩ := ready.item (points_of_ready ready hq)
    rw [←align q (points_of_ready ready hq),←addr];simp [FingerTree.Code.read,handles e he]
  have vis i (hi : i∈I.visible.map g) f :
      FingerTree.Code.read z i f=FingerTree.Code.read m.heap i f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact same q (upperVertices_subset _ (mem_upperChain.mp hq)) f
  obtain ⟨_,index⟩ := before.1.index
  have final : Indexed ⟨m.regs,z⟩ I dir l r A B g := by
    refine ⟨index.legal,after.roots,after.directory,index.left,index.right,index.unique,
      index.reserved,index.uniqueHandle,index.separate,index.privateHeaders,?_⟩
    intro q hq
    rw [←align q hq]
    exact after.indexed.refs q hq
  refine ⟨⟨⟨m.regs,final⟩,before.1.bases,
    ⟨before.1.neighbors.forward.copy fun i hi => vis i hi 6,
     before.1.neighbors.backward.copy fun i hi => vis i (List.mem_reverse.mp hi) 1⟩,?_⟩,?_⟩
  · intro q hit
    obtain ⟨bridge,read_,ok⟩ := before.1.bridges q hit
    exact ⟨bridge,(same _ (upperVertices_subset _ (mem_upperChain.mp hit)) _).trans read_,ok⟩
  · exact fun q member hidden => (same q member _).trans (before.2 q member hidden)

theorem republish {caller : Finset ℕ} {xs : List Cell}
    (saved : Paired D dir h s I loc) (kept : Extends h k)
    (free : ∀i∈caller,External k dir I i) (fresh : ∀i∈xs.map Cell.addr,i∉h.keys)
    (payload : ∀q,HasPayload k q → HasPayload z q)
    (unchanged : ∀i,i∉caller → i∉xs.map Cell.addr →
      ∀f,FingerTree.Code.read z i f=FingerTree.Code.read k i f) :
    Paired D dir z s I loc ∧ (∀i∈caller,External z dir I i) := by
  obtain ⟨ok,l,r,A,B,before⟩ := saved
  obtain ⟨reg,es,ready,names⟩ := before.1.expose
  have moved (i) (hi : i∈cacheRows dir l r A B es) : k.lookup i=h.lookup i := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp
      (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (cache_live ready hi)))
    exact (kept i row lk).trans lk.symm
  have bases (q) (hq : q∈A++B) : HasPayload k q :=
    (List.mem_append.mp hq).elim (Chain.hasPayload (ready.roots.leftSource.extend kept).cells)
      (Chain.hasPayload (ready.roots.rightSource.extend kept).cells)
  have beforePub := ready_copy ready moved (fun q hq => (bases q hq).2)
  have same (i) (hi : i∈cacheRows dir l r A B es) : z.lookup i=h.lookup i :=
    (lookup_congr (unchanged i (fun h_ => free i h_ _ _ _ _ _ _ beforePub hi)
      (fun h_ => fresh i h_ (cache_live ready hi)))).trans (moved i hi)
  have final := ready_copy ready same (fun q hq => (payload _ (bases _ hq)).2)
  refine ⟨⟨ok,l,r,A,B,carry_links ready before final names ?_⟩,?_⟩
  · exact fun _ he => same _ (List.mem_append_right _ (List.mem_map_of_mem he))
  · exact fun i hi => external_of_ready final (free i hi _ _ _ _ _ _ beforePub)

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
