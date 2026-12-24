module

public import DCH.JoinDelete.ExtractorPaired
import Mathlib.Tactic

/-! Returning publication keeps the predecessor and incoming bridge
links. Only private handle rows are needed to carry these links across
the updates of the owner and the shared coordinate records. -/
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



open SharedHandle.Creation
variable {k z : Storage} {m : Memory}

theorem preserve_links (ready : Ready m I dir l r A B es)
    (before : Stored D dir l r A B I (locate es) m.heap)
    (after : Ready ⟨m.regs,z⟩ I dir l r A B es)
    (handles : ∀e∈es,z.lookup e.addr=m.heap.lookup e.addr) :
    Stored D dir l r A B I (locate es) z := by
  have same q (hq : q∈I.points) f : FingerTree.Code.read z (locate es q) f =
      FingerTree.Code.read m.heap (locate es q) f := by
    obtain ⟨e,he,_,addr⟩ := ready.item (points_of_ready ready hq)
    rw [←addr];simp [FingerTree.Code.read,handles e he]
  have vis i (hi : i∈I.visible.map (locate es)) f :
      FingerTree.Code.read z i f=FingerTree.Code.read m.heap i f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact same q (upperVertices_subset _ (mem_upperChain.mp hq)) f
  refine ⟨⟨⟨m.regs,after.indexed⟩,before.1.bases,
    ⟨before.1.neighbors.forward.copy fun i hi => vis i hi 6,
     before.1.neighbors.backward.copy fun i hi => vis i (List.mem_reverse.mp hi) 1⟩,?_⟩,?_⟩
  · intro q hit
    obtain ⟨bridge,read_,ok⟩ := before.1.bridges q hit
    exact ⟨bridge,(same _ (upperVertices_subset _ (mem_upperChain.mp hit)) _).trans read_,ok⟩
  · exact fun q member hidden => (same q member _).trans (before.2 q member hidden)

open ExtractorInstall

theorem preserve_cache {m : Memory} {h k z I dir l r A B es root owner outer} {out : List Cell} {bound : List ExtractorInstall.Binding} {low : Cell → Option ℕ}
    (ready : SharedHandle.Creation.Ready m I dir l r A B es)
    (stored_ : Stored D dir l r A B I (locate es) m.heap) (start : Extends h m.heap) (ext : Extends m.heap k)
    (outer_ : Chain h 1 outer)
    (bases : ∀ c∈out,c.base∈h.keys)
    (lower : ∀ c∈outer,Lower h c (low c))
    (rootLive : root∈h.keys) (ownerLive : owner∈h.keys)
    (shells : ∀ i∈addresses A B,i∉h.keys) (private_ : ∀ i∈[dir,l,r]++es.map Item.addr,i∉h.keys)
    (fresh : ∀ i∈out.map Cell.addr,i∉m.heap.keys)
    (parent : bound.map Binding.parent=outer.map Cell.addr) (leaf : bound.map Binding.leaf=out.map Cell.addr)
    (base : bound.map Binding.base=out.map Cell.base) (old : bound.map Binding.old=outer.map low)
    (frame : ∀ i∉root::owner::bound.flatMap ExtractorInstall.Binding.rows,z.lookup i=k.lookup i)
    (coords : ∀ i f,f=0 ∨ f=1 → i≠root → i≠owner → i∉ExtractorInstall.retired bound → FingerTree.Code.read z i f=FingerTree.Code.read k i f)
    (noHeader : ∀ c∈A++B,c.base≠root ∧ c.base≠owner) :
    Stored D dir l r A B I (locate es) z := by
  have post := ready_after_install ready start ext outer_ bases lower rootLive ownerLive shells
    private_ fresh parent leaf base old frame coords noHeader
  apply preserve_links ready stored_ post
  intro e he
  have safe : e.addr∉h.keys := private_ _ (List.mem_append_right _ (List.mem_map_of_mem he))
  obtain ⟨row,lk,_⟩ := fetch (ready.refs e he).2.2.1
  have outside : e.addr∉bound.flatMap ExtractorInstall.Binding.rows := by
    intro hit
    rcases touched parent leaf base old hit with x|x|x|⟨c,hc,eq⟩
    · exact safe (outer_.live _ x)
    · exact fresh _ x (Finmap.mem_of_lookup_eq_some lk)
    · obtain ⟨c,hc,hc'⟩ := List.mem_map.mp x
      exact safe (hc' ▸ bases c hc)
    · exact safe (Finmap.mem_of_lookup_eq_some (fetch ((lower c hc).leaf _ eq).1.1).choose_spec.1)
  exact (frame _ (by simp [outside,show e.addr≠root from fun eq => safe (eq ▸ rootLive),
    show e.addr≠owner from fun eq => safe (eq ▸ ownerLive)])).trans ((ext _ _ lk).trans lk.symm)

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
