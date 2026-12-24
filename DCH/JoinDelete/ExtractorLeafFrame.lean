module

public import DCH.JoinDelete.ExtractorClimb
public import DCH.JoinDelete.ForkLeaf
import Mathlib.Tactic

/-! The private merger rows and shared coordinates survive the leaf splice, the clearing of the parent link, and the release of the leaf occurrence. -/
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
variable {outer out : List Cell} {owner : ℕ} {x y : Cell} {k : Storage}

theorem lookup_congr {i : ℕ}
    (eq : ∀f,FingerTree.Code.read k i f=FingerTree.Code.read h i f) : k.lookup i=h.lookup i := by
  cases a : k.lookup i <;> cases b : h.lookup i
  · rfl
  · have := eq 0;simp [FingerTree.Code.read,a,b] at this
  · have := eq 0;simp [FingerTree.Code.read,a,b] at this
  · congr 1
    funext f
    simpa [FingerTree.Code.read,a,b] using eq f

private theorem live_base {c : Cell} (base : Base h c)
    (child : Thread h owner out) :
    c.base∉owner::out.map Cell.addr := by
  intro here
  rcases List.mem_cons.mp here with eq|shell
  · obtain ⟨row,lk,_,v⟩ := base
    have hd := child.forward.1
    rw [←eq] at hd
    cases out <;> simp [FingerTree.Code.read,lk,v,nextAt] at hd
  · obtain ⟨q,mem,e⟩ := List.mem_map.mp shell
    exact base_not_shell base (Chain.hasPayload child.cells mem) e.symm

theorem after_splice {reg}
    (ready : Ready ⟨reg,h⟩ I dir l r A B es)
    (merger : Stored D dir l r A B I (locate es) h)
    (child : Thread h owner out)
    (separate : ∀i∈cacheRows dir l r A B es,i∉owner::out.map Cell.addr)
    (free : x.addr∉cacheRows dir l r A B es)
    (hx : HasPayload h x) (hy : y∈out)
    (frame : ∀i∉owner::out.map Cell.addr,∀f,FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    Stored D dir l r A B I (locate es) (unwound k x.addr y.addr) ∧
    Ready ⟨reg,unwound k x.addr y.addr⟩ I dir l r A B es := by
  have fixed (i) (away : i∉owner::out.map Cell.addr) (other : i≠x.addr) :
      (unwound k x.addr y.addr).lookup i=h.lookup i := by
    have diff : i≠y.addr := fun eq => away (eq ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem hy))
    rw [←lookup_congr (frame _ away)]
    simp [unwound,setField,Finmap.lookup_erase_ne diff]
    split <;> simp_all only [Finmap.lookup_insert_of_ne _ other]
  have same (i) (hi : i∈cacheRows dir l r A B es) := fixed i (separate i hi) (fun eq => free (eq ▸ hi))
  have bases (q) (hq : q∈A++B) : Base (unwound k x.addr y.addr) q := by
    have data : HasPayload h q := (List.mem_append.mp hq).elim (Chain.hasPayload ready.roots.leftSource.cells)
      (Chain.hasPayload ready.roots.rightSource.cells)
    have eq := fixed _ (live_base data.2 child) (base_not_shell data.2 hx)
    unfold Base;rw [eq];exact data.2
  refine ⟨?_,ready_copy ready same bases⟩
  exact preserve_links ready merger (ready_copy ready same bases)
    (fun e he => same _ (List.mem_append_right _ (List.mem_map_of_mem he)))

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
