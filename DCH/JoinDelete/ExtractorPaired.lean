module

public import DCH.JoinDelete.ExtractorNext
public import DCH.Merger.Machine.ScanPivotNativeContinue
import Mathlib.Tactic

/-! Correspondence with the public merger on the caller's actual heap.
The physical representation retains the predecessor and bridge links as
well as the two input threads. -/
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

/-- Both tables use the same public names. -/
def Paired (D : Physical.Directory) (dir : ℕ) (h : Storage) (s : Cache)
    (I : Inputs) (loc : LocatorTable) : Prop :=
  layout s I loc ∧ ∃l r A B,Stored D dir l r A B I loc.locate h

theorem Paired.stored_at (pair : Paired D dir h s I loc) : stored h dir s I loc := by
  obtain ⟨ok,l,r,A,B,cache⟩ := pair
  obtain ⟨reg,es,ready,agree⟩ := cache.1.expose
  exact ⟨ok,reg,l,r,A,B,es,ready,fun q vis => (agree _ (points_of_ready ready
    (upperVertices_subset _ (mem_upperChain.mp vis)))).symm⟩

theorem Stored_injective (cache : Stored D dir l r A B I g h) :
    Set.InjOn g {p | p∈I.visible} := by
  obtain ⟨reg,es,ready,agree⟩ := cache.1.expose
  have eq (q) (vis : q∈I.visible) := agree q
    (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp vis)))
  intro p hp q hq same
  exact Handle.distinct ready hp hq ((eq p hp).trans (same.trans (eq q hq).symm))

theorem transferred {xs : List Point} {front : Word}
    (ok : layout s I ⟨g,impl.read s⟩)
    (packet : Transfer D h xs front (publicTable g h) (Stored D dir l r A B I g)) :
    Transfer D h xs front ⟨g,impl.read s⟩ (fun k => Paired D dir k s I ⟨g,impl.read s⟩) := by
  obtain ⟨retained,cells,cache,more,head_,chain,points,refs,fresh⟩ := packet.contents
  exact ⟨retained,cells,⟨ok,l,r,A,B,cache⟩,more,head_,chain,points,refs,fresh⟩

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
