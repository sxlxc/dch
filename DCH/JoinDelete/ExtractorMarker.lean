module

public import DCH.JoinDelete.ExtractorRefresh
import Mathlib.Tactic

/-! A reserved allocator row survives publication of a rebuilt extractor. Its zeroth field may be nil because neither a shell nor a coordinate base has a nil zeroth field. -/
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

variable {Q : Routine 16 9} {step : PhysicalStep Cache} {live : Point → Bool} {send : Bool}
  {m : Mem} {a : TraversalState Cache} {X : List Point} {parent node owner limit : ℕ}
  {pivot : Cell} {ps : List Point}

local notation "site_" => RebuildSite Q step live D send m a X parent node owner pivot ps limit
local notation "area_" => (vertexFinset (a.store∪X.toFinset))
local notation "promoted_" => (vertexFinset a.store∩area_)
local notation "atStart" => (loaded m node owner a.store X.toFinset)

theorem marker {i : ℕ} {row : Fin 9 → Word} {z} (site : site_)
    (reb : Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer h z)
    (saved : ∀ k b,site.rep k b → k.lookup i=some row)
    (outside : i≠parent) (blank : row 0=.nil) (ne : i≠owner) : h.lookup i=some row := by
  obtain ⟨b,ans,dir,l,r,A,B,es,bound,out,eq,sep,ready,_,_,_,_,_,_,_,
    k,low,after,lower,changes,_⟩ := reb.layout
  have exists_ := saved _ _ after
  obtain ⟨_,_,_,thread,_⟩ := site.results k b after
  have no (c : Cell) (data : HasPayload k c) : i≠c.addr ∧ i≠c.base := by
    constructor
    · intro at_
      have rd := data.1
      rw [←at_] at rd
      simp [FingerTree.Code.read,exists_,blank] at rd
    · intro at_
      obtain ⟨r,lk,x,_⟩ := data.2
      rw [←at_,exists_] at lk
      cases lk
      simp [blank] at x
  refine changes.rows i outside ne ?_ _ exists_
  intro c hc
  have different := no c (Chain.hasPayload thread.cells hc)
  exact ⟨different.1,different.2,fun hit => (no _ ((lower _ hc).leaf i hit).1).1 rfl⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
