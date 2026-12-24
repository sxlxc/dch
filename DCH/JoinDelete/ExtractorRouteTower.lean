module

public import DCH.JoinDelete.ExtractorRoutePublish
import Mathlib.Tactic

/-! At each point of the edited leaf the lower slot is followed by the upper slot exactly when visible above. -/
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

variable {x' y' : Site} {S T R U : Finset Point} {node j : ℕ}
  {slots next : Point → List ℕ} {small large : List Point}

def AtLevel (h : Storage) (x y : Site) (l r : ℕ) (slots : Point → List ℕ)
    (p : Point) (upper : List Point) :=
  ∃i tail,Pin h x p l i ∧
    ((p∉upper ∧ slots p=i::tail) ∨
      (p∈upper ∧ ∃j,Pin h y p r j ∧ slots p=j::i::tail))

def OnPath (h : Storage) (x y : Site) (l r : ℕ) (slots : Point → List ℕ)
    (S R U : Finset Point) :=
  ∀p∈S,p∈UpperChain (S∪R) → AtLevel h x y l r slots p (UpperChain (S∪R∪U))

theorem OnPath.find (path : OnPath h x y l r slots S R U)
    (mem : p∈S) (hit : p∈UpperChain (S∪R∪U)) :
    ∃i j,Pinned h x y slots l r p i j := by
  have seen : p∈UpperChain (S∪R) := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child Finset.subset_union_left (Finset.mem_union_left R mem)
      (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨i,tail,a,h₁|⟨_,j,b,eq⟩⟩ := path p mem seen
  · exact False.elim (h₁.1 hit)
  · exact ⟨i,j,a,b,tail,eq⟩

structure Added (h : Storage) (x : Site) (node : ℕ) (xs : List Cell) (L : List Point) : Prop where
  data : xs.map Cell.point=L
  nodup : (xs.map Cell.point).Nodup
  pins : ∀c∈xs,Pin h x c.point node c.addr

theorem Added.has (seen : Added h x node xs L) (hit : p∈L) (slots : Point → List ℕ) :
    ∃i,Pin h x p node i ∧ added slots xs p=i::slots p := by
  rw [←seen.data] at hit
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
  refine ⟨q.addr,seen.pins q hq,?_⟩
  unfold added
  split
  · rename_i found
    obtain ⟨mem,eq⟩ := Classical.choose_spec found
    rw [(List.inj_on_of_nodup_map seen.nodup) mem hq eq]
  · exact False.elim (by rename_i no;exact no ⟨q,hq,rfl⟩)

theorem Added.miss (seen : Added h x node xs L) (absent : p∉L) (slots : Point → List ℕ) :
    added slots xs p=slots p := by
  unfold added
  split
  · rename_i h
    exact False.elim (absent (seen.data ▸ List.mem_map.mpr h))
  · rfl

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
