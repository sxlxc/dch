module

public import DCH.JoinDelete.ExtractorPromoteSite
import Mathlib.Tactic

/-! After moving visible vertices out of a leaf, the first deletion cannot violate the extractor inequality again. -/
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

namespace Promote
open Merger.Physical.BridgeCode (Script Atom)
open ExtractorMove (View)
variable {node owner cap root : ℕ} {xs pre post outer : List Cell} {x : Cell} {m : Local}
  {live : Point → Bool} {X : Finset Point} {a b : TraversalState Cache} {k : Storage}

variable {initial : Storage} {allRows : List Cell}

variable {S T : Finset Point} {z : TraversalState Cache} {ys : List Point} {sib : Node Cache}
  {cm : Cache} {tab : LocatorTable}

theorem no_second_rebuild (old : Disjoint S X) (vis : X⊆vertexFinset (S∪X))
    (need : needsExtraction S X) (canonical : vertexFinset S=S)
    (moved : T=S \ (vertexFinset S ∩ vertexFinset (S∪X))) (p : Point) :
    ¬needsExtraction T ((vertexFinset (S∪X)).erase p) := by
  let V := vertexFinset (S∪X)
  let P := vertexFinset S ∩ V
  let W := V.erase p
  have split : X∪P=V := (extract_relocate S X old vis).2.1
  have psub : P⊆S := by unfold P;rw [canonical];exact Finset.inter_subset_left
  have c := Finset.card_union_le X P
  rw [split] at c
  have rem : T.card=S.card-P.card := by rw [moved,Finset.card_sdiff_of_subset psub]
  have cs := Finset.card_le_card psub
  change (vertexFinset S).card+3*X.card<2*V.card at need
  rw [canonical] at need
  have smaller : T.card<V.card := by omega
  have ca : (vertexFinset T).card≤T.card :=
    Finset.card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
  have cb : (vertexFinset W).card≤W.card :=
    Finset.card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
  have bound := (Finset.card_le_card (vertices_union_subset T W)).trans (Finset.card_union_le ..)
  have left : V.card-1≤W.card := by
    by_cases own : p∈V
    · exact (Finset.card_erase_of_mem own).ge
    · simp [W,Finset.erase_eq_of_notMem own]
  change ¬((vertexFinset T).card+3*W.card<2*(vertexFinset (T∪W)).card)
  omega

theorem relocated {u : TraversalState Cache} {table : LocatorTable} {s : Cache} {old : List Point}
    (check : CheckRun publicOps (.branch true .leaf .leaf) (CheckedRun.atForm publicOps live .leaf) u z)
    (before : u.tree=.fork a.tree (.leaf old) s table) (after : z.tree=.fork sib (.leaf ys) cm tab)
    (valid : a.tree.Valid layout) (sep : Disjoint a.store old.toFinset)
    (vis : old.toFinset⊆vertexFinset (a.store∪old.toFinset)) (need : needsExtraction a.store old.toFinset) :
    let V := vertexFinset (a.store∪old.toFinset)
    sib.store=a.store \ (vertexFinset a.store ∩ V) ∧ ys.toFinset=V ∧ z.store=a.store∪old.toFinset := by
  cases check with
  | keep ok =>
    rw [before] at ok
    exact False.elim (ok need)
  | @rebuild t ans c X m loc _ hist call loc' =>
    dsimp only at before after
    obtain ⟨eq,left,_,_⟩ := Node.fork.inj before
    obtain ⟨eq',right,_,_⟩ := Node.fork.inj after
    cases Node.leaf.inj left
    cases Node.leaf.inj right
    subst sib
    have same : c.store=a.store := congrArg Node.store eq
    have stats := move_stats hist (eq.symm ▸ valid)
    have change_ := stats.2.2.2
    rw [same,extractList_set sep vis] at change_
    have shape : (UpperChain (vertexFinset (c.store∪old.toFinset))).toFinset=vertexFinset (a.store∪old.toFinset) := by
      rw [upperChain_vertices,upperChain_toFinset,same]
    refine ⟨change_,shape,?_⟩
    change t.store∪(UpperChain (vertexFinset (c.store∪old.toFinset))).toFinset=_
    rw [change_,shape]
    have lift := (extract_relocate a.store old.toFinset sep vis).1
    rw [(extract_relocate a.store old.toFinset sep vis).2.1] at lift
    exact lift

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
