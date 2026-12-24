module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.OnChains
public import DCH.Unified.Merger.GuardWindowBridge.Budget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open DCH.Merger.Physical.BridgeCode BypassTable Overlay CutList
variable {e : Point × Point} {view : SpliceView}


variable {fresh : List Point}

open MergerReplace.Search (atAddr model)
variable {L : List Loc} {tag : ℕ → Word} {links : Links} {phy : Heap}

open MergerCharges DCH.Merger.Physical
variable {ans : SearchResult} {e' : ExecutedSearch}

def pairsSet (x : Data) (lo v hi : Loc) (τ : Params) :=
  savedPairs (bank x lo v hi τ true) ∪ savedPairs (bank x lo v hi τ false)

def loss (A B : Inputs) (fresh : List Point) (old new_ : Finset Point) :=
  drops A B fresh old new_ false ∪ drops A B fresh old new_ true

def budget (x : Data) (lo v hi : Loc) (τ : Params)
    (A B : Inputs) (fresh : List Point) (old new_ : Finset Point) :=
  fresh.toFinset ∪ corners x lo v hi τ ∪ loss A B fresh old new_

structure Rated (x : Data) (lo v hi : Loc) (τ : Params) (A B : Inputs) (fresh : List Point)
    (answer : SearchResult) (e : Point × Point) (run : ExecutedSearch) : Prop where
  result : run.result = answer
  finish : run.finish = e
  edge : Adjacent (upperVertices B.points) e.1 e.2
  used : run.UsesTable (pairsSet x lo v hi τ)
  cost : ∀ old new_, run.departed.toFinset ⊆ budget x lo v hi τ A B fresh old new_

theorem pairsSet_card (graph : Graph x root base) (logical : Logical x I K u) :
    (pairsSet x lo v hi τ).card ≤ 12 := by
  have few (d : Bool) : (savedPairs (bank x lo v hi τ d)).card ≤ 6 := by
    unfold savedPairs
    refine (List.toFinset_card_le _).trans ?_
    simp only [bank,List.length_map]
    exact List.length_filter_le .. |>.trans (by rw [Finset.length_toList]; exact damageOwners_card graph logical ..)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (few true) (few false))

theorem budget_card (graph : Graph x root base) (logical : Logical x I K u)
    (old new_ : Finset Point) :
    (budget x lo v hi τ A B fresh old new_).card ≤ fresh.length + 26 + (loss A B fresh old new_).card :=
  (Finset.card_union_le ..).trans (Nat.add_le_add_right ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (corner_count graph logical))) _)

theorem Rated.length (rated : Rated x lo v hi τ A B fresh ans e e')
    (graph : Graph x root base) (logical : Logical x I K u) (old new_ : Finset Point) :
    ans.departures.length ≤ fresh.length + 26 + (loss A B fresh old new_).card := by
  have cap := (Finset.card_le_card (rated.cost old new_)).trans (budget_card graph logical old new_)
  rw [List.toFinset_card_of_nodup e'.departed_nodup,ExecutedSearch.departed,List.length_map,rated.result] at cap
  exact cap

namespace Window
variable (W : Window x root base I A B τ a lo hi b view fresh)
local notation "P" => a.pivot.eval τ
local notation "L" => lo.eval τ
local notation "R" => hi.eval τ
local notation "M" => bank x lo a.pivot hi τ
local notation "D" => damageOwners x lo a.pivot hi

include W

theorem rated {s t : Point}
    (pass : Pass e' (side B d) (side B (!d)) s t (savedLookups (side B d) (side B (!d)) s t (M d) (M (!d))))
    (answer : e'.result = ans) (finish : e'.finish = e)
    (event : BridgeEvent (side B d) (side B (!d)) e.1 e.2 s t)
    (adj : Adjacent (upperVertices B.points) e.1 e.2) (ls : e.1 ∈ side B d) (rt : e.2 ∈ side B (!d))
    (paid : ChargedEdge x lo a.pivot hi τ e) :
    Rated x lo a.pivot hi τ A B fresh ans e e' := by
  refine ⟨answer,finish,adj,?_,?_⟩
  · have sub (d : Bool) : savedPairs (M d) ⊆ pairsSet x lo a.pivot hi τ := by
      cases d
      · exact Finset.subset_union_right
      exact Finset.subset_union_left
    obtain ⟨⟨z,plan,rfl⟩,_⟩ := pass
    exact uses_restricted _ _ _ _ (sub d) (sub (!d)) rfl rfl
  subst e
  have acct := W.account paid
  have step := W.step
  obtain ⟨legal,edit,rfl,before,after_,dis,dis'⟩ := step
  intro old new_ q m
  by_cases born : q ∈ fresh
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr born))
  have fall := pass.general_departures legal edit before after_ dis dis' d old new_ MergerReplace.factor event adj acct ls rt
    (List.mem_toFinset.mp m)
  rcases fall.resolve_left born with corner | ⟨g,credit⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ corner)
  apply Finset.mem_union_right
  cases g
  · exact Finset.mem_union_left _ (mem_drops.mpr ⟨born,credit⟩)
  exact Finset.mem_union_right _ (mem_drops.mpr ⟨born,credit⟩)

end Window

end DCH.Unified.Merger.PhysMergerFinal.Cost
