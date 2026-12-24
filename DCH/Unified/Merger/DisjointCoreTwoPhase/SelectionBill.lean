module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SelectionFlow
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Composition
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WindowInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open Phase GuardWindowBridge Schedule

def selectedSites (xs : List SiteData) : Finset Point :=
  ((xs.flatMap fun s => [s.lo,s.hi]).filterMap fun b =>
    if b.kind = .established ∧ !b.vertex.virtual then some b.vertex.point.pt else none).toFinset

theorem selected_both (x : Data) : selectedSites x.both = x.selected := rfl

theorem selected_subset (xs : List SiteData) : selectedSites xs ⊆ origins xs := by
  intro u m
  obtain ⟨b,h,k⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  obtain ⟨z,n,r⟩ := List.mem_flatMap.mp h
  have hit : u ∈ marks b := by
    split at k
    · rename_i tag
      have e := Option.some.inj k
      rw [marks,ite_eq_left (show (b.kind = .established ∨ b.kind = .awaiting) ∧ !b.vertex.virtual
        from ⟨.inl tag.1,tag.2⟩),e]
      exact Finset.mem_singleton_self _
    contradiction
  have here : u ∈ marks z.lo ∪ marks z.hi := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl
    · exact Finset.mem_union_left _ hit
    exact Finset.mem_union_right _ hit
  clear m h
  induction xs with
  | nil => cases n
  | cons y ys ih =>
    rcases List.mem_cons.mp n with rfl|p
    · exact Finset.mem_union_left _ here
    exact Finset.mem_union_right _ (ih p)

namespace Engine

variable {s t : State} {xs zs : List SiteData} {one two : Limits} {I J : Inputs}
  {K G : Finset Point} {L : List Point} {work m : ℕ} {js : List Fusion.Job}
  {a b : Phase.Queue} {raw : List Event} {d : WindowData} {old : ℕ}

def newlySelected (initial left right : List SiteData) :=
  selectedSites (left ++ right) \ selectedSites initial

theorem Trace.selection_bound (trace : Trace side s t xs one two I J K G L work js a b zs m raw)
    (carry : Fusion.names js ⊆ origins a.done)
    (initial : origins xs ⊆ selectedSites d.windowSites) :
    (newlySelected d.windowSites zs.reverse b.done).card ≤ a.picked + b.picked := by
  obtain ⟨_,_,_,_,ys,_,_,_,_,_,_,_,_,_,_,_,_,first,_,joined,last,_⟩ := trace.stages
  obtain ⟨u,p,h⟩ := first.marks
  obtain ⟨v,q,g⟩ := last.marks
  rw [origins_reverse] at g
  rw [← joined.cells.names_eq] at carry
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le u v).trans (Nat.add_le_add p q))
  intro x mem
  obtain ⟨got,old⟩ := Finset.mem_sdiff.mp mem
  have sub := selected_subset _ got
  rw [origins_append,origins_reverse] at sub
  have use (k : x ∈ origins zs ∪ origins ys) : x ∈ u ∪ v :=
    Finset.mem_union_left _ ((Finset.mem_union.mp (h (carry k))).resolve_left fun m => old (initial m))
  rcases Finset.mem_union.mp sub with x|y
  · exact use (Finset.mem_union_left _ x)
  rcases Finset.mem_union.mp (g y) with y|y
  · exact use (Finset.mem_union_right _ y)
  exact Finset.mem_union_right _ y

theorem Trace.window_bill (trace : Trace side s t xs one two I J K G L work js a b zs m raw)
    {extraCredit : ℕ} (credit : archiveReserve xs ≤ archiveReserve d.windowSites + extraCredit)
    (carry : Fusion.names js ⊆ origins a.done)
    (initial : origins xs ⊆ selectedSites d.windowSites) :
    work + archiveReserve zs.reverse + archiveReserve b.done +
      extra_core*(newlySelected d.windowSites zs.reverse b.done).card ≤
    archiveReserve d.windowSites + extraCredit + C_tp * units xs js a b m raw.length := by
  have sel := Nat.mul_le_mul_left extra_core (trace.selection_bound carry initial)
  exact (Nat.add_le_add_left sel _).trans
    (trace.bill.trans (Nat.add_le_add credit (estimate ..)))

end Engine

end DCH.Unified.Merger.DisjointCoreTwoPhase
