module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Price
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

open SymbolicBridgeSearch (symBridgeLoop)
variable {item : Event} {pool : Finset Point} {grid : Heap}

variable {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}
  {es : List (Point × Point)}

def Results (x : Data) (lo v hi : Loc) (τ : Params) (A B : Inputs) (fresh : List Point) :=
  fun (e : Point × Point) (r : SearchResult) => ∃ run, Rated x lo v hi τ A B fresh r e run

private theorem equality (dummy : ExecutedSearch)
    (hits : List.Forall₂ Sound qs rs) (nd : es.Nodup)
    (rslt : List.Forall₂ (Results x lo v hi τ A B fresh) es rs) :
    ∃ f : Point × Point → ExecutedSearch,
      (∀ e ∈ es, ∃ ans, Rated x lo v hi τ A B fresh ans e (f e)) ∧
      (departures qs rs).length = ∑ e ∈ es.toFinset, (f e).departed.length := by
  induction hits generalizing es with
  | nil =>
    cases rslt
    exact ⟨fun _ => dummy,by simp,by simp [departures]⟩
  | @cons q r qs rs hit _ ih =>
    cases rslt with
    | @cons e _ es _ one rest =>
      obtain ⟨run,rated⟩ := one
      obtain ⟨off,simple⟩ := List.nodup_cons.mp nd
      obtain ⟨f,labels,len⟩ := ih simple rest
      let g (k) := if k = e then run else f k
      have same : ∀ k ∈ es, g k = f k := by
        intro k m
        exact ite_eq_right (fun eq : k = e => off (eq ▸ m))
      have start : g e = run := ite_eq_left (show e = e from rfl)
      refine ⟨g,?_,?_⟩
      · intro k m
        rcases List.mem_cons.mp m with rfl|mem
        · rw [start];exact ⟨_,rated⟩
        rw [same _ mem];exact labels _ mem
      have cnt : (g e).departed.length = r.departures.length := by
        rw [start,ExecutedSearch.departed,List.length_map,rated.result]
      have sum : (∑ k ∈ es.toFinset, (g k).departed.length) = (departures qs rs).length :=
        (Finset.sum_congr rfl (fun k m => by rw [same _ (List.mem_toFinset.mp m)])).trans len.symm
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using off),cnt,sum]
      simp [departures]

theorem total (graph : Graph x root base) (logical : Logical x I K u)
    (hits : List.Forall₂ Sound qs rs) (nd : es.Nodup)
    (rslt : List.Forall₂ (Results x lo v hi τ A B fresh) es rs) (old new_ : Finset Point) :
    (departures qs rs).length ≤ 14 * (fresh.length + 26 + (loss A B fresh old new_).card) := by
  by_cases empty : es = []
  · subst es
    cases rslt
    cases hits
    simp [departures]
  have avail : Nonempty ExecutedSearch := by
    cases rslt with
    | nil => contradiction
    | cons one _ => obtain ⟨r,_⟩ := one; exact ⟨r⟩
  obtain ⟨dummy⟩ := avail
  obtain ⟨run,labels,len⟩ := equality dummy hits nd rslt
  let E := es.toFinset
  let Q := budget x lo v hi τ A B fresh old new_
  have certified := executedRuns_valid (S:=B.points) (P:=pairsSet x lo v hi τ) (E:=E) run
    (fun e m => (labels e (List.mem_toFinset.mp m)).choose_spec.edge)
    (fun e m => (labels e (List.mem_toFinset.mp m)).choose_spec.finish)
    (fun e m => (labels e (List.mem_toFinset.mp m)).choose_spec.used)
  have cnt (e) (m : e ∈ E) : (run e).departed.length = ∑ z ∈ Q,(run e).departed.count z := by
    rw [← List.sum_toFinset_count_eq_length]
    apply Finset.sum_subset ((labels e (List.mem_toFinset.mp m)).choose_spec.cost old new_)
    intro z _ no
    simpa using (List.count_eq_zero.mpr (fun k => no (List.mem_toFinset.mpr k)))
  have cap : (pairsSet x lo v hi τ).card ≤ 12 := pairsSet_card graph logical
  have card : Q.card ≤ fresh.length + 26 + (loss A B fresh old new_).card := budget_card graph logical old new_
  rw [len,Finset.sum_congr rfl cnt,Finset.sum_comm]
  calc
    _ ≤ ∑ _z ∈ Q,14 := Finset.sum_le_sum (fun z _ => ((bridgeMoveMultiplicity certified z).2).trans (by omega))
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul];omega


end DCH.Unified.Merger.PhysMergerFinal.Cost
