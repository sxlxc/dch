module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekBeyond
import Mathlib.Tactic

/-! Following a locator link yields the first strictly later column or the boundary sentinel. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

private theorem successor (f : Loc → ℝ)
    (chain : (pre ++ v::tail).Pairwise (fun p q => f p < f q))
    (m : z ∈ pre ++ v::tail) :
    f v < f z ↔ ∃ l ∈ tail.head?, f l ≤ f z := by
  obtain ⟨_,run,left⟩ := List.pairwise_append.mp chain
  obtain ⟨first_,ord⟩ := List.pairwise_cons.mp run
  constructor
  · intro lt
    have mem : z ∈ tail := by
      rcases List.mem_append.mp m with before|rest
      · exact (lt.not_ge (left _ before v List.mem_cons_self).le).elim
      exact (List.mem_cons.mp rest).resolve_left (fun e => lt.ne (congrArg f e.symm))
    cases tail with
    | nil => contradiction
    | cons u us =>
      refine ⟨u,rfl,?_⟩
      rcases List.mem_cons.mp mem with rfl|mu
      · exact le_rfl
      exact ((List.pairwise_cons.mp ord).1 z mu).le
  rintro ⟨l,ml,le⟩
  exact (first_ _ (List.mem_of_head? ml)).trans_le le

theorem next (st : Chord.State x root h) (mask : Compressed x h g)
    (a : ProbeFacts x A τ d) (mv : v ∈ x.lane d) (east : Bool) :
    ∃ ll : Option Loc, Slot g v.addr (along east) (token ll) ∧
      (∀ u ∈ ll, u ∈ x.lane d) ∧ ∀ u ∈ x.lane d,
        column east (v.eval τ).1 < column east (u.eval τ).1 ↔
        ∃ l ∈ ll, column east (l.eval τ).1 ≤ column east (u.eval τ).1 := by
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem mv
  obtain ⟨_,rd,_,right,left,_⟩ := line st eq
  have ord := a.ordered
  cases east
  · refine ⟨pre.getLast?,packed_slot mask (by decide) ⟨_,rd,?_⟩,?_,?_⟩
    · simpa [along,token] using left
    · intro u m
      rw [eq]
      exact List.mem_append_left _ (List.mem_of_getLast? m)
    intro u mu
    have rev : (tail.reverse ++ v::pre.reverse).Pairwise
        (fun u w => -(u.eval τ).1 < -(w.eval τ).1) := by
      have back : (x.lane d).reverse.Pairwise (fun p q => (q.eval τ).1 < (p.eval τ).1) :=
        List.pairwise_reverse.mpr ord
      simpa [eq] using back
    have member : u ∈ tail.reverse ++ v::pre.reverse := by
      simpa [eq] using List.mem_reverse.mpr mu
    simpa only [List.head?_reverse,column,Bool.false_eq_true,ite_false] using
      successor (fun z => -(z.eval τ).1) rev member
  refine ⟨tail.head?,packed_slot mask (by decide) ⟨_,rd,?_⟩,?_,?_⟩
  · simpa [along,token,DisjointCore.front] using right
  · intro u m
    rw [eq]
    exact List.mem_append_right _ (.tail _ (List.mem_of_head? m))
  intro u m
  rw [eq] at ord m
  exact successor (fun z => (z.eval τ).1) ord m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
