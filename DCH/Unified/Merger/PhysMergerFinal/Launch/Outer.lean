module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Tie
import Mathlib.Tactic

/-! Locate the directed starting edge on the edited chain for either orientation, paying only for the replacement packet. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : State} {frame : Heap} {τ : Params} {q : Exact.Query}
  {l r : Loc} {z : Point} {back wall : Bool} {T : Finset Point}
  {ys : List Loc} {out : Point → Loc}

def correction (back wall : Bool) : Machine :=
  if back then adjust wall else .skip _ _

theorem correction_runs (load : Zone.Loaded s frame q l r) (sub : Contains frame s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (sign : Exact.XSign wall q τ l) (le : (l.eval τ).1 ≤ z.1) (lt : z.1 < (r.eval τ).1)
    (pair : Adjacent (upperVertices T) (l.eval τ) (r.eval τ))
    (road : Road false frame (!back) τ ys T out)
    (left : out (l.eval τ) = l) (right : out (r.eval τ) = r)
    {y : ℝ} (span : InnerSpan (UpperChain T) y)
    (width : axis (!back) z.1 < axis (!back) y) :
    ∃ t c d, (correction back wall).Runs s t (Zone.cost true wall + 10) s.size ∧
      t.heap = s.heap ∧ Starts (!back) T z.1 c d ∧ Pair t q back (out c) (out d) := by
  cases back
  · refine ⟨s,l.eval τ,r.eval τ,(Routine.skip_runs _).mono (Nat.zero_le _) le_rfl,rfl,
      ⟨pair,le,lt⟩,?_⟩
    rw [left,right]
    exact ⟨load.args,load.zero,load.west,load.east⟩
  by_cases same : (l.eval τ).1 = z.1
  · obtain ⟨p,prev⟩ := next_arc (east:=false) pair.1 (by rw [same];exact width) span
    have step := road.step _ _ prev
    rw [left] at step
    obtain ⟨t,go,hp,ok⟩ := adjust_runs load sub geo sign le (fun _ => step)
    rw [ite_eq_left same] at ok
    refine ⟨t,l.eval τ,p,go,hp,⟨prev,by rw [same],by rw [←same];exact prev.points.2.2⟩,?_⟩
    rw [left]; exact ok
  obtain ⟨t,go,hp,ok⟩ := adjust_runs (j:=l) load sub geo sign le (fun h => (same h).elim)
  rw [ite_eq_right same] at ok
  refine ⟨t,r.eval τ,l.eval τ,go,hp,⟨pair,neg_le_neg lt.le,neg_lt_neg (lt_of_le_of_ne le same)⟩,?_⟩
  rw [left,right]; exact ok

def locate (back wall : Bool) : Machine :=
  .seq (port 27) (Zone.patchWalk wall) (correction back wall)

def cost (wall : Bool) (n : ℕ) := Zone.patchWalkFee wall n + 1 + (Zone.cost true wall + 10)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {a v : Memory}
  {w : Work root I J K G u b flip p xs h f a v}

theorem locate_runs (load : Zone.Loaded s frame q w.lo w.hi) (sub : Contains frame s.heap)
    (inc : Contains w.ext frame) (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (inside : ¬ Zone.Outside w.lo w.hi τ z)
    (signs : ∀ u ∈ w.lo :: (w.vs ++ [w.hi]), Exact.XSign wall q τ u)
    (chain : ChainAt (w.data.lane b) τ T)
    (road : Road false frame (!back) τ (w.data.lane b) T out)
    (inv : ∀ j ∈ w.data.lane b, out (j.eval τ) = j)
    {y : ℝ} (span : InnerSpan (UpperChain T) y)
    (width : axis (!back) z.1 < axis (!back) y) :
    ∃ t c d, (locate back wall).Runs s t (cost wall xs.length) s.size ∧
      t.heap = s.heap ∧ Starts (!back) T z.1 c d ∧ Pair t q back (out c) (out d) := by
  obtain ⟨⟨pre,post,cut⟩,links⟩ := w.slice inc
  obtain ⟨m,l,r,walk,hp,pair,adj,lo,hi⟩ := Zone.patchWalk_runs load sub geo inside
    (front_pinned w.post inc b) cut links signs
  obtain ⟨ml,mr,edge⟩ := w.slice_edge chain adj
  have onLane (v) (mem : v ∈ w.lo :: (w.vs ++ [w.hi])) : v ∈ w.data.lane b := by
    simp at mem; simp [cut]; tauto
  have arc := SourceFace.adjacent edge (lo.trans_lt hi)
  obtain ⟨t,c,d,go,eq,ok⟩ := correction_runs pair (by rw [hp];exact sub)
    geo (signs _ ml) lo hi arc road (inv _ (onLane _ ml)) (inv _ (onLane _ mr)) span width
  rw [w.patch_length] at walk
  exact ⟨t,c,d,(Routine.seq_runs (port 27) walk go).mono le_rfl (max_le le_rfl walk.output_size),
    eq.trans hp,ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
