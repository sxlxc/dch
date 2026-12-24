module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDrift
import Mathlib.Tactic

/-! Charge one pin sweep step per visible point or retired cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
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



def owners (us : List Loc) := (us.filterMap Loc.shortcut).toFinset
def score (us : List Loc) := (visibleInside us).length + (owners us).card

theorem marked_drop (all : ∀ q ∈ v::mid, q.shortcut = some i)
    (none : ∀ u ∈ xs, u.shortcut ≠ some i) :
    score ((v::mid)++xs) = score xs + 1 := by
  have empty : visibleInside (v::mid) = [] :=
    List.filter_eq_nil_iff.mpr fun q mq => by simp [all _ mq]
  have same : visibleInside ((v::mid)++xs) = visibleInside xs := by
    unfold visibleInside at empty ⊢
    rw [List.filter_append,empty,List.nil_append]
  have off : i ∉ owners xs := by
    intro hit
    obtain ⟨w,mw,mark⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hit)
    exact none _ mw mark
  have fresh : owners (v::mid) = {i} := by
    ext j
    simp only [owners,List.mem_toFinset,List.mem_filterMap,Finset.mem_singleton]
    constructor
    · rintro ⟨w,mw,tag⟩
      exact Option.some.inj (tag.symm.trans (all _ mw))
    rintro rfl
    exact ⟨v,List.mem_cons_self,all _ List.mem_cons_self⟩
  have updated : owners ((v::mid)++xs) = insert i (owners xs) := by
    unfold owners at fresh ⊢
    rw [List.filterMap_append,List.toFinset_append,fresh,Finset.singleton_union]
  unfold score
  rw [same,updated,Finset.card_insert_of_notMem off];omega

theorem after_guard {w : Loc} (br : Bracket (x.lane d) c l w)
    (lane : x.lane d = pre ++ w::tail) :
    ∀ u ∈ w::tail, u.shortcut ≠ some c.addr := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  rw [lane,List.pairwise_append,List.pairwise_cons] at ord
  intro u m touch
  have less := ((run u (by simp [lane,m])).mp touch).2
  rcases List.mem_cons.mp m with rfl|inTail
  · exact lt_irrefl _ less
  exact (ord.2.1.1 u inTail).not_ge less.le

theorem follow_of_lane (fr : Frame x h root d past gone cs g)
    (pos : x.lane d = pre ++ z::(xs++tail)) (stop : (z::xs).getLast? = some r) :
    Follow g z r xs := by
  cases xs with
  | nil =>
    obtain rfl : z = r := Option.some.inj stop
    simp [Follow]
  | cons w ys =>
    have nz : z.addr ≠ r.addr := by
      obtain ⟨init,eq⟩ := List.getLast?_eq_some_iff.mp
        (show (w::ys).getLast? = some r by simpa using stop)
      exact ends_ne fr.state (pre:=pre) (vs:=init) (tail:=tail) (by rw [pos,eq];simp)
    unfold Follow
    rw [ite_eq_right nz]
    exact fr.next pos

theorem prev_marked (a : State x root h)
    (lane : x.lane d = pre ++ l::tail) (mark : l.shortcut = some i) : pre ≠ [] := by
  intro nil
  subst pre
  rw [List.nil_append] at lane
  have m : l ∈ x.lane d := by simp [lane]
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (a.marks d _ m i mark)
  obtain ⟨p,q,br,_⟩ := a.guards d c mc
  obtain ⟨τ,order,run⟩ := br.run.exists
  have early := ((run l m).mp mark).1
  have mp := br.left
  rw [lane] at mp order
  rcases List.mem_cons.mp mp with rfl|hit
  · exact early.ne rfl
  exact early.not_ge ((List.pairwise_cons.mp order).1 _ hit).le

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
