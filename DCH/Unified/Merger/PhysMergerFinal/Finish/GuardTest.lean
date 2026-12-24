module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Markers
import Mathlib.Tactic

/-! Reduce the endpoint condition on the next reverse profile to the
two actual neighbor links read by the edit. A clipped pivot can never
fail this condition when the input definitions are live. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open DisjointCoreBack MergerBands SymbolicCreate
variable {y : Data} {u' : Name} {c : Cut} {τ : Params} {U : Renew.Window}

def suspect (w : Work root I J K G u b flip p xs h f s out) (east : Bool) :=
  linkedCut w.x (if east then w.hi else w.lo)

def AtTip (w : Work root I J K G u b flip p xs h f s out) (east : Bool) (c : Cut) :=
  (if east then c.left.point else c.right.point) = w.a.pivot.point

theorem neighbor (edit : PerturbedEdit I K b p xs J G flip) (old : Chords w.x b)
    (mc : c ∈ w.x.cuts b) (tip : ¬ Avoids w.a.pivot.point c.symbolic) :
    w.a.pivot.shortcut = none ∧ ∃ east, suspect w east = some c ∧ AtTip w east c := by
  obtain ⟨_,_,sl⟩ := w.post.slab
  obtain ⟨_,_,_,live,_⟩ := sl.input
  obtain ⟨τ,⟨_,tst,_⟩,call⟩ := ((sl.tests edit).and edit.geometry).exists
  have dir := tst.direction
  have legal := call.1.legal
  have mp := tst.lane (by simp : w.a.pivot ∈ [w.lo,w.a.pivot,w.hi])
  rw [←linked_addr live.graph (inAll mp)]
  by_cases left : c.left.point = w.a.pivot.point
  · have m := tst.lane (by simp : w.hi ∈ [w.lo,w.a.pivot,w.hi])
    have adj := tst.valid.old_right_link tst.right
    rw [tst.old, Loc.eval,←left] at adj
    rw [tip_unlinked live.graph dir legal old mc true mp left.symm]
    exact ⟨rfl,true,next_linked live.graph dir legal old mc m adj,left⟩
  have right : c.right.point = w.a.pivot.point := by
    by_contra bad
    exact tip ⟨left,bad⟩
  have m := tst.lane (by simp : w.lo ∈ [w.lo,w.a.pivot,w.hi])
  have adj := tst.valid.old_left_link tst.left
  simp only [tst.old,Loc.eval,←right] at adj
  rw [tip_unlinked live.graph dir legal old mc false mp right.symm]
  exact ⟨rfl,false,prev_linked live.graph dir legal old mc m adj,right⟩

def RemovedAtGuards (w : Work root I J K G u b flip p xs h f s out) (y : Data) : Prop :=
  w.a.pivot.shortcut = none → ∀ east, ∀ c ∈ suspect w east, AtTip w east c →
    ∀ a ∈ y.cuts b, a.symbolic ≠ c.symbolic

theorem retire_iff (edit : PerturbedEdit I K b p xs J G flip)
    (old : Chords w.x b) (origin : From w.data y J G) :
    Retired w y ↔ RemovedAtGuards w y := by
  constructor
  · intro gone _ east c _ tip v mv eq
    have no : Avoids w.a.pivot.point v.symbolic := gone _ mv
    rw [eq] at no
    cases east
    · exact no.2 tip
    exact no.1 tip
  intro guard a ma
  rcases origin b a ma with fresh|⟨v,mv,l,r⟩
  · exact ⟨fun eq => no_pivot w edit (eq ▸ fresh.1),fun eq => no_pivot w edit (eq ▸ fresh.2)⟩
  obtain ⟨c,mc,_,left,right⟩ := w.post.model.cuts _ _ mv
  have eq : a.symbolic = c.symbolic := by simp [Cut.symbolic,l,r,left,right]
  change Avoids w.a.pivot.point a.symbolic
  rw [eq]
  by_contra hit
  obtain ⟨clear,east,owner,tip⟩ := neighbor edit old (CutList.retained_mem.mp mc).1 hit
  exact guard clear east c owner tip a ma eq

theorem clipped_pivot (edit : PerturbedEdit I K b p xs J G flip)
    (old : ∀ d, Chords w.x d) (origin : From w.data y J G) (next : Logical y J G u')
    (clip : w.a.pivot.shortcut ≠ none) : ∀ d, Chords y d := by
  have gone := (retire_iff edit (old b) origin).mpr fun clear => (clip clear).elim
  intro d
  exact chord_after w origin next (old d) (fun _ => gone)

theorem unmarked_tip (edit : PerturbedEdit I K b p xs J G flip) (old : Chords w.x b)
    (origin : From w.data y J G)
    (band : Band U y τ (painted τ J G) b)
    (vertices : U.vertices ⊆ source J G b)
    (test : w.a.pivot.shortcut = none → ∀ east, ∀ c ∈ suspect w east, AtTip w east c →
      c.symbolic ∉ band.exterior ∧ ∀ g ∈ U.guards, g.cut = c.symbolic → ∀ m ∈ U.markers,
        symLtX (.point m) g.lo = true ∨ symLeX (.point m) g.hi = false) :
    Retired w y := by
  apply (retire_iff edit old origin).mpr
  intro clear east c mc tip a ma same
  obtain ⟨outside,unmarked⟩ := test clear _ _ mc tip
  have all := band.cuts.mem_iff.mp (List.mem_map_of_mem (f:=Cut.symbolic) ma)
  rcases List.mem_append.mp all with ext|local_
  · exact outside (same ▸ ext)
  rcases List.mem_append.mp local_ with keep|new_
  · obtain ⟨g,mg,eq⟩ := List.mem_map.mp keep
    obtain ⟨m,mm,lo,hi⟩ := saved_marker mg
    rcases unmarked g (symGuardScan_hit_subset _ _ mg) (eq.trans same) m mm with hit|hit
    · rw [hit] at lo;contradiction
    rw [hit] at hi;contradiction
  rw [same] at new_
  obtain ⟨l,r⟩ := new_vertex new_
  apply no_pivot w edit
  rw [←tip]
  cases east
  · exact vertices r
  exact vertices l

end DCH.Unified.Merger.PhysMergerFinal.Finish
