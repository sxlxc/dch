module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.DisjointCoreWindow.CutIndex
public import DCH.Merger.Cut
public import DCH.Merger.ApplyShortcuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

variable {x : Data} {r : ℕ} {h : Heap} {d : Bool} {J : Inputs} {t : Params}
  {c : Cut} {k : Shortcut} {v w : Loc}

theorem vertex_of_lane (dir : BareDirection t J x d) (legal : J.Legal) (m : v ∈ x.lane d) :
    v.eval t ∈ upperVertices (J.side d).toFinset := by
  rw [← mem_upperChain,← legal.side_canonical,← dir.source]
  exact List.mem_map_of_mem m

def Chords (x : Data) (d : Bool) : Prop :=
  ∀ c ∈ x.cuts d, c.left.point ∈ (x.lane d).map Loc.point ∧ c.right.point ∈ (x.lane d).map Loc.point

/-- The fixed-tip premise is attached to the input heap of legacy window proofs. -/
def ChordInput (r : ℕ) (h : Heap) (d : Bool) : Prop :=
  ∀ x old tab, LiveGraph x r old h tab → Chords x d

theorem chord_points (chords : Chords x d) (mc : c ∈ x.cuts d) :
    c.left.point ∈ (x.lane d).map Loc.point ∧ c.right.point ∈ (x.lane d).map Loc.point :=
  chords c mc

theorem bracket_of_dir (dir : Direction t J x d) (mc : c ∈ x.cuts d) :
    ∃ a z, a ∈ x.lane d ∧ z ∈ x.lane d ∧ a.shortcut ≠ some c.addr ∧ z.shortcut ≠ some c.addr ∧
      (∃ v ∈ x.lane d, v.shortcut = some c.addr) ∧
      (∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
        (v.eval t).1 ∈ Set.Ioo (a.eval t).1 (z.eval t).1) := by
  obtain ⟨a,z,ma,mz,ca,cz,_,_,inside,run⟩ := dir.brackets c mc
  exact ⟨a,z,ma,mz,ca,cz,inside,run⟩

theorem bracket_interval (graph : Graph x r h) (dir : Direction t J x d) (mc : c ∈ x.cuts d) :
    ∃ a z, a ∈ x.lane d ∧ z ∈ x.lane d ∧ a.shortcut ≠ some c.addr ∧ z.shortcut ≠ some c.addr ∧
      (a.eval t).1 < (z.eval t).1 ∧
      (∀ v ∈ x.lane d, c ∈ linkedCut x v ↔
        (v.eval t).1 ∈ Set.Ioo (a.eval t).1 (z.eval t).1) := by
  obtain ⟨a,z,ma,mz,ca,cz,⟨w,mw,mark⟩,run⟩ := bracket_of_dir dir mc
  obtain ⟨k,ev,_⟩ := cut_eval dir mc
  have mid := (run w mw).mp mark
  refine ⟨a,z,ma,mz,ca,cz,mid.1.trans mid.2,?_⟩
  intro v mv
  rw [linked_strict graph dir mv mc ev, ← run v mv, dir.owners v mv c mc]
  simp [ev]

theorem cut_vertices (_graph : Graph x r h) (dir : Direction t J x d)
    (legal : J.Legal) (chords : Chords x d) (mc : c ∈ x.cuts d) (ev : c.symbolic.evalOption t = some k) :
    k.left = c.left.eval t ∧ k.right = c.right.eval t ∧
      k.left ∈ upperVertices (J.side d).toFinset ∧ k.right ∈ upperVertices (J.side d).toFinset := by
  have vert {q : Loc} (m : q.point ∈ (x.lane d).map Loc.point) :
      q.eval t ∈ upperVertices (J.side d).toFinset := by
    obtain ⟨w,mw,e⟩ := List.mem_map.mp m
    simpa only [Loc.eval,e] using vertex_of_lane dir legal mw
  obtain ⟨l,r⟩ := chord_points chords mc
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact ⟨rfl,rfl,vert l,vert r⟩
  contradiction

theorem strict_iff_inside {T : Finset Point} (l : k.left ∈ upperVertices T)
    (r : k.right ∈ upperVertices T) {p : Point} (m : p ∈ upperVertices T) :
    k.height p.1 < p.2 ↔ p.1 ∈ Set.Ioo k.left.1 k.right.1 := by
  have left : k.height k.left.1 = k.left.2 := by simp [Shortcut.height]
  have right : k.height k.right.1 = k.right.2 := by
    unfold Shortcut.height edgeSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')];ring
  constructor
  · intro lt
    have ext : p.1 ∈ k.extent (upperClosure T) := by
      obtain ⟨y,le,mem⟩ := m.1
      exact ⟨y,lt.le.trans le,mem⟩
    rw [k.extent_of_vertices l r] at ext
    refine ⟨lt_of_le_of_ne ext.1 ?_,lt_of_le_of_ne ext.2 ?_⟩
    · intro eq
      rw [← upperVertex_x_injective l m eq,left] at lt
      exact lt_irrefl _ lt
    intro eq
    rw [upperVertex_x_injective m r eq,right] at lt
    exact lt_irrefl _ lt
  exact fun m' => SpliceView.above_intermediate k m'.1 m'.2 l.1 r.1 m left.le right.le

theorem linked_interval (graph : Graph x r h) (dir : Direction t J x d)
    (legal : J.Legal) (chords : Chords x d) (mc : c ∈ x.cuts d) (mv : v ∈ x.lane d) :
    c ∈ linkedCut x v ↔ (v.eval t).1 ∈ Set.Ioo (c.left.eval t).1 (c.right.eval t).1 := by
  obtain ⟨k,ev,_⟩ := cut_eval dir mc
  obtain ⟨a,b,l,r⟩ := cut_vertices graph dir legal chords mc ev
  rw [linked_strict graph dir mv mc ev,strict_iff_inside l r (vertex_of_lane dir legal mv),a,b]

/-- A guard that is itself a shortcut endpoint can reach the cut by one
inward lane step. This also works when the cut skips only one vertex. -/
theorem next_linked (graph : Graph x r h) (dir : Direction t J x d)
    (legal : J.Legal) (chords : Chords x d) (mc : c ∈ x.cuts d) (mv : v ∈ x.lane d)
    (adj : Adjacent (upperVertices (J.side d).toFinset) (c.left.eval t) (v.eval t)) :
    c ∈ linkedCut x v := by
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  obtain ⟨a,b,l,r⟩ := cut_vertices graph dir legal chords mc ev
  obtain ⟨p,mp,above⟩ := (dir.active k mk).1
  have inside := (strict_iff_inside l r mp).mp above
  rw [a,b] at inside
  exact (linked_interval graph dir legal chords mc mv).mpr
    ⟨adj.2.2.1,(adj.2.2.2 _ mp inside.1).trans_lt inside.2⟩

theorem prev_linked (graph : Graph x r h) (dir : Direction t J x d)
    (legal : J.Legal) (chords : Chords x d) (mc : c ∈ x.cuts d) (mv : v ∈ x.lane d)
    (adj : Adjacent (upperVertices (J.side d).toFinset) (v.eval t) (c.right.eval t)) :
    c ∈ linkedCut x v := by
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  obtain ⟨a,b,l,r⟩ := cut_vertices graph dir legal chords mc ev
  obtain ⟨p,mp,above⟩ := (dir.active k mk).1
  have inside := (strict_iff_inside l r mp).mp above
  rw [a,b] at inside
  have le := le_of_not_gt (fun lt => inside.2.not_ge (adj.2.2.2 _ mp lt))
  exact (linked_interval graph dir legal chords mc mv).mpr ⟨inside.1.trans_le le,adj.2.2.1⟩

end DCH.Unified.Merger.DisjointCoreWindow
