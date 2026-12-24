module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Corner
import Mathlib.Tactic

/-! The raw bridge between consecutive historical cuts remains a supported segment, including when both corners share one raw edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

variable {P Q : Point}

theorem extent_connected (k : Shortcut) (T : Finset Point) :
    OrdConnected (k.extent (upperClosure T)) := by
  let m := edgeSlope k.left k.right
  have eq : k.extent (upperClosure T) = lineDomain (upperClosure T) m (k.left.2-m*k.left.1) := by
    ext z
    change ((z,k.height z) ∈ upperClosure T) ↔ ((z,m*z+(k.left.2-m*k.left.1)) ∈ upperClosure T)
    rw [show k.height z = m*z+(k.left.2-m*k.left.1) by unfold Shortcut.height m;ring]
  rw [eq]
  exact (lineDomain_convex (convex_upperClosure T) _ _).ordConnected

theorem Surface.strict_bridge (s : Surface x sd f τ T H)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b)
    (mk : k ∈ x.cuts sd) (mj : j ∈ x.cuts sd)
    (own : a.shortcut = some k.addr) (other : b.shortcut = some j.addr)
    (ne : a.shortcut ≠ b.shortcut) :
    (meet τ a b k).1 < (meet τ a b j).1 := by
  let t : Shortcut := ⟨k.left.eval τ,k.right.eval τ,s.valid k mk⟩
  let u : Shortcut := ⟨j.left.eval τ,j.right.eval τ,s.valid j mj⟩
  obtain ⟨p,_,_⟩ := s.right_crossing pair mk own (by rw [←own]; exact ne.symm)
  obtain ⟨q,le,_⟩ := s.left_crossing pair mj (by rw [←other];exact ne) other
  have mem (P : Point) (m : P ∈ ClippedChain T H) (v : Shortcut)
      (e : P.2 = lineYAt v.left v.right P.1) : P.1 ∈ v.extent (upperClosure T) := by
    change (P.1,v.height P.1) ∈ upperClosure T
    rw [shortcut_height_eq,←e]
    exact (mem_clippedRegion.mp m.1).1
  have diff : t ≠ u := by
    intro eq
    have h : lineYAt u.left u.right (a.eval τ).1 < (a.eval τ).2 := by
      rw [←eq]
      exact (s.above mk pair.mem.1).mp own
    exact ne (((s.above mj pair.mem.1).mpr h).trans other.symm)
  have start : (a.eval τ).1 ∈ t.extent (upperClosure T) := by
    obtain ⟨y,le',hit⟩ := (s.vertex pair.mem.1).1
    exact ⟨y,le_trans ((shortcut_height_eq t _).le.trans ((s.above mk pair.mem.1).mp own).le) le',hit⟩
  by_contra! bad
  exact Set.disjoint_left.mp (s.apart (s.cut_eval mk).2 (s.cut_eval mj).2 diff)
    ((extent_connected t T).out start (mem _ p.extreme t p.cut) ⟨le,bad⟩)
    (mem _ q.extreme u q.cut)

inductive West (x : Data) (sd : Bool) (τ : Params) (a b : Loc) : Point → Prop
  | clear (cl : a.shortcut = none) : West x sd τ a b (a.eval τ)
  | cut {k : Cut} (mk : k ∈ x.cuts sd) (own : a.shortcut = some k.addr)
      (other : b.shortcut ≠ some k.addr) : West x sd τ a b (meet τ a b k)

inductive East (x : Data) (sd : Bool) (τ : Params) (a b : Loc) : Point → Prop
  | clear (cl : b.shortcut = none) : East x sd τ a b (b.eval τ)
  | cut {k : Cut} (mk : k ∈ x.cuts sd) (own : b.shortcut = some k.addr)
      (other : a.shortcut ≠ some k.addr) : East x sd τ a b (meet τ a b k)

theorem Surface.edge (s : Surface x sd f τ T H)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b)
    (l : West x sd τ a b P) (r : East x sd τ a b Q) :
    Face T H (a.eval τ) (b.eval τ) P Q := by
  have lt := (pair.eval s.lane.chain.order).2.2.1
  have first : P ∈ ClippedChain T H ∧ P.2 = lineYAt (a.eval τ) (b.eval τ) P.1 ∧
      P.1 ≤ (b.eval τ).1 := by
    cases l with
    | clear cl => exact ⟨(s.clear_iff pair.mem.1).mpr cl,by simp [lineYAt],lt.le⟩
    | cut mk own other =>
      obtain ⟨p,_,le⟩ := s.right_crossing pair mk own other
      exact ⟨p.extreme,p.raw,le⟩
  have last : Q ∈ ClippedChain T H ∧ Q.2 = lineYAt (a.eval τ) (b.eval τ) Q.1 ∧
      (a.eval τ).1 ≤ Q.1 := by
    cases r with
    | clear cl =>
      exact ⟨(s.clear_iff pair.mem.2).mpr cl,by
        simp only [lineYAt]
        field_simp [(sub_pos.mpr lt).ne']
        ring,lt.le⟩
    | cut mj own other =>
      obtain ⟨p,le,_⟩ := s.left_crossing pair mj other own
      exact ⟨p.extreme,p.raw,le⟩
  have width : P.1 ≤ Q.1 := by
    cases l with
    | clear _ => exact last.2.2
    | cut mk own other =>
      cases r with
      | clear _ => exact first.2.2
      | cut mj ow _ => exact (s.strict_bridge pair mk mj own ow (by rw [own];exact other.symm)).le
  exact ⟨first.1,last.1,width,first.2.1,last.2.1,s.raw_support pair⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
