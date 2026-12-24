module
public import DCH.Unified.Merger.SpineCore.CompareExec
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open Physical.BridgeCode (Script ops Atom)
open Shadow
open SymbolicCreate (TaggedPointRow)

open Overlay MergerInit
open DisjointCoreFront (Across accepts_scaled accepts_sign column_correct)
variable {S T : Finset Point} {H : Finset Shortcut} {t : Params}

theorem on_line {p a b : Point} (lt : a.1 < b.1) (h : p ∈ segment ℝ a b) :
    p.2 = edgeHeight a b p.1 := by
  obtain ⟨i,j,_,_,add,rfl⟩ := h
  change i*a.2+j*b.2 = edgeHeight a b (i*a.1+j*b.1)
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr lt).ne']
  linear_combination a.1 * b.2 * -add + a.2 * b.1 * add

theorem equality_x (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (e : EdgeEquality S T H) {a b : Point}
    (ab : Adjacent (upperVertices T) a b) (on_ : e.point ∈ segment ℝ a b) :
    let m := homMeet e.l e.r a b
    m.2.2 ≠ 0 ∧ m.1 / m.2.2 = e.point.1 := by
  have u := on_line e.edge.2.2.1 e.along
  have v := on_line ab.2.2.1 on_
  have ne := crossing_slopes gp dis e.edge ab u v
  obtain ⟨nz,x⟩ := meetFormula ⟨e.l,e.r⟩ ⟨a,b⟩ e.edge.2.2.1 ab.2.2.1 ne
  refine ⟨nz,x.trans ?_⟩
  rw [abscissa,div_eq_iff (sub_ne_zero.mpr ne)]
  dsimp [Edge.intercept]
  unfold edgeHeight at u v
  linarith

def Value (t : Params) (w : Args) (z : Point) := match w.r with
  | none => z.1 = (w.q.eval t).1
  | some r =>
    let m := homMeet (w.a.eval t) (w.b.eval t) (w.q.eval t) (r.eval t)
    m.2.2 ≠ 0 ∧ m.1 / m.2.2 = z.1

theorem value_exit {l : Line} {q : Loc} {z : Point} (m : l.hitA = some q)
    (hit : l.exitAt t z) : Value t ⟨l.a,l.b,q,l.hitB⟩ z := by
  obtain ⟨a,ha,h⟩ := hit
  obtain rfl := Option.some.inj (m.symm.trans ha)
  dsimp only [Value]
  cases e : l.hitB <;> rw [e] at h
  · exact h.1
  exact ⟨h.1,congrArg Prod.fst h.2⟩

def Correct (t : Params) (w : Args) (v : Loc) :=
  ∀ dir z, Value t w z → (w.test dir v = true ↔ Across dir (v.eval t) z)

theorem correct (w : Args) (v : Loc) : ∀ᶠ t in levels, Correct t w v := by
  rcases w with ⟨a,b,q,_|r⟩
  · filter_upwards [decidePred_sound polyCmpX ![q.point,v.point]] with t h
    intro dir z hz
    change z.1 = (q.eval t).1 at hz
    rw [eval_polyCmpX] at h
    change column dir v.point a.point b.point q.point none = true ↔ _
    rw [column,accepts_sign h]
    change (if dir then (q.eval t).1 - (v.eval t).1 ≤ 0 else 0 ≤ (q.eval t).1 - (v.eval t).1) ↔ _
    simp [Across,hz,sub_nonneg]
  filter_upwards [decidePred_sound polyMeetXVsPt ![a.point,b.point,q.point,r.point,v.point]]
    with t h
  intro dir z hz
  obtain ⟨nz,e⟩ := hz
  rw [eval_polyMeetXVsPt _ nz] at h
  change column dir v.point a.point b.point q.point (some r.point) = true ↔ _
  rw [column,accepts_scaled h nz]
  cases dir <;> simp [Across,←e,Loc.eval,sub_nonneg]

end Compare

end DCH.Unified.Merger.SpineCore.Init
