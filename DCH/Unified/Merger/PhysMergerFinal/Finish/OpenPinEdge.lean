module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRoute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinChanges
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace OpenPin
open PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}


open DisjointCoreCreate.Bridge (Consecutive from_adjacent)

private theorem same_side {u v z : Point} {sc : Shortcut}
    (left : sc.height u.1 < u.2) (right : sc.height v.1 < v.2)
    (hit : z ∈ _root_.segment ℝ u v) : sc.height z.1 < z.2 := by
  obtain ⟨α,β,hα,hβ,sum,eq⟩ := hit
  rw [←eq]
  change sc.height (α*u.1+β*v.1) < α*u.2+β*v.2
  rw [show sc.height (α*u.1+β*v.1) = α*sc.height u.1 + β*sc.height v.1 by
    rw [show α = 1 - β by linarith]
    unfold Shortcut.height
    ring]
  rcases hα.eq_or_lt with h|h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left left.le hα)
      (mul_lt_mul_of_pos_left right (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left left h)
    (mul_le_mul_of_nonneg_left right.le hβ)

def Pair (x : Data) (d : Bool) (l : Line) :=
  Consecutive (x.lane (!d)) l.a l.b ∧ (l.a.shortcut = none ∨ l.a.shortcut ≠ l.b.shortcut)

structure Seed (x : Data) (d : Bool) (t : Params) (l : Line) (p : ℝ) : Prop where
  pair : Pair x d l
  after : p ≤ (l.b.eval t).1
  before : ∀ v ∈ x.lane (!d), p ≤ (v.eval t).1 → (l.b.eval t).1 ≤ (v.eval t).1

theorem stored (gr : Graph x root g) (mz : z ∈ spine x) :
    z.lo.stored x g ∧ z.hi.stored x g := by
  have mb := (spine_scan x).sub mz
  obtain ⟨d,md⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp mb).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp md
  obtain ⟨_,a,b,_⟩ := (gr.resident d).rows i hi
  exact ⟨a,b⟩

variable {l : Line} {y : SiteData}

theorem seed (gr : Graph x root g) (model : Cross.Model t A I x c)
    {e : EdgeEquality (A.side d).toFinset (A.side (!d)).toFinset (x.family t (!d))}
    (ma : l.a ∈ x.all) (mb : l.b ∈ x.all)
    (adj : Adjacent (upperVertices (A.side (!d)).toFinset) (l.a.eval t) (l.b.eval t))
    (hit : e.point ∈ _root_.segment ℝ (l.a.eval t) (l.b.eval t)) :
    Seed x d t l e.point.1 := by
  have side := model.cert.directions (!d)
  have chain := side.source.trans (model.pad.legal.side_canonical (!d))
  obtain ⟨r,s,pair,ea,eb⟩ := from_adjacent chain adj
  obtain rfl : r = l.a := Compare.eval_inj model.cert model.pad (inAll pair.mem.1) ma ea
  obtain rfl : s = l.b := Compare.eval_inj model.cert model.pad (inAll pair.mem.2) mb eb
  have col : e.point.1 ∈ Icc (l.a.eval t).1 (l.b.eval t).1 := by
    obtain ⟨r,s,hr,hs,one,eq⟩ := hit
    rw [←eq]
    change r * (l.a.eval t).1 + s * (l.b.eval t).1 ∈ _
    have le := adj.2.2.1.le
    constructor
    · calc
        _ = r * (l.a.eval t).1 + s * (l.a.eval t).1 := by rw [←add_mul,one,one_mul]
        _ ≤ _ := by gcongr
    · calc
        _ ≤ r * (l.b.eval t).1 + s * (l.b.eval t).1 := by gcongr
        _ = _ := by rw [←add_mul,one,one_mul]
  refine ⟨⟨pair,?_⟩,col.2,?_⟩
  · by_cases tagged : l.a.shortcut = none
    · exact .inl tagged
    right
    intro both
    obtain ⟨i,mi⟩ := Option.ne_none_iff_exists'.mp tagged
    have found := gr.shortcut _ ma _ mi
    rw [lane_side gr pair.mem.1] at found
    obtain ⟨k,mk,rfl⟩ := List.mem_map.mp found
    obtain ⟨sc,ev,lt⟩ := (side.owners _ pair.mem.1 _ mk).mp mi
    obtain ⟨sc',ev',gt⟩ := (side.owners _ pair.mem.2 _ mk).mp (both.symm.trans mi)
    obtain rfl := Option.some.inj (ev'.symm.trans ev)
    have closed : IsClosed (clippedRegion (upperClosure (A.side (!d)).toFinset) (x.family t (!d))) :=
      (isClosed_upperClosure _).inter (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
    have mem : e.point ∈ clippedRegion (upperClosure (A.side (!d)).toFinset) (x.family t (!d)) :=
      closed.closure_eq ▸ e.facing.1
    exact (same_side lt gt hit).not_ge ((mem_clippedRegion.mp mem).2 _
      (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mk,ev⟩)))
  intro v mv pos
  have upper := Selective.vertex model mv
  obtain ⟨pair⟩ := model.strip d
  obtain ⟨rev,eq⟩ := pair.strip.toGeometry.cross pair.strip.lo pair.strip.hi e (pair.range e)
  have ne : (v.eval t).1 ≠ e.point.1 := by rw [←eq];exact rev.no_vertex upper
  exact adj.2.2.2 _ upper (col.1.trans_lt (pos.lt_of_ne ne.symm))

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
