module
public import DCH.Unified.Merger.TwoPhaseEngine.Stage2Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open CertRefine SymbolicApply Direct

/-- Local lane fields read by the physical scan. The neighboring
pointers are needed in addition to the tagged search nodes. -/
structure PinnedLane (x : Data) (h : Heap) (side : Bool) : Prop where
  links : ∀ pre v post, x.lane side = pre ++ v::post →
    ∃ r, h.lookup v.addr = some r ∧ r 1 = first post ∧ r 2 = .ptr v.cache ∧
      r 3 = last pre ∧ SpineFront.LaneMark (x.lane side) v (r 7)
  caches : ∀ v ∈ x.lane side, TaggedPointRow h v.cache v.point
  pins : SpineFront.SurvivingCutPins x h
  owner : ∀ v ∈ x.lane side, ∀ i ∈ v.shortcut, ∃ k ∈ x.cuts side, k.addr = i

theorem Stage2Input.pinned_lane (e : Stage2Input τ scan) (d : Bool)
    (rows : ∀ pre v post, scan.data.lane d = pre ++ v::post →
      ∃ row, e.frame.lookup v.addr = some row ∧ row 1 = first post ∧
        row 2 = .ptr v.cache ∧ row 3 = last pre)
    (cache : ∀ v ∈ scan.data.lane d, TaggedPointRow e.frame v.cache v.point)
    (own : ∀ v ∈ scan.data.lane d, ∀ i ∈ v.shortcut, ∃ k ∈ scan.data.cuts d, k.addr = i) :
    PinnedLane scan.data e.state.heap d := by
  have sub := ColumnRay.included e.split.eq e.split.sep
  refine ⟨?_,?_,e.pin_read,own⟩
  · intro pre v post eq
    obtain ⟨row,read,n,c,p⟩ := rows pre v post eq
    obtain ⟨_,_,⟨_,lk,_,o⟩,_⟩ := (e.lanes d).2.2 v (by simp [eq])
    obtain rfl := Option.some.inj (lk.symm.trans read)
    exact ⟨_,sub _ _ read,n,c,p,o⟩
  intro v m
  obtain ⟨_,lk,fields⟩ := cache v m
  exact ⟨_,sub _ _ lk,fields⟩

namespace PinnedLane
variable {x : Data} {h : Heap} {v : Loc} {side : Bool}

theorem payload (lane : PinnedLane x h side) (mem : v ∈ x.lane side)
    {row : TieBookWrapper.Row} (cache : row 2 = .ptr v.cache)
    (own : row 7 = DCH.Unified.JoinDelete.optPtr v.shortcut) (back : Bool) :
    let u := sample x side back v
    RayBit.Payload h back row u.cache ∧ TaggedPointRow h u.cache u.point := by
  unfold sample
  split
  next m =>
    obtain ⟨mc,eq⟩ := m.choose_spec
    obtain ⟨⟨l,r⟩,_,_,_,_,_,lk,hl,hr,_⟩ := lane.pins _ _ mc
    rw [eq] at own
    change row 7 = .ptr m.choose.addr at own
    cases back
    · exact ⟨.shortcut own lk hr,_,r,rfl,rfl,rfl⟩
    exact ⟨.shortcut own lk hl,_,l,rfl,rfl,rfl⟩
  next m =>
    cases eq : v.shortcut with
    | none => rw [eq] at own;exact ⟨.vertex own cache,lane.caches v mem⟩
    | some i =>
      obtain ⟨c,hc,rfl⟩ := lane.owner v mem i eq
      exact (m ⟨c,hc,eq⟩).elim

def Explicit (x : Data) (h : Heap) (side : Bool) :=
  ∀ v ∈ x.lane side, ¬scalarTag h v.addr

theorem Explicit.exact {r : TieBookWrapper.Row} (a : Explicit x h side) (mv : v ∈ x.lane side)
    (rd : h.lookup v.addr = some r) (own : SpineFront.LaneMark (x.lane side) v (r 7)) :
    r 7 = DCH.Unified.JoinDelete.optPtr v.shortcut :=
  own.resolve_right (fun m => a _ mv ⟨_,rd,m.1⟩)

/-- For cursor accounting a masked locator supplies its own cache. Geometric
scans of the clipped chain skip all such locators. -/
def sampled (x : Data) (h : Heap) (side back : Bool) (v : Loc) : Loc :=
  if scalarTag h v.addr then v else sample x side back v

def samplesAt (x : Data) (h : Heap) (side back : Bool) (vs : List Loc) :=
  vs.map fun v => (sampled x h side back v).point

theorem Explicit.samples {vs : List Loc} (a : Explicit x h side)
    (sub : vs ⊆ x.lane side) (back : Bool) :
    samplesAt x h side back vs = points x side back vs := by
  apply List.map_congr_left
  intro v mv
  simp [sampled,a _ (sub mv)]

theorem view_payload (lane : PinnedLane x h side) (mem : v ∈ x.lane side)
    {row : TieBookWrapper.Row} (rd : h.lookup v.addr = some row) (cache : row 2 = .ptr v.cache)
    (own : SpineFront.LaneMark (x.lane side) v (row 7)) (back : Bool) :
    let u := sampled x h side back v
    RayBit.Payload h back row u.cache ∧ TaggedPointRow h u.cache u.point := by
  unfold sampled
  split
  next m =>
    obtain ⟨_,lk,tag⟩ := m
    cases Option.some.inj (lk.symm.trans rd)
    exact ⟨.masked tag cache,lane.caches _ mem⟩
  next m => exact lane.payload mem cache (own.resolve_right (fun k => m ⟨_,rd,k.1⟩)) back

end PinnedLane

end DCH.Unified.Merger.TwoPhaseEngine
