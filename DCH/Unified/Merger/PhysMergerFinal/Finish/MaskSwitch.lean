module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskLimit
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Start
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOldInput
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
namespace Exposure
open DisjointCoreCreate.Relabel (Links loc)
open SpineFront
variable {x : Data} {i : ℕ} {d : Bool} {v : Loc} {links : Links}

open SpineCore.Init Overlay Historical Set DisjointCoreCreate.Bridge
variable {A : Inputs} {t : Params} {c : Columns} {z : SiteData}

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


theorem high (graph : Graph x root h) (m : Cross.Model t A I x c) (mz : z ∈ spine x)
    (kind : z.hi.kind = .equality) :
    z.hi.vertex ∈ x.lane z.polarity ∧ ¬Sheltered (x.lane z.polarity) z.hi.vertex := by
  have all : z.hi.vertex ∈ x.all := by
    obtain ⟨d,mem⟩ : ∃ d, z ∈ x.archive d :=
      (List.mem_append.mp ((spine_scan x).sub mz)).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
    have row := (graph.resident d).rows i hi
    simp only [e] at row
    exact row.2.2.1.1
  have ma := (Selective.high m mz all).1
  refine ⟨ma,?_⟩
  obtain ⟨a,ha,_⟩ := m.endpoint mz rfl true
  cases a with
  | selected => exact Kind.noConfusion (kind.symm.trans ha.1)
  | equality e =>
    have va : z.hi.vertex.eval t = e.l := ha.2.1
    let dir := m.cert.directions z.polarity
    have order : (x.lane z.polarity).map (Loc.eval t) = UpperChain (Cross.Stu A z.polarity) := by
      rw [dir.source]
      exact m.pad.legal.side_canonical _
    rintro ⟨pre,p,q,tail,eq,_,covered,_,_,same⟩
    have pair : Consecutive (x.lane z.polarity) z.hi.vertex q :=
      ⟨pre ++ [p],tail,by simpa using eq⟩
    have adj := pair.eval order
    rw [va] at adj
    have next : q.eval t = e.r := upperVertex_x_injective adj.2.1 e.edge.2.1
      (le_antisymm (adj.2.2.2 _ e.edge.2.1 e.edge.2.2.1) (e.edge.2.2.2 _ adj.2.1 adj.2.2.1))
    obtain ⟨i,own⟩ := Option.ne_none_iff_exists'.mp covered
    have f := graph.shortcut _ all i own
    rw [lane_side graph ma] at f
    obtain ⟨k,mk,rfl⟩ := List.mem_map.mp f
    obtain ⟨sc,ev,lt⟩ := (dir.owners _ ma _ mk).mp own
    obtain ⟨sc',ev',gt⟩ := (dir.owners _ pair.mem.2 _ mk).mp (same.trans own)
    obtain rfl := Option.some.inj (ev'.symm.trans ev)
    change sc'.height (q.eval t).1 < (q.eval t).2 at gt
    change sc'.height (z.hi.vertex.eval t).1 < (z.hi.vertex.eval t).2 at lt
    rw [next] at gt
    rw [va] at lt
    let strip := (m.strip z.polarity).some.strip
    have other := (front_unchanged strip.front e.inner).mp e.facing
    have low := (isClosed_upperClosure _).closure_eq ▸ other.1
    have mem := (clipped_classification strip.back low).1.mpr e.inner
    exact (same_side lt gt e.along).not_ge ((mem_clippedRegion.mp mem).2 _
      (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mk,ev⟩)))

end Exposure

end DCH.Unified.Merger.PhysMergerFinal.Finish
