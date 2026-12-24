module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Shield
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Lane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open DCH.Merger.Physical.BridgeCode CutList
variable {q : Point} {view : SpliceView}

theorem arm_avoid (graph : Graph x root base) (pad : TieBookWrapper.Padded I A)
    (safe : TieBookWrapper.Padded J B) (cert : Certificate τ A x)
    (near : DisjointCoreFront.Neighbors x b a lo hi)
    (owner : o ∈ DisjointCoreFront.owners x) (active : Active lo a.pivot hi o dir)
    (tst : TestCase x b a lo hi τ A (side B b) view)
    (step : PosState.TicketStep A b p pkt B) (point : q ∈ B.equalities) :
    let u := (o.src dir).eval τ
    let v := (redirect lo a.pivot hi o dir).eval τ
    q.1 ∉ Ioo (min u.1 v.1) (max u.1 v.1) := by
  have good := arm_good graph pad.legal cert owner dir
  have s := inAll (on_lane graph pad cert owner dir).1
  have t := inAll (on_lane graph pad cert owner dir).2
  have pv : a.pivot ∈ x.lane b := tst.lane (by simp)
  have live : (o.src dir).eval τ ≠ view.old := by
    rw [tst.old]
    intro e
    exact active.1 (congrArg _ (List.inj_on_of_nodup_map (eval_simple pad cert) s (inAll pv) e))
  dsimp only
  rw [← arm_target graph pad cert near owner dir]
  by_cases same : (o.dst dir).side = b
  · rw [same] at good
    have other : side B (!b) = side A (!b) := by
      rw [side,ticket_other step (by cases b <;> decide)]
    have right := hull_of_side point (!b)
    rw [other] at right
    by_cases gone : (arm τ o dir).dst = view.old
    · have old : view.old ∈ upperVertices (side A b ∪ side A (!b) : Finset Point) := by
        obtain ⟨arc⟩ := good.survives
        exact gone ▸ arc.old_tip
      have dis : Disjoint (side B b) (side A (!b)) := by
        rw [←other]
        cases b
        · exact safe.apart
        exact safe.apart.symm
      have arc := good.edited tst.valid (ticket_shrink step b) dis old tst.left tst.right live
      rw [← tst.old]
      exact arc.unequal _ ⟨hull_of_side point b,right⟩
    have m := good.survives.some
    rw [← tst.old,Leg.target,ite_eq_right gone]
    exact good.retained (tst.valid.keeps_input (upperVertices_subset _ m.source) live)
      (tst.valid.keeps_input m.target gone) (ticket_shrink step b) (hull_of_side point b) right
  have eq : (o.dst dir).side = (!b) := by cases e : (o.dst dir).side <;> cases b <;> simp_all
  have ne : (arm τ o dir).dst ≠ a.pivot.eval τ := by
    rw [arm_dst]
    intro e
    have hit := List.inj_on_of_nodup_map (eval_simple pad cert) t (inAll pv) e
    exact same (by rw [hit,lane_side graph pv])
  rw [eq,Bool.not_not] at good
  obtain ⟨arc⟩ := good.survives
  have left := hull_of_side point (!b)
  rw [side,ticket_other step (by cases b <;> decide)] at left
  rw [Leg.target,ite_eq_right ne]
  exact arc.avoid (ticket_shrink step b) q ⟨left,hull_of_side point b⟩

theorem Effect.active_link (go : Effect w cells false h g)
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (nd : (y.all.map Loc.node).Nodup)
    (tag : Tagged h (y.lane d) (y.jump d)) (nil : ∀ i dir, y.jump d i dir = none)
    {links} (new_tag : Tagged g (y.lane d) links) {i k}
    (m : i < (y.lane d).length) (n : k < (y.lane d).length) (hit : links i dir = some k) :
    ∃ o ∈ damageOwners x lo a.pivot hi, Active lo a.pivot hi o dir ∧
      (y.lane d)[i] = o.src dir ∧ (y.lane d)[k] = redirect lo a.pivot hi o dir ∧
      (o.dst dir).side = d := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,pad,cert,_⟩ := lay.logical.geometry.exists
  obtain ⟨r,lk,blank⟩ := free_node tag nil (List.getElem_mem m)
  obtain ⟨q,out,act⟩ := go.read _ _ lk
  have out' := new_tag.nodeRow i (by simpa [SymChain.length,MergerReplace.Search.model] using m)
  rw [at_node m] at out'
  obtain rfl := Option.some.inj (out.symm.trans out')
  have key : linkWord (MergerReplace.Search.atAddr ((y.lane d).map Loc.node)) (links i dir) =
      .ptr (y.lane d)[k].node := by rw [hit,linkWord,at_node n]
  rcases act (bypassField dir) with ⟨z,hit',val⟩|⟨_,keep⟩
  · obtain ⟨o,own,t,ok,src,f,rfl⟩ := rec_.writes.mp hit'
    have same : dir = t := by cases dir <;> cases t <;> first | rfl | contradiction
    subst t
    obtain ⟨left,right⟩ := endpoints live.graph pad cert model (owners_mem own) ok
    obtain ⟨s,e⟩ := lane_match nd model edit left (List.getElem_mem m) src
    have dest : (redirect lo a.pivot hi o dir).node = (y.lane d)[k].node := by
      apply Word.ptr.inj
      cases dir <;> exact val.symm.trans key
    exact ⟨_,own,ok,s.symm,(lane_match nd model edit right (List.getElem_mem n) dest).1.symm,e⟩
  have bad : Word.nil = .ptr (y.lane d)[k].node := by
    cases dir <;> exact (keep.trans (blank _)).symm.trans key
  contradiction

end DCH.Unified.Merger.PhysMergerFinal.Cost
