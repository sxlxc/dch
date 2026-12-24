module
public import DCH.Unified.Merger.DisjointCoreCreate.HitEvidence
public import DCH.Unified.Merger.DisjointCore.HitBuffer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge Overlay
namespace Capacity
variable {x : Data} {I J : Inputs} {b : Bool} {t : Params} {v w : Loc}

def picked (ss : List SiteData) (v : Loc) (hi : Bool) :=
  ss.filter fun z => decide ((z.endAt hi).hits (fun a _ => a = v))

theorem count (ss : List SiteData) (v : Loc) : (Hits.log ss v).length =
    (picked ss v true).length + (picked ss v false).length := by
  induction ss with
  | nil => rfl
  | cons z ss ih =>
    rw [show z::ss = [z]++ss from rfl,Hits.append,List.length_append,ih]
    simp only [picked,List.filter_append,List.length_append]
    simp only [Hits.log,hitList,List.flatMap_singleton,List.filterMap_cons,List.filterMap_nil,
      List.filter_cons,SiteData.endAt,Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq]
    split_ifs <;> simp <;> omega

theorem simple {r h} (graph : Graph x r h) (b : Bool) : (x.archive b).Nodup := by
  have pw := (List.nodup_flatMap.mp
    (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1).2
  have nd : x.both.Nodup := by
    apply List.Pairwise.imp _ pw
    intro a c k e
    subst c
    exact k (a:=a.addr) (by simp [SiteData.ids]) (by simp [SiteData.ids])
  cases b
  · exact (List.nodup_append.mp nd).1
  exact (List.nodup_append.mp nd).2.1

theorem second_height {a c u y : Point} (lt : u.1 < y.1)
    (nz : (homMeet a c u y).2.2 ≠ 0) :
    let h := homMeet a c u y
    h.2.1 / h.2.2 = edgeHeight u y (h.1 / h.2.2) := by
  dsimp only [edgeHeight,edgeSlope]
  field_simp [(sub_pos.mpr lt).ne']
  simp only [homMeet,homCross,homLine]
  ring

theorem hit_height {hi : Bool} {e : BoundRec}
    {c : PointCertificate (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))}
    (pr : Projection x I J t) (pair : Consecutive (x.lane (!b)) v w)
    (matching : e.matches t hi (.selected c)) (route : ∀ l ∈ e.line, Routed x b l)
    (hit : e.hits (fun a _ => a = v)) :
    let p := if hi then c.left else c.right
    p.2 = edgeHeight (v.eval t) (w.eval t) p.1 := by
  obtain ⟨_,_,l,lk,_,_,a,one,on_⟩ := matching
  obtain ⟨_,g,m,u,k,y,two,rfl⟩ := hit
  obtain rfl := Option.some.inj (lk.symm.trans m)
  obtain rfl := Option.some.inj (one.symm.trans k)
  obtain ⟨q,hq,_,adj⟩ := route _ lk
  obtain rfl := Option.some.inj (hq.symm.trans one)
  have left := (adj y two).eval (pr.chain _)
  have right := pair.eval (pr.chain _)
  have eq := upperVertex_x_injective left.2.1 right.2.1 (le_antisymm
    (left.2.2.2 _ right.2.1 right.2.2.1) (right.2.2.2 _ left.2.1 left.2.2.1))
  change l.hitB = some y at two
  rw [two] at on_
  dsimp only
  rw [← eq,← on_.2]
  exact second_height left.2.2.1 on_.1

end Capacity

end DCH.Unified.Merger.DisjointCoreCreate
