module

public import DCH.Merger.EventStreams
import Mathlib.Tactic

/-! Each actual directed equality occurs exactly once in the emitted streams.
The two sides at the same singleton remain distinct events. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set EventLinks
open scoped Classical

private theorem strict_order (A B : List Edge) (oa : A.Pairwise Edge.Before) (ob : B.Pairwise Edge.Before)
    (proper : ∀ a∈A, ∀ b∈B, ∀ c, intersect a b=some c → c.lo<a.r.1 ∧ c.lo<b.r.1) :
    ((sweep A B).filterMap contactRecord).Pairwise (fun x y => x.c.lo<y.c.lo) := by
  match A,B with
  | [],_ => simp [sweep]
  | _::_,[] => simp [sweep]
  | a::A,b::B =>
    obtain ⟨fa,sa⟩ := List.pairwise_cons.mp oa
    obtain ⟨fb,sb⟩ := List.pairwise_cons.mp ob
    rw [sweep]
    by_cases step : a.r.1 ≤ b.r.1
    · rw [ite_eq_left step]
      have rest := strict_order A (b::B) sa ob (fun a ha => proper a (.tail _ ha))
      cases ic : intersect a b with
      | none => simpa [contactRecord,ic] using rest
      | some c =>
        simp only [List.filterMap_cons,contactRecord,ic,Option.map_some,List.pairwise_cons]
        refine ⟨?_,rest⟩
        intro m hm
        obtain ⟨p,hp,hm⟩ := List.mem_filterMap.mp hm
        obtain ⟨d,id,rfl⟩ := Option.map_eq_some_iff.mp hm
        have hd := intersect_bounds id
        have h := (proper a List.mem_cons_self b List.mem_cons_self c ic).1
        rcases fa p.1 (sweep_sources hp).1 with lt | eq
        · exact h.trans_le (lt.le.trans hd.2.2.1)
        · exact h.trans_le ((congrArg Prod.fst eq).le.trans hd.2.2.1)
    · rw [ite_eq_right step]
      have rest := strict_order (a::A) B oa sb (fun a ha b hb => proper a ha b (.tail _ hb))
      cases ic : intersect a b with
      | none => simpa [contactRecord,ic] using rest
      | some c =>
        simp only [List.filterMap_cons,contactRecord,ic,Option.map_some,List.pairwise_cons]
        refine ⟨?_,rest⟩
        intro m hm
        obtain ⟨p,hp,hm⟩ := List.mem_filterMap.mp hm
        obtain ⟨d,id,rfl⟩ := Option.map_eq_some_iff.mp hm
        have hd := intersect_bounds id
        have h := (proper a List.mem_cons_self b List.mem_cons_self c ic).2
        rcases fb p.2 (sweep_sources hp).2 with lt | eq
        · exact h.trans_le (lt.le.trans hd.2.2.2.1)
        · exact h.trans_le ((congrArg Prod.fst eq).le.trans hd.2.2.2.1)
termination_by A.length+B.length
decreasing_by all_goals simp

theorem finite_strict {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    (finiteEvents (UpperChain S) (UpperChain T)).Pairwise (fun z w => z.point.1<w.point.1) := by
  apply List.pairwise_map.mpr
  apply strict_order _ _ (edges_ordered (upperChain_increasing S)).2 (edges_ordered (upperChain_increasing T)).2
  intro a ha b hb c hit
  let q : Point := (c.lo,edgeHeight c.edge.l c.edge.r c.lo)
  obtain ⟨al,bl⟩ := (intersect_spec a b q).mp ⟨c,hit,⟨le_rfl,(intersect_bounds hit).2.1⟩,rfl⟩
  have fa := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,ha,al⟩)
  have fb := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,hb,bl⟩)
  have rev : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
  exact ⟨(proper_edge gp dis ha al fb).2.2,(proper_edge rev dis.symm hb bl fa).2.2⟩

theorem opposite_ne {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {a b : Bool} {v w : Tagged} (left : sideHit (UpperChain S) (UpperChain T) a=some v)
    (right : sideHit (UpperChain T) (UpperChain S) b=some w) : v ≠ w := by
  rintro rfl
  obtain ⟨u,ut,_,_,ue⟩ := (sideHit_spec.mp left).2
  obtain ⟨v,vt,_,_,ve⟩ := (sideHit_spec.mp right).2
  have um := upperVertices_subset _ ((endpoint_spec ..).mp ut).1
  have vm := upperVertices_subset _ ((endpoint_spec ..).mp vt).1
  have x : u.1=v.1 := (Prod.mk.inj (ue.symm.trans ve)).1
  have eq := gp.columns (Finset.mem_union_right S um) (Finset.mem_union_left T vm) x
  exact Finset.disjoint_left.mp dis vm (eq ▸ um)

theorem different_dir {A B : List Point} {v w : Tagged} (a : sideHit A B true=some v) (b : sideHit A B false=some w) : v ≠ w := by
  rintro rfl
  have left : v.tag=.leftRay := (sideHit_spec.mp a).1
  have right : v.tag=.rightRay := (sideHit_spec.mp b).1
  exact EventTag.noConfusion (left.symm.trans right)

theorem side_nodup {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    (sideEvents (UpperChain S) (UpperChain T)).Nodup := by
  let A := UpperChain S
  let B := UpperChain T
  have apart {a b : Bool} {v w : Tagged} (l : sideHit A B a=some v) (r : sideHit B A b=some w) : v≠w := opposite_ne gp dis l r
  change (sideEvents A B).Nodup
  cases a : sideHit A B true <;> cases b : sideHit A B false <;> cases c : sideHit B A true <;> cases d : sideHit B A false <;>
    simp [sideEvents,a,b,c,d] <;> grind [different_dir]

theorem events_nodup {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    (sortedEvents (UpperChain S) (UpperChain T)).1.Nodup := by
  apply (addSides_spec _ _).1.nodup_iff.mpr
  refine List.nodup_append.mpr ⟨side_nodup gp dis,(finite_strict gp dis).imp (fun h e => h.ne (congrArg (fun z : Tagged => z.point.1) e)),?_⟩
  intro a ha b hb eq
  obtain rfl := eq
  obtain ⟨d,side,_⟩ := sideEvents_spec.mp ha
  have finite := (finiteEvents_spec gp dis).mp hb
  cases d <;> simp_all

theorem direction_nodup {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (d : Bool) :
    (EventLinks.direction (UpperChain S) (UpperChain T) d).Nodup := by
  have h := (events_nodup gp dis).filter (fun z => mirrored z.tag == d)
  cases d <;> simpa [EventLinks.direction] using h

end DCH.Merger.Overlay
