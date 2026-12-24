module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossSides
import Mathlib.Tactic

/-! The recorded neighboring lines give the same symbolic owner test as the original construction. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

open DisjointCoreCreate.Relabel DCH.Merger PerturbCmp Filter DisjointCoreFront
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
namespace ArchiveNames
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

variable {τ : Params} {A B I J : Inputs} {left right : Line} {v : Loc} {w : Data}

open DisjointCoreCreate.Bridge (Projection OwnerAt mixed_mem west east rising Proper)
open Overlay

theorem simple (pad : TieBookWrapper.Padded I J)
    (lane : ∀ d, (x.lane d).map (Loc.eval τ) = J.side d) :
    (x.all.map (Loc.eval τ)).Nodup := by
  have nd (d : Bool) : (J.side d).Nodup := by
    rw [pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [Data.all,List.map_append,lane,lane]
  refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
  intro p hp q hq e
  subst q
  exact Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)

theorem Supports.partner (a : Supports x z o left right)
    (own : z.owner = some o) (pr : Projection x I J τ)
    (mem : o.left ∈ x.all ∧ o.right ∈ x.all)
    (active : Codec.OnHull o τ J) : OwnerAt x z o := by
  obtain ⟨⟨opp,ev⟩,adj⟩ := active
  have cover := ((initialBridges_correct J pr.ok.legal _ _).mp adj).1
  rw [←pr.edges] at adj
  obtain ⟨⟨p,q⟩,m,eq⟩ := List.mem_map.mp adj
  obtain ⟨pl,qr,_⟩ := mixed_mem m
  have nd := simple pr.ok pr.lane
  have ep : p = o.left := List.inj_on_of_nodup_map nd (pr.links pl) mem.1 (Prod.mk.inj eq).1
  have eq' : q = o.right := List.inj_on_of_nodup_map nd (pr.links qr) mem.2 (Prod.mk.inj eq).2
  subst p q
  have pair : (J.side o.left.side).toFinset ∪ (J.side o.right.side).toFinset = J.points := by
    rw [opp];cases o.left.side <;> simp [Inputs.side,Inputs.points,Finset.union_comm]
  rw [←pair] at cover
  obtain ⟨_,_,lo,_,hi,_⟩ := ev.sources cover (pr.member mem.1) (pr.member mem.2)
  rw [opp] at ev
  have src := inAll (x:=x) a.pairs.left.mem.1
  have dst := inAll (x:=x) a.pairs.right.mem.2
  refine ⟨own,a.side.symm,a.empty,left,right,a.lo,a.hi,a.low,a.high,a.west,a.east,a.lb,a.ra,
    m,a.pairs.left,by rw [opp];exact a.pairs.right,
    (pr.le mem.1 src).mpr lo,(pr.le dst mem.2).mpr hi,?_⟩
  have proper : Proper (J.side o.left.side).toFinset (J.side (!o.left.side)).toFinset
      (o.left.eval τ) (o.right.eval τ) (o.leftSrc.eval τ) (o.rightSrc.eval τ) := by
    obtain ⟨u,v,n⟩ := pr.nested
    cases e : o.left.side
    · rw [e] at ev;exact DisjointCoreCreate.Bridge.west n ev
    rw [e] at ev;exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨u,v,e,l,r,xa,xb,ya,yb,ord,_⟩ := proper
  have l' := a.pairs.left.eval (pr.chain _)
  have r' := a.pairs.right.eval (pr.chain _)
  have eq₁ := (Prod.mk.inj (Codec.same_edge l l' (.inl rfl))).2
  have eq₂ := (Prod.mk.inj (Codec.same_edge r r' (.inr rfl))).1
  subst u v
  exact (MergerInit.rises_iff pr.test
    (a:=(o.leftSrc.point,right.b.point)) (b:=(left.a.point,o.rightSrc.point))
    ⟨pr.pool _ src,pr.pool _ (inAll a.pairs.left.mem.2)⟩
    ⟨pr.pool _ (inAll a.pairs.right.mem.1),pr.pool _ dst⟩).mpr (rising l r xa xb ya yb ord)

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
