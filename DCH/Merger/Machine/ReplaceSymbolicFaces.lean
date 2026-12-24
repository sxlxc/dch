module

public import DCH.Merger.Machine.ReplaceSymbolicBatch
import Mathlib.Tactic

/-! The two outer neighbors of an equality are determined by the installed edge. Compare them with the recorded search input using coverage in both directions. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native
private theorem agree {S T : Finset Point} {l r u v x y : Point}
    (one : BridgeEvent S T l r u v) (two : BridgeEvent S T l r x y)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T) :
    u=x ∧ v=y := by
  obtain ⟨hu,hv,lu,uv,vr,uo,vo⟩ := one.sources edge ls rt
  obtain ⟨hx,hy,lx,xy,yr,xo,yo⟩ := two.sources edge ls rt
  have ux := (two.covers edge ls rt (p:=u) ⟨lu,uv.le.trans vr⟩).1 hu uo
  have xu := (one.covers edge ls rt (p:=x) ⟨lx,xy.le.trans yr⟩).1 hx xo
  have vy := (two.covers edge ls rt (p:=v) ⟨lu.trans uv.le,vr⟩).2 hv vo
  have yv := (one.covers edge ls rt (p:=y) ⟨lx.trans xy.le,yr⟩).2 hy yo
  exact ⟨upperVertex_x_injective hu hx (le_antisymm ux.2 xu.2),
    upperVertex_x_injective hv hy (le_antisymm yv.1 vy.1)⟩

private theorem tips {S T : Finset Point} {x y : Point} {j : Bypasses}
    (origin : Origin e S T x y j) :
    (e.A.node (e.A.length-1)).point=x ∧ (e.B.node 0).point=y := by
  obtain ⟨plan,rfl⟩ := origin.plan
  exact ⟨origin.leftTip,origin.rightTip⟩

private theorem position {g : Bool} {x y : Cell} (all_ : Complete Y W)
    (hx : x∈W.xs g) (hy : y∈W.xs g) (eq : x.point=y.point) : x=y := by
  have nd : ((W.xs g).map Cell.point).Nodup := by
    rw [all_]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  exact List.inj_on_of_nodup_map nd hx hy eq

theorem same {g : Bool} {x y l r : Cell} (all_ : Complete Y W) (dis : exclusive Y)
    (supplied : Supplied Y W e a) (run : Launched Y W.bank e)
    (mx : x∈W.xs g) (my : y∈W.xs (!g)) (left : l.point=e.finish.1) (right : r.point=e.finish.2)
    (out : Data.Valid (Y.side g).toFinset (Y.side (!g)).toFinset e.finish.1 true ⟨x,y,r⟩)
    (inc : Data.Valid (Y.side (!g)).toFinset (Y.side g).toFinset e.finish.2 false ⟨y,x,l⟩) :
    a=⟨g,x.addr,y.addr⟩ := by
  have ls : e.finish.1∈(Y.side g).toFinset := left ▸ inc.contact
  have rt : e.finish.2∈(Y.side (!g)).toFinset := right ▸ out.contact
  have edge : Adjacent (upperVertices ((Y.side g).toFinset∪(Y.side (!g)).toFinset : Finset Point))
      e.finish.1 r.point := out.adjacent
  have event : BridgeEvent (Y.side g).toFinset (Y.side (!g)).toFinset
      e.finish.1 r.point x.point y.point := out.event
  rw [right] at edge event
  obtain ⟨rev,u,v,origin,ev,le_,_⟩ := run
  have eq := Bordered.owner dis (List.mem_toFinset.mp le_) (List.mem_toFinset.mp ls)
  subst rev
  obtain ⟨ux,vy⟩ := agree ev event edge ls rt
  obtain ⟨aa,bb⟩ := tips origin
  rcases a with ⟨i,m,n⟩
  obtain ⟨z,mz,w,mw,rfl,rfl,how⟩ := supplied.pair
  obtain ⟨az,bw⟩ := tips how
  have zx := az.symm.trans (aa.trans ux)
  have wy := bw.symm.trans (bb.trans vy)
  have owned : z.point∈(Y.side i).toFinset := by
    apply upperVertices_subset _ (mem_upperChain.mp _)
    rw [←all_ i]
    exact List.mem_map_of_mem mz
  have other : x.point∈(Y.side g).toFinset :=
    upperVertices_subset _ (event.sources edge ls rt).1
  rw [zx] at owned
  have id := Bordered.owner dis (List.mem_toFinset.mp owned) (List.mem_toFinset.mp other)
  subst i
  rw [position all_ mz mx zx,position all_ mw my wy]

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
