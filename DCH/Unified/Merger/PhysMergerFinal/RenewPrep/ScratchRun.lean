module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Assemble

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Mem Split)
open SymbolicCreate MergerBands DisjointCore

def vertexOut : Fin ScratchWidth := Fin.castAdd 32 (Fin.castAdd 16 0)
def markerOut : Fin ScratchWidth := Fin.castAdd 32 (Banks.right 16 16 0)
def guardOut : Fin ScratchWidth := Banks.right 32 32 (Fin.castAdd 16 1)
def gapOut : Fin ScratchWidth := Banks.right 32 32 (Banks.right 16 16 1)

theorem scratchRoutine_runs {high : Bool} {kept : List Cut} {v m g b : Mem} {base : Heap} {w : Renew.Window} {vs : List Loc}
    (incBase : HeapSub base v.heap) (a : ScratchInput high v m g b base w vs kept) :
    ∃ t, (scratchRoutine high).Runs (scratchStore v.reg m.reg g.reg b.reg v.heap) t
      (scratchCost w) (v.size+w.size) ∧
      Scratch w base v.heap t.heap (t.reg vertexOut) (t.reg markerOut) (t.reg guardOut) (t.reg gapOut) := by
  obtain ⟨u,av,vRun,pv,vt⟩ := scanForward_runs (j:=2) (laneReader base) incBase
    (a.vertices.symm ▸ a.lane.chain) rfl
  obtain ⟨mp,mc,mt⟩ := a.markers
  obtain ⟨x,am,mRun,pm,ms⟩ := scanForward_runs (j:=2) (s:=⟨m.reg,u.heap⟩) (markerReader high base)
    (subTrans incBase (Split.baseSub pv)) mc rfl
  obtain ⟨gp,gc,gt,_⟩ := a.guards
  obtain ⟨y,ag,gRun,pg,gs⟩ := scan_runs (j:=3) (s:=⟨g.reg,x.heap⟩) (guardReader base)
    (subTrans incBase (subTrans (Split.baseSub pv) (Split.baseSub pm))) gc rfl
  have inc : HeapSub base y.heap := subTrans incBase
    (subTrans (Split.baseSub pv) (subTrans (Split.baseSub pm) (Split.baseSub pg)))
  obtain ⟨z,ab,ids,bRun,hb,db,kb,nb,lb,path,bc,_⟩ :=
    Gaps.routine_runs (s:=⟨b.reg,y.heap⟩) inc a.gaps
  have vertices : Points base (pointWords vs) w.vertices := a.points.symm ▸ a.lane.points
  have out := assemble incBase pv pm pg ⟨hb,db⟩ vt ms gs vertices mt gt bc ⟨ids,kb,nb,lb,path⟩ path
  have left := Banks.runs 8 vRun mRun
  have right := Banks.runs 8 gRun bRun
  have full := Banks.runs (Banks.right 16 16 8) left right
  have nv : (pointWords vs).length = w.vertices.length := vertices.length_eq
  have nm : mp.length = w.markers.length := mt.length_eq
  have ng : gp.length = w.guards.length := by simpa using gt.length_eq
  have uv := vRun.output_size
  have xm := mRun.output_size
  have yg := gRun.output_size
  refine ⟨_,full.mono (by unfold scratchCost;omega) ?_,?_⟩
  · change max (max (v.size+(pointWords vs).length) (u.size+mp.length))
      (max (x.size+gp.length) (y.size+w.gaps.length)) ≤ v.size+w.size
    change x.size ≤ u.size+mp.length at xm
    change y.size ≤ x.size+gp.length at yg
    unfold Renew.Window.size
    omega
  change Scratch w base v.heap z.heap _ _ _ _
  simpa only [vertexOut,markerOut,guardOut,gapOut,Banks.left_reg,Banks.right_reg] using out

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
