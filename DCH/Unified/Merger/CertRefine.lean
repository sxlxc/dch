module

public import DCH.Unified.Merger.CertRefine.Credit
public import DCH.Unified.Merger.CertRefine.Direct
public import DCH.Unified.Merger.CertRefine.Dispose
public import DCH.Unified.Merger.CertRefine.Edges
public import DCH.Unified.Merger.CertRefine.Tape
import Mathlib.Tactic

/-! Ten-field merger core. The concrete representation consists of the
directory, tagged source occurrences and the threaded upper chain. The indexed
constructor adds a pair of open source splitters in registers 16–47 and 48–79.
The point tape and shortcut routines take separate inputs. In particular the
shortcut pass requires the gap tape corresponding to the directional sweep. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical PerturbCmp Filter
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {d d' : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}

namespace PerturbBridge

/-- A pair of certified chains suffices to recover the public output, even
if their chosen tag for a shared coordinate changes during replacement. -/
theorem replace_of_edges {side : Bool} {p : Point} {L : List Point}
    (legal : I.Legal) (edit : LegalReplace I side p L)
    {xs ys : List TaggedPoint} {U : Finset Point}
    (old : I.points ⊆ U) (new : (I.replace side p L).points ⊆ U)
    (pool : ∀ z ∈ xs ++ ys, z ∈ activePool U)
    (checks : ∀ᶠ t in levels,
      Boundary (evaluated t I) (xs.map (TaggedPoint.eval t)) ∧
      Boundary (evaluated t (I.replace side p L)) (ys.map (TaggedPoint.eval t))) :
    let J := I.replace side p L
    decode xs = I.visible ∧ decode ys = J.visible ∧ delta xs ys = I.report J ∧
      credit J ∅ 0 + (delta xs ys).length ≤ credit I ∅ 0 + 1 + 7*L.length := by
  have a := of_edges legal old (xs:=xs) (fun x m => pool x (List.mem_append_left _ m))
    (checks.mono fun _ h => h.1)
  have b := of_edges edit.result new (xs:=ys) (fun x m => pool x (List.mem_append_right _ m))
    (checks.mono fun _ h => h.2)
  have same := report old new a b
  refine ⟨visible old a,visible new b,same,?_⟩
  have paid := replace_credit (old:=∅) (new:=∅) 0 legal edit (by
    intro _ _ _ _ m;exact (Finset.notMem_empty _ m).elim)
  dsimp only at paid ⊢
  rw [same,← hull_report legal edit]
  exact paid

end PerturbBridge

theorem ChainRep.congr_dir {xs : List Cell} {ps : List Point} {tag : Tag}
    (a : ChainRep d tag ps xs owned) (same : ∀ p ∈ ps, d'.base p = d.base p) :
    ChainRep d' tag ps xs owned := by
  refine ⟨a.points,?_,a.unique,a.size,a.links,a.rows,a.cover⟩
  intro c m
  exact (a.based c m).trans (same _ (a.points ▸ List.mem_map_of_mem m)).symm

theorem CoreRep.rep_congr_dir (h : CoreRep d root I loc owned)
    (same : ∀ p ∈ I.points, d'.base p = d.base p) : CoreRep d' root I loc owned := by
  obtain ⟨A,B,out,a,b,load,rest⟩ := h.graph
  refine ⟨⟨A,B,out,a,b,?_,rest⟩,fun p m => by rw [same p m];exact h.bases.1 p m,?_⟩
  · obtain ⟨l,r,eq,dis,x,y⟩ := load.parts
    exact ⟨l,r,eq,dis,x.congr_dir (fun p m => same p (Tie.side_in (d:=false) m)),
      y.congr_dir (fun p m => same p (Tie.side_in (d:=true) m))⟩
  intro x hx y hy eq
  exact h.bases.2 hx hy ((same x hx).symm.trans (eq.trans (same y hy)))

/-- The creation result with the ports and the combined work and potential
bound of the physical merger interface. -/
theorem create_runs (d : Directory) (I : Inputs) (s : Mem) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg 0) I.left aa)
    (right : Packet10 d frame (s.reg 1) I.right bb) :
    ∃ t a rows root loc work ads,
      createMergerCoreRoutine.Runs s t work
        (144 * (1 + I.left.length + I.right.length) + frame.keys.card) ∧
      t.heap = a ∪ rows ∪ frame ∧ a.Disjoint frame ∧ rows.Disjoint frame ∧
      a.Disjoint rows ∧ rows.keys = ads.toFinset ∧ ads.Nodup ∧ t.reg 9 = .ptr root ∧
      CoreRep d root I loc a ∧ ReportPacket10 d t.heap loc (t.reg 0) I.visible ads ∧
      SymbolicBridge.TaggedReportPacket10 d t.heap loc (t.reg 0)
        (SymbolicBridge.visibleReportSym (PerturbBridge.hull I)) ads ∧
      work + credit I ∅ 0 ≤ 144 * (1 + I.left.length + I.right.length) := by
  obtain ⟨t,a,rows,r,l,ads,run,ht,da,dr,sep,keys,nd,ptr,rep,pkt⟩ :=
    createMergerCoreRoutine_runs d I s frame aa bb legal heap dir left right
  refine ⟨t,a,rows,r,l,_,ads,run.mono le_rfl (by omega),ht,da,dr,sep,keys,nd,ptr,rep,pkt,?_,?_⟩
  · apply SymbolicBridge.visibleReportSym_packet
    rw [← PerturbBridge.decode,PerturbBridge.hull_visible legal]
    exact pkt
  have budget := credit_le I ∅ 0
  omega

/-- Report a linked subsequence selected by the symbolic update. No part of
the routine depends on the size of the old or new hull. -/
theorem emit_replace_runs {side : Bool} {p : Point} {L : List Point}
    (legal : I.Legal) (edit : LegalReplace I side p L) (s : Mem) (frame : Rows 10)
    (f : Fin 10) (xs : List Cell) (heap : s.heap = owned ∪ frame)
    (cur : s.reg 0 = head xs) (src : Copy.Source s.heap (.report f) xs)
    (based : Based d xs) (named : ∀ c ∈ xs, c.addr = loc.locate c.point)
    (order : xs.map Cell.point = PerturbBridge.delta (PerturbBridge.hull I)
      (PerturbBridge.hull (I.replace side p L))) :
    let report := I.report (I.replace side p L)
    ∃ t out ads, (buildReportPacketRoutine f).Runs s t (38 * report.length + 12)
        (s.size + 2 * report.length) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint out ∧ out.Disjoint frame ∧
      out.keys = ads.toFinset ∧ ads.Nodup ∧ ads.length = report.length ∧
      ReportPacket10 d t.heap loc (t.reg 0) report ads ∧ t.reg 9 = s.reg 9 := by
  rw [PerturbBridge.hull_report legal edit] at order
  dsimp only
  rw [← order,List.length_map]
  obtain ⟨t,out,ads,run,ht,a,b,k,n,len,pkt,keep⟩ :=
    buildReportPacketRoutine_runs s owned frame f heap cur src based named
  exact ⟨t,out,ads,run,ht,a,b,k,n,len,pkt,keep 9 (by decide)⟩

end DCH.Unified.Merger.CertRefine
