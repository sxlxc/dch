module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanDelete
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b : State} {e f : EdgeEquality S T H} {hi : i < j.state.rows.size}

def advanceChild (s : State) := s.put (port 0) (saved s (arg 8))
def reload (t b : State) : State := ⟨t.reg,b.heap⟩

structure Deleted (s a b u : State) (l r p d : ColumnRay.Shot) (τ : Params)
    (sl sr : Slice (SiteInput S)) : Prop where
  installed : PairFrame u.heap p d
  both : ∃ t k m, Walked (aimCut s a b true) t l p τ sl k ∧
    Walked (aimCut (advanceChild t) a b false) u r d τ sr m

theorem deleteBoth_runs (fork : Fork s t j w g n i l r)
    (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) (cuts : Cuts l r a b τ j i hi e f) :
    ∃ u k p d, deleteBoth.Runs (scanned t a b) (held u a b) k b.size ∧
      SweepAudit deleteBoth (scanned t a b) (held u a b) k b.size ∧
      Deleted (stashHead (reload t b)) a b u l r p d τ
        (trimSlice .high e.point.1 (j.state.rows.left (i+1) hi)).1
        (trimSlice .low f.point.1 (j.state.rows.right (i+1) hi)).1 ∧
      k + archiveReserve [p.site,d.site] ≤ archiveReserve [l.site,r.site] := by
  have pre : PairFrame (reload t b).heap l r := hp.symm ▸ fork.installed layout
  obtain ⟨_,_,_,br,_⟩ := fork
  have cp0 := rCopy_runs (held (reload t b) a b) (primary (port 0)) (primary (slot (arg 5)))
  have org : (held (reload t b) a b).reg (primary (port 0)) = (reload t b).reg (port 0) :=
    (Banks.left_reg ((reload t b).extend a.reg).reg b.reg b.heap _).trans (Banks.left_reg ..)
  rw [org,held.put] at cp0
  have pos : (stashHead (reload t b)).reg (port 0) = .ptr l.site.addr := by
    simp only [stashHead,Store.put,Function.update_of_ne (apart (arg 5) 0).symm]
    exact br.head
  obtain ⟨v,c,p,one,left,pair⟩ := deleteSide_runs (s:=stashHead (reload t b)) (a:=a) (b:=b)
    (back:=true) pre cuts.1 pos
  have next : saved v (arg 8) = .ptr r.site.addr := by
    obtain ⟨_,_,walk⟩ := left.trimmed
    have link := br.link
    rw [field,br.left.site] at link
    rw [walk.bank]
    simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,Store.put,
      Function.update_of_ne,Function.update_self]
    exact link
  obtain ⟨u,m,d,two,right,out⟩ := deleteSide_runs (s:=advanceChild v) (a:=a) (b:=b)
    (back:=false) pair.swap cuts.2 (by simp [advanceChild,Store.put,next])
  have cp := rCopy_runs (held v a b) (primary (slot (arg 8))) (primary (port 0))
  have get : (held v a b).reg (primary (slot (arg 8))) = saved v (arg 8) :=
    (Banks.left_reg (v.extend a.reg).reg b.reg v.heap _).trans (Banks.left_reg ..)
  rw [get,held.put] at cp
  have last := Routine.seq_runs (primary (port 27)) cp two
  have run : deleteBoth.Runs (scanned t a b) (held u a b) (1+1+(2+c+1+(1+1+(2+m)))) b.size :=
    (Routine.seq_runs _ cp0 (Routine.seq_runs _ one last)).mono le_rfl
      (max_le le_rfl (max_le le_rfl (max_le one.output_size one.output_size)))
  refine ⟨_,_,_,_,run,sweep_audit run,⟨out.swap,v,c,m,left,right⟩,?_⟩
  have lc := left.cost
  have := right.cost
  simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
