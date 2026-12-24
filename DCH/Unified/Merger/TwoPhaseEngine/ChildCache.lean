module
public import DCH.Unified.Merger.TwoPhaseEngine.ForkLaunch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {l r : ColumnRay.Shot} {p v a u : Loc} {dir : Bool} {query : PayloadQuery j.state j.a j.d}

theorem cache_pull (inc : Seed.Contains base h) (rd : Access.Cache h v)
    (known : Access.Cache base p) (eq : v.cache = p.cache) : Access.Cache base v := by
  obtain ⟨_,lk,data⟩ := rd
  obtain ⟨_,get,_⟩ := known
  rw [eq] at lk
  cases Option.some.inj (lk.symm.trans (inc _ _ get))
  exact ⟨_,eq.symm ▸ get,data⟩

theorem facing_pull (τ : Params) (inc : Seed.Contains base h) (one : Access.Facing h dir v (some u))
    (two : Access.Facing base dir p (some a)) (eq : v.cache = p.cache) :
    Access.Cache base v ∧ Access.Cache base u := by
  obtain ⟨cv,⟨_,lv,pv⟩,next⟩ := one
  obtain ⟨cp,⟨_,lp,pp⟩,other⟩ := two
  have addr := (cache_same (τ:=τ) cv (cp.mono inc) eq).1
  rw [addr] at lv
  cases Option.some.inj (lv.symm.trans (inc _ _ lp))
  have same : u.addr = a.addr := Word.ptr.inj (pv.symm.trans pp)
  obtain ⟨cu,_,lu,pu⟩ := next u rfl
  obtain ⟨ca,_,la,pa⟩ := other a rfl
  rw [same] at lu
  cases Option.some.inj (lu.symm.trans (inc _ _ la))
  exact ⟨cache_pull inc cv cp eq,cache_pull inc cu ca (Word.ptr.inj (pu.symm.trans pa))⟩

def Ends (base : Heap) (d : Line) := Access.Cache base d.a ∧ Access.Cache base d.b

theorem Fork.ends (fork : Fork s t j w g n i l r) (pending : Pending x sd τ j)
    (access : LaneAccess x sd base τ S) (inc : Seed.Contains base (g.erase j.z.addr))
    (free : query.colors.Uncolored (i+1)) :
    Ends base l.line ∧ Ends base r.line := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,hi,cache,_⟩ := br.geometry free pending.rows pending.points
  obtain ⟨next,prev,nb⟩ := pending.neighbors _ (List.getElem_mem hi)
  obtain ⟨one,two⟩ := access.pin.faces access.cache nb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v,d,a,li,_,_,ri,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  obtain ⟨east,west⟩ := br.faces _ _ rfl
  have east' : Access.Facing (g.erase j.z.addr) false v (some a) :=
    east (Divide.edge true v a ri) rfl
  have west' : Access.Facing (g.erase j.z.addr) true v (some d) :=
    west (Divide.edge false v d li) rfl
  exact ⟨facing_pull τ inc east' one cache,(facing_pull τ inc west' two cache).symm⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
