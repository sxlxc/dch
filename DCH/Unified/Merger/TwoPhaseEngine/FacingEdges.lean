module
public import DCH.Unified.Merger.TwoPhaseEngine.LiveJobs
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
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

variable {p v u a d loc' : Loc} {dir : Bool} {lane : List Loc}

theorem cache_tag (rd : Access.Cache h v) : TaggedPointRow h v.cache v.point := by
  obtain ⟨_,lk,x,y,z,_⟩ := rd
  exact ⟨_,lk,x,y,z⟩

theorem cache_same (c : Access.Cache h v) (k : Access.Cache h p) (eq : v.cache = p.cache) :
    v.addr = p.addr ∧ v.eval τ = p.eval τ := by
  have tag := cache_tag k
  rw [←eq] at tag
  refine ⟨?_,congrArg (TaggedPoint.eval τ) (Scan.cache_eq (cache_tag c) tag)⟩
  obtain ⟨_,rd,_,_,_,x⟩ := c
  obtain ⟨_,lk,_,_,_,y⟩ := k
  rw [←eq] at lk
  cases Option.some.inj (rd.symm.trans lk)
  exact Word.ptr.inj (x.symm.trans y)

theorem facing_same (one : Access.Facing h dir v (some u))
    (two : Access.Facing h dir p (some a)) (eq : v.cache = p.cache) :
    v.eval τ = p.eval τ ∧ u.eval τ = a.eval τ := by
  obtain ⟨v_,⟨_,lv,pv⟩,next⟩ := one
  obtain ⟨p_,⟨_,lp,pp⟩,other⟩ := two
  obtain ⟨addr,at_⟩ := cache_same (τ:=τ) v_ p_ eq
  rw [addr] at lv
  cases Option.some.inj (lv.symm.trans lp)
  have same : u.addr = a.addr := Word.ptr.inj (pv.symm.trans pp)
  obtain ⟨cv,_,lu,pu⟩ := next u rfl
  obtain ⟨ca,_,la,pa⟩ := other a rfl
  rw [same] at lu
  cases Option.some.inj (lu.symm.trans la)
  exact ⟨at_,(cache_same cv ca (Word.ptr.inj (pu.symm.trans pa))).2⟩

theorem lane_edges (chain : ChainAt lane τ S) (neighbors : ShadowNeighbors lane p (some a) (some d)) :
    Adjacent (upperVertices S) (p.eval τ) (a.eval τ) ∧
    Adjacent (upperVertices S) (d.eval τ) (p.eval τ) := by
  obtain ⟨i,hi,rfl,next,prev⟩ := neighbors
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp next
  refine ⟨chain.edge hj,?_⟩
  cases i with
  | zero => simp at prev
  | succ i =>
    simp [List.getLast?_take,show i < lane.length by omega] at prev
    rw [←prev]
    exact chain.edge hi

theorem actual_edges (access : LaneAccess x sd base τ S) (inc : Seed.Contains base h)
    (neighbors : ShadowNeighbors (x.lane sd) p (some a) (some d))
    (eq : v.cache = p.cache) (first : Access.Facing h false v (some u))
    (second : Access.Facing h true v (some loc')) :
    v.eval τ = p.eval τ ∧ Adjacent (upperVertices S) (v.eval τ) (u.eval τ) ∧
      Adjacent (upperVertices S) (loc'.eval τ) (v.eval τ) := by
  obtain ⟨one,two⟩ := access.pin.faces access.cache neighbors
  obtain ⟨pivot,right⟩ := facing_same (τ:=τ) first (one.mono inc) eq
  have left := (facing_same (τ:=τ) second (two.mono inc) eq).2
  rw [pivot,right,left]
  exact ⟨rfl,lane_edges access.chain neighbors⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
