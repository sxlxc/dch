module
public import DCH.Unified.Merger.TwoPhaseEngine.ChildCache
public import DCH.Unified.Merger.TwoPhaseEngine.ForkSetup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

theorem facing_pull_base {τ : Params} {dir : Bool}
    {base h : Heap} {v u p a : Loc} (inc : Seed.Contains base h)
    (one : Access.Facing h dir v (some u)) (two : Access.Facing base dir p (some a))
    (eq : v.cache = p.cache) : Access.Facing base dir v (some u) := by
  obtain ⟨cv, ⟨_, lv, pv⟩, next⟩ := one
  obtain ⟨cp, ⟨_, lp, pp⟩, other⟩ := two
  have addr := (cache_same (τ := τ) cv (cp.mono inc) eq).1
  rw [addr] at lv
  cases Option.some.inj (lv.symm.trans (inc _ _ lp))
  have same : u.addr = a.addr := Word.ptr.inj (pv.symm.trans pp)
  obtain ⟨cu, _, lu, pu⟩ := next u rfl
  obtain ⟨ca, _, la, pa⟩ := other a rfl
  rw [same] at lu
  cases Option.some.inj (lu.symm.trans (inc _ _ la))
  refine ⟨cache_pull inc cv cp eq, ⟨_, addr ▸ lp, pv⟩, fun w hw => ?_⟩
  cases Option.some.inj hw
  exact ⟨cache_pull inc cu ca (Word.ptr.inj (pu.symm.trans pa)), _, same ▸ la, pu⟩

theorem Fork.setup_base {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
    {s t : State} {j : Job S T H} {x : Data} {g base : Heap} {w : Word} {n i : ℕ}
    {c : PointCertificate S T H} {l r : ColumnRay.Shot} {query : PayloadQuery j.state j.a j.d}
    (fork : Fork s t j w g n i l r) (pending : Pending x sd τ j)
    (access : LaneAccess x sd base τ S) (inc : Seed.Contains base (g.erase j.z.addr))
    (free : query.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2) :
    Wing.Setup x (!sd) τ base c l true ∧ Wing.Setup x (!sd) τ base c r false := by
  obtain ⟨_, _, _, br, _⟩ := fork
  obtain ⟨_, hi, cache, eq, _⟩ := br.geometry free pending.rows pending.points
  obtain ⟨next, prev, nb⟩ := pending.neighbors _ (List.getElem_mem hi)
  obtain ⟨one, two⟩ := access.pin.faces access.cache nb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, v, d, a, li, _, _, ri, _, _, _, _, right, left, rfl, rfl⟩ := br.allocation
  obtain ⟨east, west⟩ := br.faces _ _ rfl
  have east' : Access.Facing (g.erase j.z.addr) false v (some a) := east (Divide.edge true v a ri) rfl
  have west' : Access.Facing (g.erase j.z.addr) true v (some d) := west (Divide.edge false v d li) rfl
  obtain ⟨at_, ve, wv⟩ := actual_edges access inc nb cache east' west'
  have pivot := at_.trans (eq.trans fit.1.symm)
  have offB (k : ℕ) (hk : k ∉ g.erase j.z.addr) : k ∉ base := fun hm =>
    let ⟨val, hval⟩ := Finmap.mem_iff.mp hm; hk (Finmap.mem_of_lookup_eq_some (inc _ _ hval))
  exact ⟨setup_child left pending.side (facing_pull_base (τ := τ) inc east' one cache)
      (fun k m => offB k (br.off k (List.mem_append_left _ m))) pivot ve,
    setup_child right pending.side (facing_pull_base (τ := τ) inc west' two cache)
      (fun k m => offB k (br.off k (List.mem_append_right _ m))) pivot wv⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
