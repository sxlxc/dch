module
public import DCH.Unified.Merger.TwoPhaseEngine.ChildBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Fusion
open scoped Classical

variable {s t u v : State} {base g f : Heap} {y z : SiteData} {w : Word}
  {S T : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {done : List SiteData} {l r : ColumnRay.Shot} {i n : ℕ} {x : Data}
  {sd back : Bool} {τ : Params} {c : PointCertificate S T H}

def FlagsAt (u : State) (z : SiteData) :=
  saved u (arg 1) = {z with closed := true}.flags ∧ saved u (arg 4) = {z with closed := false}.flags

theorem Fork.flags (fork : Fork s t j w g n i l r) (flags : FlagsAt s j.z)
    (reg : v.reg = t.reg) (bank : saved u = saved v)
    (west : Written v.heap l true y) (east : Written v.heap r false z) :
    FlagsAt u y ∧ FlagsAt u z := by
  obtain ⟨_,pop,held,br,_⟩ := fork
  have same : saved v = saved t := by funext k;exact congrFun reg (slot k)
  have stay : FlagsAt u j.z := by
    rw [FlagsAt,bank,same,held,pop]
    simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne]
    exact flags
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  exact ⟨stay,stay⟩

theorem Written.tree (written : Written v.heap l back y) (op : OpenHandle u.heap l) :
    CertRefine.Seed.Contains y.storage u.heap ∧ TreeAt y l.p l.q := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := written
  obtain ⟨closed,sub,tree⟩ := op
  cases back <;> refine ⟨sub,?_⟩ <;> change TreeAt l.site l.p l.q <;>
    rw [TreeAt,ite_eq_right (by simp [closed])] <;> exact tree

def Straddles (x : Data) (sd : Bool) (τ : Params) (h : Heap) (j : Job S T H) :=
  ∃ a ∈ x.lane (!sd), ∃ d ∈ x.lane (!sd),
    field h j.z.addr 7 = .ptr a.addr ∧ field h j.z.addr 8 = .ptr d.addr ∧
    (a.eval τ).1 ≤ j.a.point.1 ∧ j.d.point.1 ≤ (d.eval τ).1

theorem straddles_of_cursors (cur : Second.Cursors x sd τ u j) :
    Straddles x sd τ u.heap j := by
  obtain ⟨a,ma,d,md,west,east,_,_,lt,gt,_⟩ := cur
  exact ⟨a,ma,d,md,west,east,lt.le,gt.le⟩

theorem resident_of_bounds (cur : Straddles x sd τ u.heap j) (ord : j.a.Ordered j.d)
    (lane : LaneAccess x (!sd) f τ T)
    {p q : Word} (tree : CertRefine.Seed.Contains j.z.storage u.heap ∧ TreeAt j.z p q)
    (hdr : ∃ a b, u.heap.lookup j.z.addr = some (siteRow j.z p q a b w))
    (flags : FlagsAt u j.z) (lo : ReadBound x sd f u.heap j.z.lo)
    (hi : ReadBound x sd f u.heap j.z.hi) : Resident x sd f u j.z := by
  refine ⟨tree.1,?_,flags,fun _ m => m.elim (lo.lines _) (hi.lines _),⟨lo.visible,hi.visible⟩,
    fun _ m => m.elim (lo.ends _) (hi.ends _),?_⟩
  · intro p' q' a b w' rd
    obtain ⟨_,_,hd⟩ := hdr
    have eq := Option.some.inj (rd.symm.trans hd)
    have left : p' = p := congrFun eq 0
    have right : q' = q := congrFun eq 1
    rw [left,right]
    obtain ⟨l,ml,r,mr,first,last,lt,gt⟩ := cur
    obtain ⟨_,_,_,_,paths⟩ := lane.pin.between lane.chain ml mr (lt.trans_lt (ord.1.trans_le gt))
    simp [field,rd,siteRow] at first last
    rw [first,last]
    exact ⟨tree.2,_,_,paths⟩
  intro z mz d md
  obtain rfl := List.mem_singleton.mp mz
  simp at md
  rcases md with rfl|rfl
  · exact lo.orient
  exact hi.orient

end DCH.Unified.Merger.TwoPhaseEngine.Refine
