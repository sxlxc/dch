module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Frame
import Mathlib.Tactic

/-! The four cache pointers in the result determine four actual locators. This fixes the replacement rows for all admissible perturbations. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)


theorem same_cache {data : Data} {f : Heap} {d : Bool} {i j : Loc}
    (rows : SpineFront.LaneRows f d (data.lane d)) (mi : i ∈ data.lane d) (mj : j ∈ data.lane d)
    (same : Word.ptr i.cache = Word.ptr j.cache) : i = j := by
  apply List.inj_on_of_nodup_map rows.unique mi mj
  have get (v : Loc) (mv : v ∈ data.lane d) :
      ∃ row, f.lookup v.cache = some row ∧ row 6 = .ptr v.addr := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mv
    obtain ⟨_,_,_,_,read,_,addr⟩ := rows.cells _ hk
    exact ⟨_,read,addr⟩
  obtain ⟨_,lk,ai⟩ := get i mi
  obtain ⟨_,rd,aj⟩ := get j mj
  rw [Word.ptr.inj same] at lk
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  exact Word.ptr.inj (ai.symm.trans aj)

def Loaded (w : Work root I J K G u b flip p xs h f src out) (back : Bool)
    (s : State) (q : Exact.Query) :=
  At s (directed (!back) q) ∧ q.a ∈ w.data.lane (!b) ∧ q.b ∈ w.data.lane (!b) ∧
    q.c ∈ w.data.lane b ∧ q.d ∈ w.data.lane b

theorem Loaded.unique {r} (one : Loaded w back s q) (two : Loaded w back s r) : q = r := by
  obtain ⟨⟨⟨a,c,d,e⟩,_⟩,fa,fb,fc,fd⟩ := one
  obtain ⟨⟨⟨a',c',d',e'⟩,_⟩,ga,gb,gc,gd⟩ := two
  have eq {i j : Loc} := same_cache (i:=i) (j:=j) (w.post.lanes (!b))
  have eq' {i j : Loc} := same_cache (i:=i) (j:=j) (w.post.lanes b)
  suffices q.a = r.a ∧ q.b = r.b ∧ q.c = r.c ∧ q.d = r.d by
    cases q;cases r;simp only [Exact.Query.mk.injEq];exact this
  cases back
  · exact ⟨eq fa ga (a.symm.trans a'),eq fb gb (c.symm.trans c'),
      eq' fc gc (d.symm.trans d'),eq' fd gd (e.symm.trans e')⟩
  exact ⟨eq fa ga (c.symm.trans c'),eq fb gb (a.symm.trans a'),
      eq' fc gc (e.symm.trans e'),eq' fd gd (d.symm.trans d')⟩

theorem Loaded.cache (load : Loaded w back s q) (inc : Contains w.ext s.heap) :
    ∃ row, s.heap.lookup (source q back).cache = some row ∧ row 6 = .ptr (source q back).addr := by
  have mem : source q back ∈ w.data.lane (!b) := by
    cases back
    · exact load.2.2.1
    exact load.2.1
  obtain ⟨_,read,_,_,_,ptr⟩ := front_cache w.post inc (!b) _ mem
  exact ⟨_,read,ptr⟩

theorem fixed (mem : z ∈ stream false w.hist) (done : Trimmed w z y back s n) :
    ∃ q l, Loaded w back s q ∧ (boundary z back).line = some l := by
  obtain ⟨σ,ok,_,_,_,_,_,_,order,_⟩ := (done.and w.ordered).exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  obtain ⟨_,q,_,_,res,_⟩ := ok i j lo hi
  have at_ : (boundary z back).matches σ back (if back then j else i) := by
    cases back
    · exact lo
    exact hi
  have stored : ∃ l, (boundary z back).line = some l := by
    cases eq : (if back then j else i) with
    | selected c => rw [eq] at at_;obtain ⟨l,m,_⟩ := at_.2.2;exact ⟨_,m⟩
    | equality e => rw [eq] at at_;obtain ⟨l,m,_⟩ := at_.2.2;exact ⟨_,m⟩
  obtain ⟨l,link⟩ := stored
  exact ⟨q,l,⟨res.bank,res.first.1,res.first.2,res.second⟩,link⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
