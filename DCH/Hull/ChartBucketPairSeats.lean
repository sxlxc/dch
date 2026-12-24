module

public import DCH.Hull.ChartBucketPairTrim
public import DCH.Machine.Call
import Mathlib.Tactic

/-! Reinterpret the parent under the address map that includes its
allocator-chosen address. A deterministic execution has just one final
memory. The proof changes only the logical map, with no second call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open NavigationChildren (Cell)
open NavigationBuildMachine (Bounds)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

abbrev Child := Sentinels.Symbolic.Tree 0
abbrev Named := Sentinels.Symbolic.RecordKeys.Tree 0
def name (c : Config) (x : Child) : Named := treeNamed c.tag 0 x
def item (c : Config) (x : Child) := entry 0 (name c x)

structure Seat (c : Config) (h : Rows 6) (fb : Row) (x : Child) (l : ℕ) : Prop where
  live : c.active x.1
  page : ∃row,h.lookup (c.page x.1)=some row ∧ row 0=.nil ∧ row 4=.ptr (c.registry.nodes.address (.head x.1))
  use : LeafPage.Available c.tag fb h x.2 (c.page x.1) l

variable {c : Config} {h k : Rows 6} {fb : Row} {x y : Child} {l b r : ℕ}

theorem Seat.mono (seat : Seat c h fb x l) (keep : Preserves h k) : Seat c k fb x l := by
  obtain ⟨v,rd,tip,link⟩ := seat.page
  have proj := NavigationSpliceRepack.projected keep
  exact ⟨seat.live,⟨_,keep _ _ rd,tip,link⟩,
    fun addr slot p eq key => (seat.use.bound addr slot p eq key).mono proj,
    seat.use.closed.mono proj⟩

theorem Seat.tip (seat : Seat c h fb x l) (addr slot : Named→ℕ)
    (site : addr (name c x)=c.page x.1) (cell : slot (name c x)=l) :
    Bounds addr slot fb c.tag (Arena.project h) (item c x) :=
  seat.use.bound addr slot _ site cell

theorem identical {P : Routine R F} {s t w : PointerMachine.Store R F} {n m a d}
    (one : P.Runs s t n m) (two : P.Runs s w a d) : t=w := by
  obtain ⟨v,eq,call,_⟩ := one.call
  obtain ⟨u,eq',other,_⟩ := two.call
  exact eq.symm.trans ((congrArg P.memory (call.unique other).1).trans eq')

def slots (x : Child) (l b : ℕ) (z : Named) := if z.1=x.1 then l else b

structure Parent (c : Config) (fb : Row) (x y : Child) (l b : ℕ) (h k : Rows 6) (r : ℕ) : Prop where
  know : ∀addr : Named→ℕ,addr (name c x)=c.page x.1 → addr (name c y)=c.page y.1 →
    ∃d a cs ord nav,Built addr (slots x l b) fb c.tag (item c x) (item c y) h k r d a cs ord nav

theorem root_runs (s : Mem) (left : Seat c s.heap fb x l) (right : Seat c s.heap fb y b)
    (distinct : x.1≠y.1) (lo : s.reg 0=.ptr (c.page x.1)) (hi : s.reg 1=.ptr (c.page y.1)) :
    ∃t r,program.Runs s t 41060 (s.size+60) ∧ t.reg 45=.ptr r ∧ Parent c fb x y l b s.heap t.heap r := by
  have run (addr : Named→ℕ) (p : addr (name c x)=c.page x.1) (q : addr (name c y)=c.page y.1) :=
    program_runs s (left.tip addr (slots x l b) p (by simp [slots,name,treeNamed]))
      (right.tip addr (slots x l b) q (by simp [slots,name,treeNamed,distinct.symm]))
      (lo.trans (congrArg Word.ptr p.symm)) (hi.trans (congrArg Word.ptr q.symm))
  obtain ⟨t,r,_,_,_,_,_,go,ptr,_⟩ := run (Locate.addr c 0) rfl rfl
  refine ⟨t,r,go,ptr,⟨?_⟩⟩
  intro addr p q
  obtain ⟨w,j,d,a,cs,ord,nav,act,out,made⟩ := run addr p q
  obtain rfl := identical go act
  obtain rfl := Word.ptr.inj (ptr.symm.trans out)
  exact ⟨_,_,_,_,_,made⟩

theorem Seat.added {u d row db} (seat : Seat c h fb x l) (add : Enrol.Added c u r h k db d row)
    (rd : h.lookup r=some row) (diff : x.1≠u) (ne : c.page x.1≠r) (root : Word) :
    Seat (Enrol.expand c d u r root) k fb x l := by
  have proj := added_project add rd
  have addr : (Enrol.expand c d u r root).page x.1=c.page x.1 := Function.update_of_ne diff ..
  obtain ⟨v,seen,tip,link⟩ := seat.page
  refine ⟨(add.head_iff _).mpr (Or.inr seat.live),?_,?_⟩
  · rw [addr]
    exact ⟨v,(add.same _ (Finmap.mem_of_lookup_eq_some seen) ne).trans seen,tip,
      link.trans (congrArg Word.ptr (add.old _ seat.live).symm)⟩
  · rw [addr]
    exact ⟨fun addr slot p eq key => (seat.use.bound addr slot p eq key).mono proj,
      seat.use.closed.mono proj⟩

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage
