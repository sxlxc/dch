module

public import DCH.Hull.ChartBucketLeafInsert
public import DCH.Parametric.NavigationPublishSplit
import Mathlib.Tactic

/-! Form the two-cell durable spine for a new root from the two
resident pointers. The descriptors are read from the resident headers,
and every previous row survives. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open NavigationChildren (Cell Spine start cellRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Ref)
open PagePackMachine (Forest)
open Registry.Native (fresh fresh_free addKey)
open BucketMemory.Native.Historical (Preserves)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev Small := Registry.Native.Mem
abbrev Mem := NavigationInstall.Mem
abbrev Code := Script 47 6
abbrev Program := Routine 47 6

def fetch : Script 14 6 := ops [.read 0 3 2,.read 1 3 3]
def last := LeafPage.emit 4 [(0,3)]
def first := LeafPage.emit 5 [(0,2),(1,4)]
def setup := Routine.seq 13 (fetch.code 13) (.seq 13 last first)
def args : Code := ops [.assignment (.copy 5 17),.assignment (.constant 2 40)]
def prepare : Program := .seq 0 (setup.bank 33) (args.code 0)

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ} {h : Rows 6}
variable {x y : Sentinels.Symbolic.RecordKeys.Item α}

def Ordered (h : Rows 6) (i j : ℕ) (cs : List Cell) :=
  ∃a b,cs=[a,b] ∧ HierarchySeekMachine.Held (Arena.project h) i 3 (.ptr a.descriptor) ∧
    HierarchySeekMachine.Held (Arena.project h) j 3 (.ptr b.descriptor)

structure Prepared (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ)
    (x y : Sentinels.Symbolic.RecordKeys.Item α) (h k : Rows 6) (cs : List Cell) : Prop where
  earlier : Preserves h k
  spine : Spine k cs
  forest : Forest addr (Arena.project k) (start cs) [.tip x,.tip y]
  saved : ∃i,Ref addr (Arena.project k) (.tip x) i
  first : Bounds addr slot fb tag (Arena.project k) x
  last : Bounds addr slot fb tag (Arena.project k) y
  extra : k.keys=h.keys∪(NavigationChildren.cells cs).toFinset
  off : ∀j∈h.keys,j∉NavigationChildren.cells cs
  order : Ordered h (addr x.data) (addr y.data) cs

theorem desc {x : Sentinels.Symbolic.RecordKeys.Item α}
    (hold : Bounds addr slot fb tag (Arena.project h) x) :
    ∃row d,h.lookup (addr x.data)=some row ∧ row 3=.ptr d ∧ Ref addr (Arena.project h) (.tip x) d := by
  obtain ⟨row,d,rd,ptr,tip⟩ := hold.indexed x List.mem_cons_self
  obtain ⟨full,read,rfl⟩ := LeafPage.Numeric.physical rd
  exact ⟨full,d,read,ptr,tip⟩

theorem setup_runs (s : Small) (left : Bounds addr slot fb tag (Arena.project s.heap) x)
    (right : Bounds addr slot fb tag (Arena.project s.heap) y)
    (lo : s.reg 0=.ptr (addr x.data)) (hi : s.reg 1=.ptr (addr y.data)) :
    ∃t cs,setup.Runs s t 16 (s.size+2) ∧ t.reg 5=start cs ∧ Prepared addr slot fb tag x y s.heap t.heap cs := by
  obtain ⟨p,ld,lp,ldesc,one⟩ := desc left
  obtain ⟨q,rd,rp,rdesc,two⟩ := desc right
  let u := (s.put 2 (.ptr ld)).put 3 (.ptr rd)
  have read : fetch.exec s=some u := by
    simp [fetch,ops,Script.exec,Atom.exec,lo,hi,lp,rp,ldesc,rdesc,u,Store.put]
  let a := fresh s.heap
  let v : Small := ⟨Function.update u.reg 4 (.ptr a),s.heap.insert a (cellRow rd .nil)⟩
  let b := fresh v.heap
  let t : Small := ⟨Function.update v.reg 5 (.ptr b),v.heap.insert b (cellRow ld (.ptr a))⟩
  let cs : List Cell := [⟨b,ld⟩,⟨a,rd⟩]
  have alloc : last.Runs u v 4 (s.size+1) := by
    have eq : cellRow rd .nil=LeafPage.payload (Function.update u.reg 4 (.ptr a)) [(0,3)] (fun _ => .nil) := by
      funext j;fin_cases j <;> rfl
    unfold v;rw [eq];exact LeafPage.emit_runs u 4 [(0,3)]
  have build : first.Runs v t 6 (v.size+1) := by
    have eq : cellRow ld (.ptr a)=LeafPage.payload (Function.update v.reg 5 (.ptr b)) [(0,2),(1,4)] (fun _ => .nil) := by
      funext j;fin_cases j <;> rfl
    unfold t;rw [eq];exact LeafPage.emit_runs v 5 [(0,2),(1,4)]
  have fa : a∉s.heap.keys := fresh_free _
  have freshB : b∉insert a s.heap.keys := by rw [←addKey _ _ (cellRow rd .nil)];exact fresh_free _
  have split := not_or.mp (mt Finset.mem_insert.mpr freshB)
  have ne : b≠a := split.1
  have fb' : b∉s.heap.keys := split.2
  have old : Preserves s.heap t.heap := by
    intro j row hit
    have live := Finmap.mem_of_lookup_eq_some hit
    have diff (i) (miss : i∉s.heap.keys) : j≠i := fun eq => miss (eq ▸ live)
    exact (Finmap.lookup_insert_of_ne _ (diff _ fb')).trans ((Finmap.lookup_insert_of_ne _ (diff _ fa)).trans hit)
  have keep := NavigationSpliceRepack.projected old
  have cells : Spine t.heap cs := ⟨by simp [cs,NavigationChildren.cells,ne],
    Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _),trivial⟩
  have run := Routine.seq_runs 13 (fetch.sound 13 read).1 (Routine.seq_runs 13 alloc build)
  have sz := alloc.output_size
  refine ⟨t,cs,run.mono (by decide) (by omega),rfl,old,cells,?_,⟨ld,one.mono keep⟩,left.mono keep,right.mono keep,?_,?_,
    ⟨⟨b,ld⟩,⟨a,rd⟩,rfl,⟨_,LeafPage.data lp,ldesc⟩,⟨_,LeafPage.data rp,rdesc⟩⟩⟩
  · exact NavigationChildren.forest addr cs [x,y] cells.chain (.cons (one.mono keep) (.cons (two.mono keep) .nil))
  · ext i;simp [t,v,addKey,cs,NavigationChildren.cells,Finmap.mem_keys]
  · intro j hj
    simp [cs,NavigationChildren.cells,show j≠a from fun eq => fa (eq ▸ hj),show j≠b from fun eq => fb' (eq ▸ hj)]

theorem prepare_runs (s : Mem) (left : Bounds addr slot fb tag (Arena.project s.heap) x)
    (right : Bounds addr slot fb tag (Arena.project s.heap) y)
    (lo : s.reg 0=.ptr (addr x.data)) (hi : s.reg 1=.ptr (addr y.data)) :
    ∃t cs,prepare.Runs s t 21 (s.size+2) ∧ t.reg 17=start cs ∧ t.reg 40=.scalar 2 ∧
      Prepared addr slot fb tag x y s.heap t.heap cs := by
  obtain ⟨v,cs,run,head,post⟩ := setup_runs (s.base (K:=33)) left right lo hi
  let w := v.extend (s.extra (R:=14) (K:=33))
  have first_ : (setup.bank 33).Runs s w 16 (s.size+2) := by
    have r := setup.bank_runs (s.extra (R:=14) (K:=33)) run
    rw [Store.extend_base] at r
    exact r
  let t := (w.put 17 (start cs)).put 40 (.scalar 2)
  have arg : w.reg 5=start cs := by
    change (v.extend (s.extra (R:=14) (K:=33))).reg (Fin.castAdd 33 5)=_
    simp only [Store.extend,Fin.addCases_left,head]
  have finish : args.exec w=some t := by simp [args,ops,Script.exec,Atom.exec,Assignment.eval,t,arg]
  have all_ := Routine.seq_runs 0 first_ (args.sound 0 finish).1
  exact ⟨t,cs,all_.mono (by decide) (max_le le_rfl first_.output_size),rfl,rfl,post⟩

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage
