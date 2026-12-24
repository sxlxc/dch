module

public import DCH.Hull.ChartBucketSeekPop
import Mathlib.Tactic

/-! The first frame returned by any positive-height search is the
height-one store selected by the original symbolic search. Recover its
resident pointer and arity using the native pop routine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open HierarchySeekMachine (descent Stack)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev Parent := Sentinels.Symbolic.Tree 1
abbrev Record := HierarchySeekMachine.Frame
def site (c : Config) (x : Leaf) (z : Parent) :=
  (z.2.dir.seek (powers c.tag) (.key x.atom) []).ret.1
def call (c : Config) (x : Leaf) (z : Parent) : Record :=
  ⟨0,tree c 1 z,Page.Focus.named c.tag (treeNamed c.tag 0) (site c x z)⟩

def bottom (c : Config) (x : Leaf) : (k : ℕ) → Sentinels.Symbolic.Tree (k+1) → Parent
  | 0,t => t
  | k+1,t => bottom c x k (t.2.dir.seek (powers c.tag) (.key x.atom) []).ret.1.entry.data

def focus (c : Config) (x : Leaf) (k) (t : Sentinels.Symbolic.Tree (k+1)) :=
  (t.2.dir.seek (powers c.tag) (.key x.atom) []).ret.1

theorem step (c : Config) (x : Leaf) (k) (t : Sentinels.Symbolic.Tree (k+1)) (fs : List Record) :
    (descent (Key.named c.tag x) (k+1) (tree c (k+1) t) fs).2=
      (descent (Key.named c.tag x) k (tree c k (focus c x k t).entry.data)
        (⟨k,tree c (k+1) t,Page.Focus.named c.tag (treeNamed c.tag k) (focus c x k t)⟩::fs)).2 := by
  have named := Page.seek_named c.tag (treeNamed c.tag k) x t.2.dir []
  simp only [List.map_nil] at named
  simp only [tree,treeNamed,descent,Sentinels.Symbolic.RecordKeys.Store.named,named,Page.Focus.named,Item.named,focus]

theorem deepest (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1)) (fs : List Record) :
    ∃tail,(descent (Key.named c.tag x) (k+1) (tree c (k+1) t) fs).2=
      call c x (bottom c x k t)::tail ∧
      aim c x (k+1) t=(site c x (bottom c x k t)).entry.data := by
  induction k generalizing fs with
  | zero => rw [step];exact ⟨fs,rfl,rfl⟩
  | succ k ih =>
    rw [step,aim,bottom]
    exact ih (focus c x (k+1) t).entry.data _

def prepare : Split.Log.Code := ops [.assignment (.clear 57),.assignment (.copy 26 58),
  .assignment (.copy 23 59),.assignment (.copy 32 60),.assignment (.copy 35 61)]
def start := Routine.seq 62 (prepare.code 62) (pop.code 62)

def onEntry (s : Split.Log.Mem) :=
  ((((s.put 57 .nil).put 58 (s.reg 26)).put 59 (s.reg 23)).put 60 (s.reg 32)).put 61 (s.reg 35)

def take (v : Full) (extra : Fin 16 → Word) : Split.Log.Mem := (small v).extend extra

theorem take_reg (v : Full) (e) (j : Fin 47) :
    (take v e).reg (Fin.castAdd 16 j)=v.reg (NavigationRoute.port j) := by
  simp only [take,Store.extend,Fin.addCases_left];rfl

variable {c post : Config} {q q' : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m b : Fleet} {i : ℕ} {x : Leaf} {t : Sentinels.Symbolic.Tree (k+1)} {s v : Full}

structure Returned (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1))
    (src u : Split.Log.Mem) : Prop where
  stack : ∃tail,frames c x (k+1) t=call c x (bottom c x k t)::tail ∧
    Popped (Locate.addr c) (onEntry src) u (degree c.exponent) (call c x (bottom c x k t)) tail
  focus : aim c x (k+1) t=(site c x (bottom c x k t)).entry.data
  heap : u.heap=src.heap
  page : u.reg 45=.ptr (c.page (bottom c x k t).1)
  keep : ∀j : Fin 63,j≤2 → u.reg j=src.reg j
  log : u.reg 57=.nil
  saved : u.reg 58=src.reg 26 ∧ u.reg 59=src.reg 23 ∧ u.reg 60=src.reg 32 ∧ u.reg 61=src.reg 35

theorem start_runs (entry : Entered c epoch fb q m k t x i s v post b q')
    (degree_ : s.reg (NavigationRoute.port 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin 16→Word) :
    ∃u,start.Runs (take v extra) u 27 v.size ∧ Returned c x k t (take v extra) u := by
  let a := take v extra
  let z := onEntry a
  have init : prepare.exec a=some z := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,z,onEntry,Store.put]
  have keep (j : Fin 63) (low : j≤56) : z.reg j=a.reg j := by
    simp [z,onEntry,Store.put,show j≠57 by omega,show j≠58 by omega,show j≠59 by omega,
      show j≠60 by omega,show j≠61 by omega]
  have d : z.reg 26=.scalar ((degree c.exponent:ℕ):ℝ) :=
    (keep 26 (by decide)).trans ((take_reg v extra 26).trans (entry.degree.trans degree_))
  obtain ⟨tail,eq,focus⟩ := deepest c x k t []
  have stack : Stack (Locate.addr c) (Arena.project z.heap) (z.reg 28)
      (call c x (bottom c x k t)::tail) := by
    rw [←eq,keep 28 (by decide),show a.reg 28=_ from take_reg v extra 28]
    exact entry.stack
  obtain ⟨u,go,result⟩ := pop_runs z d stack
  have both := Routine.seq_runs 62 (prepare.sound 62 init).1 go
  have high (j : Fin 63) (ge : 57≤j) : u.reg j=z.reg j :=
    result.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨u,both.mono (by decide) (max_le le_rfl le_rfl),⟨tail,eq,result⟩,focus,result.same,result.page,
    fun j hj => (result.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (keep _ (by omega)),?_,?_,?_,?_,?_⟩
  all_goals rw [high _ (by decide)];simp [z,onEntry,Store.put,a]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
