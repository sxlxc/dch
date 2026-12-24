module

public import DCH.Hull.ChartBucketSplitLog
import Mathlib.Tactic

/-! Store both the symbolic separator and an upward stack link. Each
overflow uses two records. During this upward pass the link points at
the lower overflow and the parent need not exist yet. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native.Historical (SideAt Preserves)
open Merger.Physical.BridgeCode (Script Atom ops)
open Registry.Native (Mem fresh fresh_free addKey)
open LeafPage (emit emit_runs)
open Batch (Cell)
open scoped Classical

def separator (i j : ℕ) : Cell :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 (.scalar 1)) 1 (.ptr i)) 2 (.ptr j)

def note (l r : Word) (a : ℕ) (prev : Word) : Cell :=
  Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
    0 l) 1 r) 3 (.ptr a)) 2 prev) 5 (.ptr a)

def cut := emit 7 [(0,6),(1,4),(2,5)]
def event := emit 8 [(0,0),(1,1),(3,7),(2,3),(5,7)]
def capture := Routine.seq 13 (read.code 13) (.seq 13 cut event)

variable {h k d : Rows 6} {fb : Row} {tag : Point→ℕ} {page : ℕ→ℕ} {x y : Key} {a b : ℕ}
variable {w parent : Word} {xs : List Event} {c : Config} {m : Fleet} {epoch : Epoch}

theorem keep_key {i} (old : PageKeyMachine.KeyAt (Arena.project h) fb i x) (keep : Preserves h k) :
    PageKeyMachine.KeyAt (Arena.project k) fb i x := by
  obtain ⟨l,r,rd,⟨z,pt,p⟩,⟨v,pt',p'⟩⟩ := old
  have up := NavigationSpliceRepack.projected keep
  exact ⟨l,r,up _ _ rd,⟨z,up _ _ pt,p⟩,⟨v,up _ _ pt',p'⟩⟩

theorem tagged {i j} (left : PageKeyMachine.KeyAt (Arena.project h) fb i x)
    (right : PageKeyMachine.KeyAt (Arena.project h) fb j y)
    (vl : ∀z∈x.origin,z.Valid tag) (vr : ∀z∈y.origin,z.Valid tag)
    (keep : Preserves h k) (rd : k.lookup a=some (separator i j)) :
    SideAt fb tag k a (.separator x y) := by
  refine ⟨⟨i,j,.nil,?_,keep_key left keep,keep_key right keep⟩,?_⟩
  · apply (LeafPage.data rd).trans
    apply congrArg some
    funext z;fin_cases z <;> norm_num [Arena.dataFields,separator,BTree.Addressed.DirectoryMachine.row,
      Sentinels.Symbolic.RecordKeys.Physical.Entry.cutTag] <;> rfl
  · intro z hz
    exact (List.mem_append.mp hz).elim (vl z) (vr z)

theorem capture_runs (s : Mem) (ev : Event) (keep : Preserves d s.heap)
    (left : Region s.heap d fb tag (page ev.old) 3 (Key.named tag ev.leftHigh))
    (right : Region s.heap d fb tag (page ev.sibling) 2 (Key.named tag ev.rightLow))
    (l : s.reg 0=.ptr (page ev.old)) (r : s.reg 1=.ptr (page ev.sibling))
    (tail : Raw page tag d fb (s.reg 3) (s.reg 0) xs) :
    ∃t q a i,capture.Runs s t 40 (s.size+2) ∧ Payload.Temp s.heap d t.heap q [i,a] ∧
      t.reg 8=.ptr i ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      Raw page tag q fb (t.reg 8) (.ptr (page ev.parent)) (ev::xs) := by
  obtain ⟨i,j,rd,lo,hi,vl,vr⟩ := read_exec s keep left right l r
  let v := loaded s i j
  let a := fresh s.heap
  let u : Mem := ⟨Function.update v.reg 7 (.ptr a),s.heap.insert a (separator i j)⟩
  let n := fresh u.heap
  let row := note (s.reg 0) (s.reg 1) a (s.reg 3)
  let t : Mem := ⟨Function.update u.reg 8 (.ptr n),u.heap.insert n row⟩
  have first : cut.Runs v u 8 (s.size+1) := emit_runs v 7 [(0,6),(1,4),(2,5)]
  have second : event.Runs u t 12 (u.size+1) := emit_runs u 8 [(0,0),(1,1),(3,7),(2,3),(5,7)]
  have all_ := Routine.seq_runs 13 (read.sound 13 rd).1 (Routine.seq_runs 13 first second)
  let q := (d.insert a (separator i j)).insert n row
  have temp : Payload.Temp s.heap d t.heap q [n,a] :=
    ((Payload.Temp.nil keep).cons (fresh_free s.heap) (separator i j) rfl).cons
      (fresh_free u.heap) row rfl
  have free : n∉u.heap.keys := fresh_free u.heap
  have eq : a≠n := fun eq => free (eq ▸ show a∈u.heap.keys from
    Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert _))
  have sep : q.lookup a=some (separator i j) :=
    (Finmap.lookup_insert_of_ne _ eq).trans (Finmap.lookup_insert _)
  have size := first.output_size
  refine ⟨t,q,a,n,all_.mono (by decide) (by omega),temp,rfl,rfl,rfl,
    n,row,a,rfl,Finmap.lookup_insert _,l,r,rfl,rfl,?_,tail.mono temp.archive.base⟩
  exact tagged lo hi vl vr temp.archive.base sep

theorem limits (archive : Archive c h m epoch d fb) {u} (live : c.active u) :
    Region h d fb c.tag (c.page u) 3 (Key.named c.tag (epoch.tree.extents u).hi) ∧
    Region h d fb c.tag (c.page u) 2 (Key.named c.tag (epoch.tree.extents u).lo) := by
  obtain ⟨p,rp,ptr,_⟩ := (archive.index.joint.fleet.slots _ (archive.index.joint.allocated u live)).ports
  obtain ⟨row,s,aux,l,r,rd,to_,rk,lo,hi,x,y⟩ := archive.limits u live
  have side := LeafPage.data (archive.reads _ _ rk)
  exact ⟨⟨_,s,r,⟨_,LeafPage.data rp,ptr⟩,⟨_,LeafPage.data rd,to_⟩,⟨_,side,hi⟩,y⟩,
    ⟨_,s,l,⟨_,LeafPage.data rp,ptr⟩,⟨_,LeafPage.data rd,to_⟩,⟨_,side,lo⟩,x⟩⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
