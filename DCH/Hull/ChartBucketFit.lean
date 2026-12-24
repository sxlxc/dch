module

public import DCH.Hull.ChartBucketMove
public import DCH.Parametric.BucketReclassify
public import DCH.Parametric.RecordStore
import Mathlib.Tactic

/-! Historical endpoint comparisons for the containment branch of the
bucket adjustment. Follow the resident page and its stable header to
the same extent sidecar used by the navigation directory. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree
open IntervalTree.Sentinels.Symbolic.RecordKeys
open PageKeyMachine (Width)
open BucketMemory.Native.Historical (SideAt Encoded compare_runs)
open Merger.Physical.BridgeCode (Script ops Atom assign)
open scoped Classical

abbrev Full := NavigationRoute.Mem
abbrev Code := NavigationRoute.Code
abbrev Program := Routine (Width+47) 6

/-- The line's proposed range and the prior owner's extent each comprise
two physical keys. A key may include references to retired line records. -/
def Extent (c : Config) (epoch : Epoch) (u : ℕ) (z : Placement) (h : Rows 6)
    (low high : Word) :=
  let site := Site.named c.tag (epoch.tree.extents u)
  ∃ (fb : Row), ∃ a b l r row page hdr base side entry, fb.Valid c.tag ∧ low=.ptr a ∧ high=.ptr b ∧
    h.lookup (c.registry.nodes.address (.head u))=some row ∧ row 3=.ptr (c.page u) ∧
    h.lookup (c.page u)=some page ∧ page 1=.ptr hdr ∧ h.lookup hdr=some base ∧ base 3=.ptr side ∧
    h.lookup side=some entry ∧ entry 2=.ptr l ∧ entry 3=.ptr r ∧
    SideAt fb c.tag h a (.key z.lo) ∧ SideAt fb c.tag h b (.key z.hi) ∧
    SideAt fb c.tag h l (.key site.lo) ∧ SideAt fb c.tag h r (.key site.hi)

def fits (c : Config) (epoch : Epoch) (u : ℕ) (z : Placement) :=
  ((Site.named c.tag (epoch.tree.extents u)).fits z.lo z.hi).ret

def limits : Code := ops [.read (NavigationRoute.port 1) 3 (NavigationRoute.port 8),
  .read (NavigationRoute.port 8) 1 (NavigationRoute.port 8),.read (NavigationRoute.port 8) 3 (NavigationRoute.port 8),
  .read (NavigationRoute.port 8) 2 (NavigationRoute.port 2),.read (NavigationRoute.port 8) 3 (NavigationRoute.port 3),
  .assignment (.constant 0 (NavigationRoute.port 8))]
def flag : Code := .seq (.branch (.less (NavigationRoute.port 6) (NavigationRoute.port 8)) (assign (.constant 1 (NavigationRoute.port 9)))
    (.branch (.less (NavigationRoute.port 7) (NavigationRoute.port 8)) (assign (.constant 1 (NavigationRoute.port 9))) (assign (.clear (NavigationRoute.port 9)))))
  (assign (.copy (NavigationRoute.port 41) (NavigationRoute.port 1)))

def checkExtent : Program :=
  .seq (NavigationRoute.port 46) (limits.code (NavigationRoute.port 46)) (.seq (NavigationRoute.port 46)
    (BucketMemory.Native.Historical.compare 42 2 6) (.seq (NavigationRoute.port 46)
    (BucketMemory.Native.Historical.compare 3 43 7) (flag.code (NavigationRoute.port 46))))

def same := Comparison.equal (NavigationRoute.port 9) (NavigationRoute.port 46)

private theorem less {s : Full} {j : Fin 47} {o : Ordering}
    (arg : s.reg (NavigationRoute.port j)=Encoded o) (zero : s.reg (NavigationRoute.port 8)=.scalar 0) :
    (Comparison.less (NavigationRoute.port j) (NavigationRoute.port 8)).target s=some (decide (o=.lt)) := by
  cases o <;> norm_num [Comparison.target,arg,zero,Encoded,Perturb.Sparse.Physical.encode]

private theorem flag_exec (s : Full) (o p : Ordering)
    (l : s.reg (NavigationRoute.port 6)=Encoded o) (r : s.reg (NavigationRoute.port 7)=Encoded p)
    (zero : s.reg (NavigationRoute.port 8)=.scalar 0) (null : s.reg (NavigationRoute.port 46)=.nil) :
    ∃t,flag.exec s=some t ∧ t.heap=s.heap ∧ t.reg (NavigationRoute.port 0)=s.reg (NavigationRoute.port 0) ∧
      t.reg (NavigationRoute.port 1)=s.reg (NavigationRoute.port 41) ∧ same.target t=some (decide (o≠.lt ∧ p≠.lt)) := by
  let word := if o≠.lt ∧ p≠.lt then Word.nil else Word.scalar 1
  let t := (s.put (NavigationRoute.port 9) word).put (NavigationRoute.port 1) (s.reg (NavigationRoute.port 41))
  refine ⟨t,?_,rfl,by simp [t,Store.put],by simp [t,Store.put],?_⟩
  · by_cases a : o=.lt <;> by_cases b : p=.lt <;>
      simp [flag,t,word,assign,Script.exec,Atom.exec,Assignment.eval,less l zero,less r zero,Store.put,a,b]
  · simp [same,Comparison.target,t,Store.put,null,word]

private theorem fits_eq (c : Config) (epoch : Epoch) (u : ℕ) (z : Placement) :
    let site := Site.named c.tag (epoch.tree.extents u)
    fits c epoch u z = decide ((test (.key z.lo) (.key site.lo)).ret ≠ .lt ∧
      (test (.key site.hi) (.key z.hi)).ret ≠ .lt) := rfl

def loaded (s : Full) (l r : ℕ) :=
  ((s.put (NavigationRoute.port 2) (.ptr l)).put (NavigationRoute.port 3) (.ptr r)).put (NavigationRoute.port 8) (.scalar 0)

private theorem limits_exec (s : Full) {i row l r p page hdr base side entry}
    (owner : s.reg (NavigationRoute.port 1)=.ptr i)
    (rd : s.heap.lookup i=some row) (p_ : row 3=.ptr p)
    (page_ : s.heap.lookup p=some page) (hdr_ : page 1=.ptr hdr)
    (base_ : s.heap.lookup hdr=some base) (side_ : base 3=.ptr side)
    (entry_ : s.heap.lookup side=some entry) (left : entry 2=.ptr l) (right : entry 3=.ptr r) :
    limits.exec s=some (loaded s l r) := by
  simp [limits,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,loaded,owner,rd,p_,page_,hdr_,base_,side_,entry_,
    left,right,Function.update_comm (show NavigationRoute.port 8≠NavigationRoute.port 2 by simp),
    Function.update_comm (show NavigationRoute.port 8≠NavigationRoute.port 3 by simp)]

private theorem loaded_static (s : Full) (l r : ℕ) (j : Fin 47) (ne : j≠2) (ne' : j≠3) (other : j≠8) :
    (loaded s l r).reg (NavigationRoute.port j)=s.reg (NavigationRoute.port j) := by
  simp [loaded,Store.put,ne,ne',other]

private theorem read_slots (s : Full) (l r : ℕ) :
    (loaded s l r).reg (NavigationRoute.port 2)=.ptr l ∧
    (loaded s l r).reg (NavigationRoute.port 3)=.ptr r ∧
    (loaded s l r).reg (NavigationRoute.port 8)=.scalar 0 := by
  simp [loaded,Store.put]

private theorem seq_four {P Q R S : Routine W 6} {a b c d e} {n : ℕ}
    (i : Fin W) (p : P.Runs a b 12 a.size) (q : Q.Runs b c (n+7) b.size)
    (r : R.Runs c d (n+7) c.size) (s : S.Runs d e 5 d.size)
    (fb : b.size=a.size) (fc : c.size=a.size) (fd : d.size=a.size) :
    (Routine.seq i P (.seq i Q (.seq i R S))).Runs a e (2*n+34) a.size := by
  exact (Routine.seq_runs i p (Routine.seq_runs i q (Routine.seq_runs i r s))).mono (by omega) (by omega)

private theorem compose {s m v w t : Full} (prep : limits.exec s=some m)
    (first : (BucketMemory.Native.Historical.compare 42 2 6).Runs m v (NavigationCompare.clock+7) m.size)
    (last : (BucketMemory.Native.Historical.compare 3 43 7).Runs v w (NavigationCompare.clock+7) v.size)
    (finish_ : flag.exec w=some t) (ms : m.size=s.size) (vs : v.size=s.size) (ws : w.size=s.size) :
    checkExtent.Runs s t (2*NavigationCompare.clock+34) s.size := by
  unfold checkExtent
  exact seq_four (NavigationRoute.port 46) (limits.sound (NavigationRoute.port 46) prep).1 first last
    (flag.sound (NavigationRoute.port 46) finish_).1 ms vs ws

set_option maxRecDepth 5000 in
theorem checkExtent_runs (s : Full) {c epoch u z}
    (rep : Extent c epoch u z s.heap (s.reg (NavigationRoute.port 42)) (s.reg (NavigationRoute.port 43)))
    (owner : s.reg (NavigationRoute.port 1)=.ptr (c.registry.nodes.address (.head u))) (null : s.reg (NavigationRoute.port 46)=.nil) :
    ∃t,checkExtent.Runs s t (2*NavigationCompare.clock+34) s.size ∧ t.heap=s.heap ∧ t.reg (NavigationRoute.port 0)=s.reg (NavigationRoute.port 0) ∧
      t.reg (NavigationRoute.port 1)=s.reg (NavigationRoute.port 41) ∧ same.target t=some (fits c epoch u z) := by
  rw [fits_eq]
  obtain ⟨fb,a,b,l,r,_,_,_,_,_,_,good,low,high,rd,p_,page_,hdr_,base_,side_,entry_,left,right,va,vb,vl,vr⟩ := rep
  let m := loaded s l r
  have prep := limits_exec s owner rd p_ page_ hdr_ base_ side_ entry_ left right
  obtain ⟨lo,hi,zero⟩ := read_slots s l r
  have quiet := loaded_static s l r
  obtain ⟨v,first,heap,ltest,hold⟩ := compare_runs m 42 2 6 good va.2 vl.2 va.1 vl.1
    ((quiet 42 (by decide) (by decide) (by decide)).trans low) lo
  obtain ⟨w,last,mem,rtest,keep⟩ := compare_runs v 3 43 7 good vr.2 vb.2 (heap ▸ vr.1) (heap ▸ vb.1)
    ((hold _ (by decide)).trans hi)
    ((hold _ (by decide)).trans ((quiet 43 (by decide) (by decide) (by decide)).trans high))
  have held : w.heap=s.heap := mem.trans heap
  have ports (j) (ne : j≠7) (ne' : j≠6) : w.reg (NavigationRoute.port j)=m.reg (NavigationRoute.port j) :=
    (keep j ne).trans (hold j ne')
  obtain ⟨t,finish_,th,line,dest,truth⟩ := flag_exec w _ _ ((keep _ (by decide)).trans ltest) rtest
    ((ports 8 (by decide) (by decide)).trans zero)
    ((ports 46 (by decide) (by decide)).trans ((quiet 46 (by decide) (by decide) (by decide)).trans null))
  have vs : v.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) heap
  have ws : w.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) held
  have run := compose prep first last finish_ rfl vs ws
  refine ⟨t,run,th.trans held,line.trans ((ports 0 (by decide) (by decide)).trans ?_),
    dest.trans ((ports 41 (by decide) (by decide)).trans ?_),truth⟩
  · exact quiet _ (by decide) (by decide) (by decide)
  · exact quiet _ (by decide) (by decide) (by decide)

end DCH.Primal.Physical.ChartIndex.Buckets
