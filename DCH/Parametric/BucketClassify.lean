module

public import DCH.Parametric.BucketCompare
import Mathlib.Tactic

/-! Classify a saved canonical line at a historical split separator.
Both comparisons use the stored symbolic cutoffs, including ties in
the unperturbed coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native.Historical
open PointerMachine HeapFrame Merger.Physical.BridgeCode Incidence
open Sentinels.Symbolic.RecordKeys
open NavigationRoute (port)
open PageKeyMachine (CutAt)
open Registry.Native (Directory Extra)
open scoped Classical

abbrev Encoded (o : Ordering) := Word.scalar (Perturb.Sparse.Physical.encode o)
def SideAt (fb : Row) (tag : Point→ℕ) (h : Rows 6) (a : ℕ) (x : Cut) :=
  CutAt (Arena.project h) fb a x ∧ ∀r∈x.origin,r.Valid tag

structure Endpoints (c : Directory) (e : Extra) (fb : Row) (tag : Point→ℕ) (h : Rows 6) (b : Sentinels.Symbolic.RecordKeys.Bounds) (i : ℕ) : Prop where
  keys : ∃lo hi,e .actual (.line i) 0=.ptr lo ∧ e .actual (.line i) 1=.ptr hi ∧
    SideAt fb tag h lo (.key (b i).1) ∧ SideAt fb tag h hi (.key (b i).2)

structure EventAt (c : Directory) (page : ℕ→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 6) (event : Event) (a : ℕ) : Prop where
  record : ∃row sep,h.lookup a=some row ∧ row 0=.ptr (page event.old) ∧ row 1=.ptr (page event.sibling) ∧
    row 2=.ptr (page event.parent) ∧ row 3=.ptr sep ∧ SideAt fb tag h sep (.separator event.leftHigh event.rightLow)
  heads : ∀j,j∈[event.old,event.sibling,event.parent] → Ref.head j∈c.nodes.live ∧
    ∃row,h.lookup (page j)=some row ∧ row 4=.ptr (c.nodes.address (.head j))

def loadBounds : Code := ops [.read (port 0) 0 (port 2),.read (port 2) 4 (port 3),.read (port 2) 5 (port 4),
  .read (port 20) 3 (port 5),.assignment (.constant 0 (port 8))]
def pick : Code := .seq (.branch (.less (port 6) (port 8)) (load (port 20) 0 (port 1))
  (.branch (.less (port 7) (port 8)) (load (port 20) 1 (port 1)) (load (port 20) 2 (port 1)))) (load (port 1) 4 (port 1))
def classify := Routine.seq (port 46) (loadBounds.code (port 46)) (.seq (port 46) (compare 4 5 6) (.seq (port 46) (compare 5 3 7) (pick.code (port 46))))

private theorem less_exec {s : Mem} {j : Fin 47} {o : Ordering} (arg : s.reg (port j)=Encoded o) (z : s.reg (port 8)=.scalar 0) :
    (Comparison.less (port j) (port 8)).target s=some (decide (o=.lt)) := by
  cases o <;> norm_num [Comparison.target,arg,z,Encoded,Perturb.Sparse.Physical.encode]

private theorem pick_exec {s : Mem} {c page fb tag event a} (record : EventAt c page fb tag s.heap event a)
    (o p : Ordering) (l : s.reg (port 6)=Encoded o) (r : s.reg (port 7)=Encoded p) (z : s.reg (port 8)=.scalar 0)
    (ev : s.reg (port 20)=.ptr a) :
    let j := if o=.lt then event.old else if p=.lt then event.sibling else event.parent
    ∃t,pick.exec s=some t ∧ t.heap=s.heap ∧ t.reg (port 1)=.ptr (c.nodes.address (.head j)) ∧
      ∀k,k≠1 → t.reg (port k)=s.reg (port k) := by
  obtain ⟨row,sep,rd,old,sib,parent,_,_⟩ := record.record
  let j := if o=.lt then event.old else if p=.lt then event.sibling else event.parent
  have mem : j∈[event.old,event.sibling,event.parent] := by unfold j;split_ifs <;> simp
  obtain ⟨_,out,lk,back⟩ := record.heads j mem
  let m := s.put (port 1) (.ptr (page j))
  let t := m.put (port 1) (.ptr (c.nodes.address (.head j)))
  refine ⟨t,?_,rfl,(by simp [t,Store.put,j]),?_⟩
  · let choose : Code := .branch (.less (port 6) (port 8)) (load (port 20) 0 (port 1))
        (.branch (.less (port 7) (port 8)) (load (port 20) 1 (port 1)) (load (port 20) 2 (port 1)))
    have first : choose.exec s=some m := by
      by_cases left : o=.lt <;> by_cases right : p=.lt <;>
        simp [choose,Script.exec,less_exec l z,less_exec r z,load,Atom.exec,ev,rd,old,sib,parent,left,right,j,m]
    change choose.exec s >>= (load (port 1) 4 (port 1) : Code).exec = _
    rw [first];change (load (port 1) 4 (port 1) : Code).exec m=_
    simp [load,Script.exec,Atom.exec,m,t,Store.put,lk,back]
  · intro k hk;simp [t,m,Store.put,hk]

set_option maxRecDepth 5000 in
theorem classify_runs (s : Mem) {c e links page fb tag bounds i event a} (registry : Registry.Native.At c e s.heap links)
    (fallback : fb.Valid tag) (line : Ref.line i∈c.nodes.live) (ends_ : Endpoints c e fb tag s.heap bounds i)
    (atEvent : EventAt c page fb tag s.heap event a) (ptr : s.reg (port 0)=.ptr (c.nodes.address (.line i)))
    (ep : s.reg (port 20)=.ptr a) :
    let j := (event.dest (bounds i).1 (bounds i).2).ret
    ∃t,classify.Runs s t (2*NavigationCompare.clock+34) s.size ∧ t.heap=s.heap ∧ t.reg (port 1)=.ptr (c.nodes.address (.head j)) ∧
      Ref.head j∈c.nodes.live ∧ ∀k,k∉([1,2,3,4,5,6,7,8] : List (Fin 47)) → t.reg (port k)=s.reg (port k) := by
  obtain ⟨ll,hh,x,y,lo,hi⟩ := ends_.keys
  obtain ⟨row,rd,ports⟩ := registry.descriptors _ line
  have hit := registry.lanes .actual _ line
  change s.heap.lookup (c.link .actual (.line i))=some _ at hit
  obtain ⟨ev,sep,read_,_,_,_,cut,rep⟩ := atEvent.record
  let a' := ((((s.put (port 2) (.ptr (c.link .actual (.line i)))).put (port 3) (.ptr ll)).put (port 4) (.ptr hh)).put (port 5) (.ptr sep)).put (port 8) (.scalar 0)
  have prep : loadBounds.exec s=some a' := by
    simp [loadBounds,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a',ptr,rd,show row 0=_ from ports .actual,hit,Incidence.Native.values,
      Registry.Native.Directory.tail,x,y,ep,read_,cut]
  let mid := Cut.separator event.leftHigh event.rightLow
  let o := (test (.key (bounds i).2) mid).ret
  let p := (test mid (.key (bounds i).1)).ret
  obtain ⟨v,left,mh,ol,hold⟩ := compare_runs a' 4 5 6 fallback hi.2 rep.2 hi.1 rep.1 (by simp [a',Store.put]) (by simp [a',Store.put])
  obtain ⟨w,right,wh,pr,hold'⟩ := compare_runs v 5 3 7 fallback rep.2 lo.2 (mh ▸ rep.1) (mh ▸ lo.1)
    ((hold _ (by decide)).trans (by simp [a',Store.put])) ((hold _ (by decide)).trans (by simp [a',Store.put]))
  have h : w.heap=s.heap := wh.trans mh
  obtain ⟨t,finish_,th,pick_,keep⟩ := pick_exec (h ▸ atEvent) o p ((hold' _ (by decide)).trans ol) pr
    ((hold' _ (by decide)).trans ((hold _ (by decide)).trans (by simp [a',Store.put])))
    ((hold' _ (by decide)).trans ((hold _ (by decide)).trans (by simpa [a',Store.put] using ep)))
  let j := if o=.lt then event.old else if p=.lt then event.sibling else event.parent
  have correct : (event.dest (bounds i).1 (bounds i).2).ret=j := by
    unfold Event.dest side;dsimp only;by_cases l : o=.lt <;> by_cases r : p=.lt <;> simp_all [o,p,mid,j]
  have member : j∈[event.old,event.sibling,event.parent] := by unfold j;split_ifs <;> simp
  have full := Routine.seq_runs (port 46) (loadBounds.sound (port 46) prep).1 (Routine.seq_runs (port 46) left (Routine.seq_runs (port 46) right (pick.sound (port 46) finish_).1))
  have vs : v.size=s.size := congrArg (fun h => h.keys.card) mh
  have ws : w.size=s.size := congrArg (fun h => h.keys.card) h
  refine ⟨t,full.mono (by rw [show loadBounds.cost=10 from rfl,show pick.cost=5 from rfl];omega)
    (by change max s.size (max s.size (max v.size w.size))≤_;omega),th.trans h,correct ▸ pick_,correct ▸ (atEvent.heads _ member).1,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  rw [keep _ hk.1,hold' _ hk.2.2.2.2.2.2.1,hold _ hk.2.2.2.2.2.1]
  simp [a',Store.put,hk]

end DCH.IntervalTree.BucketMemory.Native.Historical
