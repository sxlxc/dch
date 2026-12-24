module

public import DCH.Parametric.HierarchyKeyInsert
import Mathlib.Tactic

/-! Construct the historical update directory alongside the ordinary
query directory. A four-word descriptor retains both physical roots
and the historical records for its extreme keys. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationBuildMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open PageCollectMachine (Indexed)
open PageKeyMachine (CutAt KeyAt)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 32 4
abbrev Code := Script 32 4
def wrapRow (d n l r : ℕ) := row (.ptr d) (.ptr n) (.ptr l) (.ptr r)

structure Wrapped {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Heap 4)
    (p : RecordKeys.Page α) (i : ℕ) : Prop where
  get : ∃ d n l r key,h.lookup i=some (wrapRow d n l r) ∧ PageSeekMachine.Stored addr slot fb tag h p n d key ∧
    KeyAt h fb l p.low ∧ KeyAt h fb r p.high ∧ (∀z∈p.low.origin,z.Valid tag) ∧ (∀z∈p.high.origin,z.Valid tag)

private theorem key_mono {h k fb i x} (v : KeyAt h fb i x) (keep : Kept h k) : KeyAt k fb i x := by
  obtain ⟨l,r,key,⟨a,al,av⟩,⟨b,bl,bv⟩⟩ := v
  exact ⟨l,r,keep _ _ key,⟨a,keep _ _ al,av⟩,⟨b,keep _ _ bl,bv⟩⟩

theorem Wrapped.mono {α : Type} {addr slot : α→ℕ} {fb tag h k p i} (v : Wrapped addr slot fb tag h p i)
    (keep : Kept h k) : Wrapped addr slot fb tag k p i := by
  obtain ⟨d,n,l,r,x,rd,nav,kl,kr,vl,vr⟩ := v.get
  exact ⟨d,n,l,r,x,keep _ _ rd,nav.mono keep,key_mono kl keep,key_mono kr keep,vl,vr⟩

theorem Wrapped.descriptor {α : Type} {addr slot : α→ℕ} {fb tag h p n d x} (nav : PageSeekMachine.Stored addr slot fb tag h p n d x) :
    Ref addr h p d := by cases nav <;> assumption

def fields : Fin 4→Fin 16 := ![3,4,5,6]
def emit := (MakeRecord.make 11 fields).bank 16
def states (s : Mem) : Mem := (MakeRecord.made (s.base (K:=16)) 11 fields).extend (s.extra (K:=16) (R:=16))
def rowOf (s : Mem) := row (s.reg 3) (s.reg 4) (s.reg 5) (s.reg 6)
theorem emit_runs (s : Mem) :
    emit.Runs s (states s) 10 (s.size+1) ∧
    (states s).heap.lookup (QueryPageMachine.fresh s.heap)=some (rowOf s) ∧
    Kept s.heap (states s).heap ∧ (states s).size=s.size+1 := by
  have go := (MakeRecord.make 11 fields).bank_runs (s.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (s.base (K:=16)) 11 fields (by decide))
  rw [Store.extend_base] at go
  have eq : (s.base (K:=16)).reg ∘ fields=rowOf s := by funext i;fin_cases i <;> rfl
  have heap : (states s).heap=s.heap.insert (QueryPageMachine.fresh s.heap) (rowOf s) := congrArg (s.heap.insert _) eq
  exact ⟨go,heap ▸ Finmap.lookup_insert _,heap ▸ (QueryPageMachine.insert_fresh ..).1,
    (QueryPageMachine.insert_fresh s.heap ((s.base (K:=16)).reg ∘ fields)).2⟩

def wrapArgs : Code := ops [.assignment (.copy 22 3),.assignment (.copy 11 4),
  .assignment (.copy 18 5),.assignment (.copy 19 6)]
def return_ : Code := assign (.copy 11 0)
def wrap : Routine 32 4 := .seq 0 (wrapArgs.code 0) (.seq 0 emit (return_.code 0))

private theorem wrap_runs (s : Mem) {d n l r}
    (desc : s.reg 22=.ptr d) (nav : s.reg 11=.ptr n) (low : s.reg 18=.ptr l) (high : s.reg 19=.ptr r) :
    ∃ u i,wrap.Runs s u 22 (s.size+1) ∧ u.reg 0=.ptr i ∧ u.heap.lookup i=some (wrapRow d n l r) ∧
      Kept s.heap u.heap ∧ u.size=s.size+1 := by
  let a := (((s.put 3 (.ptr d)).put 4 (.ptr n)).put 5 (.ptr l)).put 6 (.ptr r)
  have ev : wrapArgs.exec s=some a := by
    simp [wrapArgs,ops,Script.exec,Atom.exec,Assignment.eval,a,Store.put,Function.update,desc,nav,low,high]
  obtain ⟨run,rd,keep,size⟩ := emit_runs a
  let b := states a
  let i := QueryPageMachine.fresh s.heap
  let u := b.put 0 (.ptr i)
  have cp : return_.exec b=some u := rfl
  have tr := Routine.seq_runs 0 (wrapArgs.sound 0 ev).1 (Routine.seq_runs 0 run (return_.sound 0 cp).1)
  have bs : b.size=s.size+1 := size
  exact ⟨u,i,tr.mono (by decide) (by change max s.size (max (s.size+1) b.size)≤_;omega),rfl,rd,keep,bs⟩

def tipArgs : Code := ops [.read 0 3 22,.read 1 1 18,.read 2 1 19,.assignment (.clear 3),
  .assignment (.copy 22 4),.assignment (.copy 0 5),.assignment (.copy 1 6)]
def tip := Routine.seq 0 (tipArgs.code 0) (.seq 0 emit wrap)

/-- Create the searchable terminal from a resident and the historical
cutoff headers for its low and high endpoints. -/
theorem tip_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (e : RecordKeys.Item α) {fb tag hi}
    (resident : Indexed addr s.heap (.tip e)) (low : CutAt s.heap fb (slot e.data) (.key e.lo))
    (high : CutAt s.heap fb hi (.key e.hi)) (vl : ∀z∈e.lo.origin,z.Valid tag) (vr : ∀z∈e.hi.origin,z.Valid tag)
    (p : s.reg 0=.ptr (addr e.data)) (lo : s.reg 1=.ptr (slot e.data)) (up : s.reg 2=.ptr hi) :
    ∃ u i,tip.Runs s u 48 (s.size+2) ∧ u.reg 0=.ptr i ∧ Wrapped addr slot fb tag u.heap (.tip e) i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2 := by
  obtain ⟨hdr,d,rd,link,ref⟩ := resident e List.mem_cons_self
  obtain ⟨l,_,_,ll,kl,_⟩ := low
  obtain ⟨r,_,_,rr,kr,_⟩ := high
  let a := ((((((s.put 22 (.ptr d)).put 18 (.ptr l)).put 19 (.ptr r)).put 3 .nil).put 4 (.ptr d)).put 5 (.ptr (addr e.data))).put 6 (.ptr (slot e.data))
  have ev : tipArgs.exec s=some a := by simp [tipArgs,ops,Script.exec,Atom.exec,Assignment.eval,
    Store.put,Function.update,a,p,lo,up,rd,link,ll,rr,row]
  obtain ⟨alloc,read,keep,sz⟩ := emit_runs a
  let m := states a
  let n := QueryPageMachine.fresh s.heap
  have raw : CutAt m.heap fb (slot e.data) (.key e.lo) := (show CutAt s.heap fb (slot e.data) (.key e.lo) from ⟨_,_,_,ll,kl,by assumption⟩).mono keep
  have nav : PageSeekMachine.Stored addr slot fb tag m.heap (.tip e) n d .nil := .tip read raw vl (ref.mono keep)
  obtain ⟨u,i,pack,at_,row_,back,size⟩ := wrap_runs m (d:=d) (n:=n) (l:=l) (r:=r) rfl rfl rfl rfl
  have tr := Routine.seq_runs 0 (tipArgs.sound 0 ev).1 (Routine.seq_runs 0 alloc pack)
  have ms : m.size=s.size+1 := sz
  have stay : Kept s.heap u.heap := fun j h hit => back _ _ (keep j h hit)
  exact ⟨u,i,tr.mono (by decide) (by change max s.size (max (s.size+1) (m.size+1))≤_;omega),at_,
    ⟨d,n,l,r,_,row_,nav.mono back,key_mono kl stay,key_mono kr stay,vl,vr⟩,stay,by omega⟩

def joinArgs : Code := ops [.read 0 1 16,.read 1 1 17,.read 0 2 18,.read 1 3 19,.read 0 3 20,.read 1 2 21,
  .read 0 0 0,.read 1 0 1]
def cutArgs : Code := ops [.assignment (.copy 0 22),.assignment (.constant 1 3),.assignment (.copy 20 4),
  .assignment (.copy 21 5),.assignment (.clear 6)]
def navArgs : Code := ops [.assignment (.copy 11 3),.assignment (.copy 22 4),
  .assignment (.copy 16 5),.assignment (.copy 17 6)]
def join : Routine 32 4 := .seq 0 (joinArgs.code 0) (.seq 0 (PageEditMachine.link.bank 16)
  (.seq 0 (cutArgs.code 0) (.seq 0 emit (.seq 0 (navArgs.code 0) (.seq 0 emit wrap)))))

/-- Construct a real historical separator, its searchable branch and
the ordinary geometric routing fork. The extreme records are retained
for the next join. -/
theorem join_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (l r : RecordKeys.Page α) {fb tag i j}
    (left : Wrapped addr slot fb tag s.heap l i) (right : Wrapped addr slot fb tag s.heap r j)
    (lp : s.reg 0=.ptr i) (rp : s.reg 1=.ptr j) :
    ∃ u a,join.Runs s u 172 (s.size+5) ∧ u.reg 0=.ptr a ∧
      Wrapped addr slot fb tag u.heap (RecordKeys.Page.link l r) a ∧ Kept s.heap u.heap ∧ u.size=s.size+5 := by
  obtain ⟨ld,ln,ll,lh,lkey,lr,left,llo,lhi,lv,lhv⟩ := left.get
  obtain ⟨rd,rn,rl,rh,rkey,rr,right,rlo,rhi,rlv,rv⟩ := right.get
  let a := (((((((s.put 16 (.ptr ln)).put 17 (.ptr rn)).put 18 (.ptr ll)).put 19 (.ptr rh)).put 20 (.ptr lh)).put 21 (.ptr rl)).put 0 (.ptr ld)).put 1 (.ptr rd)
  have ev : joinArgs.exec s=some a := by simp [joinArgs,ops,Script.exec,Atom.exec,Store.put,Function.update,a,lp,rp,lr,rr,wrapRow,row]
  obtain ⟨m,d,link,dr,desc,km,sm⟩ := PageEditMachine.link_runs addr (a.base (K:=16)) l r (Wrapped.descriptor left) (Wrapped.descriptor right) rfl rfl
  let b := m.extend (a.extra (R:=16) (K:=16))
  have run := PageEditMachine.link.bank_runs (a.extra (R:=16) (K:=16)) link
  rw [Store.extend_base] at run
  let c := ((((b.put 22 (.ptr d)).put 3 (.scalar 1)).put 4 (.ptr lh)).put 5 (.ptr rl)).put 6 .nil
  have cut_ : cutArgs.exec b=some c := by simp [cutArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,c,
    show b.reg 0=.ptr d from dr,show b.reg 20=.ptr lh from rfl,show b.reg 21=.ptr rl from rfl]
  obtain ⟨mkCut,cutRead,kc,sc⟩ := emit_runs c
  let y := states c
  let cut := QueryPageMachine.fresh c.heap
  have k₁ : Kept s.heap y.heap := fun i row hit => kc _ _ (km i row hit)
  have cutoff : CutAt y.heap fb cut (.separator l.high r.low) :=
    ⟨lh,rl,.nil,by
      have cast : ((Physical.Entry.cutTag (.separator l.high r.low)).val:ℝ)=1 := by norm_num [Physical.Entry.cutTag]
      rw [cast];exact cutRead,key_mono lhi k₁,key_mono rlo k₁⟩
  let n := (((y.put 3 (.ptr cut)).put 4 (.ptr d)).put 5 (.ptr ln)).put 6 (.ptr rn)
  have setup : navArgs.exec y=some n := by simp [navArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,n,
    show y.reg 11=.ptr cut from rfl,show y.reg 22=.ptr d from rfl,show y.reg 16=.ptr ln from rfl,show y.reg 17=.ptr rn from rfl]
  obtain ⟨mkNav,navRead,kn,sn⟩ := emit_runs n
  let p := states n
  let nr := QueryPageMachine.fresh n.heap
  have k₂ : Kept s.heap p.heap := fun i row hit => kn _ _ (k₁ i row hit)
  have valid : ∀z∈(Cut.separator l.high r.low).origin,z.Valid tag := fun z mem => (List.mem_append.mp mem).elim (lhv z) (rlv z)
  have nav : PageSeekMachine.Stored addr slot fb tag p.heap (RecordKeys.Page.link l r) nr d (.ptr cut) :=
    .fork (cutoff.mono kn) valid navRead ((desc.mono kc).mono kn) (left.mono k₂) (right.mono k₂)
  obtain ⟨u,out,finish,at_,row_,ku,su⟩ := wrap_runs p (d:=d) (n:=nr) (l:=ll) (r:=rh) rfl rfl rfl rfl
  have full := Routine.seq_runs 0 (joinArgs.sound 0 ev).1 (Routine.seq_runs 0 run (Routine.seq_runs 0 (cutArgs.sound 0 cut_).1
    (Routine.seq_runs 0 mkCut (Routine.seq_runs 0 (navArgs.sound 0 setup).1 (Routine.seq_runs 0 mkNav finish)))))
  have bs : b.size=s.size+2 := sm
  have ys : y.size=b.size+1 := sc
  have ps : p.size=y.size+1 := sn
  have us : u.size=p.size+1 := su
  have keep : Kept s.heap u.heap := fun i row hit => ku _ _ (k₂ i row hit)
  exact ⟨u,out,full.mono (by decide)
    (by change max s.size (max (s.size+2) (max b.size (max (b.size+1) (max y.size (max (y.size+1) (p.size+1))))))≤_;omega),
    at_,⟨d,nr,ll,rh,_,row_,nav.mono ku,key_mono llo keep,key_mono rhi keep,lv,rv⟩,keep,by omega⟩

/-- The stable native base header leaves its fourth field for the
resident extent sidecar. Sidecar fields two and three point to the
historical low and high cutoff headers. -/
structure Bounds {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Heap 4) (e : RecordKeys.Item α) : Prop where
  indexed : Indexed addr h (.tip e)
  get : ∃ base sidecar hi,HierarchySeekMachine.Held h (addr e.data) 1 (.ptr base) ∧
    HierarchySeekMachine.Held h base 3 (.ptr sidecar) ∧ HierarchySeekMachine.Held h sidecar 2 (.ptr (slot e.data)) ∧
    HierarchySeekMachine.Held h sidecar 3 (.ptr hi) ∧ CutAt h fb (slot e.data) (.key e.lo) ∧ CutAt h fb hi (.key e.hi) ∧
    (∀z∈e.lo.origin,z.Valid tag) ∧ ∀z∈e.hi.origin,z.Valid tag

theorem Bounds.mono {α : Type} {addr slot : α→ℕ} {fb tag h k e} (b : Bounds addr slot fb tag h e) (keep : Kept h k) :
    Bounds addr slot fb tag k e := by
  obtain ⟨base,sidecar,hi,one,two,lo,up,l,r,vl,vr⟩ := b.get
  exact ⟨b.indexed.mono keep,base,sidecar,hi,one.mono keep,two.mono keep,lo.mono keep,up.mono keep,l.mono keep,r.mono keep,vl,vr⟩

theorem Bounds.changeSlot {α : Type} {addr slot next : α→ℕ} {fb tag h e} (b : Bounds addr slot fb tag h e)
    (same : slot e.data=next e.data) : Bounds addr next fb tag h e := by
  obtain ⟨base,sidecar,hi,one,two,lo,up,l,r,vl,vr⟩ := b.get
  exact ⟨b.indexed,base,sidecar,hi,one,two,same ▸ lo,up,same ▸ l,r,vl,vr⟩

def boundsArgs : Code := ops [.read 0 1 7,.read 7 3 7,.read 7 2 1,.read 7 3 2]
def terminal := Routine.seq 0 (boundsArgs.code 0) tip

theorem terminal_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (e : RecordKeys.Item α) {fb tag}
    (resident : Bounds addr slot fb tag s.heap e) (ptr : s.reg 0=.ptr (addr e.data)) :
    ∃ u i,terminal.Runs s u 57 (s.size+2) ∧ u.reg 0=.ptr i ∧ Wrapped addr slot fb tag u.heap (.tip e) i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2 := by
  obtain ⟨base,sidecar,hi,⟨r,rr,base_⟩,⟨b,br,edge⟩,⟨m,mr,low⟩,⟨m',mr',high⟩,l,u,vl,vr⟩ := resident.get
  rw [mr] at mr';obtain rfl := Option.some.inj mr'
  let a := ((s.put 7 (.ptr sidecar)).put 1 (.ptr (slot e.data))).put 2 (.ptr hi)
  have prep : boundsArgs.exec s=some a := by
    simp [boundsArgs,ops,Script.exec,Atom.exec,Store.put,Function.update,ptr,rr,base_,br,edge,mr,low,high,a]
  obtain ⟨z,i,run,port,out,keep,size⟩ := tip_runs addr slot a e resident.indexed l u vl vr ptr rfl rfl
  have tr := Routine.seq_runs 0 (boundsArgs.sound 0 prep).1 run
  exact ⟨z,i,tr.mono le_rfl (by change max s.size (s.size+2)≤_;omega),port,out,keep,size⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationBuildMachine
